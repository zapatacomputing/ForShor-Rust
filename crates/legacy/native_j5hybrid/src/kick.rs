//! Select individual CP/CCP parity rotations inside the unextended AF provider
//! (Steps 1, 2, 4, 5, including carved pools with cuts, QFT designs,
//! and scaled routes).
use super::{Cost, J5Dims, Member, Result, Selection};
use forshor_schema::geometry::OrderFindingGeometry;
use legacy_shared::classify::{self, MAX_BITS};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub(super) type Caps = BTreeMap<&'static str, u32>;

// A construction doesn't own its residual rotations. Let the usual parser
// validate everything else, including leaf/global defaults and explicit steps.
pub(super) fn take_caps(submitted: &mut Value) -> Result<Caps> {
    let mut caps = Caps::new();
    for (name, step) in [("step1", 1), ("step2", 2), ("step4", 4), ("step5", 5)] {
        let entry = &submitted["submitted_full_run"]["design"]["phase_product"][name];
        if entry["backend"] != "selective_kick" {
            continue;
        }
        let cap = entry["max_gradient_bits"]
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .ok_or("kick cap")?;
        if entry.as_object().is_none_or(|v| v.len() != 2)
            || cap > MAX_BITS
            || !method_rules::kick_ok(step, cap)
        {
            return Err("invalid hybrid kick");
        }
        caps.insert(name, cap);
        submitted["submitted_full_run"]["design"]["phase_product"]
            .as_object_mut()
            .ok_or("kick steps")?
            .remove(name);
    }
    Ok(caps)
}

pub(super) struct Replacement {
    pub original: Cost,
    pub rate: f64,
    pub prep_method: String,
    pub gradient: u64,
    pub sites: Value,
    pub deviation: f64,
    pub has_controlled: bool,
    pub eff_rotations: u64,
}

pub(super) fn replace(
    request: &Value,
    geo: &OrderFindingGeometry,
    rows: &mut [Member],
    caps: Caps,
    options: &Selection,
    eff_rotations: Option<u64>,
    rate_override: Option<f64>,
) -> Result<Replacement> {
    let d = &J5Dims::new(geo);
    let mut original = Cost::default();
    for row in rows.iter() {
        original.add(row.cost, row.calls)?;
    }
    if original.rot == 0 || original.rot > (1 << 53) / 400 || original.base > 1 << 53 {
        return Err("hybrid kick range");
    }
    let budget_rot = eff_rotations.unwrap_or(original.rot);
    if budget_rot == 0 || budget_rot > u64::MAX / 400 {
        return Err("hybrid kick range");
    }
    let rate = match rate_override {
        Some(r) => r,
        None => native_synthesis::reference_rate(original.rot, "ross_selinger")
            .map_err(|_| "hybrid eligibility rate")?,
    };
    let mut result = Replacement {
        original,
        rate,
        prep_method: options.global.unwrap_or("ross_selinger").to_owned(),
        gradient: 0,
        sites: json!({}),
        deviation: 0.0,
        has_controlled: false,
        eff_rotations: budget_rot,
    };
    for (step, cap) in caps {
        let row = rows
            .iter_mut()
            .find(|r| r.role == step)
            .ok_or("missing AF step")?;
        match row.slot {
            "load" | "unload" => {
                let (step_num, site_name, x) = if row.slot == "load" {
                    (1u8, "R1", d.data)
                } else {
                    (5u8, "R5", d.data + 1)
                };
                let step_rot = row
                    .cost
                    .rot
                    .checked_mul(row.calls)
                    .ok_or("hybrid kick range")?;
                let step_base = row
                    .cost
                    .base
                    .checked_mul(row.calls)
                    .ok_or("hybrid kick range")?;
                let (terms, ccp_per_call, by_bits) = native_kicks::screen_internal_controlled(
                    request, geo, x, d.work, step_num, false, cap, step_rot, budget_rot, rate,
                )
                .map_err(|e| {
                    if e == "census_budget_exceeded" {
                        "census_budget_exceeded"
                    } else {
                        "hybrid controlled CCP expansion"
                    }
                })?;
                let removed = terms.removed();
                let kept = step_rot.checked_sub(removed).ok_or("hybrid tap count")?;
                let new_base = step_base
                    .checked_add(terms.charge)
                    .ok_or("hybrid kick range")?;
                result.gradient = result.gradient.max(u64::from(terms.gradient));
                result.deviation += terms.deviation;
                result.has_controlled = true;
                result.sites[site_name] = json!({
                    "slot": row.slot,
                    "step": step,
                    "calls": d.rounds,
                    "controlled": true,
                    "maxGradientBits": cap,
                    "ccpTapsPerCall": ccp_per_call,
                    "rotationsByBits": by_bits,
                    "replacedRotations": removed,
                    "exactRotations": terms.exact + terms.exact_identities,
                    "roundedRotations": removed - terms.exact - terms.exact_identities,
                    "keptRotations": kept,
                    "kickT": terms.charge,
                    "deviation": terms.deviation
                });
                row.source["rounds"] = json!(d.rounds);
                row.source["selective_kick"] = json!(cap);
                row.calls = 1;
                row.cost = Cost {
                    base: new_base,
                    rot: kept,
                };
            }
            "subtract" | "site4Low" => {
                let sites: &[(&str, u64)] = match row.slot {
                    "subtract" => &[("R2", 1)],
                    "site4Low" => &[("P4a", 2), ("P4b", 2)],
                    _ => return Err("unexpected AF kick slot"),
                };
                // The four site4Low occurrences no longer cost the same. Report one
                // round of the complete slot, retaining per-product charges below.
                let mut round = Cost::default();
                for &(site, copies) in sites {
                    let taps = native_taps::hybrid(request, geo, site, row.cost.rot)
                        .map_err(|_| "hybrid CP expansion")?;
                    let bins = classify::internal(taps, row.cost.rot, budget_rot, rate)?;
                    let mut by_bits = BTreeMap::new();
                    let mut removed = 0;
                    let mut exact = 0;
                    let mut charge = 0;
                    let mut deviation = 0.0;
                    for bits in 0..=cap {
                        let bin = bins.counts[bits as usize];
                        let n = bin.identities + bin.kicks;
                        if n != 0 {
                            by_bits.insert(bits.to_string(), n / 3);
                            result.gradient = result.gradient.max(u64::from(bits));
                            removed += n;
                            exact += bin.exact + bin.exact_identities;
                            charge += bin.charge;
                            deviation += bin.deviation;
                        }
                    }
                    let calls = d.rounds * copies;
                    let kept = row
                        .cost
                        .rot
                        .checked_sub(removed)
                        .ok_or("hybrid tap count")?;
                    let cost = Cost {
                        base: row.cost.base + charge,
                        rot: kept,
                    };
                    round.add(cost, copies)?;
                    result.deviation += deviation * calls as f64;
                    result.sites[site] = json!({
                        "slot": row.slot,
                        "step": step,
                        "calls": calls,
                        "adjoints": if copies == 2 { d.rounds } else { 0 },
                        "maxGradientBits": cap,
                        "cpTapsPerCall": bins.sites / 3,
                        "tapsByBitsPerCall": by_bits,
                        "replacedTaps": removed / 3 * calls,
                        "exactTaps": exact / 3 * calls,
                        "roundedTaps": (removed - exact) / 3 * calls,
                        "keptRotations": kept * calls,
                        "kickT": charge * calls,
                        "deviation": deviation * calls as f64
                    });
                }
                row.source["products_per_call"] = json!(row.calls / d.rounds);
                row.source["selective_kick"] = json!(cap);
                row.calls = d.rounds;
                row.cost = round;
            }
            _ => return Err("unexpected AF kick slot"),
        }
    }
    Ok(result)
}

impl Replacement {
    pub fn finish(
        self,
        output: &mut Value,
        total: Cost,
        residual_t: f64,
        registers: u64,
        peak: u64,
        ancilla: u64,
    ) -> Result<()> {
        let removed = self
            .original
            .rot
            .checked_sub(total.rot)
            .ok_or("hybrid residual count")?;
        let (kept, rounding, preparation, den, rule) = if self.has_controlled {
            let den = 400u64
                .checked_mul(self.original.rot)
                .ok_or("hybrid tap budget")?;
            let rem = self
                .original
                .rot
                .checked_sub(removed)
                .ok_or("hybrid tap budget")?;
            (
                rem,
                removed,
                removed,
                den,
                "CP/CCP parity decomposition, 44/7 bound on each single-qubit phase",
            )
        } else {
            let (rem, r, p, d) = method_rules::tap_budget(self.original.rot, removed / 3)
                .ok_or("hybrid tap budget")?;
            (
                rem,
                r,
                p,
                d,
                "CP parity triple, 44/7 bound on each half turn",
            )
        };
        if kept != total.rot {
            return Err("partial parity triple");
        }
        let g = self.gradient;
        let count = g.saturating_sub(3);
        let used = if count > 0 { preparation } else { 0 };
        let mut prep_t = if g >= 3 { 1.0 } else { 0.0 };
        let mut precision = Value::Null;
        let mut channel = ancilla;
        if count > 0 {
            let divisor = den.checked_mul(count).ok_or("hybrid preparation range")?;
            let fit = used as f64 / den as f64 / count as f64;
            let rate = native_synthesis::preparation_rate(
                used.into(),
                divisor.into(),
                fit,
                &self.prep_method,
            )
            .map_err(|_| "hybrid preparation rate")?;
            prep_t += count as f64 * rate;
            if self.prep_method != "ross_selinger" {
                output["T_kind"] = json!("expected");
            }
            if matches!(self.prep_method.as_str(), "fallback" | "mixed_fallback") {
                channel = 1;
            }
            precision = json!({
                "count": count,
                "numerator": used,
                "denominator": divisor,
                "model_input": fit,
                "rate": rate,
                "method": self.prep_method
            });
        }
        // Catalyst persists across windows. The carry chain, preparation
        // channel and residual synthesis windows are serial, never stacked.
        let carries = g.saturating_sub(1);
        let peak = peak.max(carries).max(channel);
        output["Q"] = json!(registers + peak + g);
        output["T"] = json!(residual_t + prep_t);
        output["catalyst"] = json!(g);
        output["prep_T"] = json!(prep_t);
        output["peak_extra"] = json!(peak);
        output["measured_ancilla"] = json!(channel);
        output["workspace"]["catalyst"] = json!(g);
        output["workspace"]["core_extra"] = json!(carries);
        output["workspace"]["peak_extra_including_synthesis"] = json!(peak);
        let prior = output["readout_ledger"]["body_extra"]
            .as_u64()
            .ok_or("missing body peak")?;
        output["readout_ledger"]["body_extra"] = json!(prior.max(carries).max(channel));
        output["readout_ledger"]["catalyst"] = json!(g);
        output["selective_kick"] = json!({
            "sites": self.sites,
            "eligibility_rate": self.rate,
            "rotationsSaved": removed,
            "rotationsKept": kept,
            "kickT": total.base - self.original.base,
            "gradientBits": g,
            "prepRotations": count,
            "deviation": self.deviation
        });
        output["budget"] = json!({
            "pool": "1/200",
            "delta": "1e-2",
            "original_rotations": self.original.rot,
            "rule": rule,
            "eligibility_method": "ross_selinger",
            "denominator": den,
            "rounding_units": rounding,
            "preparation_units": used,
            "unused_units": preparation - used,
            "residual_units": 2 * kept,
            "per_use_down": output["eps"],
            "prep_precision": precision
        });
        output["limitations"][1] = json!("AF route A, odd board N; serial CP/CCP parity shifts on restored shared gradient; no transform error allocation or catalyst fidelity certificate. Research extension: #102 OptIn.comparatorSelectiveKick refuses this combination");
        Ok(())
    }
}
