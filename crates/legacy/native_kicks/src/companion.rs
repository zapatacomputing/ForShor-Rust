//! Companion constructions for `native_kicks`:
//! - Selective kick beside catalytic step, QFT design, or AQFT driver (scratch comparator).
//! - Selective kick on default (`grow`) arithmetic beside the HRS-PP-hybrid comparator.

use crate::{catalytic, classify_step, count, internal_ctrl, Result, POOL, ROLES};
use legacy_shared::classify::{self, Counts, MAX_BITS};
use legacy_shared::precision::{self, Scale};
use legacy_shared::selection::{Cut, Family, PhaseStep, Selection};
use legacy_shared::synthesis_data as synth_data;
use forshor_schema::geometry::OrderFindingGeometry;
use legacy_shared::dims::Dims;
use legacy_shared::HybridCost as Cost;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

fn scale_4398(geo: &OrderFindingGeometry) -> Scale {
    // Same scratchW-bit denominator as native_catalytic and Scale::for_design with catalytic steps.
    Scale::for_design(&json!({"phase_product": {"step2": {"backend": "catalytic"}}}), geo)
}

fn direct_rate(share: &BigUint, denominator: &BigUint) -> Option<f64> {
    let twice = share * 2u32;
    synth_data::DIRECT
        .iter()
        .find(|(d, _)| &twice * *d >= *denominator)
        .map(|(_, rate)| *rate)
}

fn binary64(a: &BigUint, b: &BigUint, nearest: bool) -> Result<f64> {
    if a.is_zero() || a >= b {
        return Err("precision range");
    }
    let mut shift = b.bits() - a.bits();
    if (a << shift) < *b {
        shift += 1;
    }
    if shift > 1022 {
        return Err("precision range");
    }
    let scaled = a << (shift + 52);
    let mut sig = (&scaled / b).to_u64().ok_or("precision range")?;
    if nearest {
        let twice = (scaled % b) << 1usize;
        if twice > *b || (twice == *b && sig % 2 == 1) {
            sig += 1;
        }
    }
    Ok(f64::from_bits(((1022 - shift) << 52) + sig))
}

fn price_method(method: &str, eps_down: f64, nearest: f64, direct: Option<f64>) -> Result<f64> {
    match method {
        "ross_selinger" => Ok((3.075 * (1.0 / eps_down).log2() + 0.86).max(1.0)),
        "fallback" => Ok(1.03 * (1.0 / (2.0 * nearest)).log2() + 5.75),
        "mixed_fallback" => Ok(0.53 * (1.0 / (2.0 * nearest)).log2() + 4.86),
        "direct" => direct.ok_or("synthesis calibration"),
        _ => Err("synthesis calibration"),
    }
}

fn deviation_to_units(deviation: f64, unit: &BigUint) -> Result<BigUint> {
    if !deviation.is_finite() || deviation < 0.0 {
        return Err("negative kick remainder");
    }
    if deviation == 0.0 {
        return Ok(BigUint::zero());
    }
    let raw = classify::units(deviation)?;
    let denom = BigUint::one() << 1074usize;
    let numer = raw * unit;
    let ceil = (&numer + (&denom - 1u32)) >> 1074usize;
    Ok(ceil + 1u32)
}

fn prep_cost(
    g_total: u64,
    prep: &BigUint,
    unit: &BigUint,
    global: &str,
) -> Result<(f64, Value)> {
    if g_total < 3 {
        return Ok((0.0, Value::Null));
    }
    if g_total == 3 {
        return Ok((1.0, Value::Null));
    }
    let count_rot = g_total - 3;
    let prep_den = unit * count_rot;
    let per_use = binary64(prep, &prep_den, false)?;
    let fit = if global == "ross_selinger" {
        binary64(prep, unit, true)? / count_rot as f64
    } else {
        binary64(prep, &prep_den, true)?
    };
    let rate = native_synthesis::preparation_rate(prep.clone(), prep_den, fit, global)
        .map_err(|_| "synthesis calibration")?;
    let prep_t = 1.0 + count_rot as f64 * rate;
    Ok((
        prep_t,
        json!({
            "count": count_rot,
            "per_use_down": per_use,
            "model_input": fit,
            "rate": rate,
            "method": global
        }),
    ))
}

fn method_name(v: &Value) -> Result<&str> {
    match v.as_str() {
        Some(m @ ("ross_selinger" | "fallback" | "mixed_fallback" | "direct")) => Ok(m),
        _ => Err("kick companion construction"),
    }
}

/// Detect whether a non-hybrid request carries any companion construction
/// (catalytic step, QFT approximate/catalytic design, or AQFT driver).
pub fn has_companion_construction(sub: &Value) -> bool {
    let design = &sub["submitted_full_run"]["design"];
    let has_cat_step = design["phase_product"]
        .as_object()
        .is_some_and(|m| m.values().any(|x| x["backend"] == "catalytic"));
    let has_qft_design = design["qft"].as_object().is_some_and(|m| {
        m.values()
            .any(|x| x["target"] == "approximate" || x["backend"] == "catalytic")
    });
    let has_driver = sub.get("submitted_aqft_driver").is_some();
    has_cat_step || has_qft_design || has_driver
}

/// Selective kick on scratch comparator beside catalytic step,
/// QFT design, or AQFT driver (supports both `grow` and `shave`).
pub fn derive_companion(
    binding: &Value,
    geo: &OrderFindingGeometry,
    reference: &Value,
    plan: &Value,
) -> Result<Value> {
    let dm = &Dims::new(geo);
    let request = &binding["request"];
    let sub = &binding["submitted"];
    if sub
        .get("submitted_comparator")
        .is_some_and(|v| v != "scratch")
        || sub.get("submitted_primitive").is_some()
        || sub
            .get("submitted_phase_leaf")
            .is_some_and(|v| v["form"] != "rotations")
    {
        return Err("kick companion construction");
    }
    let internal = request["overflow"] == "shave";
    let measured = sub["submitted_readout"] == "semiclassical";
    let orig_rot = count(&reference["rotations"])?;
    let orig_base = count(&reference["base_T"])?;
    let scale = u64::from(geo.n).div_ceil(2048).max(1).pow(3);
    let max_rot = (((1u64 << 53) / 400).saturating_mul(scale)).min(u64::MAX / 12_800);
    let max_base = (1u64 << 53).saturating_mul(scale);
    if orig_rot == 0 || orig_rot > max_rot || orig_base > max_base {
        return Err("kick range");
    }
    let parts = reference["parts"]
        .as_array()
        .filter(|p| p.len() == 9)
        .ok_or("reference parts")?;
    let mut roles = ROLES;
    if measured {
        roles[6] = "feedback";
    }
    let mut base_by_part = [0u64; 9];
    let mut rot_by_part = [0u64; 9];
    for (i, p) in parts.iter().enumerate() {
        base_by_part[i] = count(&p["base"])?;
        rot_by_part[i] = count(&p["rotations"])?;
    }
    if rot_by_part.iter().sum::<u64>() != orig_rot
        || base_by_part.iter().sum::<u64>() != orig_base
        || (parts[6]["site"] == "feedback") != measured
    {
        return Err("readout census");
    }

    let scale = scale_4398(geo);
    let pool = &scale.unit / 200u32;
    let design = &sub["submitted_full_run"]["design"];
    let qft_design = &design["qft"];
    let phases = &design["phase_product"];
    let drivers = &sub["submitted_aqft_driver"];

    let mut changes = json!({});
    let mut driver_claimed = BigUint::zero();
    let mut family_claimed = BigUint::zero();
    let mut cat_step_claimed = BigUint::zero();
    let mut companion_catalyst = 0u64;
    let mut peak = count(&reference["peak_extra"])?;
    let registers = count(&reference["registers"])?;
    let mut non_native_qft = [false; 9];

    // 1. Apply QFT designs and AQFT drivers on data(4), work(5), exponent(6), scratch(7).
    let qft_specs: [(usize, &str, &str, usize, u64); 4] = [
        (4, "data", "dataCarry", dm.carry as usize, 2 * dm.x),
        (5, "work", "work", dm.work as usize, 2 * dm.x),
        (6, "exponent", "exponent", dm.x as usize, 1),
        (7, "scratch", "scratch", dm.scratch as usize, 4 * dm.x),
    ];
    for (idx, fam_name, drv_role, width, calls) in qft_specs {
        if idx == 6 && measured {
            continue;
        }
        let d = &drivers[drv_role];
        let q = &qft_design[fam_name];
        let q_replaced = q["target"] == "approximate" || q["backend"] == "catalytic";
        if d.is_object() && q_replaced {
            return Err("kick companion construction");
        }
        if d.is_object() {
            let (kind, param, per_base, per_rot, bound, ws) = match d["choice"].as_str() {
                Some("classic") => {
                    let m = count(&d["m"])? as usize;
                    if m == 0 {
                        return Err("kick companion construction");
                    }
                    let (c, tail) = scale.classic(width, m);
                    (
                        "classic",
                        m as u64,
                        c.base,
                        c.rot,
                        tail * calls,
                        1u64,
                    )
                }
                Some("directCT") => {
                    let t = count(&d["t"])? as usize;
                    if t == 0 {
                        return Err("kick companion construction");
                    }
                    let (c, tail) = scale.direct(width, t);
                    (
                        "directCT",
                        t as u64,
                        c.base,
                        c.rot,
                        tail * calls,
                        1u64,
                    )
                }
                Some("arithmeticCT") => {
                    let t = count(&d["t"])? as usize;
                    if t == 0 {
                        return Err("kick companion construction");
                    }
                    let (_, tail) = scale.direct(width, t);
                    let (b, r, w) = if internal {
                        catalytic::arithmetic_ct_shave(request, geo, width as u64, t as u64)?
                    } else {
                        let (b, r, w, _, _) =
                            catalytic::arithmetic_ct_grow(request, geo, width as u64, t as u64)?;
                        (b, r, w)
                    };
                    ("arithmeticCT", t as u64, b, r, tail * calls, w)
                }
                _ => return Err("kick companion construction"),
            };
            driver_claimed += &bound;
            base_by_part[idx] = per_base.checked_mul(calls).ok_or("kick base range")?;
            rot_by_part[idx] = per_rot.checked_mul(calls).ok_or("kick range")?;
            peak = peak.max(ws);
            if kind != "arithmeticCT" {
                non_native_qft[idx] = true;
            }
            changes[fam_name] = json!({
                "kind": kind,
                "parameter": param,
                "width": width,
                "calls": calls,
                "per_call_base": per_base,
                "per_call_rotations": per_rot,
                "bound_units": bound.to_string(),
                "workspace": ws
            });
        } else if q_replaced {
            let allowance = if q["target"] == "approximate" {
                let txt = q["max_error"]
                    .as_str()
                    .ok_or("kick companion construction")?;
                scale.allowance(txt)?
            } else {
                BigUint::zero()
            };
            let (depth, err) = scale.band_depth(width, calls, &allowance);
            if depth < 2 || &err * calls > allowance {
                return Err("kick companion construction");
            }
            let k = depth - 1;
            let cat = q["backend"] == "catalytic";
            let (kind, per_base, per_rot, ws, cat_w) = if cat {
                let ands = (k * (2 * width - k - 1)) as u64;
                ("merged", 4 * ands, 0u64, (2 * k) as u64, depth as u64)
            } else {
                let c = precision::ladder(width, k);
                ("banded", c.base, c.rot, 1u64, 0u64)
            };
            family_claimed += &allowance;
            base_by_part[idx] = per_base.checked_mul(calls).ok_or("kick base range")?;
            rot_by_part[idx] = per_rot.checked_mul(calls).ok_or("kick range")?;
            companion_catalyst = companion_catalyst.max(cat_w);
            peak = peak.max(ws);
            non_native_qft[idx] = true;
            changes[fam_name] = json!({
                "kind": kind,
                "parameter": k,
                "width": width,
                "calls": calls,
                "per_call_base": per_base,
                "per_call_rotations": per_rot,
                "bound_units": (err * calls).to_string(),
                "reserved_units": allowance.to_string(),
                "workspace": ws
            });
        }
    }

    // 2. Apply catalytic phase_product steps on any non-kicked step (grow only).
    for (idx, step) in [(0usize, 1u8), (1, 5), (2, 2), (3, 4)] {
        let key = roles[idx];
        if phases[key]["backend"] != "catalytic" {
            continue;
        }
        if internal {
            return Err("kick companion construction");
        }
        let amount = phases[key]["max_error"]
            .as_str()
            .ok_or("kick companion construction")?;
        let allowance = scale.allowance(amount)?;
        let cutoff = phases[key].get("max_leaf_bits").and_then(Value::as_u64);
        let calls = count(&parts[idx]["count"])?;
        let mut change = if matches!(step, 1 | 5) {
            let (leaves, rounds) = native_rounds::factors(request, geo, &parts[idx], step).map_err(
                |e| {
                    if e.starts_with(census_budget::EXCEEDED) {
                        "census_budget_exceeded"
                    } else {
                        "controlled_census_scope"
                    }
                },
            )?;
            if rounds.len() as u64 != calls {
                return Err("controlled binding");
            }
            catalytic::controlled(geo, &leaves, &rounds, amount, cutoff)?
        } else {
            let leaves = native_grow::leaves(request, geo, &parts[idx], step).map_err(|e| {
                if e.starts_with(census_budget::EXCEEDED) {
                    "census_budget_exceeded"
                } else if e.contains("time limit") {
                    "component_timeout"
                } else {
                    "grow leaf expansion"
                }
            })?;
            catalytic::choose(geo, &leaves, calls, amount, cutoff)?
        };
        let initial = base_by_part[idx];
        let shell = change["shell_delta"]
            .as_i64()
            .ok_or("kick companion construction")?;
        let adds = count(&change["ands"])?
            .checked_mul(4)
            .ok_or("kick base range")?;
        let new_base = initial
            .checked_add_signed(shell)
            .and_then(|n| n.checked_add(adds))
            .ok_or("kick base range")?;
        let removed = count(&change["rotations_removed"])?;
        let new_rot = rot_by_part[idx]
            .checked_sub(removed)
            .ok_or("too many replacements")?;
        let ws = count(&parts[idx]["phase_extra"])?
            .checked_add(count(&change["leaf_qubits"])?)
            .ok_or("workspace range")?;
        let w = count(&change["W"])?;
        cat_step_claimed += &allowance;
        companion_catalyst = companion_catalyst.max(w);
        peak = peak.max(ws);
        base_by_part[idx] = new_base;
        rot_by_part[idx] = new_rot;
        change["old_base"] = json!(initial);
        change["new_base"] = json!(new_base);
        change["workspace"] = json!(ws);
        change["calculation"] = json!("dynamic_rational_grid");
        changes[key] = change;
    }

    let companion_claimed = &driver_claimed + &family_claimed + &cat_step_claimed;
    if companion_claimed >= pool {
        return Err("kick_accounting");
    }
    let avail = &pool - &companion_claimed;
    let r_pre: u64 = rot_by_part.iter().sum();
    if r_pre == 0 {
        return Err("kick range");
    }
    // Screen kicks against the available pool share per remaining pre-kick rotation.
    let eps_elig = binary64(&avail, &(&scale.unit * r_pre), false)?;
    let rate_elig = (3.075 * (1.0 / eps_elig).log2() + 0.86).max(1.0);
    // For internal-borrow kicks on a carved pool, scale budget_rotations so
    // each removed rotation's rounding error fits inside avail / (2 * r_pre).
    let eff_rot_internal: u64 = if internal {
        let ratio_ceil = (&pool + &avail - 1u32) / &avail;
        let factor = ratio_ceil.to_u64().ok_or("kick range")?.max(1);
        r_pre.checked_mul(factor).ok_or("kick range")?
    } else {
        r_pre
    };

    // 3. Apply selective kicks on kick-selected steps.
    let mut sum = Counts::default();
    let mut selected = Vec::new();
    let mut steps_out = json!({});
    let mut kick_removed_internal = 0u64;
    for (idx, step) in [(0usize, 1u8), (1, 5), (2, 2), (3, 4)] {
        let key = roles[idx];
        if phases[key]["backend"] != "selective_kick" {
            continue;
        }
        let cap = u32::try_from(count(&phases[key]["max_gradient_bits"])?).map_err(|_| "cap")?;
        if !(4..=MAX_BITS).contains(&cap) {
            return Err("invalid cap");
        }
        let calls = count(&parts[idx]["count"])?;
        let step_sites = rot_by_part[idx];
        let (terms, leaves_per_call, min_res, taps_per_call) = if internal {
            if idx < 2 {
                let x = if step == 1 { dm.data } else { dm.carry } as u32;
                let (t, ccp, _) = internal_ctrl::screen_internal_controlled(
                    request,
                    geo,
                    x,
                    dm.work as u32,
                    step,
                    true,
                    cap,
                    step_sites,
                    eff_rot_internal,
                    rate_elig,
                )?;
                kick_removed_internal = kick_removed_internal
                    .checked_add(t.removed())
                    .ok_or("too many replacements")?;
                (t, None, None, Some(ccp))
            } else {
                let taps = native_taps::stream(request, geo, &parts[idx], step)
                    .map_err(|_| "internal tap expansion")?;
                let bins = classify::internal(taps, step_sites / calls, eff_rot_internal, rate_elig)?;
                let t = classify_step(&bins, cap, calls)?;
                kick_removed_internal = kick_removed_internal
                    .checked_add(t.removed())
                    .ok_or("too many replacements")?;
                (t, None, None, Some(bins.sites / 3))
            }
        } else if idx < 2 {
            // Grow controlled step 1 or 5: screen against eff_rot_grow so eps <= eps_elig.
            let eff_rot_grow = ((POOL / eps_elig).ceil() as u64).max(r_pre);
            let bins =
                native_controlled::bins(request, geo, &parts[idx], step, eff_rot_grow, rate_elig)
                    .map_err(|reason| {
                        if reason.starts_with(census_budget::EXCEEDED) {
                            "census_budget_exceeded"
                        } else if reason.contains("time limit") || reason.contains("work limit") {
                            "component_timeout"
                        } else {
                            "controlled_census_scope"
                        }
                    })?;
            let record = &bins[cap.to_string()];
            let sites = count(&record["sites"])?;
            let leaves = count(&record["leaves"])?;
            if sites != step_sites || leaves % calls != 0 {
                return Err("controlled binding");
            }
            let t = Counts {
                identities: count(&record["identities"])?,
                exact: count(&record["exact"])?,
                kicks: count(&record["kicks"])?,
                kicking_leaves: count(&record["kicking_leaves"])?,
                charge: count(&record["charge"])?,
                saving: count(&record["saving"])?,
                deviation: record["deviation"]
                    .as_f64()
                    .ok_or("missing controlled deviation")?,
                widest: (count(&record["widest"][0])?, count(&record["widest"][1])?),
                gradient: u32::try_from(count(&record["gradient"])?).map_err(|_| "gradient")?,
                ..Counts::default()
            };
            (t, Some(leaves / calls), None, None)
        } else {
            let leaves = native_grow::leaves(request, geo, &parts[idx], step).map_err(|e| {
                if e.starts_with(census_budget::EXCEEDED) {
                    "census_budget_exceeded"
                } else if e.contains("time limit") {
                    "component_timeout"
                } else {
                    "grow leaf expansion"
                }
            })?;
            let bins = classify::grow(leaves, step_sites / calls, eps_elig, rate_elig)?;
            let t = classify_step(&bins, cap, calls)?;
            let mr = (bins.minimum != u64::MAX).then_some(bins.minimum);
            (t, Some(bins.leaves), mr, None)
        };

        rot_by_part[idx] = rot_by_part[idx]
            .checked_sub(terms.removed())
            .ok_or("too many replacements")?;
        if terms.saving > base_by_part[idx] {
            return Err("invalid shell credit");
        }
        base_by_part[idx] = base_by_part[idx]
            .checked_sub(terms.saving)
            .and_then(|n| n.checked_add(terms.charge))
            .ok_or("kick base range")?;
        steps_out[key] = json!({
            "maxGradientBits": cap,
            "calls": calls,
            "leavesPerCall": leaves_per_call,
            "controlled": idx < 2,
            "retainedControlT": if idx < 2 {
                if internal { 8 * (step_sites / 5) } else { 4 * step_sites }
            } else { 0 },
            "bitsPerCall": step_sites / calls,
            "identityTurns": terms.identities,
            "exactShortTurns": terms.exact,
            "nearGridKicks": terms.kicks - terms.exact,
            "nonzeroUnderflow": terms.underflow,
            "kicks": terms.kicks,
            "keptRotations": rot_by_part[idx],
            "kickingLeaves": terms.kicking_leaves,
            "widestKickBits": terms.gradient,
            "minResolution": min_res,
            "tapsPerCall": taps_per_call,
            "kickT": terms.charge,
            "shellDeltaT": -(terms.saving as i128),
            "deviation": terms.deviation
        });
        selected.push((idx, terms));
        sum.add(&terms, 1)?;
    }
    if selected.is_empty() {
        return Err("no selected steps");
    }

    // 4. Unified error budget and shared gradient preparation.
    let kept: u64 = rot_by_part.iter().sum();
    let total_base: u64 = base_by_part.iter().sum();
    let g_kick = u64::from(sum.gradient);
    let g_total = g_kick.max(companion_catalyst);

    let kick_dev_units = if internal {
        if kick_removed_internal == 0 {
            BigUint::zero()
        } else {
            let denom = BigUint::from(400u64) * BigUint::from(eff_rot_internal);
            let num = BigUint::from(kick_removed_internal) * &scale.unit;
            (&num + (&denom - 1u32)) / denom
        }
    } else {
        deviation_to_units(sum.deviation, &scale.unit)?
    };
    if kick_dev_units >= avail {
        return Err("negative kick remainder");
    }
    let after_kick = &avail - &kick_dev_units;
    let prep_units = if g_total >= 4 {
        (&pool / 10u32).min(&after_kick / 2u32)
    } else {
        BigUint::zero()
    };
    let synthesis_units = &after_kick - &prep_units;
    if kept > 0 && synthesis_units.is_zero() {
        return Err("negative kick remainder");
    }

    let global = plan["residual_rotations"]
        .as_str()
        .ok_or("missing residual method")?;
    let (prep_t, prep_precision) = prep_cost(g_total, &prep_units, &scale.unit, global)?;
    let (eps_down, nearest, direct_opt, rs_rate) = if kept > 0 {
        let den = &scale.unit * kept;
        let down = binary64(&synthesis_units, &den, false)?;
        let near = binary64(&synthesis_units, &den, true)?;
        let dir = direct_rate(&synthesis_units, &den);
        let rs = price_method("ross_selinger", down, near, dir)?;
        (Some(down), near, dir, rs)
    } else {
        (None, 0.0, None, 0.0)
    };

    // 5. Attribute surviving rotations across all 9 roles.
    let mut sites_out = json!({});
    let mut owners = json!({});
    let mut rotation_t = 0.0f64;
    let mut channel = g_total >= 4 && matches!(global, "fallback" | "mixed_fallback");
    let mut expected = g_total >= 4 && global != "ross_selinger";
    for (i, role) in roles.iter().copied().enumerate() {
        let n = rot_by_part[i];
        sites_out[role] = json!(n);
        if role == "own" {
            continue;
        }
        let (name, owner) = if role == "feedback" {
            (global, "residual")
        } else if phases[role]["backend"] == "selective_kick" {
            if let Some(leaf) = sub["submitted_phase_leaf"]["method"].as_str() {
                (leaf, "leaf")
            } else {
                (global, "residual")
            }
        } else if phases[role]["backend"] == "catalytic" {
            (global, "residual")
        } else if role.starts_with("step") {
            let step = &plan["phase_product"][role];
            (
                step["selection"].as_str().ok_or("step method")?,
                step["source"].as_str().ok_or("step owner")?,
            )
        } else if non_native_qft[i] {
            if let Some(rb) = qft_design[role].get("rotation_backend").and_then(Value::as_str) {
                (rb, "site")
            } else {
                (global, "residual")
            }
        } else {
            let family = &plan["qft"][role];
            if let Some(tw) = family["native_twiddles_if_present"].as_str() {
                (tw, family["twiddle_source"].as_str().unwrap_or("residual"))
            } else if let Some(rb) = qft_design[role].get("rotation_backend").and_then(Value::as_str)
            {
                (rb, "site")
            } else if let Some(leaf) = sub["submitted_phase_leaf"]["method"].as_str() {
                (leaf, "leaf")
            } else {
                (global, "residual")
            }
        };
        let price = if n == 0 {
            0.0
        } else {
            price_method(name, eps_down.unwrap(), nearest, direct_opt)?
        };
        let uses_channel = n > 0 && matches!(name, "fallback" | "mixed_fallback");
        channel |= uses_channel;
        expected |= n > 0 && name != "ross_selinger";
        rotation_t += n as f64 * price;
        owners[role] = json!({
            "rotations": n,
            "method": name,
            "owner": owner,
            "rate": price,
            "channel_here": uses_channel
        });
        if internal && uses_channel {
            let existing = changes
                .get(role)
                .and_then(|c| c["workspace"].as_u64())
                .unwrap_or(0);
            let extra = if matches!(role, "data" | "work" | "scratch" | "exponent") {
                if non_native_qft[i] {
                    existing.max(2)
                } else {
                    3
                }
            } else {
                1
            };
            let live = existing.max(extra);
            if changes.get(role).is_some() {
                changes[role]["workspace"] = json!(live);
            } else {
                changes[role] = json!({"kind": "channel", "workspace": live});
            }
            peak = peak.max(live);
        }
    }

    // 6. Charge kick workspaces (sharing the g_total resident gradient).
    let mut charges = json!({});
    for (idx, terms) in selected {
        if terms.kicks == 0 {
            continue;
        }
        let (n, z) = terms.widest;
        let extra = if internal {
            g_kick
                .saturating_sub(1)
                .max(u64::from(owners[roles[idx]]["channel_here"] == true))
        } else if idx < 2 {
            if n > forshor_schema::geometry::limits::MAX_LEAF_WIDTH || z == 0 || z > n || !(1..=32).contains(&g_kick) {
                return Err("controlled workspace");
            }
            method_rules::controlled_extra(n as u32, z as u32, g_kick as u32)
        } else {
            n + (2 * z + 1).max(g_kick.saturating_sub(2))
        };
        let initial = if internal {
            0
        } else {
            count(&parts[idx]["phase_extra"])?
        };
        let live = initial.checked_add(extra).ok_or("workspace range")?;
        peak = peak.max(live);
        changes[roles[idx]] = json!({
            "kind": "selective_kick",
            "workspace": live,
            "phase_floor": initial,
            "widest_leaf": [n, z]
        });
        // Only emit `placement` when resident == g_kick <= 32 so allocation::settle's
        // controlled_peak check applies to pure <=32-bit gradient runs.
        if !internal && (idx >= 2 || (g_total == g_kick && g_total <= 32)) {
            changes[roles[idx]]["placement"] = parts[idx]["placement"].clone();
            changes[roles[idx]]["nominal_extra"] = parts[idx]["nominal_extra"].clone();
            changes[roles[idx]]["selected_extra"] = parts[idx]["selected_extra"].clone();
        }
        charges[["phase0", "phase7", "phase3", "phase6"][idx]] = json!(extra);
    }

    let q = method_rules::peak(
        registers,
        registers,
        peak,
        g_total + u64::from(!internal && channel),
    )
    .ok_or("workspace range")?;
    let total_t = total_base as f64 + rotation_t + prep_t;
    if !total_t.is_finite() || total_t <= 0.0 {
        return Err("kick total range");
    }

    let phase_units = &cat_step_claimed + &kick_dev_units;
    let budget = json!({
        "delta": "1e-2",
        "pool": "1/200",
        "denominator": scale.unit.to_string(),
        "cut_units": driver_claimed.to_string(),
        "family_units": family_claimed.to_string(),
        "phase_units": phase_units.to_string(),
        "catalytic_step_units": cat_step_claimed.to_string(),
        "kick_deviation_units": kick_dev_units.to_string(),
        "prep_units": prep_units.to_string(),
        "synthesis_units": synthesis_units.to_string(),
        "per_use_down": eps_down,
        "prep_precision": prep_precision,
        "eligibility_method": "ross_selinger",
        "eligibility_eps": eps_elig,
        "deviation": sum.deviation
    });

    Ok(json!({
        "Q": q,
        "T": total_t,
        "T_kind": if expected { "expected" } else { "deterministic" },
        "base_T": total_base,
        "delta": "1e-2",
        "rotations": kept,
        "rate": if expected { None } else { Some(rs_rate) },
        "eligibility_rate": rate_elig,
        "prep_T": prep_t,
        "residual_sites": sites_out,
        "registers": registers,
        "readout": reference["readout"],
        "channel_ancilla": u64::from(channel),
        "catalyst": g_total,
        "changes": changes,
        "attribution": {
            "steps": steps_out,
            "methods": owners,
            "charges": charges,
            "gradientBits": g_total,
            "kickGradientBits": g_kick,
            "companionCatalystBits": companion_catalyst,
            "gradientQubits": g_total,
            "nativePeak": reference["peak_extra"],
            "chargedPeak": peak,
            "baseQubits": reference["Q"],
            "baseT": reference["T"],
            "kicks": sum.kicks,
            "identityTurns": sum.identities,
            "exactShortTurns": sum.exact,
            "nearGridKicks": sum.kicks - sum.exact,
            "kickingLeaves": sum.kicking_leaves,
            "rotationsSaved": sum.removed(),
            "rotationsKept": kept,
            "kickT": sum.charge,
            "shellDeltaT": -(sum.saving as i128),
            "prepT": prep_t,
            "prepRotations": g_total.saturating_sub(3)
        },
        "budget": budget,
        "assumptions": {
            "rule": "selective-kick with companion QFT/driver/catalytic-step constructions",
            "scope": "one scratch-template run; one shared persistent catalyst; one 1/200 error pool",
            "workspace": if internal {
                "J5 serial carry-only parity shifts plus companion windows"
            } else {
                "#397 live window peak across kick and companion sites plus channel"
            }
        }
    }))
}

fn parse_hybrid_with_kicks<'a>(
    sub: &'a Value,
    scale: &Scale,
) -> Result<(Selection<'a>, BTreeMap<&'static str, u32>)> {
    if sub["submitted_comparator"] != "HRS-PP-hybrid" {
        return Err("kick companion construction");
    }
    let obj = sub.as_object().ok_or("kick companion construction")?;
    if obj.keys().any(|k| {
        !matches!(
            k.as_str(),
            "submitted_comparator"
                | "submitted_readout"
                | "submitted_hybrid_step3"
                | "submitted_scaled_catalytic_route"
                | "submitted_hybrid_approx_ct"
                | "submitted_aqft_driver"
                | "submitted_phase_leaf"
                | "submitted_full_run"
        )
    }) {
        return Err("kick companion construction");
    }
    let measured = match sub.get("submitted_readout") {
        None => false,
        Some(v) if v == "coherent" => false,
        Some(v) if v == "semiclassical" => true,
        _ => return Err("kick companion construction"),
    };
    let flag = match sub.get("submitted_hybrid_step3") {
        None => false,
        Some(v) if v == "flag_carry" => true,
        _ => return Err("kick companion construction"),
    };
    let route = match sub.get("submitted_scaled_catalytic_route") {
        None => "A",
        Some(v) => match v.as_str() {
            Some(r @ ("B-Y" | "B-ext" | "B-pp")) => r,
            _ => return Err("kick companion construction"),
        },
    };
    let mut cuts = BTreeMap::new();
    if let Some(body) = sub.get("submitted_hybrid_approx_ct") {
        let map = body.as_object().ok_or("kick companion construction")?;
        if body["schema"] != "forshor.hybrid-approx-ct/v2" || map.len() < 2 {
            return Err("kick companion construction");
        }
        for (slot, v) in map {
            if slot == "schema" {
                continue;
            }
            let work_data = matches!(slot.as_str(), "t1" | "t2" | "t5");
            if !work_data && !matches!(slot.as_str(), "wide" | "carry" | "accum" | "low") {
                return Err("kick companion construction");
            }
            let key = if v["cut"] == "classic" && v.get("m").is_some() {
                "m"
            } else {
                "t"
            };
            let t = usize::try_from(count(&v[key])?).map_err(|_| "kick companion construction")?;
            if t == 0 {
                return Err("kick companion construction");
            }
            let choice = match v["cut"].as_str() {
                Some("leading_bit") if work_data => Cut::Direct(t),
                Some("classic") if work_data => Cut::Classic(t),
                Some("truncated") => Cut::Arithmetic(t),
                _ => return Err("kick companion construction"),
            };
            cuts.insert(slot.as_str(), choice);
        }
    }
    if let Some(driver) = sub.get("submitted_aqft_driver") {
        let map = driver.as_object().ok_or("kick companion construction")?;
        if driver["schema"] != "forshor.aqft-driver/v1" || map.len() < 2 {
            return Err("kick companion construction");
        }
        for (role, v) in map {
            let slots: &[&str] = match role.as_str() {
                "schema" => continue,
                "work" => &["t1", "t5"],
                "dataCarry" => &["t2"],
                _ => return Err("kick companion construction"),
            };
            let choice = match v["choice"].as_str() {
                Some("classic") => {
                    let m = usize::try_from(count(&v["m"])?)
                        .map_err(|_| "kick companion construction")?;
                    Cut::Classic(m)
                }
                Some("directCT") => {
                    let t = usize::try_from(count(&v["t"])?)
                        .map_err(|_| "kick companion construction")?;
                    Cut::Direct(t)
                }
                Some("arithmeticCT") => {
                    let t = usize::try_from(count(&v["t"])?)
                        .map_err(|_| "kick companion construction")?;
                    Cut::Arithmetic(t)
                }
                _ => return Err("kick companion construction"),
            };
            for &slot in slots {
                if cuts.insert(slot, choice).is_some() {
                    return Err("kick companion construction");
                }
            }
        }
    }
    let mut out = Selection {
        measured,
        flag,
        route,
        global: None,
        leaf: None,
        signed: false,
        methods: BTreeMap::new(),
        phases: BTreeMap::new(),
        cuts,
        families: BTreeMap::new(),
    };
    if let Some(leaf) = sub.get("submitted_phase_leaf") {
        if leaf["schema"] != "forshor.phase-leaf/v1" {
            return Err("kick companion construction");
        }
        match leaf["form"].as_str() {
            Some("rotations") => out.leaf = Some(method_name(&leaf["method"])?),
            Some("signed_product") => out.signed = true,
            _ => return Err("kick companion construction"),
        }
    }
    let mut kick_caps = BTreeMap::new();
    let design = &sub["submitted_full_run"]["design"];
    if let Some(syn) = design.get("synthesis") {
        out.global = Some(method_name(&syn["global"])?);
    }
    if let Some(steps) = design.get("phase_product").and_then(Value::as_object) {
        for (name, step) in steps {
            let static_name: &'static str = match name.as_str() {
                "step1" => "step1",
                "step2" => "step2",
                "step4" => "step4",
                "step5" => "step5",
                _ => return Err("kick companion construction"),
            };
            if step["backend"] == "selective_kick" {
                let cap =
                    u32::try_from(count(&step["max_gradient_bits"])?).map_err(|_| "cap")?;
                let num = match static_name {
                    "step1" => 1,
                    "step2" => 2,
                    "step4" => 4,
                    _ => 5,
                };
                if !method_rules::kick_ok(num, cap) {
                    return Err("invalid cap");
                }
                kick_caps.insert(static_name, cap);
            } else if step["backend"] == "catalytic" {
                if static_name == "step4" {
                    return Err("kick companion construction");
                }
                let text = step["max_error"]
                    .as_str()
                    .ok_or("kick companion construction")?;
                let allowance = scale.allowance(text)?;
                let cutoff = step.get("max_leaf_bits").and_then(Value::as_u64);
                out.phases.insert(
                    static_name,
                    PhaseStep {
                        text,
                        allowance,
                        cutoff,
                    },
                );
            } else {
                out.methods
                    .insert(static_name, method_name(&step["backend"])?);
            }
        }
    }
    if let Some(qft) = design.get("qft").and_then(Value::as_object) {
        for (name, v) in qft {
            let fam: &'static str = match name.as_str() {
                "data" => "data",
                "work" => "work",
                "comparator" => "comparator",
                "exponent" if !measured => "exponent",
                _ => return Err("kick companion construction"),
            };
            let mut size = v.as_object().ok_or("kick companion construction")?.len();
            if let Some(rot) = v.get("rotation_backend") {
                out.methods.insert(fam, method_name(rot)?);
                size -= 1;
                if size == 0 {
                    continue;
                }
            }
            let catalytic = match v["backend"].as_str() {
                Some("catalytic") => true,
                Some("ross_selinger") => false,
                _ => return Err("kick companion construction"),
            };
            let allowance = match v["target"].as_str() {
                Some("exact") if size == 2 => BigUint::zero(),
                Some("approximate") if size == 3 => scale.allowance(
                    v["max_error"]
                        .as_str()
                        .ok_or("kick companion construction")?,
                )?,
                _ => return Err("kick companion construction"),
            };
            if catalytic || !allowance.is_zero() {
                out.families.insert(
                    fam,
                    Family {
                        catalytic,
                        allowance,
                    },
                );
            }
        }
    }
    Ok((out, kick_caps))
}

fn split_pair(v: &Value) -> Result<Cost> {
    Ok(Cost {
        base: count(&v[0])?,
        rot: count(&v[1])?,
    })
}

fn is_hybrid_product(slot: &str, source: &Value) -> bool {
    matches!(slot, "load" | "subtract" | "site3" | "site4Low" | "unload")
        || source == "scaled_qft"
        || source.get("qft").is_some()
        || source.get("arithmeticCT").is_some()
}

/// Selective kick on default (`grow`) arithmetic beside the HRS-PP-hybrid comparator.
pub fn derive_hybrid(
    binding: &Value,
    geo: &OrderFindingGeometry,
    _reference: &Value,
    _plan: &Value,
) -> Result<Value> {
    let dm = &Dims::new(geo);
    let request = &binding["request"];
    let sub = &binding["submitted"];
    if request["overflow"] != "grow" {
        return Err("controlled_internal_scope");
    }
    let scale = scale_4398(geo);
    let pool = &scale.unit / 200u32;
    let (options, kick_caps) = parse_hybrid_with_kicks(sub, &scale)?;
    if kick_caps.is_empty() {
        return Err("no selected steps");
    }

    let mut sites = catalytic::hybrid_grow_census(request, geo)?;
    if options.signed && !options.measured && !options.families.contains_key("exponent") {
        let full = catalytic::arithmetic_ct_grow(request, geo, dm.x, dm.x)?;
        sites["signed"]["exponent"] = json!([full.3, full.4]);
    }
    sites["cuts"] = json!({});
    for (slot, cut) in &options.cuts {
        if let Cut::Arithmetic(t) = cut {
            let width = match *slot {
                "wide" => dm.data + 2,
                "t2" | "carry" | "accum" => dm.data + 1,
                _ => dm.work,
            };
            let charge = catalytic::arithmetic_ct_grow(request, geo, width as u64, *t as u64)?;
            sites["cuts"][t.to_string()][width.to_string()] = json!(charge);
            let member = match *slot {
                "t1" => "qft1",
                "t2" => "qft2",
                "t5" => "qft5",
                "wide" => "cmpWide",
                "carry" => "cmpCarry",
                "accum" => "cmpAccum",
                "low" => "cmpLow",
                _ => return Err("kick companion construction"),
            };
            sites["signed"][member] = json!([charge.3, charge.4]);
        }
    }

    struct SlotEntry {
        slot: &'static str,
        role: &'static str,
        calls: u64,
        total_base: u64,
        total_rot: u64,
        per_call_base: Option<u64>,
        per_call_rot: u64,
        workspace: u64,
        source: Value,
        signed_done: bool,
    }

    let mut entries: Vec<SlotEntry> = Vec::new();
    let mut peak = 0u64;
    let mut hybrid_catalyst = 0u64;
    let mut cut_units = BigUint::zero();
    let mut cat_step_units = BigUint::zero();
    let mut phase_changes = Map::new();

    // 1. Phase product steps (load/step1, subtract/step2, site4Low/step4, unload/step5).
    for (slot, role, step, repeats) in [
        ("load", "step1", 1u8, 1u64),
        ("subtract", "step2", 2, 1),
        ("site4Low", "step4", 4, 4),
        ("unload", "step5", 5, 1),
    ] {
        let native = split_pair(&sites["extra"][slot])?;
        let slot_peak = count(&sites["peak"][slot])?;
        let calls = dm.x * repeats;
        let mut source = json!({"hybrid_pool_caps": sites["pool_caps"]});
        if let Some(choice) = options.phases.get(role) {
            let pl = &sites["placements"][slot];
            let site_name = if matches!(step, 1 | 5) {
                "cphase_product"
            } else {
                "phase_product"
            };
            let syn_part = json!({
                "site": format!("balanced_{site_name}"),
                "xw": pl["xw"],
                "zw": pl["zw"],
                "count": dm.x,
                "base": native.base * dm.x,
                "rotations": native.rot * dm.x,
                "expansion": [{
                    "site": site_name,
                    "xw": pl["ex_x"],
                    "zw": pl["ex_z"],
                    "count": 1
                }]
            });
            let mut change = if matches!(step, 1 | 5) {
                let (leaves, rounds) =
                    native_rounds::factors(request, geo, &syn_part, step).map_err(|e| {
                        if e.starts_with(census_budget::EXCEEDED) {
                            "census_budget_exceeded"
                        } else if e.contains("time limit") {
                            "component_timeout"
                        } else {
                            "controlled_census_scope"
                        }
                    })?;
                catalytic::controlled(geo, &leaves, &rounds, choice.text, choice.cutoff)?
            } else {
                let leaves = native_grow::leaves(request, geo, &syn_part, step).map_err(|e| {
                    if e.starts_with(census_budget::EXCEEDED) {
                        "census_budget_exceeded"
                    } else if e.contains("time limit") {
                        "component_timeout"
                    } else {
                        "grow leaf expansion"
                    }
                })?;
                catalytic::choose(geo, &leaves, dm.x, choice.text, choice.cutoff)?
            };
            let shell = change["shell_delta"]
                .as_i64()
                .ok_or("kick companion construction")?;
            let rows_t = count(&change["ands"])?
                .checked_mul(4)
                .ok_or("kick base range")?;
            let total_base = (native.base * dm.x)
                .checked_add_signed(shell)
                .and_then(|n| n.checked_add(rows_t))
                .ok_or("kick base range")?;
            let total_rot = (native.rot * dm.x)
                .checked_sub(count(&change["rotations_removed"])?)
                .ok_or("too many replacements")?;
            let ws = slot_peak
                .checked_add(count(&change["leaf_qubits"])?)
                .ok_or("workspace range")?;
            hybrid_catalyst = hybrid_catalyst.max(count(&change["W"])?);
            cat_step_units += &choice.allowance;
            peak = peak.max(ws);
            source["catalytic_step"] = json!(role);
            change["workspace"] = json!(ws);
            phase_changes.insert(role.to_string(), change);
            entries.push(SlotEntry {
                slot,
                role,
                calls: dm.x,
                total_base,
                total_rot,
                per_call_base: (step == 2).then_some(total_base / dm.x),
                per_call_rot: total_rot / dm.x,
                workspace: ws,
                source,
                signed_done: true,
            });
        } else {
            peak = peak.max(slot_peak);
            entries.push(SlotEntry {
                slot,
                role,
                calls,
                total_base: native.base * calls,
                total_rot: native.rot * calls,
                per_call_base: Some(native.base),
                per_call_rot: native.rot,
                workspace: slot_peak,
                source,
                signed_done: false,
            });
        }
    }

    // 2. Fixed hybrid skeleton slots: site3, toffoli, gradient, cmpLowM.
    let site3 = split_pair(&sites["extra"]["site3"])?;
    let site3_peak = count(&sites["peak"]["site3"])?;
    peak = peak.max(site3_peak);
    entries.push(SlotEntry {
        slot: "site3",
        role: "site3",
        calls: dm.x,
        total_base: site3.base * dm.x,
        total_rot: site3.rot * dm.x,
        per_call_base: Some(site3.base),
        per_call_rot: site3.rot,
        workspace: site3_peak,
        source: json!("PP(2,2050)"),
        signed_done: false,
    });
    let gradients = if options.flag { 1u64 } else { 2u64 };
    entries.push(SlotEntry {
        slot: "toffoli",
        role: "rest",
        calls: 2 * dm.x,
        total_base: 8 * dm.x,
        total_rot: 0,
        per_call_base: Some(4),
        per_call_rot: 0,
        workspace: 0,
        source: json!("skeleton"),
        signed_done: true,
    });
    entries.push(SlotEntry {
        slot: "gradient",
        role: "rest",
        calls: gradients * dm.x,
        total_base: gradients * dm.x,
        total_rot: gradients * dm.x * (dm.data - 1),
        per_call_base: Some(1),
        per_call_rot: dm.data - 1,
        workspace: 0,
        source: json!("odd modulus"),
        signed_done: true,
    });

    // cmpLowM (scaled comparator member).
    let work_qft = split_pair(&sites["extra"]["work"])?;
    let data_qft = split_pair(&sites["extra"]["data"])?;
    let wide_qft = split_pair(&sites["extra"]["cmpWide"])?;
    let exp_qft = split_pair(&sites["extra"]["exponent"])?;
    let cmp_low_m_peak = count(&sites["peak"]["cmpLowM"])?;
    if options.route == "A"
        && !options
            .families
            .get("comparator")
            .is_some_and(|f| f.catalytic)
    {
        peak = peak.max(cmp_low_m_peak);
        entries.push(SlotEntry {
            slot: "cmpLowM",
            role: "comparator",
            calls: 2 * dm.x,
            total_base: work_qft.base * 2 * dm.x,
            total_rot: work_qft.rot * 2 * dm.x,
            per_call_base: Some(work_qft.base),
            per_call_rot: work_qft.rot,
            workspace: cmp_low_m_peak,
            source: json!("scaled_qft"),
            signed_done: false,
        });
    } else {
        let adder = legacy_shared::scaled_member::declared_adder(request).map_err(|_| "kick companion construction")?;
        let (ands, ws) = legacy_shared::scaled_member::cost(options.route, dm.work, adder)
            .ok_or("kick companion construction")?;
        hybrid_catalyst = hybrid_catalyst.max(dm.work);
        peak = peak.max(cmp_low_m_peak).max(ws);
        entries.push(SlotEntry {
            slot: "cmpLowM",
            role: "comparator",
            calls: 2 * dm.x,
            total_base: 4 * ands * 2 * dm.x,
            total_rot: 0,
            per_call_base: Some(4 * ands),
            per_call_rot: 0,
            workspace: ws,
            source: json!({"scaled": options.route, "adder": adder.id()}),
            signed_done: true,
        });
    }

    // 3. Hybrid QFT transform slots.
    let mut tf_specs: Vec<(&'static str, &'static str, &'static str, usize, u64, Cost)> = vec![
        ("qft1", "work", "t1", dm.work as usize, dm.x, work_qft),
        ("qft2", "data", "t2", dm.data as usize + 1, 2 * dm.x, data_qft),
        (
            "cmpWide",
            "comparator",
            "wide",
            dm.data as usize + 2,
            gradients * 2 * dm.x,
            wide_qft,
        ),
        ("cmpCarry", "comparator", "carry", dm.data as usize + 1, 2 * dm.x, data_qft),
        ("cmpAccum", "comparator", "accum", dm.data as usize + 1, 4 * dm.x, data_qft),
        ("cmpLow", "comparator", "low", dm.work as usize, 2 * dm.x, work_qft),
        ("qft5", "work", "t5", dm.work as usize, dm.x, work_qft),
    ];
    if options.measured {
        entries.push(SlotEntry {
            slot: "feedback",
            role: "rest",
            calls: dm.x - 1,
            total_base: 0,
            total_rot: dm.x - 1,
            per_call_base: Some(0),
            per_call_rot: 1,
            workspace: 0,
            source: json!("semiclassical"),
            signed_done: true,
        });
    } else {
        tf_specs.push(("exponent", "exponent", "", (dm.x as usize), 1, exp_qft));
    }

    for &(slot, fam, cut_slot, width, calls, native) in &tf_specs {
        let fam_calls: u64 = tf_specs
            .iter()
            .filter(|t| t.1 == fam && !options.cuts.contains_key(t.2))
            .map(|t| t.4)
            .sum();
        let family = options.families.get(fam);
        let native_ws = count(&sites["peak"][slot])?;
        if let Some(&cut) = options.cuts.get(cut_slot) {
            if family.is_some_and(|f| !f.allowance.is_zero()) {
                return Err("kick companion construction");
            }
            let (cost, tail, ws, mut src) = match cut {
                Cut::Classic(m) => {
                    let (c, tail) = scale.classic(width, m);
                    (c, tail, u64::from(m >= 2), json!({"classic": m}))
                }
                Cut::Direct(t) => {
                    let (c, tail) = scale.direct(width, t);
                    (c, tail, 1u64, json!({"directCT": t}))
                }
                Cut::Arithmetic(t) => {
                    let row = &sites["cuts"][t.to_string()][width.to_string()];
                    let c = Cost {
                        base: count(&row[0])?,
                        rot: count(&row[1])?,
                    };
                    (c, scale.direct(width, t).1, count(&row[2])?, json!({"arithmeticCT": t}))
                }
            };
            let bound = tail * calls;
            src["cut_units"] = json!(bound.to_string());
            cut_units += bound;
            peak = peak.max(ws);
            entries.push(SlotEntry {
                slot,
                role: fam,
                calls,
                total_base: cost.base * calls,
                total_rot: cost.rot * calls,
                per_call_base: Some(cost.base),
                per_call_rot: cost.rot,
                workspace: ws,
                source: src,
                signed_done: false,
            });
        } else if let Some(family) = family {
            let (depth, err) = scale.band_depth(width, fam_calls, &family.allowance);
            if depth < 2 || &err * fam_calls > family.allowance {
                return Err("kick companion construction");
            }
            let k = depth - 1;
            peak = peak.max(native_ws);
            if family.catalytic {
                let ands = (k * (2 * width - k - 1)) as u64;
                let ws = (2 * k) as u64;
                hybrid_catalyst = hybrid_catalyst.max(depth as u64);
                peak = peak.max(ws);
                entries.push(SlotEntry {
                    slot,
                    role: fam,
                    calls,
                    total_base: 4 * ands * calls,
                    total_rot: 0,
                    per_call_base: Some(4 * ands),
                    per_call_rot: 0,
                    workspace: ws,
                    source: json!({"merged_depth": depth, "error_units": (err * calls).to_string()}),
                    signed_done: true,
                });
            } else {
                let c = precision::ladder(width, k);
                let ws = native_ws.max(1);
                peak = peak.max(ws);
                entries.push(SlotEntry {
                    slot,
                    role: fam,
                    calls,
                    total_base: c.base * calls,
                    total_rot: c.rot * calls,
                    per_call_base: Some(c.base),
                    per_call_rot: c.rot,
                    workspace: ws,
                    source: json!({"band_depth": depth, "error_units": (err * calls).to_string()}),
                    signed_done: true,
                });
            }
        } else {
            peak = peak.max(native_ws);
            entries.push(SlotEntry {
                slot,
                role: fam,
                calls,
                total_base: native.base * calls,
                total_rot: native.rot * calls,
                per_call_base: Some(native.base),
                per_call_rot: native.rot,
                workspace: native_ws,
                source: json!({"qft": width}),
                signed_done: false,
            });
        }
    }

    // 4. Apply signed_product leaf on non-kicked, non-catalytic product slots (if selected).
    let mut signed_saving = 0u64;
    if options.signed {
        for entry in &mut entries {
            if entry.signed_done
                || kick_caps.contains_key(entry.role)
                || !is_hybrid_product(entry.slot, &entry.source)
            {
                continue;
            }
            let prof = &sites["signed"][entry.slot];
            let sav = count(&prof[0])?;
            let extra = count(&prof[1])?;
            let total_sav = sav.checked_mul(entry.calls).ok_or("kick base range")?;
            entry.total_base = entry
                .total_base
                .checked_sub(total_sav)
                .ok_or("invalid shell credit")?;
            if let Some(pcb) = entry.per_call_base.as_mut() {
                *pcb = pcb.checked_sub(sav).ok_or("invalid shell credit")?;
            }
            entry.workspace += extra;
            peak = peak.max(entry.workspace);
            signed_saving += total_sav;
        }
    }

    // 5. Screen and apply selective kicks on kick-selected hybrid steps.
    let family_units: BigUint = options.families.values().map(|f| &f.allowance).sum();
    let pre_claimed = &cut_units + &family_units + &cat_step_units;
    if pre_claimed >= pool {
        return Err("kick_accounting");
    }
    let avail = &pool - &pre_claimed;
    let r_pre: u64 = entries.iter().map(|e| e.total_rot).sum();
    let scale_rot = u64::from(geo.n).div_ceil(2048).max(1).pow(3);
    let max_rot = (((1u64 << 53) / 400).saturating_mul(scale_rot)).min(u64::MAX / 12_800);
    if r_pre == 0 || r_pre > max_rot {
        return Err("kick range");
    }
    let eps_elig = binary64(&avail, &(&scale.unit * r_pre), false)?;
    let rate_elig = (3.075 * (1.0 / eps_elig).log2() + 0.86).max(1.0);
    let eff_rot_ctrl = ((POOL / eps_elig).ceil() as u64).max(r_pre);

    let mut sum = Counts::default();
    let mut kick_steps = json!({});
    let mut kick_windows = Vec::new();
    for (step_key, cap) in &kick_caps {
        let entry = entries
            .iter_mut()
            .find(|e| e.role == *step_key)
            .ok_or("no selected steps")?;
        let slot = entry.slot;
        let pl = &sites["placements"][slot];
        let fits = pl["fits"].as_bool().ok_or("kick_accounting")?;
        let ex_x = count(&pl["ex_x"])?;
        let ex_z = count(&pl["ex_z"])?;
        let per_rot = entry.per_call_rot;
        let per_base = entry.per_call_base.ok_or("kick_accounting")?;
        let (terms, controlled_step) = match *step_key {
            "step1" | "step5" => {
                let step_num = if *step_key == "step1" { 1u8 } else { 5u8 };
                let syn_part = json!({
                    "site": "balanced_cphase_product",
                    "xw": pl["xw"],
                    "zw": pl["zw"],
                    "count": dm.x,
                    "base": entry.total_base,
                    "rotations": entry.total_rot,
                    "expansion": [{
                        "site": "cphase_product",
                        "xw": ex_x,
                        "zw": ex_z,
                        "count": 1
                    }]
                });
                let bins = native_controlled::bins(
                    request,
                    geo,
                    &syn_part,
                    step_num,
                    eff_rot_ctrl,
                    rate_elig,
                )
                .map_err(|reason| {
                    if reason.starts_with(census_budget::EXCEEDED) {
                        "census_budget_exceeded"
                    } else if reason.contains("time limit") || reason.contains("work limit") {
                        "component_timeout"
                    } else {
                        "controlled_census_scope"
                    }
                })?;
                let record = &bins[cap.to_string()];
                if count(&record["sites"])? != entry.total_rot {
                    return Err("controlled binding");
                }
                let t = Counts {
                    identities: count(&record["identities"])?,
                    exact: count(&record["exact"])?,
                    kicks: count(&record["kicks"])?,
                    kicking_leaves: count(&record["kicking_leaves"])?,
                    charge: count(&record["charge"])?,
                    saving: count(&record["saving"])?,
                    deviation: record["deviation"]
                        .as_f64()
                        .ok_or("missing controlled deviation")?,
                    widest: (count(&record["widest"][0])?, count(&record["widest"][1])?),
                    gradient: u32::try_from(count(&record["gradient"])?).map_err(|_| "gradient")?,
                    ..Counts::default()
                };
                (t, true)
            }
            "step2" => {
                let syn_part = json!({
                    "site": "balanced_phase_product",
                    "xw": dm.side,
                    "zw": dm.data + 2,
                    "count": dm.x,
                    "base": entry.total_base,
                    "rotations": entry.total_rot,
                    "expansion": [{
                        "site": "phase_product",
                        "xw": ex_x,
                        "zw": ex_z,
                        "count": 1
                    }]
                });
                let leaves = native_grow::leaves(request, geo, &syn_part, 2).map_err(|e| {
                    if e.starts_with(census_budget::EXCEEDED) {
                        "census_budget_exceeded"
                    } else if e.contains("time limit") {
                        "component_timeout"
                    } else {
                        "grow leaf expansion"
                    }
                })?;
                let bins = classify::grow(leaves, per_rot, eps_elig, rate_elig)?;
                (classify_step(&bins, *cap, dm.x)?, false)
            }
            "step4" => {
                // Hybrid site4Low consists of two pairs per round:
                // P4a (2*dm.x, angle -N / 2^4396 -> same magnitude as step2)
                // and P4b (2*dm.x, angle -1 / 2^4396).
                let syn_part = json!({
                    "site": "balanced_phase_product",
                    "xw": dm.side,
                    "zw": dm.data + 2,
                    "count": dm.x,
                    "base": per_base * dm.x,
                    "rotations": per_rot * dm.x,
                    "expansion": [{
                        "site": "phase_product",
                        "xw": ex_x,
                        "zw": ex_z,
                        "count": 1
                    }]
                });
                let leaves_a = native_grow::leaves(request, geo, &syn_part, 2).map_err(|e| {
                    if e.starts_with(census_budget::EXCEEDED) {
                        "census_budget_exceeded"
                    } else if e.contains("time limit") {
                        "component_timeout"
                    } else {
                        "grow leaf expansion"
                    }
                })?;
                let bins_a = classify::grow(leaves_a, per_rot, eps_elig, rate_elig)?;
                let terms_a = classify_step(&bins_a, *cap, 2 * dm.x)?;

                let x_arg = if fits { dm.side } else { dm.data + 2 };
                let paths = native_grow::signed_paths(request, geo, x_arg, per_rot).map_err(|e| {
                    if e.starts_with(census_budget::EXCEEDED) {
                        "census_budget_exceeded"
                    } else if e.contains("time limit") {
                        "component_timeout"
                    } else {
                        "grow leaf expansion"
                    }
                })?;
                let mut leaves_b = Vec::with_capacity(paths.len());
                for (num, den, mut lx, mut lz, mult) in paths {
                    if !fits && lx < lz {
                        std::mem::swap(&mut lx, &mut lz);
                    }
                    let d = den << (dm.work + dm.data + 1);
                    let a = num.magnitude() % &d;
                    leaves_b.push((BigInt::from(a), d, lx, lz, mult));
                }
                let bins_b = classify::grow(leaves_b, per_rot, eps_elig, rate_elig)?;
                let terms_b = classify_step(&bins_b, *cap, 2 * dm.x)?;

                let mut combined = Counts::default();
                combined.add(&terms_a, 1)?;
                combined.add(&terms_b, 1)?;
                (combined, false)
            }
            _ => return Err("no selected steps"),
        };

        if terms.saving > entry.total_base {
            return Err("invalid shell credit");
        }
        entry.total_base = entry
            .total_base
            .checked_sub(terms.saving)
            .and_then(|n| n.checked_add(terms.charge))
            .ok_or("kick base range")?;
        entry.total_rot = entry
            .total_rot
            .checked_sub(terms.removed())
            .ok_or("too many replacements")?;
        entry.per_call_base = if !controlled_step && entry.total_base % entry.calls == 0 {
            Some(entry.total_base / entry.calls)
        } else {
            None
        };
        entry.per_call_rot = if entry.total_rot % entry.calls == 0 {
            entry.total_rot / entry.calls
        } else {
            0
        };
        entry.source["selective_kick"] = json!(cap);
        kick_steps[*step_key] = json!({
            "slot": slot,
            "maxGradientBits": cap,
            "calls": entry.calls,
            "controlled": controlled_step,
            "identityTurns": terms.identities,
            "exactShortTurns": terms.exact,
            "nearGridKicks": terms.kicks - terms.exact,
            "kicks": terms.kicks,
            "keptRotations": entry.total_rot,
            "widestKickBits": terms.gradient,
            "widestLeaf": [terms.widest.0, terms.widest.1],
            "kickT": terms.charge,
            "shellDeltaT": -(terms.saving as i128),
            "deviation": terms.deviation
        });
        kick_windows.push((slot, controlled_step, terms));
        sum.add(&terms, 1)?;
    }

    let g_kick = u64::from(sum.gradient);
    let g_total = g_kick.max(hybrid_catalyst);
    for (slot, controlled_step, terms) in kick_windows {
        if terms.kicks == 0 {
            continue;
        }
        let (n, z) = terms.widest;
        let extra = if controlled_step {
            if n > forshor_schema::geometry::limits::MAX_LEAF_WIDTH || z == 0 || z > n || !(1..=32).contains(&g_kick) {
                return Err("controlled workspace");
            }
            method_rules::controlled_extra(n as u32, z as u32, g_kick as u32)
        } else {
            n + (2 * z + 1).max(g_kick.saturating_sub(2))
        };
        if let Some(entry) = entries.iter_mut().find(|e| e.slot == slot) {
            entry.workspace = entry
                .workspace
                .checked_add(extra)
                .ok_or("workspace range")?;
            peak = peak.max(entry.workspace);
        }
    }

    // 6. Settle joint error pool and synthesize surviving rotations.
    let kick_dev_units = deviation_to_units(sum.deviation, &scale.unit)?;
    if kick_dev_units >= avail {
        return Err("negative kick remainder");
    }
    let after_kick = &avail - &kick_dev_units;
    let prep_units = if g_total >= 4 {
        (&pool / 10u32).min(&after_kick / 2u32)
    } else {
        BigUint::zero()
    };
    let synthesis_units = &after_kick - &prep_units;
    let kept: u64 = entries.iter().map(|e| e.total_rot).sum();
    let total_base: u64 = entries.iter().map(|e| e.total_base).sum();
    if kept > 0 && synthesis_units.is_zero() {
        return Err("negative kick remainder");
    }

    let global = options.global.unwrap_or("ross_selinger");
    let (prep_t, prep_precision) = prep_cost(g_total, &prep_units, &scale.unit, global)?;
    let (eps_down, nearest, direct_opt) = if kept > 0 {
        let den = &scale.unit * kept;
        (
            Some(binary64(&synthesis_units, &den, false)?),
            binary64(&synthesis_units, &den, true)?,
            direct_rate(&synthesis_units, &den),
        )
    } else {
        (None, 0.0, None)
    };

    let mut counts: BTreeMap<&str, u64> = BTreeMap::new();
    let mut attribution = Vec::with_capacity(entries.len());
    let mut rot_t = 0.0f64;
    for entry in entries {
        let mut row = json!({
            "slot": entry.slot,
            "role": entry.role,
            "calls": entry.calls,
            "total_base": entry.total_base,
            "per_call_base": entry.per_call_base,
            "per_call_rotations": entry.per_call_rot,
            "rotations": entry.total_rot,
            "workspace": entry.workspace,
            "source": entry.source
        });
        if entry.total_rot > 0 {
            let product = is_hybrid_product(entry.slot, &entry.source);
            let (m, owner) = if let Some(&site_m) = options.methods.get(entry.role) {
                (
                    site_m,
                    if entry.role.starts_with("step") {
                        "step"
                    } else {
                        "site"
                    },
                )
            } else if let Some(leaf_m) = options.leaf.filter(|_| {
                product
                    && entry.role != "exponent"
                    && !options.phases.contains_key(entry.role)
            }) {
                (leaf_m, "leaf")
            } else if let Some(g) = options.global {
                (g, "global")
            } else {
                ("ross_selinger", "reference")
            };
            let rate = price_method(m, eps_down.unwrap(), nearest, direct_opt)?;
            *counts.entry(m).or_default() += entry.total_rot;
            rot_t += entry.total_rot as f64 * rate;
            row["owner"] = json!(owner);
            row["method"] = json!(m);
            row["rate"] = json!(rate);
        }
        attribution.push(row);
    }

    let prep_channel = g_total >= 4 && matches!(global, "fallback" | "mixed_fallback");
    let mixed = counts.contains_key("mixed_fallback")
        || (g_total >= 4 && global == "mixed_fallback");
    let channel = mixed || counts.contains_key("fallback") || prep_channel;
    let direct = counts.contains_key("direct") || (g_total >= 4 && global == "direct");
    let measured_ancilla = u64::from(channel);
    let registers = (dm.data + dm.work + 3) as u64 + if options.measured { 1 } else { dm.x };
    let q = registers + peak + g_total + measured_ancilla;
    let total_t = total_base as f64 + rot_t + prep_t;
    if !total_t.is_finite() || total_t <= 0.0 {
        return Err("kick total range");
    }

    let synthesis_label = if counts.len() == 1 {
        *counts.keys().next().unwrap()
    } else {
        "per_site"
    };
    let single_rate = if counts.len() == 1 {
        Some(price_method(
            synthesis_label,
            eps_down.unwrap(),
            nearest,
            direct_opt,
        )?)
    } else {
        None
    };
    let req_sha = format!(
        "{:x}",
        Sha256::digest(serde_json::to_vec(request).map_err(|_| "cache input")?)
    );
    let phase_units = &cat_step_units + &kick_dev_units;
    let mut result = json!({
        "Q": q,
        "T": total_t,
        "T_kind": if channel || direct { "expected" } else { "deterministic" },
        "base_T": total_base,
        "rotations": kept,
        "rate": single_rate,
        "eps": eps_down,
        "prep_T": prep_t,
        "rounds": dm.x,
        "registers": registers,
        "peak_extra": peak,
        "catalyst": g_total,
        "measured_ancilla": measured_ancilla,
        "synthesis": synthesis_label,
        "method_counts": counts,
        "readout": if options.measured { "semiclassical" } else { "coherent" },
        "step3": if options.flag { "flag_carry" } else { "borrowed_helper" },
        "signed_shell_saving": signed_saving,
        "request_sha256": req_sha,
        "attribution": attribution,
        "selective_kick": {
            "steps": kick_steps,
            "eligibility_rate": rate_elig,
            "eligibility_eps": eps_elig,
            "rotationsSaved": sum.removed(),
            "rotationsKept": kept,
            "kickT": sum.charge,
            "shellDeltaT": -(sum.saving as i128),
            "kickGradientBits": g_kick,
            "gradientBits": g_total,
            "deviation": sum.deviation
        },
        "budget": {
            "delta": "1e-2",
            "pool": "1/200",
            "denominator": scale.unit.to_string(),
            "cut_units": cut_units.to_string(),
            "family_units": family_units.to_string(),
            "phase_units": phase_units.to_string(),
            "catalytic_step_units": cat_step_units.to_string(),
            "kick_deviation_units": kick_dev_units.to_string(),
            "prep_units": prep_units.to_string(),
            "synthesis_units": synthesis_units.to_string(),
            "per_use_down": eps_down,
            "prep_precision": prep_precision
        },
        "assumptions": [
            format!("#397 exact grow PP, odd {}-bit modulus, delta 1e-2, HRS-PP-hybrid with selective kicks", dm.data),
            "recomputed HRS hybrid census; shared persistent gradient prepared once; one 1/200 error pool",
            "Logical T fit for one order-finding run; synthesis certificates assumed"
        ]
    });
    if !phase_changes.is_empty() {
        result["changes"] = Value::Object(phase_changes);
    }
    Ok(result)
}
