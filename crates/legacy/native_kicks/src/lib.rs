//! G1 selective phase replacement. All inputs are supplied by the verified
//! product/placement boundary, never by an external component price source.
#![forbid(unsafe_code)]

mod catalytic;
mod companion;
mod internal_ctrl;

pub use internal_ctrl::screen_internal_controlled;

use forshor_schema::geometry::OrderFindingGeometry;
use legacy_shared::classify::{self, Bins, Counts, MAX_BITS};
use serde_json::{json, Value};
use std::sync::{Arc, Mutex};

type Result<T> = std::result::Result<T, &'static str>;
const POOL: f64 = 0.005;
const ROLES: [&str; 9] = [
    "step1", "step5", "step2", "step4", "data", "work", "exponent", "scratch", "own",
];

fn count(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("missing integer component")
}

pub(crate) fn geometry() -> Result<forshor_schema::OrderFindingGeometry> {
    let n = u32::try_from(native_grow::modulus().bits()).map_err(|_| "board width")?;
    forshor_schema::OrderFindingGeometry::for_n(n).map_err(|_| "board width")
}

// A small bounded set of pre-classified bins per step. Cache canonical
// inputs as bytes, not cloned input trees. No total prices or decisions.
struct Entry {
    key: Vec<u8>,
    bins: Arc<Bins>,
}
static LAST: [Mutex<Vec<Entry>>; 2] = [Mutex::new(Vec::new()), Mutex::new(Vec::new())];

// Cache cumulative cap bins, not a bill, across replacements on the same
// controlled site. The full reference rotation denominator is part of the key.
static CONTROLLED: Mutex<Vec<(Vec<u8>, Arc<Value>)>> = Mutex::new(Vec::new());

fn controlled(
    request: &Value,
    geo: &OrderFindingGeometry,
    part: &Value,
    step: u8,
    cap: u32,
    rotations: u64,
    rate: f64,
) -> Result<(Counts, u64)> {
    if request["overflow"] != "grow" {
        return Err("controlled_internal_scope");
    }
    let key = serde_json::to_vec(&(request, geo.n, part, step, rotations, rate.to_bits()))
        .map_err(|_| "cache input")?;
    let cached = CONTROLLED
        .lock()
        .map_err(|_| "cache lock")?
        .iter()
        .find(|(k, _)| *k == key)
        .map(|(_, bins)| Arc::clone(bins));
    let bins = if let Some(hit) = cached {
        hit
    } else {
        let table =
            native_controlled::bins(request, geo, part, step, rotations, rate).map_err(|reason| {
                if reason.starts_with(census_budget::EXCEEDED) {
                    "census_budget_exceeded"
                } else if reason.contains("time limit") || reason.contains("work limit") {
                    "component_timeout"
                } else {
                    "controlled_census_scope"
                }
            })?;
        let table = Arc::new(table);
        if key.len() <= 256 * 1024 {
            let mut cache = CONTROLLED.lock().map_err(|_| "cache lock")?;
            if cache.len() >= 8 {
                cache.remove(0);
            }
            cache.push((key, Arc::clone(&table)));
        }
        table
    };
    let record = &bins[cap.to_string()];
    let sites = count(&record["sites"])?;
    let calls = count(&part["count"])?;
    let leaves = count(&record["leaves"])?;
    if part["site"] != "balanced_cphase_product"
        || calls != geo.x_w
        || sites != count(&part["rotations"])?
        || sites % calls != 0
        || leaves % calls != 0
        || 4 * sites > count(&part["base"])?
    {
        return Err("controlled binding");
    }
    let terms = Counts {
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
    if terms.gradient > cap
        || terms.exact > terms.kicks
        || terms.kicking_leaves > leaves
        || terms.removed() > sites
        || terms.saving > count(&part["base"])? - 4 * sites
        || terms.deviation < 0.0
        || !terms.deviation.is_finite()
    {
        return Err("controlled charge");
    }
    Ok((terms, leaves / calls))
}

fn census(
    request: &Value,
    geo: &OrderFindingGeometry,
    part: &Value,
    step: u8,
    rotations: u64,
    rate: f64,
) -> Result<Arc<Bins>> {
    let cache = &LAST[usize::from(step == 4)];
    let key = serde_json::to_vec(&(request, geo.n, part, rotations, rate.to_bits()))
        .map_err(|_| "cache input")?;
    if let Some(hit) = cache
        .lock()
        .map_err(|_| "cache lock")?
        .iter()
        .find(|x| x.key == key)
    {
        return Ok(Arc::clone(&hit.bins));
    }
    let calls = count(&part["count"])?;
    let sites = count(&part["rotations"])?;
    if calls == 0
        || sites % calls != 0
        || sites > rotations
        || part["site"] != "balanced_phase_product"
    {
        return Err("invalid step");
    }
    let bins = if request["overflow"] == "shave" {
        let taps =
            native_taps::stream(request, geo, part, step).map_err(|_| "internal tap expansion")?;
        classify::internal(taps, sites / calls, rotations, rate)?
    } else {
        let leaves = native_grow::leaves(request, geo, part, step).map_err(|e| {
            if e.starts_with(census_budget::EXCEEDED) {
                "census_budget_exceeded"
            } else if e.contains("time limit") {
                "component_timeout"
            } else {
                "grow leaf expansion"
            }
        })?;
        classify::grow(leaves, sites / calls, POOL / rotations as f64, rate)?
    };
    let bins = Arc::new(bins);
    if key.len() <= 256 * 1024 {
        let mut saved = cache.lock().map_err(|_| "cache lock")?;
        if saved.len() >= 8 {
            saved.remove(0);
        }
        saved.push(Entry {
            key,
            bins: Arc::clone(&bins),
        });
    }
    Ok(bins)
}

fn classify_step(bins: &Bins, cap: u32, calls: u64) -> Result<Counts> {
    if !(4..=MAX_BITS).contains(&cap) {
        return Err("invalid cap");
    }
    let mut result = Counts::default();
    for b in 0..=cap {
        let mut bin = bins.counts[b as usize];
        bin.gradient = b;
        result.add(&bin, calls)?;
    }
    Ok(result)
}

// Greatest binary64 <= n/d. A 64-bit denominator and a 53-bit mantissa
// require at most 117 intermediate bits. No floating comparison is needed.
fn tolerance(n: u64, d: u64) -> Result<f64> {
    if d == 0 || n > d {
        return Err("precision range");
    }
    if n == 0 {
        return Ok(0.0);
    }
    let gap = n.leading_zeros() - d.leading_zeros();
    let shift = gap + 52 + u32::from((u128::from(n) << gap) < u128::from(d));
    let significand = (u128::from(n) << shift) / u128::from(d);
    Ok(significand as f64 * 2f64.powi(-(shift as i32)))
}

fn check_selection(sub: &Value) -> Result<()> {
    let design = &sub["submitted_full_run"]["design"];
    if sub
        .get("submitted_comparator")
        .is_some_and(|v| v != "scratch")
        || sub.get("submitted_aqft_driver").is_some()
        || sub.get("submitted_primitive").is_some()
        || sub
            .get("submitted_phase_leaf")
            .is_some_and(|v| v["form"] != "rotations")
        || design["phase_product"]
            .as_object()
            .is_none_or(|m| m.values().any(|x| x["backend"] == "catalytic"))
        || design["qft"].as_object().is_none_or(|m| {
            m.values()
                .any(|x| x["target"] == "approximate" || x["backend"] == "catalytic")
        })
    {
        return Err("kick companion construction");
    }
    Ok(())
}

pub fn derive(
    binding: &Value,
    geo: &OrderFindingGeometry,
    reference: &Value,
    plan: &Value,
) -> Result<Value> {
    let request = &binding["request"];
    let sub = &binding["submitted"];
    if sub.get("submitted_comparator").is_some_and(|v| v == "HRS-PP-hybrid") {
        return companion::derive_hybrid(binding, geo, reference, plan);
    }
    if companion::has_companion_construction(sub) {
        return companion::derive_companion(binding, geo, reference, plan);
    }
    check_selection(sub)?;
    let internal = request["overflow"] == "shave";
    let measured = sub["submitted_readout"] == "semiclassical";
    let rotations = count(&reference["rotations"])?;
    let original_base = count(&reference["base_T"])?;
    let scale = u64::from(geo.n).div_ceil(2048).max(1).pow(3);
    let max_rot = (((1u64 << 53) / 400).saturating_mul(scale)).min(u64::MAX / 12_800);
    let max_base = (1u64 << 53).saturating_mul(scale);
    if rotations == 0 || rotations > max_rot || original_base > max_base {
        return Err("kick range");
    }
    let eps = POOL / rotations as f64;
    let rate = reference["rate"].as_f64().ok_or("rotation rate")?;
    let total = reference["T"].as_f64().ok_or("reference T")?;
    let parts = reference["parts"]
        .as_array()
        .filter(|p| p.len() == 9)
        .ok_or("reference parts")?;
    let mut roles = ROLES;
    if measured {
        roles[6] = "feedback";
    }
    let mut residual = [0u64; 9];
    let mut original_sum = 0u64;
    for (i, part) in parts.iter().enumerate() {
        residual[i] = count(&part["rotations"])?;
        original_sum = original_sum
            .checked_add(residual[i])
            .ok_or("site overflow")?;
    }
    if original_sum != rotations || (parts[6]["site"] == "feedback") != measured {
        return Err("readout census");
    }
    let phases = &sub["submitted_full_run"]["design"]["phase_product"];
    let mut sum = Counts::default();
    let mut selected = Vec::new();
    let mut steps = json!({});
    let mut has_internal_controlled = false;
    for (index, step) in [(0, 1u8), (1, 5u8), (2, 2u8), (3, 4u8)] {
        let key = roles[index];
        if phases[key]["backend"] != "selective_kick" {
            continue;
        }
        let cap = u32::try_from(count(&phases[key]["max_gradient_bits"])?).map_err(|_| "cap")?;
        let calls = count(&parts[index]["count"])?;
        let step_sites = residual[index];
        let (terms, leaves, bins, ctrl_internal) = if index < 2 && internal {
            has_internal_controlled = true;
            let x = if step == 1 { geo.n } else { geo.n + 1 };
            if parts[index]["site"] != "balanced_cphase_product"
                || calls != geo.x_w
                || step_sites % (5 * calls) != 0
                || 8 * (step_sites / 5) > count(&parts[index]["base"])?
            {
                return Err("controlled binding");
            }
            let (values, ccp_per_call, by_bits) = internal_ctrl::screen_internal_controlled(
                request, geo, x, geo.work_w as u32, step, true, cap, step_sites, rotations, rate,
            )?;
            (values, 0, None, Some((ccp_per_call, by_bits)))
        } else if index < 2 {
            let (values, n) = controlled(request, geo, &parts[index], step, cap, rotations, rate)?;
            (values, n, None, None)
        } else {
            let bins = census(request, geo, &parts[index], step, rotations, rate)?;
            (
                classify_step(&bins, cap, calls)?,
                bins.leaves,
                Some(bins),
                None,
            )
        };
        residual[index] = residual[index]
            .checked_sub(terms.removed())
            .ok_or("too many replacements")?;
        if terms.saving > count(&parts[index]["base"])? {
            return Err("invalid shell credit");
        }
        let retained_control_t = if index < 2 {
            if internal {
                8 * (step_sites / 5)
            } else {
                4 * step_sites
            }
        } else {
            0
        };
        steps[key] = json!({"maxGradientBits":cap,"calls":calls,"leavesPerCall":if internal {None}else{Some(leaves)},
            "controlled":index<2,"retainedControlT":retained_control_t,
            "bitsPerCall":step_sites/calls,"identityTurns":terms.identities,"exactShortTurns":terms.exact,
            "nearGridKicks":terms.kicks-terms.exact,"nonzeroUnderflow":terms.underflow,"kicks":terms.kicks,"keptRotations":residual[index],
            "kickingLeaves":terms.kicking_leaves,"widestKickBits":terms.gradient,"minResolution":bins.as_ref().map(|v|v.minimum).filter(|m|*m!=u64::MAX),
            "kickT":terms.charge,"shellDeltaT":-(terms.saving as i128),"deviation":terms.deviation});
        if internal {
            if let Some((ccp_per_call, by_bits)) = ctrl_internal {
                steps[key]["ccpTapsPerCall"] = json!(ccp_per_call);
                steps[key]["replacedRotations"] = json!(terms.removed());
                steps[key]["exactRotations"] = json!(terms.exact + terms.exact_identities);
                steps[key]["roundedRotations"] =
                    json!(terms.removed() - terms.exact - terms.exact_identities);
                steps[key]["rotationsByBits"] = json!(by_bits);
            } else {
                let bins = bins.as_ref().ok_or("internal step")?;
                steps[key]["cpTapsPerCall"] = json!(bins.sites / 3);
                steps[key]["replacedTaps"] = json!(terms.removed() / 3);
                steps[key]["exactTaps"] = json!((terms.exact + terms.exact_identities) / 3);
                steps[key]["roundedTaps"] =
                    json!((terms.removed() - terms.exact - terms.exact_identities) / 3);
                let mut by_bits = json!({});
                for (bits, bin) in bins.counts.iter().enumerate().take(cap as usize + 1) {
                    if bin.removed() > 0 {
                        by_bits[bits.to_string()] = json!(bin.removed() / 3);
                    }
                }
                steps[key]["tapsByBitsPerCall"] = by_bits;
            }
        }
        selected.push((index, terms));
        sum.add(&terms, 1)?;
    }
    if selected.is_empty() {
        return Err("no selected steps");
    }
    let kept = residual.iter().sum::<u64>();
    let g = u64::from(sum.gradient);
    let (prep, mut budget) = if internal {
        if has_internal_controlled {
            let den = 400u64.checked_mul(rotations).ok_or("tap budget")?;
            let removed = sum.removed();
            let remaining = rotations.checked_sub(removed).ok_or("tap budget")?;
            if remaining != kept {
                return Err("partial tap");
            }
            let used = if g >= 4 { removed } else { 0 };
            let reserved = used as f64 / den as f64;
            (
                reserved,
                json!({"rule":"CP/CCP parity decomposition, 44/7 bound on each single-qubit phase","denominator":den,
                "rounding_units":removed,"preparation_units":used,"unused_units":removed-used,
                "residual_units":2*remaining,"per_rotation_limit":"1/(400 R)"}),
            )
        } else {
            let (remaining, rounding, preparation, den) =
                method_rules::tap_budget(rotations, sum.removed() / 3).ok_or("tap budget")?;
            if remaining != kept {
                return Err("partial tap");
            }
            let used = if g >= 4 { preparation } else { 0 };
            let reserved = used as f64 / den as f64;
            (
                reserved,
                json!({"rule":"CP parity triple, 44/7 bound on each half turn","denominator":den,
                "rounding_units":rounding,"preparation_units":used,"unused_units":preparation-used,
                "residual_units":2*remaining,"per_rotation_limit":"1/(400 R)"}),
            )
        }
    } else {
        let freed = sum.removed() as f64 * eps - sum.deviation;
        if freed < 0.0 {
            return Err("negative kick remainder");
        }
        let reserved = if g >= 4 { freed } else { 0.0 };
        (
            reserved,
            json!({"rule":"#397 removed allowance less numerical sine deviations","freedAllowance":freed,"unused":freed-reserved}),
        )
    };
    let prep_rotations = g.saturating_sub(3);
    if g >= 4 && prep <= 0.0 {
        return Err("missing preparation budget");
    }
    let global = plan["residual_rotations"]
        .as_str()
        .ok_or("missing residual method")?;
    let prep_t = if prep_rotations > 0 {
        let fit = prep / prep_rotations as f64;
        let (num, den, down) = if internal {
            let d = 400 * rotations * prep_rotations;
            (sum.removed().into(), d.into(), tolerance(sum.removed(), d)?)
        } else {
            let down = if fit.mul_add(prep_rotations as f64, -prep) > 0.0 {
                fit.next_down()
            } else {
                fit
            };
            (
                classify::units(prep)?,
                classify::units(1.0)? * prep_rotations,
                down,
            )
        };
        let r = native_synthesis::preparation_rate(num, den, fit, global)
            .map_err(|_| "synthesis calibration")?;
        budget["prep_per_use_down"] = json!(down);
        budget["prep_model_input"] = json!(fit);
        budget["prep_rate"] = json!(r);
        1.0 + prep_rotations as f64 * r
    } else if g == 3 {
        1.0
    } else {
        0.0
    };
    let mut residual_eps = tolerance(1, 200 * rotations)?;
    if !internal && kept > 0 {
        // The historical float split may overshoot by an ulp. Keep the
        // original fit input but lower the reported residual tolerance.
        residual_eps = classify::grow_tolerance(residual_eps, kept, prep, sum.deviation)?;
    }
    let saved = sum.removed() as f64 * rate;
    let delta = sum.charge as f64 - saved + prep_t - sum.saving as f64;
    let base = original_base
        .checked_sub(sum.saving)
        .and_then(|n| n.checked_add(sum.charge))
        .ok_or("kick base range")?;
    let mut sites = json!({});
    let mut owners = json!({});
    let mut method_delta = 0.0;
    let mut channel = prep_rotations > 0 && matches!(global, "fallback" | "mixed_fallback");
    let mut expected = prep_rotations > 0 && global != "ross_selinger";
    let mut changes = json!({});
    let mut peak = count(&reference["peak_extra"])?;
    let registers = count(&reference["registers"])?;
    for (i, role) in roles.iter().copied().enumerate() {
        let n = residual[i];
        sites[role] = json!(n);
        if role == "own" {
            continue;
        }
        // Eligibility uses the reference RS rate only. A kick is a
        // construction, not a method override on its surviving rotations.
        let (name, owner) = if role == "feedback" {
            (global, "residual")
        } else if phases[role]["backend"] == "selective_kick" {
            if let Some(leaf) = sub["submitted_phase_leaf"]["method"].as_str() {
                (leaf, "leaf")
            } else {
                (global, "residual")
            }
        } else if role.starts_with("step") {
            let step = &plan["phase_product"][role];
            (
                step["selection"].as_str().ok_or("step method")?,
                step["source"].as_str().ok_or("step owner")?,
            )
        } else {
            let family = &plan["qft"][role];
            (
                family["native_twiddles_if_present"]
                    .as_str()
                    .ok_or("family method")?,
                family["twiddle_source"].as_str().ok_or("family owner")?,
            )
        };
        let price = if n == 0 {
            0.0
        } else {
            native_synthesis::reference_rate(rotations, name)
                .map_err(|_| "synthesis calibration")?
        };
        let uses_channel = n > 0 && matches!(name, "fallback" | "mixed_fallback");
        channel |= uses_channel;
        expected |= n > 0 && name != "ross_selinger";
        method_delta += n as f64 * (price - rate);
        owners[role] = json!({"rotations":n,"method":name,"owner":owner,"rate":price,"channel_here":uses_channel});
        if internal && uses_channel {
            let extra = if matches!(role, "data" | "work" | "scratch" | "exponent") {
                3
            } else {
                1
            };
            changes[role] = json!({"kind":"channel","workspace":extra});
            peak = peak.max(extra);
        }
    }
    let mut charges = json!({});
    for (index, terms) in selected {
        if terms.kicks == 0 {
            continue;
        }
        let (n, z) = terms.widest;
        let extra = if internal {
            g.saturating_sub(1)
                .max(u64::from(owners[roles[index]]["channel_here"] == true))
        } else if index < 2 {
            if n > forshor_schema::geometry::limits::MAX_LEAF_WIDTH || z == 0 || z > n || !(1..=32).contains(&g) {
                return Err("controlled workspace");
            }
            method_rules::controlled_extra(n as u32, z as u32, g as u32)
        } else {
            n + (2 * z + 1).max(g.saturating_sub(2))
        };
        let initial = if internal {
            0
        } else {
            count(&parts[index]["phase_extra"])?
        };
        let live = initial.checked_add(extra).ok_or("workspace range")?;
        peak = peak.max(live);
        changes[roles[index]] = json!({"kind":"selective_kick","workspace":live,"phase_floor":initial,"widest_leaf":[n,z]});
        if !internal {
            changes[roles[index]]["placement"] = parts[index]["placement"].clone();
            changes[roles[index]]["nominal_extra"] = parts[index]["nominal_extra"].clone();
            changes[roles[index]]["selected_extra"] = parts[index]["selected_extra"].clone();
        }
        charges[["phase0", "phase7", "phase3", "phase6"][index]] = json!(extra);
    }
    let q = method_rules::peak(
        registers,
        registers,
        peak,
        g + u64::from(!internal && channel),
    )
    .ok_or("workspace range")?;
    let t = total + delta + method_delta;
    if !t.is_finite() || t <= 0.0 {
        return Err("kick total range");
    }
    let synthesis = kept as f64 * residual_eps;
    budget["prep_method"] = if prep_rotations > 0 {
        json!(global)
    } else {
        Value::Null
    };
    budget["eligibility_method"] = json!("ross_selinger");
    budget["pool"] = json!(POOL);
    budget["eps0"] = json!(eps);
    budget["residualEps"] = json!(residual_eps);
    budget["deviation"] = json!(sum.deviation);
    budget["prepBudget"] = json!(prep);
    budget["synthesis"] = json!(synthesis);
    budget["spent"] = json!(sum.deviation + prep + synthesis);
    budget["modelSpent"] = json!(sum.deviation + prep + kept as f64 * eps);
    if internal {
        budget["original_rotations"] = json!(rotations);
        budget["model"] =
            json!("exact rational eligibility and allocation; deviation and T display rounded");
    }
    Ok(
        json!({"Q":q,"T":t,"T_kind":if expected {"expected"}else{"deterministic"},"base_T":base,
        "delta":"1e-2","rotations":kept,"rate":if expected {None}else{Some(rate)},"eligibility_rate":rate,"prep_T":prep_t,"residual_sites":sites,"registers":registers,
        "readout":reference["readout"],"method_delta_T":method_delta,"channel_ancilla":u64::from(channel),
        "catalyst":g,"changes":changes,"attribution":{"steps":steps,"methods":owners,"charges":charges,
            "gradientBits":g,"gradientQubits":g,"nativePeak":reference["peak_extra"],"chargedPeak":peak,
            "baseQubits":reference["Q"],"baseT":total,"kicks":sum.kicks,"identityTurns":sum.identities,
            "exactShortTurns":sum.exact,"nearGridKicks":sum.kicks-sum.exact,"kickingLeaves":sum.kicking_leaves,
            "rotationsSaved":sum.removed(),"rotationsKept":kept,"rotationSavedT":saved,"kickT":sum.charge,
            "shellDeltaT":-(sum.saving as i128),"prepT":prep_t,"prepRotations":prep_rotations,"deltaT":delta},
        "budget":budget,"assumptions":{"rule":if internal {"J5 CP parity triple"}else{"#397 selective-kick"},
            "scope":"one scratch-template run; restored catalyst, logical fits, not a synthesis certificate",
            "workspace":if internal {"carry-only parity shifts; b-1 serial carries, no addend register"}else{"#397 nominal balanced live floor plus channel"},
            "direction":"Steps 2 and 4 forward taps; negate all turns for the Step 4 adjoint; distances and widths are unchanged"}}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn geo2048() -> OrderFindingGeometry {
        OrderFindingGeometry::for_n(2048).unwrap()
    }
    use num_bigint::BigUint;

    fn k14_request(overflow: &str) -> Value {
        json!({
            "mode": "PhaseProduct",
            "overflow": overflow,
            "exact_widths": true,
            "scratch_negation": false,
            "bands": [{
                "k": 2,
                "threshold": 14,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [[4,0],[2,1],[3,0,1,0,0],[4,0],[2,1],[3,0,1,0,0],[3,0,1,0,0],[4,0],[3,0,1,1,0]]
            }]
        })
    }

    fn build_grow_reference(req: &Value, measured: bool) -> Value {
        build_grow_reference_at(req, measured, &geo2048())
    }

    fn build_grow_reference_at(req: &Value, measured: bool, geo: &OrderFindingGeometry) -> Value {
        use legacy_shared::census_product::{negate, Cost, Engine, Route};
        use legacy_shared::census_table as table;
        let bands: Vec<table::Band> = serde_json::from_value(req["bands"].clone()).unwrap();
        let tables = table::compile(bands).unwrap();
        let mut engine = Engine::default();
        let (x, data_w, work_w, scratch_w) = (geo.x_w, u64::from(geo.n), geo.work_w, geo.scratch_w);
        let side = work_w + 1;
        let data = engine.qft(&tables, &Route::Bands, data_w + 1).unwrap();
        let work = engine.qft(&tables, &Route::Bands, work_w).unwrap();
        let iqft = engine.qft(&tables, &Route::Bands, x).unwrap();
        let scratch = engine.qft(&tables, &Route::Bands, scratch_w).unwrap();
        let square = engine.product(&tables, &Route::Bands, side, side).unwrap();
        let step1 = engine.product(&tables, &Route::Bands, data_w + 1, side).unwrap();
        let step5 = engine.product(&tables, &Route::Bands, data_w + 2, side).unwrap();
        let step2 = engine.product(&tables, &Route::Bands, side, data_w + 2).unwrap();
        let step4 = engine.product(&tables, &Route::Bands, side, scratch_w + 1).unwrap();
        let y_cap = (data.workspace().unwrap() - 1).max(step1.rx).max(step5.rx).max(step2.rz);
        let w_cap = (work.workspace().unwrap() - 1).max(step1.rz).max(step5.rz).max(step2.rx).max(step4.rx);
        let s_cap = (scratch.workspace().unwrap() - 1).max(step4.rz);
        let mut parts = Vec::new();
        let mut measured_extra = 3u64.max(data.peak).max(work.peak).max(scratch.peak);
        for (xw, zw, plain, xc, zc, ctrl) in [
            (data_w + 1, side, step1, y_cap, w_cap, true),
            (data_w + 2, side, step5, y_cap, w_cap, true),
            (side, data_w + 2, step2, w_cap, y_cap, false),
            (side, scratch_w + 1, step4, w_cap, s_cap, false),
        ] {
            let split = zw == scratch_w + 1;
            let cnt = if split { 2 * x } else { x };
            let pad_x = side - xw;
            let pad_z = if split { side - (zw - (side - 1)) } else { side - zw };
            let fits = square.rx <= xc && pad_x <= xc - square.rx && square.rz <= zc && pad_z <= zc - square.rz;
            let (a, b, copies, mut cost) = if fits { (side, side, if split { 2 } else { 1 }, square.cost) } else { (xw, zw, 1, plain.cost) };
            let nominal = 2 + pad_x + pad_z + square.peak;
            let selected = if fits { nominal } else { 2 + plain.peak };
            let pe = nominal.max(selected);
            measured_extra = measured_extra.max(pe);
            if ctrl { cost = cost.controlled().unwrap(); }
            let mut part = Cost::default();
            part.add(cost, copies * cnt).unwrap();
            let sname = if ctrl { "cphase_product" } else { "phase_product" };
            parts.push(json!({
                "site": format!("balanced_{sname}"), "xw": xw, "zw": zw, "count": cnt,
                "base": part.base, "rotations": part.rotations,
                "phase_extra": pe, "nominal_extra": nominal, "selected_extra": selected,
                "placement": if fits { "balanced" } else { "rectangle" },
                "expansion": [{"site": sname, "xw": a, "zw": b, "count": copies}]
            }));
        }
        for (w, cnt, s) in [(data_w + 1, 2 * x, data), (work_w, 2 * x, work), (x, 1, iqft), (scratch_w, 4 * x, scratch)] {
            if w == x && measured {
                parts.push(json!({"site": "feedback", "xw": 1, "zw": 0, "count": x - 1, "base": 0, "rotations": x - 1}));
            } else {
                parts.push(json!({"site": "qft", "xw": w, "zw": 0, "count": cnt, "base": s.cost.base * cnt, "rotations": s.cost.rotations * cnt}));
            }
        }
        let own = 4 * x * (data_w + 4 * (scratch_w - 1) + 6 * negate(scratch_w));
        parts.push(json!({"site": "own", "xw": null, "zw": null, "count": 1, "base": own, "rotations": 0}));
        let base_t: u64 = parts.iter().map(|p| p["base"].as_u64().unwrap()).sum();
        let rots: u64 = parts.iter().map(|p| p["rotations"].as_u64().unwrap()).sum();
        let extra = if measured { measured_extra } else { measured_extra.max(iqft.peak) };
        let regs = if measured { 8796 } else { 12891 };
        let rate = 3.075 * (rots as f64 / 0.005).log2() + 0.86;
        json!({
            "Q": regs + extra, "T": base_t as f64 + rots as f64 * rate,
            "base_T": base_t, "rotations": rots, "rate": rate,
            "registers": regs, "peak_extra": extra,
            "readout": if measured { "semiclassical" } else { "coherent" },
            "widths": {"xW": x, "yW": data_w, "workW": work_w, "scratchW": scratch_w},
            "parts": parts
        })
    }

    fn build_shave_reference(req: &Value, measured: bool) -> Value {
        build_shave_reference_at(req, measured, &geo2048())
    }

    fn build_shave_reference_at(req: &Value, measured: bool, geo: &OrderFindingGeometry) -> Value {
        use legacy_shared::unsigned::{Band, Counts as UCounts, Walk};
        let bands: Vec<Band> = req["bands"].as_array().unwrap().iter().map(|b| Band::parse(b).unwrap()).collect();
        let mut walk = Walk::new(bands);
        let (x, data_w, work_w, scratch_w) = (geo.x_w as u32, geo.n, geo.work_w as u32, geo.scratch_w as u32);
        let mut parts = Vec::new();
        for (xw, zw, cnt, ctrl) in [
            (data_w + 1, work_w + 1, x, true),
            (data_w + 2, work_w + 1, x, true),
            (work_w + 1, data_w + 2, x, false),
            (work_w + 1, scratch_w + 1, 2 * x, false),
            (data_w + 1, 0, 2 * x, false),
            (work_w, 0, 2 * x, false),
            (x, 0, 1, false),
            (scratch_w, 0, 4 * x, false),
        ] {
            if xw == x && zw == 0 && measured {
                parts.push(json!({"site": "feedback", "xw": 1, "zw": 0, "count": x - 1, "base": 0, "rotations": x - 1}));
                continue;
            }
            let (site, cost) = if zw == 0 {
                ("qft", walk.qft(xw).unwrap())
            } else {
                let sq = walk.strip(xw - 1, zw - 1).unwrap();
                if ctrl { ("balanced_cphase_product", sq.controlled().unwrap()) } else { ("balanced_phase_product", sq) }
            };
            let mut part = UCounts::default();
            part.include(cost, cnt).unwrap();
            let (base, rot) = part.charge().unwrap();
            parts.push(json!({"site": site, "xw": xw, "zw": zw, "count": cnt, "base": base, "rotations": rot}));
        }
        let own = 4 * u64::from(x) * u64::from(data_w + 4 * (scratch_w - 1) + 6 * (12 * scratch_w - 28));
        parts.push(json!({"site": "own", "xw": null, "zw": null, "count": 1, "base": own, "rotations": 0}));
        let base_t: u64 = parts.iter().map(|p| p["base"].as_u64().unwrap()).sum();
        let rots: u64 = parts.iter().map(|p| p["rotations"].as_u64().unwrap()).sum();
        let regs = if measured { 8796 } else { 12891 };
        let rate = 3.075 * (rots as f64 / 0.005).log2() + 0.86;
        json!({
            "Q": regs + 3, "T": base_t as f64 + rots as f64 * rate,
            "base_T": base_t, "rotations": rots, "rate": rate,
            "registers": regs, "peak_extra": 3,
            "readout": if measured { "semiclassical" } else { "coherent" },
            "widths": {"xW": x, "yW": data_w, "workW": work_w, "scratchW": scratch_w},
            "parts": parts
        })
    }

    fn base_plan() -> Value {
        json!({
            "residual_rotations": "ross_selinger",
            "phase_product": {
                "step1": {"selection": "ross_selinger", "source": "reference"},
                "step2": {"selection": "ross_selinger", "source": "reference"},
                "step4": {"selection": "ross_selinger", "source": "reference"},
                "step5": {"selection": "ross_selinger", "source": "reference"}
            },
            "qft": {
                "data": {"native_twiddles_if_present": "ross_selinger", "twiddle_source": "reference"},
                "work": {"native_twiddles_if_present": "ross_selinger", "twiddle_source": "reference"},
                "scratch": {"native_twiddles_if_present": "ross_selinger", "twiddle_source": "reference"},
                "exponent": {"native_twiddles_if_present": "ross_selinger", "twiddle_source": "reference"}
            }
        })
    }

    fn assert_hybrid_partition_exact(budget: &Value) {
        let den: BigUint = budget["denominator"].as_str().unwrap().parse().unwrap();
        let sum = ["cut_units", "family_units", "phase_units", "prep_units", "synthesis_units"]
            .iter()
            .map(|k| budget[k].as_str().unwrap().parse::<BigUint>().unwrap())
            .sum::<BigUint>();
        assert_eq!(sum * 200u32, den);
    }

    #[test]
    fn window_screen_matches_brute_force_oracle() {
        let req = k14_request("shave");
        // Small odd composite N = 77 = 7 * 11, unit base a = 3, 16 rounds.
        let modulus = BigUint::from(77u32);
        let base = BigUint::from(3u32);
        let budget_rotations = 5_000_000u64;
        let rate = 45.0;
        for (step, x, z, strip) in [(1, 16, 18, true), (5, 17, 18, true), (1, 16, 18, false)] {
            let oracle = internal_ctrl::brute_force_oracle_for_test(
                &req, x, z, step, strip, &modulus, &base, 16, budget_rotations, rate,
            )
            .unwrap();
            let bands: Vec<legacy_shared::unsigned::Band> = req["bands"]
                .as_array()
                .unwrap()
                .iter()
                .map(|b| legacy_shared::unsigned::Band::parse(b).unwrap())
                .collect();
            let mut walk = legacy_shared::unsigned::Walk::new(bands);
            let c = if strip {
                walk.strip(x, z).unwrap()
            } else {
                walk.child(x, z, false).unwrap()
            };
            let (_, per_rot) = c.controlled().unwrap().charge().unwrap();
            let fast = internal_ctrl::screen_small_for_test(
                &req,
                x,
                z,
                step,
                strip,
                &modulus,
                &base,
                16,
                per_rot * 16,
                budget_rotations,
                rate,
            )
            .unwrap();
            for b in 0..=32 {
                assert_eq!(fast.counts[b].identities, oracle[b].identities, "step={step} bin={b}");
                assert_eq!(fast.counts[b].exact_identities, oracle[b].exact_identities);
                assert_eq!(fast.counts[b].kicks, oracle[b].kicks);
                assert_eq!(fast.counts[b].exact, oracle[b].exact);
                assert_eq!(fast.counts[b].charge, oracle[b].charge);
                assert!((fast.counts[b].deviation - oracle[b].deviation).abs() <= 1e-15);
            }
        }
    }

    #[test]
    fn shave_controlled_step1_and_step5_derive() {
        let req = k14_request("shave");
        for measured in [false, true] {
            let reference = build_shave_reference(&req, measured);
            let plan = base_plan();
            for step_name in ["step1", "step5"] {
                let binding = json!({
                    "board": "full",
                    "request": req,
                    "submitted": {
                        "submitted_readout": if measured { "semiclassical" } else { "coherent" },
                        "submitted_full_run": {
                            "schema": "forshor.full-run-selection/v1",
                            "design": {
                                "schema": "forshor.design-local/v1",
                                "qft": {},
                                "phase_product": {
                                    step_name: {"backend": "selective_kick", "max_gradient_bits": 32}
                                }
                            }
                        }
                    }
                });
                let bill = derive(&binding, &geo2048(), &reference, &plan).expect("controlled step1/step5 must price");
                let den = bill["budget"]["denominator"].as_u64().unwrap();
                let sum = bill["budget"]["rounding_units"].as_u64().unwrap()
                    + bill["budget"]["preparation_units"].as_u64().unwrap()
                    + bill["budget"]["unused_units"].as_u64().unwrap()
                    + bill["budget"]["residual_units"].as_u64().unwrap();
                assert_eq!(sum * 200, den);
                assert_eq!(
                    bill["Q"].as_u64().unwrap(),
                    bill["registers"].as_u64().unwrap()
                        + bill["attribution"]["chargedPeak"].as_u64().unwrap()
                        + bill["catalyst"].as_u64().unwrap()
                );
                assert!(bill["T"].as_f64().unwrap() > 0.0);
            }
        }
    }

    #[test]
    fn legacy_kicks_controlled_steps_price_at_other_widths() {
        let req = k14_request("shave");
        let mut q = Vec::new();
        for n in [128u32, 2048, 4096] {
            let geo = OrderFindingGeometry::for_n(n).unwrap();
            let reference = build_shave_reference_at(&req, true, &geo);
            let binding = json!({
                "board": "full",
                "request": req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {"step1": {"backend": "selective_kick", "max_gradient_bits": 32}}
                        }
                    }
                }
            });
            let bill = derive(&binding, &geo, &reference, &base_plan())
                .unwrap_or_else(|e| panic!("n = {n}: {e}"));
            q.push(bill["T"].as_f64().unwrap());
        }
        assert!(q[0] > 0.0 && q.windows(2).all(|w| w[0] < w[1]), "{q:?}");
    }

    #[test]
    fn kick_beside_qft_driver_and_catalytic_step() {
        let req = k14_request("grow");
        let reference = build_grow_reference(&req, true);
        let plan = base_plan();

        // 1. Kick + catalytic QFT design
        let b_qft = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_full_run": {
                    "schema": "forshor.full-run-selection/v1",
                    "design": {
                        "schema": "forshor.design-local/v1",
                        "qft": {"data": {"backend": "catalytic", "target": "exact"}},
                        "phase_product": {"step2": {"backend": "selective_kick", "max_gradient_bits": 32}}
                    }
                }
            }
        });
        let bill_qft = derive(&b_qft, &geo2048(), &reference, &plan).expect("kick + qft.data");
        assert_hybrid_partition_exact(&bill_qft["budget"]);
        assert!(bill_qft["catalyst"].as_u64().unwrap() >= 2049);

        // 2. Kick + classic driver + arithmeticCT driver
        let b_drv = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_aqft_driver": {
                    "schema": "forshor.aqft-driver/v1",
                    "work": {"choice": "classic", "m": 60},
                    "scratch": {"choice": "arithmeticCT", "t": 85}
                },
                "submitted_full_run": {
                    "schema": "forshor.full-run-selection/v1",
                    "design": {
                        "schema": "forshor.design-local/v1",
                        "qft": {},
                        "phase_product": {"step2": {"backend": "selective_kick", "max_gradient_bits": 32}}
                    }
                }
            }
        });
        let bill_drv = derive(&b_drv, &geo2048(), &reference, &plan).expect("kick + driver");
        assert_hybrid_partition_exact(&bill_drv["budget"]);
        assert!(bill_drv["T"].as_f64().unwrap() > 0.0);

        // 3. Kick on step2 + catalytic step4
        let b_cat = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_full_run": {
                    "schema": "forshor.full-run-selection/v1",
                    "design": {
                        "schema": "forshor.design-local/v1",
                        "qft": {},
                        "phase_product": {
                            "step2": {"backend": "selective_kick", "max_gradient_bits": 32},
                            "step4": {"backend": "catalytic", "max_error": "25e-5"}
                        }
                    }
                }
            }
        });
        let bill_cat = derive(&b_cat, &geo2048(), &reference, &plan).expect("kick + catalytic step4");
        assert_hybrid_partition_exact(&bill_cat["budget"]);
        assert!(bill_cat["catalyst"].as_u64().unwrap() >= 33);
    }

    #[test]
    fn grow_hybrid_selective_kicks() {
        let req = k14_request("grow");
        let reference = build_grow_reference(&req, true);
        let plan = base_plan();
        for step_name in ["step2", "step4"] {
            let binding = json!({
                "board": "full",
                "request": req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_hybrid_step3": "flag_carry",
                    "submitted_scaled_catalytic_route": "B-Y",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {
                                step_name: {"backend": "selective_kick", "max_gradient_bits": 32}
                            }
                        }
                    }
                }
            });
            let bill = derive(&binding, &geo2048(), &reference, &plan).expect("hybrid kick");
            assert_hybrid_partition_exact(&bill["budget"]);
            assert_eq!(
                bill["Q"].as_u64().unwrap(),
                bill["registers"].as_u64().unwrap()
                    + bill["peak_extra"].as_u64().unwrap()
                    + bill["catalyst"].as_u64().unwrap()
                    + bill["measured_ancilla"].as_u64().unwrap()
            );
            assert!(bill["T"].as_f64().unwrap() > 0.0);
        }
    }
}
