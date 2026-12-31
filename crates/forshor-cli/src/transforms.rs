//! Scratch-comparator transformations (QFT, comparator, and AQFT overlays).
//! Counts below are per logical run.
use crate::json::Result;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};
// Scale represents exact decimal ceilings, the two rational pi bounds and
// every dropped turn. Keep synthesis division exact until the final fit.
struct Scale {
    unit: BigUint,
    decimal: BigUint,
    pi_twice: BigUint,
}

impl Scale {
    fn new(max_width: usize) -> Self {
        let decimal = BigUint::from(7u32) << max_width;
        let unit = &decimal * BigUint::from(10u32).pow(60);
        let pi_twice = (&unit / BigUint::from(10u32).pow(29)) * 628318530717958647692528676656u128;
        Self {
            unit,
            decimal,
            pi_twice,
        }
    }

    fn allowance(&self, text: &str) -> Result<BigUint> {
        let (coefficient, exponent) = text.split_once("e-").ok_or("ceiling")?;
        let scale = exponent.parse::<u32>().map_err(|_| "scale")?;
        let digits = coefficient.parse::<BigUint>().map_err(|_| "coefficient")?;
        Ok(&self.decimal
            * digits
            * BigUint::from(10u32).pow(60u32.checked_sub(scale).ok_or("scale")?))
    }

    fn tail(&self, width: usize, depth: usize, calls: u64) -> BigUint {
        let dropped = width.saturating_sub(depth);
        if dropped == 0 {
            return BigUint::zero();
        }
        let numer = (BigUint::from(dropped - 1) << dropped) + 1u32;
        (&self.pi_twice >> width) * numer * calls
    }
}

// Largest binary64 <= numerator / denominator in the normal range. Avoid
// converting either (potentially thousands of bits) operand to a float.
pub fn lower(numerator: &BigUint, denominator: &BigUint) -> Result<f64> {
    if numerator.is_zero() || numerator >= denominator {
        return Err("invalid_fraction");
    }
    let mut exponent = denominator.bits() - numerator.bits();
    if (numerator << exponent) < *denominator {
        exponent += 1;
    }
    if exponent > 1022 {
        return Err("subnormal_precision");
    }
    let significand = ((numerator << (exponent + 52)) / denominator)
        .to_u64()
        .ok_or("significand")?;
    Ok(f64::from_bits(
        ((1023 - exponent) << 52) | (significand - (1u64 << 52)),
    ))
}

fn cost(width: usize, k: usize) -> (u64, u64) {
    let pairs = k * (2 * width - k - 1) / 2;
    let t = if k >= 2 { width - 2 } else { 0 };
    let r = if k >= 1 { pairs - (width - 1) - t } else { 0 };
    ((4 * pairs + t) as u64, r as u64)
}

struct Replacement {
    kind: &'static str,
    parameter: usize,
    base: u64,
    rotations: u64,
    bound: BigUint,
    reserve: BigUint,
    catalyst: usize,
    workspace: usize,
}

fn band(s: &Scale, w: usize, count: u64, q: &Value) -> Result<Replacement> {
    let reserve = match q["max_error"].as_str() {
        Some(t) => s.allowance(t)?,
        None => BigUint::zero(),
    };
    if matches!(q["backend"].as_str(), Some("mb_linear_a" | "mb_linear_b")) {
        let mode_b = q["backend"] == "mb_linear_b";
        let w64 = w as u64;
        let tail = |b: u64| -> BigUint {
            let l_blk = w64.div_ceil(b.max(1));
            let lm2 = l_blk.saturating_sub(2);
            let trunc = (&s.pi_twice >> b) * lm2 * count;
            if !mode_b {
                return trunc;
            }
            let q_cop = 2 * l_blk - 1;
            let b_rnd = (2 * q_cop).div_ceil(128);
            let p = 2 * b;
            let factory = (&s.unit / BigUint::from(10u32).pow(24)) * (b_rnd * p * count);
            trunc + factory.max(BigUint::from(1u32))
        };
        let exact_b = w64.div_ceil(2).max(2);
        let mut chosen = exact_b;
        let scan_hi = w64.min(256).max(2);
        for cand in 2..=scan_hi {
            if tail(cand) <= reserve {
                chosen = cand;
                break;
            }
        }
        let bnd = tail(chosen);
        let (base_t, rots, ws) =
            native_driver12::transforms::mb_linear_cost(w64, chosen, mode_b);
        return Ok(Replacement {
            kind: if mode_b { "mb_linear_b" } else { "mb_linear_a" },
            parameter: chosen as usize,
            base: u64::try_from(base_t).map_err(|_| "count_range")?,
            rotations: u64::try_from(rots).map_err(|_| "count_range")?,
            bound: bnd,
            reserve,
            catalyst: 0,
            workspace: ws as usize,
        });
    }
    let (mut lo, mut hi) = (1, w);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if s.tail(w, mid, count) <= reserve {
            hi = mid
        } else {
            lo = mid + 1
        }
    }
    let k = lo - 1;
    if k == 0 {
        return Err("empty_band");
    }
    let cat = q["backend"] == "catalytic";
    let (base, rotations) = if cat {
        (4 * (k * (2 * w - k - 1)) as u64, 0)
    } else {
        cost(w, k)
    };
    Ok(Replacement {
        kind: if cat { "merged" } else { "banded" },
        parameter: k,
        base,
        rotations,
        bound: s.tail(w, lo, count),
        reserve,
        catalyst: if cat { lo } else { 0 },
        workspace: if cat { 2 * k } else { 1 },
    })
}

/// The families a full-board design can replace: `(name, driver role,
/// width, calls)`.
fn families(rounds: u64, data: u64, work: u64, scratch: u64) -> [(&'static str, &'static str, u64, u64); 4] {
    [
        ("data", "dataCarry", data, rounds * 2),
        ("work", "work", work, rounds * 2),
        ("scratch", "scratch", scratch, rounds * 4),
        ("exponent", "exponent", rounds, 1),
    ]
}

/// Every loss a full-board design declares beside its kick catalyst: the
/// approximate families' ceilings, the catalytic phase steps' ceilings and
/// the drivers' exact truncation tails, as one fraction of 1.
pub fn declared_claim(binding: &Value) -> Result<(BigUint, BigUint)> {
    let selection = &binding["submitted"];
    let design = &selection["submitted_full_run"]["design"];
    let geo = crate::accounting::binding_geometry(binding)?;
    let scale = Scale::new(geo.scratch_w as usize);
    let mut total = BigUint::zero();
    for (name, role, width, count) in families(geo.x_w, geo.data_carry_w, geo.work_w, geo.scratch_w) {
        let q = &design["qft"][name];
        let d = &selection["submitted_aqft_driver"][role];
        if d.is_object() {
            total += driver_tail(&scale, width as usize, count, d)?;
        } else if q["target"] == "approximate"
            || matches!(
                q["backend"].as_str(),
                Some("catalytic" | "mb_linear_a" | "mb_linear_b")
            )
        {
            if let Some(text) = q["max_error"].as_str() {
                total += scale.allowance(text)?;
            }
        }
    }
    // On an ancilla-free walk a catalytic step is a kick of the walk's one
    // gradient: its ceiling bounds that gradient's rounding claim instead
    // of being reserved beside it.
    if let Some(steps) = design["phase_product"]
        .as_object()
        .filter(|_| binding["request"]["overflow"] != "shave")
    {
        for step in steps.values() {
            if let Some(text) = step["max_error"].as_str() {
                total += scale.allowance(text)?;
            }
        }
    }
    Ok((total, scale.unit.clone()))
}

/// The exact tail one driver drops, without pricing its circuit.
fn driver_tail(s: &Scale, w: usize, count: u64, d: &Value) -> Result<BigUint> {
    Ok(driver_shape(s, w, count, d)?.2)
}

fn driver_shape(
    s: &Scale,
    w: usize,
    count: u64,
    d: &Value,
) -> Result<(u64, u64, BigUint, &'static str, usize)> {
    let (kind, parameter) = match d["choice"].as_str() {
        Some("classic") => ("classic", d["m"].as_u64()),
        Some("directCT") => ("directCT", d["t"].as_u64()),
        Some("arithmeticCT") => ("arithmeticCT", d["t"].as_u64()),
        _ => return Err("non_native_driver"),
    };
    let p = parameter.ok_or("driver_parameter")? as usize;
    let coeff = &s.unit / 7u32 * 44u32;
    let (base, rotations, tail) = if kind == "classic" {
        if p > w {
            return Err("classic_depth_exceeds_width");
        }
        let depth = p;
        let (b, r) = cost(w, depth.saturating_sub(1));
        let n = w - depth;
        let residual = if n == 0 {
            BigUint::zero()
        } else {
            ((&coeff >> w) * ((BigUint::from(n - 1) << n) + 1u32)).min(&s.unit * 2u32)
        };
        (b, r, residual)
    } else {
        // Group equal split nodes; the retained cross pairs are the high
        // min(t,l) by min(t,r) rectangle in every butterfly.
        let mut nodes = std::collections::BTreeMap::from([(w, 1u64)]);
        let (mut b, mut r, mut residual) = (0, 0, BigUint::zero());
        while let Some((n, copies)) = nodes.pop_last() {
            if n < 2 {
                continue;
            }
            let (left, right) = (n / 2, n - n / 2);
            for half in [left, right] {
                *nodes.entry(half).or_default() += copies;
            }
            let (u, v) = (left.min(p), right.min(p));
            let pairs = (u * v) as u64;
            let second = u64::from(u >= 2) + u64::from(v >= 2);
            b += copies * (4 * pairs + second);
            r += copies * (pairs - 1 - second);
            let ones = |bits: usize| (BigUint::one() << bits) - 1u32;
            let omitted = ones(left) * ones(right) - ((ones(u) * ones(v)) << (n - u - v));
            residual += (&coeff >> n) * omitted * copies;
        }
        (b, r, residual.min(&s.unit * 2u32))
    };
    Ok((base, rotations, tail * count, kind, p))
}

/// One driver's replacement, priced as the circuit the request builds: an
/// arithmeticCT driver on an ancilla-free walk is the walk's own CT, charged
/// on the design's one shared kick catalyst at the run's delta.
fn driver(
    s: &Scale,
    w: usize,
    count: u64,
    d: &Value,
    request: &Value,
    geo: &forshor_schema::geometry::OrderFindingGeometry,
    delta: Option<(u128, u128)>,
    shared: native_borrow::KickWidth,
) -> Result<Replacement> {
    let (base, rotations, bound, kind, p) = driver_shape(s, w, count, d)?;
    let (base, rotations, workspace) = if kind == "arithmeticCT" && request["overflow"] == "shave" {
        native_borrow::arithmetic_ct_shared(request, geo, w as u64, p as u64, delta, shared)
            .map_err(|_| "arithmetic_ct_range")?
    } else if kind == "arithmeticCT" {
        let (base, rotations, workspace, _, _) =
            native_census::arithmetic_ct(request, geo, w as u64, p as u64)
                .map_err(|_| "arithmetic_ct_range")?;
        (base, rotations, workspace)
    } else {
        (base, rotations, 1)
    };
    Ok(Replacement {
        kind,
        parameter: p,
        base,
        rotations,
        reserve: bound.clone(),
        bound,
        catalyst: 0,
        workspace: workspace as usize,
    })
}

// A change to the synthesis method cannot make an unaffordable transform
// affordable. Test exact driver tails before selecting any pricing backend.
pub fn check_driver(
    selection: &Value,
    plan: &Value,
    geo: &forshor_schema::geometry::OrderFindingGeometry,
) -> Result<()> {
    // Enforce explicit m <= w on hybrid classic cuts (`HRS-PP-hybrid`,
    // both `grow` / `native_hrs` and `shave` / `native_j5hybrid`) using exact
    // the odd-board slot widths so `m > w` never silently clamps to `w`.
    if let Some(cuts) = selection
        .get("submitted_hybrid_approx_ct")
        .and_then(Value::as_object)
    {
        for (slot, width) in [
            ("t1", geo.work_w),
            ("t2", geo.data_carry_w),
            ("t5", geo.work_w),
            ("wide", geo.data_carry_w + 1),
            ("carry", geo.data_carry_w),
            ("accum", geo.data_carry_w),
            ("low", geo.work_w),
        ] {
            let Some(entry) = cuts.get(slot) else {
                continue;
            };
            if entry["cut"] == "classic" {
                let m = entry
                    .get("m")
                    .or_else(|| entry.get("t"))
                    .and_then(Value::as_u64)
                    .ok_or("driver_parameter")?;
                if m > width {
                    return Err("classic_depth_exceeds_width");
                }
            }
        }
    }
    let Some(roles) = selection.get("submitted_aqft_driver") else {
        return Ok(());
    };
    let scale = Scale::new(geo.scratch_w as usize);
    let digits = plan["remaining_after_declarations"]
        .as_str()
        .and_then(|s| s.strip_prefix("0."))
        .ok_or("driver_pool")?;
    let mut remainder = digits.parse::<BigUint>().map_err(|_| "driver_pool")? * &scale.decimal;
    for (role, width, calls) in [
        ("work", geo.work_w as usize, 2 * geo.x_w),
        ("dataCarry", geo.data_carry_w as usize, 2 * geo.x_w),
        ("scratch", geo.scratch_w as usize, 4 * geo.x_w),
    ] {
        let Some(setting) = roles.get(role) else {
            continue;
        };
        // Both CT constructions drop the same high-bit rectangles. Only the
        // retained middle products and their workspace differ.
        let mut parameters = setting.clone();
        if parameters["choice"] == "arithmeticCT" {
            parameters["choice"] = json!("directCT");
        }
        let bound = driver_tail(&scale, width, calls, &parameters)?;
        if bound >= remainder {
            return Err("transform_pool_exhausted");
        }
        remainder -= bound;
    }
    Ok(())
}

/// `price` at the run's delta, on the design's one shared kick catalyst.
/// `kick_claim` is the fraction of 1 that catalyst's rounding and its
/// preparation reserve together: it is charged against the same pool as
/// every other declared loss.
pub fn price_at(
    reference: &Value,
    binding: &Value,
    plan: &Value,
    delta: Option<(u128, u128)>,
    shared: native_borrow::KickWidth,
    kick_claim: Option<(BigUint, BigUint)>,
) -> Result<Value> {
    let geo = crate::accounting::binding_geometry(binding)?;
    let selection = &binding["submitted"];
    let run = &plan["order_finding"];
    let design = &selection["submitted_full_run"]["design"];
    if run["comparator"] != "scratch"
        || selection.get("submitted_phase_leaf").is_some()
        || selection.get("submitted_primitive").is_some()
        || design.get("synthesis").is_some()
    {
        return Err("other_overlay");
    }
    let number = |v: &Value| v.as_u64().ok_or("component_missing");
    let widths = &reference["widths"];
    let rounds = number(&widths["xW"])?;
    let families = [
        ("data", "dataCarry", number(&widths["yW"])? + 1, rounds * 2),
        ("work", "work", number(&widths["workW"])?, rounds * 2),
        (
            "scratch",
            "scratch",
            number(&widths["scratchW"])?,
            rounds * 4,
        ),
        ("exponent", "exponent", rounds, 1),
    ];
    let max_width = families.iter().map(|f| f.2).max().ok_or("widths")?;
    if max_width > forshor_schema::geometry::limits::MAX_SCRATCH_WIDTH {
        return Err("transform_width");
    }
    let scale = Scale::new(max_width as usize);
    let mut base = number(&reference["base_T"])?;
    let mut rotations = number(&reference["rotations"])?;
    let (mut workspace, mut catalyst) = (0usize, 0usize);
    let mut reserved = BigUint::zero();
    let mut changes = json!({});
    for (name, role, width, count) in families {
        let q = &design["qft"][name];
        if q.get("rotation_backend").is_some() {
            return Err("other_rotation_method");
        }
        let d = &selection["submitted_aqft_driver"][role];
        let replaced = d.is_object()
            || q["target"] == "approximate"
            || matches!(
                q["backend"].as_str(),
                Some("catalytic" | "mb_linear_a" | "mb_linear_b")
            );
        if !replaced {
            continue;
        }
        let mut parts = reference["parts"]
            .as_array()
            .ok_or("parts")?
            .iter()
            .filter(|x| x["site"] == "qft" && x["xw"] == width);
        let old = parts.next().ok_or("inactive_transform")?;
        if parts.next().is_some() || old["count"] != count || width < 2 {
            return Err("ambiguous_transform");
        }
        let change = if d.is_object() {
            driver(&scale, width as usize, count, d, &binding["request"], &geo, delta, shared)?
        } else {
            band(&scale, width as usize, count, q)?
        };
        if change.bound > change.reserve {
            return Err("transform_ceiling");
        }
        reserved += &change.reserve;
        let replace = |current: u64, field: &str, amount: u64| {
            method_rules::replace(current, number(&old[field])?, amount, count).ok_or("count_range")
        };
        base = replace(base, "base", change.base)?;
        rotations = replace(rotations, "rotations", change.rotations)?;
        catalyst = catalyst.max(change.catalyst);
        workspace = workspace.max(change.workspace);
        changes[name] = json!({"width":width,"calls":count,"kind":change.kind,"parameter":change.parameter,
            "replaced":old,"per_call_base":change.base,"per_call_rotations":change.rotations,
            "bound_units":change.bound.to_string(),"reserved_units":change.reserve.to_string(),"workspace":change.workspace});
    }
    if let Some(steps) = design["phase_product"]
        .as_object()
        .filter(|x| !x.is_empty())
    {
        if !steps.values().all(|v| v["backend"] == "catalytic") {
            return Err("different_phase_overlay");
        }
        // On an ancilla-free walk the steps are already the walk's own
        // AF-B2r kicks (`phase_steps`), on its one gradient; the kick's claim
        // below covers their rounding.
        if binding["request"]["overflow"] == "shave" {
            if binding["request"]["phase_steps"].as_object().map(|m| m.len()) != Some(steps.len()) {
                return Err("phase_requires_grow");
            }
            for (key, step) in steps {
                changes[key] = json!({"kind": "af_b2r_kick", "realized_as":
                    "AF-B2r register kicks at this step's sites, on the walk's one gradient",
                    "max_error": step["max_error"], "max_leaf_bits": step.get("max_leaf_bits"),
                    "workspace": 0});
            }
        }
        for (key, change) in step_changes(binding, reference)?
            .as_object()
            .ok_or("step_changes")?
        {
            reserved += scale.allowance(steps[key]["max_error"].as_str().ok_or("phase_budget")?)?;
            base = method_rules::replace(
                base,
                number(&change["old_base"])?,
                number(&change["new_base"])?,
                1,
            )
            .ok_or("step_overflow")?;
            rotations = rotations
                .checked_sub(number(&change["rotations_removed"])?)
                .ok_or("missing_phase_rotations")?;
            workspace = workspace.max(number(&change["workspace"])? as usize);
            catalyst = catalyst.max(number(&change["W"])? as usize);
            changes[key] = change.clone();
        }
    }
    // The shared kick catalyst's own rounding and preparation come out of
    // the same pool as the declared ceilings above.
    if let Some((num, den)) = kick_claim {
        if den.is_zero() {
            return Err("transform_pool_exhausted");
        }
        reserved += (num * &scale.unit + (&den - 1u32)) / den;
    }
    settle(
        reference, &scale, base, rotations, workspace, catalyst, reserved, changes, delta,
    )
}

/// Steps 2/4 share the same constants. Steps 1/5 apply one multiplier per
/// exponent power. Reuse a single error and cost settlement for both.
fn dynamic_step(
    request: &Value,
    geo: &forshor_schema::geometry::OrderFindingGeometry,
    part: &Value,
    step: u8,
    selected: &Value,
) -> Result<Value> {
    let amount = selected["max_error"].as_str().ok_or("phase_budget")?;
    let calls = part["count"].as_u64().ok_or("phase_calls")?;
    let cutoff = selected["max_leaf_bits"].as_u64();
    let mut change = if matches!(step, 1 | 5) {
        let (leaves, rounds) = native_rounds::factors(request, geo, part, step).map_err(|e| {
            if e.starts_with(census_budget::EXCEEDED) {
                "census_budget_exceeded"
            } else if e.contains("time limit") {
                "component_timeout"
            } else {
                "round_factor_scope"
            }
        })?;
        if rounds.len() as u64 != calls {
            return Err("wrong_round_count");
        }
        native_catalytic::controlled_at(&leaves, &rounds, amount, cutoff, geo.scratch_w)
    } else {
        let leaves = native_grow::leaves(request, geo, part, step).map_err(|e| {
            if e.starts_with(census_budget::EXCEEDED) {
                "census_budget_exceeded"
            } else if e.contains("time limit") {
                "component_timeout"
            } else {
                "grow_leaf_scope"
            }
        })?;
        native_catalytic::choose_at(&leaves, calls, amount, cutoff, geo.scratch_w)
    }
    .map_err(|s| match s.as_str() {
        "phase_grid_unavailable" => "phase_grid_unavailable",
        "phase_grid_boundary" => "phase_grid_boundary",
        "no_catalytic_shape" => "no_catalytic_shape",
        "phase_round_worker" => "component_worker_error",
        e if e.contains("time limit") => "component_timeout",
        _ => "phase_grid_limit",
    })?;
    let initial = part["base"].as_u64().ok_or("missing_phase_charge")?;
    let shell = change["shell_delta"].as_i64().ok_or("shell_delta")?;
    let adds = change["ands"]
        .as_u64()
        .and_then(|n| n.checked_mul(4))
        .ok_or("step_overflow")?;
    let base = initial
        .checked_add_signed(shell)
        .and_then(|n| n.checked_add(adds))
        .ok_or("step_overflow")?;
    let leaf = change["leaf_qubits"].as_u64().ok_or("leaf_workspace")?;
    let peak = part["phase_extra"]
        .as_u64()
        .and_then(|n| n.checked_add(leaf))
        .ok_or("phase_workspace")?;
    change["old_base"] = json!(initial);
    change["new_base"] = json!(base);
    change["workspace"] = json!(peak);
    change["calculation"] = json!("dynamic_rational_grid");
    Ok(change)
}

pub fn step_changes(binding: &Value, reference: &Value) -> Result<Value> {
    let steps = binding["submitted"]["submitted_full_run"]["design"]["phase_product"]
        .as_object()
        .ok_or("steps")?;
    if binding["request"]["overflow"] == "shave" && binding["request"].get("phase_steps").is_some() {
        return Ok(json!({}));
    }
    if binding["request"]["overflow"] != "grow" {
        return Err("phase_requires_grow");
    }
    let mut changes = json!({});
    for (key, selected) in steps {
        if selected["backend"] != "catalytic" {
            continue;
        }
        let (index, step) = match key.as_str() {
            "step1" => (0, 1),
            "step5" => (1, 5),
            "step2" => (2, 2),
            "step4" => (3, 4),
            _ => return Err("phase_role"),
        };
        changes[key] = dynamic_step(
            &binding["request"],
            &crate::accounting::binding_geometry(binding)?,
            &reference["parts"][index],
            step,
            selected,
        )?;
    }
    Ok(changes)
}

fn settle(
    reference: &Value,
    scale: &Scale,
    base: u64,
    rotations: u64,
    workspace: usize,
    catalyst: usize,
    reserved: BigUint,
    changes: Value,
    delta: Option<(u128, u128)>,
) -> Result<Value> {
    let number = |v: &Value| v.as_u64().ok_or("component_missing");
    if changes == json!({}) {
        return Err("no_transform");
    }
    let pool = match delta {
        Some((dn, dd)) if (dn, dd) != (1, 100) => {
            &scale.unit * BigUint::from(dn) / (BigUint::from(dd) * 2u32)
        }
        _ => &scale.unit / 200u32,
    };
    // A kicked walk has no rotations left to synthesise: its whole pool may
    // be reserved. With rotations remaining, some pool must survive for them.
    if reserved > pool || (rotations > 0 && reserved == pool) {
        return Err("transform_pool_exhausted");
    }
    let available = &pool - &reserved;
    let prep = if catalyst > 0 {
        (&pool / 10u32).min(&available / 2u32)
    } else {
        BigUint::zero()
    };
    let rest = &available - &prep;
    let rate = |eps: f64| 3.075 * (1.0 / eps).log2() + 0.86;
    let (eps, rot_rate) = if rotations == 0 {
        (0.0, 0.0)
    } else {
        let eps = lower(&rest, &(&scale.unit * rotations))?;
        (eps, rate(eps))
    };
    let (prep_t, prep_precision) = if catalyst == 0 {
        (0.0, Value::Null)
    } else {
        if catalyst < 4 {
            return Err("small_catalyst");
        }
        let count = catalyst - 3;
        let m = count as f64;
        let model = lower(&prep, &scale.unit)? / m;
        let tolerance = lower(&prep, &(&scale.unit * count))?;
        (
            m * rate(model) + 1.0,
            json!({"count":count,"model_input":model,"per_use_down":tolerance}),
        )
    };
    let regs = number(&reference["registers"])?;
    let q = method_rules::peak(
        number(&reference["Q"])?,
        regs,
        workspace as u64,
        catalyst as u64,
    )
    .ok_or("workspace_range")?;
    Ok(
        json!({"Q":q,"T":base as f64+rotations as f64*rot_rate+prep_t,"T_kind":"FIT",
        "base_T":base,"rotations":rotations,"rate":rot_rate,"eps":eps,"changes":changes,
        "catalyst":catalyst,"prep_T":prep_t,"prep_precision":prep_precision,"reference_Q":reference["Q"],"registers":regs,
        "budget":{"denominator":scale.unit.to_string(),"pool":pool.to_string(),"reserved":reserved.to_string(),
        "preparation":prep.to_string(),"synthesis":rest.to_string()},"scope":"one logical order-finding run; #397 scratch QFT model"}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hybrid_approx_ct_classic_refuses_m_gt_w_and_accepts_m_eq_w() {
        let plan = json!({});
        for (slot, width) in [("t1", 2347u64), ("t2", 2049u64), ("t5", 2347u64)] {
            for key in ["m", "t"] {
                let ok_sel = json!({
                    "submitted_hybrid_approx_ct": {
                        "schema": "forshor.hybrid-approx-ct/v2",
                        slot: {"cut": "classic", key: width}
                    }
                });
                assert!(check_driver(&ok_sel, &plan, &forshor_schema::geometry::OrderFindingGeometry::for_n(2048).unwrap()).is_ok(), "{slot}/{key} m==w must pass");
                let bad_sel = json!({
                    "submitted_hybrid_approx_ct": {
                        "schema": "forshor.hybrid-approx-ct/v2",
                        slot: {"cut": "classic", key: width + 1}
                    }
                });
                assert_eq!(
                    check_driver(&bad_sel, &plan, &forshor_schema::geometry::OrderFindingGeometry::for_n(2048).unwrap()),
                    Err("classic_depth_exceeds_width"),
                    "{slot}/{key} m==w+1 must refuse"
                );
            }
        }
    }
}
