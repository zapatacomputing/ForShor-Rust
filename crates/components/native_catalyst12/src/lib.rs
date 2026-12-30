//! Conditional #397 phase-product overlay for an unmodified I1 assembly.
//! See ../README.md for instance selectors, exact error units and sharing scope.
#![forbid(unsafe_code)]

mod paths;
pub mod rounds;

use native_assembly::Tail;
use num_bigint::{BigInt, BigUint};
use serde_json::{json, Value};
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, String>;
type Leaf = (BigInt, BigUint, u64, u64, u64);

fn number(value: &Value) -> Result<u64> {
    value
        .as_u64()
        .ok_or_else(|| "expected unsigned count".into())
}

fn decimal(value: &Value) -> Result<BigUint> {
    let text = value.as_str().ok_or("expected decimal string")?;
    if text.len() > forshor_schema::geometry::limits::decimal_digits as usize || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid or oversized decimal string".into());
    }
    text.parse().map_err(|_| "invalid decimal string".into())
}

struct Choice<'a> {
    step: &'a str,
    allowance: &'a str,
    cutoff: Option<u64>,
    modulus: BigUint,
    base: Option<BigUint>,
    bases: Option<forshor_schema::GeneratorSchedule>,
}

impl<'a> Choice<'a> {
    fn parse(step: &'a str, input: &'a Value) -> Result<Self> {
        let controlled = match step {
            "step1" | "step5" => true,
            "step2" | "step4" => false,
            _ => return Err(format!("unknown catalytic role: {step}")),
        };
        for key in input
            .as_object()
            .ok_or("expected catalytic selector")?
            .keys()
        {
            match key.as_str() {
                "N" | "max_error" | "max_leaf_bits" => (),
                "a" | "bases" if controlled => (),
                _ => return Err(format!("{step}: unsupported catalytic key {key}")),
            }
        }
        let allowance = input["max_error"]
            .as_str()
            .filter(|s| s.len() <= 64)
            .ok_or("max_error")?;
        let cutoff = input.get("max_leaf_bits").map(number).transpose()?;
        if cutoff == Some(0) {
            return Err("max_leaf_bits must be positive".into());
        }
        let modulus = decimal(&input["N"])?;
        if !(2..=u64::from(forshor_schema::geometry::MAX_N)).contains(&modulus.bits()) || !modulus.bit(0) {
            return Err("expected odd 2..4096-bit N".into());
        }
        let (base, bases) = if controlled {
            if input.get("a").is_some() && input.get("bases").is_some() {
                return Err("conflicting catalytic base and bases".into());
            }
            if let Some(bs) = input.get("bases") {
                (None, Some(forshor_schema::parse_bases(modulus.clone(), bs)?))
            } else {
                (Some(decimal(&input["a"])?), None)
            }
        } else {
            (None, None)
        };
        Ok(Self {
            step,
            allowance,
            cutoff,
            modulus,
            base,
            bases,
        })
    }
}

// Replaying I1 binds not only the selected request but the other owners whose
// reserves decided its placement. Never rebalance using the new workspace.
fn bind(
    roles: &Value,
    ledger: &Value,
    n: u64,
    total_rotations: u64,
    replay: bool,
) -> Result<Vec<Value>> {
    let parts = ledger["parts"].as_array().ok_or("assembly parts")?;
    let scratch = number(&ledger["scratch"])?;
    let work = scratch.checked_sub(n + 3).ok_or("assembly widths")?;
    if scratch > forshor_schema::geometry::limits::MAX_SCRATCH_WIDTH {
        return Err("catalytic scratch limit".into());
    }
    let calls = number(&parts.last().ok_or("empty assembly")?["count"])?;
    let tail = if roles.get("exponent").is_some() {
        Tail::Split
    } else if parts.iter().any(|p| p["role"] == "feedback") {
        Tail::Feedback
    } else {
        Tail::External
    };
    if replay && &native_assembly::assemble(roles, n, work, calls, tail)? != ledger {
        return Err("stale or mismatched I1 assembly".into());
    }
    let mut rotations = BigUint::default();
    for p in parts {
        rotations += decimal(&p["rotations"])?;
    }
    if rotations != BigUint::from(total_rotations) {
        return Err("assembly rotation total mismatch".into());
    }
    Ok(parts.clone())
}

fn transform(choice: &Choice, request: &Value, part: &mut Value, scratch: u64) -> Result<Value> {
    if part["reference"]["kernel"] != "grow" {
        return Err("catalysis requires an exact grow PhaseProduct".into());
    }
    let calls = number(&part["count"])?;
    let cutoff = choice.cutoff;
    let allowance = choice.allowance;
    let (mut grid, rounds) = if let Some(sched) = &choice.bases {
        if sched.total_rounds() != calls {
            return Err("catalytic multi-generator round count mismatch".into());
        }
        let factors = rounds::factors_schedule(choice.step, sched)?;
        let leaves = paths::leaves(request, part, None)?;
        let grid = native_catalytic::controlled_at(&leaves, &factors, allowance, cutoff, scratch)?;
        let per_call = rounds::per_call(&leaves, &factors, &grid)?;
        (grid, Some(per_call))
    } else if let Some(a) = &choice.base {
        let factors = rounds::factors(choice.step, a, &choice.modulus, calls)?;
        let leaves = paths::leaves(request, part, None)?;
        let grid = native_catalytic::controlled_at(&leaves, &factors, allowance, cutoff, scratch)?;
        let per_call = rounds::per_call(&leaves, &factors, &grid)?;
        (grid, Some(per_call))
    } else {
        // #397 step_phi / 2: work + carry for step2, cmpLtNWWidth for step4.
        let bits = if choice.step == "step2" {
            scratch - 2
        } else {
            scratch
        };
        let leaves = paths::leaves(request, part, Some((&choice.modulus, bits)))?;
        // I1 allocates one grid per selected shape with a cutoff. Bound this
        // frontier at the same 32 shapes as I1's controlled lane.
        if let Some(limit) = cutoff {
            let mut shapes = BTreeSet::new();
            for (_, _, x, z, _) in &leaves {
                if x + z <= limit && shapes.insert((*x, *z)) && shapes.len() > 32 {
                    return Err("catalytic shape limit".into());
                }
            }
        }
        (
            native_catalytic::choose_at(&leaves, calls, allowance, cutoff, scratch)?,
            None,
        )
    };
    replace(part, &mut grid, calls, rounds)?;
    Ok(grid)
}

fn replace(part: &mut Value, grid: &mut Value, calls: u64, rounds: Option<Vec<u64>>) -> Result<()> {
    let old_base = decimal(&part["base_T"])?;
    let old_rot = decimal(&part["rotations"])?;
    let saving = grid["shell_delta"]
        .as_i64()
        .filter(|d| *d <= 0)
        .ok_or("expected nonpositive shell delta")?
        .unsigned_abs();
    let ands = number(&grid["ands"])?;
    let removed = number(&grid["rotations_removed"])?;
    if saving % calls != 0
        || removed % calls != 0
        || old_base < saving.into()
        || old_rot < removed.into()
    {
        return Err("catalytic charge mismatch".into());
    }
    let shell = (old_base - saving) / calls;
    let base = &shell * calls + BigUint::from(ands) * 4u32;
    let rot = old_rot - removed;
    let mut per_call = json!({"rotations":(&rot / calls).to_string()});
    if let Some(rows) = rounds.filter(|v| v.windows(2).any(|pair| pair[0] != pair[1])) {
        let prices: Vec<_> = rows.iter().map(|a| (&shell + 4 * a).to_string()).collect();
        per_call["base_T_by_round"] = json!(prices);
    } else {
        if ands % calls != 0 {
            return Err("nonuniform shared grid".into());
        }
        per_call["base_T"] = json!((&base / calls).to_string());
    }
    let workspace = number(&part["phase_extra"])?
        .checked_add(number(&grid["leaf_qubits"])?)
        .ok_or("catalytic workspace overflow")?;
    grid["workspace"] = json!(workspace);
    grid["old_base_T"] = part["base_T"].clone();
    grid["old_rotations"] = part["rotations"].clone();
    grid["old_phase_extra"] = part["phase_extra"].clone();
    part["base_T"] = json!(base.to_string());
    part["rotations"] = json!(rot.to_string());
    part["per_call"] = per_call;
    part["phase_extra"] = json!(workspace);
    part["reference"]["overlay"] = json!("catalytic");
    Ok(())
}

/// Replace selected grow sites and append one shared preparation. T counts are
/// unsynthesized. `total_rotations` must be the sum of the input parts.
pub fn apply(
    roles: &Value,
    ledger: &Value,
    choices: &Value,
    total_rotations: u64,
) -> Result<Value> {
    evaluate(roles, ledger, choices, total_rotations, true)
}

/// Only for the internal composer, which just created and checked `ledger`
/// itself. The independent library entry above still replays supplied ledgers.
pub fn from_current_assembly(
    roles: &Value,
    ledger: &Value,
    choices: &Value,
    total_rotations: u64,
) -> Result<Value> {
    evaluate(roles, ledger, choices, total_rotations, false)
}

fn evaluate(
    roles: &Value,
    ledger: &Value,
    choices: &Value,
    total_rotations: u64,
    replay: bool,
) -> Result<Value> {
    let selectors = choices.as_object().ok_or("expected catalytic choices")?;
    let mut selected = Vec::new();
    let mut base = None;
    let mut bases = None;
    for (step, input) in selectors {
        let choice = Choice::parse(step, input)?;
        if let Some(a) = &choice.base {
            if bases.is_some() || base.as_ref().is_some_and(|b| b != a) {
                return Err("inconsistent catalytic bases".into());
            }
            base = Some(a.clone());
        }
        if let Some(bs) = &choice.bases {
            if base.is_some() || bases.as_ref().is_some_and(|b| b != bs) {
                return Err("inconsistent catalytic bases".into());
            }
            bases = Some(bs.clone());
        }
        selected.push(choice);
    }
    let modulus = &selected.first().ok_or("empty catalytic choices")?.modulus;
    if selected.iter().any(|c| c.modulus != *modulus) {
        return Err("inconsistent catalytic moduli".into());
    }
    let mut parts = bind(roles, ledger, modulus.bits(), total_rotations, replay)?;
    let scratch = number(&ledger["scratch"])?;
    let disjoint = number(&ledger["disjoint_extra"])?;
    let mut live = number(&ledger["live_extra"])?;
    let mut width = 0;
    let mut reserved = BigUint::default();
    let mut bound = BigUint::default();
    let mut steps = json!({});
    for choice in &selected {
        let role = choice.step;
        let part = parts
            .iter_mut()
            .find(|p| p["role"] == role)
            .ok_or("missing product")?;
        let grid = transform(choice, &roles[role], part, scratch).map_err(|err| {
            if err.starts_with(census_budget::EXCEEDED) {
                err
            } else {
                format!("{role}: {err}")
            }
        })?;
        width = width.max(number(&grid["W"])?);
        live = live.max(number(&grid["workspace"])?);
        reserved += units(&grid["reserved_units"])?;
        bound += units(&grid["bound_units"])?;
        steps[role] = grid;
    }
    // I1 transforms::settle: one T and W-3 synthesized rotations on the widest
    // persistent state. No synthesis price or preparation tolerance chosen here.
    let prep = json!({"base_T":"1", "rotations":(width - 3).to_string()});
    parts.push(json!({"role":"catalyst", "count":1, "phase_extra":0,
        "base_T":prep["base_T"], "rotations":prep["rotations"], "per_call":prep,
        "reference":{"kernel":"shared_gradient_preparation", "W":width}}));
    let total_live = live.checked_add(width).ok_or("live peak overflow")?;
    let extra = live
        .saturating_sub(disjoint)
        .checked_add(width)
        .ok_or("disjoint peak overflow")?;
    number(&ledger["Q_disjoint"])?
        .checked_add(extra)
        .ok_or("Q overflow")?;
    let denominator = (BigUint::from(10u32).pow(60) * 7u32) << usize::try_from(scratch).map_err(|_| "catalytic scratch limit")?;
    Ok(
        json!({"parts":parts, "extra_q":extra, "total_live_extra":total_live,
        "evidence":{"model":"#397 phase-step-cma-v1 / I1", "conditional":true,
            "choices":choices, "steps":steps, "W":width, "preparations":1,
            "denominator":denominator.to_string(), "bound_units":bound.to_string(),
            "reserved_units":reserved.to_string(),
            "obligations":["reserve step allowances plus preparation and residual synthesis error",
                "one persistent gradient; serial use of compatible slices with restoration",
                "fixed I1 placement; serial workspace reusable at each site",
                "instance and arithmetic semantics are caller obligations"]}}),
    )
}

// The common I1 error denominator is wider than any accepted instance input.
fn units(value: &Value) -> Result<BigUint> {
    value
        .as_str()
        .ok_or("grid units")?
        .parse()
        .map_err(|_| "invalid grid units".into())
}
