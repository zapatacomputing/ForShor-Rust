//! Code reuse is distinct from state reuse. Resolve each chronological slot
//! before spending, and multiply a certificate by every charged occurrence.
use super::inventory::{integer, Angle, Inventory};
use crate::json::{object, Result};
use crate::size::algebra::nat;
use crate::{bytes, digest};
use native_guards::charge_occurrences;
use num_bigint::BigUint as Nat;
use num_traits::{One, Zero};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub(crate) fn ppb(units: &Nat) -> Nat {
    (units * 1_000_000_000u32 + (Nat::one() << 128usize) - 1u32) >> 128usize
}

fn assignments(inventory: &Inventory, table: &[Value]) -> Result<Vec<Vec<usize>>> {
    let mut defaults = BTreeMap::new();
    let mut owner = vec![None; inventory.targets.len()];
    for (index, row) in table.iter().enumerate() {
        object(row, &["angle", "implementation", "at"])?;
        let target = Angle::parse(&row["angle"])?;
        if let Some(subset) = row.get("at") {
            if inventory.multiplicities.is_some() {
                return Err("compressed_ordinal");
            }
            let slots = subset
                .as_array()
                .filter(|s| !s.is_empty())
                .ok_or("phase_ordinals")?;
            for slot in slots {
                let k = usize::try_from(integer(slot)?).map_err(|_| "phase_ordinal")?;
                if inventory.targets.get(k) != Some(&target) {
                    return Err("phase_ordinal_mismatch");
                }
                if owner[k].replace(index).is_some() {
                    return Err("duplicate_phase_ordinal");
                }
            }
        } else if defaults.insert(target, index).is_some() {
            return Err("duplicate_phase_target");
        }
    }
    let mut assigned = vec![Vec::new(); table.len()];
    for (k, target) in inventory.targets.iter().enumerate() {
        let index = owner[k]
            .or_else(|| defaults.get(target).copied())
            .ok_or("missing_phase_implementation")?;
        assigned[index].push(k);
    }
    if assigned.iter().any(Vec::is_empty) {
        return Err("unused_phase_implementation");
    }
    Ok(assigned)
}

struct Unit {
    error: Nat,
    event: Nat,
    worst: u64,
    lower: Nat,
    upper: Nat,
    measured: bool,
    evidence: Value,
}

fn verify(target: Angle, spec: &Value) -> Result<Unit> {
    match spec["kind"].as_str() {
        Some("word") => {
            object(spec, &["kind", "word"])?;
            let text = spec["word"]
                .as_str()
                .filter(|s| s.len() <= 65536)
                .ok_or("phase_word")?;
            let evidence = match target {
                Angle::Rational(n, d) => {
                    if d > 1 << 42 {
                        native_words::verify(if n == 1 { 1 } else { -1 }, d.trailing_zeros() + 1, text)
                    } else {
                        native_words::verify_pi(n.into(), d, text)
                    }
                }
                Angle::DyadicUnit { neg, exp } => {
                    native_words::verify(if neg { -1 } else { 1 }, exp + 1, text)
                }
            }
            .map_err(|_| "word_or_precision_limit")?;
            let worst = integer(&evidence["t_count"])?;
            let scaled = Nat::from(worst) << 128usize;
            Ok(Unit {
                error: nat(&evidence["error_units"])?,
                event: nat(&evidence["error_units"])?,
                worst,
                lower: scaled.clone(),
                upper: scaled,
                measured: false,
                evidence,
            })
        }
        Some("fallback" | "mixed_fallback") => {
            let Angle::Rational(n, d) = target else {
                return Err("channel_phase_domain");
            };
            if d > 1 << 42 {
                return Err("channel_phase_domain");
            }
            let (evidence, weights_sum_one) = native_channel14::verify_pi_checked(n.into(), d, spec)
                .map_err(|_| "fallback_protocol_or_limit")?;
            let worst = integer(&evidence["worst_t"])?;
            let lower = nat(&evidence["mean_t_lower_units"])?;
            let upper = nat(&evidence["mean_t_upper_units"])?;
            let ancilla = evidence["ancilla"].as_u64().unwrap_or(0);
            if !order_finding_s5::channel14_cost_invariant_ok(
                lower <= upper,
                upper <= (Nat::from(worst) << 128usize),
                ancilla,
                weights_sum_one,
            ) {
                return Err("channel_cost_invariant");
            }
            let error = nat(evidence.get("mean_operator_units").ok_or("branch_metric")?)?;
            Ok(Unit {
                error,
                event: nat(&evidence["error_units"])?,
                worst,
                lower,
                upper,
                measured: true,
                evidence,
            })
        }
        _ => Err("phase_implementation_kind"),
    }
}

pub(super) enum SettleOutcome {
    Checked(Value),
    RefusedBudget { required_ppb: String, limit_ppb: u64 },
}

pub(super) fn settle(
    inventory: &Inventory,
    implementations: &Value,
    ccx: Option<&Value>,
    averaged_metric: bool,
    limit_ppb: Option<u64>,
) -> Result<SettleOutcome> {
    let table = implementations
        .as_array()
        .filter(|v| v.len() <= 4096)
        .ok_or("phase_table")?;
    if bytes(implementations).len() > 1_048_576 {
        return Err("phase_table_size");
    }
    let slots = assignments(inventory, table)?;
    let mut checks = Vec::with_capacity(table.len());
    let mut error = inventory.omission.clone();
    let mut averaged = inventory.omission.clone();
    let mut worst = 0;
    let mut lower = Nat::zero();
    let mut upper = Nat::zero();
    let mut measured = 0;
    let mut cliffords = super::clifford::Ledger::default();
    let mut phases = 0;
    for (row, indices) in table.iter().zip(slots) {
        let target = inventory.targets[indices[0]];
        let implementation = &row["implementation"];
        let unit = verify(target, implementation)?;
        let count = indices.iter().map(|&index| inventory.count(index)).sum();
        let uses = charge_occurrences(0, count, inventory.copies).ok_or("phase_multiplicity")?;
        phases = charge_occurrences(phases, 1, uses).ok_or("phase_multiplicity")?;
        worst = charge_occurrences(worst, unit.worst, uses).ok_or("word_T_overflow")?;
        if unit.measured {
            measured = charge_occurrences(measured, 1, uses).ok_or("measurement_count")?;
        }
        let cost_error = &unit.error * uses;
        cliffords.add(implementation, &unit.evidence, uses)?;
        error += &cost_error;
        let event_cost = unit.event * uses;
        averaged += &event_cost;
        lower += unit.lower * uses;
        upper += unit.upper * uses;
        checks.push(
            json!({"angle":target.value(),"implementation_sha256":digest(&bytes(implementation)),
            "kind":implementation["kind"],"ordinals":indices,"charged_occurrences":uses,
            "charged_trajectory_units":cost_error.to_string(),"charged_channel_units":event_cost.to_string(),"unit":unit.evidence}),
        );
    }
    if phases != inventory.copies * inventory.per_pass() {
        return Err("occurrence_partition");
    }
    let ccx_count = charge_occurrences(0, inventory.ccx, inventory.copies).ok_or("ccx_count")?;
    let toffoli = match ccx {
        None => Value::Null,
        Some(v) if v == "exact7" && ccx_count > 0 => {
            native_ccx14::contract().map_err(|_| "ccx_certificate")?
        }
        Some(_) => return Err("ccx_selection_or_inactive"),
    };
    let incomplete = ccx_count > 0 && toffoli.is_null();
    let gates = cliffords.finish(inventory, if incomplete { 0 } else { ccx_count })?;
    let t_per_ccx = if toffoli.is_null() {
        0u64
    } else {
        let tpc = integer(&toffoli["t_count"])?;
        let _ = order_finding_s5::ccx14_t_charge(ccx_count, tpc).ok_or("ccx_T_overflow")?;
        tpc
    };
    let scale = Nat::one() << 128usize;
    let ceiling = ppb(&error);
    let event = averaged.clone().min(scale);
    let event_ppb = ppb(&event);
    let effective_limit = limit_ppb.unwrap_or(1_000_000_000u64);
    let effective_ppb = if averaged_metric { &event_ppb } else { &ceiling };
    let err_le_budget = effective_ppb <= &Nat::from(effective_limit);
    let (toffoli_t, combined, settled_named_q) = match order_finding_s5::plan_cost_order_finding_settle(
        worst,
        ccx_count,
        t_per_ccx,
        inventory.named,
        measured,
        err_le_budget,
    ) {
        Some(v) => v,
        None if !err_le_budget => {
            return Ok(SettleOutcome::RefusedBudget {
                required_ppb: effective_ppb.to_string(),
                limit_ppb: effective_limit,
            });
        }
        None => return Err("combined_T_overflow"),
    };
    let fixed = Nat::from(toffoli_t) << 128usize;
    Ok(SettleOutcome::Checked(
        json!({"sites":checks,"phase_occurrences":phases,"ccx_occurrences":ccx_count,"ccx_lowering":toffoli,
        "measurements_and_resets":measured,"extra_clean_ancillas":u64::from(measured>0),
        "cliffords":gates,"clifford_scope":"per-gate upper counts, means in 2^-128; X reset on failure, S groups both directions, W is global; unresolved CCX excluded",
        "named_Q":settled_named_q,"phase_T_upper":worst,"ccx_T":if incomplete{None}else{Some(toffoli_t)},
        "T_exact":if !incomplete && measured==0{Some(combined)}else{None},
        "T_upper":if incomplete{None}else{Some(combined)},
        "mean_T_units":if incomplete{None}else{Some([(&lower+&fixed).to_string(),(&upper+&fixed).to_string()])},
        "phase_mean_T_units":[lower.to_string(),upper.to_string()],"unpriced_toffolis":if incomplete{ccx_count}else{0},
        "unit":"2^-128","error_units":error.to_string(),"error_ppb_ceil":ceiling.to_string(),
        "omission_units":inventory.omission.to_string(),
        "trajectory_units":error.to_string(),"averaged_channel_units":averaged.to_string(),"averaged_channel_ppb_ceil":ppb(&averaged).to_string(),
        "event_loss_upper_units":event.to_string(),"metric":if measured==0{"aligned_operator_norm"}else{"expected_aligned_branch_operator_norm"},
        "scope":"ordered selected component only; no guarantee for omitted program operations or hardware noise",
        "assumptions":["complete normalized joint state, ideal Clifford and any unlowered CCX, no outer coherent control",
        "branch phase is aligned only after the physical conditional operation; all unconditional word angles are in pi units",
        "fresh independent draws and an isolated clean ancilla reset for each measured site; classical processing excluded",
        "averaged channel: measurement and mixture records discarded after correction, no retries or downstream conditioning; half diamond bound for channel sites, operator bound for direct sites"]}),
    ))
}
