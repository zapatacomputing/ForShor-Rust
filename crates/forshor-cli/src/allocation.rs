//! Commit a full logical bill only after reconciling its workspace and
//! approximation allocations. The component builds supply their own counts;
//! no participant-supplied resource totals enter this boundary.
use crate::json::Result;
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{json, Value};

fn integer(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("ledger_integer")
}

fn units(v: &Value) -> Result<BigUint> {
    if let Some(n) = v.as_u64() {
        return Ok(n.into());
    }
    v.as_str()
        .and_then(|s| s.parse().ok())
        .ok_or("ledger_units")
}

fn fraction(v: &Value) -> Result<(BigUint, BigUint)> {
    let s = v.as_str().ok_or("ledger_fraction")?;
    if s == "0" {
        return Ok((0u32.into(), 1u32.into()));
    }
    let parse = |t: &str| t.parse::<BigUint>().map_err(|_| "ledger_fraction");
    if let Some((n, d)) = s.split_once('/') {
        let den = parse(d)?;
        if !den.is_zero() {
            return Ok((parse(n)?, den));
        }
    }
    if let Some((n, e)) = s.split_once("e-") {
        let power = e.parse::<u32>().map_err(|_| "ledger_fraction")?;
        if power <= 128 {
            return Ok((parse(n)?, BigUint::from(10u32).pow(power)));
        }
    }
    Err("ledger_fraction")
}

fn equal_pool_ok(budget: &Value, names: &[&str]) -> Result<bool> {
    let denominator = units(&budget["denominator"])?;
    let mut used = BigUint::zero();
    for name in names {
        used += units(&budget[*name])?;
    }
    Ok(!denominator.is_zero() && used * 200u32 == denominator)
}

fn check_synthesis_ok(budget: &Value) -> Result<bool> {
    let (mut total, mut den) = (BigUint::zero(), BigUint::from(1u32));
    for name in ["reserved_before_rotations", "for_rotations", "unallocated"] {
        let (n, d) = fraction(&budget[name])?;
        total = total * &d + n * &den;
        den *= d;
    }
    Ok(total * 200u32 == den)
}

// Convert a represented nonnegative binary64 charge exactly to units of 2^-1074.
fn represented(v: &Value) -> Result<BigUint> {
    let x = v
        .as_f64()
        .filter(|x| x.is_finite() && *x >= 0.0)
        .ok_or("nonfinite_charge")?;
    let e = (x.to_bits() >> 52) & 2047;
    let mantissa = x.to_bits() & ((1u64 << 52) - 1);
    if e == 0 {
        return Ok(mantissa.into());
    }
    Ok(BigUint::from(mantissa + (1u64 << 52)) << (e - 1))
}

fn budget_check(b: &Value) -> Result<(&'static str, bool, &'static str)> {
    if let Some(s) = b.get("error_budget") {
        let ok = check_synthesis_ok(s)?;
        return Ok(("synthesis_partition", ok, "synthesis_mismatch"));
    }
    let Some(v) = b.get("budget") else {
        return Ok(("reference_pool", b.get("Q").is_some(), "allocation_mismatch"));
    };
    if v.get("residual_units").is_some() {
        let ok = equal_pool_ok(
            v,
            &[
                "rounding_units",
                "preparation_units",
                "unused_units",
                "residual_units",
            ],
        )?;
        return Ok(("parity_triples", ok, "allocation_mismatch"));
    }
    if v.get("cut_units").is_some() {
        let ok = if v.get("phase_units").is_some() {
            equal_pool_ok(
                v,
                &[
                    "cut_units",
                    "family_units",
                    "phase_units",
                    "prep_units",
                    "synthesis_units",
                ],
            )?
        } else {
            equal_pool_ok(
                v,
                &["cut_units", "family_units", "prep_units", "synthesis_units"],
            )?
        };
        return Ok(("hybrid_partition", ok, "allocation_mismatch"));
    }
    if v.get("residualEps").is_some() {
        let spent = represented(&v["deviation"])?
            + represented(&v["prepBudget"])?
            + represented(&v["residualEps"])? * integer(&b["rotations"])?;
        let ok = spent * 200u32 <= BigUint::from(1u32) << 1074usize;
        return Ok(("represented_sine_ledger", ok, "kick_budget_mismatch"));
    }
    let ok = equal_pool_ok(v, &["reserved", "preparation", "synthesis"])?;
    Ok(("transformation_partition", ok, "allocation_mismatch"))
}

pub fn settle(b: &Value) -> Result<Value> {
    let (model, budget_ok, budget_err) = budget_check(b)?;
    let attr = &b["attribution"];
    let registers = integer(b.get("registers").unwrap_or(&attr["registers"]))?;
    let resident = b["catalyst"]
        .as_u64()
        .or_else(|| attr["resident"].as_u64())
        .unwrap_or(0);
    let (peak, channel) = if attr.get("chargedPeak").is_some() {
        let mut high = integer(&attr["nativePeak"])?;
        for (name, window) in b["changes"].as_object().ok_or("missing_windows")? {
            let used = integer(&window["workspace"])?;
            if window.get("placement").is_some() {
                let floor =
                    integer(&window["nominal_extra"])?.max(integer(&window["selected_extra"])?);
                if floor != integer(&window["phase_floor"])? || used < floor {
                    return Err("placement_mismatch");
                }
                if name == "step1" || name == "step5" {
                    let n = integer(&window["widest_leaf"][0])?;
                    let z = integer(&window["widest_leaf"][1])?;
                    if !(1..=forshor_schema::geometry::limits::MAX_LEAF_WIDTH).contains(&n)
                        || z == 0
                        || z > n
                        || !(1..=32).contains(&resident)
                        || used - floor != n + (2 * z + 1).max(n + resident - 1)
                    {
                        return Err("controlled_peak_mismatch");
                    }
                }
            }
            high = high.max(used);
        }
        if high != integer(&attr["chargedPeak"])? {
            return Err("kick_peak_mismatch");
        }
        let extra = if b["borrow"] == "internal" {
            0
        } else {
            integer(&b["channel_ancilla"])?
        };
        (integer(&attr["chargedPeak"])?, extra)
    } else if attr.get("peak_including_channel").is_some() {
        (integer(&attr["peak_including_channel"])?, 0)
    } else if b.get("reference_Q").is_some() {
        let mut high = integer(&b["reference_Q"])?
            .checked_sub(registers)
            .ok_or("workspace_floor")?;
        for site in b["changes"]
            .as_object()
            .ok_or("workspace_changes")?
            .values()
        {
            high = high.max(integer(&site["workspace"])?);
        }
        (high, 0)
    } else {
        let extra = if b["borrow"] == "internal" {
            0
        } else {
            b["measured_ancilla"].as_u64().unwrap_or(0)
        };
        (integer(&b["peak_extra"])?, extra)
    };
    let combined = resident.checked_add(channel).ok_or("workspace_range")?;
    let q = method_rules::peak(registers, registers, peak, combined).ok_or("workspace_range")?;
    // Error-budget gate only: with zero cost terms the kernel returns q as is;
    // the order-finding Q comes from `method_rules::peak` above.
    let (_, _, settled_q) = match order_finding_s5::plan_cost_order_finding_settle(
        0,
        0,
        0,
        q,
        0,
        budget_ok,
    ) {
        Some(v) => v,
        None if !budget_ok => return Err(budget_err),
        None => return Err("workspace_range"),
    };
    if settled_q != integer(&b["Q"])? {
        return Err("workspace_mismatch");
    }
    Ok(
        json!({"registers":registers,"max_window":peak,"resident_gradient":resident,
        "separately_charged_channel":channel,"Q":settled_q,"rotation_pool":"1/200","accounting":model,
        "scope":"logical allocation check; component completeness and achieved synthesis accuracy remain assumptions"}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocation_settle_enforces_budget_via_s5() {
        let good = json!({
            "Q": 15,
            "registers": 10,
            "peak_extra": 5,
            "borrow": "internal",
            "attribution": {},
            "error_budget": {
                "reserved_before_rotations": "1/400",
                "for_rotations": "1/400",
                "unallocated": "0"
            }
        });
        let out = settle(&good).unwrap();
        assert_eq!(out["Q"], 15);
        assert_eq!(out["accounting"], "synthesis_partition");

        let bad = json!({
            "Q": 15,
            "registers": 10,
            "peak_extra": 5,
            "borrow": "internal",
            "attribution": {},
            "error_budget": {
                "reserved_before_rotations": "1/100",
                "for_rotations": "0",
                "unallocated": "0"
            }
        });
        assert_eq!(settle(&bad).unwrap_err(), "synthesis_mismatch");
    }
}
