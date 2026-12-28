//! Standalone PhaseProduct / PhaseTripleProduct price of the two compose-overlay leaves,
//! `hwp` and `load_free_leaf_p`.
//!
//! No new cost law lives here. The board's own product bill is wrapped as a ledger with ONE
//! uncontrolled product part and passed through `overlays::apply_primitive_and_leaf`, the same
//! function that prices these leaves on every product call of a compose design. The leaf shapes
//! come from `overlays::collect_part_leaf_shapes`, and the census they imply must reproduce the
//! product bill exactly (rotations equal, leaf base within the bill) before any price is returned.
//! What the board adds is only its error reservation: the leaf's rounding loss (load-free only) is
//! reserved from the rotation share `delta / 2` before the remaining rotations are priced.

use super::overlays::{apply_primitive_and_leaf, charged_leaf_cost, collect_part_leaf_shapes, LeafSpec};
use crate::json::Result;
use crate::size::algebra::nat;
use num_bigint::BigUint as Nat;
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value};

/// Ledger role of the single wrapped product part.
const ROLE: &str = "product";

/// Whether a `submitted_phase_leaf` names one of the leaves priced here.
pub fn is_overlay_leaf(v: &Value) -> bool {
    matches!(
        v.get("form").and_then(Value::as_str),
        Some("hwp" | "load_free_leaf_p")
    )
}

/// Parse with the compose selector parser (same keys, same refusals).
pub fn parse(v: &Value) -> Result<LeafSpec> {
    match LeafSpec::parse(v)? {
        s @ (LeafSpec::Hwp { .. } | LeafSpec::LoadFreeLeafP { .. }) => Ok(s),
        _ => Err("leaf_not_offered"),
    }
}

pub struct Priced {
    pub q_live: u64,
    pub q_disjoint: u64,
    pub base_t: Nat,
    pub rotations: Nat,
    /// Loss the leaf itself spends from the rotation share, in parts per billion (ceiling).
    pub reserved_ppb: u64,
    pub evidence: Value,
}

/// Price `leaf` on the standalone product whose plain bill is `plain` (the board's
/// `product.resources`). `width` is the product's register width; `pool_ppb` is the board's
/// rotation share `delta / 2` in parts per billion (floor).
pub fn price(
    request: &Value,
    plain: &Value,
    width: u64,
    leaf: &LeafSpec,
    pool_ppb: u64,
) -> Result<Priced> {
    if plain["control_wires"].as_u64().unwrap_or(0) > 0 && plain["masked"] != true {
        return Err("leaf_controlled_product");
    }
    let q = plain["Q"].as_u64().filter(|&q| q > 0).ok_or("leaf_product_bill")?;
    let base = nat(&plain["base_T"]).map_err(|_| "leaf_product_bill")?;
    let rotations = nat(&plain["rotations"]).map_err(|_| "leaf_product_bill")?;
    let part = json!({
        "role": ROLE,
        "count": 1,
        "base_T": base.to_string(),
        "rotations": rotations.to_string(),
        "per_call": {"base_T": base.to_string(), "rotations": rotations.to_string()},
        "phase_extra": q,
        "reference": {"kernel": "standalone_product", "xw": width, "zw": width, "controlled": false}
    });
    let roles = json!({ ROLE: request });

    // The overlay's census must be the bill's census: every rotation of the product is a leaf
    // rotation, and the leaves' reference cost lies inside the bill.
    let shapes = collect_part_leaf_shapes(request, &part, None)?;
    let mut census_rot = Nat::zero();
    let mut census_base = Nat::zero();
    for (&(lx, lz, ctrl), &c) in &shapes {
        if ctrl {
            return Err("leaf_controlled_product");
        }
        let (b, r) = charged_leaf_cost(request, &part, lx, lz, false)?;
        census_rot += r * c;
        census_base += b * c;
    }
    if census_rot != rotations || census_base > base {
        return Err("leaf_census_mismatch");
    }

    // Registers are folded into the part's peak: the overlay's workspace update is additive,
    // so `Q_live` = product peak + leaf scratch (+ resident catalyst), as on a compose call.
    let mut ledger = json!({
        "registers": 0,
        "live_extra": q,
        "Q_live": q,
        "Q_disjoint": q,
        "disjoint_extra": q,
        "disjoint_half_open": {"product": [0, q]},
        "parts": [part],
        "evidence": {}
    });
    let (evidence, reserved_ppb) =
        apply_primitive_and_leaf(&roles, &mut ledger, None, Some(leaf), pool_ppb, 0, 0, u64::MAX)?;
    let evidence = evidence.ok_or("leaf_not_offered")?;
    // On a fixed board the leaf's rounding loss is reserved from the rotation share itself.
    // A fixed seed's deterministic rounding that does not fit is named as such.
    if reserved_ppb > pool_ppb {
        let fixed_mixed = matches!(
            leaf,
            LeafSpec::LoadFreeLeafP { mixed_rounding: true, seed_policy, .. } if !seed_policy.is_fresh()
        );
        return Err(if fixed_mixed { "seed_not_fresh" } else { "error_limit" });
    }
    let mut base_t = Nat::zero();
    let mut rot = Nat::zero();
    for p in ledger["parts"].as_array().ok_or("leaf_product_bill")? {
        let calls = nat(&p["count"]).map_err(|_| "leaf_product_bill")?;
        if calls.to_u64() != Some(1) {
            return Err("leaf_product_bill");
        }
        base_t += nat(&p["base_T"]).map_err(|_| "leaf_product_bill")?;
        rot += nat(&p["rotations"]).map_err(|_| "leaf_product_bill")?;
    }
    Ok(Priced {
        q_live: ledger["Q_live"].as_u64().ok_or("leaf_product_bill")?,
        q_disjoint: ledger["Q_disjoint"].as_u64().ok_or("leaf_product_bill")?,
        base_t,
        rotations: rot,
        reserved_ppb,
        evidence,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn band() -> Value {
        json!({"threshold": 14, "k": 2, "points": [[false, 0], [false, -1], [false, 1]],
               "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0],
                       [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]})
    }

    #[test]
    fn a_bill_the_census_does_not_reproduce_is_refused() {
        let request = json!({"mode": "PhaseProduct", "bands": [band()], "overflow": "grow"});
        let hwp = parse(&json!({"form": "hwp"})).unwrap();
        let wrong = json!({"Q": 4200, "base_T": "100000000", "rotations": "1"});
        assert_eq!(price(&request, &wrong, 2048, &hwp, 5_000_000).err(), Some("leaf_census_mismatch"));
        let controlled = json!({"Q": 4200, "base_T": "1", "rotations": "1", "control_wires": 1});
        assert_eq!(price(&request, &controlled, 2048, &hwp, 5_000_000).err(), Some("leaf_controlled_product"));
        assert_eq!(parse(&json!({"form": "uniform"})).err(), Some("leaf_not_offered"));
    }
}
