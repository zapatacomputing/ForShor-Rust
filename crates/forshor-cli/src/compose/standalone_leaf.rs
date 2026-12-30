//! Standalone PhaseProduct / PhaseTripleProduct price of the two compose-overlay leaves,
//! `hwp` and `load_free_leaf_p`.
//!
//! No new cost law lives here. The board's own product bill is wrapped as a ledger with ONE
//! product part (carrying `controlled = control_wires > 0 && !masked`) and passed through
//! `overlays::apply_primitive_and_leaf`, the same function that prices these leaves on every
//! product call of a compose design. The leaf shapes come from `overlays::collect_part_leaf_shapes`,
//! and the census they imply must reproduce the product bill's rotations and lie within the
//! bill's base T before any price is returned.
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
    if request.get("ptp_squarer_a2z") == Some(&Value::Bool(true)) {
        return Err("a2z_not_phase_triple_product");
    }
    let mut module_req = request.clone();
    if let Some(obj) = module_req.as_object_mut() {
        for k in ["controlled", "control", "masked", "widths", "operand_widths"] {
            obj.remove(k);
        }
    }
    let request = &module_req;
    let part_controlled =
        plain["control_wires"].as_u64().unwrap_or(0) > 0 && plain["masked"] != true;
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
        "reference": {"kernel": "standalone_product", "xw": width, "zw": width, "controlled": part_controlled}
    });
    let roles = json!({ ROLE: request });

    // The overlay's census must be the bill's census: every rotation of the product is a leaf
    // rotation, and the leaves' reference cost lies inside the bill.
    let shapes = collect_part_leaf_shapes(request, &part, None)?;
    let mut census_rot = Nat::zero();
    let mut census_base = Nat::zero();
    for (&(lx, lz, ctrl), &c) in &shapes {
        let (b, r) = charged_leaf_cost(request, &part, lx, lz, ctrl)?;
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

    fn pp_band() -> Value {
        json!({"threshold": 14, "k": 2, "points": [[false, 0], [false, -1], [false, 1]],
               "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0],
                       [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]})
    }

    fn ptp_band() -> Value {
        json!({"threshold": 520, "k": 4,
               "points": [[false, 0], [false, 1], [false, -1], [true, 0], [true, 2], [true, -2],
                          [false, 2], [false, -2], [false, -4], [false, 4]],
               "ops": [[3,2,0,0,0],[3,1,3,0,0],[3,1,2,0,0],[2,2],[0,2,1],[3,2,1,0,0],[2,2],
                       [4,0],[4,1],[4,2],[4,3],[2,2],[3,2,1,0,0],[3,2,3,1,2],[3,2,3,0,0],
                       [3,1,0,0,1],[3,1,0,0,0],[0,1,1],[3,1,2,0,0],[0,2,1],[3,2,3,0,1],
                       [3,2,3,0,0],[0,2,1],[3,2,1,1,0],[4,1],[4,2],[2,2],[3,2,1,0,0],[1,2,2],
                       [3,1,2,0,2],[3,1,2,0,1],[0,2,2],[3,2,0,1,4],[3,2,0,0,0],[3,1,3,0,4],
                       [3,1,3,1,0],[1,1,1],[3,1,0,1,4],[3,1,0,0,0],[0,2,1],[3,2,1,1,0],[4,1],
                       [4,2],[0,2,1],[3,2,1,0,2],[3,2,1,0,1],[1,2,3],[0,1,1],[3,1,2,1,2],
                       [3,1,2,0,0],[0,1,2],[3,1,0,0,1],[3,1,0,0,0],[3,2,3,0,3],[3,2,3,0,2],
                       [0,2,2],[3,2,0,1,2],[3,2,0,0,0],[3,1,3,0,5],[3,1,3,0,4],[2,1],[4,1],
                       [4,2],[2,1],[3,1,2,0,0],[1,1,3],[3,2,1,1,2],[3,2,0,1,0],[1,2,4],[3,1,3,1,4]]})
    }

    fn plain_bill_for(req: &Value, width: u64, controlled: bool) -> Value {
        let part = json!({
            "role": ROLE,
            "count": 1,
            "per_call": {"base_T": "0", "rotations": "0"},
            "reference": {"kernel": "standalone_product", "xw": width, "zw": width, "controlled": controlled}
        });
        let shapes = collect_part_leaf_shapes(req, &part, None).unwrap();
        let mut rot = Nat::zero();
        let mut base = Nat::zero();
        for (&(lx, lz, c_flag), &cnt) in &shapes {
            let (b, r) = charged_leaf_cost(req, &part, lx, lz, c_flag).unwrap();
            rot += r * cnt;
            base += b * cnt;
        }
        // Add non-leaf band overhead (1000 T) so base >= census_base.
        let total_base = base + 1000u32;
        json!({
            "Q": if controlled { 4202 } else { 4200 },
            "base_T": total_base.to_string(),
            "rotations": rot.to_string(),
            "control_wires": if controlled { 1 } else { 0 },
            "masked": false
        })
    }

    #[test]
    fn a_bill_the_census_does_not_reproduce_is_refused() {
        let request = json!({"mode": "PhaseProduct", "bands": [pp_band()], "overflow": "grow"});
        let hwp = parse(&json!({"form": "hwp"})).unwrap();
        let wrong = json!({"Q": 4200, "base_T": "100000000", "rotations": "1"});
        assert_eq!(price(&request, &wrong, 2048, &hwp, 5_000_000).err(), Some("leaf_census_mismatch"));
        assert_eq!(parse(&json!({"form": "uniform"})).err(), Some("leaf_not_offered"));
    }

    #[test]
    fn ctrl_hwp_leaf_priced_pp() {
        let request = json!({"mode": "PhaseProduct", "bands": [pp_band()], "overflow": "grow", "exact_widths": true, "scratch_negation": false});
        let hwp = parse(&json!({"form": "hwp", "r_cap": 8, "measured_uncompute": false})).unwrap();
        let plain_unctrl = plain_bill_for(&request, 16, false);
        let plain_ctrl = plain_bill_for(&request, 16, true);
        let p_unctrl = price(&request, &plain_unctrl, 16, &hwp, 5_000_000).unwrap();
        let p_ctrl = price(&request, &plain_ctrl, 16, &hwp, 5_000_000).unwrap();
        // Controlled HWP rotations equal uncontrolled HWP rotations, and base_T increases by 4 * hwp_rotations.
        assert_eq!(p_ctrl.rotations, p_unctrl.rotations);
        assert_eq!(p_ctrl.base_t, &p_unctrl.base_t + &p_unctrl.rotations * 4u32);
        assert_eq!(p_ctrl.q_live, p_unctrl.q_live + 2);
    }

    #[test]
    fn ctrl_hwp_leaf_priced_ptp() {
        let request = json!({"mode": "PhaseTripleProduct", "bands": [ptp_band()], "overflow": "grow", "exact_widths": true, "scratch_negation": false});
        let hwp = parse(&json!({"form": "hwp", "r_cap": 8, "measured_uncompute": false})).unwrap();
        let plain_unctrl = plain_bill_for(&request, 16, false);
        let plain_ctrl = plain_bill_for(&request, 16, true);
        let p_unctrl = price(&request, &plain_unctrl, 16, &hwp, 5_000_000).unwrap();
        let p_ctrl = price(&request, &plain_ctrl, 16, &hwp, 5_000_000).unwrap();
        assert_eq!(p_ctrl.rotations, p_unctrl.rotations);
        assert_eq!(p_ctrl.base_t, &p_unctrl.base_t + &p_unctrl.rotations * 4u32);
    }

    #[test]
    fn ctrl_load_free_s_fix_zero_t() {
        let request = json!({"mode": "PhaseProduct", "bands": [pp_band()], "overflow": "grow", "exact_widths": true, "scratch_negation": false});
        let lf = parse(&json!({"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true, "fresh_rng": true})).unwrap();
        let plain_unctrl = plain_bill_for(&request, 16, false);
        let plain_ctrl = plain_bill_for(&request, 16, true);
        let p_unctrl = price(&request, &plain_unctrl, 16, &lf, 5_000_000).unwrap();
        let p_ctrl = price(&request, &plain_ctrl, 16, &lf, 5_000_000).unwrap();
        // Exact global phase under control (0 T extra for phase fixup): base_T and rotations match uncontrolled.
        assert_eq!(p_ctrl.base_t, p_unctrl.base_t);
        assert_eq!(p_ctrl.rotations, p_unctrl.rotations);
        assert_eq!(p_ctrl.evidence["global_phase"], "exact");
        assert!(p_ctrl.evidence.get("phase_fix").is_none());
    }

    #[test]
    fn ctrl_hwp_measured_refused() {
        let request = json!({"mode": "PhaseProduct", "bands": [pp_band()], "overflow": "grow", "exact_widths": true, "scratch_negation": false});
        let hwp_meas = parse(&json!({"form": "hwp", "r_cap": 8, "measured_uncompute": true})).unwrap();
        let plain_ctrl = plain_bill_for(&request, 16, true);
        assert_eq!(price(&request, &plain_ctrl, 16, &hwp_meas, 5_000_000).err(), Some("measure_under_control"));
    }

    #[test]
    fn ctrl_load_free_stale_rng_refused() {
        let request = json!({"mode": "PhaseProduct", "bands": [pp_band()], "overflow": "grow", "exact_widths": true, "scratch_negation": false});
        assert_eq!(
            parse(&json!({"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true, "fresh_rng": false})).err(),
            Some("seed_not_fresh")
        );
        let plain_ctrl = plain_bill_for(&request, 16, true);
        // And A^2 Z squarer cell stays refused.
        let a2z_req = json!({"mode": "PhaseTripleProduct", "bands": [ptp_band()], "overflow": "grow", "exact_widths": true, "scratch_negation": false, "ptp_squarer_a2z": true});
        let hwp = parse(&json!({"form": "hwp", "r_cap": 8, "measured_uncompute": false})).unwrap();
        assert_eq!(price(&a2z_req, &plain_ctrl, 16, &hwp, 5_000_000).err(), Some("a2z_not_phase_triple_product"));
    }

    #[test]
    fn standalone_route_unchanged_uncontrolled() {
        let request = json!({"mode": "PhaseProduct", "bands": [pp_band()], "overflow": "grow", "exact_widths": true, "scratch_negation": false});
        let hwp = parse(&json!({"form": "hwp", "r_cap": 8, "measured_uncompute": false})).unwrap();
        let plain = plain_bill_for(&request, 16, false);
        let p = price(&request, &plain, 16, &hwp, 5_000_000).unwrap();
        assert_eq!(p.evidence["kind"], "hwp_leaf");
        assert!(p.evidence.get("global_phase").is_none());
    }
}
