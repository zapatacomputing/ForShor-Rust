//! Pricing the full order-finding board's walk through the one design pricer.
//!
//! The component ledger resolves a request into the run's parts. The ledger is
//! written as a design tree (`decode_full::tree_from_walk`), and one
//! `forshor_cost::design::price_census` pass gives the walk's qubit peak and its
//! occurrence-weighted base T and rotation counts. Those are the figures the
//! board's reference bill publishes; `T` is then the legacy fit of the counts,
//! as on every other board.
//!
//! Only an option the decoder does not write (`design_tree_option_unavailable`)
//! or a walk past a limit of the tree or the fold (a `Limit`-class refusal) keeps
//! its ledger sums. Any other refusal on the way is an error.

use forshor_cost::design::price_census;
use forshor_schema::rational::Rational;
use forshor_schema::{Refusal, RefusalClass};
use num_bigint::BigUint;
use serde_json::Value;

use super::decode_full::{geometry_of, tree_from_walk};
use super::decode_pp::OPTION_UNAVAILABLE;
use super::providers_full;

/// The design pass's counts do not state a base T the ledger can carry.
pub const FULL_PRICE_DISAGREEMENT: &str = "design_price_disagreement";

/// What one design pass says of a run's walk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Walk {
    /// Base T of every Toffoli-class unit the walk runs.
    pub base_t: u64,
    /// Every rotation the walk runs.
    pub rotations: u64,
    /// Qubits live at the walk's widest point.
    pub q: u64,
}

/// The refusals the ledger sums may answer for: an option the decoder does not
/// write, and a walk past a limit of the tree or the fold.
pub fn ledger_may_answer(r: &Refusal) -> bool {
    r.code == OPTION_UNAVAILABLE || r.class == RefusalClass::Limit
}

/// The registered code of a refusal of the pass that is not a limit.
pub fn price_refusal(r: &Refusal) -> &'static str {
    match r.code.as_str() {
        forshor_cost::design::PROVIDER_UNKNOWN => forshor_cost::design::PROVIDER_UNKNOWN,
        forshor_cost::design::PROVIDER_LIVE_EXCEEDS_PEAK => forshor_cost::design::PROVIDER_LIVE_EXCEEDS_PEAK,
        super::providers_pp::DESIGN_PRICE_UNSUPPORTED => super::providers_pp::DESIGN_PRICE_UNSUPPORTED,
        _ => FULL_PRICE_DISAGREEMENT,
    }
}

/// The walk of a resolved component ledger `row` at the readout it declares,
/// priced by one design pass at the default failure budget (counts and qubits
/// do not depend on the budget).
pub fn walk(row: &Value, measured: bool) -> Result<Walk, Refusal> {
    let geometry = geometry_of(row)?;
    let tree = tree_from_walk(row, measured, &geometry)?;
    let delta = Rational::new(BigUint::from(1u8), BigUint::from(100u8))
        .map_err(|e| Refusal::new(FULL_PRICE_DISAGREEMENT, RefusalClass::Stop, e))?;
    let (cost, census) = price_census(&tree, &providers_full::registry(), &delta)?;
    let count = |name: &str| census.get(name).copied().unwrap_or(0);
    let fit = |v: u128| {
        u64::try_from(v).map_err(|_| {
            Refusal::new(
                forshor_cost::design::FOLD_OVERFLOW,
                RefusalClass::Limit,
                "a walk total does not fit in 64 bits",
            )
        })
    };
    Ok(Walk { base_t: fit(count("base_t"))?, rotations: fit(count("rotations"))?, q: cost.peak_qubits })
}

/// How the full board prices `req` (a board message), for coverage.
pub fn route(req: &Value) -> Result<super::price_pp::Route, &'static str> {
    use super::price_pp::Route;
    let row = match super::decode_full::ledger_of(req) {
        Ok(row) => row,
        Err(r) if ledger_may_answer(&r) => return Ok(Route::Census(r.code)),
        Err(_) => return Err(super::decode_full::RUN_REFUSED),
    };
    let measured = req["submitted"]["submitted_readout"] == "semiclassical";
    match walk(&row, measured) {
        Ok(_) => Ok(Route::Fold),
        Err(r) if ledger_may_answer(&r) => Ok(Route::Census(r.code)),
        Err(r) => Err(price_refusal(&r)),
    }
}

/// The legacy block a priced state composes in one piece, if it is one.
fn legacy_name(state: &str) -> Option<&'static str> {
    Some(match state {
        "native_synthesis" => "synthesis",
        "native_sliced" => "sliced",
        "native_kick" => "kicks",
        "native_hybrid" => "hrs",
        "native_j5_hybrid" => "j5hybrid",
        "native_order_finding" => "census",
        _ => return None,
    })
}

fn whole(v: &Value) -> Option<u64> {
    v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok()))
}

/// Passes a bill composed in one piece through the design pricer as the one
/// opaque `legacy.<name>` node it is. The pass must give back the bill's own
/// qubits: a block that states other figures than it is priced at is an error.
/// A bill that does not state whole figures, or a state that is not a block,
/// is left as it is.
pub fn legacy_pass(state: &str, bill: &Value) -> Result<(), &'static str> {
    let Some(name) = legacy_name(state) else { return Ok(()) };
    let (Some(q), Some(base_t), Some(rotations)) =
        (whole(&bill["Q"]), whole(&bill["base_T"]), whole(&bill["rotations"]))
    else {
        return Ok(());
    };
    let tree = match super::decode_full::legacy_block(name, q, base_t, rotations) {
        Ok(tree) => tree,
        Err(r) if ledger_may_answer(&r) => return Ok(()),
        Err(_) => return Err(super::decode_full::RUN_REFUSED),
    };
    let delta = Rational::new(BigUint::from(1u8), BigUint::from(100u8)).map_err(|_| FULL_PRICE_DISAGREEMENT)?;
    match price_census(&tree, &providers_full::registry(), &delta) {
        Ok((cost, census)) => {
            let count = |n: &str| census.get(n).copied().unwrap_or(0);
            if cost.peak_qubits == q && count("base_t") == u128::from(base_t) && count("rotations") == u128::from(rotations) {
                Ok(())
            } else {
                Err(FULL_PRICE_DISAGREEMENT)
            }
        }
        Err(r) if ledger_may_answer(&r) => Ok(()),
        Err(r) => Err(price_refusal(&r)),
    }
}

/// Base T and rotations of a set of ledger parts run one after another (the
/// comparator board's role subsets), from one design pass: a `Seq` of one
/// block per part. A part states `base_T` and `rotations` as numbers or
/// decimal strings; one that states neither counts as none.
pub fn part_totals(parts: &[&Value]) -> Result<(BigUint, BigUint), Refusal> {
    use forshor_schema::design_tree::{Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA};
    use std::collections::BTreeMap;
    let too_big = || {
        Refusal::new(
            forshor_cost::design::FOLD_OVERFLOW,
            RefusalClass::Limit,
            "a part's figure does not fit in 64 bits",
        )
    };
    let figure = |v: &Value| -> Result<u64, Refusal> {
        match v {
            Value::Null => Ok(0),
            _ => whole(v).ok_or_else(too_big),
        }
    };
    if parts.is_empty() {
        return Ok((BigUint::from(0u8), BigUint::from(0u8)));
    }
    let mut members = Vec::with_capacity(parts.len());
    for p in parts {
        let params = BTreeMap::from([
            ("base_t".to_owned(), Value::from(figure(&p["base_T"])?)),
            ("rotations".to_owned(), Value::from(figure(&p["rotations"])?)),
        ]);
        members.push(Tree::Node(Node {
            provider: providers_full::FULL_PART.to_owned(),
            params,
            coherent: true,
            adjointable: true,
        }));
    }
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_owned(),
        geometry: None,
        root: Tree::Conn { conn: Connector::Seq, children: members },
    };
    let delta = Rational::new(BigUint::from(1u8), BigUint::from(100u8))
        .map_err(|e| Refusal::new(FULL_PRICE_DISAGREEMENT, RefusalClass::Stop, e))?;
    let (_, census) = price_census(&tree, &providers_full::registry(), &delta)?;
    let count = |name: &str| BigUint::from(census.get(name).copied().unwrap_or(0));
    Ok((count("base_t"), count("rotations")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn part_totals_sum_through_one_design_pass() {
        let p0 = json!({"base_T": 40, "rotations": 8});
        let p1 = json!({"base_T": "12", "rotations": "3"});
        let p2 = json!({});
        let (b, r) = part_totals(&[&p0, &p1, &p2]).unwrap();
        assert_eq!((b, r), (BigUint::from(52u8), BigUint::from(11u8)));
    }

    #[cfg(feature = "trap-legacy-fold")]
    #[test]
    #[should_panic(expected = "LEGACY_FOLD_REACHED")]
    fn comparator_part_sums_are_trapped() {
        let _ = crate::legacy_part_sums(&[json!({"base_T": 4, "rotations": 1, "role": "own"})]);
    }
}
