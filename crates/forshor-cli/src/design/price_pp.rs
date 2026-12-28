//! Pricing a product board through the one design pricer.
//!
//! The published qubit count and base T of a PhaseProduct or PhaseTripleProduct
//! design are the design fold's: the request is written as a design tree, every
//! node is priced by its own provider, and `forshor_cost::design::price` folds
//! them with the verified kernel. The structural census that the design's own
//! evidence hash covers is checked against that fold, so the two never drift
//! apart in silence.

use forshor_schema::rational::Rational;
use num_bigint::BigUint;
use serde_json::{json, Value};

use super::decode_pp::{tree_from_product, Board};
use super::providers_pp;

/// The structural census and the design fold disagree about a design's price.
pub const PRICE_DISAGREEMENT: &str = "design_price_disagreement";

/// The failure budget the product census is written at (`resources.delta`), and
/// so the budget the fold prices the same circuit at.
fn census_delta() -> Rational {
    Rational::new(BigUint::from(1u8), BigUint::from(100u8)).expect("1/100")
}

fn census_count(value: &Value) -> Option<BigUint> {
    match value {
        Value::Number(n) => n.as_u64().map(BigUint::from),
        Value::String(s) => s.parse().ok(),
        _ => None,
    }
}

/// Prices a validated product design through the design fold and publishes the
/// fold's qubit count and base T. A design whose tree this release does not
/// write yet keeps its census price untouched.
pub fn reprice_product(
    request: &Value,
    product: &mut Value,
    kind: Board,
) -> Result<(), &'static str> {
    if product["resources"]["Q"].is_null() {
        return Ok(());
    }
    let Ok(tree) = tree_from_product(request, product, kind) else {
        return Ok(());
    };
    let cost = match forshor_cost::design::price(&tree, &providers_pp::registry(), &census_delta())
    {
        Ok(cost) => cost,
        // A design larger than the fold's own limits keeps its census price;
        // anything else is a pricer that does not agree with itself.
        Err(r) if r.class == forshor_schema::RefusalClass::Limit => return Ok(()),
        Err(_) => return Err(PRICE_DISAGREEMENT),
    };
    let base_t = cost
        .toffoli
        .checked_mul(4)
        .ok_or(PRICE_DISAGREEMENT)
        .map(BigUint::from)?;
    let census_q = product["resources"]["Q"].as_u64();
    let census_base = census_count(&product["resources"]["base_T"]);
    if census_q != Some(cost.peak_qubits) || census_base != Some(base_t.clone()) {
        return Err(PRICE_DISAGREEMENT);
    }
    product["resources"]["Q"] = json!(cost.peak_qubits);
    product["resources"]["base_T"] = json!(base_t.to_string());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pp_request() -> Value {
        json!({
            "mode": "PhaseProduct",
            "overflow": "grow",
            "bands": [{"k": 2, "ops": [[3, 1, 0, 0, 0]], "points": [], "threshold": 4}],
        })
    }

    /// One band site over three width-9 leaves, 16-bit operands.
    fn pp_product() -> Value {
        json!({
            "mode": "PhaseProduct", "width": 16,
            "graph": [
                {"width": 16, "band": 0, "common": 9, "children": [1, 1, 1]},
                {"width": 9, "band": null, "common": 0, "children": []},
            ],
            "resources": {"Q": 0, "base_T": "0"},
        })
    }

    /// The fold's figures, by hand, for the design above.
    fn expected() -> (u64, u128) {
        let (tof, ands, _) = forshor_product::leaf_tariff_rect(&[9, 9], false);
        let (units, ancilla) = tariffs::add_circuit(9, 0, false, false);
        let own_units = 2 * units; // one add per side
        let leaf_peak = forshor_product::leaf_need_rect(&[9, 9], false);
        let frame = 2 * (2 * 9 - 16);
        // peak = max(own, leaves) + frame, beside the two 16-bit operands.
        let q = 2 * 16 + frame + leaf_peak.max(ancilla);
        let units_total = 3 * (u128::from(tof) + u128::from(ands)) + u128::from(own_units);
        (q, units_total * 4)
    }

    #[test]
    fn the_published_price_is_the_fold_s() {
        let (q, base_t) = expected();
        let mut product = pp_product();
        product["resources"]["Q"] = json!(q);
        product["resources"]["base_T"] = json!(base_t.to_string());
        reprice_product(&pp_request(), &mut product, Board::Pp).unwrap();
        assert_eq!(product["resources"]["Q"], json!(q));
        assert_eq!(product["resources"]["base_T"], json!(base_t.to_string()));
    }

    #[test]
    fn a_census_that_disagrees_with_the_fold_is_refused() {
        let (q, base_t) = expected();
        let mut product = pp_product();
        product["resources"]["Q"] = json!(q + 1);
        product["resources"]["base_T"] = json!(base_t.to_string());
        assert_eq!(
            reprice_product(&pp_request(), &mut product, Board::Pp),
            Err(PRICE_DISAGREEMENT)
        );
        let mut product = pp_product();
        product["resources"]["Q"] = json!(q);
        product["resources"]["base_T"] = json!((base_t + 4).to_string());
        assert_eq!(
            reprice_product(&pp_request(), &mut product, Board::Pp),
            Err(PRICE_DISAGREEMENT)
        );
    }

    /// The starter PhaseProduct design, at the operand widths of a windowed site.
    fn starter_pp_at(widths: Value) -> Value {
        json!({
            "adder": "cuccaro",
            "bands": [{
                "k": 3,
                "ops": [[3,1,2,0,0],[3,1,0,0,0],[4,0],[4,1],[4,2],[2,1],[3,1,0,0,0],[3,1,2,0,1],
                        [3,0,1,0,0],[3,1,0,0,0],[3,1,2,0,1],[4,0],[4,1],[2,1],[3,1,2,0,1],
                        [0,0,1],[3,0,1,0,0],[3,1,0,0,0],[3,1,2,0,1],[1,1,1]],
                "points": [[false,0],[false,1],[true,0],[false,-1],[false,-2]],
                "threshold": 81,
            }],
            "exact_widths": true,
            "mode": "PhaseProduct",
            "overflow": "grow",
            "scratch_negation": false,
            "widths": widths,
        })
    }

    #[test]
    fn check_at_reply_carries_t_exact() {
        use forshor_schema::rational::Rational;
        let request = starter_pp_at(json!([2106, 2049]));
        let body = crate::bytes(&request);
        let (one, hundred) = (BigUint::from(1u8), BigUint::from(100u8));
        let plain = forshor_product::Session::default().check(&body);
        let mut at = forshor_product::Session::default().check_at(&body, &one, &hundred);
        // The census is the same reply: `t_exact` is the only addition, and the
        // f64 fit it rounds is untouched.
        let t_exact = at["t_exact"].as_str().expect("an exact T").to_owned();
        at.as_object_mut().expect("reply").remove("t_exact");
        assert_eq!(at, plain);
        assert_eq!(at["resources"]["T"], json!(86_235_779.895_441_5));
        assert_eq!(at["resources"]["Q"], json!(5066));
        // One pricer: the exact T of the reply is the design fold's.
        let tree = tree_from_product(&request, &at, Board::Pp).expect("a design tree");
        let cost =
            forshor_cost::design::price(&tree, &providers_pp::registry(), &census_delta()).unwrap();
        assert_eq!(Rational::parse(&t_exact).expect("p/q"), cost.t_exact);
        assert_eq!(cost.peak_qubits, 5066);
        // The fit rounds the exact count up, and is never rounded twice.
        assert_eq!(cost.t_exact.ceil().to_string(), "86235780");
    }

    #[test]
    fn a_design_without_a_tree_keeps_its_census() {
        let mut request = pp_request();
        request["overflow"] = json!("shave");
        let mut product = pp_product();
        product["resources"]["Q"] = json!(7);
        reprice_product(&request, &mut product, Board::Pp).unwrap();
        assert_eq!(product["resources"]["Q"], json!(7));
    }
}
