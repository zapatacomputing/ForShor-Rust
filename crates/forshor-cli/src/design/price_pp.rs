//! Pricing the PhaseProduct board through the one design pricer.
//!
//! The structural validator resolves a request into its design, unpriced. The
//! design is written as a design tree, and one `forshor_cost::design::price_census`
//! pass gives its cost and its occurrence-weighted counts. Those are the board's
//! published bill: `Q` is the fold's peak, the Toffoli, AND, rotation and leaf
//! counts are the pass's counts, `base_T` is four times the Toffoli-class units,
//! and `T` is the legacy fit of those counts (`legacy_fit::product_t_fit`). The
//! validator then digests the finished plan (`plan_sha256`).
//!
//! Only an option the decoder does not write yet (`design_tree_option_unavailable`)
//! or a design past a limit of the tree or the fold (a `Limit`-class refusal)
//! keeps its census price. Any other refusal on the way is an error.

use forshor_cost::design::{price_census, Census};
use forshor_cost::legacy_fit::product_t_fit;
use forshor_schema::cost::Cost;
use forshor_schema::rational::Rational;
use forshor_schema::{Refusal, RefusalClass};
use num_bigint::BigUint;
use serde_json::{json, Map, Value};

use super::decode_pp::{tree_from_product, Board, OPTION_UNAVAILABLE};
use super::providers_pp;

/// The design pass's Toffoli-class units differ from the sum of its own counts.
pub const PRICE_DISAGREEMENT: &str = "design_price_disagreement";

/// How a PhaseProduct request was priced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Route {
    /// By the design pricer.
    Fold,
    /// By the census, for the refusal with this code.
    Census(String),
}

/// The refusals the census may answer for: options the decoder does not write
/// yet, and designs past a limit of the tree or the fold.
pub fn census_may_answer(r: &Refusal) -> bool {
    r.code == OPTION_UNAVAILABLE || r.class == RefusalClass::Limit
}

fn count(census: &Census, name: &str) -> u128 {
    census.get(name).copied().unwrap_or(0)
}

/// The priced fields of a PhaseProduct bill, from one design pass.
pub fn bill(cost: &Cost, census: &Census) -> Result<Map<String, Value>, &'static str> {
    let (toffoli, ands) = (count(census, "toffoli"), count(census, "and"));
    let units = toffoli.checked_add(ands).ok_or(PRICE_DISAGREEMENT)?;
    if units != cost.toffoli {
        return Err(PRICE_DISAGREEMENT);
    }
    let base = BigUint::from(units) * 4u8;
    let rotations = BigUint::from(count(census, "rotations"));
    let fit = product_t_fit(&base, &rotations);
    let mut fields = Map::new();
    fields.insert("T_label".into(), json!(if fit.is_some() { "FIT" } else { "FIT_OVERFLOW" }));
    fields.insert("T".into(), json!(fit));
    fields.insert("Q".into(), json!(cost.peak_qubits));
    fields.insert("base_T".into(), json!(base.to_string()));
    fields.insert("leaves".into(), json!(count(census, "leaves").to_string()));
    fields.insert("toffoli".into(), json!(toffoli.to_string()));
    fields.insert("and".into(), json!(ands.to_string()));
    fields.insert("rotations".into(), json!(rotations.to_string()));
    Ok(fields)
}

/// The validated, priced product reply of a PhaseProduct request (`request` is
/// the product request, `data` its exact bytes) at failure budget `delta`, and
/// how it was priced. At a budget other than 1e-2 the reply also carries the
/// design's exact T at that budget as `t_exact` (`"p/q"`).
pub fn product_reply(
    session: &mut forshor_product::Session,
    request: &Value,
    data: &[u8],
    delta: &Rational,
    default_delta: bool,
) -> Result<(Value, Route), &'static str> {
    let census = |session: &mut forshor_product::Session, code: &str| {
        let reply = if default_delta {
            session.check_pp_board(data, None)
        } else {
            session.check_pp_board(data, Some((delta.num(), delta.den())))
        };
        (reply, Route::Census(code.to_owned()))
    };
    let design = match session.structure(data) {
        forshor_product::Structured::Reply(reply) => return Ok((reply, Route::Fold)),
        forshor_product::Structured::OptionGap(_) => return Ok(census(session, OPTION_UNAVAILABLE)),
        forshor_product::Structured::Design(design) => design,
    };
    let kind = if request["mode"] == "PhaseTripleProduct" {
        Board::Ptp
    } else {
        Board::Pp
    };
    let tree = match tree_from_product(request, &design.view(), kind) {
        Ok(tree) => tree,
        Err(r) if census_may_answer(&r) => return Ok(census(session, &r.code)),
        Err(_) => return Err(super::decode_pp::PRODUCT_REFUSED),
    };
    let (cost, counts) = match price_census(&tree, &providers_pp::registry(), delta) {
        Ok(priced) => priced,
        Err(r) if census_may_answer(&r) => return Ok(census(session, &r.code)),
        Err(r) => return Err(price_refusal(&r)),
    };
    let mut reply = design.finish(bill(&cost, &counts)?);
    if !default_delta && reply["ok"] == true {
        reply["t_exact"] = json!(cost.t_exact.to_string());
    }
    Ok((reply, Route::Fold))
}

/// The registered code of a pricing refusal that is not a limit.
fn price_refusal(r: &Refusal) -> &'static str {
    match r.code.as_str() {
        forshor_cost::design::PROVIDER_UNKNOWN => forshor_cost::design::PROVIDER_UNKNOWN,
        forshor_cost::design::PROVIDER_LIVE_EXCEEDS_PEAK => forshor_cost::design::PROVIDER_LIVE_EXCEEDS_PEAK,
        providers_pp::DESIGN_PRICE_UNSUPPORTED => providers_pp::DESIGN_PRICE_UNSUPPORTED,
        _ => PRICE_DISAGREEMENT,
    }
}

/// How the PhaseProduct board prices `req` (a board message), for coverage.
pub fn route(req: &Value) -> Result<Route, &'static str> {
    let request = super::decode_pp::product_request(req).map_err(|_| super::decode_pp::PRODUCT_REFUSED)?;
    let data = crate::bytes(request.as_ref());
    let delta = Rational::new(BigUint::from(1u8), BigUint::from(100u8)).map_err(|_| PRICE_DISAGREEMENT)?;
    product_reply(&mut forshor_product::Session::default(), request.as_ref(), &data, &delta, true).map(|(_, r)| r)
}

#[cfg(test)]
mod tests {
    use super::*;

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

    fn delta(num: u32, den: u32) -> Rational {
        Rational::new(BigUint::from(num), BigUint::from(den)).unwrap()
    }

    fn price(request: &Value, num: u32, den: u32) -> (Value, Route) {
        let data = crate::bytes(request);
        product_reply(&mut forshor_product::Session::default(), request, &data, &delta(num, den), num == 1 && den == 100)
            .unwrap()
    }

    #[test]
    fn the_published_bill_is_one_design_pass() {
        let request = starter_pp_at(json!([2106, 2049]));
        let census = forshor_product::Session::default().check(&crate::bytes(&request));
        let (reply, route) = price(&request, 1, 100);
        assert_eq!(route, Route::Fold);
        // The same bytes as the census reply, digest included.
        assert_eq!(reply, census);
        assert_eq!(reply["resources"]["T"], json!(86_235_779.895_441_5));
        assert_eq!(reply["resources"]["Q"], json!(5066));
    }

    #[test]
    fn t_exact_is_the_fold_s_at_the_budget_it_is_given() {
        let request = starter_pp_at(json!([2106, 2049]));
        let census = forshor_product::Session::default().check(&crate::bytes(&request));
        let (one, _thousand) = price(&request, 1, 1000);
        let (hundred, _) = {
            let data = crate::bytes(&request);
            product_reply(&mut forshor_product::Session::default(), &request, &data, &delta(1, 100), false).unwrap()
        };
        for (reply, num, den) in [(&hundred, 1u32, 100u32), (&one, 1, 1000)] {
            let tree = tree_from_product(&request, reply, Board::Pp).unwrap();
            let cost = forshor_cost::design::price(&tree, &providers_pp::registry(), &delta(num, den)).unwrap();
            assert_eq!(Rational::parse(reply["t_exact"].as_str().unwrap()).unwrap(), cost.t_exact);
            // The fit and every other field do not move with the budget.
            let mut rest = reply.clone();
            rest.as_object_mut().unwrap().remove("t_exact");
            assert_eq!(rest, census);
        }
        let at = |r: &Value| Rational::parse(r["t_exact"].as_str().unwrap()).unwrap();
        assert!(at(&one) > at(&hundred));
        assert_eq!(at(&hundred).ceil().to_string(), "86235780");
    }

    #[test]
    fn an_option_without_a_decoder_keeps_its_census() {
        let mut request = starter_pp_at(json!([2106, 2049]));
        request["overflow"] = json!("shave");
        let census = forshor_product::Session::default().check(&crate::bytes(&request));
        let (reply, route) = price(&request, 1, 100);
        assert_eq!(route, Route::Census(OPTION_UNAVAILABLE.to_owned()));
        assert_eq!(reply, census);
    }

    #[test]
    fn a_refused_request_is_the_validator_s_refusal() {
        let request = json!({"mode": "PhaseProduct", "bands": []});
        let census = forshor_product::Session::default().check(&crate::bytes(&request));
        let (reply, _) = price(&request, 1, 100);
        assert_eq!(reply, census);
        assert_eq!(reply["ok"], false);
    }

    /// With the trap on, the census of a design the design pricer prices panics:
    /// the board's own route (every test above) never reaches it.
    #[cfg(feature = "trap-legacy-fold")]
    #[test]
    #[should_panic(expected = "LEGACY_FOLD_REACHED")]
    fn the_census_of_a_folded_design_is_trapped() {
        let request = starter_pp_at(json!([2106, 2049]));
        forshor_product::Session::default().check_pp_board(&crate::bytes(&request), None);
    }

    #[test]
    fn a_bill_whose_counts_disagree_with_its_cost_is_refused() {
        let cost = Cost {
            t_exact: Rational::from_int(8),
            toffoli: 2,
            peak_qubits: 3,
            error_items: Vec::new(),
            leaf_items: Vec::new(),
        };
        let counts: Census = [("toffoli".to_owned(), 1u128)].into_iter().collect();
        assert_eq!(bill(&cost, &counts), Err(PRICE_DISAGREEMENT));
        let counts: Census = [("toffoli".to_owned(), 1u128), ("and".to_owned(), 1)].into_iter().collect();
        assert_eq!(bill(&cost, &counts).unwrap()["base_T"], json!("8"));
    }
}
