use forshor_cost::cost::{Cost, ErrorItem, LeafItem};
use forshor_schema::budget::ErrorUnit;
use forshor_schema::rational::Rational;
use num_bigint::BigUint;

fn sample() -> Cost {
    let e51 = BigUint::from(10u32).pow(51);
    Cost {
        t_exact: Rational::parse("6071/2").unwrap(),
        toffoli: 348,
        peak_qubits: 50,
        leaf_items: vec![],
        error_items: vec![
            ErrorItem { name: "w".into(), unit: ErrorUnit::OperatorNorm, units60: e51.clone(), weight: Rational::from_int(1), node: 0, occurrences: 3 },
            ErrorItem { name: "b".into(), unit: ErrorUnit::HalfDiamond, units60: e51 / 2u32, weight: Rational::from_int(1), node: 3, occurrences: 3 },
        ],
    }
}

#[test]
fn ledger_total_counts_every_occurrence() {
    let c = sample();
    assert_eq!(c.ledger_total().to_string(), "9/2000000000");
    assert_eq!(c.t_ceil(), BigUint::from(3036u32));
    let mut half = c.clone();
    half.error_items[1].weight = Rational::parse("1/2").unwrap();
    // 15/4000000000 in lowest terms
    assert_eq!(half.ledger_total().to_string(), "3/800000000");
}

#[test]
fn empty_leaf_items_not_serialized() {
    let c = sample();
    let v = serde_json::to_value(&c).unwrap();
    assert!(v.get("leaf_items").is_none());
    let back: Cost = serde_json::from_value(v).unwrap();
    assert_eq!(back, c);
}

#[test]
fn leaf_items_round_trip_when_present() {
    let mut c = sample();
    c.leaf_items.push(LeafItem { shape: vec![2, 3], form: "f".into(), count: 4, t_exact: Rational::from_int(7), peak: 9 });
    let s = serde_json::to_string(&c).unwrap();
    assert!(s.contains("leaf_items"));
    assert_eq!(serde_json::from_str::<Cost>(&s).unwrap(), c);
}
