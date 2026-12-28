use forshor_schema::geometry::MAX_RATIONAL_CHARS;
use forshor_schema::budget::ErrorUnit;
use forshor_schema::rational::Rational;
use num_bigint::BigUint;

#[test]
fn rational_round_trip_and_reduce() {
    assert_eq!(Rational::parse("12/8").unwrap().to_string(), "3/2");
    assert_eq!(serde_json::to_string(&Rational::from_int(3035)).unwrap(), "\"3035/1\"");
    for bad in ["", "1", "-1/2", "1/-2", "01/2", "1/02", "1 /2", "1/0", "1/2/3", "1.5/2", "+1/2", "/2", "1/"] {
        assert!(Rational::parse(bad).is_err(), "{bad}");
    }
    assert_eq!(Rational::parse("1/0").unwrap_err(), "rational_zero_denominator");
    assert_eq!(Rational::parse("1 /2").unwrap_err(), "rational_malformed");
    assert_eq!(Rational::parse("0/5").unwrap().to_string(), "0/1");
}

#[test]
fn serde_goes_through_parse() {
    let r: Rational = serde_json::from_str("\"3/2\"").unwrap();
    assert_eq!(r, Rational::new(3u32.into(), 2u32.into()).unwrap());
    assert!(serde_json::from_str::<Rational>("\"6/4\"").is_ok()); // parse reduces
    assert!(serde_json::from_str::<Rational>("\"01/2\"").is_err());
    assert!(serde_json::from_str::<Rational>("\"1/0\"").is_err());
    assert!(serde_json::from_str::<Rational>("3").is_err());
}

#[test]
fn new_rejects_zero_den_and_reduces() {
    assert!(Rational::new(1u32.into(), 0u32.into()).is_err());
    assert_eq!(Rational::new(10u32.into(), 4u32.into()).unwrap().to_string(), "5/2");
}

#[test]
fn parse_length_cap() {
    let half = MAX_RATIONAL_CHARS / 2;
    let ok = format!("1{}/1", "0".repeat(half - 1));
    assert!(Rational::parse(&ok).is_ok());
    let bad = format!("1{}/1", "0".repeat(half));
    assert!(Rational::parse(&bad).is_err());
}

#[test]
fn ord_and_add() {
    let a = Rational::parse("1/3").unwrap();
    let b = Rational::parse("1/2").unwrap();
    assert!(a < b);
    assert_eq!(a.add(&b).to_string(), "5/6");
}

#[test]
fn ceil_once_not_per_part() {
    let third = Rational::parse("1/3").unwrap();
    let s = third.checked_mul_int(3);
    assert_eq!(s.ceil(), BigUint::from(1u32));
    assert_eq!(third.ceil() * 3u32, BigUint::from(3u32));
}

#[test]
fn units_1e60_exact() {
    let u: BigUint = "1000000000000000000000000000000000000000000000000000".parse().unwrap();
    assert_eq!(Rational::from_units_1e60(&u).to_string(), "1/1000000000");
}

#[test]
fn error_unit_serde_names() {
    assert_eq!(serde_json::to_string(&ErrorUnit::OperatorNorm).unwrap(), "\"operator_norm\"");
    assert_eq!(serde_json::to_string(&ErrorUnit::HalfDiamond).unwrap(), "\"half_diamond\"");
}
