// Plain-Rust acceptance tests on the same source Verus verifies.
use super::*;

/// Sixty big-endian digits of a decimal string of at most sixty digits.
fn d60(s: &str) -> [u8; 60] {
    let b = s.as_bytes();
    assert!(b.len() <= 60);
    let mut d = [0u8; 60];
    for (i, c) in b.iter().enumerate() {
        d[60 - b.len() + i] = c - b'0';
    }
    d
}

fn rep(c: char, n: usize) -> String {
    std::iter::repeat(c).take(n).collect()
}

/// 5 * 10^57, the pool delta/2 at delta = 1e-2.
fn half_delta() -> String {
    format!("5{}", rep('0', 57))
}

fn item(units: &str, unit: Unit) -> LedgerItem {
    LedgerItem { units: d60(units), unit }
}

/// `count` operator-norm items, all of the same bound.
fn many(units: &str, count: usize) -> Vec<LedgerItem> {
    let mut v = Vec::with_capacity(count);
    for _ in 0..count {
        v.push(item(units, Unit::OperatorNorm));
    }
    v
}

#[test]
fn ledger_equal_to_pool_refused() {
    assert!(!accept(&d60(&half_delta()), Pool::HalfDelta));
}

#[test]
fn ledger_one_unit_below_pool_accepted() {
    assert!(accept(&d60(&format!("4{}", rep('9', 57))), Pool::HalfDelta));
}

#[test]
fn delta_pool_is_twice_the_half_pool() {
    let delta = format!("1{}", rep('0', 58));
    assert!(!accept(&d60(&delta), Pool::Delta));
    assert!(accept(&d60(&rep('9', 58)), Pool::Delta));
    assert!(accept(&d60(&half_delta()), Pool::Delta));
    assert_eq!(pool_digits(Pool::HalfDelta), d60(&half_delta()));
    assert_eq!(pool_digits(Pool::Delta), d60(&delta));
}

#[test]
fn half_diamond_counts_half() {
    let two = format!("2{}", rep('0', 57));
    let items = [item(&two, Unit::OperatorNorm), item(&format!("6{}", rep('0', 57)), Unit::HalfDiamond)];
    let total = weighted_total(&items, Pool::HalfDelta).unwrap();
    assert_eq!(total, d60(&half_delta()));
    assert!(!accept(&total, Pool::HalfDelta));

    let items = [item(&two, Unit::OperatorNorm), item(&format!("5{}8", rep('9', 56)), Unit::HalfDiamond)];
    let total = weighted_total(&items, Pool::HalfDelta).unwrap();
    assert_eq!(total, d60(&format!("4{}", rep('9', 57))));
    assert!(accept(&total, Pool::HalfDelta));

    // Under the full pool a half-diamond item counts in full.
    let items = [item(&two, Unit::OperatorNorm), item(&format!("6{}", rep('0', 57)), Unit::HalfDiamond)];
    assert_eq!(weighted_total(&items, Pool::Delta).unwrap(), d60(&format!("8{}", rep('0', 57))));
}

#[test]
fn half_of_an_odd_total_rounds_up_once() {
    let items = [item("1", Unit::HalfDiamond), item("2", Unit::HalfDiamond)];
    assert_eq!(weighted_total(&items, Pool::HalfDelta).unwrap(), d60("2"));
    assert_eq!(weighted_total(&[], Pool::HalfDelta).unwrap(), [0u8; 60]);
}

#[test]
fn ledger_kernel_no_overflow_at_max_n() {
    // 4 * 16384 * log2(16384) rotation items at n = 16384, each an equal share of the half pool.
    let count = 4 * 16384 * 14;
    assert_eq!(count, 917_504);
    let share = "5449567522321428571428571428571428571428571428571428";
    let items = many(share, count);
    let total = weighted_total(&items, Pool::HalfDelta).unwrap();
    assert_eq!(total, d60("4999999999999999999999999999999999999999999999999999475712"));
    assert!(accept(&total, Pool::HalfDelta));
    // The same count at 10^60 - 1 units each overflows and is refused.
    assert_eq!(weighted_total(&many(&rep('9', 60), count), Pool::HalfDelta), None);
}

#[test]
fn malformed_digits_are_refused() {
    let mut bad = d60("1");
    bad[0] = 10;
    assert!(!accept(&bad, Pool::Delta));
    assert!(!below(&bad, &d60("2")));
    assert_eq!(weighted_total(&[LedgerItem { units: bad, unit: Unit::OperatorNorm }], Pool::Delta), None);
    assert_eq!(round_up_2neg128(&bad), None);
}

#[test]
fn below_is_strict() {
    assert!(below(&d60("41"), &d60("42")));
    assert!(!below(&d60("42"), &d60("42")));
    assert!(!below(&d60("43"), &d60("42")));
    assert!(below(&[0u8; 60], &d60("1")));
}

#[test]
fn units_of_2neg128_round_up_once() {
    assert_eq!(round_up_2neg128(&[0u8; 60]), Some([0u8; 60]));
    assert_eq!(round_up_2neg128(&d60("1")), Some(d60("2938735877055718769922")));
    // 2^128 - 1 units of 2^-128 stay below one; 2^128 units are one and do not fit.
    assert_eq!(
        round_up_2neg128(&d60("340282366920938463463374607431768211455")),
        Some(d60("999999999999999999999999999999999999997061264122944281230079"))
    );
    assert_eq!(round_up_2neg128(&d60("340282366920938463463374607431768211456")), None);
    assert_eq!(round_up_2neg128(&d60(&rep('9', 60))), None);
    // An exact dyadic bound, 2^-60 = 2^68 units of 2^-128, converts with no rounding.
    assert_eq!(
        round_up_2neg128(&d60("295147905179352825856")),
        Some(d60("867361737988403547205962240695953369140625"))
    );
}
