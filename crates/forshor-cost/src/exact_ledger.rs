//! The one entry point for error-ledger totals and pool comparisons.
//!
//! Every bound is carried in units of 10^-60. The arithmetic that decides a
//! run — the weighted sum of the item bounds, the halving of a half-diamond
//! bound, the conversion of a dyadic 2^-128 bound and the strict comparison
//! with the pool — is the Verus-verified `exact_ledger` kernel; this module
//! only encodes bounds as the kernel's sixty digits and back. Scale changes
//! that are outside the kernel's fixed width (a whole-ppb ceiling, or a
//! producer's declared ratio whose denominator is far above 10^60) are exact
//! integer arithmetic here, and their results are fed to the kernel.
use exact_ledger as kernel;
use forshor_schema::budget::{BudgetRule, ErrorUnit};
use num_bigint::BigUint;
use num_traits::Zero;

// The kernel keeps its own `Unit` and `Pool` (a kernel carries no
// dependencies); these ties hold them to the schema's `ErrorUnit` and
// `BudgetRule`, so a new variant on either side fails the build.
const fn kernel_unit(unit: ErrorUnit) -> kernel::Unit {
    match unit {
        ErrorUnit::OperatorNorm => kernel::Unit::OperatorNorm,
        ErrorUnit::HalfDiamond => kernel::Unit::HalfDiamond,
    }
}

const fn kernel_pool(rule: BudgetRule) -> kernel::Pool {
    match rule {
        BudgetRule::V111BLite => kernel::Pool::HalfDelta,
        BudgetRule::V120PoolDelta => kernel::Pool::Delta,
    }
}

const _: () = assert!(matches!(
    kernel_unit(ErrorUnit::OperatorNorm),
    kernel::Unit::OperatorNorm
));
const _: () = assert!(matches!(
    kernel_unit(ErrorUnit::HalfDiamond),
    kernel::Unit::HalfDiamond
));
const _: () = assert!(matches!(
    kernel_pool(BudgetRule::V111BLite),
    kernel::Pool::HalfDelta
));
const _: () = assert!(matches!(
    kernel_pool(BudgetRule::V120PoolDelta),
    kernel::Pool::Delta
));

/// 10^60 units: one whole probability, or operator-norm error.
pub fn one() -> BigUint {
    BigUint::from(10u32).pow(60)
}

/// A whole-ppb ceiling in units of 10^-60. A scale change, exact.
pub fn units_of_ppb(ppb: u64) -> BigUint {
    BigUint::from(ppb) * BigUint::from(10u32).pow(51)
}

/// `num / den`, rounded up: a producer's declared ratio in its own units.
pub fn ceil_div(num: &BigUint, den: &BigUint) -> BigUint {
    if den.is_zero() {
        return BigUint::zero();
    }
    (num + den - 1u32) / den
}

/// A bound held in units of 2^-128, re-expressed in units of 10^-60 and
/// rounded up once, by the kernel. A count at or above 2^128 stands for a
/// bound of one or more, which no pool admits; it is kept at exactly one.
pub fn units_of_2neg128(units: &BigUint) -> BigUint {
    match digits60(units) {
        Some(d) => match kernel::round_up_2neg128(&d) {
            Some(r) => from_digits60(&r),
            None => one(),
        },
        None => one(),
    }
}

/// The pool `rule` prices against, in units of 10^-60.
pub fn pool(rule: BudgetRule) -> BigUint {
    rule.pool()
}

/// The exact weighted total of `items` under `rule`, or `None` when it reaches
/// one: no pool reaches one, so such a ledger is refused whatever its value.
pub fn total(items: &[(BigUint, ErrorUnit)], rule: BudgetRule) -> Option<BigUint> {
    let mut kernel_items = Vec::with_capacity(items.len());
    for (units, unit) in items {
        kernel_items.push(kernel::LedgerItem {
            units: digits60(units)?,
            unit: kernel_unit(*unit),
        });
    }
    kernel::weighted_total(&kernel_items, kernel_pool(rule)).map(|t| from_digits60(&t))
}

/// Whether an exact total is strictly below a pool, decided by the kernel.
/// A total at or above one never fits: no pool reaches one.
pub fn fits(total: &BigUint, pool: &BigUint) -> bool {
    match (digits60(total), digits60(pool)) {
        (Some(t), Some(p)) => kernel::below(&t, &p),
        _ => false,
    }
}

/// Sixty big-endian decimal digits of a value below one, or `None`.
fn digits60(units: &BigUint) -> Option<[u8; 60]> {
    let s = units.to_str_radix(10);
    if s.len() > 60 {
        return None;
    }
    let mut d = [0u8; 60];
    for (i, b) in s.bytes().enumerate() {
        d[60 - s.len() + i] = b - b'0';
    }
    Some(d)
}

fn from_digits60(d: &[u8; 60]) -> BigUint {
    let s: String = d.iter().map(|v| char::from(b'0' + v)).collect();
    s.parse().expect("sixty decimal digits")
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::budget::{BudgetRule, ErrorUnit};
    use num_bigint::BigUint;

    #[test]
    fn fits_is_strict() {
        let p = BudgetRule::V111BLite.pool();
        assert!(!fits(&p, &p));
        assert!(fits(&(&p - 1u32), &p));
        let full = BudgetRule::V120PoolDelta.pool();
        assert!(!fits(&full, &full));
        assert!(fits(&(&full - 1u32), &full));
        // Any pool, not only the two rule pools.
        assert!(fits(&BigUint::from(41u32), &BigUint::from(42u32)));
        assert!(!fits(&BigUint::from(42u32), &BigUint::from(42u32)));
    }

    #[test]
    fn values_at_or_above_one_never_fit() {
        let one = one();
        assert!(!fits(&one, &BudgetRule::V120PoolDelta.pool()));
        assert!(!fits(&(&one * 3u32), &BudgetRule::V120PoolDelta.pool()));
        assert_eq!(units_of_ppb(1_000_000_000), one);
        assert_eq!(units_of_2neg128(&(BigUint::from(1u32) << 200usize)), one);
    }

    #[test]
    fn ledger_total_weights_each_unit_by_the_rule() {
        let ten = BigUint::from(10u32);
        let items = [
            (BigUint::from(2u32) * ten.pow(57), ErrorUnit::OperatorNorm),
            (BigUint::from(6u32) * ten.pow(57), ErrorUnit::HalfDiamond),
        ];
        assert_eq!(total(&items, BudgetRule::V111BLite), Some(BudgetRule::V111BLite.pool()));
        assert_eq!(total(&items, BudgetRule::V120PoolDelta), Some(BigUint::from(8u32) * ten.pow(57)));
        assert_eq!(total(&[(one(), ErrorUnit::OperatorNorm)], BudgetRule::V120PoolDelta), None);
        assert_eq!(total(&[], BudgetRule::V111BLite), Some(BigUint::from(0u32)));
    }

    #[test]
    fn kernel_pools_are_the_rule_pools() {
        for rule in [BudgetRule::V111BLite, BudgetRule::V120PoolDelta] {
            let p = rule.pool();
            assert_eq!(
                exact_ledger::pool_digits(kernel_pool(rule)),
                digits60(&p).unwrap()
            );
            // The kernel's own acceptance agrees with `fits` at the boundary.
            assert!(!exact_ledger::accept(&digits60(&p).unwrap(), kernel_pool(rule)));
            assert!(exact_ledger::accept(
                &digits60(&(&p - 1u32)).unwrap(),
                kernel_pool(rule)
            ));
        }
    }

    #[test]
    fn ppb_and_dyadic_units_are_exact() {
        let ten = BigUint::from(10u32);
        assert_eq!(units_of_ppb(4_999_999), BigUint::from(4_999_999u32) * ten.pow(51));
        assert_eq!(
            units_of_2neg128(&BigUint::from(1u32)),
            "2938735877055718769922".parse::<BigUint>().unwrap()
        );
    }
}
