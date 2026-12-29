//! The one place an existing floating-point model fit becomes an exact `Rational`.
//!
//! Pricing paths never use floating point. A legacy fit that is still stated as
//! an `f64` constant enters exact arithmetic here, through [`from_f64_exact`],
//! and nowhere else; `tests/no_float_outside_legacy_fit.rs` enforces that.

use forshor_schema::rational::Rational;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive};

pub const LEGACY_FIT_NOT_FINITE: &str = "legacy_fit_not_finite";
pub const LEGACY_FIT_NEGATIVE: &str = "legacy_fit_negative";

/// The exact value of a finite, non-negative `f64`, with no rounding: every
/// finite double is `m · 2^e` for integers `m`, `e`.
pub fn from_f64_exact(x: f64) -> Result<Rational, &'static str> {
    if !x.is_finite() {
        return Err(LEGACY_FIT_NOT_FINITE);
    }
    if x.is_sign_negative() && x != 0.0 {
        return Err(LEGACY_FIT_NEGATIVE);
    }
    let bits = x.to_bits();
    let exp_bits = ((bits >> 52) & 0x7ff) as i64;
    let frac = bits & ((1u64 << 52) - 1);
    // value = mant · 2^(exp - 1075); subnormals have exponent field 0.
    let (mant, exp) = if exp_bits == 0 { (frac, -1074i64) } else { (frac | (1u64 << 52), exp_bits - 1075) };
    let mant = BigUint::from(mant);
    if exp >= 0 {
        Rational::new(mant << (exp as usize), BigUint::one())
    } else {
        Rational::new(mant, BigUint::one() << ((-exp) as usize))
    }
}

/// The legacy T fit a PhaseProduct design publishes as `T`: its base T plus,
/// per rotation, `max(1, 3.075 · log2(rotations / 0.005) + 0.86)`. A pure
/// function of the counts of the design pass (`base_t = 4 · (toffoli + and)`
/// and `rotations`); `None` when it does not fit an `f64` (`FIT_OVERFLOW`).
pub fn product_t_fit(base_t: &BigUint, rotations: &BigUint) -> Option<f64> {
    base_t.to_f64().zip(rotations.to_f64()).and_then(|(t, r)| {
        let cost = if r == 0.0 { t } else { t + r * (3.075 * (r / 0.005).log2() + 0.86).max(1.0) };
        cost.is_finite().then_some(cost)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_values() {
        assert_eq!(from_f64_exact(0.0).unwrap().to_string(), "0/1");
        assert_eq!(from_f64_exact(-0.0).unwrap().to_string(), "0/1");
        assert_eq!(from_f64_exact(1.5).unwrap().to_string(), "3/2");
        assert_eq!(from_f64_exact(1024.0).unwrap().to_string(), "1024/1");
        assert_eq!(from_f64_exact(0.1).unwrap().to_string(), "3602879701896397/36028797018963968");
        assert_eq!(from_f64_exact(f64::from_bits(1)).unwrap().den(), &(BigUint::one() << 1074usize));
        assert_eq!(from_f64_exact(f64::NAN), Err(LEGACY_FIT_NOT_FINITE));
        assert_eq!(from_f64_exact(-1.0), Err(LEGACY_FIT_NEGATIVE));
    }

    #[test]
    fn product_fit_is_the_published_t() {
        let t = product_t_fit(&BigUint::from(4u8), &BigUint::from(0u8)).unwrap();
        assert_eq!(t, 4.0);
        let one = product_t_fit(&BigUint::from(0u8), &BigUint::from(1u8)).unwrap();
        assert_eq!(one, 3.075 * (1.0f64 / 0.005).log2() + 0.86);
        let huge = BigUint::from(1u8) << 2000usize;
        assert_eq!(product_t_fit(&huge, &BigUint::from(1u8)), None);
    }
}
