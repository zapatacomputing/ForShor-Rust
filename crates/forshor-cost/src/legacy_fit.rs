//! The one place an existing floating-point model fit becomes an exact `Rational`.
//!
//! Pricing paths never use floating point. A legacy fit that is still stated as
//! an `f64` constant enters exact arithmetic here, through [`from_f64_exact`],
//! and nowhere else; `tests/no_float_outside_legacy_fit.rs` enforces that.

use forshor_schema::rational::Rational;
use num_bigint::BigUint;
use num_traits::One;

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
}
