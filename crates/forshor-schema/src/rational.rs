//! Exact non-negative rational numbers (no floating point anywhere).

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cmp::Ordering;
use std::fmt;

/// Maximum accepted length of a rational string; each side gets half.
pub const MAX_RATIONAL_CHARS: usize = 4096;

/// A reduced, non-negative rational `num/den` with `den >= 1`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rational {
    num: BigUint,
    den: BigUint,
}

impl Rational {
    pub fn new(num: BigUint, den: BigUint) -> Result<Self, &'static str> {
        if den.is_zero() {
            return Err("rational_zero_denominator");
        }
        let g = num.gcd(&den);
        Ok(Self { num: num / &g, den: den / &g })
    }

    pub fn from_int(u: u128) -> Self {
        Self { num: BigUint::from(u), den: BigUint::one() }
    }

    /// `units / 10^60`, reduced.
    pub fn from_units_1e60(units: &BigUint) -> Self {
        Self::new(units.clone(), BigUint::from(10u32).pow(60)).expect("nonzero denominator")
    }

    pub fn num(&self) -> &BigUint {
        &self.num
    }

    pub fn den(&self) -> &BigUint {
        &self.den
    }

    pub fn ceil(&self) -> BigUint {
        self.num.div_ceil(&self.den)
    }

    /// Multiplication by an integer; arbitrary precision, so it cannot overflow.
    pub fn checked_mul_int(&self, k: u128) -> Self {
        Self::new(&self.num * BigUint::from(k), self.den.clone()).expect("nonzero denominator")
    }

    pub fn add(&self, o: &Self) -> Self {
        Self::new(&self.num * &o.den + &o.num * &self.den, &self.den * &o.den)
            .expect("nonzero denominator")
    }

    pub fn mul(&self, o: &Self) -> Self {
        Self::new(&self.num * &o.num, &self.den * &o.den).expect("nonzero denominator")
    }

    pub fn parse(s: &str) -> Result<Self, &'static str> {
        let mut parts = s.split('/');
        let (n, d) = match (parts.next(), parts.next(), parts.next()) {
            (Some(n), Some(d), None) => (n, d),
            _ => return Err("rational_malformed"),
        };
        let side_ok = |t: &str| {
            !t.is_empty()
                && t.len() <= MAX_RATIONAL_CHARS / 2
                && t.bytes().all(|b| b.is_ascii_digit())
                && (t == "0" || !t.starts_with('0'))
        };
        if !side_ok(n) || !side_ok(d) {
            return Err("rational_malformed");
        }
        if d == "0" {
            return Err("rational_zero_denominator");
        }
        let num: BigUint = n.parse().map_err(|_| "rational_malformed")?;
        let den: BigUint = d.parse().map_err(|_| "rational_malformed")?;
        Self::new(num, den)
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Serialize for Rational {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Rational {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let s = String::deserialize(d)?;
        Rational::parse(&s).map_err(serde::de::Error::custom)
    }
}
