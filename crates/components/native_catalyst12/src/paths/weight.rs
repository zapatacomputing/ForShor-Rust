//! Exact path weights. Reducing a prefix modulo one would discard information
//! needed by a later fractional coefficient.
use super::{charge, Result};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, ToPrimitive, Zero};
use census_budget::Budget;

const MAX_BITS: u64 = 65_536;

pub struct Weight {
    pub num: BigInt,
    pub den: BigUint,
}

fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    while !b.is_zero() {
        let r = a % &b;
        a = b;
        b = r;
    }
    a
}

impl Weight {
    fn bounded(num: BigInt, den: BigUint) -> Result<Self> {
        if num.bits().max(den.bits()) > MAX_BITS {
            return Err("grow rational exceeds 65536 bits".into());
        }
        Ok(Self { num, den })
    }

    pub fn times(&self, factor: &Self) -> Result<Self> {
        Self::bounded(&self.num * &factor.num, &self.den * &factor.den)
    }

    pub fn reduced(&self) -> (BigInt, BigUint) {
        if self.den.is_one() {
            return (self.num.clone(), BigUint::one());
        }
        let g = gcd(self.den.clone(), self.num.magnitude() % &self.den);
        (&self.num / BigInt::from(g.clone()), &self.den / g)
    }

    // The root already includes N. Return frac(weight / 2^scale) in lowest
    // terms and a leading word used solely to accelerate exact sorting.
    pub fn turn(&self, scale: u64) -> (u64, BigInt, BigUint) {
        let Some(zeros) = self.num.trailing_zeros() else {
            return (0, BigInt::zero(), BigUint::one());
        };
        let twos = self.den.trailing_zeros().unwrap();
        let mut odd = &self.den >> twos;
        let cancel = zeros.min(scale + twos);
        let mut n = self.num.magnitude() >> cancel;
        if !odd.is_one() {
            let g = gcd(odd.clone(), &n % &odd);
            n /= &g;
            odd /= g;
        }
        let shift = scale + twos - cancel;
        let d = &odd << shift;
        if odd.is_one() {
            n &= &d - 1u32;
        } else {
            n %= &d;
        }
        if self.num.sign() == Sign::Minus && !n.is_zero() {
            n = &d - n;
        }
        // 0 <= n < d, so the prefix always fits u64.
        let prefix = if odd.is_one() && shift >= 64 {
            &n >> (shift - 64)
        } else {
            (&n << 64u32) / &d
        };
        (prefix.to_u64().unwrap(), n.into(), d)
    }
}

// Lagrange interpolation solves M^T c = (1, B, ..., B^(q-1)).
// Row i holds x_i^j y_i^(q-1-j), including the scaled reciprocal rows.
// The homogeneous Lagrange basis for i is the product of linear forms
// X*y_j - Y*x_j for j != i, normalized to 1 at (x_i,y_i). Evaluate at (B,1).
pub fn coefficients(nodes: &[(BigInt, BigInt)], limb: u64, budget: &mut Budget) -> Result<Vec<Weight>> {
    let mut weights = Vec::with_capacity(nodes.len());
    for (i, (x, y)) in nodes.iter().enumerate() {
        // One interpolation term per pair of nodes.
        charge(budget, nodes.len() as u128)?;
        let mut num = BigInt::one();
        let mut den = BigInt::one();
        for (j, (u, v)) in nodes.iter().enumerate() {
            if i != j {
                num *= (v << limb) - u;
                den *= x * v - y * u;
            }
        }
        if den.is_zero() {
            return Err("singular grow interpolation table".into());
        }
        if den.sign() == Sign::Minus {
            num = -num;
        }
        let mut den = den.into_parts().1;
        let factor = gcd(den.clone(), num.magnitude() % &den);
        num /= BigInt::from(factor.clone());
        den /= factor;
        weights.push(Weight::bounded(num, den)?);
    }
    Ok(weights)
}
