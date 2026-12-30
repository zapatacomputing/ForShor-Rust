//! Eligibility by exact grid distance. Counts are per occurrence, not per
//! distinct coefficient. Width bins also encode the first kick on each leaf.
use crate::HybridResult as Result;
use num_bigint::{BigInt, BigUint};
use num_traits::{ToPrimitive, Zero};
use std::f64::consts::PI;

pub const MAX_BITS: u32 = 32;
const GRID: u64 = 1u64 << MAX_BITS;

#[derive(Default, Clone, Copy)]
pub struct Counts {
    pub identities: u64,
    pub exact_identities: u64,
    pub exact: u64,
    pub underflow: u64,
    pub kicks: u64,
    pub kicking_leaves: u64,
    pub charge: u64,
    pub saving: u64,
    pub deviation: f64,
    pub widest: (u64, u64),
    pub gradient: u32,
}

impl Counts {
    pub fn add(&mut self, other: &Self, copies: u64) -> Result<()> {
        let add = |a, b| method_rules::replace(a, 0, b, copies).ok_or("count overflow");
        self.identities = add(self.identities, other.identities)?;
        self.exact_identities = add(self.exact_identities, other.exact_identities)?;
        self.exact = add(self.exact, other.exact)?;
        self.underflow = add(self.underflow, other.underflow)?;
        self.kicks = add(self.kicks, other.kicks)?;
        self.kicking_leaves = add(self.kicking_leaves, other.kicking_leaves)?;
        self.charge = add(self.charge, other.charge)?;
        self.saving = add(self.saving, other.saving)?;
        self.deviation += other.deviation * copies as f64;
        self.widest = self.widest.max(other.widest);
        self.gradient = method_rules::merge_gradient(self.gradient, other.gradient, other.kicks);
        Ok(())
    }

    pub fn removed(&self) -> u64 {
        self.identities + self.kicks
    }
}

/// Return reduced dyadic width and raw distance numerator in units 1/(GRID*d).
/// Reflection of an angle changes neither quantity. An implementation of the
/// gate itself must still use the original sign, including the product MSB.
fn nearest(a: &BigUint, d: &BigUint) -> Result<(u32, BigUint)> {
    let scaled = a << MAX_BITS;
    let mut k = (&scaled / d).to_u64().ok_or("grid quotient")?;
    let mut dist = scaled - d * k;
    if (&dist << 1usize) > *d {
        k += 1;
        dist = d - dist;
    }
    Ok((MAX_BITS.saturating_sub(k.trailing_zeros()), dist))
}

// Convert a small rational to nearest binary64 without overflowing a large
// numerator or denominator, including nearest-even subnormal rounding.
fn fraction(n: &BigUint, d: &BigUint) -> Result<f64> {
    if n.is_zero() {
        return Ok(0.0);
    }
    let gap = d.bits().checked_sub(n.bits()).ok_or("invalid distance")?;
    if gap > 1075 {
        return Ok(0.0);
    }
    let shift = (gap + 52 + u64::from((n << gap) < *d)).min(1074);
    let scaled = n << shift;
    let mut q = (&scaled / d).to_u64().ok_or("fraction mantissa")?;
    let twice = (scaled - d * q) << 1usize;
    if twice > *d || (twice == *d && q % 2 == 1) {
        q += 1;
    }
    if shift == 1074 {
        return Ok(f64::from_bits(q));
    }
    // A reciprocal powi can overflow before the multiplication rescales it.
    // Add the fraction bits so a rounded carry increments the exponent.
    let exponent = 1075 - shift;
    Ok(f64::from_bits((exponent << 52) + (q - (1u64 << 52))))
}

struct Word {
    lower: BigUint,
    upper: BigUint,
    dmax: u128,
    eps: f64,
    rate: f64,
}

impl Word {
    fn new(eps: f64, rate: f64) -> Result<Self> {
        // The #397 dyadic screen is floored at 80 bits. Keep a one-unit
        // guard on either side for inexpensive rejection of other angles.
        let dmax = ((eps / 2.0).asin() / PI * (1u128 << 80) as f64) as u128;
        let spacing = 1u128 << (80 - MAX_BITS);
        if 2 * (dmax + 1) >= spacing {
            return Err("ambiguous grid");
        }
        Ok(Self {
            dmax,
            eps,
            rate,
            lower: BigUint::from(dmax + 1),
            upper: BigUint::from(spacing - dmax - 1),
        })
    }

    fn leaf(&self, leaf: (BigInt, BigUint, u64, u64, u64), bins: &mut Bins) -> Result<()> {
        let (num, d, x, z, copies) = leaf;
        let bits = x
            .checked_add(z)
            .filter(|v| *v <= forshor_schema::geometry::limits::MAX_LEAF_WIDTH)
            .ok_or("leaf width")?;
        if d.is_zero() || x == 0 || z == 0 || copies == 0 {
            return Err("invalid leaf");
        }
        bins.add_sites(bits, copies)?;
        bins.leaves += copies;
        let a = num.magnitude() % &d;
        let pow = d.trailing_zeros().ok_or("zero denominator")?;
        let resolution = if a.is_zero() {
            Some(0)
        } else if (&a << pow) % &d == BigUint::zero() {
            Some(pow.saturating_sub(a.trailing_zeros().unwrap_or(0)))
        } else {
            None
        };
        let active = resolution.map_or(bits, |s| s.min(bits));
        bins.counts[0].identities += (bits - active) * copies;
        if active == 0 {
            return Ok(());
        }
        if let Some(s) = resolution {
            bins.minimum = bins.minimum.min(s - active + 1);
        }
        let prefix = (&a << (active + 79)) / &d;
        let mask = BigUint::from((1u64 << (80 - MAX_BITS)) - 1);
        let mut first = MAX_BITS + 1;
        for bit in 0..active {
            let low = (&prefix >> (active - bit - 1)) & &mask;
            if low > self.lower && low < self.upper {
                continue;
            }
            let value = (&a << bit) % &d;
            let (width, dist) = nearest(&value, &d)?;
            // #397 prices a near-zero, nonidentity turn as width one.
            let width = width.max(1);
            let t = method_rules::kick_charge(width);
            if t as f64 >= self.rate {
                continue;
            }
            if resolution.is_some() && (&dist << (80 - MAX_BITS)) > &d * self.dmax {
                continue;
            }
            let error = 2.0 * (PI * fraction(&dist, &(&d << MAX_BITS))?).sin();
            if error > self.eps {
                continue;
            }
            let bin = &mut bins.counts[width as usize];
            bin.kicks += copies;
            if dist.is_zero() {
                bin.exact += copies;
            } else if error == 0.0 {
                bin.underflow += copies;
            }
            bin.charge += t * copies;
            bin.deviation += error * copies as f64;
            first = first.min(width);
        }
        if first <= MAX_BITS {
            let bin = &mut bins.counts[first as usize];
            bin.kicking_leaves += copies;
            bin.widest = bin.widest.max((bits, z));
            // Product and both sign corrections, less SignedProduct. Charge
            // the shell change once if any surviving bit kicks on this leaf.
            bin.saving += (16 * bits - 8 * x.max(z) - 16) * copies;
        }
        Ok(())
    }
}

pub struct Bins {
    pub counts: [Counts; 33],
    pub leaves: u64,
    pub minimum: u64,
    pub sites: u64,
    expected: u64,
}

impl Bins {
    fn new(expected: u64) -> Self {
        Self {
            counts: [Counts::default(); 33],
            leaves: 0,
            minimum: u64::MAX,
            sites: 0,
            expected,
        }
    }
    fn add_sites(&mut self, width: u64, copies: u64) -> Result<()> {
        self.sites = method_rules::replace(self.sites, 0, width, copies)
            .filter(|&n| n <= self.expected)
            .ok_or("count exceeds component")?;
        Ok(())
    }
}

pub fn grow(
    leaves: Vec<(BigInt, BigUint, u64, u64, u64)>,
    expected: u64,
    eps: f64,
    rate: f64,
) -> Result<Bins> {
    let mut bins = Bins::new(expected);
    let word = Word::new(eps, rate)?;
    let mut work = 0u64;
    for leaf in leaves {
        work = work
            .checked_add(leaf.2)
            .and_then(|w| w.checked_add(leaf.3))
            .filter(|&n| n <= 4_000_000)
            .ok_or("grow enumeration bound")?;
        word.leaf(leaf, &mut bins)?;
    }
    if bins.sites != expected {
        return Err("grow site mismatch");
    }
    Ok(bins)
}

/// J5 leaves arithmetic, compensations and dirty carries intact. Each CP is
/// three signed half-turn rotations. Select all three or none. A qualifying
/// fine-grid point is unique, so all coarser caps use its reduced width.
pub fn internal(
    taps: impl Iterator<Item = (BigInt, BigUint, u64)>,
    expected: u64,
    rotations: u64,
    rate: f64,
) -> Result<Bins> {
    let mut bins = Bins::new(expected);
    let (lhs, rhs) = method_rules::grid_factor(rotations, GRID).ok_or("grid scale")?;
    if lhs <= rhs * 2 {
        return Err("nonunique tap grid");
    }
    for (num, den, copies) in taps {
        if den.is_zero() || copies == 0 {
            return Err("invalid tap");
        }
        bins.add_sites(3, copies)?;
        let d = den << 1usize;
        let a = num.magnitude() % &d;
        let (width, dist) = nearest(&a, &d)?;
        let cost = method_rules::kick_charge(width);
        if cost as f64 >= rate || &dist * lhs > &d * rhs {
            continue;
        }
        let bin = &mut bins.counts[width as usize];
        let sites = 3 * copies;
        if width == 0 {
            bin.identities += sites;
            if dist.is_zero() {
                bin.exact_identities += sites;
            }
        } else {
            bin.kicks += sites;
            if dist.is_zero() {
                bin.exact += sites;
            }
            bin.charge += cost * sites;
        }
        if !dist.is_zero() {
            bin.deviation += (44.0 / 7.0) * fraction(&dist, &(&d << MAX_BITS))? * (sites as f64);
        }
    }
    if bins.sites != expected {
        return Err("tap census mismatch");
    }
    Ok(bins)
}

// Exact value of a nonnegative binary64 in units of the least subnormal.
pub fn units(x: f64) -> Result<BigUint> {
    if !x.is_finite() || x < 0.0 {
        return Err("invalid numerical charge");
    }
    let exponent = (x.to_bits() >> 52) & 2047;
    let mantissa = x.to_bits() & ((1u64 << 52) - 1);
    if exponent == 0 {
        return Ok(BigUint::from(mantissa));
    }
    Ok(BigUint::from(mantissa + (1u64 << 52)) << (exponent - 1))
}

pub fn grow_tolerance(mut eps: f64, kept: u64, prep: f64, deviation: f64) -> Result<f64> {
    let fixed = units(prep)? + units(deviation)?;
    let pool = BigUint::from(1u8) << 1074usize;
    for _ in 0..8 {
        if (&fixed + units(eps)? * kept) * 200u32 <= pool {
            return Ok(eps);
        }
        eps = eps.next_down();
    }
    Err("insufficient residual error budget")
}
