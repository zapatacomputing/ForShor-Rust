//! I1 controlled/src/lib.rs middle-product screen. Also handles a single
//! constant uncontrolled angle (r=1, modulus=1) after grow's path reduction.
use crate::grow::Leaf;
use crate::Result;
use num_bigint::BigUint;
use forshor_schema::geometry::MAX_N;
use num_traits::{ToPrimitive, Zero};
use std::f64::consts::PI;

// Round numerators are sized by the run's width: 32 limbs (2048 bits) up to
// that width, otherwise ceil(bits / 64), never more than MAX_LIMBS.
const DEFAULT_LIMBS: usize = 32;
const MAX_LIMBS: usize = (MAX_N as usize).div_ceil(64);

fn limbs_for(bits: u64) -> usize {
    (bits as usize).div_ceil(64)
}
const SCALE: f64 = (1u128 << 127) as f64 * 2.0;
const LIMIT: &str = "kick screen work limit";

struct Round<'a> {
    r: &'a BigUint,
    digits: Vec<u64>,
}

// B = 2^64. At bit offset h, a holds the reversed limbs of
// A = floor((w/D) * 2^h * B^(limbs+2)), starting at limb limbs+1. For each r_i,
// only the middle three products affect floor(r*A/B^limbs) mod B^2,
// apart from < 1 unit of dropped low limbs and < 1 unit of rounding.
// Truncating A itself loses < 1 further unit since r < B^limbs.
fn uncertainty(limbs: usize) -> u128 {
    2 * limbs as u128 + 1
}

fn window(a: &[u64], round: &Round) -> u128 {
    let mut sum = 0u128;
    for (&digit, &[high, mid, low]) in round.digits.iter().zip(a.array_windows::<3>()) {
        let r = u128::from(digit);
        let upper = u128::from(high.wrapping_mul(digit)) << 64;
        let lower = (r * u128::from(low)) >> 64;
        sum = sum
            .wrapping_add(upper | lower)
            .wrapping_add(r * u128::from(mid));
    }
    sum
}

// The cheap screen shifts a whole 64-site block, magnifying its error
// by 2^j. For a possible hit, shift the factor instead. One extra low
// limb provides the exact input to window() at this bit, even at j=63.
fn refine(prefix: &[u64], round: &Round, j: u64) -> u128 {
    let mut buf = [0u64; MAX_LIMBS + 2];
    let shifted = &mut buf[..round.digits.len() + 2];
    for (out, &[hi, lo]) in shifted.iter_mut().zip(prefix.array_windows::<2>()) {
        *out = (hi << j) | (lo >> (64 - j));
    }
    window(shifted, round)
}

// F1 kicks/src/classify.rs::fraction: nearest-even, including subnormals.
fn fraction(n: &BigUint, d: &BigUint) -> Result<f64> {
    if n.is_zero() {
        return Ok(0.0);
    }
    let gap = d.bits() - n.bits();
    if gap > 1075 {
        return Ok(0.0);
    }
    let shift = (gap + 52 + u64::from((n << gap) < *d)).min(1074);
    let scaled = n << shift;
    let mut q = (&scaled / d).to_u64().ok_or("controlled fraction")?;
    let twice = (scaled - d * q) << 1usize;
    if twice > *d || (twice == *d && q % 2 == 1) {
        q += 1;
    }
    if shift == 1074 {
        return Ok(f64::from_bits(q));
    }
    Ok(f64::from_bits(((1075 - shift) << 52) + (q - (1u64 << 52))))
}
struct Hit {
    width: u32,
    exact: bool,
    error: f64,
    upper: u128,
}

pub struct Test {
    eps: f64,
    rate: f64,
    dmax: u128,
    cutoff: u128,
    cap: u32,
    grid: u128,
}

impl Test {
    pub fn new(eps: f64, rate: f64, cap: u32) -> Result<Self> {
        if !(4..=32).contains(&cap) {
            return Err("expected max_gradient_bits in 4..=32".into());
        }
        let dmax = ((eps / 2.0).asin() / PI * (1u128 << 80) as f64) as u128;
        if 2 * (dmax + 1) >= 1u128 << (80 - cap) {
            return Err("ambiguous kick grid; lower max_gradient_bits".into());
        }
        // 2 sin(pi d) >= 4d for 0 <= d <= 1/2. Loose rejection only.
        let cutoff = (eps * 0.25 * SCALE) as u128;
        Ok(Self {
            eps,
            rate,
            dmax,
            cutoff,
            cap,
            grid: 1u128 << (128 - cap),
        })
    }

    // All coarser grids are subsets of the requested grid. A nonzero
    // turn near a whole turn still costs a width-one kick, not an identity.
    fn kick(&self, k: u64, exact: bool, error: f64, upper: u128) -> Option<Hit> {
        let width = self.cap.saturating_sub(k.trailing_zeros()).max(1);
        (error <= self.eps && (kick_charge(width) as f64) < self.rate).then_some(
            Hit {
                width,
                exact,
                error,
                upper,
            },
        )
    }

    fn direct(&self, w: &BigUint, r: &BigUint, d: &BigUint, bit: u64) -> Result<Option<Hit>> {
        let a = ((w * r) << bit) % d;
        if a.is_zero() {
            return Ok(Some(Hit {
                width: 0,
                exact: true,
                error: 0.0,
                upper: 0,
            }));
        }
        let scaled = &a << self.cap;
        let mut k = (&scaled / d).to_u64().ok_or("kick grid quotient")?;
        let mut dist = scaled - d * k;
        if (&dist << 1usize) > *d {
            k += 1;
            dist = d - dist;
        }
        // The downward 80-bit test is only for dyadics. An unreduced a/d
        // is dyadic exactly when its denominator's odd part divides a.
        if (&dist << (80 - self.cap)) > d * self.dmax
            && (&a % (d >> d.trailing_zeros().unwrap())).is_zero()
        {
            return Ok(None);
        }
        let error = 2.0 * (PI * fraction(&dist, &(d << self.cap))?).sin();
        // Ceil distance in 2^-96 turns, even when binary64 underflows.
        let upper = (((&dist << (96 - self.cap)) + d - 1u32) / d)
            .to_u128().ok_or("distance range")?;
        Ok(self.kick(k, dist.is_zero(), error, upper))
    }

    // None requests direct arithmetic. The whole interval must be in
    // one open grid cell, have the same nearest point, and round to the same
    // binary64 distance. Otherwise even a one-unit error could change a hit.
    fn interval(&self, p: u128, uncertainty: u128) -> Option<(u64, f64, u128)> {
        let low = p & (self.grid - 1);
        let high = low + uncertainty;
        let quotient = p >> (128 - self.cap);
        let (k, near, far) = if low > 0 && high < self.grid / 2 {
            (quotient, low, high)
        } else if low > self.grid / 2 && high < self.grid {
            (quotient + 1, self.grid - high, self.grid - low)
        } else {
            return None;
        };
        if near as f64 != far as f64 {
            return None;
        }
        let error = 2.0 * (PI * (near as f64 / SCALE)).sin();
        if error <= self.eps && far > self.dmax << 48 {
            return None;
        }
        Some((k as u64, error, far.div_ceil(1u128 << 32)))
    }
}

fn kick_charge(width: u32) -> u64 {
    4 * u64::from(width.saturating_sub(1))
}

// The caller checks sum(sites) <= R <= 2^53/400. Each site costs at
// most 124 T, credits at most 16 T, and contributes <= eps/4 turns.
#[derive(Default, Clone)]
pub struct Counts {
    pub identities: u64,
    pub kicks: u64,
    pub exact: u64,
    pub charge: u64,
    pub saving: u64,
    pub kicking_leaves: u64,
    pub widest: (u64, u64),
    pub gradient: u32,
    pub deviation: f64,
    pub upper: u128,
    pub underflow: u64,
}

impl Counts {
    pub fn add(&mut self, rhs: &Self, copies: u64) {
        self.identities += rhs.identities * copies;
        self.kicks += rhs.kicks * copies;
        self.exact += rhs.exact * copies;
        self.charge += rhs.charge * copies;
        self.saving += rhs.saving * copies;
        self.kicking_leaves += rhs.kicking_leaves * copies;
        self.widest = self.widest.max(rhs.widest);
        self.gradient = self.gradient.max(rhs.gradient);
        self.deviation += rhs.deviation * copies as f64;
        self.upper += rhs.upper * copies as u128;
        self.underflow += rhs.underflow * copies;
    }
}

pub fn accumulate(
    paths: &[Leaf],
    multipliers: &[BigUint],
    modulus: &BigUint,
    test: &Test,
) -> Result<Vec<Counts>> {
    let mut max_bits = 0u64;
    for r in multipliers {
        if r.bits() > MAX_N as u64 {
            return Err(LIMIT.into());
        }
        max_bits = max_bits.max(r.bits());
    }
    let limbs = if max_bits <= 2048 { DEFAULT_LIMBS } else { limbs_for(max_bits) };
    let uncertainty = uncertainty(limbs);
    let mut unique_rounds = Vec::<Round>::new();
    let mut index_by_r = std::collections::HashMap::<&BigUint, usize>::new();
    let mut round_indices = Vec::with_capacity(multipliers.len());
    for r in multipliers {
        if let Some(&idx) = index_by_r.get(r) {
            round_indices.push(idx);
            continue;
        }
        let mut digits = vec![0u64; limbs];
        for (dst, v) in digits.iter_mut().zip(r.iter_u64_digits()) {
            *dst = v;
        }
        let idx = unique_rounds.len();
        index_by_r.insert(r, idx);
        unique_rounds.push(Round { r, digits });
        round_indices.push(idx);
    }
    let mut unique_totals = vec![Counts::default(); unique_rounds.len()];
    let scale = (limbs.div_ceil(DEFAULT_LIMBS) as u64).max(1).pow(3);
    let mut work = 128_000_000u64.saturating_mul(scale);
    let mut remaining = 4_000_000u64.saturating_mul(scale);
    for (num, den, x, z, copies) in paths {
        let n = x + z;
        work = work.checked_sub(n.div_ceil(64) * multipliers.len() as u64).ok_or(LIMIT)?;
        if n > u64::from(MAX_N) || num.bits().max(den.bits()) > forshor_schema::geometry::limits::MAX_AF_ANGLE_BITS || den.is_zero() {
            return Err(LIMIT.into());
        }
        let d = den * modulus;
        // Negation (including the signed MSB) preserves all price decisions.
        // Reduce only against the combined modulus, never against den alone.
        let w = num.magnitude() % &d;
        let blocks = n.div_ceil(64) as usize;
        let words = limbs + 2 + blocks;
        let mut prefix = ((&w << (64 * words)) / &d).to_u64_digits();
        prefix.resize(words, 0);
        prefix.reverse();
        let cost = d.bits().div_ceil(2304).pow(2);
        for (round, bin) in unique_rounds.iter().zip(&mut unique_totals) {
            if w.is_zero() || round.r.is_zero() {
                bin.identities += n * copies;
                continue;
            }
            let mut kicking = false;
            'blocks: for block in 0..blocks {
                let offset = block as u64 * 64;
                // Most significant limb first: one more block of 2^64
                // scaling discards the leading limb modulo the window.
                let a = &prefix[block..];
                let word = window(a, round);
                for j in 0..64.min(n - offset) {
                    let p = word << j;
                    let slack = uncertainty << j;
                    // The true residue is in [p,p+slack] modulo test.grid.
                    // Include both sides of zero, even across a carry.
                    if (p.wrapping_add(test.cutoff + slack) & (test.grid - 1)) > 2 * test.cutoff + slack {
                        continue;
                    }
                    let precise = if j == 0 { word } else { refine(a, round, j) };
                    let hit = match test.interval(precise, uncertainty) {
                        Some((k, error, upper)) => test.kick(k, false, error, upper),
                        None => {
                            remaining = remaining.checked_sub(cost).ok_or(LIMIT)?;
                            test.direct(&w, round.r, &d, offset + j)?
                        }
                    };
                    if let Some(hit) = hit {
                        if hit.width == 0 {
                            // Every higher bit is a signed multiple of this turn.
                            bin.identities += (n - offset - j) * copies;
                            break 'blocks;
                        }
                        kicking = true;
                        bin.gradient = bin.gradient.max(hit.width);
                        bin.kicks += copies;
                        bin.exact += u64::from(hit.exact) * copies;
                        bin.charge += kick_charge(hit.width) * copies;
                        bin.deviation += hit.error * *copies as f64;
                        bin.upper += hit.upper * u128::from(*copies);
                        if !hit.exact && hit.error == 0.0 {
                            bin.underflow += copies;
                        }
                    }
                }
            }
            if kicking {
                bin.kicking_leaves += copies;
                bin.widest = bin.widest.max((n, *z));
                // q = ctrl AND p retains the board's 4n T. Only the two
                // arithmetic shells differ; credit once at the first hit.
                bin.saving += 8 * (2 * n - 2 - x.max(z)) * copies;
            }
        }
    }
    Ok(round_indices
        .into_iter()
        .map(|idx| unique_totals[idx].clone())
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn single(den: BigUint, rate: f64) -> Counts {
        let test = Test::new(5e-12, rate, 32).unwrap();
        let leaf = (1.into(), den, 3, 3, 7);
        let one = BigUint::from(1u32);
        accumulate(&[leaf], std::slice::from_ref(&one), &one, &test).unwrap().remove(0)
    }

    #[test]
    fn strict_rs_and_one_shell_per_leaf() {
        // 1/16 costs exactly 12 T: keep it on a tie, then kick 1/8, 1/4,
        // 1/2 and remove the two integral turns for each of seven leaves.
        let tie = single(16u32.into(), 12.0);
        assert_eq!((tie.identities, tie.kicks, tie.gradient), (14, 21, 3));
        assert_eq!((tie.charge, tie.saving, tie.upper), (84, 392, 0));
        let above = single(16u32.into(), 12.0f64.next_up());
        assert_eq!((above.kicks, above.gradient, above.saving), (28, 4, 392));
    }

    #[test]
    fn screen_2048_limbs_and_uncertainty_unchanged() {
        assert_eq!(limbs_for(2048), 32);
        assert_eq!(uncertainty(32), 65);
        assert_eq!(DEFAULT_LIMBS, 32);
    }

    fn run_bits(bits: u64) -> Result<Vec<Counts>> {
        let test = Test::new(5e-12, 120.0, 32).unwrap();
        let modulus = (BigUint::from(1u32) << (bits as usize - 1)) + 1u32;
        let r = (BigUint::from(1u32) << (bits as usize - 1)) + 1u32;
        assert_eq!(r.bits(), bits);
        accumulate(&[(1.into(), BigUint::from(16u32), 4, 4, 1)], &[r], &modulus, &test)
    }

    #[test]
    fn screen_accepts_16384_bit_multiplier() {
        for bits in [2049, 4096, 16384] {
            let res = run_bits(bits).expect("screened");
            // r == modulus: bits 0..3 kick (1/16..1/2), bits 4..7 are identities.
            assert_eq!((res[0].identities, res[0].kicks, res[0].exact), (4, 4, 4));
        }
    }

    #[test]
    fn screen_refuses_16385_bit_multiplier() {
        let test = Test::new(5e-12, 120.0, 32).unwrap();
        let r = (BigUint::from(1u32) << 16384usize) + 1u32;
        let modulus = (BigUint::from(1u32) << 16383usize) + 1u32;
        let leaf = (1.into(), BigUint::from(16u32), 4, 4, 1);
        let err = accumulate(&[leaf], &[r], &modulus, &test).err().expect("refused");
        assert_eq!(err.to_string(), LIMIT);
    }

    #[test]
    fn underflow_still_requires_error_allowance() {
        let tiny = single(BigUint::from(1u32) << 1200usize, 120.0);
        assert_eq!(tiny.deviation, 0.0);
        assert_eq!((tiny.kicks, tiny.underflow, tiny.upper), (42, 42, 42));
        assert_eq!((tiny.identities, tiny.exact, tiny.gradient), (0, 0, 1));
    }
}
