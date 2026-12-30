//! Controlled grow selective kicks. The histogram counts all round occurrences.
#![forbid(unsafe_code)]

#[cfg(test)]
mod tests;

use forshor_schema::geometry::{OrderFindingGeometry, MAX_N};
use num_bigint::{BigInt, BigUint};
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value};
use std::f64::consts::PI;

type Path = (BigInt, BigUint, u64, u64, u64);
type Result<T> = std::result::Result<T, String>;
// Round numerators are sized by the run's width: 32 limbs (2048 bits) up to that
// width, otherwise ceil(bits / 64), never more than MAX_LIMBS.
const DEFAULT_LIMBS: usize = 32;
const MAX_LIMBS: usize = (MAX_N as usize).div_ceil(64);

fn limbs_for(bits: u64) -> usize {
    if bits <= 2048 {
        DEFAULT_LIMBS
    } else {
        (bits as usize).div_ceil(64)
    }
}
const GRID: u128 = 1u128 << 96; // 2^-32, in units of 2^-128 turns
const MASK: u128 = GRID - 1;
const SCALE: f64 = (1u128 << 127) as f64 * 2.0;
const LIMIT: &str = "controlled kick work limit";

struct Round<'a> {
    r: &'a BigUint,
    digits: Vec<u64>,
    times: u64,
}

// B = 2^64. At bit offset h, a holds the reversed limbs of
// A = floor((w/D) * 2^h * B^34), starting at limb 33. For each r_i,
// only the middle three products affect floor(r*A/B^32) mod B^2,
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
}

struct Test {
    eps: f64,
    rate: f64,
    dmax: u128,
    cutoff: u128,
}

impl Test {
    #[cfg(test)]
    fn new(rotations: u64, rate: f64) -> Result<Self> {
        Self::new_with_scale(rotations, rate, 1)
    }

    fn new_with_scale(rotations: u64, rate: f64, scale: u64) -> Result<Self> {
        let max_rot = (((1u64 << 53) / 400).saturating_mul(scale)).min(u64::MAX / 12_800);
        if rotations == 0 || rotations > max_rot || !rate.is_finite() || rate < 0.0 {
            return Err("invalid controlled rotation price".into());
        }
        let eps = 0.005 / rotations as f64;
        let dmax = ((eps / 2.0).asin() / PI * (1u128 << 80) as f64) as u128;
        if 2 * (dmax + 1) >= 1u128 << 48 {
            return Err("ambiguous controlled grid".into());
        }
        // 2 sin(pi d) >= 4d for 0 <= d <= 1/2. Loose rejection only.
        let cutoff = (eps * 0.25 * SCALE) as u128;
        Ok(Self {
            eps,
            rate,
            dmax,
            cutoff,
        })
    }

    // All coarser grids are subsets of the unique 32-bit hit. A nonzero
    // turn near a whole turn still costs a width-one kick, not an identity.
    fn kick(&self, k: u64, exact: bool, error: f64) -> Option<Hit> {
        let width = 32u32.saturating_sub(k.trailing_zeros()).max(1);
        (error <= self.eps && (method_rules::kick_charge(width) as f64) < self.rate).then_some(
            Hit {
                width,
                exact,
                error,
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
            }));
        }
        let scaled = &a << 32usize;
        let mut k = (&scaled / d).to_u64().ok_or("controlled grid quotient")?;
        let mut dist = scaled - d * k;
        if (&dist << 1usize) > *d {
            k += 1;
            dist = d - dist;
        }
        // The downward 80-bit test is only for dyadics. An unreduced a/d
        // is dyadic exactly when its denominator's odd part divides a.
        if (&dist << 48usize) > d * self.dmax && (&a % (d >> d.trailing_zeros().unwrap())).is_zero()
        {
            return Ok(None);
        }
        let error = 2.0 * (PI * fraction(&dist, &(d << 32usize))?).sin();
        Ok(self.kick(k, dist.is_zero(), error))
    }

    // None requests direct arithmetic. The whole interval must be in
    // one open grid cell, have the same nearest point, and round to the same
    // binary64 distance. Otherwise even a one-unit error could change a hit.
    fn interval(&self, p: u128, uncertainty: u128) -> Option<(u64, f64)> {
        let low = p & MASK;
        let high = low + uncertainty;
        let (k, near, far) = if low > 0 && high < GRID / 2 {
            (p >> 96, low, high)
        } else if low > GRID / 2 && high < GRID {
            ((p >> 96) + 1, GRID - high, GRID - low)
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
        Some((k as u64, error))
    }
}

#[derive(Clone, Copy, Default)]
struct Bin {
    identities: u64,
    kicks: u64,
    exact: u64,
    charge: u64,
    saving: u64,
    kicking_leaves: u64,
    widest: (u64, u64),
    deviation: f64,
}

impl Bin {
    fn add(&mut self, b: Self) {
        self.identities += b.identities;
        self.kicks += b.kicks;
        self.exact += b.exact;
        self.charge += b.charge;
        self.saving += b.saving;
        self.kicking_leaves += b.kicking_leaves;
        self.widest = self.widest.max(b.widest);
        self.deviation += b.deviation;
    }
}

type Histogram = [Bin; 33];

fn accumulate(
    paths: &[Path],
    rounds: &[Round],
    modulus: &BigUint,
    test: &Test,
) -> Result<Histogram> {
    let mut bins = [Bin::default(); 33];
    let limbs = rounds.first().map_or(DEFAULT_LIMBS, |r| r.digits.len());
    let uncertainty = uncertainty(limbs);
    let scale = (limbs.div_ceil(DEFAULT_LIMBS) as u64).max(1).pow(3);
    let mut remaining = 4_000_000u64.saturating_mul(scale);
    let use_barrett = paths.len() >= 512 && modulus.bits() > 2048;
    let k_limbs = limbs + 2;
    let barrett_words = limbs + 3;
    let barrett_inv = if use_barrett {
        Some((BigUint::from(1u32) << (64 * (barrett_words + k_limbs))) / modulus)
    } else {
        None
    };
    for (num, den, x, z, copies) in paths {
        let n = x + z;
        let d = den * modulus;
        // Negation (including the signed MSB) preserves all price decisions.
        // Reduce only against the combined modulus, never against den alone.
        let w = num.magnitude() % &d;
        let blocks = n.div_ceil(64) as usize;
        let words = limbs + 2 + blocks;
        let mut prefix = if let Some(inv) = barrett_inv.as_ref().filter(|_| den == &BigUint::from(1u32) && words == barrett_words) {
            let prod: BigUint = &w * inv;
            let mut plimbs = prod.to_u64_digits();
            let guard = plimbs.get(k_limbs - 1).copied().unwrap_or(0);
            if guard == u64::MAX {
                ((&w << (64 * words)) / &d).to_u64_digits()
            } else if plimbs.len() > k_limbs {
                plimbs.split_off(k_limbs)
            } else {
                Vec::new()
            }
        } else {
            ((&w << (64 * words)) / &d).to_u64_digits()
        };
        prefix.resize(words, 0);
        prefix.reverse();
        let cost = d.bits().div_ceil(2304).pow(2);
        for round in rounds {
            let mult = copies * round.times;
            if w.is_zero() || round.r.is_zero() {
                bins[0].identities += n * mult;
                continue;
            }
            let mut first = 33;
            'blocks: for block in 0..blocks {
                let offset = block as u64 * 64;
                // Most significant limb first: one more block of 2^64
                // scaling discards the leading limb modulo the window.
                let a = &prefix[block..];
                let word = window(a, round);
                for j in 0..64.min(n - offset) {
                    let p = word << j;
                    let slack = uncertainty << j;
                    // The true residue is in [p,p+slack] modulo GRID.
                    // Include both sides of zero, even across a carry.
                    if (p.wrapping_add(test.cutoff + slack) & MASK) > 2 * test.cutoff + slack {
                        continue;
                    }
                    let precise = if j == 0 { word } else { refine(a, round, j) };
                    let hit = match test.interval(precise, uncertainty) {
                        Some((k, error)) => test.kick(k, false, error),
                        None => {
                            remaining = remaining.checked_sub(cost).ok_or(LIMIT)?;
                            test.direct(&w, round.r, &d, offset + j)?
                        }
                    };
                    if let Some(hit) = hit {
                        let bin = &mut bins[hit.width as usize];
                        if hit.width == 0 {
                            // Every higher bit is a signed multiple of this turn.
                            bin.identities += (n - offset - j) * mult;
                            break 'blocks;
                        }
                        first = first.min(hit.width);
                        bin.kicks += mult;
                        bin.exact += u64::from(hit.exact) * mult;
                        bin.charge += method_rules::kick_charge(hit.width) * mult;
                        for _ in 0..round.times {
                            bin.deviation += hit.error * *copies as f64;
                        }
                    }
                }
            }
            if first <= 32 {
                let bin = &mut bins[first as usize];
                bin.kicking_leaves += mult;
                bin.widest = bin.widest.max((n, *z));
                // q = ctrl AND p retains the board's 4n T. Only the two
                // arithmetic shells differ; credit once at the first hit.
                bin.saving += 8 * (2 * n - 2 - x.max(z)) * mult;
            }
        }
    }
    Ok(bins)
}

fn cumulative(bins: Histogram, sites: u64, leaves: u64) -> Value {
    let mut total = Bin::default();
    let mut gradient = 0;
    let mut out = json!({});
    for (width, bin) in bins.into_iter().enumerate() {
        total.add(bin);
        gradient = method_rules::merge_gradient(gradient, width as u32, bin.kicks);
        if width >= 4 {
            out[width.to_string()] = json!({
                "sites":sites, "leaves":leaves, "identities":total.identities,
                "kicks":total.kicks, "exact":total.exact, "charge":total.charge,
                "saving":total.saving, "kicking_leaves":total.kicking_leaves,
                "gradient":gradient, "widest":total.widest, "deviation":total.deviation
            });
        }
    }
    out
}

/// `rotations` and `rate` belong to the original full-run readout. `part`
/// is its E1 step 1 or 5 component. Do not multiply these totals by calls.
pub fn bins(
    request: &Value,
    geo: &OrderFindingGeometry,
    part: &Value,
    step: u8,
    rotations: u64,
    rate: f64,
) -> Result<Value> {
    let scale = u64::from(geo.n).div_ceil(2048).max(1).pow(3);
    let test = Test::new_with_scale(rotations, rate, scale)?;
    let sites = part["rotations"]
        .as_u64()
        .filter(|&s| s <= rotations)
        .ok_or("controlled sites")?;
    let (paths, factors) = native_rounds::factors(request, geo, part, step)?;
    let modulus = native_grow::modulus(geo);
    if factors.len() as u64 != geo.x_w || paths.is_empty() {
        return Err("controlled factors".into());
    }
    let max_bits = factors.iter().map(|(r, _)| r.bits()).max().unwrap_or(0);
    let limbs = limbs_for(max_bits);
    let mut rounds: Vec<Round> = Vec::with_capacity(factors.len());
    let mut index_by_r = std::collections::HashMap::<&BigUint, usize>::new();
    for (r, den) in &factors {
        if den != &modulus || r.bits() > u64::from(MAX_N) {
            return Err("controlled modulus".into());
        }
        let mag = r.magnitude();
        if let Some(&idx) = index_by_r.get(mag) {
            rounds[idx].times += 1;
            continue;
        }
        let mut digits = vec![0u64; limbs];
        for (digit, value) in digits.iter_mut().zip(mag.iter_u64_digits()) {
            *digit = value;
        }
        index_by_r.insert(mag, rounds.len());
        rounds.push(Round {
            r: mag,
            digits,
            times: 1,
        });
    }
    // factors() checks sum(n * copies) * x_w == sites; even 124 T
    // per site fits u64 under Test::new's original rotation bound.
    let mut leaves = 0;
    let work_scale = u64::from(geo.n).div_ceil(2048).max(1).pow(3);
    let mut work = 128_000_000u64.saturating_mul(work_scale);
    for (num, den, x, z, m) in &paths {
        if num.bits().max(den.bits()) > 32_768u64.max(2 * geo.scratch_w)
            || den.is_zero()
            || *x == 0
            || *z == 0
            || x + z > 2 * (geo.work_w + 1)
        {
            return Err(LIMIT.into());
        }
        leaves += m * geo.x_w;
        work = work.checked_sub((x + z).div_ceil(64) * geo.x_w).ok_or(LIMIT)?;
    }
    let result = if rounds.len() < 64 && paths.len() >= 48 {
        let workers = 8usize;
        std::thread::scope(|scope| -> Result<Histogram> {
            let mut chunks = paths.chunks(paths.len().div_ceil(workers));
            let first = chunks.next().unwrap();
            let mut handles = Vec::new();
            for chunk in chunks {
                handles.push(
                    std::thread::Builder::new()
                        .spawn_scoped(scope, || accumulate(chunk, &rounds, &modulus, &test))
                        .map_err(|_| "controlled worker start")?,
                );
            }
            let mut total = accumulate(first, &rounds, &modulus, &test)?;
            for handle in handles {
                for (bin, other) in total
                    .iter_mut()
                    .zip(handle.join().map_err(|_| "controlled worker")??)
                {
                    bin.add(other);
                }
            }
            Ok(total)
        })?
    } else {
        let workers = if paths.len() >= 48 { 3 } else { 1 };
        std::thread::scope(|scope| -> Result<Histogram> {
            let mut chunks = rounds.chunks(rounds.len().div_ceil(workers));
            let first = chunks.next().unwrap();
            let mut handles = Vec::new();
            for chunk in chunks {
                handles.push(
                    std::thread::Builder::new()
                        .spawn_scoped(scope, || accumulate(&paths, chunk, &modulus, &test))
                        .map_err(|_| "controlled worker start")?,
                );
            }
            let mut total = accumulate(&paths, first, &modulus, &test)?;
            for handle in handles {
                for (bin, other) in total
                    .iter_mut()
                    .zip(handle.join().map_err(|_| "controlled worker")??)
                {
                    bin.add(other);
                }
            }
            Ok(total)
        })?
    };
    Ok(cumulative(result, sites, leaves))
}
