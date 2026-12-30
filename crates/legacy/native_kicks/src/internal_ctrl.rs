//! Controlled internal-borrow (`shave`) CCP tap enumeration and exact screening
//! for Steps 1 and 5 on both J5 scratch and J5 hybrid.
//!
//! Each `CCPhase(theta)` gate in ForShor's `LowGate.CCPhase` expands to
//! 2 Toffoli (retained in `base_T`), 2 CNOT, 3 single-qubit rotations of
//! `±theta/4` and 2 single-qubit rotations of `±theta/2`. Every candidate
//! surviving the 128-bit sliding-window screen is adjudicated by exact
//! `BigUint` arithmetic (`nearest` + `method_rules::grid_factor`).

use legacy_shared::classify::{Counts, MAX_BITS};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::Value;
use std::collections::{btree_map::Entry, BTreeMap};
use std::sync::{Arc, Mutex};

use crate::Result;
use forshor_schema::geometry::{OrderFindingGeometry, MAX_N};

const MAX_CP: u64 = 20_000_000;
// Round numerators are sized by the run's width: 32 limbs (2048 bits) up to that
// width, otherwise ceil(bits / 64).
const DEFAULT_LIMBS: usize = 32;

fn limbs_for(bits: u64) -> usize {
    if bits <= 2048 {
        DEFAULT_LIMBS
    } else {
        (bits as usize).div_ceil(64)
    }
}
const GRID_SHIFT: u64 = 1u64 << MAX_BITS;
const GRID: u128 = 1u128 << 96;
const MASK: u128 = GRID - 1;
const SCALE: f64 = (1u128 << 127) as f64 * 2.0;
fn uncertainty(limbs: usize) -> u128 {
    2 * limbs as u128 + 1
}

fn split(width: u32, k: u32) -> (u32, u32) {
    if k < 2 || k > width {
        return (0, 0);
    }
    let low = width / k;
    (low, width - (k - 1) * low)
}

fn residue(width: u32, signed: bool, single: bool) -> (u32, bool, u32) {
    if single {
        (width, signed, 0)
    } else if width == 0 {
        (0, false, 0)
    } else {
        (width - 1, false, 1)
    }
}

fn term(src: u32, signed: bool, md: u32, shift: u32) -> (u32, u32) {
    let available = md.saturating_sub(shift);
    let a = available.min(src);
    if a == 0 {
        return (0, src);
    }
    let mask = if a == src && signed { 1 } else { src - a };
    (a, mask)
}

struct Angle {
    num: BigInt,
    den: BigUint,
    shift: i32,
}

impl Angle {
    fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigUint::one(),
            shift: 0,
        }
    }

    fn new(mut num: BigInt, mut den: BigUint, mut shift: i32) -> Result<Self> {
        if den.is_zero() || num.bits() + den.bits() > forshor_schema::geometry::limits::MAX_AF_ANGLE_BITS {
            return Err("internal tap expansion");
        }
        if num.is_zero() {
            return Ok(Self {
                num,
                den: BigUint::one(),
                shift: 0,
            });
        }
        let a = num.trailing_zeros().unwrap();
        let b = den.trailing_zeros().unwrap();
        num >>= a;
        den >>= b;
        shift += a as i32 - b as i32;
        if !den.is_one() {
            let mut gcd = den.clone();
            let mut rem = num.magnitude() % &gcd;
            while !rem.is_zero() {
                let next = &gcd % &rem;
                gcd = rem;
                rem = next;
            }
            if !gcd.is_one() {
                num /= BigInt::from(gcd.clone());
                den /= gcd;
            }
        }
        Ok(Self { num, den, shift })
    }

    fn times(&self, weight: &BigInt) -> Result<Self> {
        if let Some(h) = weight.trailing_zeros().filter(|h| h + 1 == weight.bits()) {
            let num = if weight.sign() == Sign::Minus {
                -&self.num
            } else {
                self.num.clone()
            };
            return Ok(Self {
                num,
                den: self.den.clone(),
                shift: self.shift + h as i32,
            });
        }
        Self::new(&self.num * weight, self.den.clone(), self.shift)
    }
}

struct Band {
    threshold: u64,
    k: u32,
    points: Vec<(BigInt, BigInt)>,
}

impl Band {
    fn parse(band: &Value) -> Result<Self> {
        let threshold = band["threshold"].as_number().ok_or("internal tap expansion")?;
        if !threshold.to_string().bytes().all(|v| v.is_ascii_digit()) {
            return Err("internal tap expansion");
        }
        let threshold = threshold.as_u64().unwrap_or(u64::MAX);
        let k = band["k"]
            .as_u64()
            .filter(|k| (2..=64).contains(k))
            .ok_or("internal tap expansion")? as u32;
        let raw = band["points"]
            .as_array()
            .filter(|p| p.len() == (2 * k - 1) as usize)
            .ok_or("internal tap expansion")?;
        let mut points = Vec::with_capacity(raw.len());
        for point in raw {
            let reciprocal = point[0].as_bool().ok_or("internal tap expansion")?;
            let text = point[1]
                .as_number()
                .ok_or("internal tap expansion")?
                .to_string();
            if text.len() > 310 {
                return Err("internal tap expansion");
            }
            let v = text
                .parse::<BigInt>()
                .map_err(|_| "internal tap expansion")?;
            if v.bits() > 1024 {
                return Err("internal tap expansion");
            }
            points.push(if reciprocal {
                (BigInt::one(), v)
            } else {
                (v, BigInt::one())
            });
        }
        Ok(Self {
            threshold,
            k,
            points,
        })
    }

    fn angle(&self, parent: &Angle, i: usize, low: u32) -> Result<Angle> {
        let (a, b) = &self.points[i];
        let mut num = parent.num.clone();
        let mut den = BigInt::from(parent.den.clone());
        for (j, (c, d)) in self.points.iter().enumerate() {
            if i != j {
                num *= (d << low) - c;
                den *= a * d - b * c;
            }
        }
        if den.is_negative() {
            num = -num;
        }
        Angle::new(num, den.into_parts().1, parent.shift)
    }

    fn node(
        &self,
        out: &mut Census,
        bands: &[Band],
        x: u32,
        z: u32,
        parent: &Angle,
    ) -> Result<()> {
        let (low, _) = split(x.min(z), self.k);
        let limbs = |width| {
            let mut widths = vec![low; self.k as usize];
            *widths.last_mut().unwrap() = width - (self.k - 1) * low;
            widths
        };
        let (left, right) = (limbs(x), limbs(z));
        for (i, (a, b)) in self.points.iter().enumerate() {
            let angle = self.angle(parent, i, low)?;
            let single = a.is_zero() || b.is_zero();
            let mut row: Vec<_> = (0..self.k)
                .map(|j| a.pow(j) * b.pow(self.k - 1 - j))
                .collect();
            let dst = row
                .iter()
                .position(|r| r.magnitude().is_one())
                .ok_or("internal tap expansion")?;
            let signed_top = dst + 1 == row.len();
            let (cx, signed, _) = residue(left[dst], signed_top, single);
            let (cz, _, _) = residue(right[dst], signed_top, single);
            if !single {
                if row[dst].is_negative() {
                    for r in &mut row {
                        *r = -&*r;
                    }
                }
                let blocks = departure(&row, &left, dst, cx);
                for (gamma, &copies) in &blocks {
                    let tap = angle.times(gamma)?;
                    for (j, r) in row.iter().enumerate() {
                        let end = right[j];
                        let signed_limb = j + 1 == row.len();
                        let positive = end - u32::from(signed_limb);
                        if positive > 0 {
                            out.add(&tap.times(r)?, (0..positive).map(|bit| (bit, copies)))?;
                        }
                        if signed_limb {
                            out.add(&tap.times(&-r)?, std::iter::once((end - 1, copies)))?;
                        }
                    }
                }
                if cx > 0 {
                    let z_blocks = if x == z {
                        blocks
                    } else {
                        departure(&row, &right, dst, cz)
                    };
                    for (gamma, copies) in z_blocks {
                        out.add(&angle.times(&gamma)?, (0..cx).map(|bit| (bit, copies)))?;
                    }
                }
            }
            out.child(bands, cx, cz, signed, &angle)?;
        }
        Ok(())
    }
}

fn departure(row: &[BigInt], widths: &[u32], dst: usize, md: u32) -> BTreeMap<BigInt, u64> {
    let mut blocks = BTreeMap::new();
    let mut borrowed = BigInt::one() << md;
    if dst + 1 == row.len() {
        borrowed = -borrowed;
    }
    for (j, value) in row.iter().enumerate() {
        if j == dst {
            continue;
        }
        let width = widths[j];
        let signed = j + 1 == row.len();
        let mut starts = BTreeMap::<u32, BigInt>::new();
        let mut carry = false;
        let mag = value.magnitude();
        for h in 0..=mag.bits() {
            if mag.bit(h) == carry {
                continue;
            }
            carry = mag.bit(h + 1);
            let negative = carry ^ value.is_negative();
            let digit = BigInt::from(if negative { -1 } else { 1 }) << h;
            let (active, mask) = term(width, signed, md, h as u32);
            if active > 0 {
                borrowed -= &digit;
                *blocks.entry(&digit << active).or_default() += 1;
            }
            if mask > 0 {
                let correction = signed && active == width;
                *starts.entry(width - mask).or_default() += digit << u32::from(correction);
            }
        }
        let mut coefficient = BigInt::zero();
        let first = starts.keys().next().copied().unwrap_or(width);
        for bit in first..width {
            if let Some(delta) = starts.get(&bit) {
                coefficient += delta;
            }
            let mut gamma = &coefficient << bit;
            if signed && bit + 1 == width {
                gamma = -gamma;
            }
            *blocks.entry(gamma).or_default() += 1;
        }
    }
    *blocks.entry(borrowed).or_default() += 1;
    blocks
}

struct Census {
    groups: BTreeMap<(BigUint, BigUint), BTreeMap<i32, u64>>,
    total: u64,
    bytes: u64,
    max_cp: u64,
    max_bytes: u64,
}

impl Default for Census {
    fn default() -> Self {
        Self::with_width(2048)
    }
}

impl Census {
    fn with_width(n_bits: u64) -> Self {
        let scale = n_bits.div_ceil(2048).max(1).pow(2);
        Self {
            groups: BTreeMap::new(),
            total: 0,
            bytes: 0,
            max_cp: MAX_CP.saturating_mul(scale),
            max_bytes: (1536u64 << 20).saturating_mul(scale),
        }
    }

    fn add(&mut self, angle: &Angle, shifts: impl Iterator<Item = (u32, u64)>) -> Result<()> {
        // Reflection preserves grid distance and reduced dyadic width.
        let key = (angle.num.magnitude().clone(), angle.den.clone());
        let bins = self.groups.entry(key).or_default();
        for (bit, copies) in shifts {
            self.total = self
                .total
                .checked_add(copies)
                .filter(|&n| n <= self.max_cp)
                .ok_or("internal tap expansion")?;
            let shift = if angle.num.is_zero() {
                0
            } else {
                angle.shift + bit as i32
            };
            match bins.entry(shift) {
                Entry::Occupied(mut slot) => *slot.get_mut() += copies,
                Entry::Vacant(slot) => {
                    let bits =
                        angle.num.bits() + angle.den.bits() + u64::from(shift.unsigned_abs());
                    self.bytes += 320 + bits.div_ceil(8);
                    if self.bytes > self.max_bytes {
                        return Err("internal tap expansion");
                    }
                    slot.insert(copies);
                }
            }
        }
        Ok(())
    }

    fn child(&mut self, bands: &[Band], x: u32, z: u32, signed: bool, angle: &Angle) -> Result<()> {
        if x == 0 || z == 0 {
            return Ok(());
        }
        if !signed {
            self.add(angle, (x..x + z - 1).map(|i| (i, 1)))?;
            self.add(angle, (z..x + z - 1).map(|i| (i, 1)))?;
        }
        let chosen = bands.iter().find(|b| b.threshold <= u64::from(x.max(z)));
        if let Some(band) = chosen.filter(|b| b.k <= x.min(z)) {
            return band.node(self, bands, x, z, angle);
        }
        let (a, b) = (x - 1, z - 1);
        if a.min(b) > 0 {
            let low = (0..a + b - 1).map(|i| {
                let pairs = (i + 1).min(a).min(b).min(a + b - 1 - i);
                (i, u64::from(pairs))
            });
            self.add(angle, low)?;
        }
        self.add(angle, [(a + b, 1)].into_iter())?;
        let negative = angle.times(&BigInt::from(-1))?;
        self.add(&negative, (a..a + b).chain(b..a + b).map(|i| (i, 1)))?;
        Ok(())
    }

    fn strip(&mut self, bands: &[Band], x: u32, z: u32, mut angle: Angle) -> Result<()> {
        let (mut long, mut short) = (x.max(z), x.min(z));
        while short != 0 {
            for _ in 0..long / short {
                self.child(bands, short, short, false, &angle)?;
                angle.shift += short as i32;
            }
            (long, short) = (short, long % short);
        }
        Ok(())
    }
}

struct Round {
    r: BigUint,
    digits: Vec<u64>,
    times: u64,
}

fn multipliers(a: &BigUint, n: &BigUint, step: u8, count: usize) -> Result<Vec<Round>> {
    if n.bits() > u64::from(MAX_N) {
        return Err("controlled_internal_scope");
    }
    let limbs = limbs_for(n.bits());
    let width_n = n.bits();
    let c0 = match step {
        1 => a % n,
        5 => a.modinv(n).ok_or("controlled_internal_scope")?,
        _ => return Err("controlled_internal_scope"),
    };
    if width_n != 2048 && count >= 256 {
        let mut exp_counts = Vec::<(u64, u64)>::new();
        let mut index_by_exp = std::collections::HashMap::<u64, usize>::new();
        let mut exp = 1u64 % width_n;
        for e in 0..count {
            if e != 0 {
                exp = (exp * 2) % width_n;
            }
            if let Some(&idx) = index_by_exp.get(&exp) {
                exp_counts[idx].1 += 1;
            } else {
                index_by_exp.insert(exp, exp_counts.len());
                exp_counts.push((exp, 1));
            }
        }
        let mut out: Vec<Round> = Vec::with_capacity(exp_counts.len());
        let mut index_by_r = std::collections::HashMap::<BigUint, usize>::new();
        for (exp, times) in exp_counts {
            let c = c0.modpow(&BigUint::from(exp), n);
            let r = if step == 1 {
                if c.is_zero() {
                    BigUint::zero()
                } else {
                    &c - 1u32
                }
            } else if c.is_one() {
                BigUint::zero()
            } else {
                n + 1u32 - &c
            };
            if let Some(&idx) = index_by_r.get(&r) {
                out[idx].times += times;
                continue;
            }
            let mut digits = vec![0u64; limbs];
            for (dst, val) in digits.iter_mut().zip(r.iter_u64_digits()) {
                *dst = val;
            }
            index_by_r.insert(r.clone(), out.len());
            out.push(Round { r, digits, times });
        }
        return Ok(out);
    }
    let mut c = c0;
    let mut out = Vec::with_capacity(count);
    for e in 0..count {
        if e != 0 {
            c = (&c * &c) % n;
        }
        let r = if step == 1 {
            if c.is_zero() {
                BigUint::zero()
            } else {
                &c - 1u32
            }
        } else if c.is_one() {
            BigUint::zero()
        } else {
            n + 1u32 - &c
        };
        let mut digits = vec![0u64; limbs];
        for (dst, val) in digits.iter_mut().zip(r.iter_u64_digits()) {
            *dst = val;
        }
        out.push(Round {
            r,
            digits,
            times: 1,
        });
    }
    Ok(out)
}

fn window(a: &[u64], round: &Round) -> u128 {
    let mut sum = 0u128;
    for (i, &digit) in round.digits.iter().enumerate() {
        let high = a[i];
        let mid = a[i + 1];
        let low = a[i + 2];
        let r = u128::from(digit);
        let upper = u128::from(high.wrapping_mul(digit)) << 64;
        let lower = (r * u128::from(low)) >> 64;
        sum = sum
            .wrapping_add(upper | lower)
            .wrapping_add(r * u128::from(mid));
    }
    sum
}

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
    let exponent = 1075 - shift;
    Ok(f64::from_bits((exponent << 52) + (q - (1u64 << 52))))
}

struct Chunk {
    w: BigUint,
    d: BigUint,
    prefix: Vec<u64>,
    blocks: Vec<(usize, Vec<(u64, u64)>)>,
    total_rots: u64,
}

fn build_chunks_slice(
    groups: &[((BigUint, BigUint), BTreeMap<i32, u64>)],
    modulus: &BigUint,
) -> Vec<Chunk> {
    let mut chunks = Vec::new();
    let limbs = limbs_for(modulus.bits());
    for ((num, den), raw_bins) in groups {
        let mut phase_bins = BTreeMap::<i32, u64>::new();
        for (&shift, &copies) in raw_bins {
            *phase_bins.entry(shift - 2).or_default() += 3 * copies;
            *phase_bins.entry(shift - 1).or_default() += 2 * copies;
        }
        if num.is_zero() {
            let total_rots: u64 = phase_bins.values().sum();
            chunks.push(Chunk {
                w: BigUint::zero(),
                d: BigUint::one(),
                prefix: Vec::new(),
                blocks: Vec::new(),
                total_rots,
            });
            continue;
        }
        let entries: Vec<(i32, u64)> = phase_bins.into_iter().collect();
        let mut pos = 0;
        while pos < entries.len() {
            let s0 = entries[pos].0;
            let mut end = pos + 1;
            while end < entries.len() && (entries[end].0 - s0) < 4096 {
                end += 1;
            }
            let span = (entries[end - 1].0 - s0 + 1) as usize;
            let d_base = den * modulus;
            let (w, d) = if s0 < 0 {
                let d = d_base << ((-s0) as usize);
                let w = num % &d;
                (w, d)
            } else {
                let w = (num << (s0 as usize)) % &d_base;
                (w, d_base)
            };
            let total_rots: u64 = entries[pos..end].iter().map(|&(_, m)| m).sum();
            if w.is_zero() {
                chunks.push(Chunk {
                    w,
                    d,
                    prefix: Vec::new(),
                    blocks: Vec::new(),
                    total_rots,
                });
                pos = end;
                continue;
            }
            let nblocks = span.div_ceil(64);
            let words = limbs + 2 + nblocks;
            let mut prefix = ((&w << (64 * words)) / &d).to_u64_digits();
            prefix.resize(words, 0);
            prefix.reverse();
            let mut by_block: BTreeMap<usize, Vec<(u64, u64)>> = BTreeMap::new();
            for &(s, mult) in &entries[pos..end] {
                let off = (s - s0) as usize;
                by_block
                    .entry(off / 64)
                    .or_default()
                    .push(((off % 64) as u64, mult));
            }
            chunks.push(Chunk {
                w,
                d,
                prefix,
                blocks: by_block.into_iter().collect(),
                total_rots,
            });
            pos = end;
        }
    }
    chunks
}

fn build_chunks(
    groups: BTreeMap<(BigUint, BigUint), BTreeMap<i32, u64>>,
    modulus: &BigUint,
) -> Vec<Chunk> {
    let vec_groups: Vec<_> = groups.into_iter().collect();
    if vec_groups.len() < 256 {
        return build_chunks_slice(&vec_groups, modulus);
    }
    let workers = 8usize;
    std::thread::scope(|scope| {
        let mut slices = vec_groups.chunks(vec_groups.len().div_ceil(workers));
        let first = slices.next().unwrap_or(&[]);
        let mut handles = Vec::new();
        for slice in slices {
            handles.push(scope.spawn(move || build_chunks_slice(slice, modulus)));
        }
        let mut out = build_chunks_slice(first, modulus);
        for h in handles {
            if let Ok(part) = h.join() {
                out.extend(part);
            }
        }
        out
    })
}

#[derive(Clone, Copy)]
struct ScreenParams {
    lhs: u128,
    rhs: u128,
    cutoff: u128,
    rate: f64,
}

fn screen_rounds(
    chunks: &[Chunk],
    rounds: &[Round],
    params: ScreenParams,
) -> Result<[Counts; 33]> {
    let mut hist = [Counts::default(); 33];
    let uncertainty = uncertainty(rounds.first().map_or(DEFAULT_LIMBS, |r| r.digits.len()));
    let total_round_mult: u64 = rounds.iter().map(|r| r.times).sum();
    for chunk in chunks {
        if chunk.w.is_zero() {
            let n = chunk.total_rots * total_round_mult;
            hist[0].identities += n;
            hist[0].exact_identities += n;
            continue;
        }
        let d_shift = &chunk.d << MAX_BITS;
        for round in rounds {
            if round.r.is_zero() {
                let n = chunk.total_rots * round.times;
                hist[0].identities += n;
                hist[0].exact_identities += n;
                continue;
            }
            for (block, offsets) in &chunk.blocks {
                let a = &chunk.prefix[*block..];
                let word = window(a, round);
                let base_bit = (*block as u64) * 64;
                for &(j, mult) in offsets {
                    let p = word << j;
                    let slack = uncertainty << j;
                    let two_band = params.cutoff.saturating_mul(2).saturating_add(slack);
                    if two_band < GRID
                        && (p.wrapping_add(params.cutoff + slack) & MASK) > two_band
                    {
                        continue;
                    }
                    // Exact BigUint adjudication matching classify::internal.
                    let bit = base_bit + j;
                    let a_exact = ((&chunk.w * &round.r) << bit) % &chunk.d;
                    let (width, dist) = nearest(&a_exact, &chunk.d)?;
                    let cost = method_rules::kick_charge(width);
                    if (cost as f64) >= params.rate || &dist * params.lhs > &chunk.d * params.rhs {
                        continue;
                    }
                    let eff_mult = mult * round.times;
                    let bin = &mut hist[width as usize];
                    if width == 0 {
                        bin.identities += eff_mult;
                        if dist.is_zero() {
                            bin.exact_identities += eff_mult;
                        }
                    } else {
                        bin.kicks += eff_mult;
                        if dist.is_zero() {
                            bin.exact += eff_mult;
                        }
                        bin.charge += cost * eff_mult;
                    }
                    if !dist.is_zero() {
                        let step_dev = (44.0 / 7.0) * fraction(&dist, &d_shift)? * (mult as f64);
                        for _ in 0..round.times {
                            bin.deviation += step_dev;
                        }
                    }
                }
            }
        }
    }
    Ok(hist)
}

#[derive(Clone)]
pub struct InternalControlledBins {
    pub counts: [Counts; 33],
    pub ccp_per_call: u64,
}

static CACHE: Mutex<Vec<(Vec<u8>, Arc<InternalControlledBins>)>> = Mutex::new(Vec::new());

fn screen_with_instance(
    request: &Value,
    x: u32,
    z: u32,
    step: u8,
    strip: bool,
    modulus: &BigUint,
    base: &BigUint,
    num_rounds: usize,
    expected_rotations: u64,
    budget_rotations: u64,
    rate: f64,
) -> Result<InternalControlledBins> {
    if request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
        || !matches!(step, 1 | 5)
    {
        return Err("controlled_internal_scope");
    }
    let bands: Vec<Band> = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("internal tap expansion")?
        .iter()
        .map(Band::parse)
        .collect::<Result<_>>()?;
    let mut census = Census::with_width(modulus.bits());
    if strip {
        census.strip(&bands, x, z, Angle::one())?;
    } else {
        census.child(&bands, x, z, false, &Angle::one())?;
    }
    let ccp_per_call = census.total;
    if 5u64
        .checked_mul(ccp_per_call)
        .and_then(|v| v.checked_mul(num_rounds as u64))
        != Some(expected_rotations)
    {
        return Err("controlled binding");
    }
    let (lhs, rhs) = method_rules::grid_factor(budget_rotations, GRID_SHIFT).ok_or("grid scale")?;
    if lhs <= rhs * 2 {
        return Err("nonunique tap grid");
    }
    let cutoff = ((7.0 / (17600.0 * budget_rotations as f64)) * SCALE).ceil() as u128 + 4;
    let params = ScreenParams {
        lhs,
        rhs,
        cutoff,
        rate,
    };
    let sites_per_call = expected_rotations / (num_rounds as u64).max(1);
    let cap = census_budget::census_cap(
        sites_per_call,
        num_rounds as u64,
        u64::from(x.max(z)),
    )
    .unwrap_or(u128::MAX);
    let mut budget = census_budget::Budget::new(cap);
    let rounds = multipliers(base, modulus, step, num_rounds)?;
    let chunks = build_chunks(census.groups, modulus);
    budget
        .charge(num_rounds as u128)
        .and_then(|()| budget.charge_product(chunks.len() as u64, rounds.len() as u64))
        .map_err(|()| "census_budget_exceeded")?;
    let workers = if rounds.len() >= 12 && chunks.len() >= 4 {
        3
    } else {
        1
    };
    let counts = if workers == 1 {
        screen_rounds(&chunks, &rounds, params)?
    } else {
        std::thread::scope(|scope| -> Result<[Counts; 33]> {
            let mut slice_iter = rounds.chunks(rounds.len().div_ceil(workers));
            let first = slice_iter.next().unwrap();
            let mut handles = Vec::new();
            for chunk in slice_iter {
                handles.push(
                    std::thread::Builder::new()
                        .spawn_scoped(scope, || screen_rounds(&chunks, chunk, params))
                        .map_err(|_| "component_worker_error")?,
                );
            }
            let mut total = screen_rounds(&chunks, first, params)?;
            for handle in handles {
                let part = handle.join().map_err(|_| "component_worker_error")??;
                for (dst, src) in total.iter_mut().zip(part.iter()) {
                    dst.add(src, 1)?;
                }
            }
            Ok(total)
        })?
    } else if chunks.len() >= 16 {
        let workers = 8usize;
        std::thread::scope(|scope| -> Result<[Counts; 33]> {
            let mut slice_iter = chunks.chunks(chunks.len().div_ceil(workers));
            let first = slice_iter.next().unwrap();
            let mut handles = Vec::new();
            for chunk in slice_iter {
                handles.push(
                    std::thread::Builder::new()
                        .spawn_scoped(scope, || screen_rounds(chunk, &rounds, params))
                        .map_err(|_| "component_worker_error")?,
                );
            }
            let mut total = screen_rounds(first, &rounds, params)?;
            for handle in handles {
                let part = handle.join().map_err(|_| "component_worker_error")??;
                for (dst, src) in total.iter_mut().zip(part.iter()) {
                    dst.add(src, 1)?;
                }
            }
            Ok(total)
        })?
    } else {
        screen_rounds(&chunks, &rounds, params)?
    };
    Ok(InternalControlledBins {
        counts,
        ccp_per_call,
    })
}

/// Screen a controlled internal-borrow (`shave`) Step 1 or Step 5 product across
/// all of the board's rounds, returning `(Counts, ccp_per_call, per_bit_counts)` for
/// `0..=cap`. Used by both `native_kicks` and `native_j5hybrid`.
pub fn screen_internal_controlled(
    request: &Value,
    geo: &OrderFindingGeometry,
    x: u32,
    z: u32,
    step: u8,
    strip: bool,
    cap: u32,
    expected_rotations: u64,
    budget_rotations: u64,
    rate: f64,
) -> Result<(Counts, u64, BTreeMap<String, u64>)> {
    if !(4..=MAX_BITS).contains(&cap) {
        return Err("invalid cap");
    }
    let key = serde_json::to_vec(&(
        request,
        geo.n,
        x,
        z,
        step,
        strip,
        expected_rotations,
        budget_rotations,
        rate.to_bits(),
    ))
    .map_err(|_| "cache input")?;
    let cached = CACHE
        .lock()
        .map_err(|_| "cache lock")?
        .iter()
        .find(|(k, _)| *k == key)
        .map(|(_, v)| Arc::clone(v));
    let bins = if let Some(hit) = cached {
        hit
    } else {
        let modulus = native_grow::modulus(geo);
        let base = native_rounds::base(geo);
        let computed = Arc::new(screen_with_instance(
            request,
            x,
            z,
            step,
            strip,
            &modulus,
            &base,
            geo.x_w as usize,
            expected_rotations,
            budget_rotations,
            rate,
        )?);
        if key.len() <= 256 * 1024 {
            let mut cache = CACHE.lock().map_err(|_| "cache lock")?;
            if cache.len() >= 8 {
                cache.remove(0);
            }
            cache.push((key, Arc::clone(&computed)));
        }
        computed
    };
    let mut sum = Counts::default();
    let mut by_bits = BTreeMap::new();
    for b in 0..=cap {
        let mut bin = bins.counts[b as usize];
        bin.gradient = b;
        if bin.removed() > 0 {
            by_bits.insert(b.to_string(), bin.removed());
        }
        sum.add(&bin, 1)?;
    }
    Ok((sum, bins.ccp_per_call, by_bits))
}

#[cfg(test)]
pub(crate) fn screen_small_for_test(
    request: &Value,
    x: u32,
    z: u32,
    step: u8,
    strip: bool,
    modulus: &BigUint,
    base: &BigUint,
    num_rounds: usize,
    expected_rotations: u64,
    budget_rotations: u64,
    rate: f64,
) -> Result<InternalControlledBins> {
    screen_with_instance(
        request,
        x,
        z,
        step,
        strip,
        modulus,
        base,
        num_rounds,
        expected_rotations,
        budget_rotations,
        rate,
    )
}

#[cfg(test)]
pub(crate) fn brute_force_oracle_for_test(
    request: &Value,
    x: u32,
    z: u32,
    step: u8,
    strip: bool,
    modulus: &BigUint,
    base: &BigUint,
    num_rounds: usize,
    budget_rotations: u64,
    rate: f64,
) -> Result<[Counts; 33]> {
    let bands: Vec<Band> = request["bands"]
        .as_array()
        .unwrap()
        .iter()
        .map(Band::parse)
        .collect::<Result<_>>()?;
    let mut census = Census::default();
    if strip {
        census.strip(&bands, x, z, Angle::one())?;
    } else {
        census.child(&bands, x, z, false, &Angle::one())?;
    }
    let rounds = multipliers(base, modulus, step, num_rounds)?;
    let (lhs, rhs) = method_rules::grid_factor(budget_rotations, GRID_SHIFT).unwrap();
    let mut hist = [Counts::default(); 33];
    for ((num, den), raw_bins) in census.groups {
        for (shift, copies) in raw_bins {
            for (extra_shift, mult_factor) in [(-2i32, 3u64), (-1i32, 2u64)] {
                let s = shift + extra_shift;
                let mult = copies * mult_factor;
                for round in &rounds {
                    let (n_top, d_top) = if s < 0 {
                        (&num * &round.r, (&den * modulus) << ((-s) as usize))
                    } else {
                        ((&num * &round.r) << (s as usize), &den * modulus)
                    };
                    let a = n_top % &d_top;
                    let (width, dist) = nearest(&a, &d_top)?;
                    let cost = method_rules::kick_charge(width);
                    if (cost as f64) >= rate || &dist * lhs > &d_top * rhs {
                        continue;
                    }
                    let bin = &mut hist[width as usize];
                    if width == 0 {
                        bin.identities += mult;
                        if dist.is_zero() {
                            bin.exact_identities += mult;
                        }
                    } else {
                        bin.kicks += mult;
                        if dist.is_zero() {
                            bin.exact += mult;
                        }
                        bin.charge += cost * mult;
                    }
                    if !dist.is_zero() {
                        bin.deviation += (44.0 / 7.0)
                            * fraction(&dist, &(&d_top << MAX_BITS))?
                            * (mult as f64);
                    }
                }
            }
        }
    }
    Ok(hist)
}
