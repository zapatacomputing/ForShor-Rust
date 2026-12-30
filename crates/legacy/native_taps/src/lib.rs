//! Exact, unclassified CP turns of #102 AF at Steps 2 and 4. The J5 scratch
//! template peels squares; the HRS hybrid enters callChild on one rectangle.
#![forbid(unsafe_code)]

mod rows;

use forshor_schema::geometry::OrderFindingGeometry;
use legacy_shared::dims::board_modulus;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use rows::Band;
use serde_json::Value;
use std::collections::{btree_map::Entry, BTreeMap};


type Result<T> = std::result::Result<T, String>;
type Tap = (BigInt, BigUint, u64);
const MAX_CP: u64 = 20_000_000;

// A separate exponent lets an entire partner register share one odd fraction.
struct Angle {
    num: BigInt,
    den: BigUint,
    shift: i32,
}

impl Angle {
    fn new(mut num: BigInt, mut den: BigUint, mut shift: i32) -> Result<Self> {
        if den.is_zero() || num.bits() + den.bits() > forshor_schema::geometry::limits::MAX_AF_ANGLE_BITS {
            return Err("J5 singular or oversized tap coefficient".into());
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
        // Carry weights, signs, and most masked or partner weights are ±2^h.
        // Preserve the reduced odd fraction without a multiply and a new gcd.
        if let Some(h) = weight.trailing_zeros().filter(|h| h + 1 == weight.bits()) {
            let num = if weight.sign() == num_bigint::Sign::Minus {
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

struct Census {
    groups: BTreeMap<(BigInt, BigUint), BTreeMap<i32, u64>>,
    total: u64,
    distinct: usize,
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
            distinct: 0,
            bytes: 0,
            max_cp: MAX_CP.saturating_mul(scale),
            max_bytes: (1536u64 << 20).saturating_mul(scale),
        }
    }

    // All powers of two are kept exact, including whole turns and zero. Merge
    // equal angles by multiplicity only; no cancellation of physical taps.
    fn add(&mut self, angle: &Angle, shifts: impl Iterator<Item = (u32, u64)>) -> Result<()> {
        let key = (angle.num.clone(), angle.den.clone());
        let bins = self.groups.entry(key).or_default();
        for (bit, copies) in shifts {
            self.total += copies;
            if self.total > self.max_cp {
                return Err("J5 per-call CP limit".into());
            }
            let shift = if angle.num.is_zero() {
                0
            } else {
                angle.shift + bit as i32
            };
            match bins.entry(shift) {
                Entry::Occupied(mut slot) => *slot.get_mut() += copies,
                Entry::Vacant(slot) => {
                    // Conservative allocation estimate for both maps and the
                    // materialized Vec. Bound untrusted, high-entropy policies.
                    let bits =
                        angle.num.bits() + angle.den.bits() + u64::from(shift.unsigned_abs());
                    self.bytes += 320 + bits.div_ceil(8);
                    if self.bytes > self.max_bytes {
                        return Err("J5 distinct CP storage limit".into());
                    }
                    self.distinct += 1;
                    slot.insert(copies);
                }
            }
        }
        Ok(())
    }

    fn finish(self) -> impl Iterator<Item = Tap> {
        // Materialize one signed rational at a time. A large block often
        // has thousands of shifts of the same odd numerator/denominator.
        self.groups.into_iter().flat_map(|((num, den), bins)| {
            bins.into_iter().map(move |(shift, copies)| {
                let n = &num << shift.max(0) as u32;
                let d = &den << (-shift).max(0) as u32;
                (n, d, copies)
            })
        })
    }

    // AF.callChild: compensate only two unsigned operands; the two top/top
    // corrections cancel. Every child itself uses two's-complement signs.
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

        // Signed grid: anti-diagonals of the low rectangle, positive top/top
        // corner, and one negative edge for each top bit.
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
                // The remainder inherits the sum of offsets, even after a swap.
                angle.shift += short as i32;
            }
            (long, short) = (short, long % short);
        }
        Ok(())
    }
}

/// Signed turns (not reduced modulo one) for one forward uncontrolled macro.
/// Step 4's other invocation is its adjoint: negate each numerator. The caller
/// supplies the B1.5-validated request and corresponding E1 ledger part.
/// Refuses over 20M CPs/call, 1536 MiB estimated storage, or 16384 bits in
/// an intermediate fraction's numerator plus denominator (shift excluded).
pub fn taps(request: &Value, geo: &OrderFindingGeometry, part: &Value, step: u8) -> Result<Vec<Tap>> {
    Ok(stream(request, geo, part, step)?.collect())
}

pub fn stream(
    request: &Value,
    geo: &OrderFindingGeometry,
    part: &Value,
    step: u8,
) -> Result<impl Iterator<Item = Tap>> {
    let (z, count, scale) = match step {
        2 => (geo.data_carry_w, geo.x_w, geo.work_w + geo.data_carry_w),
        4 => (geo.scratch_w, 2 * geo.x_w, geo.scratch_w),
        _ => return Err("J5 CP step must be 2 or 4".into()),
    };
    if !supported(request)
        || part["site"] != "balanced_phase_product"
        || part["xw"] != geo.work_w + 1
        || part["zw"] != z + 1
        || part["count"] != count
    {
        return Err("expected J5 internal-borrow PP macro".into());
    }
    let rotations = part["rotations"].as_u64().ok_or("missing E1 rotations")?;
    let mut census = Census::with_width(u64::from(geo.n));
    if rotations > 3 * count * census.max_cp {
        return Err("J5 per-call CP limit".into());
    }
    let bands = bands(request)?;
    let n = BigInt::from(board_modulus(geo));
    census.strip(&bands, geo.work_w as u32, z as u32, Angle::new(n, BigUint::one(), -(scale as i32))?)?;
    if rotations != 3 * count * census.total {
        return Err("J5 CP count disagrees with E1".into());
    }
    Ok(census.finish())
}

fn bands(request: &Value) -> Result<Vec<Band>> {
    request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid J5 bands")?
        .iter()
        .map(Band::parse)
        .collect()
}

fn supported(request: &Value) -> bool {
    request["mode"] == "PhaseProduct"
        && request["overflow"] == "shave"
        && request.get("tree").is_none()
        && request.get("exact_widths").is_none_or(|v| v == true)
        && request.get("scratch_negation").is_none_or(|v| v == false)
        && request.get("sliced_add").is_none_or(|v| v == false)
}

/// One forward, uncontrolled Hybrid.AFProvider product on the odd board.
/// #102 Retained.step2Coefficient and HybridCensus.lean:407-409 are in pi
/// units. The two Step 4 adjoints negate the corresponding forward turns.
pub fn hybrid(
    request: &Value,
    geo: &OrderFindingGeometry,
    site: &str,
    rotations: u64,
) -> Result<impl Iterator<Item = Tap>> {
    if !supported(request) {
        return Err("expected hybrid internal-borrow PP bands".into());
    }
    let mut census = Census::with_width(u64::from(geo.n));
    if rotations > 3 * census.max_cp {
        return Err("hybrid per-call CP limit".into());
    }
    let n = BigInt::from(board_modulus(geo));
    let numerator = match site {
        "R2" => n,
        "P4a" => -n,
        "P4b" => -BigInt::one(),
        _ => return Err("unsupported hybrid CP site".into()),
    };
    let angle = Angle::new(numerator, BigUint::one(), -((geo.work_w + geo.data_carry_w) as i32))?;
    census.child(&bands(request)?, geo.work_w as u32, geo.data_carry_w as u32, false, &angle)?;
    if rotations != 3 * census.total {
        return Err("hybrid CP count disagrees with unsigned AF".into());
    }
    Ok(census.finish())
}
