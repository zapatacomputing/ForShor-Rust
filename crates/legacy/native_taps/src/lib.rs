//! Exact, unclassified CP turns of #102 AF at Steps 2 and 4. The J5 scratch
//! template peels squares; the HRS hybrid enters callChild on one rectangle.
#![forbid(unsafe_code)]

mod rows;

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use rows::Band;
use serde_json::Value;
use std::collections::{btree_map::Entry, BTreeMap};

// #397 2ed81b01:evaluation/export_v2/data/board_instance.json, instance.N
const MODULUS: &str = concat!(
    "9d07bee21f9556cc2f65685c896c833c653dd8ac68daaab5853b54bf62e92cfb",
    "22f65a2a989b5427d7af795a40cba79e4539567cc010e3505e0b0c8ebbc967ea",
    "e5e507739c1b22467f8525138aa97cd11273714b1bcd311a4df3c63d6eb0e5f7",
    "f775d2541d70f52c55beda6d11057c8d75116b5ad29503b9270e159039430dff",
    "546cf9f6fa33e4698b4b7ef9313cdfec29caae7a8d165eb03bdda329ea985a9c",
    "47ca4b8eb03e7b7c3d68799ec6f98f7651f8d501c9327208e95229cd0863604a",
    "4ce866c4d447fb9b5f3beb5bea23c781e37b48c27b2db088106d178b65c5be69",
    "ead57085a37e0d4c6dc89279211de5b98ee2c9eee8a09a82c74e6093c9a2f51b"
);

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
        if den.is_zero() || num.bits() + den.bits() > 16384 {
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

#[derive(Default)]
struct Census {
    groups: BTreeMap<(BigInt, BigUint), BTreeMap<i32, u64>>,
    total: u64,
    distinct: usize,
    bytes: u64,
}

impl Census {
    // All powers of two are kept exact, including whole turns and zero. Merge
    // equal angles by multiplicity only; no cancellation of physical taps.
    fn add(&mut self, angle: &Angle, shifts: impl Iterator<Item = (u32, u64)>) -> Result<()> {
        let key = (angle.num.clone(), angle.den.clone());
        let bins = self.groups.entry(key).or_default();
        for (bit, copies) in shifts {
            self.total += copies;
            if self.total > MAX_CP {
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
                    if self.bytes > 1536 << 20 {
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
pub fn taps(request: &Value, part: &Value, step: u8) -> Result<Vec<Tap>> {
    Ok(stream(request, part, step)?.collect())
}

pub fn stream(request: &Value, part: &Value, step: u8) -> Result<impl Iterator<Item = Tap>> {
    let (z, count, scale) = match step {
        2 => (2049u32, 4095u64, 2347 + 2049),
        4 => (4398, 8190, 4398),
        _ => return Err("J5 CP step must be 2 or 4".into()),
    };
    if !supported(request)
        || part["site"] != "balanced_phase_product"
        || part["xw"] != 2348
        || part["zw"] != z + 1
        || part["count"] != count
    {
        return Err("expected J5 internal-borrow PP macro".into());
    }
    let rotations = part["rotations"].as_u64().ok_or("missing E1 rotations")?;
    if rotations > 3 * count * MAX_CP {
        return Err("J5 per-call CP limit".into());
    }
    let bands = bands(request)?;
    let n = BigInt::parse_bytes(MODULUS.as_bytes(), 16).unwrap();
    let mut census = Census::default();
    census.strip(&bands, 2347, z, Angle::new(n, BigUint::one(), -scale)?)?;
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
pub fn hybrid(request: &Value, site: &str, rotations: u64) -> Result<impl Iterator<Item = Tap>> {
    if !supported(request) {
        return Err("expected hybrid internal-borrow PP bands".into());
    }
    if rotations > 3 * MAX_CP {
        return Err("hybrid per-call CP limit".into());
    }
    let n = BigInt::parse_bytes(MODULUS.as_bytes(), 16).unwrap();
    let numerator = match site {
        "R2" => n,
        "P4a" => -n,
        "P4b" => -BigInt::one(),
        _ => return Err("unsupported hybrid CP site".into()),
    };
    let angle = Angle::new(numerator, BigUint::one(), -(2347 + 2049))?;
    let mut census = Census::default();
    census.child(&bands(request)?, 2347, 2049, false, &angle)?;
    if rotations != 3 * census.total {
        return Err("hybrid CP count disagrees with unsigned AF".into());
    }
    Ok(census.finish())
}
