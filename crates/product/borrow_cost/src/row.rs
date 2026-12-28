//! Square and cube specialization of internal-borrow plan, split, norm, and side accounting.
use forshor_schema::AdderChoice;
use borrow_primitive::{residue, split, term, term_adders};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde_json::Value;

pub struct Band {
    pub threshold: u64,
    pub k: u32,
    pub points: Vec<Point>,
}

pub struct Point {
    reciprocal: bool,
    magnitude: BigUint,
}

impl Band {
    pub fn parse(band: &Value, triple: bool) -> Result<Self, String> {
        let threshold = &band["threshold"];
        if !threshold.is_number() || !threshold.to_string().bytes().all(|b| b.is_ascii_digit()) {
            return Err("natural threshold required".into());
        }
        // All calls have width <= 2048, including explicit overrides.
        let threshold = threshold.as_u64().unwrap_or(u64::MAX);
        let k = band["k"].as_u64().filter(|k| (2..=64).contains(k)).ok_or("bad k")? as u32;
        let raw = band["points"].as_array().ok_or("points required")?;
        let arity = if triple { 3*k - 2 } else { 2*k - 1 };
        if raw.len() != arity as usize {
            return Err("wrong point arity".into());
        }
        let mut points = Vec::with_capacity(raw.len());
        for point in raw {
            let reciprocal = point[0].as_bool().ok_or("point kind required")?;
            let number = point[1].as_number().ok_or("point integer required")?.to_string();
            if number.len() > 310 {
                return Err("oversized point".into());
            }
            let magnitude = number.parse::<BigInt>().map_err(|_| "invalid point")?.into_parts().1;
            if magnitude.bits() > 1024 {
                return Err("oversized point".into());
            }
            points.push(Point { reciprocal, magnitude });
        }
        Ok(Self { threshold, k, points })
    }

    pub fn rows(&self, width: u32, signed: bool, adder: AdderChoice) -> Vec<Side> {
        let (low, top) = split(width, self.k);
        self.points.iter().map(|p| p.side(self.k, low, top, signed, adder)).collect()
    }
}

pub fn slice_policy() -> [Band; 3] {
    // shave_provider.PTP_SLICE_POLICY, in point order; signs do not change NAF support.
    fn band(threshold: u64, k: u32, points: &[(bool, i32)]) -> Band {
        let points = points.iter().map(|&(reciprocal, value)| Point {
            reciprocal,
            magnitude: BigUint::from(value.unsigned_abs()),
        }).collect();
        Band { threshold, k, points }
    }
    let zero = (false, 0);
    let inf = (true, 0);
    let one = (false, 1);
    let minus = (false, -1);
    let half = (true, 2);
    [
        band(1025, 4, &[zero, inf, one, minus, (false, 2), half, (true, -2)]),
        band(74, 3, &[zero, inf, one, minus, half]),
        band(44, 2, &[zero, inf, one]),
    ]
}

#[derive(Default)]
pub struct Side {
    pub child: u32,
    pub signed: bool,
    pub borrowed: u32,
    pub masked: u32,
    pub adders: u32,
    pub tof: u64,
    pub ands: u64,
    /// Clean qubits the widest adder of this side holds while it runs.
    pub peak: u32,
    pub cnot: u64,
}

impl Point {
    fn side(&self, k: u32, low: u32, top: u32, signed: bool, adder: AdderChoice) -> Side {
        // Integer rows have a unit at 0; reciprocals at k-1. For ±1 every
        // entry is a unit, so the first unsigned candidate is always 0.
        let dest_top = self.reciprocal && !self.magnitude.is_one();
        let dest = if dest_top { top } else { low };
        let single = self.magnitude.is_zero();
        let (child, signed_child, borrowed) = residue(dest, dest_top && signed, single);
        let mut side = Side { child, signed: signed_child, borrowed, ..Side::default() };
        if single {
            return side;
        }
        // Generate powers in order moving away from the destination. Classical
        // sign normalization flips digit signs only, never shifts or masks.
        let mut value = BigUint::one();
        for exponent in 1..k {
            value *= &self.magnitude;
            let source_top = !dest_top && exponent == k - 1;
            let width = if source_top { top } else { low };
            side.source(&value, width, signed && source_top, adder);
        }
        side
    }
}

impl Side {
    pub fn blocks(&self) -> u32 {
        self.borrowed + self.masked + self.adders
    }

    fn source(&mut self, value: &BigUint, width: u32, signed: bool, adder: AdderChoice) {
        // NAF of positive v: for an odd low digit choose -1 if the next
        // bit is set, else +1. For an even digit the carry is unchanged.
        // Any digit at shift >= md masks the whole limb, without an adder.
        // Suffixes on the same limb are nested, so union size is their max.
        let mut mask = if value.bits() > u64::from(self.child) { width } else { 0 };
        let mut carry = false;
        let last = value.bits().min(u64::from(self.child)) as u32;
        for shift in 0..=last {
            if value.bit(u64::from(shift)) != carry {
                carry = value.bit(u64::from(shift) + 1);
                let (active, suffix, _, cnot) = term(width, signed, self.child, shift);
                let (tof, ands, peak) = term_adders(active, adder.is_gidney());
                mask = mask.max(suffix);
                self.adders += u32::from(active != 0);
                self.tof += tof;
                self.ands += ands;
                self.peak = self.peak.max(peak);
                self.cnot += cnot;
            }
        }
        // Per-side bounds: <= 63*2048 digits with active bits, <=2048
        // distinct static bits, and < 2^32 CNOT per side. Totals use BigUint.
        self.masked += mask;
    }
}
