//! Adapted from 11B.5 borrow/src/row.rs. Signed twiddles can have unequal
//! operands: use a common low width but keep each register's own top limb.
use borrow_primitive::{residue, split, term, term_adders};
use forshor_schema::PricedAdder;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde_json::Value;
use std::collections::BTreeSet;

pub struct Band {
    pub threshold: u64,
    pub k: u32,
    points: Vec<Point>,
}

struct Point {
    reciprocal: bool,
    magnitude: BigUint,
}

impl Band {
    pub fn parse(band: &Value) -> Result<Self, String> {
        let threshold = &band["threshold"];
        if !threshold.is_number() || !threshold.to_string().bytes().all(|b| b.is_ascii_digit()) {
            return Err("natural threshold required".into());
        }
        // Preserve thresholds above 2048: scratch QFT reaches 2200 and
        // the largest strip square reaches 2347. Only u64 overflow saturates.
        let threshold = threshold.as_u64().unwrap_or(u64::MAX);
        let k = band["k"]
            .as_u64()
            .filter(|k| (2..=64).contains(k))
            .ok_or("bad k")? as u32;
        let raw = band["points"].as_array().ok_or("points required")?;
        let arity = 2 * k - 1;
        if raw.len() != arity as usize {
            return Err("wrong point arity".into());
        }
        let mut points = Vec::with_capacity(raw.len());
        for point in raw {
            let reciprocal = point[0].as_bool().ok_or("point kind required")?;
            let number = point[1]
                .as_number()
                .ok_or("point integer required")?
                .to_string();
            if number.len() > 310 {
                return Err("oversized point".into());
            }
            let magnitude = number
                .parse::<BigInt>()
                .map_err(|_| "invalid point")?
                .into_parts()
                .1;
            if magnitude.bits() > 1024 {
                return Err("oversized point".into());
            }
            points.push(Point {
                reciprocal,
                magnitude,
            });
        }
        Ok(Self {
            threshold,
            k,
            points,
        })
    }

    pub fn rows(&self, x: u32, z: u32, adder: PricedAdder) -> impl Iterator<Item = (Side, Side)> + '_ {
        let (low, _) = split(x.min(z), self.k);
        let prefix = (self.k - 1) * low;
        self.points.iter().map(move |point| {
            let left = point.side(self.k, low, x - prefix, adder);
            let right = if x == z {
                left
            } else {
                point.side(self.k, low, z - prefix, adder)
            };
            (left, right)
        })
    }

    /// Count distinct static phase-tap bits across all multi-limb rows of this band
    /// on the `x` side (`tap_merge` / U-4 merging).
    pub fn merged_static_bits(&self, x: u32, z: u32) -> u64 {
        let ku = self.k as usize;
        let (low, _) = split(x.min(z), self.k);
        let top = x - (self.k - 1) * low;
        let mut xl = vec![low; ku];
        xl[ku - 1] = top;
        let mut fx = vec![false; ku];
        fx[ku - 1] = true;
        let mut stat: BTreeSet<(usize, u32)> = BTreeSet::new();
        for point in &self.points {
            if point.magnitude.is_zero() {
                continue;
            }
            let dest_top = point.reciprocal && !point.magnitude.is_one();
            let d = if dest_top { ku - 1 } else { 0 };
            let wd = xl[d];
            let md = wd.saturating_sub(1);
            if wd > 0 {
                stat.insert((d, wd - 1));
            }
            let mut value = BigUint::one();
            for exponent in 1..self.k {
                value *= &point.magnitude;
                let j = if dest_top {
                    (self.k - 1 - exponent) as usize
                } else {
                    exponent as usize
                };
                let width = xl[j];
                let signed = fx[j];
                let mut m = value.clone();
                let mut h = 0u32;
                while !m.is_zero() {
                    if m.bit(0) {
                        let (active, suffix, _, _) = term(width, signed, md, h);
                        if active < width {
                            for bit in active..width {
                                stat.insert((j, bit));
                            }
                        } else if suffix > 0 && width > 0 {
                            stat.insert((j, width - 1));
                        }
                        if m.bit(1) {
                            m += 1u32;
                        } else {
                            m -= 1u32;
                        }
                    }
                    m >>= 1usize;
                    h += 1;
                }
            }
        }
        stat.len() as u64
    }
}

#[derive(Clone, Copy, Default)]
pub struct Side {
    pub child: u32,
    pub signed: bool,
    borrowed: u32,
    masked: u32,
    pub adders: u32,
    pub tof: u64,
    pub ands: u64,
    /// Clean qubits the widest adder of this side holds while it runs.
    pub peak: u32,
    pub cnot: u64,
}

impl Point {
    fn side(&self, k: u32, low: u32, top: u32, adder: PricedAdder) -> Side {
        // Integer rows have a unit at 0; reciprocals at k-1. For ±1 every
        // entry is a unit, so the first unsigned candidate is always 0.
        let dest_top = self.reciprocal && !self.magnitude.is_one();
        let dest = if dest_top { top } else { low };
        let single = self.magnitude.is_zero();
        let (child, signed_child, borrowed) = residue(dest, dest_top, single);
        let mut side = Side {
            child,
            signed: signed_child,
            borrowed,
            ..Side::default()
        };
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
            side.source(&value, width, source_top, adder);
        }
        side
    }
}

impl Side {
    pub fn blocks(&self) -> u32 {
        self.borrowed + self.masked + self.adders
    }

    fn source(&mut self, value: &BigUint, width: u32, signed: bool, adder: PricedAdder) {
        // NAF of positive v: for an odd low digit choose -1 if the next
        // bit is set, else +1. For an even digit the carry is unchanged.
        // Any digit at shift >= md masks the whole limb, without an adder.
        // Suffixes on the same limb are nested, so union size is their max.
        let mut mask = if value.bits() > u64::from(self.child) {
            width
        } else {
            0
        };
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
        // Per-side bounds: <= 7*2347 digits with active bits, <=2347
        // distinct static bits, and < 2^32 CNOT per side. Totals use checked u64.
        self.masked += mask;
    }
}
