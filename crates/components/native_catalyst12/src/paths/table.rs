//! 11E census exact-width interpreter. B1.5 verifies point rows and restoration.
use super::{charge, Result};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Zero};
use serde::Deserialize;
use serde_json::Number;
use std::collections::BTreeSet;
use census_budget::Budget;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Band {
    threshold: Number,
    k: usize,
    points: Vec<(bool, Number)>,
    ops: Vec<Vec<usize>>,
}

// As in 11B5 native/src/table.rs, independent unsigned low limbs only need
// the positive and negative coefficient sums. The high limb is signed.
#[derive(Ord, PartialOrd, PartialEq, Eq)]
struct Envelope {
    positive: BigUint,
    negative: BigUint,
    top: BigInt,
}

impl Envelope {
    fn new(row: &[BigInt]) -> Self {
        let (top, lower) = row.split_last().unwrap();
        let mut positive = BigUint::zero();
        let mut negative = BigUint::zero();
        for c in lower {
            if c.sign() == Sign::Minus {
                negative += c.magnitude();
            } else {
                positive += c.magnitude();
            }
        }
        Self {
            positive,
            negative,
            top: top.clone(),
        }
    }

    fn width(&self, lower_max: &BigUint, top_width: u64) -> u64 {
        let c = self.top.magnitude();
        let extent = c << (top_width - 1);
        let mut high = &self.positive * lower_max + &extent;
        let mut low = &self.negative * lower_max + extent;
        if self.top.sign() == Sign::Minus {
            low -= c;
        } else {
            high -= c;
        }
        // A signed w-bit register covers [-2^(w-1), 2^(w-1)-1].
        if !low.is_zero() {
            low -= 1u32;
        }
        1 + low.bits().max(high.bits())
    }
}

pub struct Table {
    pub threshold: u64,
    pub k: u64,
    pub nodes: Vec<(BigInt, BigInt)>,
    states: BTreeSet<Envelope>,
    points: Vec<Envelope>,
}

impl Table {
    fn compile(band: Band, budget: &mut Budget) -> Result<Self> {
        let k = band.k;
        if !(2..=64).contains(&k) || band.points.len() != 2 * k - 1 {
            return Err("unsupported PP radix or checkpoint count".into());
        }
        // A B1 natural exceeding u64 is unreachable at every template width.
        // Do not use the single-product checker's 2048 threshold compression:
        // these calls can reach 4399.
        let threshold = match band.threshold.as_u64() {
            Some(n) => n,
            None if band
                .threshold
                .to_string()
                .bytes()
                .all(|b| b.is_ascii_digit()) =>
            {
                u64::MAX
            }
            _ => return Err("expected natural threshold".into()),
        };
        let mut rows: Vec<Vec<BigInt>> = (0..k)
            .map(|i| (0..k).map(|j| BigInt::from(u8::from(i == j))).collect())
            .collect();
        let mut states: BTreeSet<_> = rows.iter().map(|r| Envelope::new(r)).collect();
        let mut points = Vec::new();
        let mut nodes = Vec::with_capacity(band.points.len());
        for (reciprocal, value) in band.points {
            let text = value.to_string();
            if text.len() > 310 {
                return Err("point size limit".into());
            }
            let v = text.parse::<BigInt>().map_err(|_| "noninteger point")?;
            if v.bits() > 1024 {
                return Err("point size limit".into());
            }
            // Homogeneous coordinates; (1,0) is the point at infinity.
            nodes.push(if reciprocal {
                (BigInt::one(), v)
            } else {
                (v, BigInt::one())
            });
        }
        for op in band.ops {
            charge(budget, 1)?;
            let dst = *op.get(1).filter(|&&i| i < k).ok_or("bad register")?;
            match op.as_slice() {
                [0, _, shift] if (*shift as u64) <= forshor_schema::geometry::limits::MAX_SHIFT => {
                    for c in &mut rows[dst] {
                        *c <<= *shift;
                    }
                }
                [1, _, shift] if (*shift as u64) <= forshor_schema::geometry::limits::MAX_SHIFT => {
                    for c in &mut rows[dst] {
                        let reduced = &*c >> *shift;
                        if &reduced << *shift != *c {
                            return Err("inexact shift".into());
                        }
                        *c = reduced;
                    }
                }
                [2, _] => {
                    for c in &mut rows[dst] {
                        *c = -&*c;
                    }
                }
                [3, _, src, sign, shift] if *src < k && *sign <= 1 && (*shift as u64) <= forshor_schema::geometry::limits::MAX_SHIFT => {
                    for j in 0..k {
                        let term = &rows[*src][j] << *shift;
                        if *sign == 1 {
                            rows[dst][j] -= term;
                        } else {
                            rows[dst][j] += term;
                        }
                    }
                }
                [4, _] => {
                    points.push(Envelope::new(&rows[dst]));
                    continue;
                }
                _ => return Err("unsupported PP operation or shift".into()),
            }
            if rows[dst].iter().any(|v| v.bits() > 2 * forshor_schema::geometry::limits::MAX_SHIFT) {
                return Err("coefficient exceeds 8192 bits".into());
            }
            states.insert(Envelope::new(&rows[dst]));
        }
        if points.len() != nodes.len() {
            return Err("checkpoint mismatch".into());
        }
        Ok(Self {
            threshold,
            k: k as u64,
            nodes,
            states,
            points,
        })
    }

    pub fn widths(&self, x: u64, z: u64) -> (u64, Vec<u64>) {
        // Exact width rule: both boxes use the same limb. The larger
        // high limb contains the smaller box, hence suffices for both maxima.
        let limb = x.min(z) / self.k;
        let top = x.max(z) - (self.k - 1) * limb;
        let lower_max = (BigUint::one() << limb) - 1u32;
        let demand = |r: &Envelope| r.width(&lower_max, top);
        let common = self.states.iter().map(demand).fold(top + 1, u64::max);
        let children = if common < x.max(z) {
            self.points.iter().map(demand).collect()
        } else {
            Vec::new()
        };
        (common, children)
    }
}

pub fn compile(bands: Vec<Band>, budget: &mut Budget) -> Result<Vec<Table>> {
    if bands.is_empty()
        || bands.len() > 4096
        || bands.iter().map(|b| b.ops.len()).sum::<usize>() > 262_144
    {
        return Err("census band or operation limit".into());
    }
    bands
        .into_iter()
        .map(|band| Table::compile(band, budget))
        .collect()
}
