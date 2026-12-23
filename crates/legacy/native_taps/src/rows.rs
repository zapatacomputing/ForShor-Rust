//! #102 AF/Rows.lean and AF/Node.lean, signed rectangles, internal borrow.
use super::{Angle, Census, Result};
use borrow_primitive::{residue, split, term};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde_json::Value;
use std::collections::BTreeMap;

pub(super) struct Band {
    pub threshold: u64,
    pub k: u32,
    points: Vec<(BigInt, BigInt)>,
}

impl Band {
    pub fn parse(band: &Value) -> Result<Self> {
        let threshold = band["threshold"].as_number().ok_or("J5 threshold")?;
        if !threshold.to_string().bytes().all(|v| v.is_ascii_digit()) {
            return Err("J5 natural threshold required".into());
        }
        let threshold = threshold.as_u64().unwrap_or(u64::MAX);
        let k = band["k"]
            .as_u64()
            .filter(|k| (2..=64).contains(k))
            .ok_or("J5 radix")? as u32;
        let raw = band["points"]
            .as_array()
            .filter(|p| p.len() == (2 * k - 1) as usize)
            .ok_or("J5 point arity")?;
        let mut points = Vec::new();
        for point in raw {
            let reciprocal = point[0].as_bool().ok_or("J5 point kind")?;
            let text = point[1].as_number().ok_or("J5 point integer")?.to_string();
            if text.len() > 310 {
                return Err("J5 oversized point".into());
            }
            let v = text.parse::<BigInt>().map_err(|_| "J5 invalid point")?;
            if v.bits() > 1024 {
                return Err("J5 oversized point".into());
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

    // Homogeneous Lagrange basis at (2^low, 1). (1, 0) is infinity;
    // negative reciprocal coordinates retain their signs in both rows.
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

    pub fn node(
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
            // The only signed limb comes last, hence the first unit is AF.dest?.
            let dst = row
                .iter()
                .position(|r| r.magnitude().is_one())
                .ok_or("J5 row unit")?;
            let signed_top = dst + 1 == row.len();
            let (cx, signed, _) = residue(left[dst], signed_top, single);
            let (cz, _, _) = residue(right[dst], signed_top, single);
            if !single {
                // x gets sigma once against the raw z row. Normalize that row
                // here; z against x residue and the child both get sigma^2.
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
                        let signed = j + 1 == row.len();
                        let positive = end - u32::from(signed);
                        if positive > 0 {
                            out.add(&tap.times(r)?, (0..positive).map(|bit| (bit, copies)))?;
                        }
                        if signed {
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

// One carry tap per active NAF digit and one static tap per distinct masked
// wire. Suffix starts let us accumulate overlapping masks in one pass.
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
            let (active, mask, _, _) = term(width, signed, md, h as u32);
            if active > 0 {
                borrowed -= &digit;
                *blocks.entry(&digit << active).or_default() += 1;
            }
            if mask > 0 {
                // Full signed consumption needs -2^width, twice the ordinary
                // signed top weight. Partial consumption already masks the top.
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
