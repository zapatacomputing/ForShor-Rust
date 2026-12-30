//! G1 borrow/src/lib.rs private Counts and Walk, adapted to signed roots and
//! variable templates. The shared row engine owns splitting, NAF and masks.
use super::{row::Band, Result};
use borrow_primitive::{compensation, taps};
use forshor_schema::PricedAdder;
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Default, Serialize)]
#[serde(rename_all = "UPPERCASE")]
pub struct Counts {
    tof: u64,
    /// Gidney adder ANDs (Toffoli-class, 4 T each).
    #[serde(skip_serializing_if = "is_zero")]
    and: u64,
    cnot: u64,
    cp: u64,
    ccp: u64,
    lin: u64,
    nl: u64,
    /// Signed-product leaves only: single-qubit Rz on the product register
    /// (one rotation each), their controlled form (two rotations each), and
    /// the largest clean workspace one leaf holds while it runs.
    #[serde(skip_serializing_if = "is_zero")]
    rz: u64,
    #[serde(skip_serializing_if = "is_zero")]
    crz: u64,
    #[serde(skip_serializing_if = "is_zero")]
    need: u64,
    /// Clean qubits the widest Gidney adder holds while it runs.
    #[serde(skip_serializing_if = "is_zero")]
    adder_need: u64,
}

fn is_zero(v: &u64) -> bool {
    *v == 0
}

impl Counts {
    pub fn include(&mut self, other: Self, copies: u32) -> Result<()> {
        let add = |a: u64, b: u64| {
            b.checked_mul(u64::from(copies))
                .and_then(|v| a.checked_add(v))
                .ok_or("J5 census overflow")
        };
        self.tof = add(self.tof, other.tof)?;
        self.and = add(self.and, other.and)?;
        self.cnot = add(self.cnot, other.cnot)?;
        self.cp = add(self.cp, other.cp)?;
        self.ccp = add(self.ccp, other.ccp)?;
        self.lin = add(self.lin, other.lin)?;
        self.nl = add(self.nl, other.nl)?;
        self.rz = add(self.rz, other.rz)?;
        self.crz = add(self.crz, other.crz)?;
        // Leaves run one at a time: workspace is a maximum, never a sum.
        if copies != 0 {
            self.need = self.need.max(other.need);
            self.adder_need = self.adder_need.max(other.adder_need);
        }
        Ok(())
    }

    fn phase(&mut self, (cp, lin): (u64, u64)) -> Result<()> {
        self.include(
            Self {
                cp,
                lin,
                ..Self::default()
            },
            1,
        )
    }

    // SHIPPED controls every phase tap (including compensation), never
    // arithmetic. The control contributes one linear term per grid leaf.
    pub fn control(mut self, controlled: bool) -> Result<Self> {
        if controlled {
            self.ccp = self.cp;
            self.cp = 0;
            // A controlled signed-product leaf computes its product
            // uncontrolled and controls only the final Rz layer.
            self.crz = self.crz.checked_add(self.rz).ok_or("J5 RZ overflow")?;
            self.rz = 0;
            self.lin = self.lin.checked_add(self.nl).ok_or("J5 LIN overflow")?;
        }
        Ok(self)
    }

    /// The clean workspace (qubits) the largest leaf holds; 0 for tap leaves.
    pub fn leaf_need(&self) -> u64 {
        self.need
    }

    /// Clean qubits beyond the operands at this call's peak: the largest leaf
    /// workspace or the widest Gidney adder, whichever is larger (they never
    /// run at the same time).
    pub fn workspace(&self) -> u64 {
        self.need.max(self.adder_need)
    }

    pub fn charge(self) -> Result<(u64, u64)> {
        let base = 4 * (u128::from(self.tof) + u128::from(self.and) + 2 * u128::from(self.ccp));
        let rotations = 3 * u128::from(self.cp)
            + 5 * u128::from(self.ccp)
            + u128::from(self.rz)
            + 2 * u128::from(self.crz);
        Ok((
            base.try_into().map_err(|_| "J5 base overflow")?,
            rotations.try_into().map_err(|_| "J5 rotations overflow")?,
        ))
    }
}

pub struct Walk {
    signed_leaf: bool,
    adder: PricedAdder,
    tap_merge: bool,
    bands: Vec<Band>,
    products: BTreeMap<(u32, u32), Counts>,
    transforms: BTreeMap<u32, Counts>,
}

impl Walk {
    pub fn new(bands: &[Value]) -> Result<Self> {
        Ok(Self {
            signed_leaf: false,
            adder: PricedAdder::Cuccaro,
            tap_merge: false,
            bands: bands.iter().map(Band::parse).collect::<Result<_>>()?,
            products: BTreeMap::new(),
            transforms: BTreeMap::new(),
        })
    }

    /// Replace every grid leaf's phase taps by the `signed_product` shell,
    /// priced by the one shell law (`tariffs::signed_shell`, oracle CIRCUITS.md
    /// (b)). The walk's leaf is the signed product of its operands, which is
    /// what the shell computes.
    pub fn with_signed_leaf(mut self) -> Self {
        self.signed_leaf = true;
        self
    }

    /// Price every shave term's adders as Gidney 2018 adders (`term_adders`):
    /// a + (a-1) ANDs and a clean carries live during the departure.
    pub fn with_adder(mut self, adder: PricedAdder) -> Self {
        self.adder = adder;
        self
    }

    /// Merge static phase taps across the rows of each band (`tap_merge` / `u4_merge`).
    pub fn with_tap_merge(mut self, tap_merge: bool) -> Self {
        self.tap_merge = tap_merge;
        self
    }

    pub fn tap_merge(&self) -> bool {
        self.tap_merge
    }

    fn child(&mut self, x: u32, z: u32, signed: bool) -> Result<Counts> {
        if x == 0 || z == 0 {
            return Ok(Counts::default());
        }
        let mut out = self.signed(x, z)?;
        if !signed {
            if x == z {
                out.phase(compensation(x, false))?;
            } else {
                out.phase(taps(1, z - 1))?;
                out.phase(taps(1, x - 1))?;
            }
        }
        Ok(out)
    }

    pub fn signed(&mut self, x: u32, z: u32) -> Result<Counts> {
        if let Some(&counts) = self.products.get(&(x, z)) {
            return Ok(counts);
        }
        let band = self
            .bands
            .iter()
            .find(|b| b.threshold <= u64::from(x.max(z)));
        let mut counts = Counts::default();
        // A non-fitting first match is a leaf, not a later band. Otherwise
        // both operands strictly shrink: the common low width is positive.
        if let Some(band) = band.filter(|b| b.k <= x.min(z)) {
            if self.tap_merge {
                let nb = band.merged_static_bits(x, z);
                let z64 = u64::from(z);
                let lin = if nb > 0 && z64 > 0 { nb + z64 } else { 0 };
                counts.phase((nb * z64, lin))?;
            }
            let rows: Vec<_> = band.rows(x, z, self.adder).collect();
            for (left, right) in rows {
                if left.signed != right.signed {
                    return Err("nonuniform AF row sign".into());
                }
                // Ordered departures: x sees all of z, z sees the x residue.
                // These charges survive even when the child vanishes.
                if self.tap_merge {
                    let nadd = u64::from(left.adders);
                    let z64 = u64::from(z);
                    let lin = if nadd > 0 && z64 > 0 { nadd } else { 0 };
                    counts.phase((nadd * z64, lin))?;
                } else {
                    counts.phase(taps(left.blocks(), z))?;
                }
                counts.phase(taps(right.blocks(), left.child))?;
                let arithmetic = Counts {
                    tof: left.tof + right.tof,
                    and: left.ands + right.ands,
                    cnot: left.cnot + right.cnot,
                    adder_need: u64::from(left.peak.max(right.peak)),
                    ..Counts::default()
                };
                counts.include(arithmetic, 1)?;
                counts.include(self.child(left.child, right.child, left.signed)?, 1)?;
            }
        } else if self.signed_leaf {
            let (tof, rz, need) = tariffs::signed_shell(x, z).ok_or("signed shell width")?;
            counts.tof = tof;
            counts.rz = rz;
            counts.need = need;
            counts.nl = 1;
        } else {
            counts.phase(taps(x, z))?;
            counts.nl = 1;
        }
        self.products.insert((x, z), counts);
        Ok(counts)
    }

    // At rho=1 each strip is a Euclidean quotient of unsigned squares.
    pub fn strip(&mut self, x: u32, z: u32) -> Result<Counts> {
        let (mut long, mut short) = (x.max(z), x.min(z));
        let mut out = Counts::default();
        while short != 0 {
            out.include(self.child(short, short, false)?, long / short)?;
            (long, short) = (short, long % short);
        }
        Ok(out)
    }

    pub fn qft(&mut self, bits: u32) -> Result<Counts> {
        if bits < 2 {
            return Ok(Counts::default());
        }
        if let Some(&counts) = self.transforms.get(&bits) {
            return Ok(counts);
        }
        let left = bits / 2;
        let right = bits - left;
        let mut out = self.signed(left + 1, right + 1)?;
        out.include(self.qft(left)?, 1)?;
        out.include(self.qft(right)?, 1)?;
        self.transforms.insert(bits, out);
        Ok(out)
    }
}

#[cfg(test)]
mod controlled_rotation_tests {
    use super::*;

    #[test]
    fn a_controlled_rotation_books_two_words_into_the_error_pool() {
        let plain = Counts { rz: 5, ..Counts::default() };
        assert_eq!(plain.charge().unwrap().1, 5);
        let controlled = plain.control(true).unwrap();
        assert_eq!((controlled.rz, controlled.crz), (0, 5));
        assert_eq!(controlled.charge().unwrap().1, 10);
    }
}
