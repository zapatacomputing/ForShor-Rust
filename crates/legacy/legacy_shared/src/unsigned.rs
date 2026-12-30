//! Shared J5 shave-band walk and unsigned AF rectangle coster.
//! Eliminates `include!("../../native_j5hybrid/src/unsigned.rs")` (`S2-ADV-13`).
pub use crate::borrow_row::Band;
use borrow_primitive::{compensation, taps};
use forshor_schema::geometry::OrderFindingGeometry;
use serde_json::Value;
use std::collections::BTreeMap;

pub type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy, Default)]
pub struct Counts {
    pub tof: u64,
    pub cnot: u64,
    pub cp: u64,
    pub ccp: u64,
    pub lin: u64,
    pub leaves: u64,
}

impl Counts {
    pub fn include(&mut self, other: Self, copies: u32) -> Result<()> {
        let add = |a: u64, b: u64| {
            b.checked_mul(u64::from(copies))
                .and_then(|v| a.checked_add(v))
                .ok_or("shave census overflow")
        };
        self.tof = add(self.tof, other.tof)?;
        self.cnot = add(self.cnot, other.cnot)?;
        self.cp = add(self.cp, other.cp)?;
        self.ccp = add(self.ccp, other.ccp)?;
        self.lin = add(self.lin, other.lin)?;
        self.leaves = add(self.leaves, other.leaves)?;
        Ok(())
    }

    pub fn tap(&mut self, blocks: u32, partners: u32) -> Result<()> {
        let (cp, lin) = taps(blocks, partners);
        self.include(
            Self {
                cp,
                lin,
                ..Self::default()
            },
            1,
        )
    }

    pub fn controlled(self) -> Result<Self> {
        Ok(Self {
            ccp: self.cp,
            cp: 0,
            lin: self
                .lin
                .checked_add(self.leaves)
                .ok_or("shave LIN overflow")?,
            ..self
        })
    }

    pub fn charge(&self) -> Result<(u64, u64)> {
        let base = 4 * (u128::from(self.tof) + 2 * u128::from(self.ccp));
        let rotations = 3 * u128::from(self.cp) + 5 * u128::from(self.ccp);
        Ok((
            base.try_into().map_err(|_| "shave base overflow")?,
            rotations
                .try_into()
                .map_err(|_| "shave rotations overflow")?,
        ))
    }
}

pub struct Walk {
    pub bands: Vec<Band>,
    pub signed: BTreeMap<(u32, u32), Counts>,
    pub transforms: BTreeMap<u32, Counts>,
}

impl Walk {
    pub fn new(bands: Vec<Band>) -> Self {
        Self {
            bands,
            signed: BTreeMap::new(),
            transforms: BTreeMap::new(),
        }
    }

    pub fn child(&mut self, x: u32, z: u32, signed: bool) -> Result<Counts> {
        if x == 0 || z == 0 {
            return Ok(Counts::default());
        }
        let mut out = self.product(x, z)?;
        if !signed {
            if x == z {
                let (cp, lin) = compensation(x, false);
                out.include(
                    Counts {
                        cp,
                        lin,
                        ..Counts::default()
                    },
                    1,
                )?;
            } else {
                out.tap(1, z - 1)?;
                out.tap(1, x - 1)?;
            }
        }
        Ok(out)
    }

    pub fn product(&mut self, x: u32, z: u32) -> Result<Counts> {
        if let Some(&counts) = self.signed.get(&(x, z)) {
            return Ok(counts);
        }
        let band = self
            .bands
            .iter()
            .find(|b| b.threshold <= u64::from(x.max(z)));
        let mut counts = Counts::default();
        if let Some(band) = band.filter(|b| b.k <= x.min(z)) {
            let rows: Vec<_> = band.rows(x, z).collect();
            for (left, right) in rows {
                if left.signed != right.signed {
                    return Err("nonuniform shave row sign".into());
                }
                counts.tap(left.blocks(), z)?;
                counts.tap(right.blocks(), left.child)?;
                let mut point = self.child(left.child, right.child, left.signed)?;
                point.include(
                    Counts {
                        tof: left.tof + right.tof,
                        cnot: left.cnot + right.cnot,
                        ..Counts::default()
                    },
                    1,
                )?;
                counts.include(point, 1)?;
            }
        } else {
            counts.tap(x, z)?;
            counts.leaves = 1;
        }
        self.signed.insert((x, z), counts);
        Ok(counts)
    }

    pub fn strip(&mut self, x: u32, z: u32) -> Result<Counts> {
        let (mut long, mut short) = (x.max(z), x.min(z));
        let mut out = Counts::default();
        while short != 0 {
            out.include(self.child(short, short, false)?, long / short)?;
            (long, short) = (short, long % short);
        }
        Ok(out)
    }

    pub fn qft(&mut self, width: u32) -> Result<Counts> {
        if width < 2 {
            return Ok(Counts::default());
        }
        if let Some(&counts) = self.transforms.get(&width) {
            return Ok(counts);
        }
        let left = width / 2;
        let right = width - left;
        let mut out = self.product(left + 1, right + 1)?;
        out.include(self.qft(left)?, 1)?;
        out.include(self.qft(right)?, 1)?;
        self.transforms.insert(width, out);
        Ok(out)
    }
}

/// For an already verified J5 request, cost unextended, unsigned AF rectangles
/// without the J5 strip decomposition. The third input is external control;
/// outputs are `(base_T, rotations)`.
pub fn unsigned(
    request: &Value,
    geo: &OrderFindingGeometry,
    calls: &[(u32, u32, bool)],
) -> Result<Vec<(u64, u64)>> {
    if request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
    {
        return Err("unsigned AF requires shave bands".into());
    }
    let bands = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid band count")?
        .iter()
        .map(Band::parse)
        .collect::<Result<Vec<_>>>()?;
    let mut walk = Walk::new(bands);
    calls
        .iter()
        .map(|&(x, z, controlled)| {
            if x.min(z) == 0 || u64::from(x.max(z)) > geo.work_w {
                return Err("unsigned hybrid rectangle out of range".into());
            }
            let counts = walk.child(x, z, false)?;
            if controlled {
                counts.controlled()?.charge()
            } else {
                counts.charge()
            }
        })
        .collect()
}
