//! The #397 product leaf, table arithmetic, and two distinct workspace recurrences.
use crate::census_table::{Result, Table};
use sha2::{Digest, Sha256};
use std::collections::HashMap;

#[derive(Clone, Copy, Default)]
pub struct Cost {
    pub base: u64,
    pub rotations: u64,
}

impl Cost {
    pub fn add(&mut self, other: Cost, count: u64) -> Result<()> {
        self.base = accumulate(self.base, other.base, count)?;
        self.rotations = accumulate(self.rotations, other.rotations, count)?;
        Ok(())
    }

    pub fn controlled(mut self) -> Result<Self> {
        // Only the product-bit rotations are controlled (CProductPhaseLeaf).
        self.base = accumulate(self.base, self.rotations, 4)?;
        Ok(self)
    }
}

fn accumulate(total: u64, unit: u64, count: u64) -> Result<u64> {
    unit.checked_mul(count)
        .and_then(|n| total.checked_add(n))
        .ok_or_else(|| "census arithmetic overflow".into())
}

pub fn negate(w: u64) -> u64 {
    if w % 2 == 0 {
        (12 * w).saturating_sub(28)
    } else {
        (10 * w).saturating_sub(18)
    }
}

#[derive(Clone, Copy, Default)]
pub struct Summary {
    // Incoming edges carry operand widths. A stopped route and an explicit
    // terminal have the same all-zero digest. Cached bands retain this too.
    pub reached: [u8; 32],
    pub cost: Cost,
    pub signed_saving: u64,
    pub signed_workspace: u64,
    pub peak: u64,
    pub rx: u64,
    pub rz: u64,
}

impl Summary {
    pub fn leaf(x: u64, z: u64) -> Self {
        // Qualtran Product + the two CAdd sign corrections, then the inverse.
        let product = 2 * x * z - x.max(z);
        let folds = (2 * x - 1) + (2 * z - 1);
        let cost = Cost {
            base: 8 * (product + folds),
            rotations: x + z,
        };
        // #397 signed_product_leaf: replace the two sign corrections. Control
        // is on the rotations, so it changes neither of these differences.
        Self {
            cost,
            signed_saving: 16 * (x + z) - 8 * x.max(z) - 16,
            signed_workspace: (2 * (x + z) + 2 * z + 1).saturating_sub(4 * x.max(z)),
            ..Self::default()
        }
    }

    fn include(&mut self, child: Self, count: u64) -> Result<()> {
        self.cost.add(child.cost, count)?;
        self.signed_saving = accumulate(self.signed_saving, child.signed_saving, count)?;
        self.signed_workspace = self.signed_workspace.max(child.signed_workspace);
        self.peak = self.peak.max(child.peak);
        self.rx = self.rx.max(child.rx);
        self.rz = self.rz.max(child.rz);
        Ok(())
    }

    pub fn workspace(self) -> Result<u64> {
        accumulate(self.rx, self.rz, 1)
    }
}

pub enum Route {
    Leaf,
    Bands,
    Node(usize, Vec<Route>),
}

const MAX_DEPTH: usize = 64;

impl Route {
    pub fn parse(input: &mut &[usize], tables: &[Table], depth: usize) -> Result<Self> {
        if depth > MAX_DEPTH {
            return Err("census tree depth limit".into());
        }
        match *input {
            [0, rest @ ..] => {
                *input = rest;
                Ok(Self::Leaf)
            }
            [1, rest @ ..] => {
                *input = rest;
                Ok(Self::Bands)
            }
            [2, band, arity, rest @ ..] => {
                let table = tables.get(*band).ok_or("missing tree band")?;
                if *arity as u64 != 2 * table.k - 1 {
                    return Err("bad tree arity".into());
                }
                *input = rest;
                let children = (0..*arity)
                    .map(|_| Self::parse(input, tables, depth + 1))
                    .collect::<Result<_>>()?;
                Ok(Self::Node(*band, children))
            }
            _ => Err("invalid tree encoding".into()),
        }
    }
}

#[derive(Default)]
pub struct Engine {
    bands: HashMap<(u64, u64), Summary>,
    qfts: HashMap<u64, Summary>,
    widths: HashMap<(usize, u64, u64), (u64, Vec<u64>)>,
}

impl Engine {
    pub fn product(&mut self, tables: &[Table], root: &Route, x: u64, z: u64) -> Result<Summary> {
        self.visit(tables, root, x, z, 0, &mut |_| Ok(None))
    }

    // Start with the same per-middle cache boundary as native_param::product.
    // In particular, a shallower earlier middle must not bypass a depth guard.
    #[allow(dead_code, reason = "only selected assembly uses this shared census entry point")]
    pub fn reached_product(
        tables: &[Table],
        root: &Route,
        x: u64,
        z: u64,
        program: &mut impl FnMut(usize) -> Result<[u8; 32]>,
    ) -> Result<Summary> {
        Self::default().visit(tables, root, x, z, 0, &mut |i| program(i).map(Some))
    }

    fn visit(
        &mut self,
        tables: &[Table],
        route: &Route,
        x: u64,
        z: u64,
        depth: usize,
        program: &mut impl FnMut(usize) -> Result<Option<[u8; 32]>>,
    ) -> Result<Summary> {
        if depth > MAX_DEPTH {
            return Err("census recursion depth limit".into());
        }
        let n = x.max(z);
        let (index, children) = match route {
            Route::Leaf => return Ok(Summary::leaf(x, z)),
            Route::Bands => {
                if let Some(&cached) = self.bands.get(&(x, z)) {
                    return Ok(cached);
                }
                let Some(i) = tables.iter().position(|t| t.threshold <= n) else {
                    return Ok(Summary::leaf(x, z));
                };
                (i, None)
            }
            Route::Node(i, children) => (*i, Some(children)),
        };
        let table = &tables[index];
        let (w, narrow) = self
            .widths
            .entry((index, x, z))
            .or_insert_with(|| table.widths(x, z))
            .clone();
        // Both PhasePolicy.step and TreeRun._step stop at a non-shrinking proposal.
        if w >= n {
            return Ok(Summary::leaf(x, z));
        }

        let mut out = Summary::default();
        out.cost.base = 8 * (table.adds * (w - 1) + table.negates * negate(w));
        out.peak = u64::from(table.adds + table.negates > 0);
        let mut reached = program(index)?.map(|row| {
            Sha256::new()
                .chain_update(b"grow/node/v1")
                .chain_update(row)
                .chain_update(w.to_be_bytes())
        });
        // Encode runs of equal ordered child edges. A bands step remains one
        // recursive call; an explicit tree with the same edges hashes alike.
        let tracing = reached.is_some();
        let mut edge = |side: u64, digest: [u8; 32], count: u64| {
            if let Some(hash) = &mut reached {
                hash.update(side.to_be_bytes());
                hash.update(digest);
                hash.update(count.to_be_bytes());
            }
        };
        if let Some(children) = children {
            let mut edges = Vec::new();
            for (child, side) in children.iter().zip(narrow) {
                let summary = self.visit(tables, child, side, side, depth + 1, program)?;
                out.include(summary, 1)?;
                if tracing {
                    edges.push((side, summary.reached));
                }
            }
            for run in edges.chunk_by(|a, b| a == b) {
                edge(run[0].0, run[0].1, run.len() as u64);
            }
        } else {
            let child = self.visit(tables, route, w, w, depth + 1, program)?;
            let count = 2 * table.k - 1;
            out.include(child, count)?;
            edge(w, child.reached, count);
        }
        if let Some(hash) = reached {
            out.reached = hash.finalize().into();
        }
        // Static allocation provisions k copies. Live peak shares one pool.
        let dx = table.k * w - x;
        let dz = table.k * w - z;
        out.rx = accumulate(dx, out.rx, table.k)?;
        out.rz = accumulate(dz, out.rz, table.k)?;
        out.peak += dx + dz;
        if children.is_none() {
            self.bands.insert((x, z), out);
        }
        Ok(out)
    }

    pub fn qft(&mut self, tables: &[Table], root: &Route, n: u64) -> Result<Summary> {
        if n < 2 {
            return Ok(Summary::default());
        }
        if let Some(&cached) = self.qfts.get(&n) {
            return Ok(cached);
        }
        let left = n / 2;
        let right = n - left;
        // H and swap have zero T and rotations. Each twiddle starts at the root.
        let mut out = self.product(tables, root, left + 1, right + 1)?;
        out.rx = accumulate(1, out.rx, 1)?;
        out.rz = accumulate(1, out.rz, 1)?;
        out.peak += 2;
        out.include(self.qft(tables, root, left)?, 1)?;
        out.include(self.qft(tables, root, right)?, 1)?;
        self.qfts.insert(n, out);
        Ok(out)
    }
}
