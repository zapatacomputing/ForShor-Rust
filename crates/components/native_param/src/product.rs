//! The #397 product leaf, table arithmetic, and two distinct workspace recurrences.
use super::{table::Table, Result};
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

/// One in-place Toom addition of effective width `e` as one circuit, the same
/// law as Verus `tariffs::add_circuit`: Cuccaro 2004 (2e-3 Toffoli, 1 clean
/// ancilla, the default) or Gidney 2018 (e-1 ANDs, e-1 clean ancillas).
/// Returns (Toffoli-class units, ancillas).
pub fn add_circuit(e: u64, gidney: bool) -> (u64, u64) {
    if e < 2 {
        (0, 0)
    } else if gidney {
        (e - 1, e - 1)
    } else {
        (2 * e - 3, 1)
    }
}

/// Ancillas of the priced product leaf beyond its operands, the same law as
/// Verus `tariffs::leaf_need`: product register x+z, row max(x,z), carries max(x,z).
pub fn product_need(x: u64, z: u64) -> u64 {
    x + z + 2 * x.max(z)
}

/// Ancillas of the signed shell (`tariffs::leaf_need(.., signed)`).
pub fn signed_need(x: u64, z: u64) -> u64 {
    (x + 3 * z).min(z + 3 * x) + 1
}

/// The template's own adders per round (G1 AddScaled destinations): one
/// (n+1)-bit add into data and four scratch-width adds. Returns their
/// Toffoli-class units and the clean ancillas the widest one holds, by the
/// same adder law as every other add (`add_circuit`).
pub fn template_adders(n: u64, scratch: u64, gidney: bool) -> (u64, u64) {
    let (data_units, data_anc) = add_circuit(n + 1, gidney);
    let (scratch_units, scratch_anc) = add_circuit(scratch, gidney);
    (data_units + 4 * scratch_units, data_anc.max(scratch_anc))
}

/// Toffoli of one oneQubit negation: complement, then Gidney's 2015 increment
/// on one borrowed bit; the generated gate list's own count.
pub fn negate(w: u64) -> u64 {
    forshor_product::negation_toffoli(w)
}

/// Clean qubits of that circuit: it touches its extra qubit only from w = 4.
pub fn negate_qubits(w: u64) -> u64 {
    u64::from(w >= 4)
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
    /// The same recurrence with every leaf the signed shell.
    pub signed_peak: u64,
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
            // Each leaf holds what its own circuit holds; signed_workspace is
            // the signed tree's excess over the product tree (set in `finish`).
            peak: product_need(x, z),
            signed_peak: signed_need(x, z),
            signed_workspace: signed_need(x, z).saturating_sub(product_need(x, z)),
            ..Self::default()
        }
    }

    fn finish(&mut self) {
        self.signed_workspace = self.signed_peak.saturating_sub(self.peak);
    }

    /// The fold half of [`Engine::visit`]: it composes a child's census into its
    /// parent's. The PhaseProduct board no longer takes this path: it decodes its
    /// request into a design tree and folds it with the design kernel.
    fn include(&mut self, child: Self, count: u64) -> Result<()> {
        self.cost.add(child.cost, count)?;
        self.signed_saving = accumulate(self.signed_saving, child.signed_saving, count)?;
        self.signed_workspace = self.signed_workspace.max(child.signed_workspace);
        self.peak = self.peak.max(child.peak);
        self.signed_peak = self.signed_peak.max(child.signed_peak);
        self.rx = self.rx.max(child.rx);
        self.rz = self.rz.max(child.rz);
        Ok(())
    }

    /// The peak this census gives one band node, composed as [`Engine::visit`]
    /// composes it: the node's own operations (`own`), then each checkpoint call
    /// (`(peak, count)`), one at a time through [`Summary::include`], all under
    /// the node's `frame` = dx + dz growth bits.
    pub fn band_peak(own: u64, children: &[(u64, u64)], frame: u64) -> Result<u64> {
        let mut out = Summary { peak: own, ..Summary::default() };
        for &(peak, count) in children {
            out.include(Summary { peak, ..Summary::default() }, count)?;
        }
        out.peak.checked_add(frame).ok_or_else(|| "band peak overflow".to_owned())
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
    /// Price Toom additions as Gidney adders (else Cuccaro, the default).
    pub gidney: bool,
    bands: HashMap<(u64, u64), Summary>,
    qfts: HashMap<u64, Summary>,
    widths: HashMap<(usize, u64, u64), (u64, Vec<u64>)>,
}

impl Engine {
    /// The engine for a product request: its `adder` field picks the circuit.
    pub fn for_request(request: &serde_json::Value) -> std::result::Result<Self, &'static str> {
        match request.get("adder").map(|v| v.as_str()) {
            None | Some(Some("cuccaro")) => Ok(Self::with_adder(false)),
            Some(Some("gidney")) => Ok(Self::with_adder(true)),
            _ => Err("adder"),
        }
    }

    pub fn with_adder(gidney: bool) -> Self {
        Self {
            gidney,
            ..Self::default()
        }
    }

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
        let (add_units, add_anc) = add_circuit(w, self.gidney);
        out.cost.base = 8 * (table.adds * add_units + table.negates * negate(w));
        // Own operations run one at a time under the growth bits.
        let own = (if table.adds > 0 { add_anc } else { 0 })
            .max(if table.negates > 0 { negate_qubits(w) } else { 0 });
        out.peak = own;
        out.signed_peak = own;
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
        out.signed_peak += dx + dz;
        out.finish();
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
        out.signed_peak += 2;
        out.include(self.qft(tables, root, left)?, 1)?;
        out.include(self.qft(tables, root, right)?, 1)?;
        out.finish();
        self.qfts.insert(n, out);
        Ok(out)
    }
}
