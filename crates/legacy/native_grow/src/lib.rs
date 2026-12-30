//! Per-call turns and signed interpolation paths for the 2048-bit #397 board.
#![forbid(unsafe_code)]
mod table;
mod weight;

use num_bigint::{BigInt, BigUint};
use num_traits::One;
use serde::Deserialize;
use serde_json::Value;
use std::collections::HashMap;
use std::rc::Rc;
use census_budget::Budget;
use forshor_schema::OrderFindingGeometry;
use table::Table;
use weight::{coefficients, Weight};

type Result<T> = std::result::Result<T, String>;
type Leaf = (BigInt, BigUint, u64, u64, u64);

// 11E kicks/src/census.rs; evaluation/export_v2/data/board_instance.json,
// instance.N, forshor-submissions 2ed81b01.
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
const WORK: u64 = 2347;
const SIDE: u64 = WORK + 1;
const CARRY: u64 = 2049;
const SCRATCH: u64 = WORK + CARRY + 2;
const STEP2_Z: u64 = CARRY + 1;
const STEP4_Z: u64 = SCRATCH + 1;
const MAX_DEPTH: usize = 64;

pub fn modulus() -> BigUint {
    BigUint::parse_bytes(MODULUS.as_bytes(), 16).unwrap()
}

/// Pay for census work before doing it; a spent budget is a typed refusal
/// that states its bound, the same on every machine.
fn charge(budget: &mut Budget, ops: u128) -> Result<()> {
    budget.charge(ops).map_err(|()| census_budget::exceeded(budget))
}

/// The operation budget of one call's census: `sites` rotation sites per
/// call, one call (no round multipliers), the widest register of `step` at
/// this board's width.
fn budget(step: u8, sites: u64) -> Result<Budget> {
    let n = u32::try_from(modulus().bits()).map_err(|_| "grow census width")?;
    let geometry = OrderFindingGeometry::for_n(n).map_err(|_| "grow census width")?;
    let width = match step {
        1 => geometry.step1_dims.0.max(geometry.step1_dims.1),
        5 => geometry.step5_dims.0.max(geometry.step5_dims.1),
        2 => geometry.step2_dims.0.max(geometry.step2_dims.1),
        4 => geometry.step4_dims.0.max(geometry.step4_dims.1),
        _ => return Err("grow census step".into()),
    };
    let cap = census_budget::census_cap(sites, 1, width).unwrap_or(u128::MAX);
    Ok(Budget::new(cap))
}

// E1 already evaluated the reserve guard. Validate its expansion, then fold
// each sub-product's angle multiplier into the exponent of step_phi / 2.
struct Call {
    z: u64,
    // Empty for signed interpolation paths, before applying any board angle.
    scales: &'static [u64],
    sites: u64,
}

fn call(part: &Value, step: u8) -> Result<Call> {
    let (z, count) = match step {
        2 => (STEP2_Z, 4096u64),
        4 => (STEP4_Z, 8192u64),
        _ => return Err("grow census needs step 2 or 4".into()),
    };
    if part["site"] != "balanced_phase_product"
        || part["xw"] != SIDE
        || part["zw"] != z
        || part["count"] != count
    {
        return Err("grow census step/part mismatch".into());
    }
    let expansion = part["expansion"].as_array().ok_or("missing E1 expansion")?;
    let [sub] = expansion.as_slice() else {
        return Err("expected one grouped E1 expansion".into());
    };
    if sub["site"] != "phase_product" || sub["xw"] != SIDE {
        return Err("unexpected grow sub-product".into());
    }
    let width = sub["zw"].as_u64().ok_or("missing grow sub-product width")?;
    let scales: &'static [u64] = match (step, width, sub["count"].as_u64()) {
        (2, SIDE | STEP2_Z, Some(1)) => &[WORK + CARRY],
        (4, SIDE, Some(2)) => &[SCRATCH, SCRATCH - WORK],
        (4, STEP4_Z, Some(1)) => &[SCRATCH],
        _ => return Err("invalid grow square or rectangle expansion".into()),
    };
    let rotations = part["rotations"].as_u64().ok_or("missing E1 rotations")?;
    if rotations == 0 || rotations % count != 0 {
        return Err("invalid E1 rotation count".into());
    }
    Ok(Call {
        z: width,
        scales,
        sites: rotations / count,
    })
}

// The E1 preorder grammar. A bands continuation stays at the working width;
// only a named node narrows each child to its own checkpoint.
enum Route {
    Leaf,
    Bands,
    Node(usize, Vec<Route>),
}

impl Route {
    fn parse(input: &mut &[usize], tables: &[Table], depth: usize) -> Result<Self> {
        if depth > MAX_DEPTH {
            return Err("grow tree depth limit".into());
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
                let table = tables.get(*band).ok_or("missing grow tree band")?;
                if *arity as u64 != 2 * table.k - 1 {
                    return Err("bad grow tree arity".into());
                }
                *input = rest;
                let children = (0..*arity)
                    .map(|_| Self::parse(input, tables, depth + 1))
                    .collect::<Result<_>>()?;
                Ok(Self::Node(*band, children))
            }
            _ => Err("invalid grow tree encoding".into()),
        }
    }
}

fn policy(request: &Value, budget: &mut Budget) -> Result<(Vec<Table>, Route)> {
    if request["mode"] != "PhaseProduct"
        || request.get("exact_widths").is_some_and(|v| v != true)
        || request.get("overflow").is_some_and(|v| v != "grow")
    {
        return Err("expected exact-width grow PhaseProduct".into());
    }
    let bands = Vec::<table::Band>::deserialize(&request["bands"])
        .map_err(|e| format!("grow bands: {e}"))?;
    let tables = table::compile(bands, budget)?;
    let Some(tree) = request.get("tree") else {
        return Ok((tables, Route::Bands));
    };
    if !tree.as_array().is_some_and(|t| t.len() <= 1_000_000) {
        return Err("invalid grow tree or tree length limit".into());
    }
    let words = Vec::<usize>::deserialize(tree).map_err(|e| format!("grow tree: {e}"))?;
    let mut input = words.as_slice();
    let root = Route::parse(&mut input, &tables, 0)?;
    if !input.is_empty() {
        return Err("trailing grow tree data".into());
    }
    Ok((tables, root))
}

struct Level {
    common: u64,
    narrow: Vec<u64>,
    weights: Vec<Weight>,
}

struct Walk {
    budget: Budget,
    call: Call,
    tables: Vec<Table>,
    levels: HashMap<(usize, u64, u64), Rc<Level>>,
    bytes: u64,
    rows: Vec<(u64, Leaf)>,
}

impl Walk {
    fn charge(&mut self, bits: u64) -> Result<()> {
        self.bytes += 160 + bits.div_ceil(8);
        if self.bytes > 256 * 1024 * 1024 {
            return Err("grow census representation limit".into());
        }
        Ok(())
    }

    fn level(&mut self, index: usize, x: u64, z: u64) -> Result<Rc<Level>> {
        let key = (index, x, z);
        if let Some(level) = self.levels.get(&key) {
            return Ok(Rc::clone(level));
        }
        let table = &self.tables[index];
        let (common, narrow) = table.widths(x, z);
        let weights = if common < x.max(z) {
            coefficients(&table.nodes, x.min(z) / table.k, &mut self.budget)?
        } else {
            Vec::new()
        };
        for w in &weights {
            self.charge(w.num.bits() + w.den.bits())?;
        }
        let level = Rc::new(Level {
            common,
            narrow,
            weights,
        });
        self.levels.insert(key, Rc::clone(&level));
        Ok(level)
    }

    fn visit(&mut self, route: &Route, x: u64, z: u64, path: &Weight, depth: usize) -> Result<()> {
        // One tree node visited.
        charge(&mut self.budget, 1)?;
        if depth > MAX_DEPTH {
            return Err("grow recursion depth limit".into());
        }
        let width = x.max(z);
        let index = match route {
            Route::Leaf => None,
            Route::Bands => self.tables.iter().position(|t| t.threshold <= width),
            Route::Node(i, _) => Some(*i),
        };
        if let Some(i) = index {
            let level = self.level(i, x, z)?;
            if level.common < width {
                for (j, weight) in level.weights.iter().enumerate() {
                    let (sub, w) = match route {
                        Route::Node(_, children) => (&children[j], level.narrow[j]),
                        _ => (route, level.common),
                    };
                    self.visit(sub, w, w, &path.times(weight)?, depth + 1)?;
                }
                return Ok(());
            }
        }
        // One leaf per board angle.
        charge(&mut self.budget, self.call.scales.len().max(1) as u128)?;
        if self.call.scales.is_empty() {
            let (n, d) = path.reduced();
            self.charge(n.bits() + d.bits())?;
            self.rows.push((0, (n, d, x, z, 1)));
        }
        for &scale in self.call.scales {
            let (prefix, n, d) = path.turn(scale);
            self.charge(n.bits() + d.bits())?;
            self.rows.push((prefix, (n, d, x, z, 1)));
        }
        Ok(())
    }

    fn finish(mut self) -> Result<Vec<Leaf>> {
        // #397 _leaves and _Rounds.terms both sort by rational value then
        // lx, lz. Signed paths all have prefix zero: compare them exactly.
        self.rows.sort_unstable_by(|(p, a), (q, b)| {
            p.cmp(q)
                .then_with(|| {
                    if a.1 == b.1 {
                        a.0.cmp(&b.0)
                    } else {
                        let left = BigInt::from_biguint(a.0.sign(), a.0.magnitude() * &b.1);
                        let right = BigInt::from_biguint(b.0.sign(), b.0.magnitude() * &a.1);
                        left.cmp(&right)
                    }
                })
                .then_with(|| (a.2, a.3).cmp(&(b.2, b.3)))
        });
        self.rows.dedup_by(|(_, a), (_, b)| {
            let same = a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && a.3 == b.3;
            if same {
                b.4 += a.4;
            }
            same
        });
        // The representation charge bounds multiplicity by 256 MiB / 160;
        // each unmerged leaf has at most 2 * STEP4_Z rotation sites.
        let sites: u64 = self.rows.iter().map(|(_, (_, _, x, z, m))| (x + z) * m).sum();
        if sites != self.call.sites {
            return Err(format!("grow census: {sites} sites per call, E1 has {}", self.call.sites));
        }
        let leaves = self.rows.into_iter().map(|(_, row)| row).collect();
        Ok(leaves)
    }
}

/// Given a B1.5-validated request and E1 `reference.parts[2]` (step 2) or
/// `[3]` (step 4), return sorted, merged `(num, den, lx, lz, mult)` per call.
/// `num/den` is the exact turn in [0,1), with positive reduced denominator.
pub fn leaves(
    request: &Value,
    part: &Value,
    step: u8,
) -> std::result::Result<Vec<(BigInt, BigUint, u64, u64, u64)>, String> {
    let call = call(part, step)?;
    let budget = budget(step, call.sites)?;
    enumerate(request, call, SIDE, budget)
}

/// Controlled step 1 or 5: return signed, phi-free #397 `_Rounds.terms` paths.
/// The caller checks the E1 expansion and provides its x width and sites per call.
pub fn signed_paths(request: &Value, x: u64, sites: u64) -> Result<Vec<Leaf>> {
    if !matches!(x, CARRY | STEP2_Z | SIDE) {
        return Err("invalid controlled grow width".into());
    }
    let call = Call { z: SIDE, scales: &[], sites };
    let step = if x == CARRY { 1 } else { 5 };
    let budget = budget(step, sites)?;
    enumerate(request, call, x, budget)
}

fn enumerate(request: &Value, call: Call, x: u64, mut budget: Budget) -> Result<Vec<Leaf>> {
    let (tables, root) = policy(request, &mut budget)?;
    let mut walk = Walk {
        budget,
        call,
        tables,
        levels: HashMap::new(),
        bytes: 0,
        rows: Vec::new(),
    };
    let root_weight = Weight {
        num: if walk.call.scales.is_empty() {
            BigInt::one()
        } else {
            modulus().into()
        },
        den: BigUint::one(),
    };
    walk.visit(&root, x, walk.call.z, &root_weight, 0)?;
    walk.finish()
}
