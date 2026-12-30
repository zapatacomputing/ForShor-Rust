//! Per-call turns and signed interpolation paths for the #397 board at modulus width `n`.
#![forbid(unsafe_code)]
mod table;
mod weight;

use num_bigint::{BigInt, BigUint};
use forshor_schema::geometry::OrderFindingGeometry;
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

const MAX_DEPTH: usize = 64;

/// The grow template's register widths at modulus width `n`.
#[derive(Clone, Copy)]
struct Shape {
    work: u64,
    side: u64,
    carry: u64,
    scratch: u64,
    step2_z: u64,
    step4_z: u64,
    rounds: u64,
}

impl Shape {
    fn new(geo: &OrderFindingGeometry) -> Self {
        let (work, carry) = (geo.work_w, geo.data_carry_w);
        let scratch = work + carry + 2;
        Self {
            work,
            side: work + 1,
            carry,
            scratch,
            step2_z: carry + 1,
            step4_z: scratch + 1,
            rounds: geo.x_w,
        }
    }
}

/// The board instance's modulus at width `n` (see `legacy_shared::dims::board_modulus`).
pub fn modulus(geo: &OrderFindingGeometry) -> BigUint {
    legacy_shared::dims::board_modulus(geo)
}

/// Pay for census work before doing it; a spent budget is a typed refusal
/// that states its bound, the same on every machine.
fn charge(budget: &mut Budget, ops: u128) -> Result<()> {
    budget.charge(ops).map_err(|()| census_budget::exceeded(budget))
}

/// The operation budget of one call's census: `sites` rotation sites per
/// call, one call (no round multipliers), the widest register of `step` at
/// this board's width.
fn budget(geo: &OrderFindingGeometry, step: u8, sites: u64) -> Result<Budget> {
    let width = match step {
        1 => geo.step1_dims.0.max(geo.step1_dims.1),
        5 => geo.step5_dims.0.max(geo.step5_dims.1),
        2 => geo.step2_dims.0.max(geo.step2_dims.1),
        4 => geo.step4_dims.0.max(geo.step4_dims.1),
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
    scales: Vec<u64>,
    sites: u64,
}

fn call(part: &Value, step: u8, shape: &Shape) -> Result<Call> {
    let (z, count) = match step {
        2 => (shape.step2_z, shape.rounds),
        4 => (shape.step4_z, 2 * shape.rounds),
        _ => return Err("grow census needs step 2 or 4".into()),
    };
    if part["site"] != "balanced_phase_product"
        || part["xw"] != shape.side
        || part["zw"] != z
        || part["count"] != count
    {
        return Err("grow census step/part mismatch".into());
    }
    let expansion = part["expansion"].as_array().ok_or("missing E1 expansion")?;
    let [sub] = expansion.as_slice() else {
        return Err("expected one grouped E1 expansion".into());
    };
    if sub["site"] != "phase_product" || sub["xw"] != shape.side {
        return Err("unexpected grow sub-product".into());
    }
    let width = sub["zw"].as_u64().ok_or("missing grow sub-product width")?;
    let copies = sub["count"].as_u64();
    let scales = if step == 2 && (width == shape.side || width == shape.step2_z) && copies == Some(1) {
        vec![shape.work + shape.carry]
    } else if step == 4 && width == shape.side && copies == Some(2) {
        vec![shape.scratch, shape.scratch - shape.work]
    } else if step == 4 && width == shape.step4_z && copies == Some(1) {
        vec![shape.scratch]
    } else {
        return Err("invalid grow square or rectangle expansion".into());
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
    // The representation budget: 256 MiB up to n = 8192, doubling at each further doubling of n
    // (the leaf census holds about 20 KiB per leaf at n = 16384, 317 MB in all).
    cap: u64,
    rows: Vec<(u64, Leaf)>,
}

impl Walk {
    fn charge(&mut self, bits: u64) -> Result<()> {
        self.bytes += 160 + bits.div_ceil(8);
        if self.bytes > self.cap {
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
        for scale in self.call.scales.clone() {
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
        // each unmerged leaf has at most 2 * step4_z rotation sites.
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
    geo: &OrderFindingGeometry,
    part: &Value,
    step: u8,
) -> std::result::Result<Vec<(BigInt, BigUint, u64, u64, u64)>, String> {
    let shape = Shape::new(geo);
    let call = call(part, step, &shape)?;
    let budget = budget(geo, step, call.sites)?;
    enumerate(request, geo, call, shape.side, budget)
}

/// Controlled step 1 or 5: return signed, phi-free #397 `_Rounds.terms` paths.
/// The caller checks the E1 expansion and provides its x width and sites per call.
pub fn signed_paths(
    request: &Value,
    geo: &OrderFindingGeometry,
    x: u64,
    sites: u64,
) -> Result<Vec<Leaf>> {
    let shape = Shape::new(geo);
    if ![shape.carry, shape.step2_z, shape.side].contains(&x) {
        return Err("invalid controlled grow width".into());
    }
    let call = Call { z: shape.side, scales: Vec::new(), sites };
    let step = if x == shape.carry { 1 } else { 5 };
    let budget = budget(geo, step, sites)?;
    enumerate(request, geo, call, x, budget)
}

fn enumerate(
    request: &Value,
    geo: &OrderFindingGeometry,
    call: Call,
    x: u64,
    mut budget: Budget,
) -> Result<Vec<Leaf>> {
    let (tables, root) = policy(request, &mut budget)?;
    let mut walk = Walk {
        budget,
        call,
        tables,
        levels: HashMap::new(),
        bytes: 0,
        cap: (256u64 << 20) * u64::from(geo.n).div_ceil(8192).max(1),
        rows: Vec::new(),
    };
    let root_weight = Weight {
        num: if walk.call.scales.is_empty() {
            BigInt::one()
        } else {
            modulus(geo).into()
        },
        den: BigUint::one(),
    };
    walk.visit(&root, x, walk.call.z, &root_weight, 0)?;
    walk.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legacy_grow_modulus_is_the_instance_at_2048_and_n_bits_elsewhere() {
        for n in [128u32, 2048, 4096, 16384] {
            let m = modulus(&OrderFindingGeometry::for_n(n).unwrap());
            assert_eq!(m.bits(), u64::from(n));
            assert!(m.bit(0));
        }
    }

    #[test]
    fn legacy_grow_shape_at_2048_is_the_board() {
        let s = Shape::new(&OrderFindingGeometry::for_n(2048).unwrap());
        assert_eq!(
            (s.work, s.side, s.carry, s.scratch, s.step2_z, s.step4_z, s.rounds),
            (2347, 2348, 2049, 4398, 2050, 4399, 4096)
        );
    }
}
