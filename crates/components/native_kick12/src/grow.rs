//! I1 grow/src/lib.rs, with selected geometry and instance supplied by assembly.
use crate::{table, weight};
use num_bigint::{BigInt, BigUint};
use num_traits::One;
use serde::Deserialize;
use serde_json::Value;
use std::collections::HashMap;
use std::rc::Rc;
use census_budget::Budget;
use table::Table;
use weight::{coefficients, Weight};

type Result<T> = std::result::Result<T, String>;
pub type Leaf = (BigInt, BigUint, u64, u64, u64);

const MAX_DEPTH: usize = 64;

/// Pay for census work before doing it; a spent budget is a typed refusal
/// that states its bound, the same on every machine.
pub fn charge(budget: &mut Budget, ops: u128) -> Result<()> {
    budget.charge(ops).map_err(|()| census_budget::exceeded(budget))
}

pub struct Call {
    pub x: u64,
    pub z: u64,
    pub shifts: Vec<u64>,
    pub sites: u64,
    pub scale: Option<u64>,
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
    // 256 MiB up to n = 8192, in proportion to n beyond (317 MB of leaves at n = 16384).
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
        // One leaf per block shift.
        charge(&mut self.budget, self.call.shifts.len() as u128)?;
        for i in 0..self.call.shifts.len() {
            let offset = self.call.shifts[i];
            let (prefix, n, d) = if let Some(scale) = self.call.scale {
                path.turn(scale.checked_sub(offset).ok_or("invalid product offset")?)
            } else {
                // Keep the signed rational until multiplying by r/N for the round.
                let (n, d) = Weight { num: &path.num << offset, den: path.den.clone() }.reduced();
                (0, n, d)
            };
            self.charge(n.bits() + d.bits())?;
            self.rows.push((prefix, (n, d, x, z, 1)));
        }
        Ok(())
    }

    fn finish(mut self) -> Result<(Vec<Leaf>, Budget)> {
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
        // each unmerged leaf has at most 16384 rotation sites.
        let sites: u64 = self.rows.iter().map(|(_, (_, _, x, z, m))| (x + z) * m).sum();
        if sites != self.call.sites {
            return Err(format!("grow census: {sites} sites per call, assembly has {}", self.call.sites));
        }
        let leaves = self.rows.into_iter().map(|(_, row)| row).collect();
        Ok((leaves, self.budget))
    }
}

/// Enumerate one call's leaves, paying every unit of work out of `budget`;
/// the budget comes back with what is left for screening the leaves.
pub fn enumerate(request: &Value, call: Call, modulus: &BigUint, mut budget: Budget) -> Result<(Vec<Leaf>, Budget)> {
    let (tables, root) = policy(request, &mut budget)?;
    let mut walk = Walk {
        budget,
        call,
        tables,
        levels: HashMap::new(),
        bytes: 0,
        cap: (256u64 << 20) * modulus.bits().div_ceil(8192).max(1),
        rows: Vec::new(),
    };
    let root_weight = Weight {
        num: if walk.call.scale.is_none() {
            BigInt::one()
        } else {
            modulus.clone().into()
        },
        den: BigUint::one(),
    };
    walk.visit(&root, walk.call.x, walk.call.z, &root_weight, 0)?;
    walk.finish()
}
