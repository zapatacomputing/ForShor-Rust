//! #397 leaf_census: retain the exact signed coefficient until the final turn.
//! I1's grow::leaves and signed_paths fix both the input sizes and the instance;
//! use their width and interpolation code directly on the assembled expansion.
mod table;
mod weight;

use super::{number, Leaf, Result};
use num_bigint::{BigInt, BigUint};
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;
use std::rc::Rc;
use census_budget::Budget;
use table::Table;
use weight::Weight;

/// Pay for census work before doing it; a spent budget is a typed refusal
/// that states its bound, the same on every machine.
fn charge(budget: &mut Budget, ops: u128) -> Result<()> {
    budget.charge(ops).map_err(|()| census_budget::exceeded(budget))
}

enum Route {
    Leaf,
    Bands,
    Node(usize, Vec<Route>),
}

impl Route {
    // The assembly replay qualified the entire preorder, including unused nodes.
    fn parse(words: &mut &[usize], tables: &[Table], depth: usize) -> Result<Self> {
        if depth > 64 {
            return Err("grow tree depth limit".into());
        }
        match *words {
            [0, rest @ ..] => {
                *words = rest;
                Ok(Self::Leaf)
            }
            [1, rest @ ..] => {
                *words = rest;
                Ok(Self::Bands)
            }
            [2, index, arity, rest @ ..] => {
                let table = tables.get(*index).ok_or("grow tree band")?;
                if *arity != table.nodes.len() {
                    return Err("grow tree arity".into());
                }
                *words = rest;
                let children = (0..*arity)
                    .map(|_| Self::parse(words, tables, depth + 1))
                    .collect::<Result<_>>()?;
                Ok(Self::Node(*index, children))
            }
            _ => Err("grow tree encoding".into()),
        }
    }
}

#[derive(Default)]
struct Census {
    rows: BTreeMap<(BigInt, BigUint, u64, u64), u64>,
    bytes: u64,
    sites: u64,
}

struct Level {
    common: u64,
    narrow: Vec<u64>,
    coefficients: Vec<Weight>,
}

struct Walk {
    budget: Budget,
    tables: Vec<Table>,
    levels: BTreeMap<(usize, u64, u64), Rc<Level>>,
    shared_scale: Option<u64>,
    census: Census,
    // 128 MiB up to a 8192-wide stride, in proportion beyond.
    cap: u64,
}

impl Walk {
    fn charge(&mut self, bits: u64) -> Result<()> {
        self.census.bytes += 192 + bits.div_ceil(8);
        if self.census.bytes > self.cap {
            return Err("grow census representation limit".into());
        }
        Ok(())
    }

    fn level(&mut self, i: usize, x: u64, z: u64) -> Result<Rc<Level>> {
        let key = (i, x, z);
        if let Some(level) = self.levels.get(&key) {
            return Ok(level.clone());
        }
        let table = &self.tables[i];
        let (common, narrow) = table.widths(x, z);
        let coefficients = if common < x.max(z) {
            weight::coefficients(&table.nodes, x.min(z) / table.k, &mut self.budget)?
        } else {
            Vec::new()
        };
        for c in &coefficients {
            self.charge(c.num.bits() + c.den.bits())?;
        }
        let level = Rc::new(Level {
            common,
            narrow,
            coefficients,
        });
        self.levels.insert(key, level.clone());
        Ok(level)
    }

    fn visit(&mut self, route: &Route, x: u64, z: u64, path: &Weight, depth: usize) -> Result<()> {
        // One tree node visited.
        charge(&mut self.budget, 1)?;
        if depth > 64 {
            return Err("grow recursion depth limit".into());
        }
        let index = match route {
            Route::Leaf => None,
            Route::Bands => self.tables.iter().position(|t| t.threshold <= x.max(z)),
            Route::Node(i, _) => Some(*i),
        };
        if let Some(i) = index {
            let level = self.level(i, x, z)?;
            if !level.coefficients.is_empty() {
                for (j, coefficient) in level.coefficients.iter().enumerate() {
                    let (sub, w) = match route {
                        Route::Node(_, children) => (&children[j], level.narrow[j]),
                        _ => (route, level.common),
                    };
                    self.visit(sub, w, w, &path.times(coefficient)?, depth + 1)?;
                }
                return Ok(());
            }
        }
        // One leaf.
        charge(&mut self.budget, 1)?;
        let (num, den) = if let Some(bits) = self.shared_scale {
            let (_, num, den) = path.turn(bits);
            (num, den)
        } else {
            path.reduced()
        };
        self.charge(num.bits() + den.bits())?;
        *self.census.rows.entry((num, den, x, z)).or_default() += 1;
        self.census.sites += x + z;
        Ok(())
    }
}

pub(super) fn leaves(
    request: &Value,
    part: &Value,
    scale: Option<(&BigUint, u64)>,
) -> Result<Vec<Leaf>> {
    let reference = &part["reference"];
    // The census of one call: its rotation sites, no round multipliers, at
    // the product's widest register.
    let sites = part["per_call"]["rotations"]
        .as_str()
        .and_then(|s| s.parse::<u64>().ok())
        .ok_or("rotation census differs from assembly")?;
    let width = number(&reference["xw"])?.max(number(&reference["zw"])?);
    let mut budget = Budget::new(census_budget::census_cap(sites, 1, width).unwrap_or(u128::MAX));
    let expansion = reference["expansion"].as_array().ok_or("grow expansion")?;
    let [sub] = expansion.as_slice() else {
        return Err("expected one grouped grow expansion".into());
    };
    let x = number(&sub["xw"])?;
    let z = number(&sub["zw"])?;
    let copies = number(&sub["count"])?;
    // Balanced IR splits the wide signed word into low blocks of narrow-1
    // bits and one top block. Padding to the selected side changes no shifts.
    let stride = number(&reference["xw"])?.min(number(&reference["zw"])?) - 1;
    let bands = Vec::deserialize(&request["bands"]).map_err(|e| e.to_string())?;
    let tables = table::compile(bands, &mut budget)?;
    let route = if let Some(tree) = request.get("tree") {
        let words = Vec::<usize>::deserialize(tree).map_err(|e| e.to_string())?;
        let mut input = words.as_slice();
        let route = Route::parse(&mut input, &tables, 0)?;
        if !input.is_empty() {
            return Err("trailing grow tree".into());
        }
        route
    } else {
        Route::Bands
    };
    let mut walk = Walk {
        budget,
        tables,
        levels: BTreeMap::new(),
        census: Census::default(),
        cap: (128u64 << 20) * stride.div_ceil(8192).max(1),
        shared_scale: scale.map(|(_, bits)| bits),
    };
    let mut root = Weight {
        num: 1.into(),
        den: 1u32.into(),
    };
    if let Some((modulus, _)) = scale {
        root.num = modulus.clone().into();
    }
    for i in 0..copies {
        if i != 0 {
            root.num <<= stride;
        }
        walk.visit(&route, x, z, &root, 0)?;
    }
    if part["per_call"]["rotations"] != walk.census.sites.to_string() {
        return Err("rotation census differs from assembly".into());
    }
    Ok(walk
        .census
        .rows
        .into_iter()
        .map(|((n, d, x, z), m)| (n, d, x, z, m))
        .collect())
}
