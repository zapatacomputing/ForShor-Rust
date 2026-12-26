//! Single signed, 2048-bit B1 products, historical internal-borrow law.
#![forbid(unsafe_code)]

mod census;
mod row;

/// The shave term's adder law, shared with every other ancilla-free engine.
pub use borrow_primitive::term_adders;

use census::{integer, Census};
use num_bigint::BigUint;
use num_traits::One;
use row::{slice_policy, Band, Side};
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Route {
    Bands,
    Explicit(usize),
    Leaf,
    Triple { signed: bool },
    Slice,
}

struct Node {
    band: usize,
    children: Vec<Route>,
}

// Parse the whole flat preorder without recursing, including inactive branches.
fn parse_tree(tree: &Value, bands: &[Band]) -> Result<(Route, Vec<Node>), String> {
    let raw = tree.as_array().ok_or("expected PP preorder")?;
    if raw.is_empty() || raw.len() > 1_000_000 {
        return Err("invalid tree size".into());
    }
    let mut words = raw.iter();
    let mut nodes: Vec<Node> = Vec::new();
    let mut parents: Vec<usize> = Vec::new();
    let mut root = None;
    while let Some(tag) = words.next() {
        let route = match tag.as_u64() {
            Some(0) => Route::Leaf,
            Some(1) => Route::Bands,
            Some(2) => {
                let index = words.next().and_then(Value::as_u64).ok_or("missing band")?;
                let band = usize::try_from(index).map_err(|_| "invalid band index")?;
                let arity = bands.get(band).ok_or("missing tree band")?.points.len();
                if words.next().and_then(Value::as_u64) != Some(arity as u64) {
                    return Err("invalid tree arity".into());
                }
                nodes.push(Node { band, children: Vec::new() });
                Route::Explicit(nodes.len() - 1)
            }
            _ => return Err("invalid tree tag".into()),
        };
        if let Some(&parent) = parents.last() {
            let node = &mut nodes[parent];
            node.children.push(route);
            if node.children.len() == bands[node.band].points.len() {
                parents.pop();
            }
        } else if root.replace(route).is_some() {
            return Err("trailing tree tokens".into());
        }
        if let Route::Explicit(index) = route {
            parents.push(index);
        }
    }
    if !parents.is_empty() {
        return Err("truncated tree".into());
    }
    Ok((root.ok_or("empty tree")?, nodes))
}

#[derive(Default)]
struct Walk {
    pending: BTreeMap<(u32, Route), BigUint>,
    primary: Census,
    slices: Census,
    per_axis: BigUint,
    empty_per_axis: BigUint,
    roots: BTreeMap<u32, BigUint>,
}

impl Walk {
    fn pp_point(&mut self, width: u32, side: &Side, child: Route, calls: &BigUint) {
        let controlled = child == Route::Slice;
        let c = if controlled { &mut self.slices } else { &mut self.primary };
        // eval_pp: x still sees the entire z row, z sees only the x residue.
        // A normalized singleton has no departures or overflow taps.
        if side.borrowed != 0 {
            c.departure_return(side, &(calls * 2u32));
            c.tap(side.blocks(), width, calls);
            c.tap(side.blocks(), side.child, calls);
        }
        if side.child == 0 {
            return;
        }
        c.compensate(side.child, side.signed, calls);
        if side.child >= width {
            c.leaf(side.child, false, controlled, calls);
        } else {
            *self.pending.entry((side.child, child)).or_default() += calls;
        }
    }

    fn triple_point(&mut self, width: u32, side: &Side, calls: &BigUint) {
        if side.borrowed != 0 {
            self.primary.departure_return(side, &(calls * 3u32));
            let blocks = side.blocks();
            let axis = calls * blocks;
            self.per_axis += &axis;
            // x departure: evaluate row/row. y: residue/row. z: residue/residue.
            // Across one of each, three sides are computed and cleaned up,
            // one taps the full width and two tap the residue. This work
            // survives even if borrowing left an empty residue.
            let all = &axis * 3u32;
            self.slices.departure_return(side, &all);
            self.slices.tap(blocks, width, &axis);
            self.slices.tap(blocks, side.child, &(&axis * 2u32));
            if side.child != 0 {
                self.slices.compensate(side.child, false, &all);
                *self.roots.entry(side.child).or_default() += &all;
                *self.pending.entry((side.child, Route::Slice)).or_default() += all;
            } else {
                self.empty_per_axis += axis;
            }
        }
        if side.child != 0 {
            let next = Route::Triple { signed: side.signed };
            *self.pending.entry((side.child, next)).or_default() += calls;
        }
    }
}

/// Accept a structurally validated B1 request, not a wrapper or node ledger.
/// The caller checks the ops and point identities. SHIPPED prices points alone.
pub fn price(request: &serde_json::Value) -> Result<serde_json::Value, String> {
    let triple = match request["mode"].as_str() {
        Some("PhaseProduct") => false,
        Some("PhaseTripleProduct") => true,
        _ => return Err("expected a B1 product".into()),
    };
    if request["overflow"] != "shave"
        || request.get("exact_widths").is_some_and(|v| v != true)
        || request.get("scratch_negation").is_some_and(|v| v != false)
        || request.get("sliced_add").is_some_and(|v| v != false)
    {
        return Err("requires exact internal borrowing without grow overlays".into());
    }
    let gidney = match request.get("adder").map(Value::as_str) {
        None | Some(Some("cuccaro")) => false,
        Some(Some("gidney")) => true,
        _ => return Err("adder".into()),
    };
    let raw = request["bands"].as_array().ok_or("missing bands")?;
    if !(1..=4096).contains(&raw.len()) {
        return Err("invalid band count".into());
    }
    let bands = raw.iter().map(|b| Band::parse(b, triple)).collect::<Result<Vec<_>, _>>()?;
    let (root, nodes) = match (triple, request.get("tree")) {
        (true, Some(_)) => return Err("no PTP tree route".into()),
        (false, Some(tree)) => parse_tree(tree, &bands)?,
        (true, None) => (Route::Triple { signed: true }, vec![]),
        (false, None) => (Route::Bands, vec![]),
    };
    let slices = slice_policy();
    let mut walk = Walk::default();
    walk.pending.insert((2048, root), BigUint::one());
    let mut cache = BTreeMap::new();
    // Square/cube operands start equal in both width and sign. Each point
    // applies the same split, destination and sign rule on every side. A
    // fitting split has k >= 2 and each limb < width. Descending width thus
    // coalesces all incoming multiplicities before expanding any shared call.
    while let Some(((width, route), calls)) = walk.pending.pop_last() {
        let controlled = route == Route::Slice;
        let policy: &[Band] = if controlled { &slices } else { &bands };
        let is_triple = matches!(route, Route::Triple { .. });
        let signed = route != Route::Triple { signed: false };
        let selection = match route {
            Route::Leaf => None,
            Route::Explicit(i) => Some(nodes[i].band),
            _ => policy.iter().position(|b| b.threshold <= u64::from(width)),
        };
        let Some(index) = selection.filter(|&i| width >= policy[i].k) else {
            let ledger = if controlled { &mut walk.slices } else { &mut walk.primary };
            ledger.leaf(width, is_triple, controlled, &calls);
            continue;
        };
        let rows = cache.entry((controlled, index, width, signed))
            .or_insert_with(|| policy[index].rows(width, signed, gidney));
        for (point, side) in rows.iter().enumerate() {
            if is_triple {
                walk.triple_point(width, side, &calls);
            } else {
                let child = match route {
                    Route::Explicit(i) => nodes[i].children[point],
                    _ => route,
                };
                walk.pp_point(width, side, child, &calls);
            }
        }
    }
    let roots = walk.roots.iter().map(|(w, n)| (w.to_string(), integer(n))).collect();
    let mut output = census::receipt(walk.primary, walk.slices, walk.per_axis, Value::Object(roots),
                                     triple, request.get("tree").is_some(), gidney)?;
    if triple {
        output["slices"]["empty_per_axis"] = integer(&walk.empty_per_axis);
    }
    Ok(output)
}
