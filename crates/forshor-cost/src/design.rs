//! The one design pricer: price every leaf of a [`DesignTree`] through its
//! registered [`NodeCostProvider`], then compose the node prices with the
//! verified `design_fold` kernel.
//!
//! Each distinct (node, controlled, overlay) triple is priced once. A node is
//! controlled when any `Ctrl` encloses it, and its overlay is the nearest
//! enclosing `Overlay`; the provider prices that construction itself, so a
//! controlled cost is never derived from the body. Before folding, every node
//! token is renumbered to its triple, so the kernel's per-node cost table holds
//! one entry per triple. `t_exact` is rounded up once, at the root.

use std::cell::Cell;
use std::collections::{BTreeMap, HashMap};

use design_fold::{FoldError, NodeCost};
use forshor_components::{Ctx, NodePrice, Registry};
use forshor_schema::cost::{Cost, ErrorItem, LeafItem};
use forshor_schema::design_tree::{
    DesignTree, DESIGN_TREE_ARITY, DESIGN_TREE_TOO_DEEP, OVERLAY_FORMS, OVERLAY_SCOPES,
};
use forshor_schema::rational::Rational;
use forshor_schema::{Refusal, RefusalClass};
use num_bigint::BigUint;
use num_traits::ToPrimitive;

/// A node names a provider that is not registered.
pub const PROVIDER_UNKNOWN: &str = "provider_unknown";
/// A total, or the common T denominator, does not fit the kernel's integers.
pub const FOLD_OVERFLOW: &str = "fold_overflow";
/// A provider returned a price whose resident width exceeds its peak.
pub const PROVIDER_LIVE_EXCEEDS_PEAK: &str = "provider_live_exceeds_peak";

/// Kernel calls made by [`price`] on the current thread, since it started.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KernelCalls {
    pub occurrences: u64,
    pub fold: u64,
}

thread_local! {
    static KERNEL_CALLS: Cell<KernelCalls> = const { Cell::new(KernelCalls { occurrences: 0, fold: 0 }) };
}

pub fn kernel_calls() -> KernelCalls {
    KERNEL_CALLS.with(|c| c.get())
}

fn count(f: impl FnOnce(&mut KernelCalls)) {
    KERNEL_CALLS.with(|c| {
        let mut v = c.get();
        f(&mut v);
        c.set(v);
    });
}

fn overflow(reason: impl Into<String>) -> Refusal {
    Refusal::new(FOLD_OVERFLOW, RefusalClass::Limit, reason)
}

fn malformed() -> Refusal {
    Refusal::new(DESIGN_TREE_ARITY, RefusalClass::Rejection, "design tree tokens are malformed")
}

fn kernel_error(e: FoldError) -> Refusal {
    match e {
        FoldError::Overflow => overflow("a design total does not fit in the kernel's integers"),
        FoldError::TooDeep => Refusal::new(
            DESIGN_TREE_TOO_DEEP,
            RefusalClass::Rejection,
            "connector nesting exceeds the depth limit",
        ),
        FoldError::Malformed => malformed(),
    }
}

/// A node in its pricing context: table index, controlled, overlay `(scope, form)` indices.
type Key = (u32, bool, Option<(u32, u32)>);

struct Elem {
    pos: usize,
    tag: u32,
    children: Vec<usize>,
}

/// Header length and child count of the connector or node at `i`.
fn header(tokens: &[u32], i: usize) -> Result<(usize, u64), Refusal> {
    let at = |k: usize| tokens.get(i + k).copied().ok_or_else(malformed);
    Ok(match at(0)? {
        0 => (2, 0),
        1 | 2 => (2, at(1)? as u64),
        3 | 8 => (2, 1),
        4 => (1, 1),
        5 | 7 | 9 => (3, 1),
        6 => match at(1)? {
            a if a >= 2 => (4, a as u64),
            _ => return Err(malformed()),
        },
        _ => return Err(malformed()),
    })
}

/// Parse the preorder tokens into elements with explicit child lists (iteratively).
fn parse(tokens: &[u32]) -> Result<Vec<Elem>, Refusal> {
    let mut elems: Vec<Elem> = Vec::new();
    let mut open: Vec<(usize, u64)> = Vec::new();
    let mut i = 0usize;
    loop {
        let (len, arity) = header(tokens, i)?;
        let id = elems.len();
        elems.push(Elem { pos: i, tag: tokens[i], children: Vec::new() });
        if let Some((parent, left)) = open.last_mut() {
            elems[*parent].children.push(id);
            *left -= 1;
        } else if id != 0 {
            return Err(malformed());
        }
        if arity > 0 {
            open.push((id, arity));
        }
        while matches!(open.last(), Some((_, 0))) {
            open.pop();
        }
        i += len;
        if open.is_empty() {
            break;
        }
    }
    if i != tokens.len() {
        return Err(malformed());
    }
    Ok(elems)
}

/// Renumber every node token to its (node, controlled, overlay) triple. Triples
/// are numbered in ledger order: preorder, except that inside a `TreeNode` the
/// children 1.. come before child 0 (its own part).
fn contexts(tokens: &[u32]) -> Result<(Vec<u32>, Vec<Key>), Refusal> {
    let elems = parse(tokens)?;
    let mut out = tokens.to_vec();
    let mut keys: Vec<Key> = Vec::new();
    let mut seen: HashMap<Key, u32> = HashMap::new();
    let mut stack: Vec<(usize, bool, Option<(u32, u32)>)> = vec![(0, false, None)];
    while let Some((id, controlled, overlay)) = stack.pop() {
        let e = &elems[id];
        match e.tag {
            0 => {
                let key = (tokens[e.pos + 1], controlled, overlay);
                let t = *seen.entry(key).or_insert_with(|| {
                    keys.push(key);
                    (keys.len() - 1) as u32
                });
                out[e.pos + 1] = t;
            }
            tag => {
                let controlled = controlled || tag == 3;
                let overlay = if tag == 9 { Some((tokens[e.pos + 1], tokens[e.pos + 2])) } else { overlay };
                let order: Vec<usize> = if tag == 6 {
                    e.children[1..].iter().chain(e.children.first()).copied().collect()
                } else {
                    e.children.clone()
                };
                for &c in order.iter().rev() {
                    stack.push((c, controlled, overlay));
                }
            }
        }
    }
    Ok((out, keys))
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Occurrence-weighted totals of a design: for every count name a node shape
/// states (and `"rotations"`), Σ occurrences × the node's count.
pub type Census = BTreeMap<String, u128>;

/// Price a design tree.
pub fn price(tree: &DesignTree, reg: &Registry, delta: &Rational) -> Result<Cost, Refusal> {
    price_census(tree, reg, delta).map(|(cost, _)| cost)
}

/// Price a design tree and return, from the same pass, its occurrence-weighted
/// counts. Nothing else re-sums the tree.
pub fn price_census(tree: &DesignTree, reg: &Registry, delta: &Rational) -> Result<(Cost, Census), Refusal> {
    // `to_tokens` validates the tree first, so every `design_tree_*` refusal surfaces here.
    let (tokens, table) = tree.to_tokens()?;
    let (folded, keys) = contexts(&tokens)?;

    let mut occ = vec![0u128; keys.len()];
    count(|c| c.occurrences += 1);
    design_fold::occurrences(&folded, keys.len(), &mut occ).map_err(kernel_error)?;

    let mut providers = Vec::with_capacity(table.len());
    let mut shapes = Vec::with_capacity(table.len());
    let mut shapes_controlled = Vec::with_capacity(table.len());
    for node in &table {
        let p = reg.get(&node.provider).ok_or_else(|| {
            Refusal::new(
                PROVIDER_UNKNOWN,
                RefusalClass::Rejection,
                format!("no node-cost provider is registered as {:?}", node.provider),
            )
        })?;
        shapes.push(p.shape(node)?);
        shapes_controlled.push(p.shape_in(node, true)?);
        providers.push(p);
    }

    let mut census: Census = BTreeMap::new();
    let mut tally = |name: &str, occurrences: u128, each: u128| -> Result<(), Refusal> {
        let add = occurrences.checked_mul(each).ok_or_else(|| overflow(format!("{name} count overflow")))?;
        let slot = census.entry(name.to_owned()).or_insert(0);
        *slot = slot.checked_add(add).ok_or_else(|| overflow(format!("{name} count overflow")))?;
        Ok(())
    };
    for (t, &(node, controlled, _)) in keys.iter().enumerate() {
        let shape = if controlled { &shapes_controlled[node as usize] } else { &shapes[node as usize] };
        tally("rotations", occ[t], shape.rotations)?;
        for (name, each) in &shape.counts {
            tally(name, occ[t], *each)?;
        }
    }

    let mut rotation_groups: BTreeMap<String, u128> = BTreeMap::new();
    for (t, &(node, controlled, _)) in keys.iter().enumerate() {
        let shape = if controlled { &shapes_controlled[node as usize] } else { &shapes[node as usize] };
        if let Some(g) = &shape.group {
            let add = occ[t].checked_mul(shape.rotations).ok_or_else(|| overflow("rotation count overflow"))?;
            let slot = rotation_groups.entry(g.clone()).or_insert(0);
            *slot = slot.checked_add(add).ok_or_else(|| overflow("rotation count overflow"))?;
        }
    }

    let mut prices: Vec<NodePrice> = Vec::with_capacity(keys.len());
    for (t, &(node, controlled, overlay)) in keys.iter().enumerate() {
        let overlay = match overlay {
            None => None,
            Some((s, f)) => {
                let scope = OVERLAY_SCOPES.get(s as usize).ok_or_else(malformed)?;
                let form = OVERLAY_FORMS.get(f as usize).ok_or_else(malformed)?;
                Some((scope.to_string(), form.to_string()))
            }
        };
        let ctx = Ctx {
            controlled,
            overlay,
            delta: delta.clone(),
            rotation_groups: rotation_groups.clone(),
            multiplicity: occ[t],
            geometry: tree.geometry,
        };
        let p = providers[node as usize].price(table[node as usize], &ctx)?;
        if p.live > p.peak {
            return Err(Refusal::new(
                PROVIDER_LIVE_EXCEEDS_PEAK,
                RefusalClass::Stop,
                format!(
                    "provider {:?} priced live width {} above its peak {}",
                    table[node as usize].provider, p.live, p.peak
                ),
            ));
        }
        prices.push(p);
    }

    let mut t_den: u128 = 1;
    for p in &prices {
        let den = p.t.den().to_u128().ok_or_else(|| overflow("T denominator does not fit in 128 bits"))?;
        t_den = (t_den / gcd(t_den, den))
            .checked_mul(den)
            .ok_or_else(|| overflow("common T denominator does not fit in 128 bits"))?;
    }
    let mut costs = Vec::with_capacity(prices.len());
    for p in &prices {
        let scale = BigUint::from(t_den) / p.t.den();
        let t_num = (p.t.num() * scale).to_u128().ok_or_else(|| overflow("node T does not fit in 128 bits"))?;
        costs.push(NodeCost { t_num, toffoli: p.toffoli, peak: p.peak, live: p.live });
    }

    count(|c| c.fold += 1);
    let out = design_fold::fold(&folded, &costs, t_den).map_err(kernel_error)?;

    let mut error_items: Vec<ErrorItem> = Vec::new();
    let mut leaf_items: Vec<LeafItem> = Vec::new();
    for (t, p) in prices.into_iter().enumerate() {
        for (name, unit, units60) in p.errors {
            error_items.push(ErrorItem {
                name,
                unit,
                units60,
                weight: Rational::from_int(1),
                node: keys[t].0,
                occurrences: occ[t],
            });
        }
        if let Some(mut item) = p.leaf {
            if let Ok(occ_u64) = u64::try_from(occ[t]) {
                item.count = item.count.saturating_mul(occ_u64);
            }
            leaf_items.push(item);
        }
    }
    let cost = Cost {
        t_exact: Rational::new(BigUint::from(out.t_num), BigUint::from(t_den)).map_err(|_| malformed())?,
        toffoli: out.toffoli,
        peak_qubits: out.peak,
        error_items,
        leaf_items,
    };
    Ok((cost, census))
}
