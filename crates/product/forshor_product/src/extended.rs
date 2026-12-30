//! Extended product engines:
//! - Custom slice policy (bands or tree) for ancilla-free `PhaseTripleProduct`
//! - Controlled / masked and unequal-width `PhaseTripleProduct` (and `PhaseProduct`)
//! - Recursion tree type, lowering, checks, and census for `PhaseTripleProduct`
//! - Forest-of-trees and mixed per-node/per-depth overflow (`grow`/`shave`)
//! - Ancilla-free node options (`tap_merge`, `cnot_taps`, `external_borrow`, `kick_form`)
//! - Scanned-width pricing (`exact_widths: false`, Lean `Shor.nextSignedWidth`)
use crate::table::{Budget, Table};
use crate::wire::{AfNodeCfg, KickForm, Mode, NamedForest, Overflow, OverflowSpec, Request, SlicePolicy, TreeInput};
use crate::{digest, Error, Outcome};
use forshor_schema::budget::{BudgetRule, ErrorUnit};
use forshor_schema::PricedAdder;
use guard::Node;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

// ============================================================================
// Mode-aware recursion tree grammar (PP: 2k-1, PTP: 3k-2)
// ============================================================================

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProductTree {
    Leaf,
    Bands,
    Node {
        band: usize,
        children: Vec<ProductTree>,
    },
}

/// Iterative preorder validator for asymmetric `(kx, ky, kz)` Toom–Cook trees
/// (`kx + kz - 1` children on PP, `kx + ky + kz - 2` children on PTP).
pub fn tree_valid_for_radices(radices: &[(u8, u8, u8)], tree: &[u32], triple: bool) -> bool {
    if tree.is_empty() || tree.len() > 1_000_000 {
        return false;
    }
    let mut i = 0usize;
    let mut pending = 1u128;
    while i < tree.len() && pending > 0 {
        let tag = tree[i];
        pending -= 1;
        if tag == 0 || tag == 1 {
            i += 1;
        } else {
            if tag != 2 || tree.len() - i < 3 {
                return false;
            }
            let band = tree[i + 1] as usize;
            if band >= radices.len() {
                return false;
            }
            let (kx, ky, kz) = radices[band];
            if !(2..=64).contains(&kx)
                || !(2..=64).contains(&kz)
                || (triple && !(2..=64).contains(&ky))
            {
                return false;
            }
            let expected = if triple {
                u32::from(kx) + u32::from(ky) + u32::from(kz) - 2
            } else {
                u32::from(kx) + u32::from(kz) - 1
            };
            let arity = tree[i + 2];
            if arity != expected {
                return false;
            }
            pending += u128::from(arity);
            i += 3;
        }
    }
    i == tree.len() && pending == 0
}

/// Iterative preorder validator for both PP (`2*k - 1`) and PTP (`3*k - 2`) trees.
pub fn tree_valid_for_mode(radices: &[u8], tree: &[u32], triple: bool) -> bool {
    let tuples: Vec<(u8, u8, u8)> = radices.iter().map(|&k| (k, k, k)).collect();
    tree_valid_for_radices(&tuples, tree, triple)
}

pub fn parse_tree_nodes_radices(
    radices: &[(u8, u8, u8)],
    tree: &[u32],
    triple: bool,
) -> Outcome<(Vec<Vec<usize>>, Vec<usize>, Vec<usize>)> {
    if !tree_valid_for_radices(radices, tree, triple) {
        return Err(Error::Refused("tree"));
    }
    let mut children = vec![Vec::new(); tree.len()];
    let mut ends = vec![0usize; tree.len()];
    let mut preorder_id = vec![0usize; tree.len()];
    let mut pending: Vec<(usize, usize)> = Vec::new();
    let mut pos = 0usize;
    let mut next_id = 0usize;
    while pos < tree.len() {
        preorder_id[pos] = next_id;
        next_id += 1;
        if let Some((parent, left)) = pending.last_mut() {
            children[*parent].push(pos);
            *left -= 1;
            if *left == 0 {
                pending.pop();
            }
        }
        if tree[pos] == 2 {
            pending.push((pos, tree[pos + 2] as usize));
            pos += 3;
        } else {
            ends[pos] = pos + 1;
            pos += 1;
        }
    }
    if !pending.is_empty() {
        return Err(Error::Refused("tree_truncated"));
    }
    for (pos, kids) in children.iter().enumerate().rev() {
        if let Some(&last) = kids.last() {
            ends[pos] = ends[last];
        }
    }
    Ok((children, ends, preorder_id))
}

pub fn parse_tree_nodes(radices: &[u8], tree: &[u32], triple: bool) -> Outcome<(Vec<Vec<usize>>, Vec<usize>, Vec<usize>)> {
    let tuples: Vec<(u8, u8, u8)> = radices.iter().map(|&k| (k, k, k)).collect();
    parse_tree_nodes_radices(&tuples, tree, triple)
}

/// Build an explicit `ProductTree` iteratively from a validated preorder slice.
pub fn build_product_tree(radices: &[u8], tree: &[u32], triple: bool) -> Outcome<ProductTree> {
    let (children, _, _) = parse_tree_nodes(radices, tree, triple)?;
    let mut built: Vec<Option<ProductTree>> = vec![None; tree.len()];
    let mut stack = vec![(0usize, false)];
    while let Some((pos, expanded)) = stack.pop() {
        if expanded {
            let band = tree[pos + 1] as usize;
            let kids = children[pos]
                .iter()
                .map(|&c| built[c].take().ok_or(Error::Disagreement))
                .collect::<Outcome<Vec<_>>>()?;
            built[pos] = Some(ProductTree::Node { band, children: kids });
        } else {
            match tree[pos] {
                0 => built[pos] = Some(ProductTree::Leaf),
                1 => built[pos] = Some(ProductTree::Bands),
                2 => {
                    stack.push((pos, true));
                    for &c in children[pos].iter().rev() {
                        stack.push((c, false));
                    }
                }
                _ => return Err(Error::Refused("tree")),
            }
        }
    }
    built[0].take().ok_or(Error::Disagreement)
}

/// Collapse any explicit recursion tree node whose proposed step does not shrink
/// (`common_width >= width` on a grow node, or `limb == 0` on a shave node) into a
/// leaf (`0`), matching the evaluation semantics of `TreeRun._step`.
pub fn collapse_nonshrinking_tokens(
    triple: bool,
    shave: bool,
    exact_widths: bool,
    tables: &[Rc<Table>],
    toks: &[u32],
    root_widths: &[u32],
) -> Outcome<Vec<u32>> {
    if toks.is_empty() {
        return Ok(Vec::new());
    }
    let radices: Vec<(u8, u8, u8)> = tables.iter().map(|t| (t.kx, t.ky, t.kz)).collect();
    let (children, _, _) = parse_tree_nodes_radices(&radices, toks, triple)?;
    let sides = if triple { 3usize } else { 2usize };
    let default_root = vec![2048u32; sides];
    let r_ws = if root_widths.len() == sides {
        root_widths
    } else {
        default_root.as_slice()
    };
    let mut memo: BTreeMap<(usize, usize, u32, u32, bool), (u32, Vec<u32>)> = BTreeMap::new();
    let mut out = Vec::with_capacity(toks.len());
    let mut stack: Vec<(usize, Vec<u32>, Option<u32>)> = vec![(0, r_ws.to_vec(), None)];
    while let Some((pos, ws, emitted)) = stack.pop() {
        if let Some(tok) = emitted {
            out.push(tok);
            continue;
        }
        match toks[pos] {
            0 => out.push(0),
            1 => out.push(1),
            2 => {
                let bi = toks[pos + 1] as usize;
                let arity = toks[pos + 2];
                let table = &tables[bi];
                let k = u32::from(table.k);
                let min_w = ws.iter().copied().min().unwrap_or(0);
                let limbs: Vec<u32> = (0..sides)
                    .map(|s| {
                        let ks = u32::from(table.side_k(s, triple));
                        if table.asymmetric {
                            ws[s] / ks
                        } else {
                            min_w / k
                        }
                    })
                    .collect();
                if limbs.iter().any(|&l| l == 0) {
                    out.push(0);
                    continue;
                }
                if shave {
                    for &cpos in children[pos].iter().rev() {
                        let idx = children[pos].iter().position(|&x| x == cpos).unwrap();
                        let child_ws: Vec<u32> = (0..sides)
                            .map(|s| {
                                let ks = u32::from(table.side_k(s, triple));
                                let limb = limbs[s];
                                let (dest, single) = table.side_shave_rows(s, triple)[idx];
                                let top = dest + 1 == ks as usize;
                                let reg = if top { ws[s] - limb * (ks - 1) } else { limb };
                                reg.saturating_sub(u32::from(!single))
                            })
                            .collect();
                        stack.push((cpos, child_ws, None));
                    }
                    stack.push((pos, Vec::new(), Some(arity)));
                    stack.push((pos, Vec::new(), Some(toks[pos + 1])));
                    stack.push((pos, Vec::new(), Some(2)));
                } else {
                    let mut commons = Vec::with_capacity(sides);
                    let mut narrows = Vec::with_capacity(sides);
                    for (s, &w) in ws.iter().enumerate() {
                        let ks = u32::from(table.side_k(s, triple));
                        let limb = limbs[s];
                        let top = w - limb * (ks - 1);
                        let key = (bi, s, limb, top, exact_widths);
                        let (c, nvec) = memo
                            .entry(key)
                            .or_insert_with(|| {
                                table.side_widths_rect(s, triple, limb, top, exact_widths)
                            })
                            .clone();
                        commons.push(c);
                        narrows.push(nvec);
                    }
                    let shrinks = commons.iter().zip(&ws).all(|(&c, &w)| c > 0 && c < w);
                    if !shrinks {
                        out.push(0);
                        continue;
                    }
                    for (j, &cpos) in children[pos].iter().enumerate().rev() {
                        let cw: Vec<u32> = (0..sides).map(|s| narrows[s][j]).collect();
                        stack.push((cpos, cw, None));
                    }
                    stack.push((pos, Vec::new(), Some(arity)));
                    stack.push((pos, Vec::new(), Some(toks[pos + 1])));
                    stack.push((pos, Vec::new(), Some(2)));
                }
            }
            _ => return Err(Error::Refused("tree")),
        }
    }
    Ok(out)
}

/// Normalize all explicit tree / forest fields of `req` in place by collapsing
/// non-shrinking nodes (`common_width >= width`) to leaf `0`.
pub fn normalize_request_trees(req: &mut Request, tables: &[Rc<Table>]) -> Outcome<()> {
    if req.has_mixed_overflow() {
        return Ok(());
    }
    let root_widths = resolve_widths(req)?;
    let triple = req.triple();
    let shave = req.shave();
    let exact = req.exact_widths;
    let collapse = |toks: &[u32]| {
        collapse_nonshrinking_tokens(triple, shave, exact, tables, toks, &root_widths)
    };
    match &mut req.tree {
        Some(TreeInput::Single(toks)) => {
            *toks = collapse(toks)?;
        }
        Some(TreeInput::Forest(list)) => {
            let mut next = Vec::with_capacity(list.len());
            for toks in list.iter() {
                next.push(collapse(toks)?);
            }
            *list = next;
        }
        None => (),
    }
    if let Some(list) = &mut req.forest {
        let mut next = Vec::with_capacity(list.len());
        for toks in list.iter() {
            next.push(collapse(toks)?);
        }
        *list = next;
    }
    if let Some(named) = &mut req.trees {
        match named {
            NamedForest::List(list) => {
                let mut next = Vec::with_capacity(list.len());
                for toks in list.iter() {
                    next.push(collapse(toks)?);
                }
                *list = next;
            }
            NamedForest::Map(map) => {
                let mut next = BTreeMap::new();
                for (k, toks) in map.iter() {
                    next.insert(k.clone(), collapse(toks)?);
                }
                *map = next;
            }
        }
    }
    Ok(())
}

fn big_to_json(n: &BigUint) -> Value {
    n.to_u64()
        .map_or_else(|| Value::String(n.to_string()), Value::from)
}

fn fit_cost(base: &BigUint, rotations: &BigUint) -> (Option<f64>, &'static str) {
    let fit = base.to_f64().zip(rotations.to_f64()).and_then(|(t, r)| {
        let cost = if r == 0.0 {
            t
        } else {
            t + r * (3.075 * (r / 0.005).log2() + 0.86).max(1.0)
        };
        cost.is_finite().then_some(cost)
    });
    let label = if fit.is_some() { "FIT" } else { "FIT_OVERFLOW" };
    (fit, label)
}

// ============================================================================
// Generalized leaf & control tariffs
// ============================================================================

fn digital_product_tof(a: u64, b: u64) -> u64 {
    2 * a * b - a.max(b)
}

fn sign_fold_ands(w: u64) -> u64 {
    2 * w - 1
}

/// Exact float-free rational upper bound on `log2(x)` for positive integer `x >= 1` (`bits` fractional bits).
/// Returns `(num, den)` where `num / den >= log2(x)` using pure `BigUint` arithmetic (ZERO floats).
fn log2_upper_int_rat(x: &BigUint, bits: usize) -> (BigUint, BigUint) {
    if x <= &BigUint::one() {
        return (BigUint::zero(), BigUint::one());
    }
    let k = (x.bits() - 1) as u64;
    let p_bits = bits + 16;
    let one = BigUint::one() << p_bits;
    let two_one = &one << 1usize;
    let denom = BigUint::one() << (k as usize);
    let mut y = ((x << p_bits) + &denom - BigUint::one()) / &denom;
    let mask_round = &one - BigUint::one();
    let mut frac_num = BigUint::zero();
    for i in 1..=bits {
        y = (&y * &y + &mask_round) >> p_bits;
        if y >= two_one {
            frac_num += BigUint::one() << (bits - i);
            y = (&y + BigUint::one()) >> 1usize;
        }
    }
    if y > one {
        frac_num += BigUint::one();
    }
    let two_bits = BigUint::one() << bits;
    let total_num = BigUint::from(k) * &two_bits + frac_num;
    (total_num, two_bits)
}

/// 100% float-free exact rational Ross-Selinger T per rotation at `eps = 1 / inv_eps`:
/// `max(1, (123/40) * log2_upper(inv_eps, 24) + 43/50)` as `(num, den)`. The one
/// per-rotation law of this board: the totals below and every caller that prices a
/// single rotation site use it, so a rotation is never priced twice over.
pub fn rs_t_per_rotation(inv_eps: &BigUint) -> (BigUint, BigUint) {
    let (lg_num, lg_den) = log2_upper_int_rat(inv_eps, 24);
    // (123/40) * (lg_num / lg_den) + (43/50) = (615 * lg_num + 172 * lg_den) / (200 * lg_den)
    let per_num = lg_num * 615u32 + &lg_den * 172u32;
    let per_den = lg_den * 200u32;
    if per_num < per_den {
        (BigUint::one(), BigUint::one())
    } else {
        (per_num, per_den)
    }
}

/// 100% float-free exact rational Ross-Selinger total T-count `(t_num, t_den, t_ceil)`
/// at standard board pool `eps = 1 / (200 * rotations)`:
/// `T = base + rotations * max(1, (123/40) * log2_upper(200 * rotations, 24) + 43/50)`.
pub(crate) fn exact_rs_total_t_rat(
    base: &BigUint,
    rotations: &BigUint,
) -> (BigUint, BigUint, BigUint) {
    if rotations.is_zero() {
        return (base.clone(), BigUint::one(), base.clone());
    }
    let inv_eps = rotations * 200u32;
    let (eff_num, eff_den) = rs_t_per_rotation(&inv_eps);
    let tot_num = base * &eff_den + rotations * &eff_num;
    let tot_ceil = (&tot_num + &eff_den - BigUint::one()) / &eff_den;
    (tot_num, eff_den, tot_ceil)
}

/// Exact grow leaf tariff `(toffoli, ands, rotations)` for unequal PP `(wx, wz)` or PTP `(wx, wy, wz)`.
/// Matches `tariffs::leaf(w, triple)` identically when all widths equal `w`.
pub fn leaf_tariff_rect(widths: &[u32], triple: bool) -> (u64, u64, u64) {
    if triple {
        let (wx, wy, wz) = (u64::from(widths[0]), u64::from(widths[1]), u64::from(widths[2]));
        let wxy = wx + wy;
        let tof = 2 * (digital_product_tof(wx, wy) + digital_product_tof(wxy, wz));
        let ands = 2 * (sign_fold_ands(wx) + sign_fold_ands(wy) + sign_fold_ands(wxy) + sign_fold_ands(wz));
        let rot = (wx + wy + wz).saturating_sub(2).max(1);
        (tof, ands, rot)
    } else {
        let (wx, wz) = (u64::from(widths[0]), u64::from(widths[1]));
        let tof = 2 * digital_product_tof(wx, wz);
        let ands = 2 * (sign_fold_ands(wx) + sign_fold_ands(wz));
        let rot = wx + wz;
        (tof, ands, rot)
    }
}

/// Ancillas the leaf's own circuit holds beyond its operands (`tariffs::leaf_need`).
pub fn leaf_need_rect(widths: &[u32], triple: bool) -> u64 {
    if triple {
        tariffs::triple_leaf_need(widths[0], widths[1], widths[2], false)
    } else {
        tariffs::leaf_need(widths[0], widths[1], false)
    }
}

fn side_ops_cost(ops: &[Vec<u32>], w: u32, scratch_neg: bool, sliced: bool, adder: PricedAdder) -> (u64, u64, u64) {
    let mut tof = 0u64;
    let mut ands = 0u64;
    let mut carry_peak = 0u64;
    let mut negated = false;
    for op in ops {
        match op[0] {
            2 => {
                tof += tariffs::negation(w, scratch_neg);
                negated = true;
            }
            3 => {
                let (units, anc) = tariffs::add_circuit(w, op[4], sliced, adder.is_gidney());
                ands += units;
                carry_peak = carry_peak.max(anc);
            }
            _ => (),
        }
    }
    // Side ops run one after another, so the add's carries are never live
    // while the scratch negation holds its register.
    let extra = if negated && scratch_neg {
        tariffs::sliced_scratch_peak(w, carry_peak, false)
    } else if negated {
        carry_peak.max(1)
    } else {
        carry_peak
    };
    (tof, ands, extra)
}

// ============================================================================
// Extended Grow engine
// ============================================================================

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum ExtRoute {
    Bands,
    Explicit(usize),
}

#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
struct ExtSite {
    widths: Vec<u32>,
    route: ExtRoute,
}

struct ExtNode {
    widths: Vec<u32>,
    offset: Option<usize>,
    band: Option<usize>,
    common: Vec<u32>,
    children: Vec<usize>,
}

fn check_dag_conservation(graph: &[ExtNode], order: &[usize], units: &[u64], expected: &BigUint) -> Outcome<()> {
    let mut values = vec![BigUint::zero(); graph.len()];
    for &i in order.iter().rev() {
        let mut subtotal = BigUint::from(units[i]);
        for &j in &graph[i].children {
            subtotal += &values[j];
        }
        values[i] = subtotal;
    }
    if &values[0] != expected {
        return Err(Error::Disagreement);
    }
    Ok(())
}

/// The census price of a grow design: Toffoli, AND, rotation and leaf counts
/// summed over its call graph with their conservation checks, the live peak
/// over its paths, and the control charges. Only the boards the design pricer
/// does not price yet still take it.
fn grow_census(
    req: &Request,
    tables: &[Rc<Table>],
    graph: &[ExtNode],
    order: &[usize],
    root_widths: &[u32],
    control_wires: u32,
    triple: bool,
) -> Outcome<serde_json::Map<String, Value>> {
    // Exact node costs & conservation checks.
    let mut toffoli = BigUint::zero();
    let mut ands = BigUint::zero();
    let mut rotations = BigUint::zero();
    let mut leaves = BigUint::zero();
    let mut node_tof = vec![0u64; graph.len()];
    let mut node_and = vec![0u64; graph.len()];
    let mut node_rot = vec![0u64; graph.len()];
    let mut node_leaf = vec![0u64; graph.len()];
    let mut node_scratch = vec![0u64; graph.len()];

    // Recompute occurrence weights for cost accumulation.
    let mut occ = vec![BigUint::zero(); graph.len()];
    occ[0] = BigUint::one();
    for &i in order {
        let count = occ[i].clone();
        for &c in &graph[i].children {
            occ[c] += &count;
        }
        if let Some(band) = graph[i].band {
            let mut t_sum = 0u64;
            let mut a_sum = 0u64;
            let mut s_max = 0u64;
            for (s, &cw) in graph[i].common.iter().enumerate() {
                let ops = tables[band].side_ops(s, triple);
                let (t, a, ex) = side_ops_cost(ops, cw, req.scratch_negation, req.sliced_add, req.adder);
                t_sum += t;
                a_sum += a;
                s_max = s_max.max(ex);
            }
            node_tof[i] = t_sum;
            node_and[i] = a_sum;
            node_scratch[i] = s_max;
            toffoli += &count * t_sum;
            ands += &count * a_sum;
        } else {
            let (t, a, r) = leaf_tariff_rect(&graph[i].widths, triple);
            node_tof[i] = t;
            node_and[i] = a;
            node_rot[i] = r;
            node_leaf[i] = 1;
            toffoli += &count * t;
            ands += &count * a;
            rotations += &count * r;
            leaves += &count;
        }
    }
    check_dag_conservation(graph, order, &node_tof, &toffoli)?;
    check_dag_conservation(graph, order, &node_and, &ands)?;
    check_dag_conservation(graph, order, &node_rot, &rotations)?;
    check_dag_conservation(graph, order, &node_leaf, &leaves)?;

    // Live workspace peak across DAG paths.
    let mut peak = vec![0u64; graph.len()];
    let mut max_scratch = 0u64;
    for &i in order.iter().rev() {
        if let Some(band) = graph[i].band {
            let growth: u64 = graph[i]
                .common
                .iter()
                .zip(&graph[i].widths)
                .enumerate()
                .map(|(s, (&c, &w))| {
                    let ks = u64::from(tables[band].side_k(s, triple));
                    (ks * u64::from(c)).saturating_sub(u64::from(w))
                })
                .sum();
            let kids = graph[i]
                .children
                .iter()
                .map(|&j| peak[j])
                .max()
                .unwrap_or(0);
            let own = node_scratch[i];
            max_scratch = max_scratch.max(node_scratch[i]);
            peak[i] = growth + kids.max(own);
        } else {
            peak[i] = leaf_need_rect(&graph[i].widths, triple);
        }
    }
    if root_widths.windows(2).all(|w| w[0] == w[1])
        && tables.iter().all(|t| !t.asymmetric)
        && u64::from(root_widths[0]) <= forshor_schema::geometry::MAX_ROOT_WIDTH
    {
        reconcile_equal_root_dag(req, graph, order, &node_scratch, &peak)?;
    }
    let _ = max_scratch;
    let tail = 0u64;
    let base_regs: u64 = root_widths.iter().map(|&w| u64::from(w)).sum();

    // Control / masking charges.
    let ctrl_extra_q: u64;
    if control_wires > 0 {
        let reduce_ands = u64::from(control_wires.saturating_sub(1));
        if req.masked {
            let min_root = u64::from(root_widths.iter().copied().min().unwrap_or(0));
            ands += BigUint::from(reduce_ands + min_root);
            ctrl_extra_q = u64::from(control_wires) + reduce_ands + min_root;
        } else {
            // Leaf-controlled: +1 AND per product-bit rotation + multi-control reduction ANDs.
            ands += &rotations + BigUint::from(reduce_ands);
            ctrl_extra_q = u64::from(control_wires) + reduce_ands + 1;
        }
    } else {
        ctrl_extra_q = 0;
    }

    let live = base_regs + peak[0] + tail + ctrl_extra_q;
    let base = (&toffoli + &ands) * 4u32;
    let (fit, label) = fit_cost(&base, &rotations);

    let mut fields = serde_json::Map::new();
    fields.insert("T_label".into(), json!(label));
    fields.insert("T".into(), json!(fit));
    fields.insert("Q".into(), json!(live));
    fields.insert("base_T".into(), json!(base.to_string()));
    fields.insert("leaves".into(), json!(leaves.to_string()));
    fields.insert("toffoli".into(), json!(toffoli.to_string()));
    fields.insert("and".into(), json!(ands.to_string()));
    fields.insert("rotations".into(), json!(rotations.to_string()));
    Ok(fields)
}

fn build_grow_extended(
    req: &Request,
    tables: &[Rc<Table>],
    thresholds: &[u64],
    tree_tokens: Option<&[u32]>,
    root_widths: &[u32],
    control_wires: u32,
    census: bool,
) -> Outcome<Value> {
    let triple = req.triple();
    let sides = if triple { 3usize } else { 2usize };
    let radices: Vec<(u8, u8, u8)> = tables.iter().map(|t| (t.kx, t.ky, t.kz)).collect();
    let (tree_children, _, _) = if let Some(toks) = tree_tokens {
        parse_tree_nodes_radices(&radices, toks, triple)?
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    let toks = tree_tokens.unwrap_or(&[]);
    let route_at = |pos: usize| {
        if toks[pos] == 1 {
            ExtRoute::Bands
        } else {
            ExtRoute::Explicit(pos)
        }
    };
    let root = ExtSite {
        widths: root_widths.to_vec(),
        route: if toks.is_empty() {
            ExtRoute::Bands
        } else {
            route_at(0)
        },
    };
    let mut queue = vec![root.clone()];
    let mut ids = BTreeMap::from([(root, 0usize)]);
    let mut graph: Vec<ExtNode> = Vec::new();
    let mut edge_count = 0usize;
    let has_tree = tree_tokens.is_some();

    while graph.len() < queue.len() {
        let site = queue[graph.len()].clone();
        let max_w = site.widths.iter().copied().max().unwrap_or(0);
        let min_w = site.widths.iter().copied().min().unwrap_or(0);
        let (selected, offset) = match site.route {
            ExtRoute::Bands => (dispatch::select(thresholds, u64::from(max_w)), None),
            ExtRoute::Explicit(pos) if toks[pos] == 0 => (None, Some(pos)),
            ExtRoute::Explicit(pos) => (Some(toks[pos + 1] as usize), Some(pos)),
        };
        let mut node = ExtNode {
            widths: site.widths.clone(),
            offset,
            band: None,
            common: vec![0; sides],
            children: Vec::new(),
        };
        if let Some(index) = selected {
            let table = &tables[index];
            let k = u32::from(table.k);
            let limbs: Vec<u32> = (0..sides)
                .map(|s| {
                    let ks = u32::from(table.side_k(s, triple));
                    if table.asymmetric {
                        site.widths[s] / ks
                    } else {
                        min_w / k
                    }
                })
                .collect();
            if limbs.iter().any(|&l| l == 0) {
                if !has_tree && (graph.is_empty() || u64::from(min_w) >= thresholds[index]) {
                    return Err(Error::Refused("nonshrinking_band"));
                }
            } else {
                let mut commons = Vec::with_capacity(sides);
                let mut narrows = Vec::with_capacity(sides);
                for (s, &w) in site.widths.iter().enumerate() {
                    let ks = u32::from(table.side_k(s, triple));
                    let limb = limbs[s];
                    let top = w - limb * (ks - 1);
                    let (c, nvec) = table.side_widths_rect(s, triple, limb, top, req.exact_widths);
                    commons.push(c);
                    narrows.push(nvec);
                }
                let shrinks = commons
                    .iter()
                    .zip(&site.widths)
                    .all(|(&c, &w)| c > 0 && c < w);
                if !shrinks {
                    if !has_tree && (graph.is_empty() || u64::from(min_w) >= thresholds[index]) {
                        return Err(Error::Refused("nonshrinking_band"));
                    }
                } else {
                    node.band = Some(index);
                    node.common = commons.clone();
                    let arity = narrows[0].len();
                    for j in 0..arity {
                        let (child_widths, next_route) = match offset {
                            None => (commons.clone(), ExtRoute::Bands),
                            Some(pos) => {
                                let cw: Vec<u32> = (0..sides).map(|s| narrows[s][j]).collect();
                                (cw, route_at(tree_children[pos][j]))
                            }
                        };
                        let child_site = ExtSite {
                            widths: child_widths,
                            route: next_route,
                        };
                        let id = *ids.entry(child_site.clone()).or_insert_with(|| {
                            queue.push(child_site);
                            queue.len() - 1
                        });
                        node.children.push(id);
                    }
                }
            }
        }
        edge_count += node.children.len();
        if edge_count > 1_000_000 {
            return Err(Error::Limit("graph_edges"));
        }
        graph.push(node);
    }

    // Topological order by descending (max operand width, sum of operand widths).
    let mut order: Vec<usize> = (0..graph.len()).collect();
    order.sort_unstable_by_key(|&i| {
        let max_w = graph[i].widths.iter().copied().max().unwrap_or(0);
        let sum_w: u64 = graph[i].widths.iter().map(|&w| u64::from(w)).sum();
        std::cmp::Reverse((max_w, sum_w))
    });
    let mut weights = vec![BigUint::zero(); graph.len()];
    weights[0] = BigUint::one();
    let mut calls = BigUint::zero();
    let mut grouped: BTreeMap<(u32, i32, u32), BigUint> = BTreeMap::new();
    for &i in &order {
        let count = std::mem::take(&mut weights[i]);
        calls += &count;
        let max_w = graph[i].widths.iter().copied().max().unwrap_or(0);
        let max_c = graph[i].common.iter().copied().max().unwrap_or(0);
        let key = (max_w, graph[i].band.map_or(-1, |b| b as i32), max_c);
        *grouped.entry(key).or_insert_with(BigUint::zero) += &count;
        for &c in &graph[i].children {
            weights[c] += &count;
        }
    }
    check_dag_conservation(&graph, &order, &vec![1u64; graph.len()], &calls)?;

    // A design the design pricer prices carries only the labels of its bill;
    // its counts and widths are filled in by that pricer.
    let priced = if census {
        Some(grow_census(req, tables, &graph, &order, root_widths, control_wires, triple)?)
    } else if control_wires > 0 {
        return Err(Error::Disagreement);
    } else {
        None
    };

    let equal_root = root_widths.windows(2).all(|w| w[0] == w[1])
        && tables.iter().all(|t| !t.asymmetric);
    let graph_json: Vec<Value> = graph
        .iter()
        .map(|n| {
            let common_scalar = n.common.iter().copied().max().unwrap_or(0);
            if equal_root {
                json!({
                    "width": n.widths[0],
                    "signed": true,
                    "offset": n.offset,
                    "band": n.band,
                    "common": common_scalar,
                    "children": n.children,
                })
            } else {
                json!({
                    "width": n.widths.iter().copied().max().unwrap_or(0),
                    "widths": n.widths,
                    "signed": true,
                    "offset": n.offset,
                    "band": n.band,
                    "common": common_scalar,
                    "commons": n.common,
                    "children": n.children,
                })
            }
        })
        .collect();

    let nodes_json: Vec<(u32, i32, u32, Value)> = grouped
        .into_iter()
        .map(|((w, band, common), count)| (w, band, common, big_to_json(&count)))
        .collect();

    if equal_root && u64::from(root_widths[0]) <= forshor_schema::geometry::MAX_ROOT_WIDTH {
        let g_nodes: Vec<Node> = graph
            .iter()
            .map(|n| Node {
                width: n.widths[0],
                signed: true,
                offset: n.offset,
                band: n.band,
                common: n.common[0],
                children: n.children.iter().copied().map(Some).collect(),
                proposal: n.band.map(|b| (b, n.common[0])),
                targets: n.children.iter().map(|&c| (graph[c].widths[0], true)).collect(),
            })
            .collect();
        let units = vec![1u64; g_nodes.len()];
        let mut sub_vals = vec![BigUint::zero(); g_nodes.len()];
        for &i in order.iter().rev() {
            let mut s = BigUint::one();
            for &j in &graph[i].children {
                s += &sub_vals[j];
            }
            sub_vals[i] = s;
        }
        let digits: Vec<Vec<u32>> = sub_vals.iter().map(BigUint::to_u32_digits).collect();
        if !guard::reconciles(&g_nodes, &units, &digits) {
            return Err(Error::Disagreement);
        }
    }

    let mut resources = json!({
        "basis": if !req.exact_widths {
            "legacy_single_product_scan"
        } else if triple && has_tree {
            "ptp_tree_grow"
        } else if !equal_root || control_wires > 0 {
            "extended_single_product"
        } else {
            "legacy_single_product"
        },
        "width_rule": if req.exact_widths { "exact" } else { "scan" },
        "widths": root_widths,
        "controlled": control_wires > 0,
        "control_wires": control_wires,
        "masked": req.masked,
        "delta": 0.01,
        "Q_label": "live_formula"
    });
    if let (Some(fields), Value::Object(doc)) = (priced, &mut resources) {
        doc.extend(fields);
    }

    Ok(json!({
        "nodes": nodes_json,
        "graph": graph_json,
        "calls": calls.to_string(),
        "resources": resources
    }))
}

fn reconcile_equal_root_dag(
    req: &Request,
    graph: &[ExtNode],
    order: &[usize],
    node_scratch: &[u64],
    peak: &[u64],
) -> Outcome<()> {
    for &i in order.iter().rev() {
        if let Some(band) = graph[i].band {
            let k = u64::from(req.bands[band].k.unwrap_or(2));
            let growth: u64 = graph[i]
                .common
                .iter()
                .zip(&graph[i].widths)
                .map(|(&c, &w)| (k * u64::from(c)).saturating_sub(u64::from(w)))
                .sum();
            let child_peaks: Vec<u64> = graph[i].children.iter().map(|&j| peak[j]).collect();
            let own = node_scratch[i];
            if !guard::check_peak(growth, own, &child_peaks, peak[i]) {
                return Err(Error::Disagreement);
            }
        }
    }
    let g_nodes: Vec<Node> = graph
        .iter()
        .map(|n| Node {
            width: n.widths[0],
            signed: true,
            offset: n.offset,
            band: n.band,
            common: n.common[0],
            children: n.children.iter().copied().map(Some).collect(),
            proposal: n.band.map(|b| (b, n.common[0])),
            targets: n.children.iter().map(|&c| (graph[c].widths[0], true)).collect(),
        })
        .collect();
    let units = vec![1u64; g_nodes.len()];
    let mut sub_vals = vec![BigUint::zero(); g_nodes.len()];
    for &i in order.iter().rev() {
        let mut s = BigUint::one();
        for &j in &graph[i].children {
            s += &sub_vals[j];
        }
        sub_vals[i] = s;
    }
    let digits: Vec<Vec<u32>> = sub_vals.iter().map(BigUint::to_u32_digits).collect();
    if !guard::reconciles(&g_nodes, &units, &digits) {
        return Err(Error::Disagreement);
    }
    Ok(())
}

// ============================================================================
// Shave engine: custom slice policy, unequal/controlled PTP,
// PTP tree, and node options (`tap_merge`, `cnot_taps`, `external_borrow`, `kick_form`)
// ============================================================================

#[derive(Clone)]
pub struct ShavePoint {
    pub reciprocal: bool,
    pub value: BigInt,
}

#[derive(Clone)]
pub struct ShaveBand {
    pub threshold: u64,
    pub k: u32,
    pub kx: u32,
    pub ky: u32,
    pub kz: u32,
    pub asymmetric: bool,
    pub points: Vec<ShavePoint>,
}

impl ShaveBand {
    pub fn from_table(table: &Table, threshold: u64) -> Self {
        let points = table
            .raw_points
            .iter()
            .map(|(r, v)| ShavePoint {
                reciprocal: *r,
                value: v.clone(),
            })
            .collect();
        Self {
            threshold,
            k: u32::from(table.k),
            kx: u32::from(table.kx),
            ky: u32::from(table.ky),
            kz: u32::from(table.kz),
            asymmetric: table.asymmetric,
            points,
        }
    }

    pub fn af_pp_2048() -> Vec<Self> {
        let mk = |threshold: u64, k: u32, pts: &[(bool, i64)]| ShaveBand {
            threshold,
            k,
            kx: k,
            ky: k,
            kz: k,
            asymmetric: false,
            points: pts
                .iter()
                .map(|&(reciprocal, v)| ShavePoint {
                    reciprocal,
                    value: BigInt::from(v),
                })
                .collect(),
        };
        let zero = (false, 0);
        let inf = (true, 0);
        let one = (false, 1);
        let minus = (false, -1);
        let half = (true, 2);
        vec![
            mk(1025, 4, &[zero, inf, one, minus, (false, 2), half, (true, -2)]),
            mk(74, 3, &[zero, inf, one, minus, half]),
            mk(44, 2, &[zero, inf, one]),
        ]
    }
}

fn canonical_slice_digest(bands: &[ShaveBand]) -> String {
    let mut sorted = bands.to_vec();
    sorted.sort_by(|a, b| b.threshold.cmp(&a.threshold));
    let rows: Vec<Value> = sorted
        .iter()
        .map(|b| {
            let pts: Vec<Value> = b
                .points
                .iter()
                .map(|p| {
                    let kind = if p.reciprocal { "frac" } else { "int" };
                    let num = p
                        .value
                        .to_i64()
                        .map_or_else(|| Value::String(p.value.to_string()), Value::from);
                    json!([kind, num])
                })
                .collect();
            json!([b.threshold, b.k, pts])
        })
        .collect();
    let encoded = serde_json::to_vec(&rows).unwrap_or_default();
    format!("{:x}", Sha256::digest(encoded))
}

#[derive(Clone, Default)]
pub struct ShaveCounts {
    pub tof: BigUint,
    pub cnot: BigUint,
    pub cp: BigUint,
    pub ccp: BigUint,
    pub lin: BigUint,
    pub leaves: BigUint,
    pub comp_cp: BigUint,
    pub comp_ccp: BigUint,
    pub comp_lin: BigUint,
    pub borrowed: BigUint,
    pub masked: BigUint,
    pub adders: BigUint,
    /// Gidney adder ANDs (Toffoli-class, 4 T each).
    pub ands: BigUint,
    /// Clean qubits the widest Gidney adder holds while it runs (a maximum).
    pub adder_peak: u32,
    // Kick-form counters
    pub kick_sites: BigUint,
    pub kick_ands: BigUint,
    pub kick_regs: BTreeMap<(u32, bool), BigUint>,
    pub leaf_widths: BTreeMap<u32, BigUint>,
}

impl ShaveCounts {
    fn add_assign_scaled(&mut self, other: &Self, scale: &BigUint) {
        if scale.is_zero() {
            return;
        }
        self.tof += &other.tof * scale;
        self.cnot += &other.cnot * scale;
        self.cp += &other.cp * scale;
        self.ccp += &other.ccp * scale;
        self.lin += &other.lin * scale;
        self.leaves += &other.leaves * scale;
        self.comp_cp += &other.comp_cp * scale;
        self.comp_ccp += &other.comp_ccp * scale;
        self.comp_lin += &other.comp_lin * scale;
        self.borrowed += &other.borrowed * scale;
        self.masked += &other.masked * scale;
        self.adders += &other.adders * scale;
        self.ands += &other.ands * scale;
        self.adder_peak = self.adder_peak.max(other.adder_peak);
        self.kick_sites += &other.kick_sites * scale;
        self.kick_ands += &other.kick_ands * scale;
        for (&k, v) in &other.kick_regs {
            *self.kick_regs.entry(k).or_insert_with(BigUint::zero) += v * scale;
        }
        for (&w, v) in &other.leaf_widths {
            *self.leaf_widths.entry(w).or_insert_with(BigUint::zero) += v * scale;
        }
    }

    fn add_assign(&mut self, other: &Self) {
        self.add_assign_scaled(other, &BigUint::one());
    }
}

fn shave_row(pt: &ShavePoint, k: usize) -> Vec<BigInt> {
    let mut row = Vec::with_capacity(k);
    let mut pow = BigInt::one();
    for i in 0..k {
        row.push(pow.clone());
        if i + 1 < k {
            pow *= &pt.value;
        }
    }
    if pt.reciprocal {
        row.reverse();
    }
    row
}

fn naf_digits(v: &BigUint) -> Vec<(u32, i8)> {
    let mut out = Vec::new();
    let mut m = v.clone();
    let mut h = 0u32;
    while !m.is_zero() {
        if m.bit(0) {
            let neg = m.bit(1);
            if neg {
                out.push((h, -1));
                m += 1u32;
            } else {
                out.push((h, 1));
                m -= 1u32;
            }
        }
        m >>= 1usize;
        h += 1;
    }
    out
}

fn shave_plan(row: &[BigInt], flags: &[bool]) -> (usize, Vec<(usize, u32)>) {
    let mut uns = None;
    let mut any = None;
    for (j, v) in row.iter().enumerate() {
        if v.magnitude().is_one() {
            if any.is_none() {
                any = Some(j);
            }
            if !flags[j] && uns.is_none() {
                uns = Some(j);
            }
        }
    }
    let d = uns.or(any).unwrap_or(0);
    let mut terms = Vec::new();
    for (j, v) in row.iter().enumerate() {
        if j == d || v.is_zero() {
            continue;
        }
        for (h, _) in naf_digits(v.magnitude()) {
            terms.push((j, h));
        }
    }
    (d, terms)
}

#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
enum StaticBit {
    Wire(usize, u32),
    ExternalDirty,
}

struct SideEval {
    md: u32,
    nblocks: u32,
    borrowed: u32,
    masked: u32,
    adders: u32,
    tof: u64,
    ands: u64,
    peak: u32,
    cnot: u64,
    stat: BTreeSet<StaticBit>,
}

/// Exact per-side internal-borrow accounting (`side(wl, fl, d, terms, borrow, want_static=true)`).
/// Each term's adder pair follows the adder law (`borrow_cost::term_adders`).
fn shave_side(wl: &[u32], fl: &[bool], d: usize, terms: &[(usize, u32)], external_borrow: bool, adder: PricedAdder) -> SideEval {
    let wd = wl[d];
    let md = if external_borrow { wd } else { wd.saturating_sub(1) };
    let mut stat = BTreeSet::new();
    if external_borrow {
        stat.insert(StaticBit::ExternalDirty);
        if fl[d] && wd > 0 {
            stat.insert(StaticBit::Wire(d, wd - 1));
        }
    } else if wd > 0 {
        stat.insert(StaticBit::Wire(d, wd - 1));
    }
    let borrowed = u32::from(!external_borrow && wd > 0);
    let mut nadd = 0u32;
    let mut tof = 0u64;
    let mut ands = 0u64;
    let mut peak = 0u32;
    let mut cnot = 0u64;
    for &(j, h) in terms {
        let a = md.saturating_sub(h).min(wl[j]);
        for i in a..wl[j] {
            stat.insert(StaticBit::Wire(j, i));
        }
        if a >= 1 {
            if fl[j] && a == wl[j] {
                stat.insert(StaticBit::Wire(j, wl[j] - 1));
            }
            nadd += 1;
            let a64 = u64::from(a);
            let (t, n, q) = borrow_cost::term_adders(a, adder.is_gidney());
            tof += t;
            ands += n;
            peak = peak.max(q);
            cnot += 8 * a64 - 2;
        }
    }
    let stat_len = stat.len() as u32;
    let masked = stat_len.saturating_sub(borrowed);
    SideEval {
        md,
        nblocks: stat_len + nadd,
        borrowed,
        masked,
        adders: nadd,
        tof,
        ands,
        peak,
        cnot,
        stat,
    }
}

fn add_taps(c: &mut ShaveCounts, nblocks: u32, partners: u32, ctrl: bool, cnot_taps: bool) {
    if nblocks == 0 || partners == 0 {
        return;
    }
    let nb = u64::from(nblocks);
    let p = u64::from(partners);
    if !ctrl {
        c.cp += nb * p;
    } else if !cnot_taps {
        c.ccp += nb * p;
    } else {
        c.cp += 2 * nb * p + p;
        c.cnot += 2 * nb;
    }
    c.lin += nb + p;
}

fn kick_reg(c: &mut ShaveCounts, m: u32, s: bool, mstar: u32, mult: u64) {
    if m == 0 || mult == 0 {
        return;
    }
    if m >= mstar {
        *c.kick_regs.entry((m, s)).or_insert_with(BigUint::zero) += mult;
    } else {
        c.kick_sites += u64::from(m) * mult;
    }
}

fn kick_inst(c: &mut ShaveCounts, blocks: &[(u64, Vec<(u32, bool)>)], union: &[(u32, bool)], ctrl: bool, mstar: u32) {
    let mut any = false;
    for (n, regs) in blocks {
        if *n == 0 {
            continue;
        }
        let active: Vec<(u32, bool)> = regs.iter().copied().filter(|&(m, _)| m > 0).collect();
        if active.is_empty() {
            continue;
        }
        any = true;
        c.kick_sites += *n;
        for &(m, s) in &active {
            c.cnot += 2 * u64::from(m) * *n;
            kick_reg(c, m, s, mstar, *n);
        }
        if ctrl {
            c.kick_ands += *n;
        }
    }
    if !any {
        return;
    }
    for &(m, s) in union {
        if m > 0 {
            kick_reg(c, m, s, mstar, 1);
        }
    }
}

fn mstar_of(kick: KickForm) -> u32 {
    match kick {
        KickForm::None | KickForm::B2u | KickForm::B3 => u32::MAX,
        KickForm::B2r(0) => 14,
        KickForm::B2r(m) => m,
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum ShaveRoute {
    Bands,
    Node(usize),
}

struct PpShaveMemo<'a> {
    bands: &'a [ShaveBand],
    tree_tokens: &'a [u32],
    tree_children: &'a [Vec<usize>],
    cfg: AfNodeCfg,
    pp_cache: BTreeMap<(u32, u32, bool, bool, ShaveRoute, bool), ShaveCounts>,
    child_cache: BTreeMap<(u32, u32, bool, bool, ShaveRoute, bool, Option<u32>), ShaveCounts>,
}

impl<'a> PpShaveMemo<'a> {
    fn new(
        bands: &'a [ShaveBand],
        tree_tokens: &'a [u32],
        tree_children: &'a [Vec<usize>],
        cfg: AfNodeCfg,
    ) -> Self {
        Self {
            bands,
            tree_tokens,
            tree_children,
            cfg,
            pp_cache: BTreeMap::new(),
            child_cache: BTreeMap::new(),
        }
    }

    fn route_at(&self, pos: usize) -> ShaveRoute {
        match self.tree_tokens[pos] {
            1 => ShaveRoute::Bands,
            _ => ShaveRoute::Node(pos),
        }
    }

    fn leaf(&self, wx: u32, wz: u32, sz: bool, ctrl: bool) -> ShaveCounts {
        let mut c = ShaveCounts::default();
        if wx == 0 || wz == 0 {
            return c;
        }
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            kick_inst(&mut c, &[(u64::from(wx), vec![(wz, sz)])], &[(wz, sz)], ctrl, mstar);
        } else {
            add_taps(&mut c, wx, wz, ctrl, self.cfg.cnot_taps);
            if ctrl {
                c.lin += 1u32;
            }
        }
        c.leaves += 1u32;
        *c.leaf_widths.entry(wx.max(wz)).or_insert_with(BigUint::zero) += 1u32;
        c
    }

    fn call_child(
        &mut self,
        wx: u32,
        wz: u32,
        sx: bool,
        sz: bool,
        route: ShaveRoute,
        ctrl: bool,
        bound: Option<u32>,
    ) -> ShaveCounts {
        if wx == 0 || wz == 0 {
            return ShaveCounts::default();
        }
        let key = (wx, wz, sx, sz, route, ctrl, bound);
        if let Some(hit) = self.child_cache.get(&key) {
            return hit.clone();
        }
        let mut c = ShaveCounts::default();
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            if !sx && !sz {
                let mut blocks = Vec::new();
                let mut union = Vec::new();
                if wz > 1 {
                    blocks.push((1, vec![(wz - 1, false)]));
                    union.push((wz - 1, false));
                }
                if wx > 1 {
                    blocks.push((1, vec![(wx - 1, false)]));
                    union.push((wx - 1, false));
                }
                kick_inst(&mut c, &blocks, &union, ctrl, mstar);
            } else if !sx {
                kick_inst(&mut c, &[(1, vec![(wz, true)])], &[(wz, true)], ctrl, mstar);
            } else if !sz {
                kick_inst(&mut c, &[(1, vec![(wx, true)])], &[(wx, true)], ctrl, mstar);
            }
        } else if !sx && !sz {
            let mut comp = ShaveCounts::default();
            if !ctrl || !self.cfg.cnot_taps {
                add_taps(&mut comp, 1, wz.saturating_sub(1), ctrl, self.cfg.cnot_taps);
                add_taps(&mut comp, 1, wx.saturating_sub(1), ctrl, self.cfg.cnot_taps);
            } else {
                let nb = u64::from(wz > 1) + u64::from(wx > 1);
                let pw = u64::from(wz.saturating_sub(1)) + u64::from(wx.saturating_sub(1));
                comp.cp += 3 * pw;
                comp.cnot += 2 * nb;
            }
            c.comp_cp += &comp.cp;
            c.comp_ccp += &comp.ccp;
            c.comp_lin += &comp.lin;
            c.add_assign(&comp);
        } else if !sx {
            let mut comp = ShaveCounts::default();
            add_taps(&mut comp, 1, wz, ctrl, self.cfg.cnot_taps);
            c.comp_cp += &comp.cp;
            c.comp_ccp += &comp.ccp;
            c.comp_lin += &comp.lin;
            c.add_assign(&comp);
        } else if !sz {
            let mut comp = ShaveCounts::default();
            add_taps(&mut comp, 1, wx, ctrl, self.cfg.cnot_taps);
            c.comp_cp += &comp.cp;
            c.comp_ccp += &comp.ccp;
            c.comp_lin += &comp.lin;
            c.add_assign(&comp);
        }
        let body = if bound.is_some_and(|b| wx.max(wz) >= b) {
            self.leaf(wx, wz, true, ctrl)
        } else {
            self.pp(wx, wz, true, true, route, ctrl)
        };
        c.add_assign(&body);
        self.child_cache.insert(key, c.clone());
        c
    }

    fn pp(&mut self, wx: u32, wz: u32, sx: bool, sz: bool, route: ShaveRoute, ctrl: bool) -> ShaveCounts {
        if wx == 0 || wz == 0 {
            return ShaveCounts::default();
        }
        let key = (wx, wz, sx, sz, route, ctrl);
        if let Some(hit) = self.pp_cache.get(&key) {
            return hit.clone();
        }
        let (band_idx, explicit_pos) = match route {
            ShaveRoute::Bands => {
                let n = u64::from(wx.max(wz));
                let found = self.bands.iter().position(|b| b.threshold <= n);
                (found, None)
            }
            ShaveRoute::Node(pos) => match self.tree_tokens[pos] {
                0 => (None, Some(pos)),
                2 => (Some(self.tree_tokens[pos + 1] as usize), Some(pos)),
                _ => (None, None),
            },
        };
        let Some(bi) = band_idx else {
            let res = self.leaf(wx, wz, sz, ctrl);
            self.pp_cache.insert(key, res.clone());
            return res;
        };
        let band = &self.bands[bi];
        let k = band.k;
        let kx = band.kx;
        let kz = band.kz;
        let (w_low_x, w_low_z) = if band.asymmetric {
            (wx / kx, wz / kz)
        } else {
            let w_low = (wx / k).min(wz / k);
            (w_low, w_low)
        };
        if w_low_x == 0 || w_low_z == 0 {
            let res = self.leaf(wx, wz, sz, ctrl);
            self.pp_cache.insert(key, res.clone());
            return res;
        }
        let kxu = kx as usize;
        let kzu = kz as usize;
        let mut xl = vec![w_low_x; kxu];
        xl[kxu - 1] = wx - (kx - 1) * w_low_x;
        let mut fx = vec![false; kxu];
        fx[kxu - 1] = sx;
        let mut zl = vec![w_low_z; kzu];
        zl[kzu - 1] = wz - (kz - 1) * w_low_z;
        let mut fz = vec![false; kzu];
        fz[kzu - 1] = sz;

        let mut c = ShaveCounts::default();
        let merge = self.cfg.tap_merge && self.cfg.kick_form == KickForm::None;
        if merge {
            // Node-level static x-tap merging.
            let mut blocks: BTreeMap<StaticBit, BTreeSet<(usize, u32)>> = BTreeMap::new();
            let mut zall: BTreeSet<(usize, u32)> = BTreeSet::new();
            for pt in &band.points {
                let rx = shave_row(pt, kxu);
                let rz = shave_row(pt, kzu);
                let supp_x: Vec<usize> = rx.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
                let supp_z: Vec<usize> = rz.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
                if supp_x.len() < 2 && supp_z.len() < 2 {
                    continue;
                }
                let (d, terms) = shave_plan(&rx, &fx);
                let sx_eval = shave_side(&xl, &fx, d, &terms, self.cfg.external_borrow, self.cfg.adder);
                let mut partners = BTreeSet::new();
                for &j in &supp_z {
                    for q in 0..zl[j] {
                        partners.insert((j, q));
                        zall.insert((j, q));
                    }
                }
                for bit in sx_eval.stat {
                    blocks.entry(bit).or_default().extend(partners.iter().copied());
                }
            }
            let ntaps: u64 = blocks.values().map(|s| s.len() as u64).sum();
            let nb = blocks.len() as u64;
            let nz = zall.len() as u64;
            if !ctrl {
                c.cp += ntaps;
            } else if !self.cfg.cnot_taps {
                c.ccp += ntaps;
            } else {
                c.cp += 2 * ntaps + nz;
                c.cnot += 2 * nb;
            }
            if nb > 0 && nz > 0 {
                c.lin += nb + nz;
            }
        }

        let bound = Some(wx.max(wz));
        let pts_len = band.points.len();
        for p_idx in 0..pts_len {
            let pt = &self.bands[bi].points[p_idx];
            let rx = shave_row(pt, kxu);
            let rz = shave_row(pt, kzu);
            let child_route = match explicit_pos {
                None => ShaveRoute::Bands,
                Some(pos) => self.route_at(self.tree_children[pos][p_idx]),
            };
            let part = self.eval_pp_rows(&rx, &rz, &xl, &fx, &zl, &fz, child_route, ctrl, merge, bound);
            c.add_assign(&part);
        }
        self.pp_cache.insert(key, c.clone());
        c
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_pp_rows(
        &mut self,
        rx: &[BigInt],
        rz: &[BigInt],
        xl: &[u32],
        fx: &[bool],
        zl: &[u32],
        fz: &[bool],
        route: ShaveRoute,
        ctrl: bool,
        merge: bool,
        bound: Option<u32>,
    ) -> ShaveCounts {
        let supp_x: Vec<usize> = rx.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
        let supp_z: Vec<usize> = rz.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
        if supp_x.len() == 1 && supp_z.len() == 1 {
            let jx = supp_x[0];
            let jz = supp_z[0];
            return self.call_child(xl[jx], zl[jz], fx[jx], fz[jz], route, ctrl, bound);
        }
        let mut c = ShaveCounts::default();
        let (dx, tx) = shave_plan(rx, fx);
        let sx = shave_side(xl, fx, dx, &tx, self.cfg.external_borrow, self.cfg.adder);
        let z_width: u32 = supp_z.iter().map(|&j| zl[j]).sum();
        c.tof += sx.tof;
        c.ands += sx.ands;
        c.adder_peak = c.adder_peak.max(sx.peak);
        c.cnot += sx.cnot;
        c.borrowed += sx.borrowed;
        c.masked += sx.masked;
        c.adders += sx.adders;
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            let zregs: Vec<(u32, bool)> = supp_z.iter().map(|&j| (zl[j], fz[j])).collect();
            kick_inst(&mut c, &[(u64::from(sx.nblocks), zregs.clone())], &zregs, ctrl, mstar);
        } else if !merge {
            add_taps(&mut c, sx.nblocks, z_width, ctrl, self.cfg.cnot_taps);
        } else {
            let nadd = u64::from(sx.adders);
            let p = u64::from(z_width);
            if !ctrl {
                c.cp += nadd * p;
            } else if !self.cfg.cnot_taps {
                c.ccp += nadd * p;
            } else {
                c.cp += 2 * nadd * p;
                if p > 0 {
                    c.cnot += 2 * nadd;
                }
            }
            if nadd > 0 && p > 0 {
                c.lin += nadd;
            }
        }
        let (dz, tz) = shave_plan(rz, fz);
        let sz = shave_side(zl, fz, dz, &tz, self.cfg.external_borrow, self.cfg.adder);
        c.tof += sz.tof;
        c.ands += sz.ands;
        c.adder_peak = c.adder_peak.max(sz.peak);
        c.cnot += sz.cnot;
        c.borrowed += sz.borrowed;
        c.masked += sz.masked;
        c.adders += sz.adders;
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            kick_inst(&mut c, &[(u64::from(sz.nblocks), vec![(sx.md, false)])], &[(sx.md, false)], ctrl, mstar);
        } else {
            add_taps(&mut c, sz.nblocks, sx.md, ctrl, self.cfg.cnot_taps);
        }
        let child = self.call_child(sx.md, sz.md, false, false, route, ctrl, bound);
        c.add_assign(&child);
        c
    }

    /// Evaluate a PTP slice where x is already a residue `mdx` and z is a row `r` over `(zl, fz)`.
    fn eval_slice_reg_row(
        &mut self,
        mdx: u32,
        r: &[BigInt],
        zl: &[u32],
        fz: &[bool],
        ctrl: bool,
    ) -> ShaveCounts {
        let supp: Vec<usize> = r.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
        if supp.len() == 1 {
            let j = supp[0];
            return self.call_child(mdx, zl[j], false, fz[j], self.slice_root(), ctrl, None);
        }
        let mut c = ShaveCounts::default();
        let (dz, tz) = shave_plan(r, fz);
        let sz = shave_side(zl, fz, dz, &tz, self.cfg.external_borrow, self.cfg.adder);
        c.tof += sz.tof;
        c.ands += sz.ands;
        c.adder_peak = c.adder_peak.max(sz.peak);
        c.cnot += sz.cnot;
        c.borrowed += sz.borrowed;
        c.masked += sz.masked;
        c.adders += sz.adders;
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            kick_inst(&mut c, &[(u64::from(sz.nblocks), vec![(mdx, false)])], &[(mdx, false)], ctrl, mstar);
        } else {
            add_taps(&mut c, sz.nblocks, mdx, ctrl, self.cfg.cnot_taps);
        }
        let child = self.call_child(mdx, sz.md, false, false, self.slice_root(), ctrl, None);
        c.add_assign(&child);
        c
    }

    fn slice_root(&self) -> ShaveRoute {
        if self.tree_tokens.is_empty() {
            ShaveRoute::Bands
        } else {
            self.route_at(0)
        }
    }
}

/// Each adaptive-B3 kick site is certified to 1/B3_SITE_ALLOWANCE_DEN, and a
/// run's sites share delta/2 (the union bound is the only certified bound).
/// The figure is the standalone atlas descriptor's (`b3_atlas::ATLASES[0]`).
pub const B3_SITE_ALLOWANCE_DEN: u64 = b3_atlas::ATLASES[0].allowance_den as u64;

thread_local! {
    static REFUSAL_FACTS: std::cell::RefCell<Option<Value>> = const { std::cell::RefCell::new(None) };
}

/// The figures behind the last `kick_b3_atlas` refusal on this thread.
pub fn take_refusal_facts() -> Option<Value> {
    REFUSAL_FACTS.with(|cell| cell.borrow_mut().take())
}

/// The run's delta as `(num, den)`; the default is 1e-2.
fn delta_of(cfg: AfNodeCfg) -> (BigUint, BigUint) {
    let (n, d) = cfg.delta.unwrap_or((1, 100));
    (BigUint::from(n), BigUint::from(d))
}

/// The B2r rounding claim as `(num, den)`; defaults to `delta / 4`.
fn claim_of(cfg: AfNodeCfg) -> (BigUint, BigUint) {
    if let Some((n, d)) = cfg.claim {
        (BigUint::from(n), BigUint::from(d))
    } else {
        let (dn, dd) = delta_of(cfg);
        (dn, dd * 4u32)
    }
}

/// The most adaptive-B3 sites whose certified losses, weighted by the active
/// budget rule, stay strictly below delta/2: `sites / B3_SITE_ALLOWANCE_DEN`
/// times the half-diamond weight is below delta/2 (2_249_999_999 at
/// delta = 1e-2, where the weight is one half).
pub fn b3_max_sites(delta_num: &BigUint, delta_den: &BigUint) -> BigUint {
    let w = BudgetRule::ACTIVE.weight(ErrorUnit::HalfDiamond);
    let num = BigUint::from(B3_SITE_ALLOWANCE_DEN) * delta_num * w.den;
    let den = delta_den * 2u32 * w.num;
    if num.is_zero() {
        return BigUint::zero();
    }
    (&num + &den - 1u32) / &den - 1u32
}

fn kick_b2_width(sites: &BigUint, cfg: AfNodeCfg) -> Outcome<u64> {
    // pi_up * sites / 2^b <= delta/4
    //   <=>  4 * delta_den * pi_up_num * sites <= 10^29 * delta_num * 2^b
    // (400 * pi_up_num * sites <= 10^29 * 2^b at delta = 1e-2).
    let (dn, dd) = delta_of(cfg);
    let pi_num = BigUint::from(314159265358979323846264338328u128);
    let den = BigUint::from(10u32).pow(29) * dn;
    let lhs = &pi_num * (dd * 4u32) * sites;
    (4..=256u64)
        .find(|&b| lhs <= (&den << (b as usize)))
        .ok_or(Error::Limit("kick_b2_width"))
}

/// Ross-Selinger T per rotation of the catalyst preparation, whose `slots`
/// rotations share delta/4 (0.0025 at delta = 1e-2).
fn kick_prep_rate(slots: u64, cfg: AfNodeCfg) -> f64 {
    let share = match cfg.delta {
        None => 0.0025,
        Some((n, d)) => n as f64 / (4.0 * d as f64),
    };
    (3.075 * ((slots as f64) / share).log2() + 0.86).max(1.0)
}

/// Exact AF-B2r gadget functions (`site_T`, `tariffs::cma_rows`, `G_of`, `units_star`, `mstar_for`).
fn site_t(w: u64) -> u64 {
    4 * w.saturating_sub(3) + 1
}

fn g_of(m: u32, signed: bool, g: u64) -> u64 {
    u64::from(m)
        .saturating_sub(if signed { 2 } else { 1 })
        .saturating_sub(g)
}

fn reg_t(m: u32, signed: bool, w: u64, g: u64) -> u64 {
    4 * tariffs::cma_rows(w, g_of(m, signed, g))
}

fn mstar_for(w: u64, g: u64) -> u32 {
    for m in 1..4096u32 {
        let st = u64::from(m) * site_t(w);
        if reg_t(m, false, w, g) < st && reg_t(m, true, w, g) < st {
            return m;
        }
    }
    u32::MAX
}

fn rounding_b2r_fits(
    sites: &BigUint,
    regs: &BTreeMap<(u32, bool), BigUint>,
    w: u64,
    g: u64,
    claim_num: &BigUint,
    claim_den: &BigUint,
) -> bool {
    // 2 * units = SITE + sum(n * (2^(e + 1) + 2 * ((G + 1) / 2))), exact integer!
    let mut twice_units = sites.clone();
    for (&(m, signed), count) in regs {
        if count.is_zero() {
            continue;
        }
        let g_big = g_of(m, signed, g);
        let e_plus_1 = (i64::from(m) - if signed { 2 } else { 1 } - g_big as i64 + 1) as usize;
        let term = (BigUint::one() << e_plus_1) + BigUint::from(2 * ((g_big + 1) / 2));
        twice_units += count * term;
    }
    let pi_num = BigUint::from(314159265358979323846264338328u128);
    let ten29 = BigUint::from(10u32).pow(29);
    let lhs = &pi_num * &twice_units * claim_den;
    let rhs = (&ten29 * claim_num) << (w as usize);
    lhs <= rhs
}

fn phase_t_b2r(sites: &BigUint, regs: &BTreeMap<(u32, bool), BigUint>, w: u64, g: u64) -> BigUint {
    let mut total = sites * site_t(w);
    for (&(m, signed), count) in regs {
        if !count.is_zero() {
            total += count * reg_t(m, signed, w, g);
        }
    }
    total
}

struct B2rChoice {
    w: u64,
    g: u64,
    mstar: u32,
}

/// Exact AF-B2r gradient width selector (`choose_b2r`).
fn choose_b2r<T>(
    declared: u32,
    claim_num: &BigUint,
    claim_den: &BigUint,
    mut eval: impl FnMut(u32) -> (ShaveCounts, ShaveCounts, T),
) -> Outcome<(B2rChoice, ShaveCounts, ShaveCounts, T)> {
    let mut cache: BTreeMap<u32, (ShaveCounts, ShaveCounts, T)> = BTreeMap::new();
    let mut best: Option<(BigUint, u64, u64, u32)> = None;
    for g in 0..=4u64 {
        for w in 4..=256u64 {
            let ms = if declared > 0 {
                declared
            } else {
                mstar_for(w, g)
            };
            let entry = cache.entry(ms).or_insert_with(|| eval(ms));
            let sites = &entry.0.kick_sites + &entry.1.kick_sites;
            let mut regs = entry.0.kick_regs.clone();
            for (&k, v) in &entry.1.kick_regs {
                *regs.entry(k).or_insert_with(BigUint::zero) += v;
            }
            if rounding_b2r_fits(&sites, &regs, w, g, claim_num, claim_den) {
                let tof = &entry.0.tof + &entry.1.tof;
                let ands = &entry.0.kick_ands + &entry.1.kick_ands;
                let adds = &entry.0.ands + &entry.1.ands;
                let base_t = (&tof + &adds + &ands * 2u32) * 4u32;
                let obj = phase_t_b2r(&sites, &regs, w, g) + base_t;
                if best.as_ref().is_none_or(|(old, ..)| obj < *old) {
                    best = Some((obj, w, g, ms));
                }
                break;
            }
        }
    }
    let (_, w, g, ms) = best.ok_or(Error::Refused("kick_b2r_budget"))?;
    let (primary, slices, extra) = cache.remove(&ms).ok_or(Error::Disagreement)?;
    Ok((B2rChoice { w, g, mstar: ms }, primary, slices, extra))
}

fn finalize_shave_receipt(
    primary: &ShaveCounts,
    slices: &ShaveCounts,
    base_q: u64,
    cfg: AfNodeCfg,
    b2r_choice: Option<&B2rChoice>,
    triple: bool,
    has_tree: bool,
    control_wires: u32,
    masked: bool,
    widths: &[u32],
    slice_meta: Option<Value>,
) -> Outcome<Value> {
    // A Gidney adder's carries (or a Cuccaro adder's 1-qubit Toffoli helper) are
    // clean qubits live only while the adder runs, so the widest one adds to the
    // board's live peak; under a kick form its carries (or B3 probe) are idle
    // during the node's additions and lend that helper.
    let adder_q = u64::from(primary.adder_peak.max(slices.adder_peak));
    let dirty_q = u64::from(cfg.external_borrow) + adder_q;
    let adder_ands = &primary.ands + &slices.ands;
    let ctrl_q = if control_wires > 0 {
        u64::from(control_wires) + u64::from(control_wires.saturating_sub(1)) + if masked {
            u64::from(widths.iter().copied().min().unwrap_or(0))
        } else {
            u64::from(triple || cfg.kick_form != KickForm::None)
        }
    } else {
        0
    };

    if cfg.kick_form != KickForm::None {
        let tof = &primary.tof + &slices.tof;
        let cnot = &primary.cnot + &slices.cnot;
        let kick_ands = &primary.kick_ands + &slices.kick_ands;
        // A controlled block's `and` form puts `t = c AND b` on one clean
        // transient. With no control register the board has no idle qubit to
        // host it, so it is a fresh qubit beside the catalyst and its carries
        // (ForShor `PTPKick.layout`: Q = 3n + 1 + |cat| + |car|). A controlled
        // run already counts it in `ctrl_q`.
        let transient_q = u64::from(control_wires == 0 && !kick_ands.is_zero());
        let total_sites = &primary.kick_sites + &slices.kick_sites;
        let base_tof = &tof + &kick_ands * 2u32;
        let base_t = (&base_tof + &adder_ands) * 4u32;
        let borrow_q = u64::from(cfg.external_borrow);
        let (q_total, t_total, t_kind, kick_block) = match cfg.kick_form {
            KickForm::B2u => {
                let b = if total_sites.is_zero() {
                    4
                } else {
                    kick_b2_width(&total_sites, cfg)?
                };
                let slots = b - 3;
                let phase_t = &total_sites * site_t(b);
                let prep_rate = kick_prep_rate(slots, cfg);
                let prep_t = (slots as f64) * prep_rate + 1.0;
                let t = (&base_t + &phase_t).to_f64().unwrap_or(f64::INFINITY) + prep_t;
                let q = base_q + borrow_q + ctrl_q + slots + (transient_q + slots).max(adder_q);
                (
                    q,
                    t,
                    if t.is_finite() { "FIT" } else { "FIT_OVERFLOW" },
                    json!({
                        "form": "b2u", "W": b, "catalyst": slots, "carries": slots,
                        "sites": big_to_json(&total_sites), "phase_T": big_to_json(&phase_t),
                        "prep_T": prep_t, "kick_ands": big_to_json(&kick_ands), "transient": transient_q
                    }),
                )
            }
            KickForm::B2r(_) => {
                let chosen = b2r_choice.ok_or(Error::Disagreement)?;
                let mut reg_map = primary.kick_regs.clone();
                for (&k, v) in &slices.kick_regs {
                    *reg_map.entry(k).or_insert_with(BigUint::zero) += v;
                }
                let w = chosen.w;
                let g = chosen.g;
                let phase_t = phase_t_b2r(&total_sites, &reg_map, w, g);
                let site_t_total = &total_sites * site_t(w);
                let reg_t = &phase_t - &site_t_total;
                let reg_kicks: BigUint = reg_map.values().sum();
                let prep_rate = kick_prep_rate(w - 3, cfg);
                let prep_t = ((w - 3) as f64) * prep_rate + 1.0;
                let t = (&base_t + &phase_t).to_f64().unwrap_or(f64::INFINITY) + prep_t;
                let carries = if reg_map.is_empty() { w - 3 } else { w - 2 };
                let q = base_q + borrow_q + ctrl_q + w + (transient_q + carries).max(adder_q);
                (
                    q,
                    t,
                    if t.is_finite() { "FIT" } else { "FIT_OVERFLOW" },
                    json!({
                        "form": "b2r", "mstar": chosen.mstar,
                        "W": w, "g": g, "catalyst": w, "carries": carries,
                        "sites": big_to_json(&total_sites),
                        "reg_kicks": big_to_json(&reg_kicks),
                        "phase_T": big_to_json(&phase_t),
                        "reg_T": big_to_json(&reg_t),
                        "prep_T": prep_t, "kick_ands": big_to_json(&kick_ands), "transient": transient_q
                    }),
                )
            }
            KickForm::B3 => {
                // Each site's certified loss is the atlas descriptor's; the sites'
                // union bound must fit delta/2.
                let (dn, dd) = delta_of(cfg);
                let max_sites = b3_max_sites(&dn, &dd);
                if total_sites > max_sites {
                    let required_ppb = (&total_sites * 1_000_000_000u64
                        + (b3_atlas::ATLASES[0].allowance_den - 1))
                        / b3_atlas::ATLASES[0].allowance_den;
                    REFUSAL_FACTS.with(|cell| {
                        *cell.borrow_mut() = Some(json!({
                            "kick_sites": big_to_json(&total_sites),
                            "atlas_max_sites": big_to_json(&max_sites),
                            "required_ppb": big_to_json(&required_ppb)
                        }))
                    });
                    return Err(Error::Refused("kick_b3_atlas"));
                }
                // Expected T = base_T + SITE * (the atlas's per-site T), rounded up once.
                let atlas = &b3_atlas::ATLASES[0];
                let phase_t = (&total_sites * atlas.t_num + (atlas.t_den - 1)) / atlas.t_den;
                let t = (&base_t + &phase_t).to_f64().unwrap_or(f64::INFINITY);
                let q = base_q + borrow_q + ctrl_q + (transient_q + 1).max(adder_q);
                (
                    q,
                    t,
                    if t.is_finite() { "EXPECTED" } else { "FIT_OVERFLOW" },
                    json!({
                        "form": "b3", "sites": big_to_json(&total_sites),
                        "kick_ands": big_to_json(&kick_ands), "transient": transient_q,
                        "per_site_expected_T": atlas.t_num as f64 / atlas.t_den as f64,
                        "per_site_expected_T_exact": format!("{}/{}", atlas.t_num, atlas.t_den), "phase_T": big_to_json(&phase_t),
                        "probe_qubits": 1, "atlas_max_sites": big_to_json(&max_sites),
                        "error_unit": "half_diamond",
                        "site_allowance": format!("1/{}", atlas.allowance_den)
                    }),
                )
            }
            KickForm::None => unreachable!(),
        };
        let mut out = json!({
            "basis": "legacy_internal_borrow_kick",
            "Q": q_total,
            "T": t_total,
            "T_kind": t_kind,
            "T_label": t_kind,
            "base": big_to_json(&base_t),
            "widths": widths,
            "controlled": control_wires > 0,
            "control_wires": control_wires,
            "masked": masked,
            "leaf_calls": big_to_json(&primary.leaves),
            "counts": {
                "and": big_to_json(&(&kick_ands + &adder_ands)),
                "toffoli": big_to_json(&base_tof),
                "cswap": 0, "t": 0, "rotation": 0,
                "clifford": big_to_json(&cnot),
                "measurement": 0,
                "cnot": big_to_json(&cnot)
            },
            "node_options": {
                "tap_merge": cfg.tap_merge,
                "cnot_taps": cfg.cnot_taps,
                "external_borrow": cfg.external_borrow,
                "kick_form": kick_block["form"]
            },
            "kick": kick_block,
            "scope": {
                "model": if triple { "shave-site-ptp/v1" } else { "shave-site/v1" },
                "route": if triple && has_tree { "PTP tree" } else if triple { "PTP bands" } else if has_tree { "PP tree" } else { "PP bands" },
                "borrow": if cfg.external_borrow { "external" } else { "internal" },
                "controlledTaps": if cfg.cnot_taps { "cnot" } else { "ccp" },
                "tapMerging": cfg.tap_merge,
                "kickForm": kick_block["form"]
            }
        });
        if let Some(sm) = slice_meta {
            out["slices"] = sm;
        }
        return Ok(out);
    }

    let tof = &primary.tof + &slices.tof;
    let cnot = &primary.cnot + &slices.cnot;
    let cp = &primary.cp + &slices.cp;
    let ccp = &primary.ccp + &slices.ccp;
    let toffoli = &tof + &ccp * 2u32;
    let clifford = &cnot + (&cp + &ccp) * 2u32;
    let rotations = &cp * 3u32 + &ccp * 5u32;
    let base = (&toffoli + &adder_ands) * 4u32;
    let r = rotations.to_f64().ok_or(Error::Limit("fit_range"))?;
    let eps = 0.005 / r.max(1.0);
    let rate = (3.075 * (1.0 / eps).log2() + 0.86).max(1.0);
    let t = base.to_f64().ok_or(Error::Limit("fit_range"))? + r * rate;
    let t_kind = if t.is_finite() { "FIT" } else { "FIT_OVERFLOW" };
    let mut out = json!({
        "basis": "legacy_internal_borrow",
        "Q": base_q + dirty_q + ctrl_q,
        "T": t,
        "T_kind": t_kind,
        "T_label": t_kind,
        "base": big_to_json(&base),
        "rotation_eps": eps,
        "ts_per_rotation": rate,
        "widths": widths,
        "controlled": control_wires > 0,
        "control_wires": control_wires,
        "masked": masked,
        "counts": {
            "and": big_to_json(&adder_ands),
            "toffoli": big_to_json(&toffoli),
            "cswap": 0, "t": 0,
            "rotation": big_to_json(&rotations),
            "clifford": big_to_json(&clifford),
            "measurement": 0,
            "cnot": big_to_json(&clifford)
        },
        "leaf_calls": big_to_json(&primary.leaves),
        "primitive_census": {
            "TOF": big_to_json(&tof),
            "AND": big_to_json(&adder_ands),
            "CNOT": big_to_json(&cnot),
            "CP": big_to_json(&cp),
            "CCP": big_to_json(&ccp),
            "LIN": big_to_json(&(&primary.lin + &slices.lin)),
            "NL": big_to_json(&(&primary.leaves + &slices.leaves))
        },
        "compensation": {
            "CP": big_to_json(&(&primary.comp_cp + &slices.comp_cp)),
            "CCP": big_to_json(&(&primary.comp_ccp + &slices.comp_ccp)),
            "LIN": big_to_json(&(&primary.comp_lin + &slices.comp_lin))
        },
        "internal_borrow": {
            "borrowed_bits": big_to_json(&(&primary.borrowed + &slices.borrowed)),
            "masked_source_bits": big_to_json(&(&primary.masked + &slices.masked)),
            "adders_with_cleanup": big_to_json(&(&primary.adders + &slices.adders))
        },
        "node_options": {
            "tap_merge": cfg.tap_merge,
            "cnot_taps": cfg.cnot_taps,
            "external_borrow": cfg.external_borrow,
            "kick_form": "none"
        },
        "scope": {
            "model": if triple { "shave-site-ptp/v1" } else { "shave-site/v1" },
            "route": if triple && has_tree { "PTP tree" } else if triple { "PTP bands" } else if has_tree { "PP tree" } else { "PP bands" },
            "delta": 0.01,
            "currency": "lean",
            "borrow": if cfg.external_borrow { "external" } else { "internal" },
            "controlledTaps": if cfg.cnot_taps { "cnot" } else { "ccp" },
            "tapMerging": cfg.tap_merge,
            "leaf_calls": "primary only"
        }
    });
    if let Some(sm) = slice_meta {
        out["slices"] = sm;
    }
    Ok(out)
}

fn build_shave_extended(
    req: &Request,
    tables: &[Rc<Table>],
    thresholds: &[u64],
    tree_tokens: Option<&[u32]>,
    root_widths: &[u32],
    control_wires: u32,
    cfg: AfNodeCfg,
    slice_compiled: Option<(&[ShaveBand], &[u32], String, String)>,
) -> Outcome<Value> {
    let triple = req.triple();
    let radices: Vec<(u8, u8, u8)> = tables.iter().map(|t| (t.kx, t.ky, t.kz)).collect();
    let (tree_children, _, _) = if let Some(toks) = tree_tokens {
        parse_tree_nodes_radices(&radices, toks, triple)?
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    let shave_bands: Vec<ShaveBand> = tables
        .iter()
        .zip(thresholds)
        .map(|(t, &th)| ShaveBand::from_table(t, th))
        .collect();
    let toks = tree_tokens.unwrap_or(&[]);
    let root_route = if toks.is_empty() || toks[0] == 1 {
        ShaveRoute::Bands
    } else {
        ShaveRoute::Node(0)
    };
    let base_q: u64 = root_widths.iter().map(|&w| u64::from(w)).sum();

    if !triple {
        let ctrl = control_wires > 0 && !req.masked;
        let eval_pp_once = |run_cfg: AfNodeCfg| -> (ShaveCounts, ShaveCounts, ()) {
            let mut memo = PpShaveMemo::new(&shave_bands, toks, &tree_children, run_cfg);
            let mut primary = memo.pp(root_widths[0], root_widths[1], true, true, root_route, ctrl);
            if control_wires > 0 {
                let red = u64::from(control_wires.saturating_sub(1));
                if req.masked {
                    let min_w = u64::from(root_widths[0].min(root_widths[1]));
                    primary.tof += 2 * (red + min_w);
                } else {
                    primary.tof += 2 * red;
                }
            }
            (primary, ShaveCounts::default(), ())
        };
        let (b2r_choice, primary, slices) = match cfg.kick_form {
            KickForm::B2r(declared) => {
                let (cn, cd) = claim_of(cfg);
                let (ch, p, s, _) = choose_b2r(
                    declared,
                    &cn,
                    &cd,
                    |ms| {
                        eval_pp_once(AfNodeCfg {
                            kick_form: KickForm::B2r(ms),
                            ..cfg
                        })
                    },
                )?;
                (Some(ch), p, s)
            }
            _ => {
                let (p, s, _) = eval_pp_once(cfg);
                (None, p, s)
            }
        };
        let resources = finalize_shave_receipt(
            &primary,
            &slices,
            base_q,
            cfg,
            b2r_choice.as_ref(),
            false,
            tree_tokens.is_some(),
            control_wires,
            req.masked,
            root_widths,
            None,
        )?;
        let nodes: Vec<(u32, i32, u32, Value)> = if primary.leaf_widths.is_empty() {
            vec![(
                root_widths[0].max(root_widths[1]),
                -1i32,
                0u32,
                big_to_json(&primary.leaves),
            )]
        } else {
            primary
                .leaf_widths
                .iter()
                .map(|(&w, cnt)| (w, -1i32, 0u32, big_to_json(cnt)))
                .collect()
        };
        return Ok(json!({
            "nodes": nodes,
            "graph": [{"width": root_widths[0].max(root_widths[1]), "widths": root_widths, "signed": true, "band": null, "common": 0, "children": []}],
            "calls": primary.leaves.to_string(),
            "resources": resources
        }));
    }

    // PTP shave (supports custom slice_policy, unequal widths & controlled/masked,
    // PTP recursion tree, and node options).
    let default_slices = ShaveBand::af_pp_2048();
    let (slice_bands, slice_toks, slice_name, slice_digest) = match slice_compiled {
        Some((sb, st, name, dig)) => (sb, st, name, dig),
        None => (
            default_slices.as_slice(),
            &[][..],
            "AfPp2048".to_owned(),
            canonical_slice_digest(&default_slices),
        ),
    };
    let slice_radices: Vec<(u8, u8, u8)> = slice_bands
        .iter()
        .map(|b| (b.kx as u8, b.ky as u8, b.kz as u8))
        .collect();
    let (slice_children, _, _) = if !slice_toks.is_empty() {
        parse_tree_nodes_radices(&slice_radices, slice_toks, false)?
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    let ctrl_ptp = control_wires > 0 && !req.masked;

    struct PtpExtra {
        per_axis: BigUint,
        empty_per_axis: BigUint,
        slice_roots: BTreeMap<u32, BigUint>,
        grouped_nodes: BTreeMap<(u32, i32, u32), BigUint>,
        total_calls: BigUint,
    }

    let eval_ptp_once = |run_cfg: AfNodeCfg| -> (ShaveCounts, ShaveCounts, PtpExtra) {
        let mut slice_memo = PpShaveMemo::new(slice_bands, slice_toks, &slice_children, run_cfg);
        type PtpKey = (u32, u32, u32, bool, bool, bool, ShaveRoute);
        let mut pending: BTreeMap<(u32, PtpKey), BigUint> = BTreeMap::new();
        let root_key: PtpKey = (
            root_widths[0],
            root_widths[1],
            root_widths[2],
            true,
            true,
            true,
            root_route,
        );
        pending.insert(
            (root_widths.iter().copied().max().unwrap_or(0), root_key),
            BigUint::one(),
        );

        let mut primary = ShaveCounts::default();
        let mut slices = ShaveCounts::default();
        let mut per_axis = BigUint::zero();
        let mut empty_per_axis = BigUint::zero();
        let mut slice_roots: BTreeMap<u32, BigUint> = BTreeMap::new();
        let mut grouped_nodes: BTreeMap<(u32, i32, u32), BigUint> = BTreeMap::new();
        let mut total_calls = BigUint::zero();

        while let Some((max_w, (wx, wy, wz, fx, fy, fz, route))) =
            pending.keys().next_back().cloned()
        {
            let calls = pending
                .remove(&(max_w, (wx, wy, wz, fx, fy, fz, route)))
                .unwrap();
            if wx == 0 || wy == 0 || wz == 0 {
                continue;
            }
            total_calls += &calls;
            let (selected, explicit_pos) = match route {
                ShaveRoute::Bands => (dispatch::select(thresholds, u64::from(max_w)), None),
                ShaveRoute::Node(pos) => match toks[pos] {
                    0 => (None, Some(pos)),
                    2 => (Some(toks[pos + 1] as usize), Some(pos)),
                    _ => (None, None),
                },
            };
            let min_w = wx.min(wy).min(wz);
            let valid_band = selected.filter(|&bi| {
                let sb = &shave_bands[bi];
                if sb.asymmetric {
                    wx >= sb.kx && wy >= sb.ky && wz >= sb.kz
                } else {
                    min_w >= sb.k
                }
            });
            let Some(bi) = valid_band else {
                let (x64, y64, z64) = (u64::from(wx), u64::from(wy), u64::from(wz));
                let grid_phases = x64 * y64 * z64 + x64 * z64 + y64 * z64;
                let grid_cnot = 2 * x64 * y64;
                if run_cfg.kick_form != KickForm::None {
                    // Exact 3-operand leaf decomposition: wx*wy*(1 x Z) + (X x Z) + (Y x Z) + 2*wx*wy CNOT.
                    let mstar = mstar_of(run_cfg.kick_form);
                    let mut one_leaf = ShaveCounts::default();
                    kick_inst(&mut one_leaf, &[(1, vec![(wz, fz)])], &[(wz, fz)], ctrl_ptp, mstar);
                    let mut leaf3 = ShaveCounts::default();
                    leaf3.add_assign_scaled(&one_leaf, &BigUint::from(x64 * y64));
                    leaf3.cnot += grid_cnot;
                    kick_inst(&mut leaf3, &[(x64, vec![(wz, fz)])], &[(wz, fz)], ctrl_ptp, mstar);
                    kick_inst(&mut leaf3, &[(y64, vec![(wz, fz)])], &[(wz, fz)], ctrl_ptp, mstar);
                    primary.add_assign_scaled(&leaf3, &calls);
                } else if ctrl_ptp && !run_cfg.cnot_taps {
                    primary.ccp += &calls * grid_phases;
                    primary.cnot += &calls * grid_cnot;
                    primary.lin += &calls;
                } else if ctrl_ptp && run_cfg.cnot_taps {
                    primary.cp += &calls * (2 * grid_phases + z64);
                    primary.cnot += &calls * (grid_cnot + 2 * x64 * y64);
                } else {
                    primary.cp += &calls * grid_phases;
                    primary.cnot += &calls * grid_cnot;
                }
                primary.leaves += &calls;
                *grouped_nodes
                    .entry((max_w, -1, 0))
                    .or_insert_with(BigUint::zero) += &calls;
                continue;
            };

            let band = &shave_bands[bi];
            let (kx, ky, kz) = (band.kx, band.ky, band.kz);
            let (kxu, kyu, kzu) = (kx as usize, ky as usize, kz as usize);
            let (wx_low, wy_low, wz_low) = if band.asymmetric {
                (wx / kx, wy / ky, wz / kz)
            } else {
                let w_low = min_w / band.k;
                (w_low, w_low, w_low)
            };
            let mut xl = vec![wx_low; kxu];
            xl[kxu - 1] = wx - (kx - 1) * wx_low;
            let mut gx = vec![false; kxu];
            gx[kxu - 1] = fx;
            let mut yl = vec![wy_low; kyu];
            yl[kyu - 1] = wy - (ky - 1) * wy_low;
            let mut gy = vec![false; kyu];
            gy[kyu - 1] = fy;
            let mut zl = vec![wz_low; kzu];
            zl[kzu - 1] = wz - (kz - 1) * wz_low;
            let mut gz = vec![false; kzu];
            gz[kzu - 1] = fz;

            let mut max_child_w = 0u32;
            for (p_idx, pt) in band.points.iter().enumerate() {
                let child_route = match explicit_pos {
                    None => ShaveRoute::Bands,
                    Some(pos) => {
                        let cpos = tree_children[pos][p_idx];
                        if toks[cpos] == 1 {
                            ShaveRoute::Bands
                        } else {
                            ShaveRoute::Node(cpos)
                        }
                    }
                };
                let rx = shave_row(pt, kxu);
                let ry = shave_row(pt, kyu);
                let rz = shave_row(pt, kzu);
                let supp_x: Vec<usize> = rx.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
                let supp_y: Vec<usize> = ry.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
                let supp_z: Vec<usize> = rz.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
                if supp_x.len() == 1 && supp_y.len() == 1 && supp_z.len() == 1 {
                    let (jx, jy, jz) = (supp_x[0], supp_y[0], supp_z[0]);
                    let (cx, cy, cz) = (xl[jx], yl[jy], zl[jz]);
                    let cm = cx.max(cy).max(cz);
                    max_child_w = max_child_w.max(cm);
                    if cx > 0 && cy > 0 && cz > 0 {
                        let ck = (cx, cy, cz, gx[jx], gy[jy], gz[jz], child_route);
                        *pending.entry((cm, ck)).or_insert_with(BigUint::zero) += &calls;
                    }
                    continue;
                }
                let (dx, tx) = shave_plan(&rx, &gx);
                let sx = shave_side(&xl, &gx, dx, &tx, run_cfg.external_borrow, run_cfg.adder);
                let (dy, ty) = shave_plan(&ry, &gy);
                let sy = shave_side(&yl, &gy, dy, &ty, run_cfg.external_borrow, run_cfg.adder);
                let (dz, tz) = shave_plan(&rz, &gz);
                let sz = shave_side(&zl, &gz, dz, &tz, run_cfg.external_borrow, run_cfg.adder);

                primary.tof += &calls * (sx.tof + sy.tof + sz.tof);
                primary.ands += &calls * (sx.ands + sy.ands + sz.ands);
                primary.adder_peak = primary.adder_peak.max(sx.peak).max(sy.peak).max(sz.peak);
                primary.cnot += &calls * (sx.cnot + sy.cnot + sz.cnot);
                primary.borrowed += &calls * u64::from(sx.borrowed + sy.borrowed + sz.borrowed);
                primary.masked += &calls * u64::from(sx.masked + sy.masked + sz.masked);
                primary.adders += &calls * u64::from(sx.adders + sy.adders + sz.adders);

                // Slices for x, y, z overflow bits.
                // `merge = false` on `part_x` (no PTP node-level static merge block);
                // recursive PP children inside `slice_memo` still honor `run_cfg.tap_merge`.
                let s_root = slice_memo.slice_root();
                let part_x =
                    slice_memo.eval_pp_rows(&ry, &rz, &yl, &gy, &zl, &gz, s_root, true, false, None);
                let part_y = slice_memo.eval_slice_reg_row(sx.md, &rz, &zl, &gz, true);
                let part_z = slice_memo.call_child(sx.md, sy.md, false, false, s_root, true, None);

                let nx_scale = &calls * sx.nblocks;
                let ny_scale = &calls * sy.nblocks;
                let nz_scale = &calls * sz.nblocks;
                slices.add_assign_scaled(&part_x, &nx_scale);
                slices.add_assign_scaled(&part_y, &ny_scale);
                slices.add_assign_scaled(&part_z, &nz_scale);
                if ctrl_ptp {
                    let total_overflow_slices = &nx_scale + &ny_scale + &nz_scale;
                    slices.tof += &total_overflow_slices * 2u32;
                }
                if wx == wy && wy == wz {
                    per_axis += &nx_scale;
                    if sy.md != 0 && sz.md != 0 {
                        *slice_roots.entry(sx.md).or_insert_with(BigUint::zero) += &nx_scale * 3u32;
                    } else {
                        empty_per_axis += &nx_scale;
                    }
                } else {
                    per_axis += &nx_scale;
                    if sy.md > 0 && sz.md > 0 {
                        *slice_roots
                            .entry(sy.md.max(sz.md))
                            .or_insert_with(BigUint::zero) += &nx_scale;
                    }
                    if sx.md > 0 && sz.md > 0 {
                        *slice_roots
                            .entry(sx.md.max(sz.md))
                            .or_insert_with(BigUint::zero) += &ny_scale;
                    }
                    if sx.md > 0 && sy.md > 0 {
                        *slice_roots
                            .entry(sx.md.max(sy.md))
                            .or_insert_with(BigUint::zero) += &nz_scale;
                    }
                }

                let cm = sx.md.max(sy.md).max(sz.md);
                max_child_w = max_child_w.max(cm);
                if sx.md > 0 && sy.md > 0 && sz.md > 0 {
                    let ck = (sx.md, sy.md, sz.md, false, false, false, child_route);
                    *pending.entry((cm, ck)).or_insert_with(BigUint::zero) += &calls;
                }
            }
            *grouped_nodes
                .entry((max_w, bi as i32, max_child_w))
                .or_insert_with(BigUint::zero) += &calls;
        }

        if control_wires > 0 {
            let red = u64::from(control_wires.saturating_sub(1));
            if req.masked {
                let min_w = u64::from(root_widths.iter().copied().min().unwrap_or(0));
                primary.tof += 2 * (red + min_w);
            } else {
                primary.tof += 2 * red;
            }
        }
        (
            primary,
            slices,
            PtpExtra {
                per_axis,
                empty_per_axis,
                slice_roots,
                grouped_nodes,
                total_calls,
            },
        )
    };

    let (b2r_choice, primary, slices, extra) = match cfg.kick_form {
        KickForm::B2r(declared) => {
            let (cn, cd) = claim_of(cfg);
            let (ch, p, s, ex) = choose_b2r(
                declared,
                &cn,
                &cd,
                |ms| {
                    eval_ptp_once(AfNodeCfg {
                        kick_form: KickForm::B2r(ms),
                        ..cfg
                    })
                },
            )?;
            (Some(ch), p, s, ex)
        }
        _ => {
            let (p, s, ex) = eval_ptp_once(cfg);
            (None, p, s, ex)
        }
    };

    let roots_obj: serde_json::Map<String, Value> = extra
        .slice_roots
        .iter()
        .map(|(w, n)| (w.to_string(), big_to_json(n)))
        .collect();
    let slice_meta = json!({
        "policy": slice_name,
        "canonicalDigest": slice_digest,
        "slice_tree": !slice_toks.is_empty(),
        "overflow_calls_per_axis": big_to_json(&extra.per_axis),
        "empty_per_axis": big_to_json(&extra.empty_per_axis),
        "signed_pp_roots_by_width": Value::Object(roots_obj),
        "primitive_census": {
            "TOF": big_to_json(&slices.tof),
            "CNOT": big_to_json(&slices.cnot),
            "CP": big_to_json(&slices.cp),
            "CCP": big_to_json(&slices.ccp),
            "LIN": big_to_json(&slices.lin),
            "NL": big_to_json(&slices.leaves)
        }
    });

    let resources = finalize_shave_receipt(
        &primary,
        &slices,
        base_q,
        cfg,
        b2r_choice.as_ref(),
        true,
        tree_tokens.is_some(),
        control_wires,
        req.masked,
        root_widths,
        Some(slice_meta),
    )?;
    let nodes: Vec<(u32, i32, u32, Value)> = extra
        .grouped_nodes
        .into_iter()
        .map(|((w, b, c), cnt)| (w, b, c, big_to_json(&cnt)))
        .collect();

    Ok(json!({
        "nodes": nodes,
        "graph": [{"width": root_widths.iter().copied().max().unwrap_or(0), "widths": root_widths, "signed": true, "band": null, "common": 0, "children": []}],
        "calls": extra.total_calls.to_string(),
        "resources": resources
    }))
}

// ============================================================================
// Mixed per-node / per-depth overflow (`grow`/`shave`)
// ============================================================================

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum MixedRoute {
    Bands { node_pos: Option<usize> },
    Explicit(usize),
}

#[derive(Clone, Default)]
struct MixedAgg {
    toffoli: BigUint,
    ands: BigUint,
    rotations: BigUint,
    leaves: BigUint,
    calls: BigUint,
    peak_extra: u64,
    grow_nodes: u64,
    shave_nodes: u64,
}

fn eval_mixed_overflow(
    req: &Request,
    tables: &[Rc<Table>],
    thresholds: &[u64],
    tree_tokens: Option<&[u32]>,
    modes: &[Overflow],
    root_widths: &[u32],
    control_wires: u32,
    cfg: AfNodeCfg,
) -> Outcome<Value> {
    let triple = req.triple();
    let radices: Vec<(u8, u8, u8)> = tables.iter().map(|t| (t.kx, t.ky, t.kz)).collect();
    let (tree_children, _, preorder_ids) = if let Some(toks) = tree_tokens {
        parse_tree_nodes_radices(&radices, toks, triple)?
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    let total_tree_nodes = preorder_ids.iter().copied().max().map_or(0, |m| m + 1);
    let assignment = if tree_tokens.is_some() && modes.len() == total_tree_nodes {
        "per_node"
    } else {
        "per_depth"
    };
    let shave_bands: Vec<ShaveBand> = tables
        .iter()
        .zip(thresholds)
        .map(|(t, &th)| ShaveBand::from_table(t, th))
        .collect();
    let default_slices = ShaveBand::af_pp_2048();
    let mut slice_memo = PpShaveMemo::new(&default_slices, &[], &[], cfg);

    let toks = tree_tokens.unwrap_or(&[]);
    type MemoKey = (Vec<u32>, Vec<bool>, MixedRoute, usize, Option<u32>);
    let mut memo: BTreeMap<MemoKey, MixedAgg> = BTreeMap::new();

    #[allow(clippy::too_many_arguments)]
    fn visit(
        req: &Request,
        tables: &[Rc<Table>],
        shave_bands: &[ShaveBand],
        thresholds: &[u64],
        toks: &[u32],
        tree_children: &[Vec<usize>],
        preorder_ids: &[usize],
        modes: &[Overflow],
        by_node: bool,
        cfg: AfNodeCfg,
        slice_memo: &mut PpShaveMemo<'_>,
        memo: &mut BTreeMap<MemoKey, MixedAgg>,
        widths: Vec<u32>,
        signed: Vec<bool>,
        route: MixedRoute,
        depth: usize,
        bound: Option<u32>,
    ) -> Outcome<MixedAgg> {
        if depth > 64 {
            return Err(Error::Limit("mixed_overflow_depth"));
        }
        let key = (widths.clone(), signed.clone(), route, depth, bound);
        if let Some(hit) = memo.get(&key) {
            return Ok(hit.clone());
        }
        let mode = match route {
            MixedRoute::Explicit(pos) if by_node => modes[preorder_ids[pos]],
            MixedRoute::Bands { node_pos: Some(pos) } if by_node => modes[preorder_ids[pos]],
            _ => modes[depth.min(modes.len() - 1)],
        };
        let triple = req.triple();
        let max_w = widths.iter().copied().max().unwrap_or(0);
        let min_w = widths.iter().copied().min().unwrap_or(0);
        let (selected, explicit_pos) = match route {
            MixedRoute::Bands { .. } => (dispatch::select(thresholds, u64::from(max_w)), None),
            MixedRoute::Explicit(pos) if toks[pos] == 0 => (None, Some(pos)),
            MixedRoute::Explicit(pos) => (Some(toks[pos + 1] as usize), Some(pos)),
        };

        let mut agg = MixedAgg {
            calls: BigUint::one(),
            ..MixedAgg::default()
        };
        match mode {
            Overflow::Grow => agg.grow_nodes = 1,
            Overflow::Shave => agg.shave_nodes = 1,
        }

        let eval_leaf = |agg: &mut MixedAgg, m: Overflow, ws: &[u32], ext_q: u64| {
            agg.leaves = BigUint::one();
            if m == Overflow::Grow {
                let (t, a, r) = leaf_tariff_rect(ws, triple);
                agg.toffoli = BigUint::from(t);
                agg.ands = BigUint::from(a);
                agg.rotations = BigUint::from(r);
                agg.peak_extra = ext_q + leaf_need_rect(ws, triple);
            } else if triple {
                let (x, y, z) = (u64::from(ws[0]), u64::from(ws[1]), u64::from(ws[2]));
                let cp = x * y * z + x * z + y * z;
                agg.rotations = BigUint::from(3 * cp);
                agg.peak_extra = 0;
            } else {
                let cp = u64::from(ws[0]) * u64::from(ws[1]);
                agg.rotations = BigUint::from(3 * cp);
                agg.peak_extra = 0;
            }
        };

        // Shave child must narrow (covers both PP and PTP).
        if mode == Overflow::Shave && bound.is_some_and(|b| max_w >= b) {
            return Err(Error::Limit("nonshrinking_shave_child"));
        }

        let child_route_for = |p_idx: usize, cur_route: MixedRoute, exp_pos: Option<usize>| -> MixedRoute {
            match exp_pos {
                None => cur_route,
                Some(pos) => {
                    let cpos = tree_children[pos][p_idx];
                    if toks[cpos] == 1 {
                        MixedRoute::Bands { node_pos: Some(cpos) }
                    } else {
                        MixedRoute::Explicit(cpos)
                    }
                }
            }
        };

        if mode == Overflow::Grow {
            // If any operand arrived unsigned from a PTP shave parent, sign-extend by +1 bit.
            let unsigned_ext: u64 = signed.iter().map(|&s| u64::from(!s)).sum();
            let eff_widths: Vec<u32> = widths
                .iter()
                .zip(&signed)
                .map(|(&w, &s)| if s { w } else { w + 1 })
                .collect();
            let eff_max = eff_widths.iter().copied().max().unwrap_or(0);
            let eff_min = eff_widths.iter().copied().min().unwrap_or(0);
            let Some(bi) = selected else {
                eval_leaf(&mut agg, Overflow::Grow, &eff_widths, unsigned_ext);
                memo.insert(key, agg.clone());
                return Ok(agg);
            };
            let table = &tables[bi];
            let k = u32::from(table.k);
            let limbs: Vec<u32> = (0..eff_widths.len())
                .map(|s| {
                    let ks = u32::from(table.side_k(s, triple));
                    if table.asymmetric {
                        eff_widths[s] / ks
                    } else {
                        eff_min / k
                    }
                })
                .collect();
            if limbs.iter().any(|&l| l == 0) {
                eval_leaf(&mut agg, Overflow::Grow, &eff_widths, unsigned_ext);
                memo.insert(key, agg.clone());
                return Ok(agg);
            }
            let mut commons = Vec::with_capacity(eff_widths.len());
            let mut narrows = Vec::with_capacity(eff_widths.len());
            for (s, &w) in eff_widths.iter().enumerate() {
                let ks = u32::from(table.side_k(s, triple));
                let limb = limbs[s];
                let top = w - limb * (ks - 1);
                let (c, nvec) = table.side_widths_rect(s, triple, limb, top, req.exact_widths);
                commons.push(c);
                narrows.push(nvec);
            }
            let all_shrink = commons.iter().zip(&eff_widths).all(|(&c, &w)| c > 0 && c < w);
            if !all_shrink || eff_max == 0 {
                eval_leaf(&mut agg, Overflow::Grow, &eff_widths, unsigned_ext);
                memo.insert(key, agg.clone());
                return Ok(agg);
            }
            let mut own_scratch = 0u64;
            for (s, &cw) in commons.iter().enumerate() {
                let ops = table.side_ops(s, triple);
                let (t, a, ex) = side_ops_cost(ops, cw, req.scratch_negation, req.sliced_add, req.adder);
                agg.toffoli += t;
                agg.ands += a;
                own_scratch = own_scratch.max(ex);
            }
            let growth: u64 = commons
                .iter()
                .zip(&eff_widths)
                .enumerate()
                .map(|(s, (&c, &w))| {
                    let ks = u64::from(table.side_k(s, triple));
                    (ks * u64::from(c)).saturating_sub(u64::from(w))
                })
                .sum();
            let arity = narrows[0].len();
            let mut child_peak = 0u64;
            let all_signed = vec![true; eff_widths.len()];
            for j in 0..arity {
                let next_route = child_route_for(j, route, explicit_pos);
                let cw = match explicit_pos {
                    None => commons.clone(),
                    Some(_) => (0..eff_widths.len()).map(|s| narrows[s][j]).collect(),
                };
                let sub = visit(
                    req, tables, shave_bands, thresholds, toks, tree_children, preorder_ids,
                    modes, by_node, cfg, slice_memo, memo, cw, all_signed.clone(), next_route,
                    depth + 1, None,
                )?;
                agg.toffoli += sub.toffoli;
                agg.ands += sub.ands;
                agg.rotations += sub.rotations;
                agg.leaves += sub.leaves;
                agg.calls += sub.calls;
                agg.grow_nodes += sub.grow_nodes;
                agg.shave_nodes += sub.shave_nodes;
                child_peak = child_peak.max(sub.peak_extra);
            }
            agg.peak_extra = unsigned_ext + growth + child_peak.max(own_scratch);
            memo.insert(key, agg.clone());
            return Ok(agg);
        }

        // Shave node (internal/external borrow departures + taps + S-convention PP compensation / PTP slices).
        let Some(bi) = selected else {
            eval_leaf(&mut agg, Overflow::Shave, &widths, 0);
            memo.insert(key, agg.clone());
            return Ok(agg);
        };
        let table = &tables[bi];
        let k = u32::from(table.k);
        let limbs: Vec<u32> = (0..widths.len())
            .map(|s| {
                let ks = u32::from(table.side_k(s, triple));
                if table.asymmetric {
                    widths[s] / ks
                } else {
                    min_w / k
                }
            })
            .collect();
        if limbs.iter().any(|&l| l == 0) {
            eval_leaf(&mut agg, Overflow::Shave, &widths, 0);
            memo.insert(key, agg.clone());
            return Ok(agg);
        }
        let band = &shave_bands[bi];
        let mut limb_vecs: Vec<Vec<u32>> = Vec::with_capacity(widths.len());
        let mut flag_vecs: Vec<Vec<bool>> = Vec::with_capacity(widths.len());
        for (s, (&w, &sg)) in widths.iter().zip(&signed).enumerate() {
            let ks = u32::from(table.side_k(s, triple));
            let ksu = ks as usize;
            let limb = limbs[s];
            let mut l = vec![limb; ksu];
            l[ksu - 1] = w - (ks - 1) * limb;
            let mut f = vec![false; ksu];
            f[ksu - 1] = sg;
            limb_vecs.push(l);
            flag_vecs.push(f);
        }

        // Optional U-4 static x-tap merge on PP Shave nodes.
        let merge_pp = !triple && cfg.tap_merge;
        if merge_pp {
            let mut blocks: BTreeMap<StaticBit, BTreeSet<(usize, u32)>> = BTreeMap::new();
            for pt in &band.points {
                let rx = shave_row(pt, limb_vecs[0].len());
                let rz = shave_row(pt, limb_vecs[1].len());
                let supp_x: Vec<usize> = rx.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
                let supp_z: Vec<usize> = rz.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect();
                if supp_x.len() < 2 && supp_z.len() < 2 {
                    continue;
                }
                let (d, terms) = shave_plan(&rx, &flag_vecs[0]);
                let sx_eval = shave_side(&limb_vecs[0], &flag_vecs[0], d, &terms, cfg.external_borrow, cfg.adder);
                let mut partners = BTreeSet::new();
                for &j in &supp_z {
                    for q in 0..limb_vecs[1][j] {
                        partners.insert((j, q));
                    }
                }
                for bit in sx_eval.stat {
                    blocks.entry(bit).or_default().extend(partners.iter().copied());
                }
            }
            let ntaps: u64 = blocks.values().map(|s| s.len() as u64).sum();
            agg.rotations += 3 * ntaps;
        }

        let mut child_peak = 0u64;
        for (p_idx, pt) in band.points.iter().enumerate() {
            let side_rows: Vec<Vec<BigInt>> = (0..widths.len())
                .map(|s| shave_row(pt, limb_vecs[s].len()))
                .collect();
            let side_supps: Vec<Vec<usize>> = side_rows
                .iter()
                .map(|r| r.iter().enumerate().filter(|(_, v)| !v.is_zero()).map(|(j, _)| j).collect())
                .collect();
            let next_route = child_route_for(p_idx, route, explicit_pos);

            if side_supps.iter().all(|sp| sp.len() == 1) {
                let cw: Vec<u32> = (0..widths.len()).map(|s| limb_vecs[s][side_supps[s][0]]).collect();
                if cw.iter().all(|&w| w > 0) {
                    let cs: Vec<bool> = (0..widths.len()).map(|s| flag_vecs[s][side_supps[s][0]]).collect();
                    let next_signed = if !triple {
                        // PP S-convention: emit unsigned compensation taps before calling signed child!
                        let mut comp = ShaveCounts::default();
                        if !cs[0] && !cs[1] {
                            add_taps(&mut comp, 1, cw[1].saturating_sub(1), false, cfg.cnot_taps);
                            add_taps(&mut comp, 1, cw[0].saturating_sub(1), false, cfg.cnot_taps);
                        } else if !cs[0] {
                            add_taps(&mut comp, 1, cw[1], false, cfg.cnot_taps);
                        } else if !cs[1] {
                            add_taps(&mut comp, 1, cw[0], false, cfg.cnot_taps);
                        }
                        agg.rotations += &comp.cp * 3u32;
                        vec![true, true]
                    } else {
                        cs
                    };
                    let next_bound = Some(max_w);
                    let sub = visit(
                        req, tables, shave_bands, thresholds, toks, tree_children, preorder_ids,
                        modes, by_node, cfg, slice_memo, memo, cw, next_signed, next_route,
                        depth + 1, next_bound,
                    )?;
                    agg.toffoli += sub.toffoli;
                    agg.ands += sub.ands;
                    agg.rotations += sub.rotations;
                    agg.leaves += sub.leaves;
                    agg.calls += sub.calls;
                    agg.grow_nodes += sub.grow_nodes;
                    agg.shave_nodes += sub.shave_nodes;
                    child_peak = child_peak.max(sub.peak_extra);
                }
                continue;
            }
            let mut local = ShaveCounts::default();
            let mut mds = Vec::with_capacity(widths.len());
            let mut nbs = Vec::with_capacity(widths.len());
            let mut nadds = Vec::with_capacity(widths.len());
            for s in 0..widths.len() {
                let (d, t) = shave_plan(&side_rows[s], &flag_vecs[s]);
                let ev = shave_side(&limb_vecs[s], &flag_vecs[s], d, &t, cfg.external_borrow, cfg.adder);
                local.tof += ev.tof;
                local.ands += ev.ands;
                local.adder_peak = local.adder_peak.max(ev.peak);
                local.cnot += ev.cnot;
                mds.push(ev.md);
                nbs.push(ev.nblocks);
                nadds.push(ev.adders);
            }
            if !triple {
                let z_w: u32 = side_supps[1].iter().map(|&j| limb_vecs[1][j]).sum();
                if !merge_pp {
                    add_taps(&mut local, nbs[0], z_w, false, cfg.cnot_taps);
                } else {
                    local.cp += u64::from(nadds[0]) * u64::from(z_w);
                }
                add_taps(&mut local, nbs[1], mds[0], false, cfg.cnot_taps);
                if mds[0] > 0 && mds[1] > 0 {
                    // S-convention compensation for unsigned child (mds[0], mds[1]).
                    add_taps(&mut local, 1, mds[1].saturating_sub(1), false, cfg.cnot_taps);
                    add_taps(&mut local, 1, mds[0].saturating_sub(1), false, cfg.cnot_taps);
                }
            } else {
                let sr = slice_memo.slice_root();
                let px = slice_memo.eval_pp_rows(&side_rows[1], &side_rows[2], &limb_vecs[1], &flag_vecs[1], &limb_vecs[2], &flag_vecs[2], sr, true, false, None);
                let py = slice_memo.eval_slice_reg_row(mds[0], &side_rows[2], &limb_vecs[2], &flag_vecs[2], true);
                let pz = slice_memo.call_child(mds[0], mds[1], false, false, sr, true, None);
                local.add_assign_scaled(&px, &BigUint::from(nbs[0]));
                local.add_assign_scaled(&py, &BigUint::from(nbs[1]));
                local.add_assign_scaled(&pz, &BigUint::from(nbs[2]));
            }
            agg.toffoli += &local.tof + &local.ccp * 2u32;
            agg.ands += &local.ands;
            child_peak = child_peak.max(u64::from(local.adder_peak));
            agg.rotations += &local.cp * 3u32 + &local.ccp * 5u32;
            if mds.iter().all(|&w| w > 0) {
                let next_signed = if !triple {
                    vec![true, true]
                } else {
                    vec![false, false, false]
                };
                let next_bound = Some(max_w);
                let sub = visit(
                    req, tables, shave_bands, thresholds, toks, tree_children, preorder_ids,
                    modes, by_node, cfg, slice_memo, memo, mds, next_signed, next_route,
                    depth + 1, next_bound,
                )?;
                agg.toffoli += sub.toffoli;
                agg.ands += sub.ands;
                agg.rotations += sub.rotations;
                agg.leaves += sub.leaves;
                agg.calls += sub.calls;
                agg.grow_nodes += sub.grow_nodes;
                agg.shave_nodes += sub.shave_nodes;
                child_peak = child_peak.max(sub.peak_extra);
            }
        }
        agg.peak_extra = child_peak + u64::from(cfg.external_borrow);
        memo.insert(key, agg.clone());
        Ok(agg)
    }

    let root_route = if toks.is_empty() {
        MixedRoute::Bands { node_pos: None }
    } else if toks[0] == 1 {
        MixedRoute::Bands { node_pos: Some(0) }
    } else {
        MixedRoute::Explicit(0)
    };
    let mut agg = visit(
        req,
        tables,
        &shave_bands,
        thresholds,
        toks,
        &tree_children,
        &preorder_ids,
        modes,
        assignment == "per_node",
        cfg,
        &mut slice_memo,
        &mut memo,
        root_widths.to_vec(),
        vec![true; root_widths.len()],
        root_route,
        0,
        None,
    )?;

    let ctrl_q = if control_wires > 0 {
        let red = u64::from(control_wires.saturating_sub(1));
        if req.masked {
            let min_w = u64::from(root_widths.iter().copied().min().unwrap_or(0));
            agg.ands += BigUint::from(red + min_w);
            u64::from(control_wires) + red + min_w
        } else {
            agg.ands += &agg.rotations + BigUint::from(red);
            u64::from(control_wires) + red + 1
        }
    } else {
        0
    };
    let base_regs: u64 = root_widths.iter().map(|&w| u64::from(w)).sum();
    let live = base_regs + agg.peak_extra + ctrl_q;
    let base = (&agg.toffoli + &agg.ands) * 4u32;
    let (fit, label) = fit_cost(&base, &agg.rotations);
    let max_w = root_widths.iter().copied().max().unwrap_or(0);
    Ok(json!({
        "nodes": [[max_w, -1, 0, big_to_json(&agg.leaves)]],
        "graph": [{"width": max_w, "widths": root_widths, "signed": true, "band": null, "common": 0, "children": []}],
        "calls": agg.calls.to_string(),
        "resources": {
            "basis": "mixed_overflow_product",
            "overflow_assignment": assignment,
            "overflow_modes": modes,
            "grow_nodes": agg.grow_nodes,
            "shave_nodes": agg.shave_nodes,
            "width_rule": if req.exact_widths { "exact" } else { "scan" },
            "widths": root_widths,
            "delta": 0.01,
            "T_label": label,
            "T": fit,
            "Q_label": "live_formula",
            "Q": live,
            "base_T": base.to_string(),
            "leaves": agg.leaves.to_string(),
            "toffoli": agg.toffoli.to_string(),
            "and": agg.ands.to_string(),
            "rotations": agg.rotations.to_string()
        }
    }))
}

// ============================================================================
// Top-level extended dispatcher invoked from `Session::evaluate`
// ============================================================================

fn extract_forest(req: &Request) -> Outcome<Option<Vec<(String, Vec<u32>)>>> {
    let count = usize::from(req.tree.is_some())
        + usize::from(req.forest.is_some())
        + usize::from(req.trees.is_some());
    if count > 1 {
        return Err(Error::Refused("multiple_tree_specs"));
    }
    if let Some(TreeInput::Forest(list)) = &req.tree {
        if list.is_empty() || list.len() > 64 {
            return Err(Error::Refused("forest_size"));
        }
        return Ok(Some(
            list.iter()
                .enumerate()
                .map(|(i, t)| (format!("tree_{i}"), t.clone()))
                .collect(),
        ));
    }
    if let Some(list) = &req.forest {
        if list.is_empty() || list.len() > 64 {
            return Err(Error::Refused("forest_size"));
        }
        return Ok(Some(
            list.iter()
                .enumerate()
                .map(|(i, t)| (format!("tree_{i}"), t.clone()))
                .collect(),
        ));
    }
    if let Some(named) = &req.trees {
        return match named {
            NamedForest::List(list) => {
                if list.is_empty() || list.len() > 64 {
                    return Err(Error::Refused("forest_size"));
                }
                Ok(Some(
                    list.iter()
                        .enumerate()
                        .map(|(i, t)| (format!("tree_{i}"), t.clone()))
                        .collect(),
                ))
            }
            NamedForest::Map(map) => {
                if map.is_empty() || map.len() > 64 {
                    return Err(Error::Refused("forest_size"));
                }
                Ok(Some(
                    map.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
                ))
            }
        };
    }
    Ok(None)
}

fn validate_slice_policy(sp: &SlicePolicy, root: u64) -> Outcome<(Vec<ShaveBand>, Vec<u32>, String, String)> {
    if sp.mode.is_some_and(|m| m != Mode::PhaseProduct) {
        return Err(Error::Refused("slice_policy_mode"));
    }
    if sp.exact_widths == Some(false)
        || sp.scratch_negation == Some(true)
        || sp.sliced_add == Some(true)
    {
        return Err(Error::Refused("slice_policy_options"));
    }
    let mut prev: Option<(usize, &str)> = None;
    let mut keys = Vec::with_capacity(sp.bands.len());
    let mut radices = Vec::with_capacity(sp.bands.len());
    for (i, band) in sp.bands.iter().enumerate() {
        let raw = band
            .threshold
            .threshold()
            .ok_or(Error::Refused("threshold"))?;
        let key = (raw.len(), raw);
        if prev.is_some_and(|p| p <= key) {
            return Err(Error::Refused("order"));
        }
        prev = Some(key);
        let (kx, ky, kz) = band.resolve_radices(false).map_err(Error::Refused)?;
        let n = guard::threshold(raw.as_bytes(), root).ok_or(Error::Refused("threshold"))?;
        keys.push(crate::band_key(n, root, (sp.bands.len() - i) as u64));
        radices.push((kx, ky, kz));
    }
    if !dispatch::descending(&keys) {
        return Err(Error::Refused("order"));
    }
    if let Some(tree) = &sp.tree {
        if !tree_valid_for_radices(&radices, tree, false) {
            return Err(Error::Refused("slice_policy_tree"));
        }
    }
    let mut shave_bands = Vec::with_capacity(sp.bands.len());
    let mut budget = Budget::default();
    for (band, &th) in sp.bands.iter().zip(&keys) {
        let key = serde_json::to_vec(&(
            Mode::PhaseProduct,
            Overflow::Shave,
            band.k,
            band.kx,
            band.kz,
            &band.points,
            &band.ops,
        ))
        .map_err(|_| Error::Limit("table_encoding"))?;
        let checked = crate::table::validate(
            band,
            false,
            true,
            sp.tree.is_some(),
            digest(&key),
            &mut budget,
        )?;
        if !checked.asymmetric {
            let pts = crate::signed_points(band)?;
            guard::Certificate::new(checked.k, false, pts, band.ops.clone(), key)
                .ok_or(Error::Disagreement)?;
        }
        shave_bands.push(ShaveBand::from_table(&checked, th));
    }
    let dig = canonical_slice_digest(&shave_bands);
    let name = sp
        .name
        .clone()
        .unwrap_or_else(|| format!("custom:{}", &dig[..12]));
    Ok((shave_bands, sp.tree.clone().unwrap_or_default(), name, dig))
}

pub(crate) fn resolve_widths(req: &Request) -> Outcome<Vec<u32>> {
    let expected_len = if req.triple() { 3 } else { 2 };
    match &req.widths {
        None => Ok(vec![forshor_schema::geometry::PRIMARY_N; expected_len]),
        Some(ws) => {
            if ws.len() != expected_len || ws.iter().any(|&w| w == 0 || u64::from(w) > forshor_schema::geometry::MAX_ROOT_WIDTH) {
                return Err(Error::Refused("widths"));
            }
            Ok(ws.clone())
        }
    }
}

// ============================================================================
// Single-Product Modular Multiplication `Q x T` Score (`T_pp = T1 + T2 + 2*T4 + T5`)
// ============================================================================

fn parse_big_field(v: &Value) -> BigUint {
    if let Some(n) = v.as_u64() {
        BigUint::from(n)
    } else {
        v.as_str().and_then(|s| s.parse().ok()).unwrap_or_default()
    }
}

/// Compute additive single-product modmul score (`T_pp = T1 + T2 + 2*T4 + T5`)
/// across the 5 PhaseProduct steps of one modular multiplication (100% float-free!).
fn compute_pp_modmul_score(
    req: &Request,
    tables: &[Rc<Table>],
    thresholds: &[u64],
    tree_tokens: Option<&[u32]>,
    n_bits: u32,
    cfg: AfNodeCfg,
) -> Outcome<Value> {
    let work_bits = n_bits.saturating_add(299);
    let scratch_bits = n_bits.saturating_add(work_bits).saturating_add(3);
    let step_specs: [(&str, [u32; 2], u32, u64); 4] = [
        ("step1", [n_bits + 1, work_bits + 1], 1, 1),
        ("step2", [work_bits + 1, n_bits + 2], 0, 1),
        ("step4", [work_bits + 1, scratch_bits + 1], 0, 2),
        ("step5", [n_bits + 2, work_bits + 1], 1, 1),
    ];

    let mut total_base = BigUint::zero();
    let mut total_rot = BigUint::zero();
    let mut peak_q = 0u64;
    let mut steps_json = serde_json::Map::new();

    for (name, ws, ctrl, mult) in step_specs {
        let doc = evaluate_single_plan(req, tables, thresholds, tree_tokens, &ws, ctrl, cfg, None)?;
        let res = &doc["resources"];
        let b = if res.get("base_T").is_some() {
            parse_big_field(&res["base_T"])
        } else {
            parse_big_field(&res["base"])
        };
        let r = if res.get("rotations").is_some() {
            parse_big_field(&res["rotations"])
        } else {
            parse_big_field(&res["counts"]["rotation"])
        };
        let q = res["Q"].as_u64().unwrap_or(0);
        peak_q = peak_q.max(q);
        total_base += &b * mult;
        total_rot += &r * mult;
        steps_json.insert(
            name.to_owned(),
            json!({
                "widths": ws,
                "controlled": ctrl > 0,
                "calls": mult,
                "base_T_per_call": b.to_string(),
                "rotations_per_call": r.to_string(),
                "Q": q
            }),
        );
    }

    let (t_num, t_den, t_ceil) = exact_rs_total_t_rat(&total_base, &total_rot);
    let qt_ceil = BigUint::from(peak_q) * &t_ceil;

    Ok(json!({
        "schema": "forshor.pp-modmul-score/v1",
        "formula": "T_pp = T1 + T2 + 2*T4 + T5",
        "n_bits": n_bits,
        "work_bits": work_bits,
        "scratch_bits": scratch_bits,
        "steps": Value::Object(steps_json),
        "base_T_modmul": total_base.to_string(),
        "rotations_modmul": total_rot.to_string(),
        "T_modmul_num": t_num.to_string(),
        "T_modmul_den": t_den.to_string(),
        "T_modmul_ceil": t_ceil.to_string(),
        "Q_modmul": peak_q,
        "QT_modmul_ceil": qt_ceil.to_string(),
        "cost_basis": "FIT"
    }))
}

pub fn evaluate_single_plan(
    req: &Request,
    tables: &[Rc<Table>],
    thresholds: &[u64],
    tree_tokens: Option<&[u32]>,
    root_widths: &[u32],
    control_wires: u32,
    cfg: AfNodeCfg,
    slice_compiled: Option<(&[ShaveBand], &[u32], String, String)>,
) -> Outcome<Value> {
    match &req.overflow {
        OverflowSpec::Uniform(Overflow::Grow) => {
            build_grow_extended(req, tables, thresholds, tree_tokens, root_widths, control_wires, true)
        }
        OverflowSpec::Uniform(Overflow::Shave) => build_shave_extended(
            req,
            tables,
            thresholds,
            tree_tokens,
            root_widths,
            control_wires,
            cfg,
            slice_compiled,
        ),
        OverflowSpec::PerNode(modes) => eval_mixed_overflow(
            req,
            tables,
            thresholds,
            tree_tokens,
            modes,
            root_widths,
            control_wires,
            cfg,
        ),
    }
}

/// An extended design up to its digest: the plan document, the reply without
/// the plan's fields and `plan_sha256`, the request's normalized bytes and the
/// inverse-certificate flags. Without `census` the plan's bill holds only its
/// labels, for the design pricer to complete (`finish_parts` then digests it).
pub struct ExtendedParts {
    pub plan_doc: Value,
    pub reply: Value,
    pub normalized: Vec<u8>,
    pub inv_cert_proofs: Option<Value>,
}

pub fn finish_parts(parts: ExtendedParts) -> Outcome<Value> {
    let ExtendedParts { plan_doc, mut reply, normalized, inv_cert_proofs } = parts;
    let mut hasher = Sha256::new();
    hasher.update(crate::PROFILE.as_bytes());
    hasher.update([0]);
    hasher.update(&normalized);
    hasher.update([0]);
    serde_json::to_writer(&mut hasher, &plan_doc).map_err(|_| Error::Limit("plan_encoding"))?;
    reply["plan_sha256"] = Value::String(format!("{:x}", hasher.finalize()));
    if let (Value::Object(doc), Value::Object(fields)) = (&mut reply, plan_doc) {
        doc.extend(fields);
        if let Some(proofs) = inv_cert_proofs {
            doc.insert("inv_cert_proofs".to_owned(), proofs);
        }
    } else {
        return Err(Error::Disagreement);
    }
    Ok(reply)
}

#[allow(clippy::too_many_arguments)]
pub fn evaluate_parts(
    req: &Request,
    tables: &[Rc<Table>],
    thresholds: &[u64],
    built: usize,
    total: &Budget,
    delta: Option<(u128, u128)>,
    census: bool,
) -> Outcome<ExtendedParts> {
    if req.pp_modmul_score && req.triple() {
        return Err(Error::Refused("pp_modmul_requires_pp"));
    }
    // An `A^2 * Z` squarer is not a PhaseTripleProduct circuit; it is never priced.
    if req.ptp_squarer_a2z {
        return Err(Error::Refused(crate::A2Z_REFUSAL));
    }
    let any_shave = match &req.overflow {
        OverflowSpec::Uniform(Overflow::Shave) => true,
        OverflowSpec::PerNode(modes) => modes.contains(&Overflow::Shave),
        OverflowSpec::Uniform(Overflow::Grow) => false,
    };
    let all_grow = match &req.overflow {
        OverflowSpec::Uniform(Overflow::Grow) => true,
        OverflowSpec::PerNode(modes) => modes.iter().all(|&m| m == Overflow::Grow),
        OverflowSpec::Uniform(Overflow::Shave) => false,
    };
    let all_shave = match &req.overflow {
        OverflowSpec::Uniform(Overflow::Shave) => true,
        OverflowSpec::PerNode(modes) => modes.iter().all(|&m| m == Overflow::Shave),
        OverflowSpec::Uniform(Overflow::Grow) => false,
    };
    // A scanned-width walk is a different circuit from the exact-width shave
    // walk. Sliced adds and scratch negation belong to growing nodes; on a
    // walk with no growing node they arrive already dropped (one spelling).
    if any_shave && !req.exact_widths
        || all_shave && (req.scratch_negation || req.sliced_add)
    {
        return Err(Error::Refused("shave_options"));
    }
    let mut cfg = req.resolve_af_cfg().map_err(Error::Refused)?;
    cfg.delta = delta;
    if all_grow && !cfg.is_default() {
        return Err(Error::Refused("shave_node_options"));
    }
    if req.has_mixed_overflow() && cfg.kick_form != KickForm::None {
        return Err(Error::Refused("mixed_overflow_kick_form"));
    }
    if req.slice_policy.is_some() && !(req.triple() && req.shave()) {
        return Err(Error::Refused("slice_policy"));
    }
    let control_wires = req.control_wires().map_err(Error::Refused)?;
    let root_widths = resolve_widths(req)?;
    let slice_owned = match &req.slice_policy {
        Some(sp) => Some(validate_slice_policy(
            sp,
            root_widths.iter().copied().max().map_or(0, u64::from),
        )?),
        None => None,
    };
    let slice_ref = slice_owned
        .as_ref()
        .map(|(sb, st, name, dig)| (sb.as_slice(), st.as_slice(), name.clone(), dig.clone()));

    let radices: Vec<(u8, u8, u8)> = tables.iter().map(|t| (t.kx, t.ky, t.kz)).collect();
    let forest = extract_forest(req)?;

    let plan_doc = if let Some(members_spec) = forest {
        if !census {
            return Err(Error::Disagreement);
        }
        let mut members_out = Vec::with_capacity(members_spec.len());
        let mut agg_calls = BigUint::zero();
        let mut agg_base = BigUint::zero();
        let mut agg_tof = BigUint::zero();
        let mut agg_and = BigUint::zero();
        let mut agg_rot = BigUint::zero();
        let mut agg_leaves = BigUint::zero();
        let mut max_q = 0u64;
        for (label, tree_toks) in &members_spec {
            if !tree_valid_for_radices(&radices, tree_toks, req.triple()) {
                return Err(Error::Refused("tree"));
            }
            let single = evaluate_single_plan(
                req,
                tables,
                thresholds,
                Some(tree_toks.as_slice()),
                &root_widths,
                control_wires,
                cfg,
                slice_ref.clone(),
            )?;
            let res = &single["resources"];
            let parse_bu = |v: &Value| -> BigUint {
                if let Some(n) = v.as_u64() {
                    BigUint::from(n)
                } else {
                    v.as_str().and_then(|s| s.parse().ok()).unwrap_or_default()
                }
            };
            agg_calls += parse_bu(&single["calls"]);
            let m_base = if res.get("base_T").is_some() {
                parse_bu(&res["base_T"])
            } else {
                parse_bu(&res["base"])
            };
            let m_rot = if res.get("rotations").is_some() {
                parse_bu(&res["rotations"])
            } else {
                parse_bu(&res["counts"]["rotation"])
            };
            let m_tof = if res.get("toffoli").is_some() {
                parse_bu(&res["toffoli"])
            } else {
                parse_bu(&res["counts"]["toffoli"])
            };
            let m_and = if res.get("and").is_some() {
                parse_bu(&res["and"])
            } else {
                parse_bu(&res["counts"]["and"])
            };
            let m_leaves = if res.get("leaves").is_some() {
                parse_bu(&res["leaves"])
            } else {
                parse_bu(&res["leaf_calls"])
            };
            agg_base += m_base;
            agg_rot += m_rot;
            agg_tof += m_tof;
            agg_and += m_and;
            agg_leaves += m_leaves;
            max_q = max_q.max(res["Q"].as_u64().unwrap_or(0));
            members_out.push(json!({
                "label": label,
                "calls": single["calls"],
                "nodes": single["nodes"],
                "resources": res
            }));
        }
        let (fit, label) = fit_cost(&agg_base, &agg_rot);
        let max_w = root_widths.iter().copied().max().unwrap_or(0);
        json!({
            "nodes": [[max_w, -1, 0, big_to_json(&agg_leaves)]],
            "graph": [],
            "calls": agg_calls.to_string(),
            "forest": members_out,
            "resources": {
                "basis": "forest_product",
                "member_count": members_spec.len(),
                "width_rule": if req.exact_widths { "exact" } else { "scan" },
                "widths": root_widths,
                "delta": 0.01,
                "T_label": label,
                "T": fit,
                "Q_label": "forest_peak",
                "Q": max_q,
                "base_T": agg_base.to_string(),
                "leaves": agg_leaves.to_string(),
                "toffoli": agg_tof.to_string(),
                "and": agg_and.to_string(),
                "rotations": agg_rot.to_string()
            }
        })
    } else {
        let single_tree = req.single_tree();
        if let Some(toks) = single_tree {
            if !tree_valid_for_radices(&radices, toks, req.triple()) {
                return Err(Error::Refused("tree"));
            }
        }
        let mut single_doc = if census {
            evaluate_single_plan(
                req,
                tables,
                thresholds,
                single_tree,
                &root_widths,
                control_wires,
                cfg,
                slice_ref,
            )?
        } else {
            // Only an uncontrolled grow design without a forest, slice policy
            // or multiplier score comes here (`crate::fold_gap`).
            if !matches!(req.overflow, OverflowSpec::Uniform(Overflow::Grow)) || req.pp_modmul_score {
                return Err(Error::Disagreement);
            }
            build_grow_extended(req, tables, thresholds, single_tree, &root_widths, control_wires, false)?
        };
        if req.pp_modmul_score {
            let n_bits = root_widths
                .iter()
                .copied()
                .max()
                .unwrap_or(forshor_schema::geometry::PRIMARY_N);
            let mm = compute_pp_modmul_score(req, tables, thresholds, single_tree, n_bits, cfg)?;
            single_doc["resources"]["pp_modmul_score"] = mm;
        }
        single_doc
    };

    let normalized = serde_json::to_vec(req).map_err(|_| Error::Limit("request_encoding"))?;

    let table_ids: Vec<_> = tables.iter().map(|t| &t.tag).collect();
    let general: Vec<_> = tables.iter().map(|t| t.general).collect();
    let certificates: Vec<_> = tables.iter().map(|t| t.certified).collect();
    let route_scope = if req.has_forest() {
        "product_forest"
    } else if req.has_mixed_overflow() {
        "mixed_overflow_tree"
    } else if req.triple() && req.has_any_tree() {
        "ptp_tree_product"
    } else if !req.exact_widths {
        "scanned_width_product"
    } else {
        "product_structure"
    };
    let mut reply = json!({
        "ok": true,
        "state": "structural",
        "mode": req.mode,
        "overflow": req.overflow,
        "route_scope": route_scope,
        "tree": req.has_any_tree(),
        "exact_widths": req.exact_widths,
        "width_rule": if req.exact_widths { "exact" } else { "scan" },
        "scratch_negation": req.scratch_negation,
        "sliced_add": req.sliced_add,
        "width": root_widths
            .iter()
            .copied()
            .max()
            .unwrap_or(forshor_schema::geometry::PRIMARY_N),
        "widths": root_widths,
        "tables": table_ids,
        "general_points": general,
        "column_proofs": certificates,
        "table_evidence": if certificates.iter().all(|v| *v) { "verified_matrix_and_columns" } else { "verified_matrix" },
        "matrix_proofs": tables.len(),
        "design_sha256": digest(&normalized),
        "metrics": {
            "tables_built": built,
            "tables_reused": tables.len() - built,
            "word_cells": total.small,
            "bigint_cells": total.wide
        }
    });
    if root_widths.windows(2).all(|w| w[0] == w[1])
        && u64::from(root_widths[0]) <= forshor_schema::geometry::MAX_ROOT_WIDTH
    {
        reply["guard_reconciled"] = json!(true);
    }
    let inv_cert_proofs = req
        .has_any_inv_cert()
        .then(|| json!(tables.iter().map(|t| t.inv_cert_verified).collect::<Vec<_>>()));
    Ok(ExtendedParts { plan_doc, reply, normalized, inv_cert_proofs })
}

#[cfg(test)]
mod joint_workspace_tests {
    use super::*;

    // Peaks measured by running a sliced Gidney add (shift 1) and a scratch
    // negation in one circuit (oracle/tests/test_circuits_sliced_scratch.py).
    const SEQUENTIAL: [(u32, u64); 5] = [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7)];
    const LIVE_TOGETHER: [(u32, u64); 4] = [(3, 5), (4, 7), (5, 9), (6, 11)];

    #[test]
    fn sliced_scratch_joint_peak_matches_oracle_table() {
        let ops = vec![vec![3, 0, 1, 1, 1], vec![2, 1]];
        for (w, want) in SEQUENTIAL {
            let (_, carries) = tariffs::add_circuit(w, 1, true, true);
            assert_eq!(tariffs::sliced_scratch_peak(w, carries, false), want, "kernel w={w}");
            let (_, _, extra) = side_ops_cost(&ops, w, true, true, PricedAdder::Gidney);
            assert_eq!(extra, want, "side_ops_cost w={w}");
        }
        for (w, want) in LIVE_TOGETHER {
            let (_, carries) = tariffs::add_circuit(w, 1, true, true);
            assert_eq!(tariffs::sliced_scratch_peak(w, carries, true), want, "kernel w={w}");
        }
    }

    #[test]
    fn sequential_law_reproduces_the_legacy_max() {
        // Every existing row: scratch negation after (or before) an add never holds both.
        for w in 2..200u32 {
            for shift in [0u32, 1, 5] {
                for (sliced, gidney) in [(false, false), (false, true), (true, false), (true, true)] {
                    let (_, c) = tariffs::add_circuit(w, shift, sliced, gidney);
                    assert_eq!(tariffs::sliced_scratch_peak(w, c, false), c.max(u64::from(w) + 1));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Session;

    fn sample_pp_band() -> Value {
        json!({
            "threshold": 14,
            "k": 2,
            "points": [[false, 0], [false, -1], [false, 1]],
            "ops": [
                [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                [3, 0, 1, 1, 0]
            ]
        })
    }

    #[test]
    fn guard_reconcile_runs_above_2048() {
        let mut s = Session::default();
        let req = json!({
            "mode": "PhaseProduct",
            "bands": [sample_pp_band()],
            "widths": [4096, 4096]
        });
        let r = s.check(&serde_json::to_vec(&req).unwrap());
        assert_eq!(r["ok"], true, "{r}");
        assert_eq!(r["guard_reconciled"], true, "{r}");
    }

    #[test]
    fn guard_reconcile_detects_peak_mismatch_at_8192() {
        let req_val = json!({
            "mode": "PhaseProduct",
            "bands": [sample_pp_band()],
            "widths": [8192, 8192]
        });
        let req_bytes = serde_json::to_vec(&req_val).unwrap();
        let req: Request = serde_json::from_slice(&req_bytes).unwrap();
        let nodes = vec![
            ExtNode {
                widths: vec![8192, 8192],
                offset: None,
                band: Some(0),
                common: vec![4096, 4096],
                children: vec![1, 1, 1],
            },
            ExtNode {
                widths: vec![4096, 4096],
                offset: None,
                band: None,
                common: vec![0, 0],
                children: vec![],
            },
        ];
        let order = vec![0, 1];
        let node_scratch = vec![2, 0];
        let valid_peak = vec![4096, 4096];
        assert!(reconcile_equal_root_dag(&req, &nodes, &order, &node_scratch, &valid_peak).is_ok());
        let mut corrupted_peak = valid_peak;
        corrupted_peak[0] += 1;
        assert!(matches!(
            reconcile_equal_root_dag(&req, &nodes, &order, &node_scratch, &corrupted_peak),
            Err(Error::Disagreement)
        ));
    }

    #[test]
    fn plan_board_q_scales_with_n() {
        assert_eq!(crate::plan::board_q(false, 4096), 8192);
        assert_eq!(crate::plan::board_q(true, 4096), 12288);
        assert_eq!(crate::plan::board_q(false, 2048), 4096);
        assert_eq!(crate::plan::board_q(true, 2048), 6144);
    }
}
