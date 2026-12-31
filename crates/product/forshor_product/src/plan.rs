//! Ordered DAG. Explicit children carry their own point width. A delegated
//! subtree is keyed by its common operand width, never by the parent index.
use crate::table::Table;
use crate::wire::Request;
use crate::{Error, Outcome};
use guard::Node;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Route {
    Bands,
    Explicit(usize),
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Site {
    width: u32,
    route: Route,
    signed: bool,
}

#[derive(Serialize)]
#[serde(remote = "Node")]
struct NodeWire {
    width: u32,
    signed: bool,
    offset: Option<usize>,
    band: Option<usize>,
    common: u32,
    // Array index = checkpoint position. A zero-width shaved call has no body.
    children: Vec<Option<usize>>,
    proposal: Option<(usize, u32)>,
    targets: Vec<(u32, bool)>,
}

#[derive(Serialize)]
#[serde(transparent)]
struct Rendered<'a>(#[serde(with = "NodeWire")] &'a Node);

fn render_graph<S: serde::Serializer>(graph: &[Node], serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(graph.iter().map(Rendered))
}

pub type Census = Vec<(u32, i32, u32, serde_json::Value)>;

#[derive(Serialize)]
pub struct Plan {
    pub nodes: Census,
    #[serde(serialize_with = "render_graph")]
    pub graph: Vec<Node>,
    pub calls: String,
    pub resources: Value,
}

fn offsets(tree: &[u32]) -> Outcome<(Vec<Vec<usize>>, Vec<usize>)> {
    // Dispatch has checked the entire preorder, even descendants under a stop.
    // Resolve child starts iteratively so a deep input never recurses in Rust.
    let mut children = vec![Vec::new(); tree.len()];
    let mut ends = vec![0usize; tree.len()];
    let mut pending: Vec<(usize, usize)> = Vec::new();
    let mut pos = 0;
    while pos < tree.len() {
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
    Ok((children, ends))
}

fn add_site(site: Site, ids: &mut BTreeMap<Site, usize>, queue: &mut Vec<Site>) -> usize {
    *ids.entry(site).or_insert_with(|| {
        queue.push(site);
        queue.len() - 1
    })
}

pub(crate) fn board_q(triple: bool, root: u32) -> u64 {
    (if triple { 3u64 } else { 2 }) * u64::from(root)
}

fn summarize(req: &Request, graph: Vec<Node>, root: u32, census: bool) -> Outcome<Plan> {
    // Each edge shrinks, so this is a topological order even across shared calls.
    let mut order: Vec<_> = (0..graph.len()).collect();
    order.sort_unstable_by_key(|&i| std::cmp::Reverse(graph[i].width));
    let mut weights = vec![BigUint::zero(); graph.len()];
    weights[0] = BigUint::one();
    let mut grouped = BTreeMap::new();
    let mut calls = BigUint::zero();
    for &i in &order {
        let node = &graph[i];
        let count = std::mem::take(&mut weights[i]);
        calls += &count;
        let key = (node.width, node.band.map_or(-1, |k| k as i32), node.common);
        *grouped.entry(key).or_insert_with(BigUint::zero) += &count;
        for &child in node.children.iter().flatten() {
            weights[child] += &count;
        }
    }
    check_sum(&graph, &order, &vec![1; graph.len()], &calls)?;
    let resources = if req.shave() {
        let wire = serde_json::to_vec(req).map_err(|_| Error::Disagreement)?;
        let request: Value = serde_json::from_slice(&wire).map_err(|_| Error::Disagreement)?;
        let mut bill = borrow_cost::price(&request).map_err(|_| Error::Disagreement)?;
        check_borrow(&graph, &order, &bill, req.triple(), root)?;
        bill["basis"] = json!("legacy_internal_borrow");
        bill["T_label"] = bill["T_kind"].clone();
        bill
    } else if census {
        price(req, &graph, &order, &grouped, root)?
    } else {
        // A design the design pricer prices: only the labels of its bill are
        // structural; its counts and widths are filled in by that pricer.
        json!({"basis":"legacy_single_product", "delta":0.01, "Q_label":"live_circuit_peak", "adder": req.adder})
    };
    let nodes = grouped
        .into_iter()
        .map(|((w, band, common), count)| {
            let weight = match count.to_u64() {
                Some(n) => serde_json::Value::from(n),
                None => serde_json::Value::String(count.to_string()),
            };
            (w, band, common, weight)
        })
        .collect();
    Ok(Plan {
        nodes,
        graph,
        calls: calls.to_string(),
        resources,
    })
}

fn natural(value: &Value) -> Outcome<BigUint> {
    if let Some(n) = value.as_u64() {
        return Ok(n.into());
    }
    value
        .as_str()
        .and_then(|text| text.parse().ok())
        .ok_or(Error::Disagreement)
}

fn check_borrow(graph: &[Node], order: &[usize], bill: &Value, triple: bool, root: u32) -> Outcome<()> {
    let primitives = &bill["primitive_census"];
    let counts = &bill["counts"];
    let leaves = natural(&bill["leaf_calls"])?;
    let units: Vec<_> = graph
        .iter()
        .map(|node| u64::from(node.band.is_none()))
        .collect();
    check_sum(graph, order, &units, &leaves)?;
    let slices = if triple {
        let slice = &bill["slices"];
        let buckets = slice["signed_pp_roots_by_width"]
            .as_object()
            .ok_or(Error::Disagreement)?;
        let mut roots = BigUint::zero();
        for count in buckets.values() {
            roots += natural(count)?;
        }
        if !guard::slice_triplet(
            &natural(&slice["overflow_calls_per_axis"])?.to_u32_digits(),
            &natural(&slice["empty_per_axis"])?.to_u32_digits(),
            &roots.to_u32_digits(),
        ) {
            return Err(Error::Disagreement);
        }
        natural(&bill["slices"]["primitive_census"]["NL"])?
    } else {
        BigUint::zero()
    };
    let digits = |n: &Value| natural(n).map(|n| n.to_u32_digits());
    // A Gidney adder's ANDs are Toffoli-class units: the bill's base counts both.
    let units = |a: &Value, b: &Value| -> Outcome<Vec<u32>> {
        Ok((natural(a)? + natural(b)?).to_u32_digits())
    };
    let board_q = board_q(triple, root);
    let adder_peak = bill["adder_peak"].as_u64().ok_or(Error::Disagreement)?;
    if counts["cnot"] != counts["clifford"]
        || bill["Q"].as_u64() != board_q.checked_add(adder_peak)
        || (bill["adder"] == "cuccaro" && adder_peak > 1)
        || !guard::borrow_bill(
            &units(&primitives["TOF"], &primitives["AND"])?,
            &digits(&primitives["CNOT"])?,
            &digits(&primitives["CP"])?,
            &digits(&primitives["CCP"])?,
            &units(&counts["toffoli"], &counts["and"])?,
            &digits(&counts["clifford"])?,
            &digits(&counts["rotation"])?,
            &digits(&bill["base"])?,
            &leaves.to_u32_digits(),
            &slices.to_u32_digits(),
            &digits(&primitives["NL"])?,
        )
    {
        return Err(Error::Disagreement);
    }
    Ok(())
}

// Fold in the opposite direction from occurrence counting. The checked
// base-2^32 equations bind all individual children, including repeated IDs.
fn check_sum(graph: &[Node], order: &[usize], units: &[u64], expected: &BigUint) -> Outcome<()> {
    let mut values = vec![BigUint::zero(); graph.len()];
    for &i in order.iter().rev() {
        let mut subtotal = BigUint::from(units[i]);
        for &j in graph[i].children.iter().flatten() {
            subtotal += &values[j];
        }
        values[i] = subtotal;
    }
    if &values[0] != expected {
        return Err(Error::Disagreement);
    }
    let digits: Vec<_> = values.iter().map(BigUint::to_u32_digits).collect();
    if !guard::reconciles(graph, units, &digits) {
        return Err(Error::Disagreement);
    }
    Ok(())
}

fn price(
    req: &Request,
    graph: &[Node],
    order: &[usize],
    groups: &BTreeMap<(u32, i32, u32), BigUint>,
    root: u32,
) -> Outcome<Value> {
    let sides: u64 = if req.triple() { 3 } else { 2 };
    let mut toffoli = BigUint::zero();
    let mut ands = BigUint::zero();
    let mut rotations = BigUint::zero();
    let mut leaves = BigUint::zero();
    let mut scratch = BTreeMap::new();
    let mut local = BTreeMap::new();
    for (&(width, band, child), count) in groups {
        if band < 0 {
            let (tof, and_count, rot) =
                tariffs::leaf(width, req.triple()).ok_or(Error::Refused("leaf_width"))?;
            toffoli += count * tof;
            ands += count * and_count;
            rotations += count * rot;
            leaves += count;
            local.insert((width, band, child), [tof, and_count, rot, 1]);
            continue;
        }
        let mut tof = 0u64;
        let mut add = 0u64;
        let mut extra = 0u64;
        let gidney = req.adder.is_gidney();
        for op in &req.bands[band as usize].ops {
            match op[0] {
                2 => {
                    tof += tariffs::negation(child, req.scratch_negation);
                    extra = extra.max(if req.scratch_negation {
                        u64::from(child) + 1
                    } else {
                        1
                    });
                }
                3 => {
                    let (units, anc) = tariffs::add_circuit(child, op[4], req.sliced_add, gidney);
                    add += units;
                    extra = extra.max(anc);
                }
                _ => (),
            }
        }
        let terms = guard::local_terms(
            &req.bands[band as usize].ops,
            child,
            req.triple(),
            req.scratch_negation,
            req.sliced_add,
            gidney,
            u64::from(root),
        )
        .ok_or(Error::Disagreement)?;
        if terms != (sides * tof, sides * add, extra) {
            return Err(Error::Disagreement);
        }
        local.insert((width, band, child), [terms.0, terms.1, 0, 0]);
        toffoli += count * terms.0;
        ands += count * terms.1;
        scratch.insert((band as usize, child), extra);
    }
    for (channel, expected) in [&toffoli, &ands, &rotations, &leaves]
        .into_iter()
        .enumerate()
    {
        let units: Vec<_> = graph
            .iter()
            .map(|n| local[&(n.width, n.band.map_or(-1, |b| b as i32), n.common)][channel])
            .collect();
        check_sum(graph, order, &units, expected)?;
    }
    // Live workspace depends on the path, not on the node histogram. Every
    // node holds its growth bits; under them run, one at a time, its own
    // operations (largest single-operation scratch) and its children. A leaf
    // holds what its own circuit holds (`tariffs::leaf_need`), so Q and T of a
    // leaf come from the same circuit.
    let mut peak = vec![0u64; graph.len()];
    for &i in order.iter().rev() {
        let node = &graph[i];
        if let Some(band) = node.band {
            let k = req.bands[band].k.unwrap_or(2);
            let growth = (u32::from(k) * node.common).saturating_sub(node.width);
            let own = scratch[&(band, node.common)];
            let child_peaks: Vec<_> = node.children.iter().flatten().map(|&id| peak[id]).collect();
            let kids = child_peaks.iter().copied().max().unwrap_or(0);
            peak[i] = sides * u64::from(growth) + kids.max(own);
            if !guard::check_peak(sides * u64::from(growth), own, &child_peaks, peak[i]) {
                return Err(Error::Disagreement);
            }
        } else {
            let w = node.width;
            peak[i] = if req.triple() {
                tariffs::triple_leaf_need(w, w, w, false)
            } else {
                tariffs::leaf_need(w, w, false)
            };
        }
    }
    let tail = 0u64;
    let live = sides * u64::from(root) + peak[0] + tail;
    let base = (&toffoli + &ands) * 4u32;
    let fit = base.to_f64().zip(rotations.to_f64()).and_then(|(t, r)| {
        let cost = if r == 0.0 {
            t
        } else {
            t + r * (3.075 * (r / 0.005).log2() + 0.86).max(1.0)
        };
        cost.is_finite().then_some(cost)
    });
    let label = if fit.is_some() { "FIT" } else { "FIT_OVERFLOW" };
    Ok(
        json!({"basis":"legacy_single_product", "delta":0.01, "T_label":label, "T":fit,
           "Q_label":"live_circuit_peak", "Q":live, "adder": req.adder, "base_T":base.to_string(), "leaves":leaves.to_string(),
           "toffoli":toffoli.to_string(), "and":ands.to_string(), "rotations":rotations.to_string()}),
    )
}

fn check_chain(tables: &[Rc<Table>], thresholds: &[u64], canonical: bool, root: u32) -> Outcome<()> {
    let mut width = root;
    while let Some(i) = dispatch::select(thresholds, width.into()) {
        let table = &tables[i];
        let child = if canonical {
            table.canonical_width(width)
        } else {
            table.widths(width).0
        };
        if product_kernel::plan_step(width, table.k, child, false) != 1 {
            return Err(Error::Refused("nonshrinking_band"));
        }
        width = child;
    }
    Ok(())
}

pub fn plan_for(
    req: &Request,
    tables: &[Rc<Table>],
    thresholds: &[u64],
    evidence: &[guard::InputBand],
    root: u32,
    census: bool,
) -> Outcome<Plan> {
    if req.shave() && req.single_tree().is_none() {
        if dispatch::select(thresholds, u64::from(root)).is_none() {
            return Err(Error::Refused("uncovered_shave"));
        }
        if req.triple() || tables.iter().any(|t| t.general) {
            check_chain(tables, thresholds, false, root)?;
        }
        if !req.triple() {
            check_chain(tables, thresholds, true, root)?;
        }
    }
    let tree = req.single_tree().unwrap_or_default();
    let (children, ends) = offsets(tree)?;
    let route_at = |pos| {
        if tree[pos] == 1 {
            Route::Bands
        } else {
            Route::Explicit(pos)
        }
    };
    let root_site = Site {
        width: root,
        signed: true,
        route: if tree.is_empty() {
            Route::Bands
        } else {
            route_at(0)
        },
    };
    let mut queue = vec![root_site];
    let mut ids = BTreeMap::from([(root_site, 0)]);
    let mut graph = Vec::new();
    let mut memo = BTreeMap::new();
    let mut edge_count = 0usize;
    while graph.len() < queue.len() {
        let Site {
            width,
            route,
            signed,
        } = queue[graph.len()];
        let (selected, offset) = match route {
            Route::Bands => (dispatch::select(thresholds, width.into()), None),
            Route::Explicit(i) if tree[i] == 0 => (None, Some(i)),
            Route::Explicit(i) => (Some(tree[i + 1] as usize), Some(i)),
        };
        let mut node = Node {
            width,
            signed,
            offset,
            band: None,
            common: 0,
            children: vec![],
            proposal: None,
            targets: vec![],
        };
        if let Some(index) = selected {
            let table = &tables[index];
            let k = u32::from(table.k);
            if req.shave() {
                // Primary calls only here. The native borrow ledger separately
                // binds compensation, cleanup and the controlled PP slices.
                let limb = width / k;
                node.proposal = Some((index, limb));
                if limb != 0 {
                    node.band = Some(index);
                    for (i, &(dest, single)) in table.shave_rows.iter().enumerate() {
                        let top = dest + 1 == k as usize;
                        let register = if top { width - limb * (k - 1) } else { limb };
                        let child = register - u32::from(!single);
                        let child_signed = !req.triple() || (single && top && signed);
                        node.targets.push((child, child_signed));
                        node.common = node.common.max(child);
                        let next = offset.map_or(Route::Bands, |pos| route_at(children[pos][i]));
                        let id = (child != 0).then(|| {
                            add_site(
                                Site {
                                    width: child,
                                    route: next,
                                    signed: child_signed,
                                },
                                &mut ids,
                                &mut queue,
                            )
                        });
                        node.children.push(id);
                    }
                }
            } else {
                let (common, narrow) = memo
                    .entry((index, width))
                    .or_insert_with(|| table.widths(width));
                node.proposal = Some((index, *common));
                match product_kernel::plan_step(width, table.k, *common, req.single_tree().is_some()) {
                    0 => (),
                    1 => {
                        node.band = Some(index);
                        node.common = *common;
                        for (i, &narrow_width) in narrow.iter().enumerate() {
                            let (child, route) = match offset {
                                None => (*common, Route::Bands),
                                Some(pos) => (narrow_width, route_at(children[pos][i])),
                            };
                            node.targets.push((child, true));
                            let id = add_site(
                                Site {
                                    width: child,
                                    route,
                                    signed: true,
                                },
                                &mut ids,
                                &mut queue,
                            );
                            node.children.push(Some(id));
                        }
                    }
                    _ => return Err(Error::Refused("nonshrinking_band")),
                }
            }
        }
        edge_count += node.children.len();
        if edge_count > 1_000_000 {
            return Err(Error::Limit("graph_edges"));
        }
        graph.push(node);
    }
    let ks: Vec<_> = tables.iter().map(|t| t.k).collect();
    let mut parents = vec![(usize::MAX, 0); graph.len()];
    for (p, node) in graph.iter().enumerate() {
        for (j, child) in node.children.iter().enumerate() {
            if let Some(c) = child {
                let parent = parents.get_mut(*c).ok_or(Error::Disagreement)?;
                if parent.0 > p {
                    *parent = (p, j);
                }
            }
        }
    }
    if !guard::accept(
        evidence,
        &ks,
        thresholds,
        tree,
        req.single_tree().is_some(),
        req.exact_widths,
        req.triple(),
        req.scratch_negation,
        req.sliced_add,
        req.shave(),
        &graph,
        &ends,
        &children,
        &parents,
        u64::from(root),
    ) {
        return Err(Error::Disagreement);
    }
    summarize(req, graph, root, census)
}
