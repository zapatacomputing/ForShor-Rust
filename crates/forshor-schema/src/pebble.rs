//! Reversible pebbling of a design subtree: the `pebble` node parameter, the shape
//! derived from the tree, and the expansion into plain `Seq` / `Adj` connectors.
//!
//! # Status
//!
//! The deliverable here is the verified `pebble` kernel (schedule legality, live-output
//! peak, multiplicity) and the expansion of an accepted schedule into plain `Seq` /
//! `Adj` connectors. The **carrier** below — which design subtree a schedule pebbles,
//! and where its shape comes from — is provisional and is not reachable by participants:
//! no board decodes design trees. In particular a `TreeNode`, as the fold prices it
//! (children run one at a time inside the frame), holds no child output for its own
//! part to read, so it is not a faithful carrier for pebbling; the choice of carrier is
//! open. Nothing here claims that the expansion of a `TreeNode` region equals the
//! unscheduled `TreeNode` tree: the null control compares a Bennett schedule with the
//! region's compute-then-uncompute expansion ([`compute_uncompute`]).
//!
//! # The pebbled region, and where its shape comes from
//!
//! The pebble tree is never declared. It is read off the design tree, because only the
//! tree says which element reads which: an element's data dependencies are the elements
//! nested inside it. The provisional carrier reads that meaning into
//! [`Connector::TreeNode`] (see Status for why this is not settled), so a pebbled region
//! is
//!
//! * a `TreeNode` whose own part (child 0, a [`Node`]) carries the `pebble` parameter —
//!   the region root; and
//! * recursively, each of its sub-parts (children `1..2k`), which must be either a plain
//!   [`Node`] (a pebble node that reads only the region's inputs) or another `TreeNode`
//!   (a pebble node whose sub-parts are its children in the pebble tree).
//!
//! Anywhere the nesting does not carry the data flow — `Seq` and `Par` siblings, whose
//! order rather than nesting states the dependency, and every other connector — the
//! region is refused as [`DESIGN_TREE_PEBBLE_SHAPE_UNSUPPORTED`] rather than guessed at.
//! A `TreeNode` holding a growth-bit reserve (`frame != 0`) is refused by the same rule:
//! the expansion cannot express the reserve.
//!
//! Pebble nodes are numbered in the region's postorder: every node comes after its
//! children and the region root is last, which is the order the kernel's parent array
//! takes. (Preorder cannot be used directly: it puts the root first.) A node's **own
//! work** is what one compute of it executes — the own-part child of a `TreeNode`, or
//! the leaf `Node` itself — never its children, which the schedule computes separately.
//!
//! # What the participant submits
//!
//! Only the schedule, on the region root's own part:
//!
//! For the smallest region, a band node over three plain sub-parts (nodes 0, 1, 2, root
//! 3), Bennett's schedule is
//!
//! ```json
//! {"peak": 4,
//!  "schedule": [["compute", 0], ["compute", 1], ["compute", 2], ["compute", 3],
//!               ["uncompute", 2], ["uncompute", 1], ["uncompute", 0]]}
//! ```
//!
//! `schedule` is a list of `(op, node index)` steps in the postorder numbering, and
//! `peak` the declared bound on simultaneously live outputs.
//!
//! # What is checked
//!
//! * sizes: at most [`MAX_PEBBLE_NODES`] nodes and [`MAX_PEBBLE_STEPS`] steps, and an
//!   expansion within [`MAX_TREE_NODES`], else a `limit` refusal;
//! * every node's own work is clean and adjointable: it must pass the same checks a
//!   child of `Adj` passes ([`DesignTree::validate`]), so measured nodes are refused;
//! * the schedule is a legal reversible pebbling of the derived shape within the
//!   declared peak. That decision belongs to the verified `pebble` kernel, which this
//!   layer cannot depend on: callers pass it in as the `schedule_ok` predicate.
//!
//! # Expansion
//!
//! An accepted schedule expands to `Seq[step_0, ..., step_{L-1}]`, where a compute of
//! node `i` is `i`'s own work and an uncompute is `Adj(own work of i)`. The root's copy
//! drops its `pebble` parameter. A legal schedule never repeats a step back to back (a
//! second compute needs an uncompute in between), so no `Repeat` arises.

use serde_json::Value;

use crate::design_tree::{Connector, DesignTree, Node, Tree, MAX_TREE_NODES};
use crate::envelope::{Refusal, RefusalClass};

pub const PEBBLE_PARAM: &str = "pebble";
/// Largest pebbled region (pebble nodes). Equal to the kernel's cap.
pub const MAX_PEBBLE_NODES: usize = 1024;
/// Longest schedule. Equal to the kernel's cap.
pub const MAX_PEBBLE_STEPS: usize = 65536;

/// The code design-tree validation returns for any `pebble` parameter in this release.
pub const DESIGN_TREE_PEBBLE_WAIT: &str = "design_tree_pebble_wait";
pub const DESIGN_TREE_PEBBLE_MALFORMED: &str = "design_tree_pebble_malformed";
pub const DESIGN_TREE_PEBBLE_TOO_LARGE: &str = "design_tree_pebble_too_large";
pub const DESIGN_TREE_PEBBLE_NOT_REVERSIBLE: &str = "design_tree_pebble_not_reversible";
pub const DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED: &str = "design_tree_pebble_schedule_refused";
pub const DESIGN_TREE_PEBBLE_SHAPE_UNSUPPORTED: &str = "design_tree_pebble_shape_unsupported";

fn rule(code: &str, reason: impl Into<String>) -> Refusal {
    Refusal::new(code, RefusalClass::Rejection, reason)
}

fn limit(reason: impl Into<String>) -> Refusal {
    Refusal::new(DESIGN_TREE_PEBBLE_TOO_LARGE, RefusalClass::Limit, reason)
}

fn unsupported(reason: impl Into<String>) -> Refusal {
    rule(DESIGN_TREE_PEBBLE_SHAPE_UNSUPPORTED, reason)
}

/// A participant's schedule: steps `(ops[t], nodes[t])`, `true` = compute, and the
/// declared peak. The shape it runs on is derived, never submitted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PebbleSchedule {
    pub ops: Vec<bool>,
    pub nodes: Vec<u32>,
    pub peak: u64,
}

/// A pebbled region read off the design tree: one own-work tree per pebble node and the
/// parent array, both in postorder (root last, `parent[root] == root`).
#[derive(Clone, Debug, PartialEq)]
pub struct PebbleRegion {
    pub own: Vec<Tree>,
    pub parent: Vec<u32>,
}

impl PebbleRegion {
    pub fn len(&self) -> usize {
        self.own.len()
    }

    pub fn is_empty(&self) -> bool {
        self.own.is_empty()
    }

    /// Children of node `v` in the pebble tree.
    pub fn children(&self, v: u32) -> Vec<u32> {
        let root = self.parent.len() as u32 - 1;
        (0..root).filter(|c| self.parent[*c as usize] == v).collect()
    }
}

impl PebbleSchedule {
    /// Bennett's schedule over `k` nodes: compute every node in postorder, keep the
    /// root, uncompute the rest in reverse. Peak = every node live at once.
    pub fn bennett(k: usize) -> Self {
        let k = k as u32;
        let mut ops = Vec::new();
        let mut nodes = Vec::new();
        for i in 0..k {
            ops.push(true);
            nodes.push(i);
        }
        for i in (0..k.saturating_sub(1)).rev() {
            ops.push(false);
            nodes.push(i);
        }
        Self { ops, nodes, peak: k as u64 }
    }

    /// Parses the `pebble` parameter of a region with `k` nodes.
    pub fn parse(v: &Value, k: usize) -> Result<Self, Refusal> {
        let bad = |why: &str| rule(DESIGN_TREE_PEBBLE_MALFORMED, format!("pebble parameter: {why}"));
        let obj = v.as_object().ok_or_else(|| bad("must be an object"))?;
        if let Some(key) = obj.keys().find(|key| !matches!(key.as_str(), "schedule" | "peak")) {
            return Err(bad(&format!("unknown field {key:?} (the pebble tree is read from the design tree)")));
        }
        if k > MAX_PEBBLE_NODES {
            return Err(limit(format!("pebbled region has {k} nodes, above the limit {MAX_PEBBLE_NODES}")));
        }
        let steps = obj.get("schedule").and_then(Value::as_array).ok_or_else(|| bad("schedule must be an array"))?;
        if steps.len() > MAX_PEBBLE_STEPS {
            return Err(limit(format!("schedule has {} steps, above the limit {MAX_PEBBLE_STEPS}", steps.len())));
        }
        let mut ops = Vec::with_capacity(steps.len());
        let mut nodes = Vec::with_capacity(steps.len());
        for (t, step) in steps.iter().enumerate() {
            let pair = step.as_array().filter(|p| p.len() == 2).ok_or_else(|| {
                bad(&format!("schedule[{t}] must be [op, node]"))
            })?;
            let op = match pair[0].as_str() {
                Some("compute") => true,
                Some("uncompute") => false,
                _ => return Err(bad(&format!("schedule[{t}] op must be \"compute\" or \"uncompute\""))),
            };
            let node = pair[1].as_u64().filter(|x| (*x as usize) < k).ok_or_else(|| {
                bad(&format!("schedule[{t}] node must be an index below {k}"))
            })?;
            ops.push(op);
            nodes.push(node as u32);
        }
        let peak = obj.get("peak").and_then(Value::as_u64).ok_or_else(|| bad("peak must be an unsigned integer"))?;
        Ok(Self { ops, nodes, peak })
    }

    /// The `pebble` parameter value this schedule parses from.
    pub fn to_param(&self) -> Value {
        let schedule: Vec<Value> = self
            .ops
            .iter()
            .zip(&self.nodes)
            .map(|(op, n)| Value::from(vec![Value::from(if *op { "compute" } else { "uncompute" }), Value::from(*n)]))
            .collect();
        serde_json::json!({"schedule": schedule, "peak": self.peak})
    }
}

fn strip_pebble(t: &Tree) -> Tree {
    match t {
        Tree::Node(n) => {
            let mut n: Node = n.clone();
            n.params.remove(PEBBLE_PARAM);
            Tree::Node(n)
        }
        other => other.clone(),
    }
}

/// Is `t` the root of a pebbled region (a `TreeNode` whose own part carries `pebble`)?
pub fn is_region_root(t: &Tree) -> bool {
    match t {
        Tree::Conn { conn: Connector::TreeNode { .. }, children } => {
            matches!(children.first(), Some(Tree::Node(n)) if n.params.contains_key(PEBBLE_PARAM))
        }
        _ => false,
    }
}

/// Reads the pebble tree off a region root: own work per node and the parent array,
/// both in postorder.
pub fn region_of(root: &Tree) -> Result<PebbleRegion, Refusal> {
    let mut r = PebbleRegion { own: Vec::new(), parent: Vec::new() };
    let top = collect(root, &mut r, true)?;
    debug_assert_eq!(top as usize, r.parent.len() - 1);
    r.parent[top as usize] = top;
    Ok(r)
}

// Depth is bounded by the validated connector depth (MAX_FOLD_DEPTH).
fn collect(el: &Tree, r: &mut PebbleRegion, is_root: bool) -> Result<u32, Refusal> {
    if r.own.len() >= MAX_PEBBLE_NODES {
        return Err(limit(format!("pebbled region exceeds the node limit {MAX_PEBBLE_NODES}")));
    }
    let push = |r: &mut PebbleRegion, own: Tree| -> u32 {
        r.own.push(own);
        r.parent.push(0);
        (r.parent.len() - 1) as u32
    };
    match el {
        Tree::Node(n) => {
            if n.params.contains_key(PEBBLE_PARAM) {
                return Err(rule(
                    DESIGN_TREE_PEBBLE_MALFORMED,
                    format!("node {:?} carries a pebble schedule inside another pebbled region", n.provider),
                ));
            }
            Ok(push(r, strip_pebble(el)))
        }
        Tree::Conn { conn: Connector::TreeNode { frame, .. }, children } => {
            if *frame != 0 {
                return Err(unsupported(format!(
                    "a pebbled band node holds a growth-bit reserve (frame {frame}); the expansion cannot express it"
                )));
            }
            let own = children.first().ok_or_else(|| unsupported("a band node needs its own part"))?;
            let Tree::Node(n) = own else {
                return Err(unsupported("the own part of a pebbled band node must be a node"));
            };
            if n.params.contains_key(PEBBLE_PARAM) && !is_root {
                return Err(rule(
                    DESIGN_TREE_PEBBLE_MALFORMED,
                    "a pebble schedule sits inside another pebbled region",
                ));
            }
            let mut kids = Vec::with_capacity(children.len() - 1);
            for c in &children[1..] {
                kids.push(collect(c, r, false)?);
            }
            let me = push(r, strip_pebble(own));
            for k in kids {
                r.parent[k as usize] = me;
            }
            Ok(me)
        }
        Tree::Conn { conn, .. } => Err(unsupported(format!(
            "{conn:?} nests its children without stating which reads which, so a pebbling over it \
             cannot be checked; only band nodes and plain nodes can be pebbled"
        ))),
    }
}

/// Every pebble node's own work must be uncomputable: it passes exactly the checks a
/// child of `Adj` passes (coherent and adjointable nodes, no measured overlays).
fn check_reversible(r: &PebbleRegion) -> Result<(), Refusal> {
    for (i, own) in r.own.iter().enumerate() {
        let probe = DesignTree {
            schema: crate::design_tree::DESIGN_TREE_SCHEMA.into(),
            geometry: None,
            root: Tree::Conn { conn: Connector::Adj, children: vec![own.clone()] },
        };
        if let Err(e) = probe.validate() {
            return Err(rule(
                DESIGN_TREE_PEBBLE_NOT_REVERSIBLE,
                format!("the own work of pebbled node {i} is not clean and adjointable: {}", e.reason),
            ));
        }
    }
    Ok(())
}

/// The plain connectors an accepted schedule stands for. Pure; does not check legality.
pub fn expand_schedule(r: &PebbleRegion, s: &PebbleSchedule) -> Tree {
    let steps = s
        .ops
        .iter()
        .zip(&s.nodes)
        .map(|(op, n)| {
            let c = r.own[*n as usize].clone();
            if *op { c } else { Tree::Conn { conn: Connector::Adj, children: vec![c] } }
        })
        .collect();
    Tree::Conn { conn: Connector::Seq, children: steps }
}

/// The unscheduled region's compute-then-uncompute shape: every node's own work in
/// postorder, then every one but the root in reverse, each under `Adj`.
pub fn compute_uncompute(r: &PebbleRegion) -> Tree {
    let mut steps = r.own.clone();
    for own in r.own.iter().take(r.own.len().saturating_sub(1)).rev() {
        steps.push(Tree::Conn { conn: Connector::Adj, children: vec![own.clone()] });
    }
    Tree::Conn { conn: Connector::Seq, children: steps }
}

/// Validates one pebbled region and returns its shape and schedule.
pub fn check_pebbled(
    root: &Tree,
    schedule_ok: &dyn Fn(&PebbleRegion, &PebbleSchedule) -> bool,
) -> Result<(PebbleRegion, PebbleSchedule), Refusal> {
    let Tree::Conn { children, .. } = root else {
        return Err(rule(DESIGN_TREE_PEBBLE_MALFORMED, "a pebbled region is rooted in a band node"));
    };
    let Some(Tree::Node(own)) = children.first() else {
        return Err(rule(DESIGN_TREE_PEBBLE_MALFORMED, "a pebbled region is rooted in a band node"));
    };
    let param = own
        .params
        .get(PEBBLE_PARAM)
        .cloned()
        .ok_or_else(|| rule(DESIGN_TREE_PEBBLE_MALFORMED, "a pebbled region carries its schedule on its own part"))?;
    let r = region_of(root)?;
    let s = PebbleSchedule::parse(&param, r.len())?;
    check_reversible(&r)?;
    if !schedule_ok(&r, &s) {
        return Err(rule(
            DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED,
            "the pebble schedule is not a legal reversible pebbling of this subtree within the declared peak",
        ));
    }
    Ok((r, s))
}

/// Validates `tree` (the one walk that tolerates the `pebble` parameter, which
/// `DesignTree::validate` refuses), then replaces every pebbled region by its expansion. A `pebble`
/// parameter anywhere but on the own part of a band node is refused.
pub fn expand_pebbles(
    tree: &DesignTree,
    schedule_ok: &dyn Fn(&PebbleRegion, &PebbleSchedule) -> bool,
) -> Result<DesignTree, Refusal> {
    tree.validate_structure()?;
    let mut budget = MAX_TREE_NODES;
    let root = expand_tree(&tree.root, schedule_ok, &mut budget)?;
    let out = DesignTree { schema: tree.schema.clone(), geometry: tree.geometry.clone(), root };
    out.validate_structure()?;
    Ok(out)
}

fn size(t: &Tree) -> usize {
    let mut stack = vec![t];
    let mut n = 0usize;
    while let Some(t) = stack.pop() {
        n += 1;
        if let Tree::Conn { children, .. } = t {
            stack.extend(children.iter());
        }
    }
    n
}

// Recursion depth is bounded by the validated connector depth (MAX_FOLD_DEPTH).
fn expand_tree(
    t: &Tree,
    ok: &dyn Fn(&PebbleRegion, &PebbleSchedule) -> bool,
    budget: &mut usize,
) -> Result<Tree, Refusal> {
    if is_region_root(t) {
        let (r, s) = check_pebbled(t, ok)?;
        let sizes: Vec<usize> = r.own.iter().map(size).collect();
        let mut total = 1usize;
        for (op, n) in s.ops.iter().zip(&s.nodes) {
            total = total.saturating_add(sizes[*n as usize] + usize::from(!*op));
        }
        if total > *budget {
            return Err(limit("the pebble expansion exceeds the design tree element limit"));
        }
        *budget -= total;
        return Ok(expand_schedule(&r, &s));
    }
    match t {
        Tree::Node(n) => {
            if n.params.contains_key(PEBBLE_PARAM) {
                return Err(rule(
                    DESIGN_TREE_PEBBLE_MALFORMED,
                    format!(
                        "node {:?} carries a pebble schedule but is not the own part of a band node",
                        n.provider
                    ),
                ));
            }
            Ok(t.clone())
        }
        Tree::Conn { conn, children } => {
            let mut out = Vec::with_capacity(children.len());
            for c in children {
                out.push(expand_tree(c, ok, budget)?);
            }
            Ok(Tree::Conn { conn: conn.clone(), children: out })
        }
    }
}
