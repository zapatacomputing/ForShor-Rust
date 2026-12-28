//! Reversible pebbling of a design subtree: the `pebble` node parameter, its
//! validation, and its expansion into plain `Seq` / `Adj` connectors.
//!
//! # Where the schedule lives
//!
//! A pebbled subtree is a `Seq` whose children are the pebbled nodes, listed children
//! before parents (the unscheduled compute order), with the subtree's root last. The
//! root (the `Seq`'s last child, a [`Node`]) carries the schedule as its `pebble`
//! parameter; there is no new connector and no new tree field:
//!
//! ```json
//! {"parents": [2, 2, null], "peak": 3,
//!  "schedule": [["compute", 0], ["compute", 1], ["compute", 2],
//!               ["uncompute", 1], ["uncompute", 0]]}
//! ```
//!
//! `parents[i]` is the index (within the `Seq`) of child `i`'s parent; the root's entry
//! is `null`. `schedule` is a list of `(op, child index)` steps and `peak` the declared
//! bound on simultaneously live outputs. A child may itself be any subtree; it is one
//! pebbled node.
//!
//! # What is checked
//!
//! * sizes: at most [`MAX_PEBBLE_NODES`] children and [`MAX_PEBBLE_STEPS`] steps, and an
//!   expansion within [`MAX_TREE_NODES`], else a `limit` refusal;
//! * every pebbled child is clean and adjointable: it must pass the same checks a child
//!   of `Adj` passes ([`DesignTree::validate`]), so measured nodes are refused;
//! * the schedule itself is a legal reversible pebbling within the declared peak. That
//!   decision belongs to the verified `pebble` kernel, which this layer cannot depend
//!   on: callers pass it in as the `schedule_ok` predicate.
//!
//! # Expansion
//!
//! An accepted schedule expands to `Seq[step_0, ..., step_{L-1}]` where a compute of
//! child `i` is child `i` itself and an uncompute is `Adj(child i)`. The root's copy
//! drops its `pebble` parameter. A legal schedule never repeats a step back to back (a
//! second compute needs an uncompute in between), so no `Repeat` arises.

use serde_json::Value;

use crate::design_tree::{Connector, DesignTree, Node, Tree, MAX_TREE_NODES};
use crate::envelope::{Refusal, RefusalClass};

pub const PEBBLE_PARAM: &str = "pebble";
/// Largest pebbled subtree (children of the `Seq`). Equal to the kernel's cap.
pub const MAX_PEBBLE_NODES: usize = 1024;
/// Longest schedule. Equal to the kernel's cap.
pub const MAX_PEBBLE_STEPS: usize = 65536;

pub const DESIGN_TREE_PEBBLE_MALFORMED: &str = "design_tree_pebble_malformed";
pub const DESIGN_TREE_PEBBLE_TOO_LARGE: &str = "design_tree_pebble_too_large";
pub const DESIGN_TREE_PEBBLE_NOT_REVERSIBLE: &str = "design_tree_pebble_not_reversible";
pub const DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED: &str = "design_tree_pebble_schedule_refused";

fn rule(code: &str, reason: impl Into<String>) -> Refusal {
    Refusal::new(code, RefusalClass::Rejection, reason)
}

fn limit(reason: impl Into<String>) -> Refusal {
    Refusal::new(DESIGN_TREE_PEBBLE_TOO_LARGE, RefusalClass::Limit, reason)
}

/// A parsed schedule in the kernel's encoding: `parent` (root = last, `parent[root] =
/// root`), steps `(ops[t], nodes[t])` with `true` = compute, and the declared peak.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PebbleSchedule {
    pub parent: Vec<u32>,
    pub ops: Vec<bool>,
    pub nodes: Vec<u32>,
    pub peak: u64,
}

impl PebbleSchedule {
    /// Bennett's schedule: compute every node in order, keep the root, uncompute the
    /// rest in reverse. Peak = every node live at once.
    pub fn bennett(parent: Vec<u32>) -> Self {
        let k = parent.len() as u32;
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
        Self { parent, ops, nodes, peak: k as u64 }
    }

    /// Parses the `pebble` parameter of a subtree with `k` children.
    pub fn parse(v: &Value, k: usize) -> Result<Self, Refusal> {
        let bad = |why: &str| rule(DESIGN_TREE_PEBBLE_MALFORMED, format!("pebble parameter: {why}"));
        let obj = v.as_object().ok_or_else(|| bad("must be an object"))?;
        if let Some(key) = obj.keys().find(|key| !matches!(key.as_str(), "parents" | "schedule" | "peak")) {
            return Err(bad(&format!("unknown field {key:?}")));
        }
        if k > MAX_PEBBLE_NODES {
            return Err(limit(format!("pebbled subtree has {k} nodes, above the limit {MAX_PEBBLE_NODES}")));
        }
        let parents = obj.get("parents").and_then(Value::as_array).ok_or_else(|| bad("parents must be an array"))?;
        if parents.len() != k {
            return Err(bad(&format!("parents has {} entries for {k} nodes", parents.len())));
        }
        let mut parent = Vec::with_capacity(k);
        for (i, p) in parents.iter().enumerate() {
            let root = i + 1 == k;
            match (root, p) {
                (true, Value::Null) => parent.push(i as u32),
                (false, p) => {
                    let idx = p.as_u64().and_then(|x| u32::try_from(x).ok()).ok_or_else(|| {
                        bad(&format!("parents[{i}] must be a node index"))
                    })?;
                    parent.push(idx);
                }
                (true, _) => return Err(bad("the root's parent must be null")),
            }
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
        Ok(Self { parent, ops, nodes, peak })
    }

    /// The `pebble` parameter value this schedule parses from.
    pub fn to_param(&self) -> Value {
        let k = self.parent.len();
        let parents: Vec<Value> = self
            .parent
            .iter()
            .enumerate()
            .map(|(i, p)| if i + 1 == k { Value::Null } else { Value::from(*p) })
            .collect();
        let schedule: Vec<Value> = self
            .ops
            .iter()
            .zip(&self.nodes)
            .map(|(op, n)| Value::from(vec![Value::from(if *op { "compute" } else { "uncompute" }), Value::from(*n)]))
            .collect();
        serde_json::json!({"parents": parents, "schedule": schedule, "peak": self.peak})
    }
}

/// If `t` is a pebbled subtree, its children (root last).
fn pebbled_children(t: &Tree) -> Option<&[Tree]> {
    match t {
        Tree::Conn { conn: Connector::Seq, children } => match children.last() {
            Some(Tree::Node(n)) if n.params.contains_key(PEBBLE_PARAM) => Some(children),
            _ => None,
        },
        _ => None,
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

/// Every pebbled child must be uncomputable: it passes exactly the checks a child of
/// `Adj` passes (coherent and adjointable nodes, no measured overlays).
fn check_reversible(children: &[Tree]) -> Result<(), Refusal> {
    for (i, c) in children.iter().enumerate() {
        let probe = DesignTree {
            schema: crate::design_tree::DESIGN_TREE_SCHEMA.into(),
            geometry: None,
            root: Tree::Conn { conn: Connector::Adj, children: vec![strip_pebble(c)] },
        };
        if let Err(r) = probe.validate() {
            return Err(rule(
                DESIGN_TREE_PEBBLE_NOT_REVERSIBLE,
                format!("pebbled node {i} is not clean and adjointable: {}", r.reason),
            ));
        }
    }
    Ok(())
}

/// The plain connectors an accepted schedule stands for. Pure; does not check legality.
pub fn expand_schedule(children: &[Tree], s: &PebbleSchedule) -> Tree {
    let plain: Vec<Tree> = children.iter().map(strip_pebble).collect();
    let steps = s
        .ops
        .iter()
        .zip(&s.nodes)
        .map(|(op, n)| {
            let c = plain[*n as usize].clone();
            if *op { c } else { Tree::Conn { conn: Connector::Adj, children: vec![c] } }
        })
        .collect();
    Tree::Conn { conn: Connector::Seq, children: steps }
}

/// The unscheduled tree's compute-then-uncompute shape: every node in order, then every
/// node but the root in reverse, each under `Adj`.
pub fn compute_uncompute(children: &[Tree]) -> Tree {
    let plain: Vec<Tree> = children.iter().map(strip_pebble).collect();
    let mut steps = plain.clone();
    for c in plain.iter().take(plain.len().saturating_sub(1)).rev() {
        steps.push(Tree::Conn { conn: Connector::Adj, children: vec![c.clone()] });
    }
    Tree::Conn { conn: Connector::Seq, children: steps }
}

/// Validates one pebbled subtree and returns its schedule.
pub fn check_pebbled(children: &[Tree], schedule_ok: &dyn Fn(&PebbleSchedule) -> bool) -> Result<PebbleSchedule, Refusal> {
    let Some(Tree::Node(root)) = children.last() else {
        return Err(rule(DESIGN_TREE_PEBBLE_MALFORMED, "a pebbled subtree ends in its root node"));
    };
    let s = PebbleSchedule::parse(&root.params[PEBBLE_PARAM], children.len())?;
    check_reversible(children)?;
    if !schedule_ok(&s) {
        return Err(rule(
            DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED,
            "the pebble schedule is not a legal reversible pebbling of the declared tree within the declared peak",
        ));
    }
    Ok(s)
}

/// Validates `tree`, then replaces every pebbled subtree by its expansion (inner
/// subtrees first). A `pebble` parameter anywhere but on the last child of a `Seq`
/// is refused.
pub fn expand_pebbles(tree: &DesignTree, schedule_ok: &dyn Fn(&PebbleSchedule) -> bool) -> Result<DesignTree, Refusal> {
    tree.validate()?;
    let mut budget = MAX_TREE_NODES;
    let root = expand_tree(&tree.root, schedule_ok, &mut budget)?;
    let out = DesignTree { schema: tree.schema.clone(), geometry: tree.geometry.clone(), root };
    out.validate()?;
    Ok(out)
}

// Recursion depth is bounded by the validated connector depth (MAX_FOLD_DEPTH).
fn expand_tree(t: &Tree, ok: &dyn Fn(&PebbleSchedule) -> bool, budget: &mut usize) -> Result<Tree, Refusal> {
    match t {
        Tree::Node(n) => {
            if n.params.contains_key(PEBBLE_PARAM) {
                return Err(rule(
                    DESIGN_TREE_PEBBLE_MALFORMED,
                    format!("node {:?} carries a pebble schedule but is not the last child of a Seq", n.provider),
                ));
            }
            Ok(t.clone())
        }
        Tree::Conn { conn, children } => {
            if let Some(kids) = pebbled_children(t) {
                let k = kids.len();
                let mut inner = Vec::with_capacity(k);
                for (i, c) in kids.iter().enumerate() {
                    inner.push(if i + 1 == k { c.clone() } else { expand_tree(c, ok, budget)? });
                }
                let s = check_pebbled(&inner, ok)?;
                let sizes: Vec<usize> = inner.iter().map(size).collect();
                let mut total = 1usize;
                for (op, n) in s.ops.iter().zip(&s.nodes) {
                    total = total.saturating_add(sizes[*n as usize] + usize::from(!*op));
                }
                if total > *budget {
                    return Err(limit("the pebble expansion exceeds the design tree element limit"));
                }
                *budget -= total;
                return Ok(expand_schedule(&inner, &s));
            }
            let mut out = Vec::with_capacity(children.len());
            for c in children {
                out.push(expand_tree(c, ok, budget)?);
            }
            Ok(Tree::Conn { conn: conn.clone(), children: out })
        }
    }
}
