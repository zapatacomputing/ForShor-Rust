//! Pebbled design subtrees: the verified `pebble` kernel wired into the schema's
//! expansion. The expansion yields plain `Seq` / `Adj` connectors, which the design
//! fold prices.
//!
//! The deliverable is the kernel check and that expansion. The pebbled-region carrier
//! the schema reads (a band node and its sub-parts) is provisional and not reachable by
//! participants: no board decodes design trees, and the carrier is an open design
//! choice.
//!
//! This module prices nothing, and it is not a pricing path. [`peak`] and
//! [`multiplicities`] exist so a receipt can be cross-checked against the kernel's own
//! measurements; the price of a pebbled subtree is whatever the fold charges for the
//! expanded tree, and nothing here may stand in for that.
//!
//! [`peak`] weighs only the pebbled nodes' **outputs**. The qubit peak of the run is
//! larger: at each step it is the live outputs plus the scratch the executing node's
//! own work holds while it runs, which is the fold's business, not the kernel's.
//!
//! No board decodes design trees yet, so nothing in the binary calls these functions.
#![allow(dead_code)]

use forshor_schema::pebble::{expand_pebbles, PebbleRegion, PebbleSchedule};
use forshor_schema::{DesignTree, Refusal};

/// The kernel's verdict on one schedule over a shape read off the design tree.
pub fn schedule_ok(r: &PebbleRegion, s: &PebbleSchedule) -> bool {
    ::pebble::pebble_schedule_ok(&r.parent, &s.ops, &s.nodes, s.peak)
}

/// Validates every pebbled region of `tree` and expands it into plain connectors.
pub fn expand(tree: &DesignTree) -> Result<DesignTree, Refusal> {
    expand_pebbles(tree, &schedule_ok)
}

/// Peak of the width-weighted live set of node outputs over the schedule. A
/// cross-check, never a price: it carries no node's internal scratch.
pub fn peak(r: &PebbleRegion, s: &PebbleSchedule, widths: &[u64]) -> Option<u64> {
    ::pebble::pebble_peak(&r.parent, widths, &s.ops, &s.nodes)
}

/// Executions (computes plus uncomputes) of every node, in node order. A cross-check
/// on the fold's occurrence count, never a price.
pub fn multiplicities(r: &PebbleRegion, s: &PebbleSchedule) -> Option<Vec<u64>> {
    if s.nodes.len() > ::pebble::MAX_SCHEDULE_LEN {
        return None;
    }
    Some((0..r.parent.len() as u32).map(|v| ::pebble::pebble_cost_multiplicity(&s.nodes, v)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::design_tree::DESIGN_TREE_SCHEMA;
    use forshor_schema::pebble::{
        compute_uncompute, region_of, DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED, MAX_PEBBLE_NODES, MAX_PEBBLE_STEPS,
        PEBBLE_PARAM,
    };
    use forshor_schema::{Connector, Node, RefusalClass, Tree};
    use serde_json::Value;
    use std::collections::BTreeMap;

    const FIXTURES: &[u8] = include_bytes!("pebble_fixtures.json");

    fn fixtures() -> Value {
        serde_json::from_slice(FIXTURES).expect("pebble fixtures")
    }

    fn u64s(v: &Value) -> Vec<u64> {
        v.as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect()
    }

    fn leaf(name: String) -> Tree {
        Tree::Node(Node { provider: name, params: BTreeMap::new(), coherent: true, adjointable: true })
    }

    /// Builds the fixture's band tree: a node with sub-parts becomes a `TreeNode` whose
    /// own part is a leaf; a node without becomes a plain leaf.
    fn build(shape: &Value, path: &str) -> Tree {
        let subs = shape.as_array().expect("shape is nested arrays");
        if subs.is_empty() {
            return leaf(format!("leaf{path}"));
        }
        let mut children = vec![leaf(format!("own{path}"))];
        for (i, s) in subs.iter().enumerate() {
            children.push(build(s, &format!("{path}_{i}")));
        }
        let radix = ((children.len() + 1) / 2) as u8;
        assert_eq!(children.len(), 2 * radix as usize, "the fixture's band arity is 2k");
        Tree::Conn { conn: Connector::TreeNode { radix, frame: 0 }, children }
    }

    /// The fixture's tree with `s` on the root's own part.
    fn region_tree(f: &Value, s: &PebbleSchedule) -> Tree {
        let mut t = build(&f["shape"], "");
        let Tree::Conn { children, .. } = &mut t else { panic!("the fixture's root is a band node") };
        let Some(Tree::Node(own)) = children.first_mut() else { panic!("a band node's own part is a node") };
        own.params.insert(PEBBLE_PARAM.into(), s.to_param());
        t
    }

    fn schedule(f: &Value, name: &str) -> PebbleSchedule {
        let s = &f["schedules"][name];
        PebbleSchedule {
            ops: s["schedule"].as_array().unwrap().iter().map(|p| p[0] == "compute").collect(),
            nodes: s["schedule"].as_array().unwrap().iter().map(|p| p[1].as_u64().unwrap() as u32).collect(),
            peak: s["declared_peak"].as_u64().unwrap(),
        }
    }

    fn region(f: &Value, s: &PebbleSchedule) -> PebbleRegion {
        region_of(&region_tree(f, s)).unwrap()
    }

    /// (peak, T) to cross-check a fold against: peak = `pebble_peak` over the node
    /// output widths, Toffoli = sum of multiplicity x one execution of a node.
    fn charge(f: &Value, r: &PebbleRegion, s: &PebbleSchedule) -> (u64, u64) {
        let w = f["width"].as_u64().unwrap();
        let p = peak(r, s, &vec![w; r.parent.len()]).unwrap();
        let m = multiplicities(r, s).unwrap();
        let cost = u64s(&f["node_toffoli"]);
        (p, m.iter().zip(&cost).map(|(a, b)| a * b).sum())
    }

    #[test]
    fn pebble_caps_match_the_kernel() {
        assert_eq!(MAX_PEBBLE_NODES, ::pebble::MAX_PEBBLE_NODES);
        assert_eq!(MAX_PEBBLE_STEPS, ::pebble::MAX_SCHEDULE_LEN);
    }

    /// The shape the kernel judges is the one read off the design tree, and it is the
    /// shape the oracle replays.
    #[test]
    fn pebble_shape_matches_the_oracle_fixture() {
        let f = fixtures();
        let r = region(&f, &schedule(&f, "bennett"));
        assert_eq!(r.parent, u64s(&f["parents"]).iter().map(|x| *x as u32).collect::<Vec<_>>());
    }

    #[test]
    fn pebble_bennett_schedule_equals_unscheduled_price() {
        let f = fixtures();
        let s = schedule(&f, "bennett");
        let r = region(&f, &s);
        assert_eq!(s, PebbleSchedule::bennett(r.len()));
        assert!(schedule_ok(&r, &s));
        assert_eq!(expand(&design(region_tree(&f, &s))).unwrap().root, compute_uncompute(&r));
        // Null control against the compute-then-uncompute expansion (not against an
        // unscheduled band tree): every node computed once and, but the root,
        // uncomputed once; every output live at the turn.
        let k = r.len();
        let w = f["width"].as_u64().unwrap();
        let cost = u64s(&f["node_toffoli"]);
        let unscheduled_t: u64 = cost.iter().sum::<u64>() * 2 - cost[k - 1];
        assert_eq!(charge(&f, &r, &s), (w * k as u64, unscheduled_t));
        let fx = &f["schedules"]["bennett"];
        assert_eq!(multiplicities(&r, &s).unwrap(), u64s(&fx["multiplicity"]));
        assert_eq!(charge(&f, &r, &s), (fx["pebble_peak"].as_u64().unwrap(), fx["toffoli"].as_u64().unwrap()));
    }

    #[test]
    fn pebble_lower_peak_more_t() {
        let f = fixtures();
        let b = schedule(&f, "bennett");
        let s = schedule(&f, "lower_peak");
        let r = region(&f, &s);
        assert!(schedule_ok(&r, &s));
        let (pb, tb) = charge(&f, &r, &b);
        let (ps, ts) = charge(&f, &r, &s);
        assert!(ps < pb && ts > tb, "lower peak {ps} < {pb} must cost more T {ts} > {tb}");
        let fx = &f["schedules"]["lower_peak"];
        assert_eq!(multiplicities(&r, &s).unwrap(), u64s(&fx["multiplicity"]));
        assert_eq!((ps, ts), (fx["pebble_peak"].as_u64().unwrap(), fx["toffoli"].as_u64().unwrap()));
        // Its declared peak is tight: one pebble less is refused.
        assert!(!schedule_ok(&r, &PebbleSchedule { peak: s.peak - 1, ..s.clone() }));
        let out = expand(&design(region_tree(&f, &s))).unwrap();
        let Tree::Conn { children, .. } = &out.root else { panic!("expanded to a Seq") };
        assert_eq!(children.len(), s.ops.len());
    }

    #[test]
    fn pebble_uncompute_before_compute_refused() {
        let f = fixtures();
        let mut s = schedule(&f, "bennett");
        s.ops.insert(0, false);
        s.nodes.insert(0, 0);
        s.ops.insert(1, true);
        s.nodes.insert(1, 0);
        let r = region(&f, &s);
        assert!(!schedule_ok(&r, &s));
        let e = expand(&design(region_tree(&f, &s))).unwrap_err();
        assert_eq!((e.code.as_str(), e.class), (DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED, RefusalClass::Rejection));
    }

    /// The counterexample a declared shape used to allow: release node 3's children,
    /// then uncompute node 3. Against the shape read off the tree, the kernel refuses.
    #[test]
    fn pebble_uncompute_without_children_refused() {
        let f = fixtures();
        let b = schedule(&f, "bennett");
        let r = region(&f, &b);
        assert_eq!(r.children(3), vec![0, 1, 2]);
        let steps: &[(bool, u32)] = &[
            (true, 0), (true, 1), (true, 2), (true, 3),
            (false, 2), (false, 1), (false, 0),
            (false, 3),
        ];
        let s = PebbleSchedule {
            ops: steps.iter().map(|x| x.0).collect(),
            nodes: steps.iter().map(|x| x.1).collect(),
            peak: 4,
        };
        assert!(!schedule_ok(&r, &s));
    }

    #[test]
    fn pebble_kernel_refuses_illegal_schedules() {
        let f = fixtures();
        let b = schedule(&f, "bennett");
        let r = region(&f, &b);
        let k = r.len();
        assert!(schedule_ok(&r, &b));
        // Compute a parent before its children.
        let mut s = b.clone();
        s.nodes.swap(2, 3);
        assert!(!schedule_ok(&r, &s));
        // Leave garbage behind.
        let mut s = b.clone();
        s.ops.pop();
        s.nodes.pop();
        assert!(!schedule_ok(&r, &s));
        // Lose the root.
        let mut s = b.clone();
        s.ops.push(false);
        s.nodes.push(k as u32 - 1);
        assert!(!schedule_ok(&r, &s));
        // Declared peak below Bennett's.
        assert!(!schedule_ok(&r, &PebbleSchedule { peak: k as u64 - 1, ..b.clone() }));
        // A parent array that is not a tree: the kernel refuses it outright, so a shape
        // derived wrongly could never be smuggled past it either.
        let mut bad = r.clone();
        bad.parent[0] = 0;
        assert!(!schedule_ok(&bad, &b));
        assert!(peak(&bad, &b, &vec![1; k]).is_none());
    }

    fn design(root: Tree) -> DesignTree {
        DesignTree { schema: DESIGN_TREE_SCHEMA.into(), geometry: None, root }
    }
}
