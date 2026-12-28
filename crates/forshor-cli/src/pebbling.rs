//! Pebbled design subtrees: the verified `pebble` kernel wired into the schema's
//! expansion. The expansion yields plain `Seq` / `Adj` connectors, which the design
//! fold prices; this module prices nothing.
//!
//! No board decodes design trees yet, so nothing in the binary calls these functions.
#![allow(dead_code)]

use forshor_schema::pebble::{expand_pebbles, PebbleSchedule};
use forshor_schema::{DesignTree, Refusal};

/// The kernel's verdict on one schedule.
pub fn schedule_ok(s: &PebbleSchedule) -> bool {
    ::pebble::pebble_schedule_ok(&s.parent, &s.ops, &s.nodes, s.peak)
}

/// Validates every pebbled subtree of `tree` and expands it into plain connectors.
pub fn expand(tree: &DesignTree) -> Result<DesignTree, Refusal> {
    expand_pebbles(tree, &schedule_ok)
}

/// Peak of the width-weighted live set over the schedule.
pub fn peak(s: &PebbleSchedule, widths: &[u64]) -> Option<u64> {
    ::pebble::pebble_peak(&s.parent, widths, &s.ops, &s.nodes)
}

/// Executions (computes plus uncomputes) of every node, in node order.
pub fn multiplicities(s: &PebbleSchedule) -> Option<Vec<u64>> {
    if s.nodes.len() > ::pebble::MAX_SCHEDULE_LEN {
        return None;
    }
    Some((0..s.parent.len() as u32).map(|v| ::pebble::pebble_cost_multiplicity(&s.nodes, v)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::design_tree::DESIGN_TREE_SCHEMA;
    use forshor_schema::pebble::{
        compute_uncompute, DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED, MAX_PEBBLE_NODES, MAX_PEBBLE_STEPS, PEBBLE_PARAM,
    };
    use forshor_schema::{Connector, Node, RefusalClass, Tree};
    use serde_json::Value;
    use std::collections::BTreeMap;

    const FIXTURES: &[u8] = include_bytes!("pebble_fixtures.json");

    fn fixtures() -> Value {
        serde_json::from_slice(FIXTURES).expect("pebble fixtures")
    }

    fn parents(f: &Value) -> Vec<u32> {
        f["parents"].as_array().unwrap().iter().map(|v| v.as_u64().unwrap() as u32).collect()
    }

    fn u64s(v: &Value) -> Vec<u64> {
        v.as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect()
    }

    fn schedule(f: &Value, name: &str) -> PebbleSchedule {
        let s = &f["schedules"][name];
        PebbleSchedule {
            parent: parents(f),
            ops: s["schedule"].as_array().unwrap().iter().map(|p| p[0] == "compute").collect(),
            nodes: s["schedule"].as_array().unwrap().iter().map(|p| p[1].as_u64().unwrap() as u32).collect(),
            peak: s["declared_peak"].as_u64().unwrap(),
        }
    }

    fn leaf(i: usize) -> Tree {
        Tree::Node(Node { provider: format!("add{i}"), params: BTreeMap::new(), coherent: true, adjointable: true })
    }

    fn pebbled_tree(s: &PebbleSchedule) -> (DesignTree, Vec<Tree>) {
        let plain: Vec<Tree> = (0..s.parent.len()).map(leaf).collect();
        let mut kids = plain.clone();
        if let Some(Tree::Node(n)) = kids.last_mut() {
            n.params.insert(PEBBLE_PARAM.into(), s.to_param());
        }
        let root = Tree::Conn { conn: Connector::Seq, children: kids };
        (DesignTree { schema: DESIGN_TREE_SCHEMA.into(), geometry: None, root }, plain)
    }

    /// (peak, T) the fold will charge: peak = pebble_peak, Toffoli = sum of
    /// multiplicity x per-node cost.
    fn charge(f: &Value, s: &PebbleSchedule) -> (u64, u64) {
        let k = s.parent.len();
        let w = f["width"].as_u64().unwrap();
        let p = peak(s, &vec![w; k]).unwrap();
        let m = multiplicities(s).unwrap();
        let cost = u64s(&f["node_toffoli"]);
        (p, m.iter().zip(&cost).map(|(a, b)| a * b).sum())
    }

    #[test]
    fn pebble_caps_match_the_kernel() {
        assert_eq!(MAX_PEBBLE_NODES, ::pebble::MAX_PEBBLE_NODES);
        assert_eq!(MAX_PEBBLE_STEPS, ::pebble::MAX_SCHEDULE_LEN);
    }

    #[test]
    fn pebble_bennett_schedule_equals_unscheduled_price() {
        let f = fixtures();
        let s = schedule(&f, "bennett");
        assert_eq!(s, PebbleSchedule::bennett(parents(&f)));
        assert!(schedule_ok(&s));
        let (tree, plain) = pebbled_tree(&s);
        assert_eq!(expand(&tree).unwrap().root, compute_uncompute(&plain));
        // Unscheduled: every node computed once and, but the root, uncomputed once;
        // every output live at the turn.
        let k = s.parent.len();
        let w = f["width"].as_u64().unwrap();
        let cost = u64s(&f["node_toffoli"]);
        let unscheduled_t: u64 = cost.iter().sum::<u64>() * 2 - cost[k - 1];
        assert_eq!(charge(&f, &s), (w * k as u64, unscheduled_t));
        let fx = &f["schedules"]["bennett"];
        assert_eq!(multiplicities(&s).unwrap(), u64s(&fx["multiplicity"]));
        assert_eq!(charge(&f, &s), (fx["pebble_peak"].as_u64().unwrap(), fx["toffoli"].as_u64().unwrap()));
    }

    #[test]
    fn pebble_lower_peak_more_t() {
        let f = fixtures();
        let b = schedule(&f, "bennett");
        let s = schedule(&f, "lower_peak");
        assert!(schedule_ok(&s));
        let (pb, tb) = charge(&f, &b);
        let (ps, ts) = charge(&f, &s);
        assert!(ps < pb && ts > tb, "lower peak {ps} < {pb} must cost more T {ts} > {tb}");
        let fx = &f["schedules"]["lower_peak"];
        assert_eq!(multiplicities(&s).unwrap(), u64s(&fx["multiplicity"]));
        assert_eq!((ps, ts), (fx["pebble_peak"].as_u64().unwrap(), fx["toffoli"].as_u64().unwrap()));
        // Its declared peak is tight: one pebble less is refused.
        assert!(!schedule_ok(&PebbleSchedule { peak: s.peak - 1, ..s.clone() }));
        let (tree, _) = pebbled_tree(&s);
        let out = expand(&tree).unwrap();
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
        assert!(!schedule_ok(&s));
        let (tree, _) = pebbled_tree(&s);
        let r = expand(&tree).unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED, RefusalClass::Rejection));
    }

    #[test]
    fn pebble_kernel_refuses_illegal_schedules() {
        let f = fixtures();
        let b = schedule(&f, "bennett");
        // Compute a parent before its children.
        let mut s = b.clone();
        s.nodes.swap(1, 2);
        assert!(!schedule_ok(&s));
        // Release a child, then uncompute its parent.
        let s = PebbleSchedule {
            parent: vec![1, 1],
            ops: vec![true, true, false, false],
            nodes: vec![0, 1, 0, 1],
            peak: 2,
        };
        assert!(!schedule_ok(&s));
        // Leave garbage behind.
        let mut s = b.clone();
        s.ops.pop();
        s.nodes.pop();
        assert!(!schedule_ok(&s));
        // Lose the root.
        let mut s = b.clone();
        s.ops.push(false);
        s.nodes.push(6);
        assert!(!schedule_ok(&s));
        // A parent array that is not a tree (child after parent).
        let mut s = b.clone();
        s.parent[0] = 0;
        assert!(!schedule_ok(&s));
        assert!(peak(&s, &[1; 7]).is_none());
        // Declared peak below Bennett's.
        assert!(!schedule_ok(&PebbleSchedule { peak: 6, ..b.clone() }));
        assert!(schedule_ok(&b));
    }
}
