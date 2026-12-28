use forshor_schema::design_tree::DESIGN_TREE_SCHEMA;
use forshor_schema::envelope::RefusalClass;
use forshor_schema::pebble::*;
use forshor_schema::{Connector, DesignTree, Node, Tree};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn node(p: &str, coherent: bool, adjointable: bool) -> Tree {
    Tree::Node(Node { provider: p.into(), params: BTreeMap::new(), coherent, adjointable })
}
fn leaf(p: &str) -> Tree {
    node(p, true, true)
}
fn with_pebble(t: Tree, v: Value) -> Tree {
    match t {
        Tree::Node(mut n) => {
            n.params.insert(PEBBLE_PARAM.into(), v);
            Tree::Node(n)
        }
        other => other,
    }
}
fn adj(t: Tree) -> Tree {
    Tree::Conn { conn: Connector::Adj, children: vec![t] }
}
fn seq(children: Vec<Tree>) -> Tree {
    Tree::Conn { conn: Connector::Seq, children }
}
fn design(root: Tree) -> DesignTree {
    DesignTree { schema: DESIGN_TREE_SCHEMA.into(), geometry: None, root }
}
fn accept(_: &PebbleSchedule) -> bool {
    true
}
fn reject(_: &PebbleSchedule) -> bool {
    false
}

/// Three levels: leaves 0, 1 -> 2; leaves 3, 4 -> 5; 2, 5 -> root 6.
const PARENTS: [u32; 7] = [2, 2, 6, 5, 5, 6, 6];

fn names() -> Vec<String> {
    (0..7).map(|i| format!("add{i}")).collect()
}

fn pebbled(s: &PebbleSchedule) -> (Tree, Vec<Tree>) {
    let plain: Vec<Tree> = names().iter().map(|n| leaf(n)).collect();
    let mut kids = plain.clone();
    let root = kids.pop().unwrap();
    kids.push(with_pebble(root, s.to_param()));
    (seq(kids), plain)
}

#[test]
fn pebble_bennett_schedule_expands_to_compute_then_uncompute() {
    let s = PebbleSchedule::bennett(PARENTS.to_vec());
    let (t, plain) = pebbled(&s);
    let out = expand_pebbles(&design(t), &accept).unwrap();
    let mut want = plain.clone();
    for c in plain[..6].iter().rev() {
        want.push(adj(c.clone()));
    }
    assert_eq!(out.root, seq(want.clone()));
    assert_eq!(compute_uncompute(&plain), seq(want));
    assert_eq!(s.peak, 7);
}

#[test]
fn pebble_lower_peak_schedule_expands_step_by_step() {
    // Left subtree, release its leaves, right subtree, release its leaves, root, then
    // walk both mids back down by recomputing their leaves.
    let steps: &[(bool, u32)] = &[
        (true, 0), (true, 1), (true, 2), (false, 1), (false, 0),
        (true, 3), (true, 4), (true, 5), (false, 4), (false, 3),
        (true, 6),
        (true, 3), (true, 4), (false, 5), (false, 4), (false, 3),
        (true, 0), (true, 1), (false, 2), (false, 1), (false, 0),
    ];
    let s = PebbleSchedule {
        parent: PARENTS.to_vec(),
        ops: steps.iter().map(|s| s.0).collect(),
        nodes: steps.iter().map(|s| s.1).collect(),
        peak: 5,
    };
    let (t, plain) = pebbled(&s);
    let out = expand_pebbles(&design(t), &accept).unwrap();
    let want: Vec<Tree> = steps
        .iter()
        .map(|(op, n)| if *op { plain[*n as usize].clone() } else { adj(plain[*n as usize].clone()) })
        .collect();
    assert_eq!(out.root, seq(want));
}

#[test]
fn pebble_param_round_trips() {
    let s = PebbleSchedule::bennett(PARENTS.to_vec());
    assert_eq!(PebbleSchedule::parse(&s.to_param(), 7).unwrap(), s);
    assert_eq!(s.to_param()["parents"][6], Value::Null);
}

#[test]
fn pebble_kernel_refusal_is_a_rule() {
    let s = PebbleSchedule::bennett(PARENTS.to_vec());
    let (t, _) = pebbled(&s);
    let r = expand_pebbles(&design(t), &reject).unwrap_err();
    assert_eq!(r.code, DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED);
    assert_eq!(r.class, RefusalClass::Rejection);
}

#[test]
fn pebble_over_measured_node_refused() {
    let s = PebbleSchedule::bennett(vec![1, 1]);
    for bad in [
        node("m", false, false),
        node("m", true, false),
        Tree::Conn { conn: Connector::Overlay { scope: "data".into(), form: "b3".into() }, children: vec![leaf("o")] },
    ] {
        let t = seq(vec![bad, with_pebble(leaf("root"), s.to_param())]);
        let r = expand_pebbles(&design(t), &accept).unwrap_err();
        assert_eq!(r.code, DESIGN_TREE_PEBBLE_NOT_REVERSIBLE, "{r:?}");
        assert_eq!(r.class, RefusalClass::Rejection);
    }
    // The root itself is checked too, though Bennett never uncomputes it.
    let root = with_pebble(node("root", true, false), PebbleSchedule::bennett(vec![1, 1]).to_param());
    let r = expand_pebbles(&design(seq(vec![leaf("a"), root])), &accept).unwrap_err();
    assert_eq!(r.code, DESIGN_TREE_PEBBLE_NOT_REVERSIBLE);
}

#[test]
fn pebble_sizes_above_cap_are_limits() {
    let k = MAX_PEBBLE_NODES + 1;
    let mut parents: Vec<Value> = (1..k).map(|i| json!(i)).collect();
    parents.push(Value::Null);
    let r = PebbleSchedule::parse(&json!({"parents": parents, "schedule": [], "peak": 1}), k).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_TOO_LARGE, RefusalClass::Limit));

    let steps: Vec<Value> = (0..=MAX_PEBBLE_STEPS).map(|_| json!(["compute", 0])).collect();
    let r = PebbleSchedule::parse(&json!({"parents": [null], "schedule": steps, "peak": 1}), 1).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_TOO_LARGE, RefusalClass::Limit));
}

#[test]
fn pebble_malformed_params_refused() {
    let ok = json!({"parents": [1, null], "schedule": [["compute", 0], ["compute", 1], ["uncompute", 0]], "peak": 2});
    assert!(PebbleSchedule::parse(&ok, 2).is_ok());
    let cases = [
        json!({"parents": [1, null], "schedule": [], "peak": 2, "extra": 1}),
        json!({"parents": [1, 0], "schedule": [], "peak": 2}),
        json!({"parents": [null, null], "schedule": [], "peak": 2}),
        json!({"parents": [1], "schedule": [], "peak": 2}),
        json!({"parents": [1, null], "schedule": [["recompute", 0]], "peak": 2}),
        json!({"parents": [1, null], "schedule": [["compute", 2]], "peak": 2}),
        json!({"parents": [1, null], "schedule": [["compute"]], "peak": 2}),
        json!({"parents": [1, null], "schedule": []}),
        json!({"parents": [1, null], "schedule": [], "peak": -1}),
        json!([1, 2]),
    ];
    for c in cases {
        let r = PebbleSchedule::parse(&c, 2).unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_MALFORMED, RefusalClass::Rejection), "{c}");
    }
}

#[test]
fn pebble_param_off_a_seq_tail_refused() {
    let p = PebbleSchedule::bennett(vec![0]).to_param();
    for t in [
        with_pebble(leaf("lone"), p.clone()),
        seq(vec![with_pebble(leaf("a"), p.clone()), leaf("b")]),
        Tree::Conn { conn: Connector::Par, children: vec![leaf("a"), with_pebble(leaf("b"), p.clone())] },
    ] {
        let r = expand_pebbles(&design(t), &accept).unwrap_err();
        assert_eq!(r.code, DESIGN_TREE_PEBBLE_MALFORMED);
    }
}

#[test]
fn pebble_unscheduled_tree_is_unchanged() {
    let t = seq(vec![leaf("a"), adj(leaf("b")), leaf("c")]);
    assert_eq!(expand_pebbles(&design(t.clone()), &reject).unwrap().root, t);
}

#[test]
fn pebble_nested_subtree_expands_inside_out() {
    let inner = seq(vec![leaf("x"), with_pebble(leaf("y"), PebbleSchedule::bennett(vec![1, 1]).to_param())]);
    let outer = seq(vec![inner, with_pebble(leaf("z"), PebbleSchedule::bennett(vec![1, 1]).to_param())]);
    let out = expand_pebbles(&design(outer), &accept).unwrap();
    let inner_x = seq(vec![leaf("x"), leaf("y"), adj(leaf("x"))]);
    assert_eq!(out.root, seq(vec![inner_x.clone(), leaf("z"), adj(inner_x)]));
}
