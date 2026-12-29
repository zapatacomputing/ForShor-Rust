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
/// A band node over sub-parts: own part first, then the sub-parts.
fn band(own: Tree, subs: Vec<Tree>) -> Tree {
    let mut children = vec![own];
    children.extend(subs);
    let arity = u8::try_from(children.len()).expect("band arity fits u8");
    Tree::Conn { conn: Connector::TreeNode { arity, frame: 0 }, children }
}
fn design(root: Tree) -> DesignTree {
    DesignTree { schema: DESIGN_TREE_SCHEMA.into(), geometry: None, root }
}
fn accept(_: &PebbleRegion, _: &PebbleSchedule) -> bool {
    true
}
fn reject(_: &PebbleRegion, _: &PebbleSchedule) -> bool {
    false
}

/// Two levels of band nodes over three sub-parts each: leaves 0,1,2 under own part 3,
/// 4,5,6 under 7, 8,9,10 under 11, and those three under the root 12 (postorder).
const PARENTS: [u32; 13] = [3, 3, 3, 12, 7, 7, 7, 12, 11, 11, 11, 12, 12];

fn mid(i: usize) -> Tree {
    band(leaf(&format!("own{i}")), (0..3).map(|c| leaf(&format!("leaf{i}_{c}"))).collect())
}

/// The design tree of the test region, with `param` on the root's own part.
fn region_tree(param: Value) -> Tree {
    band(with_pebble(leaf("own_root"), param), (0..3).map(mid).collect())
}

fn own_providers(r: &PebbleRegion) -> Vec<String> {
    r.own
        .iter()
        .map(|t| match t {
            Tree::Node(n) => n.provider.clone(),
            _ => "<not a node>".into(),
        })
        .collect()
}

#[test]
fn pebble_shape_is_read_off_the_tree_in_postorder() {
    let s = PebbleSchedule::bennett(13);
    let r = region_of(&region_tree(s.to_param())).unwrap();
    assert_eq!(r.parent, PARENTS);
    assert_eq!(r.len(), 13);
    assert_eq!(
        own_providers(&r),
        [
            "leaf0_0", "leaf0_1", "leaf0_2", "own0", "leaf1_0", "leaf1_1", "leaf1_2", "own1", "leaf2_0",
            "leaf2_1", "leaf2_2", "own2", "own_root",
        ]
    );
    // Own work is the own part alone; the sub-parts are separate pebble nodes.
    assert_eq!(r.children(12), vec![3, 7, 11]);
    assert_eq!(r.children(3), vec![0, 1, 2]);
    assert!(r.children(0).is_empty());
    // The schedule the participant submits names only the schedule and the peak.
    assert_eq!(s.to_param().as_object().unwrap().keys().collect::<Vec<_>>(), ["peak", "schedule"]);
}

#[test]
fn pebble_bennett_schedule_expands_to_compute_then_uncompute() {
    let s = PebbleSchedule::bennett(13);
    let t = region_tree(s.to_param());
    let r = region_of(&t).unwrap();
    let out = expand_pebbles(&design(t), &accept).unwrap();
    let mut want = r.own.clone();
    for own in r.own[..12].iter().rev() {
        want.push(adj(own.clone()));
    }
    assert_eq!(out.root, seq(want.clone()));
    assert_eq!(compute_uncompute(&r), seq(want));
    assert_eq!(s.peak, 13);
}

#[test]
fn pebble_lower_peak_schedule_expands_step_by_step() {
    let steps: Vec<(bool, u32)> = {
        let mut v = Vec::new();
        for m in [3u32, 7, 11] {
            for c in m - 3..m {
                v.push((true, c));
            }
            v.push((true, m));
            for c in (m - 3..m).rev() {
                v.push((false, c));
            }
        }
        v.push((true, 12));
        for m in [11u32, 7, 3] {
            for c in m - 3..m {
                v.push((true, c));
            }
            v.push((false, m));
            for c in (m - 3..m).rev() {
                v.push((false, c));
            }
        }
        v
    };
    let s = PebbleSchedule {
        ops: steps.iter().map(|s| s.0).collect(),
        nodes: steps.iter().map(|s| s.1).collect(),
        peak: 7,
    };
    let t = region_tree(s.to_param());
    let r = region_of(&t).unwrap();
    let out = expand_pebbles(&design(t), &accept).unwrap();
    let want: Vec<Tree> = steps
        .iter()
        .map(|(op, n)| if *op { r.own[*n as usize].clone() } else { adj(r.own[*n as usize].clone()) })
        .collect();
    assert_eq!(out.root, seq(want));
}

#[test]
fn pebble_param_round_trips() {
    let s = PebbleSchedule::bennett(13);
    assert_eq!(PebbleSchedule::parse(&s.to_param(), 13).unwrap(), s);
}

/// A participant cannot claim a shape: a schedule that would be legal only under a
/// false one (node 3 childless, so its leaves may be released before it is uncomputed)
/// is checked against the tree's own shape, and the kernel sees the released children.
#[test]
fn pebble_false_shape_cannot_be_declared() {
    // The shape can no longer be submitted at all.
    let r = PebbleSchedule::parse(
        &json!({"parents": [3, 3, 3, null], "schedule": [], "peak": 1}),
        4,
    )
    .unwrap_err();
    assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_MALFORMED, RefusalClass::Rejection));
    assert!(r.reason.contains("parents"), "{}", r.reason);

    // And the schedule it was meant to license is judged against the derived shape.
    let steps: &[(bool, u32)] = &[
        (true, 0), (true, 1), (true, 2), (true, 3),
        (false, 2), (false, 1), (false, 0),
        (false, 3), // node 3's children are gone: only a false shape allows this
    ];
    let s = PebbleSchedule {
        ops: steps.iter().map(|s| s.0).collect(),
        nodes: steps.iter().map(|s| s.1).collect(),
        peak: 4,
    };
    let t = band(with_pebble(leaf("own_root"), s.to_param()), (0..3).map(|c| leaf(&format!("l{c}"))).collect());
    let region = region_of(&t).unwrap();
    assert_eq!(region.parent, [3, 3, 3, 3]);
    assert_eq!(region.children(3), vec![0, 1, 2]);
}

#[test]
fn pebble_kernel_refusal_is_a_rule() {
    let t = region_tree(PebbleSchedule::bennett(13).to_param());
    let r = expand_pebbles(&design(t), &reject).unwrap_err();
    assert_eq!(r.code, DESIGN_TREE_PEBBLE_SCHEDULE_REFUSED);
    assert_eq!(r.class, RefusalClass::Rejection);
}

#[test]
fn pebble_over_measured_node_refused() {
    let p = PebbleSchedule::bennett(4).to_param();
    for bad in [node("m", false, false), node("m", true, false)] {
        let t = band(with_pebble(leaf("own_root"), p.clone()), vec![bad, leaf("b"), leaf("c")]);
        let r = expand_pebbles(&design(t), &accept).unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_NOT_REVERSIBLE, RefusalClass::Rejection));
    }
    // The root's own work is checked too, though Bennett never uncomputes it.
    let t = band(with_pebble(node("own_root", true, false), p), vec![leaf("a"), leaf("b"), leaf("c")]);
    let r = expand_pebbles(&design(t), &accept).unwrap_err();
    assert_eq!(r.code, DESIGN_TREE_PEBBLE_NOT_REVERSIBLE);
}

#[test]
fn pebble_over_shapes_that_do_not_state_their_data_flow_refused() {
    let p = PebbleSchedule::bennett(4).to_param();
    let cases: Vec<Tree> = vec![
        // A Seq sub-part: its children's order, not their nesting, carries the dependency.
        seq(vec![leaf("a"), leaf("b")]),
        Tree::Conn { conn: Connector::Par, children: vec![leaf("a"), leaf("b")] },
        Tree::Conn { conn: Connector::Repeat { count: 2 }, children: vec![leaf("a")] },
        adj(leaf("a")),
        Tree::Conn { conn: Connector::Ctrl { controls: 1 }, children: vec![leaf("a")] },
        Tree::Conn { conn: Connector::WindowStep { windows: 2 }, children: vec![leaf("a")] },
        Tree::Conn { conn: Connector::Module { slot: "step1".into() }, children: vec![leaf("a")] },
        Tree::Conn {
            conn: Connector::Overlay { scope: "data".into(), form: "b3".into() },
            children: vec![leaf("a")],
        },
    ];
    for bad in cases {
        let t = band(with_pebble(leaf("own_root"), p.clone()), vec![bad, leaf("b"), leaf("c")]);
        let r = expand_pebbles(&design(t), &accept).unwrap_err();
        assert_eq!(
            (r.code.as_str(), r.class),
            (DESIGN_TREE_PEBBLE_SHAPE_UNSUPPORTED, RefusalClass::Rejection),
            "{r:?}"
        );
    }
    // A growth-bit reserve cannot be carried by the expansion.
    let inner = Tree::Conn {
        conn: Connector::TreeNode { arity: 4, frame: 8 },
        children: vec![leaf("own"), leaf("a"), leaf("b"), leaf("c")],
    };
    let t = band(with_pebble(leaf("own_root"), p), vec![inner, leaf("b"), leaf("c")]);
    let r = expand_pebbles(&design(t), &accept).unwrap_err();
    assert_eq!(r.code, DESIGN_TREE_PEBBLE_SHAPE_UNSUPPORTED);
    assert!(r.reason.contains("frame"), "{}", r.reason);
}

#[test]
fn pebble_sizes_above_cap_are_limits() {
    let k = MAX_PEBBLE_NODES + 1;
    let r = PebbleSchedule::parse(&json!({"schedule": [], "peak": 1}), k).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_TOO_LARGE, RefusalClass::Limit));

    let steps: Vec<Value> = (0..=MAX_PEBBLE_STEPS).map(|_| json!(["compute", 0])).collect();
    let r = PebbleSchedule::parse(&json!({"schedule": steps, "peak": 1}), 1).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_TOO_LARGE, RefusalClass::Limit));

    // A region with more nodes than the cap is refused while it is read off the tree.
    // `arity` is a u8, so the width comes from five nested band nodes (254 sub-parts each).
    let wide_band = |own: Tree, first: Tree| Tree::Conn {
        conn: Connector::TreeNode { arity: 255, frame: 0 },
        children: {
            let mut c = vec![own, first];
            c.extend((0..253).map(|i| leaf(&format!("l{i}"))));
            c
        },
    };
    let inner4 = wide_band(leaf("own_inner4"), leaf("i0"));
    let inner3 = wide_band(leaf("own_inner3"), inner4);
    let inner2 = wide_band(leaf("own_inner2"), inner3);
    let inner1 = wide_band(leaf("own_inner1"), inner2);
    let wide = wide_band(with_pebble(leaf("own_root"), json!({"schedule": [], "peak": 1})), inner1);
    let r = expand_pebbles(&design(wide), &accept).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_TOO_LARGE, RefusalClass::Limit));
}

#[test]
fn pebble_malformed_params_refused() {
    let ok = json!({"schedule": [["compute", 0], ["compute", 1], ["uncompute", 0]], "peak": 2});
    assert!(PebbleSchedule::parse(&ok, 2).is_ok());
    let cases = [
        json!({"schedule": [], "peak": 2, "extra": 1}),
        json!({"parents": [1, null], "schedule": [], "peak": 2}),
        json!({"schedule": [["recompute", 0]], "peak": 2}),
        json!({"schedule": [["compute", 2]], "peak": 2}),
        json!({"schedule": [["compute"]], "peak": 2}),
        json!({"schedule": []}),
        json!({"schedule": [], "peak": -1}),
        json!({"peak": 1}),
        json!([1, 2]),
    ];
    for c in cases {
        let r = PebbleSchedule::parse(&c, 2).unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_MALFORMED, RefusalClass::Rejection), "{c}");
    }
}

#[test]
fn pebble_param_off_a_band_own_part_refused() {
    let p = PebbleSchedule::bennett(1).to_param();
    for t in [
        with_pebble(leaf("lone"), p.clone()),
        seq(vec![with_pebble(leaf("a"), p.clone()), leaf("b")]),
        Tree::Conn { conn: Connector::Par, children: vec![leaf("a"), with_pebble(leaf("b"), p.clone())] },
        // On a sub-part, not on the own part.
        band(leaf("own_root"), vec![with_pebble(leaf("a"), p.clone()), leaf("b"), leaf("c")]),
    ] {
        let r = expand_pebbles(&design(t), &accept).unwrap_err();
        assert_eq!(r.code, DESIGN_TREE_PEBBLE_MALFORMED, "{r:?}");
    }
    // A region inside a region.
    let inner = band(with_pebble(leaf("own_inner"), p.clone()), vec![leaf("a"), leaf("b"), leaf("c")]);
    let t = band(with_pebble(leaf("own_root"), p), vec![inner, leaf("b"), leaf("c")]);
    let r = expand_pebbles(&design(t), &accept).unwrap_err();
    assert_eq!(r.code, DESIGN_TREE_PEBBLE_MALFORMED);
}

#[test]
fn pebble_unscheduled_tree_is_unchanged() {
    let t = seq(vec![leaf("a"), adj(leaf("b")), band(leaf("own"), vec![leaf("x"), leaf("y"), leaf("z")])]);
    assert_eq!(expand_pebbles(&design(t.clone()), &reject).unwrap().root, t);
}

#[test]
fn pebble_region_under_other_connectors_expands_in_place() {
    let s = PebbleSchedule::bennett(4);
    let inner = band(with_pebble(leaf("own"), s.to_param()), vec![leaf("a"), leaf("b"), leaf("c")]);
    let t = seq(vec![leaf("before"), inner.clone(), leaf("after")]);
    let out = expand_pebbles(&design(t), &accept).unwrap();
    let r = region_of(&inner).unwrap();
    assert_eq!(out.root, seq(vec![leaf("before"), compute_uncompute(&r), leaf("after")]));
}

/// A `pebble` parameter is not offered: validation refuses it before any schedule is read.
#[test]
fn validation_refuses_a_pebble_parameter_with_the_wait_code() {
    let t = band(with_pebble(leaf("a"), json!({"schedule": [["compute", 0]], "peak": 1})), vec![leaf("b")]);
    for tree in [t.clone(), seq(vec![leaf("x"), t.clone()]), adj(t)] {
        let r = design(tree).validate().unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (DESIGN_TREE_PEBBLE_WAIT, RefusalClass::Rejection));
        assert!(r.reason.contains("arrives in v1.2.0"), "{}", r.reason);
    }
    // Even a malformed value, or a defect that precedes it in preorder, reports the wait.
    let bad = seq(vec![Tree::Conn { conn: Connector::Seq, children: vec![] }, with_pebble(leaf("a"), json!(7))]);
    assert_eq!(design(bad).validate().unwrap_err().code, DESIGN_TREE_PEBBLE_WAIT);
}

#[test]
fn a_tree_without_a_pebble_parameter_validates_as_before() {
    let t = band(leaf("a"), vec![leaf("b"), leaf("c"), leaf("d")]);
    design(t).validate().unwrap();
    assert!(design(seq(vec![])).validate().is_err());
}

/// The expansion stays reachable for the next release, directly and not through validation.
#[test]
fn expansion_is_reached_directly_not_through_validation() {
    let t = band(with_pebble(leaf("a"), PebbleSchedule::bennett(4).to_param()), vec![leaf("b"), leaf("c"), leaf("d")]);
    let d = design(t);
    assert_eq!(d.validate().unwrap_err().code, DESIGN_TREE_PEBBLE_WAIT);
    assert!(expand_pebbles(&d, &accept).unwrap().validate().is_ok());
}
