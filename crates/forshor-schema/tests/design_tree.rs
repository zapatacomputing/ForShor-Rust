use forshor_schema::design_tree::*;
use forshor_schema::{Connector, DesignTree, Node, Tree};
use std::collections::BTreeMap;

fn node(provider: &str, coherent: bool, adjointable: bool) -> Tree {
    Tree::Node(Node {
        provider: provider.into(),
        params: BTreeMap::new(),
        coherent,
        adjointable,
    })
}
fn leaf(p: &str) -> Tree {
    node(p, true, true)
}
fn leaf_measured(p: &str) -> Tree {
    node(p, false, false)
}
fn conn(c: Connector, children: Vec<Tree>) -> Tree {
    Tree::Conn { conn: c, children }
}
fn seq(children: Vec<Tree>) -> Tree {
    conn(Connector::Seq, children)
}
fn nest_seq(depth: usize) -> Tree {
    let mut t = leaf("a");
    for _ in 0..depth {
        t = seq(vec![t]);
    }
    t
}
fn tree(root: Tree) -> DesignTree {
    DesignTree { schema: DESIGN_TREE_SCHEMA.into(), geometry: None, root }
}
fn overlay(scope: &str, form: &str, child: Tree) -> Tree {
    conn(Connector::Overlay { scope: scope.into(), form: form.into() }, vec![child])
}

#[test]
fn design_tree_malformed_inputs_refuse_typed() {
    let cases = [
        (seq(vec![]), "design_tree_empty"),
        (conn(Connector::Par, vec![]), "design_tree_empty"),
        (conn(Connector::Repeat { count: 0 }, vec![leaf("a")]), "design_tree_repeat_zero"),
        (conn(Connector::TreeNode { arity: 3, frame: 0 }, vec![leaf("own"), leaf("c")]), "design_tree_arity"),
        (conn(Connector::TreeNode { arity: 1, frame: 0 }, vec![leaf("own")]), "design_tree_arity"),
        (conn(Connector::TreeNode { arity: 0, frame: 0 }, vec![]), "design_tree_arity"),
        (conn(Connector::Adj, vec![leaf_measured("m")]), "design_tree_adj_not_adjointable"),
        (conn(Connector::Ctrl { controls: 1 }, vec![leaf_measured("m")]), "design_tree_ctrl_incoherent"),
        (nest_seq(257), "design_tree_too_deep"),
        (conn(Connector::Overlay { scope: "data".into(), form: "b3".into() }, vec![]), "design_tree_arity"),
        (conn(Connector::Ctrl { controls: 0 }, vec![leaf("a")]), "design_tree_arity"),
        (conn(Connector::WindowStep { windows: 0 }, vec![leaf("a")]), "design_tree_repeat_zero"),
        (conn(Connector::Module { slot: "nowhere".into() }, vec![leaf("a")]), "design_tree_module_unknown"),
        (overlay("nowhere", "b3", leaf("a")), "design_tree_overlay_unknown"),
        (overlay("data", "nope", leaf("a")), "design_tree_overlay_unknown"),
        (
            conn(Connector::Ctrl { controls: 1 }, vec![overlay("data", "b3", leaf("a"))]),
            "design_tree_overlay_measured_ctrl",
        ),
        (
            conn(Connector::Adj, vec![seq(vec![overlay("work", "kick", leaf("a"))])]),
            "design_tree_overlay_measured_ctrl",
        ),
    ];
    for (t, code) in cases {
        assert_eq!(tree(t).validate().unwrap_err().code, code);
    }
}

#[test]
fn depth_boundary_and_coherent_overlay_ok() {
    assert!(tree(nest_seq(256)).validate().is_ok());
    let ok = conn(Connector::Ctrl { controls: 2 }, vec![overlay("data", "b2u", leaf("a"))]);
    assert!(tree(ok).validate().is_ok());
    let w = conn(Connector::WindowStep { windows: 5 }, vec![leaf("a")]);
    assert!(tree(w).validate().is_ok());
}

#[test]
fn too_large_refuses() {
    let t = seq((0..MAX_TREE_NODES).map(|_| leaf("a")).collect());
    assert_eq!(tree(t).validate().unwrap_err().code, "design_tree_too_large");
}

fn mixed() -> Tree {
    seq(vec![
        conn(Connector::Repeat { count: 3 }, vec![leaf("windowed")]),
        conn(Connector::Ctrl { controls: 1 }, vec![leaf("pp_leaf_ctrl")]),
        conn(
            Connector::TreeNode { arity: 4, frame: 0 },
            vec![leaf("adder_gidney"), node("b3", false, false), node("b3", false, false), node("b3", false, false)],
        ),
        conn(Connector::Adj, vec![leaf("af_shave")]),
    ])
}

#[test]
fn tokens_round_trip_preorder() {
    let t = tree(mixed());
    t.validate().unwrap();
    let (tokens, nodes) = t.to_tokens().unwrap();
    assert_eq!(
        tokens,
        vec![1, 4, 5, 3, 0, 0, 0, 3, 1, 0, 1, 6, 4, 0, 0, 0, 2, 0, 3, 0, 3, 0, 3, 4, 0, 4]
    );
    let names: Vec<&str> = nodes.iter().map(|n| n.provider.as_str()).collect();
    assert_eq!(names, ["windowed", "pp_leaf_ctrl", "adder_gidney", "b3", "af_shave"]);
}

#[test]
fn wide_values_split_lo_hi() {
    let t = tree(conn(Connector::Repeat { count: (7u64 << 32) | 5 }, vec![leaf("a")]));
    assert_eq!(t.to_tokens().unwrap().0, vec![5, 5, 7, 0, 0]);
    let t = tree(conn(Connector::WindowStep { windows: (9u64 << 32) | 2 }, vec![leaf("a")]));
    assert_eq!(t.to_tokens().unwrap().0, vec![7, 2, 9, 0, 0]);
    let t = tree(conn(
        Connector::TreeNode { arity: 4, frame: (3u64 << 32) | 4 },
        vec![leaf("a"), leaf("b"), leaf("c"), leaf("d")],
    ));
    assert_eq!(t.to_tokens().unwrap().0[..4], [6, 4, 4, 3]);
}

#[test]
fn overlay_and_par_tokens() {
    let d = OVERLAY_SCOPES.iter().position(|s| *s == "data").unwrap() as u32;
    let b = OVERLAY_FORMS.iter().position(|s| *s == "b3").unwrap() as u32;
    let t = tree(seq(vec![
        conn(Connector::Par, vec![leaf("a"), leaf("b")]),
        overlay("data", "b3", leaf("c")),
    ]));
    let (tokens, _) = t.to_tokens().unwrap();
    assert_eq!(tokens, vec![1, 2, 2, 2, 0, 0, 0, 1, 9, d, b, 0, 2]);
}

#[test]
fn module_token_and_interning_by_params() {
    let mut p = BTreeMap::new();
    p.insert("k".to_string(), serde_json::json!(3));
    let with_params = Tree::Node(Node { provider: "a".into(), params: p, coherent: true, adjointable: true });
    let t = tree(conn(
        Connector::Module { slot: "readout".into() },
        vec![seq(vec![leaf("a"), with_params, leaf("a")])],
    ));
    let (tokens, nodes) = t.to_tokens().unwrap();
    let slot = MODULE_SLOTS.iter().position(|s| *s == "readout").unwrap() as u32;
    assert_eq!(tokens, vec![8, slot, 1, 3, 0, 0, 0, 1, 0, 0]);
    assert_eq!(nodes.len(), 2);
}

#[test]
fn serde_denies_unknown_fields() {
    let good = serde_json::to_value(tree(leaf("a"))).unwrap();
    assert!(serde_json::from_value::<DesignTree>(good.clone()).is_ok());
    let mut top = good.clone();
    top["extra"] = serde_json::json!(1);
    assert!(serde_json::from_value::<DesignTree>(top).is_err());
    let mut inner = good;
    inner["root"]["Node"]["extra"] = serde_json::json!(1);
    assert!(serde_json::from_value::<DesignTree>(inner).is_err());
}

#[test]
fn serde_round_trips_and_codes_are_public() {
    let t = tree(mixed());
    let s = serde_json::to_string(&t).unwrap();
    assert_eq!(serde_json::from_str::<DesignTree>(&s).unwrap(), t);
    assert_eq!(DESIGN_TREE_WINDOW_STEP_UNAVAILABLE, "design_tree_window_step_unavailable");
    assert_eq!(DESIGN_TREE_MODULE_UNKNOWN, "design_tree_module_unknown");
}

#[test]
fn deep_json_deserialize_errs_without_overflow() {
    let mut s = String::from(r#"{"Node":{"provider":"a","params":{},"coherent":true,"adjointable":true}}"#);
    for _ in 0..300 {
        s = format!(r#"{{"Conn":{{"conn":"Seq","children":[{s}]}}}}"#);
    }
    let doc = format!(r#"{{"schema":"forshor.design_tree/v1","geometry":null,"root":{s}}}"#);
    assert!(serde_json::from_str::<DesignTree>(&doc).is_err());
}

#[test]
fn deep_programmatic_tree_validates_iteratively() {
    // 100k levels: refused as too deep without recursing in validate/to_tokens.
    let t = tree(nest_seq(100_000));
    assert_eq!(t.validate().unwrap_err().code, "design_tree_too_deep");
    assert_eq!(t.to_tokens().unwrap_err().code, "design_tree_too_deep");
    std::mem::forget(t); // avoid the (recursive) derived Drop on this test-only shape
}

#[test]
fn geometry_round_trips() {
    let g = forshor_schema::OrderFindingGeometry::for_n(128).unwrap();
    let t = DesignTree { schema: DESIGN_TREE_SCHEMA.into(), geometry: Some(g), root: leaf("a") };
    let s = serde_json::to_string(&t).unwrap();
    assert_eq!(serde_json::from_str::<DesignTree>(&s).unwrap(), t);
}
