use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use forshor_components::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry};
use forshor_cost::design::{kernel_calls, price as price_tree};
use forshor_schema::budget::ErrorUnit::{self, HalfDiamond, OperatorNorm};
use forshor_schema::design_tree::{Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA};
use forshor_schema::rational::Rational;
use forshor_schema::{Refusal, RefusalClass};
use num_bigint::BigUint;

/// One price: exact T, Toffoli, peak, live, and `(name, unit, bound)` error items
/// with the bound as an exact rational.
fn price(t: &str, toffoli: u128, peak: u64, live: u64, errs: &[(&str, ErrorUnit, &str)]) -> NodePrice {
    let e60 = BigUint::from(10u32).pow(60);
    NodePrice {
        t: Rational::parse(t).unwrap(),
        toffoli,
        peak,
        live,
        errors: errs
            .iter()
            .map(|(n, u, b)| {
                let r = Rational::parse(b).unwrap();
                ((*n).to_string(), *u, (r.num() * &e60) / r.den())
            })
            .collect(),
        leaf: None,
    }
}

#[derive(Clone, Default)]
struct Calls(Arc<Mutex<Vec<(&'static str, Ctx)>>>, Vec<&'static str>);

impl Calls {
    /// Price calls per provider id, in registration order.
    fn price_calls(&self) -> Vec<(&'static str, usize)> {
        let log = self.0.lock().unwrap();
        self.1.iter().map(|id| (*id, log.iter().filter(|(p, _)| p == id).count())).collect()
    }
    fn contexts(&self, id: &str) -> Vec<Ctx> {
        self.0.lock().unwrap().iter().filter(|(p, _)| *p == id).map(|(_, c)| c.clone()).collect()
    }
    fn kernel_occurrences(&self) -> u64 {
        kernel_calls().occurrences
    }
    fn kernel_fold(&self) -> u64 {
        kernel_calls().fold
    }
}

struct Double {
    id: &'static str,
    plain: NodePrice,
    controlled: Option<NodePrice>,
    rotations: u128,
    controlled_rotations: Option<u128>,
    log: Arc<Mutex<Vec<(&'static str, Ctx)>>>,
}

impl NodeCostProvider for Double {
    fn id(&self) -> &'static str {
        self.id
    }
    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape { rotations: self.rotations, group: Some("g".into()), ..NodeShape::default() })
    }
    fn shape_in(&self, node: &Node, controlled: bool) -> Result<NodeShape, Refusal> {
        let mut s = self.shape(node)?;
        if let (true, Some(r)) = (controlled, self.controlled_rotations) {
            s.rotations = r;
        }
        Ok(s)
    }
    fn price(&self, _node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        self.log.lock().unwrap().push((self.id, ctx.clone()));
        Ok(match (&self.controlled, ctx.controlled) {
            (Some(c), true) => c.clone(),
            _ => self.plain.clone(),
        })
    }
}

fn counting_registry(spec: &[(&'static str, NodePrice, Option<NodePrice>)]) -> (Registry, Calls) {
    let mut calls = Calls::default();
    let mut reg = Registry::new();
    for (i, (id, plain, controlled)) in spec.iter().enumerate() {
        calls.1.push(id);
        reg.register(Box::new(Double {
            id,
            plain: plain.clone(),
            controlled: controlled.clone(),
            rotations: i as u128 + 1,
            controlled_rotations: None,
            log: calls.0.clone(),
        }))
        .unwrap();
    }
    (reg, calls)
}

fn node(p: &str) -> Tree {
    Tree::Node(Node { provider: p.into(), params: BTreeMap::new(), coherent: true, adjointable: true })
}

fn conn(conn: Connector, children: Vec<Tree>) -> Tree {
    Tree::Conn { conn, children }
}

fn design(root: Tree) -> DesignTree {
    DesignTree { schema: DESIGN_TREE_SCHEMA.into(), geometry: None, root }
}

/// Seq[ Repeat 3 (window), Ctrl 1 (pp leaf), TreeNode{4, 0}(adder, b3, b3, b3), Adj (shave) ].
fn mixed_tree() -> DesignTree {
    design(conn(
        Connector::Seq,
        vec![
            conn(Connector::Repeat { count: 3 }, vec![node("windowed.catalog")]),
            conn(Connector::Ctrl { controls: 1 }, vec![node("pp.signed_leaf")]),
            conn(
                Connector::TreeNode { arity: 4, frame: 0 },
                vec![node("adder.gidney"), node("overlay.b3"), node("overlay.b3"), node("overlay.b3")],
            ),
            conn(Connector::Adj, vec![node("af.shave")]),
        ],
    ))
}

fn mixed_registry() -> (Registry, Calls) {
    counting_registry(&[
        ("windowed.catalog", price("1000/1", 100, 50, 20, &[("window", OperatorNorm, "1/1000000000")]), None),
        // Controlled variant second; the uncontrolled one has live = peak.
        ("pp.signed_leaf", price("10/1", 2, 7, 7, &[]), Some(price("14/1", 3, 8, 4, &[]))),
        ("adder.gidney", price("0/1", 40, 41, 41, &[]), None),
        ("overlay.b3", price("1/3", 0, 5, 5, &[("b3_site", HalfDiamond, "1/2000000000")]), None),
        ("af.shave", price("41/2", 5, 9, 9, &[]), None),
    ])
}

fn delta() -> Rational {
    Rational::parse("1/100").unwrap()
}

// Test doubles stand in for providers that ship later. Each later provider replaces its
// double in this same test, and the totals below must then be recomputed from that
// provider's node price, never deleted.
#[test]
fn design_tree_mixed_workstreams_prices_once() {
    let (reg, calls) = mixed_registry();
    let before = kernel_calls();
    let cost = price_tree(&mixed_tree(), &reg, &delta()).unwrap();
    assert_eq!(cost.t_exact.to_string(), "6071/2");
    assert_eq!(cost.t_ceil(), 3036u32.into()); // per-node ceilings would give 3038
    assert_eq!((cost.toffoli, cost.peak_qubits), (348, 50));
    assert_eq!(cost.ledger_total().to_string(), "9/2000000000");
    assert_eq!(
        calls.price_calls(),
        [("windowed.catalog", 1), ("pp.signed_leaf", 1), ("adder.gidney", 1), ("overlay.b3", 1), ("af.shave", 1)]
    );
    assert_eq!(
        (calls.kernel_occurrences() - before.occurrences, calls.kernel_fold() - before.fold),
        (1, 1)
    );
}

#[test]
fn contexts_carry_controlled_multiplicity_and_rotation_groups() {
    let (reg, calls) = mixed_registry();
    price_tree(&mixed_tree(), &reg, &delta()).unwrap();
    let pp = calls.contexts("pp.signed_leaf");
    assert_eq!(pp.len(), 1);
    assert!(pp[0].controlled);
    let w = &calls.contexts("windowed.catalog")[0];
    assert!(!w.controlled);
    assert_eq!(w.multiplicity, 3);
    assert_eq!(w.delta, delta());
    assert_eq!(calls.contexts("overlay.b3")[0].multiplicity, 3);
    // rotations are 1..=5 by registration order; occurrences [3, 1, 1, 3, 1].
    assert_eq!(w.rotation_groups.get("g"), Some(&(3 + 2 + 3 + 3 * 4 + 5)));
}

#[test]
fn a_controlled_occurrence_books_its_controlled_rotation_count() {
    let log = Calls::default().0;
    let mut reg = Registry::new();
    for (id, rotations, controlled_rotations) in [("plain", 3u128, None), ("pp.signed_leaf", 2, Some(4u128))] {
        reg.register(Box::new(Double {
            id,
            plain: price("1/1", 1, 1, 1, &[]),
            controlled: None,
            rotations,
            controlled_rotations,
            log: log.clone(),
        }))
        .unwrap();
    }
    let tree = design(conn(
        Connector::Seq,
        vec![node("plain"), conn(Connector::Ctrl { controls: 1 }, vec![node("pp.signed_leaf")])],
    ));
    price_tree(&tree, &reg, &delta()).unwrap();
    let ctx = log.lock().unwrap().iter().find(|(p, _)| *p == "plain").unwrap().1.clone();
    // 3 uncontrolled + 4 under the control, not 3 + 2.
    assert_eq!(ctx.rotation_groups.get("g"), Some(&7));
}

#[test]
fn error_items_follow_ledger_order() {
    // Inside a TreeNode the children 1.. come before child 0 (own).
    let (reg, _) = counting_registry(&[
        ("windowed.catalog", price("1000/1", 100, 50, 20, &[("window", OperatorNorm, "1/1000000000")]), None),
        ("pp.signed_leaf", price("10/1", 2, 7, 7, &[]), Some(price("14/1", 3, 8, 4, &[("pp", OperatorNorm, "1/10")]))),
        ("adder.gidney", price("0/1", 40, 41, 41, &[("own", OperatorNorm, "1/10")]), None),
        ("overlay.b3", price("1/3", 0, 5, 5, &[("b3_site", HalfDiamond, "1/2000000000")]), None),
        ("af.shave", price("41/2", 5, 9, 9, &[("shave", HalfDiamond, "1/10")]), None),
    ]);
    let cost = price_tree(&mixed_tree(), &reg, &delta()).unwrap();
    let order: Vec<(&str, u32, u128)> =
        cost.error_items.iter().map(|e| (e.name.as_str(), e.node, e.occurrences)).collect();
    assert_eq!(order, [("window", 0, 3), ("pp", 1, 1), ("b3_site", 3, 3), ("own", 2, 1), ("shave", 4, 1)]);
    assert!(cost.error_items.iter().all(|e| e.weight == Rational::from_int(1)));
}

#[test]
fn memo_key_separates_controlled_and_overlay() {
    // The same node bare, under Ctrl and under an Overlay: three prices, each once.
    let tree = design(conn(
        Connector::Seq,
        vec![
            node("pp.signed_leaf"),
            conn(Connector::Ctrl { controls: 1 }, vec![node("pp.signed_leaf")]),
            conn(Connector::Repeat { count: 2 }, vec![node("pp.signed_leaf")]),
            conn(
                Connector::Overlay { scope: "step1".into(), form: "b2u".into() },
                vec![node("pp.signed_leaf")],
            ),
        ],
    ));
    let (reg, calls) =
        counting_registry(&[("pp.signed_leaf", price("10/1", 2, 7, 7, &[]), Some(price("14/1", 3, 8, 4, &[])))]);
    let cost = price_tree(&tree, &reg, &delta()).unwrap();
    // bare ×3 (once plus Repeat 2), controlled ×1, overlay ×1
    assert_eq!(cost.t_exact.to_string(), "54/1");
    assert_eq!(cost.toffoli, 2 * 3 + 3 + 2);
    let ctx = calls.contexts("pp.signed_leaf");
    let keys: Vec<(bool, Option<(String, String)>, u128)> =
        ctx.iter().map(|c| (c.controlled, c.overlay.clone(), c.multiplicity)).collect();
    assert_eq!(
        keys,
        [(false, None, 3), (true, None, 1), (false, Some(("step1".into(), "b2u".into())), 1)]
    );
}

#[test]
fn provider_unknown_is_a_rule_refusal() {
    let (reg, _) = counting_registry(&[("adder.gidney", price("0/1", 40, 41, 41, &[]), None)]);
    let r = price_tree(&mixed_tree(), &reg, &delta()).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), ("provider_unknown", RefusalClass::Rejection));
}

#[test]
fn provider_live_exceeds_peak_is_a_fault() {
    let (reg, _) = counting_registry(&[("adder.gidney", price("0/1", 40, 41, 42, &[]), None)]);
    let r = price_tree(&design(node("adder.gidney")), &reg, &delta()).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), ("provider_live_exceeds_peak", RefusalClass::Stop));
}

#[test]
fn fold_overflow_is_a_limit() {
    // Denominators whose LCM does not fit in u128.
    let big = format!("1/{}", BigUint::from(2u32).pow(127));
    let (reg, _) = counting_registry(&[
        ("a", price(&big, 0, 1, 1, &[]), None),
        ("b", price("1/3", 0, 1, 1, &[]), None),
    ]);
    let tree = design(conn(Connector::Seq, vec![node("a"), node("b")]));
    let r = price_tree(&tree, &reg, &delta()).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), ("fold_overflow", RefusalClass::Limit));

    // A total past u128 inside the kernel.
    let (reg, _) = counting_registry(&[("a", price(&format!("{}/1", u128::MAX), 0, 1, 1, &[]), None)]);
    let tree = design(conn(Connector::Repeat { count: 2 }, vec![node("a")]));
    let r = price_tree(&tree, &reg, &delta()).unwrap_err();
    assert_eq!((r.code.as_str(), r.class), ("fold_overflow", RefusalClass::Limit));
}

#[test]
fn design_tree_refusals_pass_through() {
    let (reg, _) = mixed_registry();
    let tree = design(conn(Connector::Repeat { count: 0 }, vec![node("af.shave")]));
    let r = price_tree(&tree, &reg, &delta()).unwrap_err();
    assert_eq!(r.code, "design_tree_repeat_zero");
}

#[test]
fn mixed_tree_encodes_to_the_fixed_vector() {
    let tree = mixed_tree();
    let (tokens, table) = tree.to_tokens().unwrap();
    assert_eq!(tokens, [1, 4, 5, 3, 0, 0, 0, 3, 1, 0, 1, 6, 4, 0, 0, 0, 2, 0, 3, 0, 3, 0, 3, 4, 0, 4]);
    assert_eq!(table.len(), 5);
}
