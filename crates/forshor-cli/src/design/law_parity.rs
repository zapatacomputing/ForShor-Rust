//! The tree-node law of the design fold against the census it replaces: for a
//! band node, `Summary::band_peak` (the composition `Engine::visit` performs
//! through `Summary::include`) and the design pricer must give the same peak,
//! and the fold's live width must be max(live of the children) + frame.

use forshor_components::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry};
use forshor_schema::design_tree::{Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA};
use forshor_schema::rational::Rational;
use forshor_schema::Refusal;
use native_param::product::Summary;
use num_bigint::BigUint;
use serde_json::{json, Value};
use std::collections::BTreeMap;

/// A node whose peak and live width are its parameters.
struct Fixed;

impl NodeCostProvider for Fixed {
    fn id(&self) -> &'static str {
        "fixed"
    }
    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape::default())
    }
    fn price(&self, node: &Node, _ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let get = |k: &str| node.params[k].as_u64().unwrap();
        Ok(NodePrice {
            t: Rational::from_int(0),
            toffoli: 0,
            peak: get("peak"),
            live: get("live"),
            errors: Vec::new(),
            leaf: None,
        })
    }
}

fn fixed(peak: u64, live: u64) -> Tree {
    let params: BTreeMap<String, Value> =
        [("peak".to_owned(), json!(peak)), ("live".to_owned(), json!(live))].into_iter().collect();
    Tree::Node(Node { provider: "fixed".to_owned(), params, coherent: true, adjointable: true })
}

/// One band node: own `(peak, live)` and its checkpoint calls' `(peak, live)`.
fn band(own: (u64, u64), calls: &[(u64, u64)], frame: u64) -> Tree {
    let mut children = vec![fixed(own.0, own.1)];
    children.extend(calls.iter().map(|&(p, l)| fixed(p, l)));
    Tree::Conn {
        conn: Connector::TreeNode { arity: u8::try_from(children.len()).unwrap(), frame },
        children,
    }
}

fn peak_of(root: Tree) -> u64 {
    let mut reg = Registry::new();
    reg.register(Box::new(Fixed)).unwrap();
    let delta = Rational::new(BigUint::from(1u8), BigUint::from(100u8)).unwrap();
    let tree = DesignTree { schema: DESIGN_TREE_SCHEMA.to_owned(), geometry: None, root };
    forshor_cost::design::price(&tree, &reg, &delta).unwrap().peak_qubits
}

/// The fold's live width of `node`: beside a probe of peak `big` and live 0,
/// Par gives max(peak + 0, big + live) = big + live once `big` exceeds the peak.
fn live_of(node: Tree, big: u64) -> u64 {
    peak_of(Tree::Conn { conn: Connector::Par, children: vec![node, fixed(big, 0)] }) - big
}

fn check(own: (u64, u64), calls: &[(u64, u64)], frame: u64) {
    let census = Summary::band_peak(own.0, &calls.iter().map(|&(p, _)| (p, 1)).collect::<Vec<_>>(), frame).unwrap();
    let fold = peak_of(band(own, calls, frame));
    assert_eq!(fold, census, "peak: own {own:?}, calls {calls:?}, frame {frame}");
    let expect_live = calls.iter().map(|c| c.1).chain([own.1]).max().unwrap() + frame;
    let big = fold + 1;
    assert_eq!(live_of(band(own, calls, frame), big), expect_live, "live: own {own:?}, calls {calls:?}");
}

#[test]
fn the_rulings_vector_agrees() {
    // treenode_frame: own (41, 41), three calls (5, 5), frame 7: peak 48, live 48.
    check((41, 41), &[(5, 5), (5, 5), (5, 5)], 7);
    assert_eq!(peak_of(band((41, 41), &[(5, 5); 3], 7)), 48);
    // Own below its calls, and an own with no ancillas.
    check((1, 1), &[(9, 9), (12, 3), (4, 4)], 6);
    check((0, 0), &[(5, 2), (5, 2), (5, 2)], 0);
}

#[test]
fn repeated_calls_count_once_in_the_peak() {
    // A bands step includes one child `2k - 1` times; the peak takes it once.
    let census = Summary::band_peak(3, &[(17, 5)], 4).unwrap();
    assert_eq!(census, peak_of(band((3, 3), &[(17, 17); 5], 4)));
}

#[test]
fn random_band_shapes_agree() {
    // A fixed linear congruential sequence: the same shapes on every run.
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = |m: u64| {
        x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (x >> 33) % m
    };
    for _ in 0..200 {
        let k = 2 + next(7) as usize; // radix 2..8
        let own_peak = next(5000);
        let own = (own_peak, next(own_peak + 1));
        let calls: Vec<(u64, u64)> = (0..2 * k - 1)
            .map(|_| {
                let p = next(10_000);
                (p, next(p + 1))
            })
            .collect();
        check(own, &calls, next(9000));
    }
}
