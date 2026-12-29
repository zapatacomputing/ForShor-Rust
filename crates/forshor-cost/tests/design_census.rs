//! The occurrence-weighted counts a design pass returns beside its cost.
use std::collections::BTreeMap;

use forshor_components::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry};
use forshor_cost::design::{price, price_census, FOLD_OVERFLOW};
use forshor_schema::design_tree::{Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA};
use forshor_schema::rational::Rational;
use forshor_schema::{Refusal, RefusalClass};
use num_bigint::BigUint;

struct Counted {
    id: &'static str,
    rotations: u128,
    counts: Vec<(&'static str, u128)>,
}

impl NodeCostProvider for Counted {
    fn id(&self) -> &'static str {
        self.id
    }
    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape {
            rotations: self.rotations,
            group: (self.rotations > 0).then(|| "g".to_owned()),
            counts: self.counts.iter().map(|(k, v)| ((*k).to_owned(), *v)).collect(),
        })
    }
    fn price(&self, _node: &Node, _ctx: &Ctx) -> Result<NodePrice, Refusal> {
        Ok(NodePrice {
            t: Rational::from_int(4),
            toffoli: 1,
            peak: 2,
            live: 1,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

fn node(p: &str) -> Tree {
    Tree::Node(Node { provider: p.into(), params: BTreeMap::new(), coherent: true, adjointable: true })
}

fn delta() -> Rational {
    Rational::new(BigUint::from(1u8), BigUint::from(100u8)).unwrap()
}

/// Seq[ Repeat 3 (a), TreeNode{2, 0}(b, a, a, a) ]: `a` occurs 6 times, `b` once.
fn tree() -> DesignTree {
    DesignTree {
        schema: DESIGN_TREE_SCHEMA.into(),
        geometry: None,
        root: Tree::Conn {
            conn: Connector::Seq,
            children: vec![
                Tree::Conn { conn: Connector::Repeat { count: 3 }, children: vec![node("a")] },
                Tree::Conn {
                    conn: Connector::TreeNode { arity: 4, frame: 0 },
                    children: vec![node("b"), node("a"), node("a"), node("a")],
                },
            ],
        },
    }
}

fn registry(a_toffoli: u128) -> Registry {
    let mut reg = Registry::new();
    reg.register(Box::new(Counted { id: "a", rotations: 1, counts: vec![("toffoli", a_toffoli), ("leaves", 1)] }))
        .unwrap();
    reg.register(Box::new(Counted { id: "b", rotations: 0, counts: vec![("and", 5)] })).unwrap();
    reg
}

#[test]
fn counts_are_occurrence_weighted_in_the_same_pass() {
    let (cost, census) = price_census(&tree(), &registry(2), &delta()).unwrap();
    let expect: BTreeMap<String, u128> = [("and", 5u128), ("leaves", 6), ("rotations", 6), ("toffoli", 12)]
        .into_iter()
        .map(|(k, v)| (k.to_owned(), v))
        .collect();
    assert_eq!(census, expect);
    assert_eq!(cost, price(&tree(), &registry(2), &delta()).unwrap());
}

#[test]
fn a_count_that_overflows_is_a_limit() {
    let e = price_census(&tree(), &registry(u128::MAX / 2), &delta()).unwrap_err();
    assert_eq!(e.code, FOLD_OVERFLOW);
    assert_eq!(e.class, RefusalClass::Limit);
}
