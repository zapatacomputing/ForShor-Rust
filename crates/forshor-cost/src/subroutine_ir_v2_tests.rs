//! Tests for `forshor.subroutine_ir/v2` gate-level emitter generated from `DesignTree`.
use std::collections::BTreeMap;
use std::path::Path;

use forshor_components::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry, SubroutineIrEmit};
use forshor_cost::design::price_census;
use forshor_cost::subroutine_ir::{emit_subroutine_ir_v2, DefaultSubroutineIrEmitter};
use forshor_schema::design_tree::{Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA};
use forshor_schema::rational::Rational;
use forshor_schema::{
    compute_subroutine_ir_v2_sha256, IrOp, OrderFindingGeometry, Refusal, SubroutineIrV2,
    MAX_OP_WIDTH_BITS, ORDERED_CTRL_SENSE_STANDARD_C0_C1, ORDERED_CTRL_SENSE_SWAPPED_C1_C0,
    SUBROUTINE_IR_SCHEMA,
};
use num_bigint::BigUint;
use serde_json::json;

/// Execute `IrOp` list bottom-up to derive `(peak_q, live_q, toffoli_and, rotations)`.
fn execute_ops(ops: &[IrOp]) -> (u64, u64, u128, u128) {
    let mut peak = 0u64;
    let mut live = 0u64;
    let mut tof_and = 0u128;
    let mut rot = 0u128;
    for op in ops {
        let (p, l, ta, r) = execute_op(op);
        peak = peak.max(p);
        live = live.max(l);
        tof_and += ta;
        rot += r;
    }
    (peak, live, tof_and, rot)
}

fn execute_op(op: &IrOp) -> (u64, u64, u128, u128) {
    match op {
        IrOp::Toffoli { count, .. } | IrOp::AndPair { count, .. } => (0, 0, u128::from(*count), 0),
        IrOp::Rotation { count, .. } => (0, 0, 0, u128::from(*count)),
        IrOp::Workspace { live_q, peak_q } => (*peak_q, *live_q, 0, 0),
        IrOp::Measure { .. } => (0, 0, 0, 0),
        IrOp::OrderedTwoCtrl { ops, .. }
        | IrOp::Seq { ops }
        | IrOp::Ctrl { ops, .. }
        | IrOp::Adj { ops }
        | IrOp::Module { ops, .. }
        | IrOp::Overlay { ops, .. } => execute_ops(ops),
        IrOp::Repeat { repeat_count, ops } => {
            let (p, l, ta, r) = execute_ops(ops);
            let c = u128::from(*repeat_count);
            (p, l, ta * c, r * c)
        }
        IrOp::WindowStep { windows, ops } => {
            let (p, l, ta, r) = execute_ops(ops);
            let w = u128::from(*windows);
            (p, l, ta * w, r * w)
        }
        IrOp::Par { branches } => {
            let mut peak = 0u64;
            let mut live = 0u64;
            let mut tof_and = 0u128;
            let mut rot = 0u128;
            for b in branches {
                let (bp, bl, bta, br) = execute_ops(b);
                peak = (peak + bl).max(bp + live);
                live += bl;
                tof_and += bta;
                rot += br;
            }
            (peak, live, tof_and, rot)
        }
        IrOp::TreeNode { frame, children, .. } => {
            let mut peak = 0u64;
            let mut live = 0u64;
            let mut tof_and = 0u128;
            let mut rot = 0u128;
            for ch in children {
                let (cp, cl, cta, cr) = execute_ops(ch);
                peak = peak.max(cp);
                live = live.max(cl);
                tof_and += cta;
                rot += cr;
            }
            (peak + *frame, live + *frame, tof_and, rot)
        }
    }
}

struct TestPpCostProvider(&'static str);

impl NodeCostProvider for TestPpCostProvider {
    fn id(&self) -> &'static str {
        self.0
    }
    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        let em = DefaultSubroutineIrEmitter;
        let geom = OrderFindingGeometry::for_n(2048).unwrap();
        let ops = em.emit_v2(node, &geom)?;
        let (_, _, ta, r) = execute_ops(&ops);
        Ok(NodeShape {
            rotations: r,
            group: (r > 0).then(|| "ross_selinger".to_string()),
            counts: BTreeMap::from([("toffoli".to_string(), ta)]),
        })
    }
    fn price(&self, node: &Node, _ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let em = DefaultSubroutineIrEmitter;
        let geom = OrderFindingGeometry::for_n(2048).unwrap();
        let ops = em.emit_v2(node, &geom)?;
        let (p, l, ta, r) = execute_ops(&ops);
        Ok(NodePrice {
            t: Rational::from_int(ta * 4 + r * 50),
            toffoli: ta,
            peak: p,
            live: l,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

#[test]
fn v2_counts_equal_receipt_on_every_oracle_component() {
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_string(),
        geometry: Some(OrderFindingGeometry::for_n(2048).unwrap()),
        root: Tree::Conn {
            conn: Connector::Par,
            children: vec![
                Tree::Node(Node {
                    provider: "pp.operands".to_string(),
                    params: BTreeMap::from([("widths".to_string(), json!([16, 16]))]),
                    coherent: true,
                    adjointable: true,
                }),
                Tree::Conn {
                    conn: Connector::TreeNode { arity: 4, frame: 6 },
                    children: vec![
                        Tree::Conn {
                            conn: Connector::Seq,
                            children: vec![
                                Tree::Node(Node {
                                    provider: "adder.template".to_string(),
                                    params: BTreeMap::from([
                                        ("width".to_string(), json!(8)),
                                        ("gidney".to_string(), json!(false)),
                                    ]),
                                    coherent: true,
                                    adjointable: true,
                                }),
                                Tree::Node(Node {
                                    provider: "negate.template".to_string(),
                                    params: BTreeMap::from([
                                        ("width".to_string(), json!(8)),
                                        ("scratch".to_string(), json!(false)),
                                    ]),
                                    coherent: true,
                                    adjointable: true,
                                }),
                            ],
                        },
                        Tree::Node(Node {
                            provider: "pp.signed_leaf".to_string(),
                            params: BTreeMap::from([("widths".to_string(), json!([8, 8]))]),
                            coherent: true,
                            adjointable: true,
                        }),
                        Tree::Node(Node {
                            provider: "pp.signed_leaf".to_string(),
                            params: BTreeMap::from([("widths".to_string(), json!([8, 8]))]),
                            coherent: true,
                            adjointable: true,
                        }),
                        Tree::Node(Node {
                            provider: "pp.signed_leaf".to_string(),
                            params: BTreeMap::from([("widths".to_string(), json!([8, 8]))]),
                            coherent: true,
                            adjointable: true,
                        }),
                    ],
                },
            ],
        },
    };

    let mut reg = Registry::new();
    for id in ["pp.operands", "adder.template", "negate.template", "pp.signed_leaf"] {
        reg.register(Box::new(TestPpCostProvider(id))).unwrap();
    }
    let delta = Rational::new(BigUint::from(1u8), BigUint::from(100u8)).unwrap();
    let (cost, census) = price_census(&tree, &reg, &delta).unwrap();

    static DEFAULT_EMITTER: DefaultSubroutineIrEmitter = DefaultSubroutineIrEmitter;
    let ir = emit_subroutine_ir_v2(&tree, &|_| {
        Some(&DEFAULT_EMITTER as &dyn SubroutineIrEmit)
    })
    .unwrap();
    assert_eq!(ir.schema, SUBROUTINE_IR_SCHEMA);
    let (exec_peak, _, exec_tof_and, exec_rot) = execute_ops(&ir.ops);
    let exec_t = exec_tof_and * 4 + exec_rot * 50;

    assert_eq!(exec_peak, cost.peak_qubits, "Delta Q == 0");
    assert_eq!(exec_tof_and, cost.toffoli, "Delta Toffoli+And == 0");
    assert_eq!(exec_rot, *census.get("rotations").unwrap_or(&0), "Delta Rot == 0");
    assert_eq!(Rational::from_int(exec_t), cost.t_exact, "Delta T == 0");
}

#[test]
fn v2_is_output_only() {
    let src_dir = option_env!("CARGO_MANIFEST_DIR")
        .map(|d| Path::new(d).join("src"))
        .unwrap_or_else(|| Path::new("forshor_cost/src").to_path_buf());
    for entry in std::fs::read_dir(&src_dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if fname == "subroutine_ir.rs"
            || fname == "subroutine_ir_v2_tests.rs"
            || fname == "lib.rs"
        {
            continue;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(
            !text.contains("SubroutineIrV2"),
            "pricing module `{fname}` must not reference SubroutineIrV2"
        );
    }
}

#[test]
fn v2_emits_every_connector() {
    let leaf = |id: &str, w: u64, tof: u64| {
        Tree::Node(Node {
            provider: id.to_string(),
            params: BTreeMap::from([
                ("width".to_string(), json!(w)),
                ("toffoli".to_string(), json!(tof)),
                ("live_q".to_string(), json!(w)),
                ("peak_q".to_string(), json!(w)),
            ]),
            coherent: true,
            adjointable: true,
        })
    };
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_string(),
        geometry: Some(OrderFindingGeometry::for_n(2048).unwrap()),
        root: Tree::Conn {
            conn: Connector::Seq,
            children: vec![
                Tree::Conn {
                    conn: Connector::Ctrl { controls: 2 },
                    children: vec![leaf("c_leaf", 8, 3)],
                },
                Tree::Conn {
                    conn: Connector::Adj,
                    children: vec![Tree::Conn {
                        conn: Connector::Seq,
                        children: vec![leaf("a1", 8, 1), leaf("a2", 8, 2)],
                    }],
                },
                Tree::Conn {
                    conn: Connector::Repeat { count: 4 },
                    children: vec![leaf("r_leaf", 8, 5)],
                },
                Tree::Conn {
                    conn: Connector::Par,
                    children: vec![leaf("p1", 8, 2), leaf("p2", 8, 3)],
                },
                Tree::Conn {
                    conn: Connector::TreeNode { arity: 2, frame: 4 },
                    children: vec![leaf("tn0", 8, 1), leaf("tn1", 8, 2)],
                },
                Tree::Conn {
                    conn: Connector::WindowStep { windows: 3 },
                    children: vec![leaf("w_leaf", 8, 4)],
                },
                Tree::Conn {
                    conn: Connector::Module { slot: "step1".to_string() },
                    children: vec![leaf("m_leaf", 8, 6)],
                },
                Tree::Conn {
                    conn: Connector::Overlay {
                        scope: "step2".to_string(),
                        form: "catalytic".to_string(),
                    },
                    children: vec![leaf("o_leaf", 8, 7)],
                },
            ],
        },
    };
    static DEFAULT_EMITTER: DefaultSubroutineIrEmitter = DefaultSubroutineIrEmitter;
    let ir = emit_subroutine_ir_v2(&tree, &|_| {
        Some(&DEFAULT_EMITTER as &dyn SubroutineIrEmit)
    })
    .unwrap();
    assert_eq!(ir.ops.len(), 1);
    let IrOp::Seq { ops } = &ir.ops[0] else {
        panic!("expected root Seq");
    };
    assert_eq!(ops.len(), 8);
    assert!(matches!(&ops[0], IrOp::Ctrl { controls: 2, .. }));
    // Adj wraps the inner Seq:
    let IrOp::Adj { ops: adj_ops } = &ops[1] else {
        panic!("expected Adj");
    };
    assert_eq!(adj_ops.len(), 1);
    assert!(matches!(&adj_ops[0], IrOp::Seq { ops: inner } if inner.len() == 4));
    assert!(matches!(&ops[2], IrOp::Repeat { repeat_count: 4, .. }));
    assert!(matches!(&ops[3], IrOp::Par { branches } if branches.len() == 2));
    assert!(matches!(&ops[4], IrOp::TreeNode { arity: 2, frame: 4, .. }));
    assert!(matches!(&ops[5], IrOp::WindowStep { windows: 3, .. }));
    assert!(matches!(&ops[6], IrOp::Module { slot, .. } if slot == "step1"));
    assert!(matches!(&ops[7], IrOp::Overlay { scope, form, .. } if scope == "step2" && form == "catalytic"));
}

#[test]
fn v2_width_cap() {
    let ok_ir = SubroutineIrV2::build(vec![IrOp::Toffoli {
        width_bits: MAX_OP_WIDTH_BITS,
        count: 1,
        controls: 2,
    }]);
    assert!(ok_ir.is_ok());

    let bad_ir = SubroutineIrV2::build(vec![IrOp::Toffoli {
        width_bits: MAX_OP_WIDTH_BITS + 1,
        count: 1,
        controls: 2,
    }]);
    assert_eq!(bad_ir.unwrap_err().code, "E:op-width");
}

#[test]
fn v2_tamper_refused() {
    let valid = SubroutineIrV2::build(vec![IrOp::Toffoli {
        width_bits: 16,
        count: 4,
        controls: 2,
    }])
    .unwrap();

    // 1. Mutated sha256
    let mut bad_sha = valid.clone();
    bad_sha.subroutine_ir_v2_sha256 = "0".repeat(64);
    assert_eq!(bad_sha.validate().unwrap_err().code, "E:subroutine-ir-sha256-mismatch");

    // 2. Unknown field
    let raw = serde_json::to_string(&valid).unwrap();
    let bad_json = raw.replacen('{', r#"{"extra":1,"#, 1);
    assert!(serde_json::from_str::<SubroutineIrV2>(&bad_json).is_err());

    // 3. repeat_count = 0
    let zero_rep = SubroutineIrV2::build(vec![IrOp::Repeat {
        repeat_count: 0,
        ops: vec![IrOp::Toffoli {
            width_bits: 8,
            count: 1,
            controls: 2,
        }],
    }]);
    assert_eq!(zero_rep.unwrap_err().code, "E:subroutine-ir-invalid");

    // 4. gidney_add (AndPair) under coherent control
    let gidney_ctrl = SubroutineIrV2::build(vec![IrOp::Ctrl {
        controls: 1,
        ops: vec![IrOp::AndPair {
            width_bits: 8,
            count: 7,
            under_coherent_control: false,
        }],
    }]);
    assert_eq!(gidney_ctrl.unwrap_err().code, "E:measure-under-control");
}

#[test]
fn ordered_two_control_swap_changes_digest_and_refuses_swapped_sense() {
    let op_01 = IrOp::OrderedTwoCtrl {
        width_bits: 16,
        ctrl0: 0,
        ctrl1: 1,
        sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
        ops: vec![IrOp::Toffoli {
            width_bits: 16,
            count: 10,
            controls: 2,
        }],
    };
    let op_10 = IrOp::OrderedTwoCtrl {
        width_bits: 16,
        ctrl0: 1,
        ctrl1: 0,
        sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
        ops: vec![IrOp::Toffoli {
            width_bits: 16,
            count: 10,
            controls: 2,
        }],
    };
    let sha_01 = compute_subroutine_ir_v2_sha256(&[op_01]);
    let sha_10 = compute_subroutine_ir_v2_sha256(&[op_10]);
    assert_ne!(sha_01, sha_10, "swapping (ctrl0, ctrl1) must change the digest");

    let swapped_sense = SubroutineIrV2::build(vec![IrOp::OrderedTwoCtrl {
        width_bits: 16,
        ctrl0: 0,
        ctrl1: 1,
        sense: ORDERED_CTRL_SENSE_SWAPPED_C1_C0,
        ops: vec![IrOp::Toffoli {
            width_bits: 16,
            count: 10,
            controls: 2,
        }],
    }]);
    assert_eq!(
        swapped_sense.unwrap_err().code,
        "E:circuit-ir-ordered-ctrl-swapped"
    );
}
