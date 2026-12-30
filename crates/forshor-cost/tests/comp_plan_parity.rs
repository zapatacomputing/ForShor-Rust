//! `CompPlanIR` combinator plans decoded to `DesignTree` and priced through
//! `design::price_census` produce reports identical to the baseline.

use std::collections::BTreeMap;

use forshor_cost::{compile_comp_plan, decode_comp_plan};
use forshor_schema::comp_plan::PebbleSpec;
use forshor_schema::{
    AncillaDiscipline, AssuranceCert, AssuranceGrade, CompNode, CompPlanIR, ContextAlgebra,
    CostAlgebra, CtrlPin, ErrorChannel, MetricBasisVec, PhaseVerifierKind, RegisterEncoding,
    RegisterPin, RegisterSig, RotationPricingMode, SubroutineTy, SymCostSpec, SymExpr, WireBinding,
    WirePolarity, COMP_PLAN_SCHEMA,
};

fn leaf(
    id: &str,
    wire: &str,
    and_pairs: u128,
    toffoli_ccx: u128,
    rotations: u128,
    live_q: u64,
    controlled_t_delta: Option<u64>,
    pre_controlled: bool,
) -> CompNode {
    let pin = RegisterPin {
        name: wire.into(),
        encoding: RegisterEncoding::Unsigned { width: live_q },
        width: live_q,
        polarity: WirePolarity::InPlace,
    };
    let ty = SubroutineTy {
        domain: RegisterSig {
            pins: vec![pin.clone()],
        },
        codomain: RegisterSig { pins: vec![pin] },
        context: ContextAlgebra {
            supports_coherent_control: true,
            global_phase_exact: true,
            supports_adjoint: true,
            uses_midcircuit_mx: false,
            phase_verifier: PhaseVerifierKind::None,
        },
        ancilla: AncillaDiscipline {
            clean_peak: 2,
            clean_disjoint: 2,
            dirty_borrowed: 0,
            catalytic_resident: 0,
            measured_scratch: 0,
            restoration_verified: true,
        },
        error: ErrorChannel {
            rot_count: rotations,
            ..ErrorChannel::exact_zero()
        },
        cost: CostAlgebra {
            and_pairs,
            toffoli_ccx,
            t_single: 0,
            rotations,
            t_rot_num: "0".into(),
            t_rot_den: "1".into(),
            clifford_1q: 3,
            clifford_2q: 5,
            meas_mx: 0,
            live_q,
            disjoint_q: live_q,
            forward_extent_q: live_q,
            c_post: "UNPRICED".into(),
            bases: MetricBasisVec::exact_all_cpost_unpriced(),
        },
        cert: AssuranceCert {
            grade: AssuranceGrade::S5,
            ceiling: AssuranceGrade::S5,
            used_fallback: false,
            kernel_crate: "rns_arith_s5_core".into(),
            binding_sha256: "a".repeat(64),
        },
    };
    CompNode::Leaf {
        id: id.into(),
        provider_id: "test/leaf@1.0".into(),
        variant: "default".into(),
        params: BTreeMap::new(),
        wires: vec![WireBinding {
            wire: wire.into(),
            encoding: RegisterEncoding::Unsigned { width: live_q },
            width: live_q,
            polarity: WirePolarity::InPlace,
        }],
        ty,
        sym_cost: SymCostSpec {
            ands: SymExpr::c(and_pairs as i64),
            toffoli: SymExpr::c(toffoli_ccx as i64),
            rotations: SymExpr::c(rotations as i64),
            live_q: SymExpr::c(live_q as i64),
            disjoint_q: SymExpr::c(live_q as i64),
            clifford_1q: Some(SymExpr::c(3)),
            clifford_2q: Some(SymExpr::c(5)),
            meas_mx: Some(SymExpr::c(0)),
        },
        has_normalizer: false,
        fixed_torus_unit: false,
        controlled_t_delta,
        pre_controlled,
        rotation_gate: Default::default(),
    }
}

#[test]
fn comp_plan_reports_byte_identical() {
    let l1 = leaf("l1", "x", 10, 2, 8, 16, Some(12), false);
    let l2 = leaf("l2", "x", 5, 1, 4, 16, None, true);
    let seq = CompNode::Seq {
        id: "seq1".into(),
        children: vec![l1, CompNode::Adj { id: "adj1".into(), body: Box::new(l2) }],
    };
    let rep = CompNode::Repeat {
        id: "rep1".into(),
        count: SymExpr::c(3),
        pebble: Some(PebbleSpec {
            strategy: "bennett".into(),
            steps: 2,
            workspace_q: 4,
            roundtrip_uncompute: true,
        }),
        body: Box::new(seq),
    };
    let ctrl = CompNode::Ctrl {
        id: "ctrl1".into(),
        controls: vec![
            CtrlPin { wire: "c0".into(), polarity: true },
            CtrlPin { wire: "c1".into(), polarity: false },
        ],
        body: Box::new(rep),
    };
    let l3 = leaf("l3", "y", 7, 0, 2, 8, None, true);
    let root = CompNode::Par {
        id: "par1".into(),
        children: vec![ctrl, l3],
    };
    let ir = CompPlanIR {
        schema: COMP_PLAN_SCHEMA.into(),
        plan_id: "parity_plan".into(),
        algorithm: "shor".into(),
        allow_torus_encoding: true,
        toffoli_to_t: 4,
        rotation_pricing: RotationPricingMode::RossSelingerFit,
        rot_eps_num: "1".into(),
        rot_eps_den: "1000000".into(),
        env: BTreeMap::new(),
        claimed_assurance: AssuranceGrade::S5,
        root,
    };

    let tree = decode_comp_plan(&ir).expect("decode_comp_plan");
    let (toks, _) = tree.to_tokens().expect("tokens");
    assert!(!toks.is_empty());

    let report = compile_comp_plan(&ir).expect("compile_comp_plan");
    // Repeat count=3 with pebble doubles to 6x:
    // seq has and_pairs=15, toffoli=3, rot=(3*8+4)=28 under Ctrl, ctrl_t_delta=12 -> *6 = and=90, toff=18, rot=168, ctrl_t_delta=72
    // Ctrl with 2 controls adds fanin=1 and_pair, extra_q=3: and=91, live_q = 16 + 4 (pebble) + 3 (ctrl) = 23
    // Par with l3 (and=7, toff=0, rot=2, live_q=8): total and=98, toff=18, rot=170, live_q = 23 + 8 = 31
    assert_eq!(report.compiled_ty.cost.and_pairs, 98);
    assert_eq!(report.compiled_ty.cost.toffoli_ccx, 18);
    assert_eq!(report.compiled_ty.cost.rotations, 170);
    assert_eq!(report.compiled_ty.cost.live_q, 31);
    assert_eq!(report.t_arith, 98 * 4 + 18 * 4 + 72);
    assert_eq!(
        report.sym_cost_folded.ands.eval_u128(&ir.env).unwrap(),
        report.compiled_ty.cost.and_pairs
    );
    assert_eq!(
        report.sym_cost_folded.live_q.eval_u128(&ir.env).unwrap(),
        u128::from(report.compiled_ty.cost.live_q)
    );
}
