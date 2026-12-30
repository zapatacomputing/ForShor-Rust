#![forbid(unsafe_code)]

use forshor_components::adder_choice::AdderChoice;
use forshor_components::{
    ControlMode, ModMulEvalRequest, QuantumSubroutineProvider, SubroutineDirection, SubroutineKind,
    SubroutineRequest,
};
use forshor_provider_ip_modmul::{
    recount_tree_adders, resolve_adder_slot, IpModMulOptions, IpModMulProvider,
};
use forshor_schema::{
    AssuranceGrade, CostBasis, ExactRat, ExtReg, IpModMulSpec, IpModMulVariant, IP_MODMUL_SCHEMA,
};

fn build_req(
    n: u64,
    variant: IpModMulVariant,
    adder: AdderChoice,
    under_coherent_control: bool,
) -> ModMulEvalRequest {
    let is_gidney = adder == AdderChoice::Gidney;
    let (eps, basis, grade) = match (variant, is_gidney) {
        (_, true) => (
            if variant == IpModMulVariant::DialogApprox {
                ExactRat::from_u128(1, 1000).unwrap()
            } else {
                ExactRat::zero()
            },
            CostBasis::Model,
            AssuranceGrade::S2,
        ),
        (IpModMulVariant::DialogApprox, false) => (
            ExactRat::from_u128(1, 1000).unwrap(),
            CostBasis::Bound,
            AssuranceGrade::S4,
        ),
        (IpModMulVariant::BeauregardPair, false) => {
            (ExactRat::zero(), CostBasis::Exact, AssuranceGrade::S4)
        }
        (IpModMulVariant::DialogExact, false) => {
            (ExactRat::zero(), CostBasis::Exact, AssuranceGrade::S5)
        }
    };
    ModMulEvalRequest {
        spec: IpModMulSpec {
            schema: IP_MODMUL_SCHEMA.to_string(),
            variant,
            operand_width_n: n,
            ext_reg: ExtReg {
                active: vec![1, 2],
                reserve: vec![3, 4],
            },
            error_budget: eps,
            under_coherent_control,
            under_adjoint: false,
            uses_midcircuit_mx: is_gidney,
            global_phase_exact: true,
            dirty_ancilla_restored: true,
            cost_basis: basis,
            claimed_assurance: grade,
        },
        multiplier_is_unit: true,
        claimed_assurance: grade,
    }
}

#[test]
fn oracle_parity_small_n() {
    let provider = IpModMulProvider::new();
    let cases = [
        (4u64, 15u64, 7u64, 13u64),
        (5u64, 21u64, 5u64, 17u64),
        (8u64, 247u64, 7u64, 106u64),
    ];
    for (n, modulus, a, expected_inv) in cases {
        let a_inv = IpModMulProvider::check_unit_multiplier(modulus, a).unwrap();
        assert_eq!(a_inv, expected_inv);

        for variant in [
            IpModMulVariant::BeauregardPair,
            IpModMulVariant::DialogExact,
            IpModMulVariant::DialogApprox,
        ] {
            for adder in [AdderChoice::Cuccaro, AdderChoice::Gidney] {
                let slot = resolve_adder_slot(adder).unwrap();
                let req = build_req(n, variant, adder, false);
                let design = provider
                    .evaluate_with_adder(
                        &req,
                        slot,
                        IpModMulOptions {
                            allow_small_witness: true,
                            ..Default::default()
                        },
                    )
                    .unwrap();
                let out = &design.detailed.output;
                let tree_sum = recount_tree_adders(&design.tree);
                let total_units = out.toffoli_ccx + out.and_pairs;
                assert_eq!(tree_sum, total_units);

                let num_adders: u128 = match variant {
                    IpModMulVariant::BeauregardPair => 10 * u128::from(n),
                    IpModMulVariant::DialogExact => 14 * u128::from(n),
                    IpModMulVariant::DialogApprox => 10 * u128::from(n) + 2,
                };
                let per_add: u128 = match adder {
                    AdderChoice::Cuccaro => 2 * u128::from(n) - 1,
                    AdderChoice::Gidney => u128::from(n),
                    _ => unreachable!(),
                };
                let expected_units = num_adders * per_add;
                let expected_live = 4 * n
                    + if variant == IpModMulVariant::DialogExact {
                        5
                    } else {
                        4
                    };
                let expected_peak = expected_live
                    + match adder {
                        AdderChoice::Cuccaro => 1,
                        AdderChoice::Gidney => n,
                        _ => unreachable!(),
                    };
                assert_eq!(out.live_q, expected_live);
                assert_eq!(out.disjoint_q, expected_peak);
                assert_eq!(total_units, expected_units);
                assert_eq!(design.detailed.total_t_per_shot, 4 * expected_units);
            }
        }
    }
}

#[test]
fn n2048_fold_is_adder_sum() {
    let provider = IpModMulProvider::new();
    let n = 2048u64;
    let formula_45 = 45u128 * (u128::from(n) * u128::from(n) + u128::from(n) * u128::from(n));
    for variant in [
        IpModMulVariant::BeauregardPair,
        IpModMulVariant::DialogExact,
        IpModMulVariant::DialogApprox,
    ] {
        for adder in [AdderChoice::Cuccaro, AdderChoice::Gidney] {
            let slot = resolve_adder_slot(adder).unwrap();
            let req = build_req(n, variant, adder, false);
            let design = provider
                .evaluate_with_adder(&req, slot, IpModMulOptions::default())
                .unwrap();
            let out = &design.detailed.output;
            let tree_sum = recount_tree_adders(&design.tree);
            let total_units = out.toffoli_ccx + out.and_pairs;
            assert_eq!(tree_sum, total_units);
            assert_ne!(total_units, formula_45);
        }
    }
}

#[test]
fn negative_controls_and_subroutine_provider() {
    let provider = IpModMulProvider::new();

    // >= 2 negative controls per rule:
    // 1. modmul_nonunit_multiplier
    assert_eq!(
        IpModMulProvider::check_unit_multiplier(15, 6)
            .unwrap_err()
            .code,
        "modmul_nonunit_multiplier"
    );
    assert_eq!(
        IpModMulProvider::check_unit_multiplier(21, 9)
            .unwrap_err()
            .code,
        "modmul_nonunit_multiplier"
    );
    let mut nonunit_req = build_req(
        2048,
        IpModMulVariant::DialogExact,
        AdderChoice::Cuccaro,
        true,
    );
    nonunit_req.multiplier_is_unit = false;
    assert_eq!(
        provider
            .evaluate_with_adder(
                &nonunit_req,
                resolve_adder_slot(AdderChoice::Cuccaro).unwrap(),
                IpModMulOptions::default()
            )
            .unwrap_err()
            .code,
        "modmul_nonunit_multiplier"
    );

    // 2. DialogApprox eps = 0 or 1 -> refused
    let mut approx_zero = build_req(
        2048,
        IpModMulVariant::DialogApprox,
        AdderChoice::Cuccaro,
        false,
    );
    approx_zero.spec.error_budget = ExactRat::zero();
    assert_eq!(
        provider
            .evaluate_with_adder(
                &approx_zero,
                resolve_adder_slot(AdderChoice::Cuccaro).unwrap(),
                IpModMulOptions::default()
            )
            .unwrap_err()
            .code,
        "E:ip-modmul-error-invalid"
    );
    let mut approx_one = build_req(
        2048,
        IpModMulVariant::DialogApprox,
        AdderChoice::Cuccaro,
        false,
    );
    approx_one.spec.error_budget = ExactRat::one();
    assert_eq!(
        provider
            .evaluate_with_adder(
                &approx_one,
                resolve_adder_slot(AdderChoice::Cuccaro).unwrap(),
                IpModMulOptions::default()
            )
            .unwrap_err()
            .code,
        "E:error-budget-exceeded"
    );

    // 3. Aliased registers -> refused
    let mut alias1 = build_req(
        2048,
        IpModMulVariant::DialogExact,
        AdderChoice::Cuccaro,
        true,
    );
    alias1.spec.ext_reg.reserve.push(1);
    assert_eq!(
        provider
            .evaluate_with_adder(
                &alias1,
                resolve_adder_slot(AdderChoice::Cuccaro).unwrap(),
                IpModMulOptions::default()
            )
            .unwrap_err()
            .code,
        "E:reserve-register-alias"
    );
    let mut alias2 = build_req(
        2048,
        IpModMulVariant::BeauregardPair,
        AdderChoice::Cuccaro,
        true,
    );
    alias2.spec.ext_reg.active.push(1);
    assert_eq!(
        provider
            .evaluate_with_adder(
                &alias2,
                resolve_adder_slot(AdderChoice::Cuccaro).unwrap(),
                IpModMulOptions::default()
            )
            .unwrap_err()
            .code,
        "E:reserve-register-alias"
    );

    // 4. modmul_control_incompatible
    let approx_ctrl = build_req(
        2048,
        IpModMulVariant::DialogApprox,
        AdderChoice::Cuccaro,
        true,
    );
    assert_eq!(
        provider
            .evaluate_with_adder(
                &approx_ctrl,
                resolve_adder_slot(AdderChoice::Cuccaro).unwrap(),
                IpModMulOptions::default()
            )
            .unwrap_err()
            .code,
        "modmul_control_incompatible"
    );
    let gidney_ctrl = build_req(
        2048,
        IpModMulVariant::BeauregardPair,
        AdderChoice::Gidney,
        true,
    );
    assert_eq!(
        resolve_adder_slot(AdderChoice::Gidney)
            .unwrap()
            .evaluate_adder(2049, true)
            .unwrap_err()
            .code,
        "modmul_control_incompatible"
    );
    let _ = gidney_ctrl;

    // 5. QuantumSubroutineProvider synthesis
    let sreq = SubroutineRequest {
        kind: SubroutineKind::ControlledModMulStep,
        direction: SubroutineDirection::Forward,
        control: ControlMode::CoherentControl { ctrl_wire: 4 },
        target_wires: vec![0, 1],
        work_wires: vec![2, 3],
        ancilla_wires: vec![5],
        angle_num: 3,
        angle_den_exp: 5,
        modulus: 15,
        multiplier: 7,
    };
    let plan = provider.synthesize(&sreq).unwrap();
    assert!(plan.toffoli_count > 0);
}
