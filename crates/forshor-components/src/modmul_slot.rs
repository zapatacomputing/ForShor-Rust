//! Layer-2 Acyclic Trait Slot for In-Place Modular Multiplication in `(Z/NZ)^*`
//! (`ModMulSlot`).
//!
//! Strictly math-first order finding (`|x> -> |a * x mod N>` for invertible
//! `a in (Z/NZ)^*`), enforcing operand width `128..=16_384`, `ExtReg` reserve
//! disjointness (active and reserve registers), exact rational error conservation, and honest
//! assurance anti-promotion. Zero sibling-provider coupling, zero floats.
#![forbid(unsafe_code)]

use std::cmp::Ordering;

use serde::{Deserialize, Serialize};

use forshor_schema::design_tree::DesignTree;
use forshor_schema::{
    AssuranceGrade, ExactRat, IpModMulSpec, IpModMulVariant, Refusal, RefusalClass, SubroutineCert,
};

/// Typed Layer-2 evaluation request for `ModMulSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModMulEvalRequest {
    pub spec: IpModMulSpec,
    /// Must be `true` (`gcd(a, N) == 1` in `(Z/NZ)^*`); non-unit multipliers fail closed.
    pub multiplier_is_unit: bool,
    pub claimed_assurance: AssuranceGrade,
}

/// Typed Layer-2 evaluation output returned by `ModMulSlot`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModMulEvalOutput {
    pub provider_id: String,
    pub variant: IpModMulVariant,
    pub width_bits: u64,
    pub live_q: u64,
    pub disjoint_q: u64,
    pub and_pairs: u128,
    pub toffoli_ccx: u128,
    pub rotations: u128,
    pub effective_error: ExactRat,
    pub cert: SubroutineCert,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tree: Option<DesignTree>,
}

/// Pluggable Layer-2 algebraic trait slot for in-place modular multiplication.
pub trait ModMulSlot: Send + Sync {
    fn slot_id(&self) -> &'static str;
    fn supports_variant(&self, variant: IpModMulVariant) -> bool;
    fn evaluate_modmul(&self, req: &ModMulEvalRequest) -> Result<ModMulEvalOutput, Refusal>;
}

/// Validate a `ModMulEvalRequest` before provider execution.
pub fn validate_modmul_request(req: &ModMulEvalRequest) -> Result<(), Refusal> {
    validate_modmul_request_with_small_witness(req, false)
}

/// Validate a `ModMulEvalRequest` with optional small-witness width allowance (`2..=16_384`).
pub fn validate_modmul_request_with_small_witness(
    req: &ModMulEvalRequest,
    allow_small: bool,
) -> Result<(), Refusal> {
    if !req.multiplier_is_unit {
        return Err(Refusal::new(
            "modmul_nonunit_multiplier",
            RefusalClass::Rejection,
            "in-place modular multiplication in (Z/NZ)^* requires multiplier gcd(a, N) == 1",
        ));
    }
    req.spec.validate_with_small_witness(allow_small)?;
    let ceiling = req.spec.honest_assurance_ceiling();
    if req.claimed_assurance.rank() > ceiling.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            format!(
                "ModMulEvalRequest claimed_assurance {} exceeds honest ceiling {}",
                req.claimed_assurance.as_str(),
                ceiling.as_str()
            ),
        ));
    }
    Ok(())
}

/// Verify provider output strictly respects width, qubit, error-budget, and `SubroutineTy` invariants.
pub fn validate_modmul_contract(
    req: &ModMulEvalRequest,
    out: &ModMulEvalOutput,
) -> Result<(), Refusal> {
    validate_modmul_contract_with_small_witness(req, out, false)
}

/// Verify provider output with optional small-witness width allowance (`2..=16_384`).
pub fn validate_modmul_contract_with_small_witness(
    req: &ModMulEvalRequest,
    out: &ModMulEvalOutput,
    allow_small: bool,
) -> Result<(), Refusal> {
    validate_modmul_request_with_small_witness(req, allow_small)?;
    if out.variant != req.spec.variant || out.width_bits != req.spec.operand_width_n {
        return Err(Refusal::new(
            "E:ip-modmul-width-range",
            RefusalClass::Rejection,
            "ModMulEvalOutput variant or width_bits disagrees with request",
        ));
    }
    if out.live_q < req.spec.operand_width_n || out.live_q > out.disjoint_q {
        return Err(Refusal::new(
            "E:cost-qubit-invariant",
            RefusalClass::Limit,
            format!(
                "ModMulEvalOutput requires n ({}) <= live_q ({}) <= disjoint_q ({})",
                req.spec.operand_width_n, out.live_q, out.disjoint_q
            ),
        ));
    }
    let eff = out.effective_error.to_bigrat()?;
    let budget = req.spec.error_budget.to_bigrat()?;
    if eff.is_negative() || eff.cmp_rat(&budget) == Ordering::Greater {
        return Err(Refusal::new(
            "E:error-budget-exceeded",
            RefusalClass::Rejection,
            "ModMulEvalOutput effective_error exceeds declared exact rational error_budget",
        ));
    }
    out.cert.ty.validate()?;
    let ceiling = req.spec.honest_assurance_ceiling();
    if out.cert.ty.cert.grade.rank() > ceiling.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            "ModMulSlot SubroutineCert grade exceeds honest ceiling",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, ContextAlgebra, CostAlgebra, CostBasis, ErrorChannel,
        ExtReg, MetricBasis, MetricBasisVec, PhaseVerifierKind, RegisterEncoding, RegisterPin,
        RegisterSig, SubroutineTy, WirePolarity, IP_MODMUL_SCHEMA,
    };

    struct MockDialogExactSlot;

    impl ModMulSlot for MockDialogExactSlot {
        fn slot_id(&self) -> &'static str {
            "mock_ip_modmul_slot"
        }

        fn supports_variant(&self, variant: IpModMulVariant) -> bool {
            matches!(
                variant,
                IpModMulVariant::DialogExact | IpModMulVariant::DialogApprox
            )
        }

        fn evaluate_modmul(&self, req: &ModMulEvalRequest) -> Result<ModMulEvalOutput, Refusal> {
            validate_modmul_request(req)?;
            if !self.supports_variant(req.spec.variant) {
                return Err(Refusal::new(
                    "E:provider-unsupported-kind",
                    RefusalClass::Unsupported,
                    "unsupported IpModMulVariant",
                ));
            }
            let n = req.spec.operand_width_n;
            let live_q = 2 * n + 4;
            let and_pairs = (n as u128) * (n as u128) * 4;
            let basis = req.spec.cost_basis;
            let ceiling = req.spec.honest_assurance_ceiling();
            let ty = SubroutineTy {
                domain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "x".to_string(),
                        encoding: RegisterEncoding::CanonicalMod { modulus_bits: n },
                        width: n,
                        polarity: WirePolarity::InPlace,
                    }],
                },
                codomain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "x_out".to_string(),
                        encoding: RegisterEncoding::CanonicalMod { modulus_bits: n },
                        width: n,
                        polarity: WirePolarity::InPlace,
                    }],
                },
                context: ContextAlgebra {
                    supports_coherent_control: true,
                    global_phase_exact: true,
                    supports_adjoint: true,
                    uses_midcircuit_mx: false,
                    phase_verifier: PhaseVerifierKind::None,
                },
                ancilla: AncillaDiscipline {
                    clean_peak: n + 4,
                    clean_disjoint: n + 4,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: 0,
                    restoration_verified: true,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs,
                    toffoli_ccx: 0,
                    t_single: 0,
                    rotations: 0,
                    t_rot_num: "0".to_string(),
                    t_rot_den: "1".to_string(),
                    clifford_1q: 0,
                    clifford_2q: and_pairs * 2,
                    meas_mx: 0,
                    live_q,
                    disjoint_q: live_q,
                    forward_extent_q: live_q,
                    c_post: "UNPRICED".to_string(),
                    bases: MetricBasisVec {
                        t_arith: MetricBasis::Basis(basis),
                        t_rot: MetricBasis::Unpriced,
                        live_q: MetricBasis::Basis(basis),
                        disjoint_q: MetricBasis::Basis(basis),
                        clifford_2q: MetricBasis::Basis(basis),
                        err: MetricBasis::Basis(basis),
                        p_keep: MetricBasis::Basis(basis),
                        c_post: MetricBasis::Unpriced,
                    },
                },
                cert: AssuranceCert {
                    grade: req.claimed_assurance,
                    ceiling,
                    used_fallback: false,
                    kernel_crate: "mock_ip_modmul_kernel".to_string(),
                    binding_sha256: "4".repeat(64),
                },
            };
            let out = ModMulEvalOutput {
                provider_id: "forshor/mock-ip-modmul@1.0.0".to_string(),
                variant: req.spec.variant,
                width_bits: n,
                live_q,
                disjoint_q: live_q,
                and_pairs,
                toffoli_ccx: 0,
                rotations: 0,
                effective_error: req.spec.error_budget.clone(),
                cert: SubroutineCert {
                    schema: crate::SUBROUTINE_CERT_SCHEMA.to_string(),
                    provider_id: "forshor/mock-ip-modmul@1.0.0".to_string(),
                    implementation_rev: "mock_v1".to_string(),
                    variant: "dialog_exact".to_string(),
                    ty,
                    plan_sha256: "5".repeat(64),
                    notes: vec![],
                },
                tree: None,
            };
            validate_modmul_contract(req, &out)?;
            Ok(out)
        }
    }

    fn valid_req() -> ModMulEvalRequest {
        ModMulEvalRequest {
            spec: IpModMulSpec {
                schema: IP_MODMUL_SCHEMA.to_string(),
                variant: IpModMulVariant::DialogExact,
                operand_width_n: 2048,
                ext_reg: ExtReg {
                    active: vec![1, 2],
                    reserve: vec![3, 4],
                },
                error_budget: ExactRat::zero(),
                under_coherent_control: true,
                under_adjoint: false,
                uses_midcircuit_mx: false,
                global_phase_exact: true,
                dirty_ancilla_restored: true,
                cost_basis: CostBasis::Exact,
                claimed_assurance: AssuranceGrade::S5,
            },
            multiplier_is_unit: true,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn mock_modmul_slot_positive_and_negative_controls() {
        let slot: &dyn ModMulSlot = &MockDialogExactSlot;
        assert_eq!(slot.slot_id(), "mock_ip_modmul_slot");
        assert!(slot.supports_variant(IpModMulVariant::DialogExact));
        assert!(!slot.supports_variant(IpModMulVariant::BeauregardPair));

        let req = valid_req();
        let out = slot.evaluate_modmul(&req).unwrap();
        assert_eq!(out.width_bits, 2048);
        assert_eq!(out.live_q, 4100);

        // Negative: non-unit multiplier refused in (Z/NZ)^*
        let mut nonunit = valid_req();
        nonunit.multiplier_is_unit = false;
        assert_eq!(
            slot.evaluate_modmul(&nonunit).unwrap_err().code,
            "modmul_nonunit_multiplier"
        );

        // Negative: ExtReg reserve alias refused
        let mut aliased = valid_req();
        aliased.spec.ext_reg.reserve.push(1);
        assert_eq!(
            slot.evaluate_modmul(&aliased).unwrap_err().code,
            "E:reserve-register-alias"
        );

        // Negative: effective error exceeding budget refused by contract validator
        let mut over_out = out.clone();
        over_out.effective_error = ExactRat::from_u128(1, 1000).unwrap();
        assert_eq!(
            validate_modmul_contract(&req, &over_out).unwrap_err().code,
            "E:error-budget-exceeded"
        );
    }
}
