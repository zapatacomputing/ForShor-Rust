//! Layer-2 Acyclic Trait Slot for Custom ANF & Table Lookup Encodings (trait
//! `LookupEncodingSlot`).
//!
//! Enforces AND-node accounting rule (strict separation of `and_nodes` and `clean_ancilla_peak`,
//! strictly additive concurrent live qubits `live_q >= persistent_q + clean_ancilla_peak`)
//! and uncompute rule (ONLY `CleanReversibleBennett` permitted under coherent control or adjoint)
//! with zero sibling-provider coupling and zero floats.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

use forshor_schema::{
    AnfEncodingSpec, AnfUncomputeMode, AssuranceGrade, Refusal, RefusalClass, SubroutineCert,
};

/// Typed Layer-2 evaluation request for `LookupEncodingSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LookupEncodingEvalRequest {
    pub spec: AnfEncodingSpec,
    pub persistent_q: u64,
    pub under_coherent_control: bool,
    pub under_adjoint: bool,
    pub claimed_assurance: AssuranceGrade,
}

/// Typed Layer-2 evaluation report returned by `LookupEncodingSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LookupEncodingEvalOutput {
    pub provider_id: String,
    pub and_nodes: u64,
    pub total_and_pairs: u128,
    pub clean_ancilla_peak: u64,
    pub live_q: u64,
    pub disjoint_q: u64,
    pub coercion_t_overhead: u128,
    pub cert: SubroutineCert,
}

/// Pluggable Layer-2 algebraic trait slot for ANF / QROM lookup encodings.
pub trait LookupEncodingSlot: Send + Sync {
    fn slot_id(&self) -> &'static str;
    fn evaluate_lookup_encoding(
        &self,
        req: &LookupEncodingEvalRequest,
    ) -> Result<LookupEncodingEvalOutput, Refusal>;
}

/// Validate a `LookupEncodingEvalRequest` before dispatch (AND-node accounting rule, uncompute rule, context agreement).
pub fn validate_lookup_encoding_request(req: &LookupEncodingEvalRequest) -> Result<(), Refusal> {
    if req.persistent_q == 0 {
        return Err(Refusal::new(
            "E:anf-param-range",
            RefusalClass::Rejection,
            "LookupEncodingEvalRequest.persistent_q must be >= 1",
        ));
    }
    // uncompute rule: caller coherent-control / adjoint context MUST NOT be silently dropped by spec!
    if req.under_coherent_control && !req.spec.under_coherent_control {
        return Err(Refusal::new(
            "E:measure-under-control",
            RefusalClass::Rejection,
            "uncompute-mode violation: caller under_coherent_control=true contradicts spec.under_coherent_control=false",
        ));
    }
    if req.under_adjoint && !req.spec.under_adjoint {
        return Err(Refusal::new(
            "E:adjoint-of-measurement",
            RefusalClass::Rejection,
            "uncompute-mode violation: caller under_adjoint=true contradicts spec.under_adjoint=false",
        ));
    }
    let _ = req.spec.validate()?;
    let (ceiling, _) = req.spec.honest_ceiling();
    if req.claimed_assurance.rank() > ceiling.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            format!(
                "LookupEncodingEvalRequest claimed_assurance {} exceeds honest ceiling {}",
                req.claimed_assurance.as_str(),
                ceiling.as_str()
            ),
        ));
    }
    Ok(())
}

/// Verify provider output strictly satisfies AND-node accounting rule, uncompute rule, additive liveness, and `SubroutineTy`.
pub fn validate_lookup_encoding_contract(
    req: &LookupEncodingEvalRequest,
    out: &LookupEncodingEvalOutput,
) -> Result<(), Refusal> {
    validate_lookup_encoding_request(req)?;
    if out.and_nodes != req.spec.declared_and_nodes {
        return Err(Refusal::new(
            "E:anf-and-count-mismatch",
            RefusalClass::Rejection,
            format!(
                "AND-node accounting violation: provider and_nodes {} != spec.declared_and_nodes {}",
                out.and_nodes, req.spec.declared_and_nodes
            ),
        ));
    }
    // AND-node accounting rule: strictly additive live_q >= persistent_q + clean_ancilla_peak (NEVER .max()!).
    let min_live = req.persistent_q.checked_add(out.clean_ancilla_peak).ok_or_else(|| {
        Refusal::new(
            "E:anf-param-range",
            RefusalClass::Limit,
            "persistent_q + clean_ancilla_peak overflow",
        )
    })?;
    if out.live_q < min_live || out.live_q > out.disjoint_q {
        return Err(Refusal::new(
            "E:anf-ancilla-underestimate",
            RefusalClass::Rejection,
            format!(
                "AND-node accounting violation: live_q ({}) must satisfy persistent_q + clean_ancilla_peak ({}) <= live_q <= disjoint_q ({})",
                out.live_q, min_live, out.disjoint_q
            ),
        ));
    }
    if req.spec.uncompute_mode == AnfUncomputeMode::CleanReversibleBennett {
        let min_pairs = (out.and_nodes as u128).saturating_mul(2);
        if out.total_and_pairs < min_pairs {
            return Err(Refusal::new(
                "E:anf-and-count-mismatch",
                RefusalClass::Rejection,
                format!(
                    "CleanReversibleBennett requires total_and_pairs ({}) >= 2 * and_nodes ({})",
                    out.total_and_pairs, min_pairs
                ),
            ));
        }
    }
    out.cert.ty.validate()?;
    let (ceiling, _) = req.spec.honest_ceiling();
    if out.cert.ty.cert.grade.rank() > ceiling.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            "provider SubroutineCert grade exceeds honest ceiling",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{
        AncillaDiscipline, AnfDagNode, AnfEquivalenceCert, AnfIoEncoding, AnfMonomial,
        AnfOutputXorMask, AssuranceCert, ContextAlgebra, CostAlgebra, CostBasis, ErrorChannel,
        MetricBasis, MetricBasisVec, PhaseVerifierKind, RegisterEncoding, RegisterPin, RegisterSig,
        SubroutineTy, WirePolarity, ANF_ENCODING_SCHEMA,
    };

    struct MockLookupSlot;

    impl LookupEncodingSlot for MockLookupSlot {
        fn slot_id(&self) -> &'static str {
            "mock_anf_lookup_slot"
        }

        fn evaluate_lookup_encoding(
            &self,
            req: &LookupEncodingEvalRequest,
        ) -> Result<LookupEncodingEvalOutput, Refusal> {
            validate_lookup_encoding_request(req)?;
            let and_nodes = req.spec.declared_and_nodes;
            let total_and_pairs = match req.spec.uncompute_mode {
                AnfUncomputeMode::CleanReversibleBennett => (and_nodes as u128) * 2,
                AnfUncomputeMode::MeasurementPhaseFixup | AnfUncomputeMode::CleanReset => {
                    and_nodes as u128
                }
            };
            let clean_anc = req.spec.declared_clean_ancilla_peak;
            let live_q = req.persistent_q + clean_anc;
            let uses_mx = req.spec.uncompute_mode != AnfUncomputeMode::CleanReversibleBennett;
            let (ceiling, basis) = req.spec.honest_ceiling();
            let grade = if req.claimed_assurance.rank() <= ceiling.rank() {
                req.claimed_assurance
            } else {
                ceiling
            };

            let ty = SubroutineTy {
                domain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "addr".to_string(),
                        encoding: RegisterEncoding::Unsigned {
                            width: req.spec.input_bits as u64,
                        },
                        width: req.spec.input_bits as u64,
                        polarity: WirePolarity::Input,
                    }],
                },
                codomain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "out".to_string(),
                        encoding: RegisterEncoding::Unsigned {
                            width: req.spec.output_bits as u64,
                        },
                        width: req.spec.output_bits as u64,
                        polarity: WirePolarity::Output,
                    }],
                },
                context: ContextAlgebra {
                    supports_coherent_control: !uses_mx,
                    global_phase_exact: true,
                    supports_adjoint: !uses_mx,
                    uses_midcircuit_mx: uses_mx,
                    phase_verifier: if uses_mx {
                        PhaseVerifierKind::F2SymbolicAll2M
                    } else {
                        PhaseVerifierKind::None
                    },
                },
                ancilla: AncillaDiscipline {
                    clean_peak: clean_anc,
                    clean_disjoint: clean_anc,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: if uses_mx { clean_anc } else { 0 },
                    restoration_verified: basis != CostBasis::Model,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs: total_and_pairs,
                    toffoli_ccx: 0,
                    t_single: 0,
                    rotations: 0,
                    t_rot_num: "0".to_string(),
                    t_rot_den: "1".to_string(),
                    clifford_1q: 0,
                    clifford_2q: 4,
                    meas_mx: if uses_mx { clean_anc as u128 } else { 0 },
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
                    grade,
                    ceiling,
                    used_fallback: false,
                    kernel_crate: "mock_anf_kernel".to_string(),
                    binding_sha256: "0".repeat(64),
                },
            };
            ty.validate()?;
            let out = LookupEncodingEvalOutput {
                provider_id: "forshor/mock-anf-lookup@1.0.0".to_string(),
                and_nodes,
                total_and_pairs,
                clean_ancilla_peak: clean_anc,
                live_q,
                disjoint_q: live_q,
                coercion_t_overhead: 0,
                cert: SubroutineCert {
                    schema: crate::SUBROUTINE_CERT_SCHEMA.to_string(),
                    provider_id: "forshor/mock-anf-lookup@1.0.0".to_string(),
                    implementation_rev: "mock_v1".to_string(),
                    variant: "anf_custom".to_string(),
                    ty,
                    plan_sha256: "1".repeat(64),
                    notes: vec![],
                },
            };
            validate_lookup_encoding_contract(req, &out)?;
            Ok(out)
        }
    }

    fn sample_req(ctrl: bool, mode: AnfUncomputeMode) -> LookupEncodingEvalRequest {
        LookupEncodingEvalRequest {
            spec: AnfEncodingSpec {
                schema: ANF_ENCODING_SCHEMA.to_string(),
                encoding_id: "gray_deg2".to_string(),
                input_bits: 4,
                output_bits: 2,
                algebraic_degree: 2,
                input_encoding: AnfIoEncoding::GrayCode,
                output_encoding: AnfIoEncoding::StandardBinary,
                uncompute_mode: mode,
                under_coherent_control: ctrl,
                under_adjoint: false,
                monomial_support: vec![AnfMonomial { mask: 0b0011, degree: 2 }],
                monomial_dag: vec![
                    AnfDagNode::Var { id: 0, bit: 0 },
                    AnfDagNode::Var { id: 1, bit: 1 },
                    AnfDagNode::And { id: 2, lhs: 0, rhs: 1 },
                ],
                output_xor_masks: vec![
                    AnfOutputXorMask {
                        out_bit: 0,
                        const_one: false,
                        node_ids: vec![2],
                    },
                    AnfOutputXorMask {
                        out_bit: 1,
                        const_one: true,
                        node_ids: vec![0, 1],
                    },
                ],
                declared_and_nodes: 1,
                declared_clean_ancilla_peak: 1,
                equivalence_cert: AnfEquivalenceCert::ExhaustiveTruthTable {
                    target_table_sha256: "b".repeat(64),
                },
                claimed_assurance: AssuranceGrade::S5,
            },
            persistent_q: 6,
            under_coherent_control: ctrl,
            under_adjoint: false,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn mock_lookup_slot_positive_and_cl13_cl10_negative_controls() {
        let slot: &dyn LookupEncodingSlot = &MockLookupSlot;
        assert_eq!(slot.slot_id(), "mock_anf_lookup_slot");

        // Positive: Bennett under coherent control
        let ok_req = sample_req(true, AnfUncomputeMode::CleanReversibleBennett);
        let out = slot.evaluate_lookup_encoding(&ok_req).unwrap();
        assert_eq!(out.live_q, 7);
        assert_eq!(out.total_and_pairs, 2);

        // Positive: MeasurementPhaseFixup outside coherent control
        let mx_ok = sample_req(false, AnfUncomputeMode::MeasurementPhaseFixup);
        assert!(slot.evaluate_lookup_encoding(&mx_ok).is_ok());

        // Negative uncompute rule: MeasurementPhaseFixup & CleanReset under coherent control refused
        let mx_bad = sample_req(true, AnfUncomputeMode::MeasurementPhaseFixup);
        assert_eq!(
            slot.evaluate_lookup_encoding(&mx_bad).unwrap_err().code,
            "E:measure-under-control"
        );
        let reset_bad = sample_req(true, AnfUncomputeMode::CleanReset);
        assert_eq!(
            slot.evaluate_lookup_encoding(&reset_bad).unwrap_err().code,
            "E:measure-under-control"
        );

        // Negative AND-node accounting rule: additive live_q violation caught by contract validator
        let mut bad_out = out.clone();
        bad_out.live_q = 6; // violates persistent_q(6) + clean_anc(1) == 7
        assert_eq!(
            validate_lookup_encoding_contract(&ok_req, &bad_out)
                .unwrap_err()
                .code,
            "E:anf-ancilla-underestimate"
        );
    }
}
