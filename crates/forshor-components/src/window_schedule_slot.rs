//! Layer-2 Acyclic Trait Slot for Merged Windowing Schedules (trait
//! `WindowScheduleSlot`).
//!
//! Enforces control-propagation rule (explicit coherent-control propagation; zero silent `false`
//! downgrade) and target-register rule (source-target non-aliasing, zero silent register-ID
//! clamping, live `req_clean_before` / clean-exit enforcement) with optional
//! composition against `&dyn LookupEncodingSlot` and zero sibling-provider coupling.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

use forshor_schema::{
    AssuranceGrade, MergedWindowScheduleSpec, RedefinitionCostMode, Refusal, RefusalClass,
    SubroutineCert,
};

use crate::lookup_encoding_slot::LookupEncodingSlot;

/// Typed Layer-2 evaluation request for `WindowScheduleSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WindowScheduleEvalRequest {
    pub schedule: MergedWindowScheduleSpec,
    pub under_coherent_control: bool,
    pub under_adjoint: bool,
    pub claimed_assurance: AssuranceGrade,
}

/// Typed Layer-2 evaluation report returned by `WindowScheduleSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WindowScheduleEvalOutput {
    pub provider_id: String,
    pub step_count: u64,
    pub peak_live_q: u64,
    pub disjoint_q: u64,
    pub total_redef_and_pairs: u128,
    pub total_redef_rotations: u128,
    pub all_targets_clean_on_exit: bool,
    pub cert: SubroutineCert,
}

/// Pluggable Layer-2 algebraic trait slot for merged-window schedules.
pub trait WindowScheduleSlot: Send + Sync {
    fn slot_id(&self) -> &'static str;
    fn evaluate_window_schedule(
        &self,
        req: &WindowScheduleEvalRequest,
        lookup_slot: Option<&dyn LookupEncodingSlot>,
    ) -> Result<WindowScheduleEvalOutput, Refusal>;
}

/// Validate a `WindowScheduleEvalRequest` before provider dispatch (control-propagation rule, target-register rule).
pub fn validate_window_schedule_request(
    req: &WindowScheduleEvalRequest,
    has_lookup_slot: bool,
) -> Result<(), Refusal> {
    // control-propagation rule: enclosing coherent control or adjoint MUST NOT be downgraded inside schedule!
    if req.under_coherent_control && !req.schedule.under_coherent_control {
        return Err(Refusal::new(
            "E:measure-under-control",
            RefusalClass::Rejection,
            "coherent-control propagation violation: caller under_coherent_control=true contradicts schedule.under_coherent_control=false",
        ));
    }
    if req.under_adjoint && !req.schedule.under_adjoint {
        return Err(Refusal::new(
            "E:adjoint-of-measurement",
            RefusalClass::Rejection,
            "coherent-control propagation violation: caller under_adjoint=true contradicts schedule.under_adjoint=false",
        ));
    }
    let _ = req.schedule.validate()?;
    let needs_anf = req
        .schedule
        .steps
        .iter()
        .any(|s| s.redefinition_cost_mode == RedefinitionCostMode::AnfRedef);
    if needs_anf && !has_lookup_slot {
        return Err(Refusal::new(
            "E:provider-unknown",
            RefusalClass::Unsupported,
            "merged-window step uses anf_redef but no LookupEncodingSlot was supplied",
        ));
    }
    if req.claimed_assurance.rank() > req.schedule.claimed_assurance.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            "WindowScheduleEvalRequest claimed_assurance exceeds schedule.claimed_assurance",
        ));
    }
    Ok(())
}

/// Verify provider output strictly satisfies control-propagation rule, target-register rule, qubit invariants, and `SubroutineTy`.
pub fn validate_window_schedule_contract(
    req: &WindowScheduleEvalRequest,
    out: &WindowScheduleEvalOutput,
    has_lookup_slot: bool,
) -> Result<(), Refusal> {
    validate_window_schedule_request(req, has_lookup_slot)?;
    if out.step_count != req.schedule.steps.len() as u64 {
        return Err(Refusal::new(
            "E:merged-window-limit",
            RefusalClass::Rejection,
            format!(
                "provider step_count {} != schedule.steps.len() {}",
                out.step_count,
                req.schedule.steps.len()
            ),
        ));
    }
    if out.peak_live_q == 0 || out.peak_live_q > out.disjoint_q {
        return Err(Refusal::new(
            "E:cost-qubit-invariant",
            RefusalClass::Limit,
            format!(
                "WindowScheduleEvalOutput requires 1 <= peak_live_q ({}) <= disjoint_q ({})",
                out.peak_live_q, out.disjoint_q
            ),
        ));
    }
    if (req.under_coherent_control || req.under_adjoint) && !out.all_targets_clean_on_exit {
        return Err(Refusal::new(
            "E:dirty-garbage-leak",
            RefusalClass::Rejection,
            "target-cleanliness violation: coherent or adjoint WindowScheduleSlot output left dirty target(s)",
        ));
    }
    out.cert.ty.validate()?;
    if out.cert.ty.cert.grade.rank() > req.claimed_assurance.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            "WindowScheduleSlot cert grade exceeds requested assurance ceiling",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, ContextAlgebra, CostAlgebra, CostBasis, ErrorChannel,
        MergedBitSlice, MergedWindowOutputEncoding, MergedWindowStep, MetricBasisVec,
        PhaseVerifierKind, RegisterEncoding, RegisterPin, RegisterSig, SubroutineTy, WirePolarity,
        MERGED_WINDOW_SCHEMA,
    };

    struct MockWindowScheduleSlot;

    impl WindowScheduleSlot for MockWindowScheduleSlot {
        fn slot_id(&self) -> &'static str {
            "mock_window_schedule_slot"
        }

        fn evaluate_window_schedule(
            &self,
            req: &WindowScheduleEvalRequest,
            lookup_slot: Option<&dyn LookupEncodingSlot>,
        ) -> Result<WindowScheduleEvalOutput, Refusal> {
            validate_window_schedule_request(req, lookup_slot.is_some())?;
            let mut total_ands: u128 = 0;
            let mut max_out_w: u64 = 0;
            let mut uses_mx = false;
            for step in &req.schedule.steps {
                if step.table_width_out > max_out_w {
                    max_out_w = step.table_width_out;
                }
                let entries = 1u128 << (step.table_width_in as u32);
                match step.redefinition_cost_mode {
                    RedefinitionCostMode::CoherentQromRedef => {
                        total_ands = total_ands.saturating_add(entries.saturating_sub(1));
                    }
                    RedefinitionCostMode::MeasuredUnlookupPhaseFixup => {
                        uses_mx = true;
                        total_ands = total_ands.saturating_add(entries / 2);
                    }
                    RedefinitionCostMode::AnfRedef => {
                        total_ands = total_ands.saturating_add(step.table_width_in as u128);
                    }
                }
            }
            let live_q = req.schedule.total_exponent_bits
                + req.schedule.total_operand_bits
                + max_out_w;
            let ty = SubroutineTy {
                domain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "exp_op".to_string(),
                        encoding: RegisterEncoding::Unsigned {
                            width: req.schedule.total_exponent_bits,
                        },
                        width: req.schedule.total_exponent_bits,
                        polarity: WirePolarity::Input,
                    }],
                },
                codomain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "acc".to_string(),
                        encoding: RegisterEncoding::TrimmedUnsigned {
                            ell: max_out_w,
                            width: max_out_w,
                        },
                        width: max_out_w,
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
                    clean_peak: max_out_w,
                    clean_disjoint: max_out_w,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: if uses_mx { max_out_w } else { 0 },
                    restoration_verified: true,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs: total_ands,
                    toffoli_ccx: 0,
                    t_single: 0,
                    rotations: 0,
                    t_rot_num: "0".to_string(),
                    t_rot_den: "1".to_string(),
                    clifford_1q: 0,
                    clifford_2q: 16,
                    meas_mx: if uses_mx { req.schedule.steps.len() as u128 } else { 0 },
                    live_q,
                    disjoint_q: live_q,
                    forward_extent_q: live_q,
                    c_post: "UNPRICED".to_string(),
                    bases: MetricBasisVec::exact_all_cpost_unpriced(),
                },
                cert: AssuranceCert {
                    grade: req.claimed_assurance,
                    ceiling: AssuranceGrade::S5,
                    used_fallback: false,
                    kernel_crate: "mock_merged_window_kernel".to_string(),
                    binding_sha256: "2".repeat(64),
                },
            };
            ty.validate()?;
            let out = WindowScheduleEvalOutput {
                provider_id: "forshor/mock-merged-window@1.0.0".to_string(),
                step_count: req.schedule.steps.len() as u64,
                peak_live_q: live_q,
                disjoint_q: live_q,
                total_redef_and_pairs: total_ands,
                total_redef_rotations: 0,
                all_targets_clean_on_exit: true,
                cert: SubroutineCert {
                    schema: crate::SUBROUTINE_CERT_SCHEMA.to_string(),
                    provider_id: "forshor/mock-merged-window@1.0.0".to_string(),
                    implementation_rev: "mock_v1".to_string(),
                    variant: "merged_window".to_string(),
                    ty,
                    plan_sha256: "3".repeat(64),
                    notes: vec![format!("basis={:?}", CostBasis::Exact)],
                },
            };
            validate_window_schedule_contract(req, &out, lookup_slot.is_some())?;
            Ok(out)
        }
    }

    fn valid_req() -> WindowScheduleEvalRequest {
        WindowScheduleEvalRequest {
            schedule: MergedWindowScheduleSpec {
                schema: MERGED_WINDOW_SCHEMA.to_string(),
                total_exponent_bits: 256,
                total_operand_bits: 128,
                base_count: 1,
                max_register_id: 8,
                under_coherent_control: true,
                under_adjoint: false,
                correlated_windows: true,
                claimed_assurance: AssuranceGrade::S5,
                steps: vec![MergedWindowStep {
                    step_id: 0,
                    target_register_id: 3,
                    slices: vec![
                        MergedBitSlice {
                            register_id: 1,
                            bit_lo: 0,
                            bit_hi: 4,
                        },
                        MergedBitSlice {
                            register_id: 2,
                            bit_lo: 0,
                            bit_hi: 4,
                        },
                    ],
                    table_width_in: 8,
                    table_width_out: 128,
                    req_clean_before: true,
                    leaves_clean_after: true,
                    under_coherent_control: true,
                    redefinition_cost_mode: RedefinitionCostMode::CoherentQromRedef,
                    output_encoding: MergedWindowOutputEncoding::TrimmedUnsigned,
                    anf_encoding_id: None,
                }],
            },
            under_coherent_control: true,
            under_adjoint: false,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn mock_window_schedule_slot_positive_and_negative_controls() {
        let slot: &dyn WindowScheduleSlot = &MockWindowScheduleSlot;
        assert_eq!(slot.slot_id(), "mock_window_schedule_slot");

        let req = valid_req();
        let out = slot.evaluate_window_schedule(&req, None).unwrap();
        assert_eq!(out.step_count, 1);
        assert_eq!(out.total_redef_and_pairs, 255);
        assert!(out.all_targets_clean_on_exit);

        // Negative control-propagation rule: caller coherent control mismatched with schedule
        let mut bad_ctrl = valid_req();
        bad_ctrl.schedule.under_coherent_control = false;
        assert_eq!(
            slot.evaluate_window_schedule(&bad_ctrl, None)
                .unwrap_err()
                .code,
            "E:measure-under-control"
        );

        // Negative: AnfRedef without LookupEncodingSlot refused fail-closed
        let mut missing_lookup = valid_req();
        missing_lookup.schedule.steps[0].redefinition_cost_mode = RedefinitionCostMode::AnfRedef;
        missing_lookup.schedule.steps[0].anf_encoding_id = Some("gray_deg2".to_string());
        assert_eq!(
            slot.evaluate_window_schedule(&missing_lookup, None)
                .unwrap_err()
                .code,
            "E:provider-unknown"
        );

        // Negative target-register rule: source-target alias caught before execution
        let mut aliased = valid_req();
        aliased.schedule.steps[0].slices[0].register_id = 3;
        assert_eq!(
            slot.evaluate_window_schedule(&aliased, None)
                .unwrap_err()
                .code,
            "E:merged-window-register-alias"
        );
    }
}
