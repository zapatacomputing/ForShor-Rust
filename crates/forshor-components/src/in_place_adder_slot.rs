//! Layer-2 Acyclic Trait Slot for Pluggable Shifted In-Place Adders
//! (sliced-add and scratch-negation subset, `InPlaceAdderSlot`).
//!
//! Supplies the shifted in-place adder seam needed symmetrically by `PhaseProduct`
//! (`PP`) and `PhaseTripleProduct` (`PTP`) including joint
//! `BitSliced + scratch_negation` workspace-peak tracking, WITHOUT
//! expanding into the deferred standalone adder-challenge board.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), 100% float-free exact integer
//! arithmetic, zero sibling-provider coupling.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

use forshor_schema::{AssuranceGrade, QuantumOpKind, Refusal, RefusalClass, SubroutineCert};

pub const MIN_IN_PLACE_ADDER_WIDTH: u64 = 1;
pub const MAX_IN_PLACE_ADDER_WIDTH: u64 = 65_536;
pub const MAX_IN_PLACE_ADDER_SHIFT: u64 = 65_536;

/// Shifted in-place adder family for the sliced-add `PP <-> PTP` parity subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ShiftedAdderKind {
    Cuccaro,
    CleanTtk,
    Dkrs,
    BrentKung,
    BitSliced,
    /// Measurement-uncomputed adder (strictly FORBIDDEN under coherent control or adjoint!).
    GidneyMeasurement,
}

impl ShiftedAdderKind {
    pub const fn uses_midcircuit_mx(self) -> bool {
        matches!(self, Self::GidneyMeasurement)
    }
}

/// Typed Layer-2 request for `InPlaceAdderSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InPlaceAdderRequest {
    pub kind: ShiftedAdderKind,
    pub width_bits: u64,
    pub shift_bits: u64,
    pub under_coherent_control: bool,
    pub under_adjoint: bool,
    /// True when paired with `scratch_negation` (joint workspace-peak accounting).
    pub with_scratch_negation: bool,
    pub claimed_assurance: AssuranceGrade,
}

/// Typed Layer-2 output returned by `InPlaceAdderSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InPlaceAdderOutput {
    pub provider_id: String,
    pub kind: ShiftedAdderKind,
    pub op_kind: QuantumOpKind,
    pub toffoli_ccx: u128,
    pub and_pairs: u128,
    pub clean_ancilla_peak: u64,
    /// Joint workspace peak accounting for `with_scratch_negation` (never undercounted).
    pub joint_workspace_peak: u64,
    pub live_q: u64,
    pub disjoint_q: u64,
    pub cert: SubroutineCert,
}

/// Pluggable Layer-2 algebraic trait slot for shifted in-place adders.
pub trait InPlaceAdderSlot: Send + Sync {
    fn slot_id(&self) -> &'static str;
    fn supports_kind(&self, kind: ShiftedAdderKind) -> bool;
    fn evaluate_in_place_adder(
        &self,
        req: &InPlaceAdderRequest,
    ) -> Result<InPlaceAdderOutput, Refusal>;
}

/// Validate an `InPlaceAdderRequest` fail-closed before provider dispatch.
pub fn validate_in_place_adder_request(req: &InPlaceAdderRequest) -> Result<(), Refusal> {
    if !(MIN_IN_PLACE_ADDER_WIDTH..=MAX_IN_PLACE_ADDER_WIDTH).contains(&req.width_bits) {
        return Err(Refusal::new(
            "E:adder-param-range",
            RefusalClass::Limit,
            format!(
                "width_bits {} outside {}..={}",
                req.width_bits, MIN_IN_PLACE_ADDER_WIDTH, MAX_IN_PLACE_ADDER_WIDTH
            ),
        ));
    }
    if req.shift_bits > MAX_IN_PLACE_ADDER_SHIFT {
        return Err(Refusal::new(
            "E:adder-param-range",
            RefusalClass::Limit,
            format!(
                "shift_bits {} exceeds MAX_IN_PLACE_ADDER_SHIFT {}",
                req.shift_bits, MAX_IN_PLACE_ADDER_SHIFT
            ),
        ));
    }
    if req.kind.uses_midcircuit_mx() {
        if req.under_coherent_control {
            return Err(Refusal::new(
                "E:measure-under-control",
                RefusalClass::Rejection,
                "GidneyMeasurement shifted adder cannot execute under coherent control",
            ));
        }
        if req.under_adjoint {
            return Err(Refusal::new(
                "E:adjoint-of-measurement",
                RefusalClass::Rejection,
                "GidneyMeasurement shifted adder cannot execute under unitary adjoint",
            ));
        }
    }
    Ok(())
}

/// Verify provider output against shifted-adder workspace, liveness, and `SubroutineTy` invariants.
pub fn validate_in_place_adder_contract(
    req: &InPlaceAdderRequest,
    out: &InPlaceAdderOutput,
) -> Result<(), Refusal> {
    validate_in_place_adder_request(req)?;
    if out.kind != req.kind {
        return Err(Refusal::new(
            "E:adder-param-range",
            RefusalClass::Rejection,
            "InPlaceAdderOutput.kind disagrees with request",
        ));
    }
    if out.joint_workspace_peak < out.clean_ancilla_peak {
        return Err(Refusal::new(
            "E:cost-qubit-invariant",
            RefusalClass::Limit,
            "joint workspace-peak invariant: joint_workspace_peak must be >= clean_ancilla_peak",
        ));
    }
    if req.with_scratch_negation {
        let neg_floor = req.width_bits.saturating_add(1);
        if out.joint_workspace_peak < neg_floor {
            return Err(Refusal::new(
                "E:cost-qubit-invariant",
                RefusalClass::Limit,
                format!(
                    "joint workspace-peak invariant: with_scratch_negation requires joint_workspace_peak ({}) >= width + 1 ({})",
                    out.joint_workspace_peak, neg_floor
                ),
            ));
        }
    }
    let min_data = req.width_bits.saturating_mul(2);
    if out.live_q < min_data || out.live_q > out.disjoint_q {
        return Err(Refusal::new(
            "E:cost-qubit-invariant",
            RefusalClass::Limit,
            format!(
                "InPlaceAdderOutput requires 2*width ({}) <= live_q ({}) <= disjoint_q ({})",
                min_data, out.live_q, out.disjoint_q
            ),
        ));
    }
    out.cert.ty.validate()?;
    if out.cert.ty.cert.grade.rank() > req.claimed_assurance.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            "InPlaceAdderSlot SubroutineCert grade exceeds requested assurance ceiling",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, ContextAlgebra, CostAlgebra, ErrorChannel,
        MetricBasisVec, PhaseVerifierKind, RegisterEncoding, RegisterPin, RegisterSig,
        SubroutineTy, WirePolarity,
    };

    struct MockShiftedAdderSlot;

    impl InPlaceAdderSlot for MockShiftedAdderSlot {
        fn slot_id(&self) -> &'static str {
            "mock_in_place_adder_slot"
        }

        fn supports_kind(&self, _kind: ShiftedAdderKind) -> bool {
            true
        }

        fn evaluate_in_place_adder(
            &self,
            req: &InPlaceAdderRequest,
        ) -> Result<InPlaceAdderOutput, Refusal> {
            validate_in_place_adder_request(req)?;
            let w = req.width_bits;
            let uses_mx = req.kind.uses_midcircuit_mx();
            let (op_kind, ccx, ands, anc) = match req.kind {
                ShiftedAdderKind::Cuccaro => (
                    QuantumOpKind::CuccaroAdd,
                    (w as u128) * if req.under_coherent_control { 3 } else { 2 },
                    0u128,
                    1u64,
                ),
                ShiftedAdderKind::CleanTtk => (
                    QuantumOpKind::CuccaroAdd,
                    (w as u128) * 2,
                    0u128,
                    0u64,
                ),
                ShiftedAdderKind::Dkrs | ShiftedAdderKind::BrentKung => (
                    QuantumOpKind::CuccaroAdd,
                    (w as u128) * 5,
                    0u128,
                    w,
                ),
                ShiftedAdderKind::BitSliced => (
                    QuantumOpKind::CuccaroAdd,
                    (w as u128) * 2,
                    0u128,
                    w.div_ceil(4),
                ),
                ShiftedAdderKind::GidneyMeasurement => (
                    QuantumOpKind::GidneyAdd,
                    0u128,
                    (w.saturating_sub(1)) as u128,
                    w.saturating_sub(1),
                ),
            };
            let joint_ws = if req.with_scratch_negation {
                anc.max(w + 1)
            } else {
                anc
            };
            let ctrl_q = if req.under_coherent_control { 1 } else { 0 };
            let live_q = 2 * w + ctrl_q + joint_ws;
            let ty = SubroutineTy {
                domain: RegisterSig {
                    pins: vec![
                        RegisterPin {
                            name: "a".to_string(),
                            encoding: RegisterEncoding::Unsigned { width: w },
                            width: w,
                            polarity: WirePolarity::Input,
                        },
                        RegisterPin {
                            name: "b".to_string(),
                            encoding: RegisterEncoding::Unsigned { width: w },
                            width: w,
                            polarity: WirePolarity::InPlace,
                        },
                    ],
                },
                codomain: RegisterSig {
                    pins: vec![
                        RegisterPin {
                            name: "a".to_string(),
                            encoding: RegisterEncoding::Unsigned { width: w },
                            width: w,
                            polarity: WirePolarity::Output,
                        },
                        RegisterPin {
                            name: "b_plus_a".to_string(),
                            encoding: RegisterEncoding::Unsigned { width: w },
                            width: w,
                            polarity: WirePolarity::InPlace,
                        },
                    ],
                },
                context: ContextAlgebra {
                    supports_coherent_control: !uses_mx,
                    global_phase_exact: true,
                    supports_adjoint: !uses_mx,
                    uses_midcircuit_mx: uses_mx,
                    phase_verifier: if uses_mx {
                        PhaseVerifierKind::Gf2Linear
                    } else {
                        PhaseVerifierKind::None
                    },
                },
                ancilla: AncillaDiscipline {
                    clean_peak: joint_ws,
                    clean_disjoint: joint_ws,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: if uses_mx { anc } else { 0 },
                    restoration_verified: true,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs: ands,
                    toffoli_ccx: ccx,
                    t_single: 0,
                    rotations: 0,
                    t_rot_num: "0".to_string(),
                    t_rot_den: "1".to_string(),
                    clifford_1q: 0,
                    clifford_2q: (w as u128) * 4,
                    meas_mx: if uses_mx { anc as u128 } else { 0 },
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
                    kernel_crate: "mock_adder_kernel".to_string(),
                    binding_sha256: "6".repeat(64),
                },
            };
            let out = InPlaceAdderOutput {
                provider_id: "forshor/mock-in-place-adder@1.0.0".to_string(),
                kind: req.kind,
                op_kind,
                toffoli_ccx: ccx,
                and_pairs: ands,
                clean_ancilla_peak: anc,
                joint_workspace_peak: joint_ws,
                live_q,
                disjoint_q: live_q,
                cert: SubroutineCert {
                    schema: crate::SUBROUTINE_CERT_SCHEMA.to_string(),
                    provider_id: "forshor/mock-in-place-adder@1.0.0".to_string(),
                    implementation_rev: "mock_v1".to_string(),
                    variant: "shifted_in_place".to_string(),
                    ty,
                    plan_sha256: "7".repeat(64),
                    notes: vec![],
                },
            };
            validate_in_place_adder_contract(req, &out)?;
            Ok(out)
        }
    }

    #[test]
    fn mock_in_place_adder_slot_positive_g5_and_negative_controls() {
        let slot: &dyn InPlaceAdderSlot = &MockShiftedAdderSlot;
        assert_eq!(slot.slot_id(), "mock_in_place_adder_slot");
        assert!(slot.supports_kind(ShiftedAdderKind::BitSliced));

        // Positive: BitSliced + scratch_negation under coherent control
        let g5_req = InPlaceAdderRequest {
            kind: ShiftedAdderKind::BitSliced,
            width_bits: 128,
            shift_bits: 64,
            under_coherent_control: true,
            under_adjoint: false,
            with_scratch_negation: true,
            claimed_assurance: AssuranceGrade::S5,
        };
        let g5_out = slot.evaluate_in_place_adder(&g5_req).unwrap();
        assert_eq!(g5_out.joint_workspace_peak, 129); // max(32, 128 + 1)

        // Positive: GidneyMeasurement uncontrolled
        let gid_ok = InPlaceAdderRequest {
            kind: ShiftedAdderKind::GidneyMeasurement,
            width_bits: 64,
            shift_bits: 0,
            under_coherent_control: false,
            under_adjoint: false,
            with_scratch_negation: false,
            claimed_assurance: AssuranceGrade::S5,
        };
        assert!(slot.evaluate_in_place_adder(&gid_ok).is_ok());

        // Negative: GidneyMeasurement under coherent control & adjoint refused
        let mut gid_ctrl = gid_ok.clone();
        gid_ctrl.under_coherent_control = true;
        assert_eq!(
            slot.evaluate_in_place_adder(&gid_ctrl).unwrap_err().code,
            "E:measure-under-control"
        );
        let mut gid_adj = gid_ok.clone();
        gid_adj.under_adjoint = true;
        assert_eq!(
            slot.evaluate_in_place_adder(&gid_adj).unwrap_err().code,
            "E:adjoint-of-measurement"
        );

        // Negative: width & shift range checks
        let mut bad_w = g5_req.clone();
        bad_w.width_bits = 65_537;
        assert_eq!(
            slot.evaluate_in_place_adder(&bad_w).unwrap_err().code,
            "E:adder-param-range"
        );
        let mut bad_s = g5_req.clone();
        bad_s.shift_bits = 65_537;
        assert_eq!(
            slot.evaluate_in_place_adder(&bad_s).unwrap_err().code,
            "E:adder-param-range"
        );

        // Negative: undercounted joint_workspace_peak caught by contract validator
        let mut under = g5_out.clone();
        under.joint_workspace_peak = 32;
        assert_eq!(
            validate_in_place_adder_contract(&g5_req, &under)
                .unwrap_err()
                .code,
            "E:cost-qubit-invariant"
        );
    }
}
