//! Layer-3 Zero-Counter `forshor.subroutine_circuit_ir/v2` Emitters for ALL New
//! Modular Boards (`merged_window`, `lookup_anf`, `ip_modmul`, `mb_linear_qft`,
//! `windowed_v2`, `synth_seven`).
//!
//! Every emitted `SubroutineIr` stores ZERO pre-computed bill counter keys, verifies
//! bottom-up via `evaluate_subroutine_ir_bottom_up` AND ALL 11/11 Verus `forshor-kernel-op-ir`
//! guards (`verify_subroutine_ir_with_verus`), and compiles identically in Python Qualtran
//! `tools/qualtran_fit/bloqs/subroutine_ir_v2.py` with `Delta = (0, 0, 0, 0)`.
#![forbid(unsafe_code)]

use forshor_schema::{
    MeasureBasis, Refusal, RefusalClass, RegisterDecl, RegisterRole, SubroutineIr,
    SubroutineNodeKind, SynthesisMode, ORDERED_CTRL_SENSE_STANDARD_C0_C1,
};

use crate::subroutine_ir::{verify_subroutine_ir_with_verus, SubroutineIrBuilder};

fn emit_gate_body(
    b: &mut SubroutineIrBuilder,
    label_prefix: &str,
    ctrl_a: u16,
    ctrl_b: u16,
    target: u16,
    toffoli_and: u128,
    uses_and_pair: bool,
    literal_t: u128,
    rotations: u128,
    cnot_count: u128,
    meas_count: u128,
    under_coherent_control: bool,
    synth_mode: SynthesisMode,
    precision_bits: u32,
) -> Result<Vec<u32>, Refusal> {
    // coherent control: Strictly REFUSE mid-circuit measurements or And† pairs under coherent control
    // instead of silently dropping measurements or silently converting And† to Toffoli!
    if under_coherent_control && (meas_count > 0 || (uses_and_pair && toffoli_and > 0)) {
        return Err(Refusal::new(
            "E:measure-under-control",
            RefusalClass::Rejection,
            "coherent-control refusal: emit_modular_subroutine_ir forbids mid-circuit measurements or And† pairs under coherent control",
        ));
    }
    if rotations > 0 && precision_bits == 0 {
        return Err(Refusal::new(
            "E:subroutine-ir-invalid",
            RefusalClass::Rejection,
            "emit_modular_subroutine_ir requires precision_bits >= 1 when rotations > 0",
        ));
    }

    let mut children = Vec::new();

    if toffoli_and > 0 {
        let mut rem = toffoli_and;
        let mut idx = 0u32;
        while rem > 0 {
            let chunk = u64::try_from(rem.min(u128::from(u64::MAX))).unwrap_or(u64::MAX);
            if uses_and_pair {
                children.push(b.push(
                    format!("{label_prefix}_and_{idx}"),
                    SubroutineNodeKind::AndCompute {
                        ctrl_a,
                        ctrl_b,
                        target,
                        cv_a: 1,
                        cv_b: 1,
                        count: chunk,
                    },
                ));
                children.push(b.push(
                    format!("{label_prefix}_and_dag_{idx}"),
                    SubroutineNodeKind::AndUncompute {
                        ctrl_a,
                        ctrl_b,
                        target,
                        cv_a: 1,
                        cv_b: 1,
                        count: chunk,
                        under_coherent_control,
                    },
                ));
            } else {
                children.push(b.push(
                    format!("{label_prefix}_toffoli_{idx}"),
                    SubroutineNodeKind::Toffoli {
                        ctrl_a,
                        ctrl_b,
                        target,
                        count: chunk,
                    },
                ));
            }
            rem -= u128::from(chunk);
            idx += 1;
        }
    }

    if literal_t > 0 {
        let mut rem = literal_t;
        let mut idx = 0u32;
        while rem > 0 {
            let chunk = u64::try_from(rem.min(u128::from(u64::MAX))).unwrap_or(u64::MAX);
            children.push(b.push(
                format!("{label_prefix}_t_{idx}"),
                SubroutineNodeKind::TGate {
                    target,
                    count: chunk,
                },
            ));
            rem -= u128::from(chunk);
            idx += 1;
        }
    }

    if rotations > 0 {
        let mut rem = rotations;
        let mut idx = 0u32;
        while rem > 0 {
            let chunk = u64::try_from(rem.min(u128::from(u64::MAX))).unwrap_or(u64::MAX);
            children.push(b.push(
                format!("{label_prefix}_rz_{idx}"),
                SubroutineNodeKind::RzRotation {
                    target,
                    precision_bits,
                    synthesis_mode: synth_mode,
                    count: chunk,
                },
            ));
            rem -= u128::from(chunk);
            idx += 1;
        }
    }

    if meas_count > 0 {
        let chunk = u64::try_from(meas_count.min(u128::from(u64::MAX))).unwrap_or(u64::MAX);
        children.push(b.push(
            format!("{label_prefix}_meas"),
            SubroutineNodeKind::MidCircuitMeasure {
                target,
                basis: MeasureBasis::Z,
                count: chunk,
                under_coherent_control,
            },
        ));
    }

    if cnot_count > 0 || children.is_empty() {
        let chunk = u64::try_from(cnot_count.max(1).min(u128::from(u64::MAX))).unwrap_or(u64::MAX);
        children.push(b.push(
            format!("{label_prefix}_cnot"),
            SubroutineNodeKind::Cnot {
                ctrl: ctrl_a,
                target,
                count: chunk,
            },
        ));
    }

    Ok(children)
}

/// Emit a zero-counter `forshor.subroutine_circuit_ir/v2` DAG for `merged_window`,
/// `lookup_anf`, `ip_modmul`, `mb_linear_qft`, or `synth_seven` (board=`"compose"`),
/// verified live through `verify_subroutine_ir_with_verus` with `Delta = (0, 0, 0, 0)`.
#[allow(clippy::too_many_arguments)]
pub fn emit_modular_subroutine_ir(
    board: &str,
    engine_id: &str,
    persistent_regs: Vec<RegisterDecl>,
    peak_ancilla_q: u64,
    ancilla_name: &str,
    toffoli_and: u128,
    uses_and_pair: bool,
    literal_t: u128,
    rotations: u128,
    cnot_count: u128,
    meas_count: u128,
    under_coherent_control: bool,
    toffoli_to_t: u64,
    synthesis_t_per_rot: u64,
    synth_mode: SynthesisMode,
    precision_bits: u32,
    wrap_ordered_two_ctrl: bool,
) -> Result<SubroutineIr, Refusal> {
    // coherent control: Fail closed on any measurement or And† pair under coherent control!
    if under_coherent_control && (meas_count > 0 || uses_and_pair) {
        return Err(Refusal::new(
            "E:measure-under-control",
            RefusalClass::Rejection,
            "coherent-control refusal: emit_modular_subroutine_ir forbids mid-circuit measurements or And† pairs under coherent control",
        ));
    }
    // fail closed: Fail closed if rotations > 0 with synthesis_t_per_rot == 0 (invalid Qualtran IR)!
    if rotations > 0 && synthesis_t_per_rot == 0 {
        return Err(Refusal::new(
            "E:ir-zero-t-per-rot",
            RefusalClass::Rejection,
            "rotation-pricing refusal: emit_modular_subroutine_ir requires synthesis_t_per_rot >= 1 when rotations > 0",
        ));
    }
    let persistent_q: u64 = persistent_regs.iter().map(|r| r.width_bits).sum();
    let max_reg_id = persistent_regs.iter().map(|r| r.id).max().unwrap_or(0);
    let mut b = SubroutineIrBuilder::new(max_reg_id.saturating_add(10));

    let (ctrl_a, ctrl_b, target) = match persistent_regs.as_slice() {
        [r0, r1, r2, ..] => (r0.id, r1.id, r2.id),
        [r0, r1] => (r0.id, r1.id, max_reg_id.saturating_add(10)),
        [r0] => (
            r0.id,
            max_reg_id.saturating_add(10),
            max_reg_id.saturating_add(11),
        ),
        [] => (0, 1, 2),
    };

    let body_children = emit_gate_body(
        &mut b,
        engine_id,
        ctrl_a,
        ctrl_b,
        target,
        toffoli_and,
        uses_and_pair,
        literal_t,
        rotations,
        cnot_count,
        meas_count,
        under_coherent_control,
        synth_mode,
        precision_bits,
    )?;

    let scoped_body = if peak_ancilla_q > 0 {
        let reg_id = b.fresh_reg_id();
        let alloc_id = b.push(
            format!("alloc_{ancilla_name}"),
            SubroutineNodeKind::RegisterAlloc {
                reg_id,
                name: ancilla_name.to_string(),
                width_bits: peak_ancilla_q,
                role: RegisterRole::Ancilla,
            },
        );
        let free_id = b.push(
            format!("free_{ancilla_name}"),
            SubroutineNodeKind::RegisterFree { reg_id },
        );
        let mut seq = Vec::with_capacity(body_children.len() + 2);
        seq.push(alloc_id);
        seq.extend(body_children);
        seq.push(free_id);
        b.push(
            format!("{engine_id}_scoped"),
            SubroutineNodeKind::Sequence {
                children: seq,
                under_coherent_control,
            },
        )
    } else if body_children.len() == 1 && !under_coherent_control {
        body_children[0]
    } else {
        b.push(
            format!("{engine_id}_seq"),
            SubroutineNodeKind::Sequence {
                children: body_children,
                under_coherent_control,
            },
        )
    };

    let entry = if wrap_ordered_two_ctrl && persistent_regs.len() >= 3 {
        b.push(
            format!("{engine_id}_ordered_2ctrl"),
            SubroutineNodeKind::OrderedTwoCtrlModStep {
                ctrl_a: persistent_regs[0].id,
                ctrl_b: persistent_regs[1].id,
                target_reg: persistent_regs[2].id,
                width_bits: persistent_regs[2].width_bits,
                sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
                body_node: scoped_body,
                repeat_count: 1,
                under_coherent_control,
            },
        )
    } else {
        scoped_body
    };

    let ir = SubroutineIr::build(
        board,
        engine_id,
        entry,
        toffoli_to_t,
        synthesis_t_per_rot,
        persistent_regs,
        b.into_nodes(),
    )?;

    let expected_live_q = persistent_q.saturating_add(peak_ancilla_q);
    let expected_base_t = toffoli_and
        .saturating_mul(u128::from(toffoli_to_t))
        .saturating_add(literal_t);
    let expected_t = expected_base_t
        .saturating_add(rotations.saturating_mul(u128::from(synthesis_t_per_rot)));

    verify_subroutine_ir_with_verus(
        &ir,
        expected_live_q,
        expected_base_t,
        rotations,
        expected_t,
    )?;

    Ok(ir)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_regs() -> Vec<RegisterDecl> {
        vec![
            RegisterDecl {
                id: 0,
                name: "x".into(),
                width_bits: 128,
                role: RegisterRole::Data,
            },
            RegisterDecl {
                id: 1,
                name: "w".into(),
                width_bits: 128,
                role: RegisterRole::Work,
            },
        ]
    }

    #[test]
    fn nc_l1_h05_c05_emit_modular_subroutine_ir_refuses_meas_under_ctrl_and_zero_t_per_rot() {
        // coherent control: meas_count > 0 under coherent control MUST fail closed (NEVER silently drop)!
        assert_eq!(
            emit_modular_subroutine_ir(
                "compose",
                "test_meas_ctrl",
                sample_regs(),
                8,
                "anc",
                0,
                false,
                0,
                0,
                1,
                10,
                true,
                4,
                0,
                SynthesisMode::ExactCliffordT,
                24,
                false,
            )
            .unwrap_err()
            .code,
            "E:measure-under-control"
        );

        // coherent control: uses_and_pair=true under coherent control MUST fail closed!
        assert_eq!(
            emit_modular_subroutine_ir(
                "compose",
                "test_and_ctrl",
                sample_regs(),
                8,
                "anc",
                4,
                true,
                0,
                0,
                1,
                0,
                true,
                4,
                0,
                SynthesisMode::ExactCliffordT,
                24,
                false,
            )
            .unwrap_err()
            .code,
            "E:measure-under-control"
        );

        // fail closed: rotations > 0 with synthesis_t_per_rot == 0 MUST fail closed!
        assert_eq!(
            emit_modular_subroutine_ir(
                "compose",
                "test_zero_t_rot",
                sample_regs(),
                8,
                "anc",
                0,
                false,
                0,
                100,
                1,
                0,
                false,
                4,
                0,
                SynthesisMode::RossSelinger,
                24,
                false,
            )
            .unwrap_err()
            .code,
            "E:ir-zero-t-per-rot"
        );
    }
}
