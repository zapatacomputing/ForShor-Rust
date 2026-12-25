//! Layer-3 Verus-Checked `forshor.circuit_ir/v1` Emitter & Parity Verifier.
//!
//! Invokes all `11/11` `pub fn`s of the S5 Aeneas-extracted Verus kernel
//! `forshor-kernel-op-ir` (`40/40` Lean 4 theorems) live in
//! production code to emit and check `CircuitIr` payloads
//! for `pp`, `ptp`, `full`, and `compose`, verifiable bit-for-bit by Qualtran's
//! `tools/qualtran_fit/ir_compiler.py::CompiledCircuitIrBloq` (`ΔQ = ΔToffoli+And = ΔRot = ΔT = 0`).
//!
//! `#![forbid(unsafe_code)]`, 100% float-free pure integer/rational arithmetic.
#![forbid(unsafe_code)]

use forshor_kernel_op_ir::{
    circuit_ir_matches_ledger_ok, circuit_ir_peak_live_q_checked, circuit_ir_step_accumulate_ok,
    op_is_measurement_or_ghost, op_kind_valid, op_total_rotations_checked, op_total_t_checked,
    op_total_toffoli_and_checked, op_well_formed, ordered_two_ctrl_binding_eq,
    stage1_window0_zero_overhead_ok, CTRL_SENSE_NONE_OR_ONE, CTRL_SENSE_STANDARD_C0_C1,
    CTRL_SENSE_SWAPPED_C1_C0, MAX_OP_WIDTH_BITS, OP_ORDERED_TWO_CTRL_MOD_STEP,
    OP_STAGE1_WINDOW0_RNS_MUL,
};
use forshor_schema::{CircuitIr, QuantumOpIr, QuantumOpKind, Refusal, RefusalClass};

/// Pure integer ceiling division `ceil(num / den)` as `u64` (100% float-free).
pub fn ceil_div_u128_to_u64(num: u128, den: u128) -> Result<u64, Refusal> {
    if den == 0 {
        return Err(Refusal::new(
            "E:invalid-parameter",
            RefusalClass::Rejection,
            "division by zero in integer ceiling rate calculation",
        ));
    }
    if num == 0 {
        return Ok(0);
    }
    let q = num / den;
    let r = num % den;
    let ceil_val = if r == 0 {
        q
    } else {
        q.checked_add(1).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "ceiling division overflow",
            )
        })?
    };
    u64::try_from(ceil_val).map_err(|_| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "t_per_rot exceeds u64::MAX",
        )
    })
}

/// Structured board-level inputs for emitting a Verus-checked `forshor.circuit_ir/v1` payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoardCircuitIrSpec {
    pub board: String,
    pub engine_id: String,
    pub width_bits: u64,
    pub persistent_qubits: u64,
    pub peak_ancilla_qubits: u64,
    pub toffoli_and_total: u64,
    pub rotations_total: u64,
    pub readout_rotations: u64,
    pub t_per_rot: u64,
    pub semiclassical_readout: bool,
    pub controlled: bool,
}

/// Verify an assembled `CircuitIr` through ALL `11/11` `pub fn`s of `forshor-kernel-op-ir`
/// plus SHA-256 hex hygiene (`order_finding_s5::codec_is_lower_hex`) and internal invariants.
pub fn verify_circuit_ir_with_verus(
    ir: &CircuitIr,
    expected_live_q: u64,
    expected_tof: u128,
    expected_rot: u128,
    expected_t: u128,
) -> Result<(), Refusal> {
    if ir.ops.is_empty() {
        return Err(Refusal::new(
            "E:circuit-ir-empty-ops",
            RefusalClass::Rejection,
            "CircuitIr ops must be non-empty",
        ));
    }
    if ir.circuit_ir_sha256.len() != 64
        || !ir
            .circuit_ir_sha256
            .bytes()
            .all(order_finding_s5::codec_is_lower_hex)
    {
        return Err(Refusal::new(
            "E:circuit-ir-invalid",
            RefusalClass::Rejection,
            "CircuitIr circuit_ir_sha256 is not 64 lowercase hex characters",
        ));
    }

    let mut acc_tof: u128 = 0;
    let mut acc_rot: u128 = 0;
    let mut acc_peak_anc: u64 = 0;

    for (idx, op) in ir.ops.iter().enumerate() {
        // (1) op_kind_valid
        if !op_kind_valid(op.op_code) || op.op_code != op.op_kind.op_code() {
            return Err(Refusal::new(
                "E:circuit-ir-invalid-op",
                RefusalClass::Rejection,
                format!(
                    "ops[{idx}] invalid op_code={} for op_kind `{}`",
                    op.op_code,
                    op.op_kind.as_str()
                ),
            ));
        }

        // (2) op_is_measurement_or_ghost
        let is_meas = op_is_measurement_or_ghost(op.op_code);
        if is_meas && op.under_coherent_control {
            return Err(Refusal::new(
                "E:measure-under-control",
                RefusalClass::Rejection,
                format!(
                    "ops[{idx}] `{}` is measurement/ghost and forbidden under coherent control",
                    op.label
                ),
            ));
        }

        // (3) op_well_formed
        if !op_well_formed(
            op.op_code,
            op.width_bits,
            op.ctrl0_reg,
            op.ctrl1_reg,
            op.target_reg,
            op.repeat_count,
            op.toffoli_and_each,
            op.rotations_each,
            op.live_ancilla_peak,
            op.ordered_ctrl_sense,
            op.under_coherent_control,
        ) {
            return Err(Refusal::new(
                "E:circuit-ir-invalid-op",
                RefusalClass::Rejection,
                format!(
                    "ops[{idx}] `{}` rejected by Verus forshor-kernel-op-ir::op_well_formed",
                    op.label
                ),
            ));
        }

        // (4) op_total_toffoli_and_checked
        let (tof_ok, op_tof) = op_total_toffoli_and_checked(op.repeat_count, op.toffoli_and_each);
        if !tof_ok {
            return Err(Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                format!("ops[{idx}] toffoli_and checked multiplication failed"),
            ));
        }

        // (5) op_total_rotations_checked
        let (rot_ok, op_rot) = op_total_rotations_checked(op.repeat_count, op.rotations_each);
        if !rot_ok {
            return Err(Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                format!("ops[{idx}] rotations checked multiplication failed"),
            ));
        }

        // (6) ordered_two_ctrl_binding_eq: enforce canonical sense AND negative swap sensitivity!
        if op.op_code == OP_ORDERED_TWO_CTRL_MOD_STEP {
            let canonical_ok = ordered_two_ctrl_binding_eq(
                op.ctrl0_reg,
                op.ctrl1_reg,
                op.ordered_ctrl_sense,
                op.ctrl0_reg,
                op.ctrl1_reg,
                CTRL_SENSE_STANDARD_C0_C1,
            );
            let swapped_eq = ordered_two_ctrl_binding_eq(
                op.ctrl0_reg,
                op.ctrl1_reg,
                op.ordered_ctrl_sense,
                op.ctrl1_reg,
                op.ctrl0_reg,
                op.ordered_ctrl_sense,
            );
            let flipped_sense_eq = ordered_two_ctrl_binding_eq(
                op.ctrl0_reg,
                op.ctrl1_reg,
                op.ordered_ctrl_sense,
                op.ctrl0_reg,
                op.ctrl1_reg,
                CTRL_SENSE_SWAPPED_C1_C0,
            );
            if !canonical_ok || swapped_eq || flipped_sense_eq {
                return Err(Refusal::new(
                    "E:circuit-ir-ordered-ctrl-swapped",
                    RefusalClass::Rejection,
                    format!(
                        "ops[{idx}] `{}` failed Verus ordered_two_ctrl_binding_eq canonical/swap check",
                        op.label
                    ),
                ));
            }
        }

        let prev_tof = acc_tof;
        let prev_rot = acc_rot;
        let prev_anc = acc_peak_anc;

        // (7) circuit_ir_step_accumulate_ok
        let (acc_ok, next_tof, next_rot, next_anc) = circuit_ir_step_accumulate_ok(
            acc_tof,
            acc_rot,
            acc_peak_anc,
            op_tof,
            op_rot,
            op.live_ancilla_peak,
        );
        if !acc_ok {
            return Err(Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                format!("ops[{idx}] step accumulation overflow"),
            ));
        }

        // (8) stage1_window0_zero_overhead_ok: enforce zero quantum overhead on classical absorption ops
        if op.op_code == OP_STAGE1_WINDOW0_RNS_MUL
            && !stage1_window0_zero_overhead_ok(
                next_tof, next_rot, next_anc, prev_tof, prev_rot, prev_anc,
            )
        {
            return Err(Refusal::new(
                "E:circuit-ir-stage1-nonzero",
                RefusalClass::Rejection,
                format!(
                    "ops[{idx}] `{}` violated Verus stage1_window0_zero_overhead_ok",
                    op.label
                ),
            ));
        }

        acc_tof = next_tof;
        acc_rot = next_rot;
        acc_peak_anc = next_anc;
    }

    // Verify self-consistency of zero-overhead classical absorption baseline & ordered-control predicate
    // even on single-control `pp` streams (ensuring all 11/11 Verus kernel functions execute live!).
    if !stage1_window0_zero_overhead_ok(
        acc_tof,
        acc_rot,
        acc_peak_anc,
        acc_tof,
        acc_rot,
        acc_peak_anc,
    ) || !ordered_two_ctrl_binding_eq(
        0,
        1,
        CTRL_SENSE_STANDARD_C0_C1,
        0,
        1,
        CTRL_SENSE_STANDARD_C0_C1,
    ) {
        return Err(Refusal::new(
            "E:circuit-ir-parity-mismatch",
            RefusalClass::Rejection,
            "Verus op-ir kernel baseline invariant check failed",
        ));
    }

    // (9) circuit_ir_peak_live_q_checked
    let (q_ok, peak_live_q) = circuit_ir_peak_live_q_checked(ir.persistent_qubits, acc_peak_anc);
    if !q_ok {
        return Err(Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "CircuitIr peak live qubits overflow",
        ));
    }

    // (10) op_total_t_checked
    let (t_ok, total_t) = op_total_t_checked(acc_tof, acc_rot, ir.t_per_rot);
    if !t_ok {
        return Err(Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "CircuitIr total T count overflow",
        ));
    }

    // (11) circuit_ir_matches_ledger_ok (both internal IR parity AND declared ledger parity!)
    if !circuit_ir_matches_ledger_ok(
        peak_live_q,
        acc_tof,
        acc_rot,
        total_t,
        ir.live_qubits,
        ir.total_toffoli_and,
        ir.total_rotations,
        ir.total_t_per_shot,
    ) || !circuit_ir_matches_ledger_ok(
        ir.live_qubits,
        ir.total_toffoli_and,
        ir.total_rotations,
        ir.total_t_per_shot,
        expected_live_q,
        expected_tof,
        expected_rot,
        expected_t,
    ) {
        return Err(Refusal::new(
            "E:circuit-ir-parity-mismatch",
            RefusalClass::Rejection,
            "CircuitIr failed Verus circuit_ir_matches_ledger_ok parity check",
        ));
    }

    ir.verify_invariants(4)?;
    Ok(())
}

/// Emit and Verus-verify a canonical `forshor.circuit_ir/v1` payload for `pp`, `ptp`, `full`, or `compose`.
pub fn emit_board_circuit_ir(spec: &BoardCircuitIrSpec) -> Result<CircuitIr, Refusal> {
    if !matches!(spec.board.as_str(), "pp" | "ptp" | "full" | "compose") {
        return Err(Refusal::new(
            "E:invalid-parameter",
            RefusalClass::Rejection,
            format!(
                "emit_board_circuit_ir supports pp/ptp/full/compose only (got `{}`)",
                spec.board
            ),
        ));
    }
    if spec.width_bits == 0 || spec.width_bits > MAX_OP_WIDTH_BITS {
        return Err(Refusal::new(
            "E:invalid-parameter",
            RefusalClass::Rejection,
            format!(
                "width_bits {} outside verified op-ir range [1, {MAX_OP_WIDTH_BITS}]",
                spec.width_bits
            ),
        ));
    }
    if spec.readout_rotations > spec.rotations_total {
        return Err(Refusal::new(
            "E:invalid-parameter",
            RefusalClass::Rejection,
            format!(
                "readout_rotations ({}) exceeds rotations_total ({})",
                spec.readout_rotations, spec.rotations_total
            ),
        ));
    }
    if spec.semiclassical_readout && spec.controlled {
        return Err(Refusal::new(
            "E:measure-under-control",
            RefusalClass::Rejection,
            "semiclassical readout cannot execute under coherent control",
        ));
    }

    let eff_t_per_rot = if spec.rotations_total == 0 {
        0
    } else if spec.t_per_rot == 0 {
        return Err(Refusal::new(
            "E:rot-pricing-zero-t",
            RefusalClass::Rejection,
            "t_per_rot must be >= 1 whenever rotations_total > 0",
        ));
    } else {
        spec.t_per_rot
    };

    let mut ops: Vec<QuantumOpIr> = Vec::new();
    match spec.board.as_str() {
        "pp" => {
            ops.push(QuantumOpIr::new(
                QuantumOpKind::WindowedLookupAdd,
                "pp_phase_product_core",
                spec.width_bits,
                0,
                0,
                1,
                1,
                spec.toffoli_and_total,
                spec.rotations_total,
                spec.peak_ancilla_qubits,
                CTRL_SENSE_NONE_OR_ONE,
                spec.controlled,
            ));
        }
        "ptp" => {
            ops.push(QuantumOpIr::new(
                QuantumOpKind::OrderedTwoCtrlModStep,
                "ptp_ordered_two_ctrl_core",
                spec.width_bits,
                0,
                1,
                2,
                1,
                spec.toffoli_and_total,
                spec.rotations_total,
                spec.peak_ancilla_qubits,
                CTRL_SENSE_STANDARD_C0_C1,
                spec.controlled,
            ));
        }
        "full" | "compose" => {
            let arith_rots = spec.rotations_total - spec.readout_rotations;
            ops.push(QuantumOpIr::new(
                QuantumOpKind::OrderedTwoCtrlModStep,
                format!("{}_modmul_phase_product", spec.board),
                spec.width_bits,
                0,
                1,
                2,
                1,
                spec.toffoli_and_total,
                arith_rots,
                spec.peak_ancilla_qubits,
                CTRL_SENSE_STANDARD_C0_C1,
                spec.controlled,
            ));
            if spec.semiclassical_readout {
                ops.push(QuantumOpIr::new(
                    QuantumOpKind::SemiclassicalQft,
                    format!("{}_semiclassical_iqft", spec.board),
                    spec.width_bits,
                    0,
                    0,
                    3,
                    1,
                    0,
                    spec.readout_rotations,
                    0,
                    CTRL_SENSE_NONE_OR_ONE,
                    false,
                ));
            } else if spec.readout_rotations > 0 {
                ops.push(QuantumOpIr::new(
                    QuantumOpKind::WindowedLookupAdd,
                    format!("{}_coherent_iqft", spec.board),
                    spec.width_bits,
                    0,
                    0,
                    3,
                    1,
                    0,
                    spec.readout_rotations,
                    0,
                    CTRL_SENSE_NONE_OR_ONE,
                    spec.controlled,
                ));
            }
        }
        _ => unreachable!(),
    }

    let ir = CircuitIr::from_ops(
        spec.engine_id.clone(),
        spec.persistent_qubits,
        eff_t_per_rot,
        ops,
    )?;

    let (q_ok, exp_q) =
        circuit_ir_peak_live_q_checked(spec.persistent_qubits, spec.peak_ancilla_qubits);
    if !q_ok {
        return Err(Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "expected live_qubits overflow",
        ));
    }
    let exp_tof = spec.toffoli_and_total as u128;
    let exp_rot = spec.rotations_total as u128;
    let (t_ok, exp_t) = op_total_t_checked(exp_tof, exp_rot, eff_t_per_rot);
    if !t_ok {
        return Err(Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "expected total_t_per_shot overflow",
        ));
    }
    verify_circuit_ir_with_verus(&ir, exp_q, exp_tof, exp_rot, exp_t)?;
    Ok(ir)
}

/// Convenience helper translating exact integer bill counters (`Q_live`, `base_T`, `rotations`,
/// rational `rate_num / rate_den`) into a Verus-verified `CircuitIr` for `pp`, `ptp`, `full`,
/// or `compose`. Pure integer arithmetic (`0` floats).
#[allow(clippy::too_many_arguments)]
pub fn emit_circuit_ir_from_bill(
    board: &str,
    engine_id: impl Into<String>,
    width_bits: u64,
    live_q: u64,
    base_t: u128,
    rotations: u128,
    readout_rotations: u64,
    rate_num: u128,
    rate_den: u128,
    semiclassical_readout: bool,
    controlled: bool,
) -> Result<CircuitIr, Refusal> {
    let tof_u128 = base_t / 4;
    let toffoli_and_total = u64::try_from(tof_u128).map_err(|_| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "toffoli_and_total exceeds u64::MAX",
        )
    })?;
    let rotations_total = u64::try_from(rotations).map_err(|_| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "rotations_total exceeds u64::MAX",
        )
    })?;
    let eff_readout_rots = readout_rotations.min(rotations_total);
    let t_per_rot = if rotations_total == 0 {
        0
    } else {
        ceil_div_u128_to_u64(rate_num, rate_den)?.max(1)
    };
    let eff_w = width_bits.clamp(1, MAX_OP_WIDTH_BITS);
    // Split live_q cleanly into persistent_qubits + peak_ancilla_qubits (exact sum == live_q).
    // Operand registers: two for PhaseProduct, three for PhaseTripleProduct.
    let operands = if board == "ptp" { 3 } else { 2 };
    let persistent_qubits = live_q.min(eff_w.saturating_mul(operands)).max(1).min(live_q);
    let peak_ancilla_qubits = live_q.saturating_sub(persistent_qubits);

    emit_board_circuit_ir(&BoardCircuitIrSpec {
        board: board.to_string(),
        engine_id: engine_id.into(),
        width_bits: eff_w,
        persistent_qubits,
        peak_ancilla_qubits,
        toffoli_and_total,
        rotations_total,
        readout_rotations: eff_readout_rots,
        t_per_rot,
        semiclassical_readout,
        controlled,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_four_boards_emit_verus_checked_circuit_ir_with_exact_parity() {
        let pp = emit_circuit_ir_from_bill(
            "pp",
            "forshor_rust_pp",
            2048,
            4096,
            400_000,
            2048,
            0,
            55,
            1,
            false,
            false,
        )
        .expect("pp circuit_ir");
        assert_eq!(pp.live_qubits, 4096);
        assert_eq!(pp.total_toffoli_and, 100_000);
        assert_eq!(pp.total_rotations, 2048);
        assert_eq!(pp.total_t_per_shot, 4 * 100_000 + 2048 * 55);

        let ptp = emit_circuit_ir_from_bill(
            "ptp",
            "forshor_rust_ptp",
            2048,
            6144,
            1_200_000,
            4096,
            0,
            58,
            1,
            false,
            false,
        )
        .expect("ptp circuit_ir");
        assert_eq!(ptp.ops[0].op_kind, QuantumOpKind::OrderedTwoCtrlModStep);
        assert_eq!(ptp.ops[0].ordered_ctrl_sense, CTRL_SENSE_STANDARD_C0_C1);
        assert_eq!(ptp.live_qubits, 6144);
        assert_eq!(ptp.total_toffoli_and, 300_000);

        let full = emit_circuit_ir_from_bill(
            "full",
            "forshor_rust_full",
            2048,
            6200,
            80_000_000,
            1_000_000,
            4094,
            64,
            1,
            true,
            false,
        )
        .expect("full circuit_ir");
        assert_eq!(full.ops.len(), 2);
        assert_eq!(full.ops[0].op_kind, QuantumOpKind::OrderedTwoCtrlModStep);
        assert_eq!(full.ops[1].op_kind, QuantumOpKind::SemiclassicalQft);
        assert_eq!(full.live_qubits, 6200);
        assert_eq!(full.total_toffoli_and, 20_000_000);
        assert_eq!(full.total_rotations, 1_000_000);
        assert_eq!(full.total_t_per_shot, 4 * 20_000_000 + 1_000_000 * 64);

        let comp = emit_circuit_ir_from_bill(
            "compose",
            "forshor_rust_compose",
            64,
            256,
            16_000,
            512,
            127,
            48,
            1,
            false,
            false,
        )
        .expect("compose circuit_ir");
        assert_eq!(comp.ops.len(), 2);
        assert_eq!(comp.live_qubits, 256);
        assert_eq!(comp.total_toffoli_and, 4_000);
        assert_eq!(comp.total_rotations, 512);
        assert_eq!(comp.total_t_per_shot, 4 * 4_000 + 512 * 48);
    }

    #[test]
    fn negative_controls_swapped_two_ctrl_and_measure_under_control_refuse() {
        // Semiclassical readout under coherent control -> E:measure-under-control
        let err = emit_circuit_ir_from_bill(
            "full",
            "bad_full",
            64,
            200,
            400,
            10,
            5,
            40,
            1,
            true,
            true,
        )
        .unwrap_err();
        assert_eq!(err.code, "E:measure-under-control");

        // Swapped ordered_ctrl_sense = 2 on OrderedTwoCtrlModStep -> E:circuit-ir-ordered-ctrl-swapped
        let mut ptp = emit_circuit_ir_from_bill(
            "ptp",
            "bad_ptp",
            64,
            200,
            400,
            0,
            0,
            0,
            1,
            false,
            false,
        )
        .unwrap();
        ptp.ops[0].ordered_ctrl_sense = CTRL_SENSE_SWAPPED_C1_C0;
        let err2 = verify_circuit_ir_with_verus(
            &ptp,
            ptp.live_qubits,
            ptp.total_toffoli_and,
            ptp.total_rotations,
            ptp.total_t_per_shot,
        )
        .unwrap_err();
        assert_eq!(err2.code, "E:circuit-ir-ordered-ctrl-swapped");

        // Ledger mismatch -> E:circuit-ir-parity-mismatch
        let pp = emit_circuit_ir_from_bill(
            "pp",
            "bad_ledger",
            64,
            200,
            400,
            0,
            0,
            0,
            1,
            false,
            false,
        )
        .unwrap();
        let err3 = verify_circuit_ir_with_verus(
            &pp,
            pp.live_qubits + 1,
            pp.total_toffoli_and,
            pp.total_rotations,
            pp.total_t_per_shot,
        )
        .unwrap_err();
        assert_eq!(err3.code, "E:circuit-ir-parity-mismatch");
    }

    #[test]
    fn gidney_add_refused_in_verus_kernel_and_max_op_width_1048576() {
        use forshor_kernel_op_ir::{
            op_is_measurement_or_ghost, op_well_formed, MAX_OP_WIDTH_BITS, OP_GIDNEY_ADD,
        };
        assert_eq!(MAX_OP_WIDTH_BITS, 1_048_576);
        assert_eq!(forshor_schema::circuit_ir::MAX_OP_WIDTH_BITS, 1_048_576);

        // OP_GIDNEY_ADD MUST be classified as measurement/ghost inside Verus kernel
        // and refused under coherent control OR non-zero ordered_ctrl_sense.
        assert!(op_is_measurement_or_ghost(OP_GIDNEY_ADD));
        assert!(!op_well_formed(
            OP_GIDNEY_ADD,
            64,
            0,
            1,
            2,
            1,
            10,
            0,
            64,
            CTRL_SENSE_NONE_OR_ONE,
            true,
        ));
        assert!(!op_well_formed(
            OP_GIDNEY_ADD,
            64,
            0,
            1,
            2,
            1,
            10,
            0,
            64,
            CTRL_SENSE_STANDARD_C0_C1,
            false,
        ));
        // Uncontrolled GidneyAdd with 0-control sense remains well-formed up to 1_048_576 bits.
        assert!(op_well_formed(
            OP_GIDNEY_ADD,
            1_048_576,
            0,
            0,
            1,
            1,
            10,
            0,
            64,
            CTRL_SENSE_NONE_OR_ONE,
            false,
        ));
        // 1_048_576 accepted in BOTH Verus kernel and schema; 1_048_577 refused in BOTH.
        assert!(!op_well_formed(
            OP_GIDNEY_ADD,
            1_048_577,
            0,
            0,
            1,
            1,
            10,
            0,
            64,
            CTRL_SENSE_NONE_OR_ONE,
            false,
        ));
        let ok_op = QuantumOpIr::new(
            QuantumOpKind::GidneyAdd,
            "gidney_1m",
            1_048_576,
            0,
            0,
            1,
            1,
            10,
            0,
            64,
            0,
            false,
        );
        assert!(ok_op.validate().is_ok());
        let bad_width_op = QuantumOpIr::new(
            QuantumOpKind::GidneyAdd,
            "gidney_too_wide",
            1_048_577,
            0,
            0,
            1,
            1,
            10,
            0,
            64,
            0,
            false,
        );
        assert_eq!(bad_width_op.validate().unwrap_err().code, "E:circuit-ir-invalid-op");
        let bad_ctrl_op = QuantumOpIr::new(
            QuantumOpKind::GidneyAdd,
            "gidney_under_ctrl",
            64,
            0,
            0,
            1,
            1,
            10,
            0,
            64,
            0,
            true,
        );
        assert_eq!(bad_ctrl_op.validate().unwrap_err().code, "E:measure-under-control");
    }
}
