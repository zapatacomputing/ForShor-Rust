//! Shipped Layer-1 Verus S5 Kernel: Canonical QuantumOp / CircuitIr Kernel
//! (`forshor-kernel-op-ir`).
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64`, ZERO `Vec`/closures/traits/erased `requires`.
//!   - Pure `vstd` leaf crate (`0` workspace dependencies).
//!   - Verified & compiled directly by `verus --no-cheating --compile`.
//!   - Extracted deterministically via Charon (`nightly-2026-11-25`) -> Aeneas -> Lean `v4.36.0`
//!     into `OpIrCore.lean` and linked to Lean 4 `QSemantics` operational equivalence in
//!     `OpIrSemanticsBridge.lean` & `OpIrNonVacuity.lean`.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

pub const OP_DUAL_BASIS_GAUSSIAN_PREP: u8 = 1u8;
pub const OP_WINDOWED_LOOKUP_ADD: u8 = 2u8;
pub const OP_CUCCARO_ADD: u8 = 3u8;
pub const OP_GIDNEY_ADD: u8 = 4u8;
pub const OP_STAGE1_WINDOW0_RNS_MUL: u8 = 5u8;
pub const OP_DYADIC_TORUS_ACCUM: u8 = 6u8;
pub const OP_TRUNCATED_CRT_ACCUM: u8 = 7u8;
pub const OP_SEMICLASSICAL_QFT: u8 = 8u8;
pub const OP_PEBBLE_STEP: u8 = 9u8;
pub const OP_SPOOKY_GHOST_MEASURE: u8 = 10u8;
pub const OP_ORDERED_TWO_CTRL_MOD_STEP: u8 = 11u8;
pub const OP_INIT_COSET_PREP: u8 = 12u8;

pub const OP_KIND_MIN: u8 = 1u8;
pub const OP_KIND_MAX: u8 = 12u8;
pub const MAX_OP_WIDTH_BITS: u64 = 1_048_576u64;

pub const CTRL_SENSE_NONE_OR_ONE: u8 = 0u8;
pub const CTRL_SENSE_STANDARD_C0_C1: u8 = 1u8;
pub const CTRL_SENSE_SWAPPED_C1_C0: u8 = 2u8;

pub open spec fn op_kind_valid_spec(op_kind: u8) -> bool {
    OP_KIND_MIN <= op_kind && op_kind <= OP_KIND_MAX
}

pub open spec fn op_is_measurement_or_ghost_spec(op_kind: u8) -> bool {
    op_kind == OP_GIDNEY_ADD
        || op_kind == OP_SEMICLASSICAL_QFT
        || op_kind == OP_SPOOKY_GHOST_MEASURE
}

pub open spec fn op_well_formed_spec(
    op_kind: u8,
    width_bits: u64,
    ctrl0_reg: u8,
    ctrl1_reg: u8,
    target_reg: u8,
    repeat_count: u64,
    toffoli_and_each: u64,
    rotations_each: u64,
    live_ancilla_peak: u64,
    ordered_ctrl_sense: u8,
    under_coherent_control: bool,
) -> bool {
    op_kind_valid_spec(op_kind)
        && 1u64 <= width_bits
        && width_bits <= MAX_OP_WIDTH_BITS
        && repeat_count >= 1u64
        && ordered_ctrl_sense <= CTRL_SENSE_SWAPPED_C1_C0
        && !(under_coherent_control && op_is_measurement_or_ghost_spec(op_kind))
        && !(op_is_measurement_or_ghost_spec(op_kind)
            && ordered_ctrl_sense != CTRL_SENSE_NONE_OR_ONE)
        && (op_kind != OP_ORDERED_TWO_CTRL_MOD_STEP
            || ((ordered_ctrl_sense == CTRL_SENSE_STANDARD_C0_C1
                || ordered_ctrl_sense == CTRL_SENSE_SWAPPED_C1_C0)
                && ctrl0_reg != ctrl1_reg
                && ctrl0_reg != target_reg
                && ctrl1_reg != target_reg))
        && (ordered_ctrl_sense == CTRL_SENSE_NONE_OR_ONE
            || (ctrl0_reg != ctrl1_reg
                && ctrl0_reg != target_reg
                && ctrl1_reg != target_reg))
        && (op_kind != OP_STAGE1_WINDOW0_RNS_MUL
            || (toffoli_and_each == 0u64
                && rotations_each == 0u64
                && live_ancilla_peak == 0u64))
}

pub open spec fn ordered_two_ctrl_binding_eq_spec(
    c0_a: u8,
    c1_a: u8,
    sense_a: u8,
    c0_b: u8,
    c1_b: u8,
    sense_b: u8,
) -> bool {
    let valid_a = c0_a != c1_a
        && (sense_a == CTRL_SENSE_STANDARD_C0_C1 || sense_a == CTRL_SENSE_SWAPPED_C1_C0);
    let valid_b = c0_b != c1_b
        && (sense_b == CTRL_SENSE_STANDARD_C0_C1 || sense_b == CTRL_SENSE_SWAPPED_C1_C0);
    let eff0_a = if sense_a == CTRL_SENSE_STANDARD_C0_C1 { c0_a } else { c1_a };
    let eff1_a = if sense_a == CTRL_SENSE_STANDARD_C0_C1 { c1_a } else { c0_a };
    let eff0_b = if sense_b == CTRL_SENSE_STANDARD_C0_C1 { c0_b } else { c1_b };
    let eff1_b = if sense_b == CTRL_SENSE_STANDARD_C0_C1 { c1_b } else { c0_b };
    valid_a && valid_b && eff0_a == eff0_b && eff1_a == eff1_b
}

/// 1. Check whether `op_kind` lies in the canonical 12-op `QuantumOp` domain (`1..=12`).
pub fn op_kind_valid(op_kind: u8) -> (ok: bool)
    ensures
        ok <==> op_kind_valid_spec(op_kind),
{
    op_kind >= OP_KIND_MIN && op_kind <= OP_KIND_MAX
}

/// 2. Identify non-unitary measurement or ghost-measurement ops (`OP_GIDNEY_ADD` | `OP_SEMICLASSICAL_QFT` | `OP_SPOOKY_GHOST_MEASURE`).
pub fn op_is_measurement_or_ghost(op_kind: u8) -> (is_meas: bool)
    ensures
        is_meas <==> op_is_measurement_or_ghost_spec(op_kind),
{
    op_kind == OP_GIDNEY_ADD
        || op_kind == OP_SEMICLASSICAL_QFT
        || op_kind == OP_SPOOKY_GHOST_MEASURE
}

/// 3. Full `QuantumOp` well-formedness predicate enforcing:
///    - valid `op_kind` in `1..=12`, `1 <= width_bits <= 1_048_576`, `repeat_count >= 1`,
///    - `ordered_ctrl_sense in {0, 1, 2}` and non-aliasing `(ctrl0, ctrl1, target)` for 2-control ops
///      (mandatory for `OP_ORDERED_TWO_CTRL_MOD_STEP` with `sense in {1, 2}`),
///    - measurement-under-coherent-control prohibition (unitary safety) and 0-control sense for measurements,
///    - `OP_STAGE1_WINDOW0_RNS_MUL` zero-overhead classical-absorption check (`0` extra AND/Toffoli, `0` rotations, `0` extra ancilla).
pub fn op_well_formed(
    op_kind: u8,
    width_bits: u64,
    ctrl0_reg: u8,
    ctrl1_reg: u8,
    target_reg: u8,
    repeat_count: u64,
    toffoli_and_each: u64,
    rotations_each: u64,
    live_ancilla_peak: u64,
    ordered_ctrl_sense: u8,
    under_coherent_control: bool,
) -> (ok: bool)
    ensures
        ok <==> op_well_formed_spec(
            op_kind,
            width_bits,
            ctrl0_reg,
            ctrl1_reg,
            target_reg,
            repeat_count,
            toffoli_and_each,
            rotations_each,
            live_ancilla_peak,
            ordered_ctrl_sense,
            under_coherent_control,
        ),
{
    if !op_kind_valid(op_kind) {
        return false;
    }
    if width_bits < 1u64 || width_bits > MAX_OP_WIDTH_BITS || repeat_count < 1u64 {
        return false;
    }
    if ordered_ctrl_sense > CTRL_SENSE_SWAPPED_C1_C0 {
        return false;
    }
    let is_meas: bool = op_is_measurement_or_ghost(op_kind);
    if under_coherent_control && is_meas {
        return false;
    }
    if is_meas && ordered_ctrl_sense != CTRL_SENSE_NONE_OR_ONE {
        return false;
    }
    if op_kind == OP_ORDERED_TWO_CTRL_MOD_STEP {
        if ordered_ctrl_sense != CTRL_SENSE_STANDARD_C0_C1
            && ordered_ctrl_sense != CTRL_SENSE_SWAPPED_C1_C0
        {
            return false;
        }
        if ctrl0_reg == ctrl1_reg || ctrl0_reg == target_reg || ctrl1_reg == target_reg {
            return false;
        }
    } else if ordered_ctrl_sense != CTRL_SENSE_NONE_OR_ONE {
        if ctrl0_reg == ctrl1_reg || ctrl0_reg == target_reg || ctrl1_reg == target_reg {
            return false;
        }
    }
    if op_kind == OP_STAGE1_WINDOW0_RNS_MUL {
        if toffoli_and_each != 0u64 || rotations_each != 0u64 || live_ancilla_peak != 0u64 {
            return false;
        }
    }
    true
}

/// 4. Exact overflow-free checked Toffoli+AND count for an op: `repeat_count * toffoli_and_each` in `u128`.
pub fn op_total_toffoli_and_checked(
    repeat_count: u64,
    toffoli_and_each: u64,
) -> (out: (bool, u128))
    ensures
        out.0,
        (out.1 as nat) == (repeat_count as nat) * (toffoli_and_each as nat),
{
    proof {
        assert(
            (repeat_count as nat) * (toffoli_and_each as nat)
                <= (u64::MAX as nat) * (u64::MAX as nat)
        ) by (nonlinear_arith)
            requires
                repeat_count <= u64::MAX,
                toffoli_and_each <= u64::MAX;
    }
    let prod: u128 = (repeat_count as u128) * (toffoli_and_each as u128);
    (true, prod)
}

/// 5. Exact overflow-free checked rotation count for an op: `repeat_count * rotations_each` in `u128`.
pub fn op_total_rotations_checked(
    repeat_count: u64,
    rotations_each: u64,
) -> (out: (bool, u128))
    ensures
        out.0,
        (out.1 as nat) == (repeat_count as nat) * (rotations_each as nat),
{
    proof {
        assert(
            (repeat_count as nat) * (rotations_each as nat)
                <= (u64::MAX as nat) * (u64::MAX as nat)
        ) by (nonlinear_arith)
            requires
                repeat_count <= u64::MAX,
                rotations_each <= u64::MAX;
    }
    let prod: u128 = (repeat_count as u128) * (rotations_each as u128);
    (true, prod)
}

/// 6. Exact checked T-count formula: `4 * toffoli_and_total + rotations_total * t_per_rot`.
///    Returns `(false, 0)` iff the mathematical result exceeds `u128::MAX`.
pub fn op_total_t_checked(
    toffoli_and_total: u128,
    rotations_total: u128,
    t_per_rot: u64,
) -> (out: (bool, u128))
    ensures
        out.0 <==> (
            4nat * (toffoli_and_total as nat) + (rotations_total as nat) * (t_per_rot as nat)
                <= u128::MAX as nat
        ),
        out.0 ==> (
            (out.1 as nat)
                == 4nat * (toffoli_and_total as nat) + (rotations_total as nat) * (t_per_rot as nat)
        ),
        !out.0 ==> out.1 == 0u128,
{
    let lim_tof: u128 = u128::MAX / 4u128;
    if toffoli_and_total > lim_tof {
        proof {
            assert(4nat * (toffoli_and_total as nat) > u128::MAX as nat) by (nonlinear_arith)
                requires
                    toffoli_and_total > lim_tof,
                    lim_tof == u128::MAX / 4u128;
        }
        return (false, 0u128);
    }
    proof {
        assert(4nat * (toffoli_and_total as nat) <= u128::MAX as nat) by (nonlinear_arith)
            requires
                toffoli_and_total <= lim_tof,
                lim_tof == u128::MAX / 4u128;
    }
    let t_tof: u128 = 4u128 * toffoli_and_total;
    let tpr: u128 = t_per_rot as u128;
    let t_rot: u128 = if rotations_total == 0u128 || tpr == 0u128 {
        0u128
    } else {
        let lim_rot: u128 = u128::MAX / tpr;
        if rotations_total > lim_rot {
            proof {
                assert((rotations_total as nat) * (tpr as nat) > u128::MAX as nat) by (nonlinear_arith)
                    requires
                        rotations_total > lim_rot,
                        tpr >= 1u128,
                        lim_rot == u128::MAX / tpr;
            }
            return (false, 0u128);
        }
        proof {
            assert((rotations_total as nat) * (tpr as nat) <= u128::MAX as nat) by (nonlinear_arith)
                requires
                    rotations_total <= lim_rot,
                    tpr >= 1u128,
                    lim_rot == u128::MAX / tpr;
        }
        rotations_total * tpr
    };
    if t_tof > u128::MAX - t_rot {
        return (false, 0u128);
    }
    (true, t_tof + t_rot)
}

/// 7. Ordered two-control binding equivalence predicate:
///    Resolves effective ordered pair `(eff0, eff1)` under `sense == 1` (`(c0, c1)`) vs
///    `sense == 2` (`(c1, c0)`), rejecting aliased controls (`c0 == c1`) and invalid senses (`0` or `>= 3`).
///    Provably detects swapping `(c0, c1) -> (c1, c0)` (or toggling `sense 1 <-> 2`) as strictly unequal!
pub fn ordered_two_ctrl_binding_eq(
    c0_a: u8,
    c1_a: u8,
    sense_a: u8,
    c0_b: u8,
    c1_b: u8,
    sense_b: u8,
) -> (ok: bool)
    ensures
        ok <==> ordered_two_ctrl_binding_eq_spec(c0_a, c1_a, sense_a, c0_b, c1_b, sense_b),
        (c0_a != c1_a
            && (sense_a == CTRL_SENSE_STANDARD_C0_C1 || sense_a == CTRL_SENSE_SWAPPED_C1_C0)
            && c0_b == c1_a
            && c1_b == c0_a
            && sense_b == sense_a) ==> !ok,
        (c0_a != c1_a
            && sense_a == CTRL_SENSE_STANDARD_C0_C1
            && c0_b == c0_a
            && c1_b == c1_a
            && sense_b == CTRL_SENSE_SWAPPED_C1_C0) ==> !ok,
{
    if c0_a == c1_a || c0_b == c1_b {
        return false;
    }
    if (sense_a != CTRL_SENSE_STANDARD_C0_C1 && sense_a != CTRL_SENSE_SWAPPED_C1_C0)
        || (sense_b != CTRL_SENSE_STANDARD_C0_C1 && sense_b != CTRL_SENSE_SWAPPED_C1_C0)
    {
        return false;
    }
    let eff0_a: u8 = if sense_a == CTRL_SENSE_STANDARD_C0_C1 { c0_a } else { c1_a };
    let eff1_a: u8 = if sense_a == CTRL_SENSE_STANDARD_C0_C1 { c1_a } else { c0_a };
    let eff0_b: u8 = if sense_b == CTRL_SENSE_STANDARD_C0_C1 { c0_b } else { c1_b };
    let eff1_b: u8 = if sense_b == CTRL_SENSE_STANDARD_C0_C1 { c1_b } else { c0_b };
    eff0_a == eff0_b && eff1_a == eff1_b
}

/// 8. Exact monotone checked step accumulator across a sequential `CircuitIr` op stream:
///    adds `(op_tof, op_rot)` without overflow and updates `max(acc_peak_anc, op_anc)`.
pub fn circuit_ir_step_accumulate_ok(
    acc_tof: u128,
    acc_rot: u128,
    acc_peak_anc: u64,
    op_tof: u128,
    op_rot: u128,
    op_anc: u64,
) -> (out: (bool, u128, u128, u64))
    ensures
        out.0 <==> (
            (acc_tof as nat) + (op_tof as nat) <= u128::MAX as nat
                && (acc_rot as nat) + (op_rot as nat) <= u128::MAX as nat
        ),
        out.0 ==> (
            (out.1 as nat) == (acc_tof as nat) + (op_tof as nat)
                && (out.2 as nat) == (acc_rot as nat) + (op_rot as nat)
                && out.3 == (if op_anc > acc_peak_anc { op_anc } else { acc_peak_anc })
                && out.1 >= acc_tof
                && out.2 >= acc_rot
                && out.3 >= acc_peak_anc
                && out.3 >= op_anc
        ),
        !out.0 ==> (out.1 == 0u128 && out.2 == 0u128 && out.3 == 0u64),
{
    if acc_tof > u128::MAX - op_tof || acc_rot > u128::MAX - op_rot {
        return (false, 0u128, 0u128, 0u64);
    }
    let next_tof: u128 = acc_tof + op_tof;
    let next_rot: u128 = acc_rot + op_rot;
    let next_anc: u64 = if op_anc > acc_peak_anc { op_anc } else { acc_peak_anc };
    (true, next_tof, next_rot, next_anc)
}

/// 9. Exact checked peak live-qubit sum `base_live_q + peak_ancilla`.
pub fn circuit_ir_peak_live_q_checked(
    base_live_q: u64,
    peak_ancilla: u64,
) -> (out: (bool, u64))
    ensures
        out.0 <==> ((base_live_q as nat) + (peak_ancilla as nat) <= u64::MAX as nat),
        out.0 ==> (out.1 as nat) == (base_live_q as nat) + (peak_ancilla as nat),
        !out.0 ==> out.1 == 0u64,
{
    if base_live_q > u64::MAX - peak_ancilla {
        return (false, 0u64);
    }
    (true, base_live_q + peak_ancilla)
}

/// 10. Exact Stage-1 Window-0 zero-overhead classical-absorption parity predicate comparing
///     a Stage-1 randomized-r RNS circuit against its fixed-r=1 base RNS circuit (`0` extra gates, `0` extra ancilla).
pub fn stage1_window0_zero_overhead_ok(
    stage1_tof: u128,
    stage1_rot: u128,
    stage1_anc: u64,
    base_r1_tof: u128,
    base_r1_rot: u128,
    base_r1_anc: u64,
) -> (ok: bool)
    ensures
        ok <==> (
            stage1_tof == base_r1_tof
                && stage1_rot == base_r1_rot
                && stage1_anc == base_r1_anc
        ),
{
    stage1_tof == base_r1_tof && stage1_rot == base_r1_rot && stage1_anc == base_r1_anc
}

/// 11. Exact bit-for-bit Rust `CircuitIr` == Qualtran / Plan-IR ledger parity predicate.
pub fn circuit_ir_matches_ledger_ok(
    ir_peak_q: u64,
    ir_tof: u128,
    ir_rot: u128,
    ir_t: u128,
    ledger_peak_q: u64,
    ledger_tof: u128,
    ledger_rot: u128,
    ledger_t: u128,
) -> (ok: bool)
    ensures
        ok <==> (
            ir_peak_q == ledger_peak_q
                && ir_tof == ledger_tof
                && ir_rot == ledger_rot
                && ir_t == ledger_t
        ),
{
    ir_peak_q == ledger_peak_q
        && ir_tof == ledger_tof
        && ir_rot == ledger_rot
        && ir_t == ledger_t
}

} // verus!
