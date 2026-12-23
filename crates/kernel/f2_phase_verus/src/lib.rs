//! Layer-1b Verus-verified symbolic all-2^M F_2 phase-cancellation, ancilla-cleanliness,
//! and DoS work-budget kernel (`f2_phase_verus`).
//!
//! Verifies bounded op admissibility, wire distinctness, coherent-control MX & measurement-based
//! `AND_DAGGER` refusal, mandatory exact global phase under coherent control (`A = empty`
//! `-I` kickback safety), and cumulative monomial-pair work budget (`F2_MAX_MUL_STEPS = 250_000`)
//! with `#![forbid(unsafe_code)]`, zero floats, and zero Verus escapes.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

pub const F2_MAX_QUBITS: u64 = 62;
pub const F2_MAX_MX: u64 = 64;
pub const F2_MAX_OPS: u64 = 16_384;
pub const F2_MAX_SUPPORT: u64 = 4_096;
pub const F2_MAX_MUL_STEPS: u64 = 250_000;

pub const F2_OP_X: u8 = 0;
pub const F2_OP_CX: u8 = 1;
pub const F2_OP_CCX: u8 = 2;
pub const F2_OP_AND: u8 = 3;
pub const F2_OP_AND_DAGGER: u8 = 4;
pub const F2_OP_Z: u8 = 5;
pub const F2_OP_CZ: u8 = 6;
pub const F2_OP_CCZ: u8 = 7;
pub const F2_OP_PHASE_CONST: u8 = 8;
pub const F2_OP_MX: u8 = 9;
pub const F2_OP_COND_Z: u8 = 10;
pub const F2_OP_COND_CZ: u8 = 11;
pub const F2_OP_COND_PHASE_CONST: u8 = 12;

/// 1. Bounded problem dimensions check preventing exponential DoS.
pub fn f2_dims_ok(num_qubits: u64, num_ops: u64, max_mx: u64) -> (ok: bool)
    ensures
        ok <==> (
            1 <= num_qubits && num_qubits <= F2_MAX_QUBITS
            && 1 <= num_ops && num_ops <= F2_MAX_OPS
            && max_mx <= F2_MAX_MX
        ),
{
    num_qubits >= 1u64 && num_qubits <= 62u64
        && num_ops >= 1u64 && num_ops <= 16_384u64
        && max_mx <= 64u64
}

/// 2. Per-op wire-range, distinctness, and coherent-control MX / measurement-based `AND_DAGGER`
///    safety check. `F2_OP_AND_DAGGER` is Gidney's measurement-based `MX + COND_CZ`
///    uncomputation, so it MUST be refused under `require_coherent_control` and counts against
///    `live_mx < F2_MAX_MX`!
pub fn f2_op_admissible(
    op_code: u8,
    q0: u64,
    q1: u64,
    q2: u64,
    m_bit: u64,
    num_qubits: u64,
    live_mx: u64,
    require_coherent_control: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            op_code <= F2_OP_COND_PHASE_CONST
            && 1 <= num_qubits && num_qubits <= F2_MAX_QUBITS
            && live_mx <= F2_MAX_MX
            && !(require_coherent_control
                && (op_code == F2_OP_AND_DAGGER
                    || op_code == F2_OP_MX
                    || op_code == F2_OP_COND_Z
                    || op_code == F2_OP_COND_CZ
                    || op_code == F2_OP_COND_PHASE_CONST))
            && (if op_code == F2_OP_X || op_code == F2_OP_Z {
                    q0 < num_qubits
                } else if op_code == F2_OP_CX || op_code == F2_OP_CZ {
                    q0 < num_qubits && q1 < num_qubits && q0 != q1
                } else if op_code == F2_OP_CCX || op_code == F2_OP_AND || op_code == F2_OP_CCZ {
                    q0 < num_qubits && q1 < num_qubits && q2 < num_qubits
                        && q0 != q1 && q0 != q2 && q1 != q2
                } else if op_code == F2_OP_AND_DAGGER {
                    q0 < num_qubits && q1 < num_qubits && q2 < num_qubits
                        && q0 != q1 && q0 != q2 && q1 != q2
                        && live_mx < F2_MAX_MX && m_bit == live_mx
                } else if op_code == F2_OP_PHASE_CONST {
                    true
                } else if op_code == F2_OP_MX {
                    q0 < num_qubits && live_mx < F2_MAX_MX && m_bit == live_mx
                } else if op_code == F2_OP_COND_Z {
                    q0 < num_qubits && m_bit < live_mx
                } else if op_code == F2_OP_COND_CZ {
                    q0 < num_qubits && q1 < num_qubits && q0 != q1 && m_bit < live_mx
                } else {
                    m_bit < live_mx
                })
        ),
{
    if op_code > 12u8 || num_qubits < 1u64 || num_qubits > 62u64 || live_mx > 64u64 {
        return false;
    }
    let is_mx_family: bool = if op_code == 4u8 || op_code == 9u8 || op_code == 10u8 || op_code == 11u8 || op_code == 12u8 {
        true
    } else {
        false
    };
    if require_coherent_control && is_mx_family {
        return false;
    }
    if op_code == 0u8 || op_code == 5u8 {
        q0 < num_qubits
    } else if op_code == 1u8 || op_code == 6u8 {
        q0 < num_qubits && q1 < num_qubits && q0 != q1
    } else if op_code == 2u8 || op_code == 3u8 || op_code == 7u8 {
        q0 < num_qubits && q1 < num_qubits && q2 < num_qubits && q0 != q1 && q0 != q2 && q1 != q2
    } else if op_code == 4u8 {
        q0 < num_qubits && q1 < num_qubits && q2 < num_qubits
            && q0 != q1 && q0 != q2 && q1 != q2
            && live_mx < 64u64 && m_bit == live_mx
    } else if op_code == 8u8 {
        true
    } else if op_code == 9u8 {
        q0 < num_qubits && live_mx < 64u64 && m_bit == live_mx
    } else if op_code == 10u8 {
        q0 < num_qubits && m_bit < live_mx
    } else if op_code == 11u8 {
        q0 < num_qubits && q1 < num_qubits && q0 != q1 && m_bit < live_mx
    } else {
        m_bit < live_mx
    }
}

/// 3. Classify a `u128` ANF monomial mask (`lo 64 = data vars x`, `hi 64 = MX outcome bits m`):
///    - `0` = constant global phase `A = empty`
///    - `1` = per-branch global sign (`lo == 0 && hi != 0`)
///    - `2` = data-dependent phase residual (`lo != 0`) — ALWAYS a phase error!
pub fn f2_monomial_class(mask: u128) -> (cls: u8)
    ensures
        mask == 0u128 ==> cls == 0u8,
        mask != 0u128 && (mask & 0xFFFF_FFFF_FFFF_FFFFu128) == 0u128 ==> cls == 1u8,
        (mask & 0xFFFF_FFFF_FFFF_FFFFu128) != 0u128 ==> cls == 2u8,
{
    proof {
        assert((0u128 & 0xFFFF_FFFF_FFFF_FFFFu128) == 0u128) by (bit_vector);
    }
    let lo: u128 = mask & 0xFFFF_FFFF_FFFF_FFFFu128;
    if lo != 0u128 {
        2u8
    } else if mask == 0u128 {
        0u8
    } else {
        1u8
    }
}

/// 4. Final symbolic all-2^M phase-support & ancilla-cleanliness acceptance predicate:
///    - All ancillas must be clean (`dirty_ancillas == 0`).
///    - Zero data-dependent phase terms (`data_dep_terms == 0`).
///    - If `require_exact_global_phase` OR `require_coherent_control`, `const_terms == 0 && branch_const_terms == 0`
///      is MANDATORY (a `-I` global phase under coherent control is a physical `Z` error on the control wire!).
///    - Even when uncontrolled, `allow_branch_const` must be explicitly opted in to permit
///      non-zero `branch_const_terms`.
pub fn f2_final_verdict_ok(
    dirty_ancillas: u64,
    data_dep_terms: u64,
    const_terms: u64,
    branch_const_terms: u64,
    require_exact_global_phase: bool,
    require_coherent_control: bool,
    allow_branch_const: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            dirty_ancillas == 0u64
            && data_dep_terms == 0u64
            && (!(require_exact_global_phase || require_coherent_control)
                || (const_terms == 0u64 && branch_const_terms == 0u64))
            && (allow_branch_const || branch_const_terms == 0u64)
        ),
{
    if dirty_ancillas != 0u64 || data_dep_terms != 0u64 {
        return false;
    }
    let need_gp: bool = if require_exact_global_phase || require_coherent_control {
        true
    } else {
        false
    };
    if need_gp && (const_terms != 0u64 || branch_const_terms != 0u64) {
        return false;
    }
    if !allow_branch_const && branch_const_terms != 0u64 {
        return false;
    }
    true
}

/// 5. Cumulative ANF polynomial-multiplication work budget preventing quadratic CPU DoS
///    (bounds cumulative monomial-pair products to `<= 250_000` steps).
pub fn f2_mul_budget_ok(used_steps: u64, lhs_len: u64, rhs_len: u64) -> (ok: bool)
    ensures
        ok <==> ((used_steps as nat) + (lhs_len as nat) * (rhs_len as nat) <= (F2_MAX_MUL_STEPS as nat)),
{
    if used_steps > 250_000u64 {
        return false;
    }
    if lhs_len == 0u64 || rhs_len == 0u64 {
        return true;
    }
    if lhs_len > 250_000u64 || rhs_len > 250_000u64 {
        proof {
            assert((lhs_len as nat) * (rhs_len as nat) > 250_000) by (nonlinear_arith)
                requires lhs_len >= 1u64, rhs_len >= 1u64, lhs_len > 250_000u64 || rhs_len > 250_000u64;
        }
        return false;
    }
    proof {
        assert((lhs_len as nat) * (rhs_len as nat) <= 250_000 * 250_000) by (nonlinear_arith)
            requires lhs_len <= 250_000u64, rhs_len <= 250_000u64;
    }
    let prod: u64 = lhs_len * rhs_len;
    prod <= 250_000u64 - used_steps
}

} // verus!
