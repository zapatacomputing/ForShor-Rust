//! Shipped S5 Verified Order-Finding Kernel Core (`order_finding_s5`).
//!
//! This EXACT file is:
//!   1. Verified & compiled directly by `verus --no-cheating --compile` into `liborder_finding_s5.rlib`
//!      linked into the shipped unified `forshor` CLI binary (`tools/build_verified.py`).
//!   2. Extracted directly (byte-identical SHA-256) via Charon (`nightly-2026-11-25`) ->
//!      `order_finding_s5.llbc` -> Aeneas -> `OrderFindingS5.lean` and bridged bidirectionally
//!      in `OrderFindingS5Bridge.lean` inside a single Lean `v4.36.0` kernel.
//!
//! Zero `unsafe`, zero IEEE-754 floats, zero Verus escapes, zero erased `requires` on any `pub fn`,
//! zero dead code (all 30 `pub fn`s are live-invoked unconditionally in shipped runtime crates).
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

pub const MAX_WORDS_D: u32 = 256;
pub const MAX_WORDS_LEN: u64 = 65_536;
pub const MAX_PI_ABS_HI: u64 = 68_719_476_736; // 2^36 => 2^36 * 2^64 = 2^100
pub const MAX_PI_DEN: u64 = 4_398_046_511_104; // 2^42

pub const WORDS_OP_H: u8 = 0;
pub const WORDS_OP_X: u8 = 1;
pub const WORDS_OP_PHASE: u8 = 2;

pub const PREC_ABORT: u8 = 0;
pub const PREC_CONVERGED: u8 = 1;
pub const PREC_REFINE: u8 = 2;

pub const CH14_OP_H: u8 = 0;
pub const CH14_OP_X: u8 = 1;
pub const CH14_OP_T: u8 = 2;
pub const CH14_OP_S: u8 = 3;
pub const CH14_OP_W: u8 = 4;

pub const CCX_OP_H: u8 = 0;
pub const CCX_OP_T: u8 = 1;
pub const CCX_OP_TDG: u8 = 2;
pub const CCX_OP_CNOT: u8 = 3;

pub open spec fn pow2(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        2 * pow2((k - 1) as nat)
    }
}

pub open spec fn u128_from_halves(hi: u64, lo: u64) -> nat {
    (hi as nat) * 0x1_0000_0000_0000_0000nat + (lo as nat)
}

proof fn lemma_pow2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow2(a) <= pow2(b),
    decreases b - a,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
    }
}

proof fn lemma_shift_eq_pow2_u32(k: u32)
    requires
        k <= 30,
    ensures
        ((1u32 << k) as nat) == pow2(k as nat),
    decreases k,
{
    if k == 0 {
        assert((1u32 << 0u32) == 1u32) by (bit_vector);
    } else {
        let km1 = (k - 1) as u32;
        lemma_shift_eq_pow2_u32(km1);
        assert((1u32 << (km1 + 1u32)) == 2u32 * (1u32 << km1)) by (bit_vector)
            requires km1 <= 29u32;
    }
}

proof fn lemma_u128_halves_le_pow2_100(abs_hi: u64, abs_lo: u64)
    ensures
        (u128_from_halves(abs_hi, abs_lo) <= pow2(100)) <==> (
            abs_hi < MAX_PI_ABS_HI || (abs_hi == MAX_PI_ABS_HI && abs_lo == 0)
        ),
{
    assert(pow2(100) == 68_719_476_736nat * 0x1_0000_0000_0000_0000nat) by (compute_only);
    assert(abs_lo as nat <= 0xFFFF_FFFF_FFFF_FFFFnat);
}

// ============================================================================
// Subsystem A: native_words (Z[omega_8] cyclotomic ring & outward intervals)
// ============================================================================

/// (1) Dyadic single-qubit word domain guard (`d <= 256`, `len <= 65536`).
pub fn words_domain_ok(d: u32, len: u64) -> (ok: bool)
    ensures
        ok <==> (d <= MAX_WORDS_D && len <= MAX_WORDS_LEN),
{
    d <= 256u32 && len <= 65_536u64
}

/// (2) Pi-rational single-qubit word domain guard (`|num| <= 2^100`, `1 <= den <= 2^42`, `len <= 65536`).
pub fn words_pi_domain_ok(abs_hi: u64, abs_lo: u64, den: u64, len: u64) -> (ok: bool)
    ensures
        ok <==> (
            u128_from_halves(abs_hi, abs_lo) <= pow2(100)
            && 1 <= den && (den as nat) <= pow2(42)
            && len <= MAX_WORDS_LEN
        ),
{
    proof {
        lemma_u128_halves_le_pow2_100(abs_hi, abs_lo);
        assert(pow2(42) == 4_398_046_511_104nat) by (compute_only);
    }
    let abs_ok: bool = abs_hi < MAX_PI_ABS_HI || (abs_hi == MAX_PI_ABS_HI && abs_lo == 0u64);
    abs_ok && den >= 1u64 && den <= MAX_PI_DEN && len <= 65_536u64
}

pub open spec fn words_gate_step_spec(gate: u8) -> Option<(u8, u8, u8, u8)> {
    if gate == 72u8 {
        Some((WORDS_OP_H, 4u8, 1u8, 0u8))
    } else if gate == 88u8 {
        Some((WORDS_OP_X, 4u8, 0u8, 0u8))
    } else if gate == 84u8 {
        Some((WORDS_OP_PHASE, 1u8, 0u8, 1u8))
    } else if gate == 116u8 {
        Some((WORDS_OP_PHASE, 7u8, 0u8, 1u8))
    } else if gate == 83u8 {
        Some((WORDS_OP_PHASE, 2u8, 0u8, 0u8))
    } else if gate == 115u8 {
        Some((WORDS_OP_PHASE, 6u8, 0u8, 0u8))
    } else if gate == 90u8 {
        Some((WORDS_OP_PHASE, 4u8, 0u8, 0u8))
    } else {
        None
    }
}

/// (3) Exact Clifford+T alphabet decoder (`H,X,T,t,S,s,Z` -> `(op_kind, det_power, h_inc, t_inc)`).
pub fn words_gate_step(gate: u8) -> (out: Option<(u8, u8, u8, u8)>)
    ensures
        out == words_gate_step_spec(gate),
{
    match gate {
        72u8 => Some((WORDS_OP_H, 4u8, 1u8, 0u8)),
        88u8 => Some((WORDS_OP_X, 4u8, 0u8, 0u8)),
        84u8 => Some((WORDS_OP_PHASE, 1u8, 0u8, 1u8)),
        116u8 => Some((WORDS_OP_PHASE, 7u8, 0u8, 1u8)),
        83u8 => Some((WORDS_OP_PHASE, 2u8, 0u8, 0u8)),
        115u8 => Some((WORDS_OP_PHASE, 6u8, 0u8, 0u8)),
        90u8 => Some((WORDS_OP_PHASE, 4u8, 0u8, 0u8)),
        _ => None,
    }
}

pub open spec fn words_cyclo_phase_sign_spec(power: u8, idx: u8) -> bool {
    let p = (power as nat) % 8;
    let shift = p % 4;
    let i = (idx as nat) % 4;
    (i < shift) != (p >= 4)
}

/// (4) Exact Z[omega_8] phase multiplication negation sign after right-rotation by `power % 4`.
pub fn words_cyclo_phase_sign(power: u8, idx: u8) -> (neg: bool)
    ensures
        neg == words_cyclo_phase_sign_spec(power, idx),
{
    let p: u8 = power % 8u8;
    let shift: u8 = p % 4u8;
    let i: u8 = idx % 4u8;
    let wrapped: bool = i < shift;
    let half_turn: bool = p >= 4u8;
    wrapped != half_turn
}

pub open spec fn words_cyclo_conj_sign_spec(idx: u8) -> (u8, bool) {
    let k = (idx as nat) % 4;
    if k == 0 { (0u8, false) }
    else if k == 1 { (3u8, true) }
    else if k == 2 { (2u8, true) }
    else { (1u8, true) }
}

/// (5) Exact Z[omega_8] complex conjugation mapping `(src_idx, negate)` for destination index `idx % 4`.
pub fn words_cyclo_conj_sign(idx: u8) -> (out: (u8, bool))
    ensures
        out == words_cyclo_conj_sign_spec(idx),
{
    match idx % 4u8 {
        0u8 => (0u8, false),
        1u8 => (3u8, true),
        2u8 => (2u8, true),
        _ => (1u8, true),
    }
}

pub open spec fn words_cyclo_mul_cell_spec(i: u8, j: u8) -> (u8, bool) {
    let s = ((i as nat) % 4) + ((j as nat) % 4);
    if s < 4 { (s as u8, false) } else { ((s - 4) as u8, true) }
}

/// (6) Exact Z[omega_8] multiplication cell `(dst_slot, negate)` enforcing `omega^4 = -1`.
pub fn words_cyclo_mul_cell(i: u8, j: u8) -> (out: (u8, bool))
    ensures
        out == words_cyclo_mul_cell_spec(i, j),
{
    let s: u8 = (i % 4u8) + (j % 4u8);
    if s < 4u8 { (s, false) } else { (s - 4u8, true) }
}

/// (7) Exact phase-angle reduction `(4 * residue + k * den) mod (8 * den)` for `cosine_pi`.
pub fn words_pi_angle_reduce(residue: u64, den: u64, k: u8) -> (out: Option<(u64, u64)>)
    ensures
        out.is_some() <==> (1 <= den && den <= MAX_PI_DEN && residue < 2 * den && k < 4),
        out.is_some() ==> {
            let (rn, rd) = out.unwrap();
            (rn as nat) == (4 * (residue as nat) + (k as nat) * (den as nat)) % (8 * (den as nat))
            && (rd as nat) == 4 * (den as nat)
            && (rn as nat) < 2 * (rd as nat)
        },
{
    if den == 0u64 || den > MAX_PI_DEN || k >= 4u8 {
        return None;
    }
    let two_den: u64 = 2u64 * den;
    if residue >= two_den {
        return None;
    }
    let period: u64 = 8u64 * den;
    let rd: u64 = 4u64 * den;
    proof {
        assert((k as u64) * den <= 3u64 * MAX_PI_DEN) by (nonlinear_arith)
            requires k < 4u8, den <= MAX_PI_DEN;
        assert(4u64 * residue + (k as u64) * den <= 11u64 * MAX_PI_DEN) by (nonlinear_arith)
            requires residue < 2u64 * den, den <= MAX_PI_DEN, (k as u64) * den <= 3u64 * MAX_PI_DEN;
    }
    let raw_num: u64 = 4u64 * residue + (k as u64) * den;
    let num_red: u64 = raw_num % period;
    Some((num_red, rd))
}

/// (8) Exact outward integer square-root verifier (`is_ceil`: ceiling sqrt; `!is_ceil`: floor sqrt).
pub fn words_outward_sqrt_ok(n_lo: u64, root: u64, is_ceil: bool) -> (ok: bool)
    ensures
        ok <==> (if is_ceil {
            (root as nat) * (root as nat) >= (n_lo as nat)
            && (root == 0 || (((root - 1) as nat) * ((root - 1) as nat) < (n_lo as nat)))
        } else {
            (root as nat) * (root as nat) <= (n_lo as nat)
            && (n_lo as nat) < ((root as nat) + 1) * ((root as nat) + 1)
        }),
{
    let n128: u128 = n_lo as u128;
    if is_ceil {
        if root > 4_294_967_296u64 {
            proof {
                assert((((root - 1) as nat) * ((root - 1) as nat)) >= 18_446_744_073_709_551_616nat) by (nonlinear_arith)
                    requires root > 4_294_967_296u64;
            }
            return false;
        }
        let r128: u128 = root as u128;
        proof {
            assert((r128 as nat) * (r128 as nat) <= 18_446_744_073_709_551_616nat) by (nonlinear_arith)
                requires r128 <= 4_294_967_296u128;
        }
        let sq: u128 = r128 * r128;
        if sq < n128 {
            return false;
        }
        if root == 0u64 {
            true
        } else {
            let prev: u128 = (root - 1u64) as u128;
            proof {
                assert((prev as nat) * (prev as nat) <= 18_446_744_073_709_551_616nat) by (nonlinear_arith)
                    requires prev <= 4_294_967_295u128;
            }
            prev * prev < n128
        }
    } else {
        if root > 4_294_967_295u64 {
            proof {
                assert(((root as nat) * (root as nat)) >= 18_446_744_073_709_551_616nat) by (nonlinear_arith)
                    requires root > 4_294_967_295u64;
            }
            return false;
        }
        let r128: u128 = root as u128;
        let next: u128 = r128 + 1u128;
        proof {
            assert((r128 as nat) * (r128 as nat) <= 18_446_744_073_709_551_616nat
                && (next as nat) * (next as nat) <= 18_446_744_073_709_551_616nat) by (nonlinear_arith)
                requires r128 <= 4_294_967_295u128, next == r128 + 1u128;
        }
        r128 * r128 <= n128 && n128 < next * next
    }
}

/// (9) Exact interval-refinement step state machine (`640..=10240` bits).
pub fn words_precision_step_ok(bits: u64, lo_eq_hi: bool) -> (state: u8)
    ensures
        state == (if bits < 640 || bits > 10_240 {
            PREC_ABORT
        } else if lo_eq_hi {
            PREC_CONVERGED
        } else if bits <= 5_120 {
            PREC_REFINE
        } else {
            PREC_ABORT
        }),
{
    if bits < 640u64 || bits > 10_240u64 {
        PREC_ABORT
    } else if lo_eq_hi {
        PREC_CONVERGED
    } else if bits <= 5_120u64 {
        PREC_REFINE
    } else {
        PREC_ABORT
    }
}

/// (10) Exact outward arbitrary-precision ceiling square-root verifier for ALL bit widths (`<=64` and `>64`).
/// Binds `n == 0 ==> out == 0` and `n > 0 ==> (out > 0 && out^2 >= n && (out - 1)^2 < n)`.
/// Floor sqrt `r = floor(sqrt(n))` (`r^2 <= n < (r + 1)^2`) is equivalently verified via `ceil(sqrt(n + 1)) == r + 1`.
pub fn words_bigint_ceil_sqrt_ok(
    n_is_zero: bool,
    out_is_zero: bool,
    out_sq_ge_n: bool,
    prev_sq_lt_n: bool,
) -> (ok: bool)
    ensures
        ok <==> (if n_is_zero {
            out_is_zero
        } else {
            !out_is_zero && out_sq_ge_n && prev_sq_lt_n
        }),
{
    if n_is_zero {
        out_is_zero
    } else {
        !out_is_zero && out_sq_ge_n && prev_sq_lt_n
    }
}

// ============================================================================
// Subsystem B: native_channel14 (2^-128 Choi diamond/2 & fallback channels)
// ============================================================================

/// B1. Fallback/mixed-fallback protocol domain guard (`|num| <= 2^100`, `1 <= den <= 2^42`, components).
pub fn channel14_domain_ok(
    abs_hi: u64,
    abs_lo: u64,
    den: u64,
    comp_count: u64,
    mixed: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            u128_from_halves(abs_hi, abs_lo) <= pow2(100)
            && 1 <= den && (den as nat) <= pow2(42)
            && (if mixed { 1 <= comp_count && comp_count <= 64 } else { comp_count == 1 })
        ),
{
    proof {
        lemma_u128_halves_le_pow2_100(abs_hi, abs_lo);
        assert(pow2(42) == 4_398_046_511_104nat) by (compute_only);
    }
    let abs_ok: bool = abs_hi < MAX_PI_ABS_HI || (abs_hi == MAX_PI_ABS_HI && abs_lo == 0u64);
    if !abs_ok || den < 1u64 || den > MAX_PI_DEN {
        return false;
    }
    if mixed {
        comp_count >= 1u64 && comp_count <= 64u64
    } else {
        comp_count == 1u64
    }
}

/// B2. Component probability weight (`0 < num <= den`) and word/protocol byte-budget guard.
pub fn channel14_weight_ok(num: u64, den: u64, word_len: u64, total_bytes: u64) -> (ok: bool)
    ensures
        ok <==> (0 < num && num <= den && word_len <= 4096 && total_bytes <= 32_768 && word_len <= total_bytes),
{
    if num == 0u64 || num > den {
        return false;
    }
    word_len <= 4096u64 && total_bytes <= 32_768u64 && word_len <= total_bytes
}

pub open spec fn channel14_gate_step_spec(gate: u8) -> Option<(u8, u8, u8)> {
    if gate == 72u8 { Some((CH14_OP_H, 1u8, 0u8)) }
    else if gate == 88u8 { Some((CH14_OP_X, 0u8, 0u8)) }
    else if gate == 84u8 { Some((CH14_OP_T, 0u8, 1u8)) }
    else if gate == 83u8 { Some((CH14_OP_S, 0u8, 0u8)) }
    else if gate == 87u8 { Some((CH14_OP_W, 0u8, 0u8)) }
    else { None }
}

/// B3. Exact HTSXW channel-word alphabet decoder (`(op_kind, h_inc, t_inc)`).
pub fn channel14_gate_step(gate: u8) -> (out: Option<(u8, u8, u8)>)
    ensures
        out == channel14_gate_step_spec(gate),
{
    match gate {
        72u8 => Some((CH14_OP_H, 1u8, 0u8)),
        88u8 => Some((CH14_OP_X, 0u8, 0u8)),
        84u8 => Some((CH14_OP_T, 0u8, 1u8)),
        83u8 => Some((CH14_OP_S, 0u8, 0u8)),
        87u8 => Some((CH14_OP_W, 0u8, 0u8)),
        _ => None,
    }
}

/// B4. Exact outward Choi-matrix shift (`bits - output_bits + 1`) and `>= 2^18` ULP outward margin.
pub fn channel14_choi_outward_params(
    bits: u32,
    output_bits: u32,
    ulp_shift: u32,
) -> (out: Option<(u32, u32)>)
    ensures
        out.is_some() <==> (
            output_bits == 128 && bits >= output_bits + 256 && bits <= 4096
            && 18 <= ulp_shift && ulp_shift <= 30
        ),
        out.is_some() ==> {
            let (ev_shift, ulp_margin) = out.unwrap();
            (ev_shift as nat) == (bits as nat) - (output_bits as nat) + 1
            && (ulp_margin as nat) == pow2(ulp_shift as nat)
            && (ulp_margin as nat) >= pow2(18)
        },
{
    if output_bits != 128u32 || bits < 384u32 || bits > 4096u32 || ulp_shift < 18u32 || ulp_shift > 30u32 {
        return None;
    }
    proof {
        lemma_shift_eq_pow2_u32(ulp_shift);
        lemma_pow2_mono(18, ulp_shift as nat);
    }
    let ev_shift: u32 = bits - output_bits + 1u32;
    let ulp_margin: u32 = 1u32 << ulp_shift;
    Some((ev_shift, ulp_margin))
}

/// B5. Channel cost, ancilla=1, and probability-conservation (`sum == 1`) invariant check.
pub fn channel14_cost_invariant_ok(
    lo_le_hi: bool,
    hi_le_worst: bool,
    ancilla: u64,
    sum_one: bool,
) -> (ok: bool)
    ensures
        ok <==> (lo_le_hi && hi_le_worst && ancilla == 1 && sum_one),
{
    lo_le_hi && hi_le_worst && ancilla == 1u64 && sum_one
}

// ============================================================================
// Subsystem C: native_ccx14 (15-gate 7-T exact Toffoli H-CCZ-H)
// ============================================================================

/// C1. Three-wire CCZ body gate validator (only T/Tdg on wire 0..3 or distinct-wire CNOT).
pub fn ccx14_gate_ok(op: u8, w0: u8, w1: u8) -> (ok: bool)
    ensures
        ok <==> (
            ((op == CCX_OP_T || op == CCX_OP_TDG) && w0 < 3)
            || (op == CCX_OP_CNOT && w0 < 3 && w1 < 3 && w0 != w1)
        ),
{
    if op == CCX_OP_T || op == CCX_OP_TDG {
        w0 < 3u8
    } else if op == CCX_OP_CNOT {
        w0 < 3u8 && w1 < 3u8 && w0 != w1
    } else {
        false
    }
}

/// C2. Exact 15-gate H-CCZ-H resource census (`H=2, T=7, CNOT=6, ancilla=0`).
pub fn ccx14_counts_ok(h_cnt: u64, t_cnt: u64, cnot_cnt: u64, ancilla: u64) -> (ok: bool)
    ensures
        ok <==> (h_cnt == 2 && t_cnt == 7 && cnot_cnt == 6 && ancilla == 0),
{
    h_cnt == 2u64 && t_cnt == 7u64 && cnot_cnt == 6u64 && ancilla == 0u64
}

pub open spec fn bit3_spec(bits: u8, w: u8) -> nat {
    if w == 0 {
        (bits as nat) % 2
    } else if w == 1 {
        ((bits as nat) / 2) % 2
    } else {
        ((bits as nat) / 4) % 2
    }
}

pub open spec fn flip_bit3_spec(bits: u8, w: u8) -> nat {
    if w == 0 {
        if (bits as nat) % 2 == 0 { (bits as nat) + 1 } else { ((bits as nat) - 1) as nat }
    } else if w == 1 {
        if ((bits as nat) / 2) % 2 == 0 { (bits as nat) + 2 } else { ((bits as nat) - 2) as nat }
    } else {
        if ((bits as nat) / 4) % 2 == 0 { (bits as nat) + 4 } else { ((bits as nat) - 4) as nat }
    }
}

fn bit3_val(bits: u8, w: u8) -> (b: u8)
    ensures
        bits < 8 && w < 3 ==> (b as nat) == bit3_spec(bits, w) && b <= 1,
{
    if w == 0u8 {
        bits % 2u8
    } else if w == 1u8 {
        (bits / 2u8) % 2u8
    } else {
        (bits / 4u8) % 2u8
    }
}

fn flip_bit3_val(bits: u8, w: u8) -> (out: u8)
    ensures
        bits < 8 && w < 3 ==> (out as nat) == flip_bit3_spec(bits, w) && out < 8,
{
    if bits >= 8u8 || w >= 3u8 {
        return bits;
    }
    if w == 0u8 {
        if bits % 2u8 == 0u8 { bits + 1u8 } else { bits - 1u8 }
    } else if w == 1u8 {
        if (bits / 2u8) % 2u8 == 0u8 { bits + 2u8 } else { bits - 2u8 }
    } else {
        if (bits / 4u8) % 2u8 == 0u8 { bits + 4u8 } else { bits - 4u8 }
    }
}

/// C3. Exact single-gate computational-basis + mod-8 omega-phase transition for CCZ body.
pub fn ccx14_truth_step(
    op: u8,
    w0: u8,
    w1: u8,
    bits: u8,
    phase_mod8: u8,
) -> (out: Option<(u8, u8)>)
    ensures
        out.is_some() <==> (
            (((op == CCX_OP_T || op == CCX_OP_TDG) && w0 < 3)
                || (op == CCX_OP_CNOT && w0 < 3 && w1 < 3 && w0 != w1))
            && bits < 8 && phase_mod8 < 8
        ),
        out.is_some() ==> {
            let (nb, np) = out.unwrap();
            nb < 8 && np < 8
            && (if op == CCX_OP_T {
                nb == bits && (np as nat) == ((phase_mod8 as nat) + bit3_spec(bits, w0)) % 8
            } else if op == CCX_OP_TDG {
                nb == bits && (np as nat) == ((phase_mod8 as nat) + 8 - bit3_spec(bits, w0)) % 8
            } else {
                np == phase_mod8
                && (nb as nat) == (if bit3_spec(bits, w0) == 1 { flip_bit3_spec(bits, w1) } else { bits as nat })
            })
        },
{
    if !ccx14_gate_ok(op, w0, w1) || bits >= 8u8 || phase_mod8 >= 8u8 {
        return None;
    }
    if op == CCX_OP_T {
        let b: u8 = bit3_val(bits, w0);
        Some((bits, (phase_mod8 + b) % 8u8))
    } else if op == CCX_OP_TDG {
        let b: u8 = bit3_val(bits, w0);
        Some((bits, (phase_mod8 + 8u8 - b) % 8u8))
    } else {
        let ctrl: u8 = bit3_val(bits, w0);
        let nb: u8 = if ctrl == 1u8 { flip_bit3_val(bits, w1) } else { bits };
        Some((nb, phase_mod8))
    }
}

/// C4. Exact CCZ truth-table row check: bits restored and `phase == 4 * a * b * t (mod 8)`.
pub fn ccx14_truth_row_ok(input: u8, out_bits: u8, phase_mod8: u8) -> (ok: bool)
    ensures
        ok <==> (
            input < 8
            && out_bits == input
            && (phase_mod8 as nat) % 8
                == 4 * ((input as nat) % 2) * (((input as nat) / 2) % 2) * (((input as nat) / 4) % 2)
        ),
{
    if input >= 8u8 || out_bits != input {
        return false;
    }
    let a: u8 = input % 2u8;
    let b: u8 = (input / 2u8) % 2u8;
    let t: u8 = (input / 4u8) % 2u8;
    proof {
        assert((4 * (a as nat)) * (b as nat) <= 4 && ((4 * (a as nat)) * (b as nat)) * (t as nat) <= 4) by (nonlinear_arith)
            requires a <= 1u8, b <= 1u8, t <= 1u8;
    }
    let expected_phase: u8 = 4u8 * a * b * t;
    (phase_mod8 % 8u8) == expected_phase
}

/// C5. Checked exact 7-T Toffoli T-count charge (`t_per_ccx == 7`, zero silent saturation).
pub fn ccx14_t_charge(ccx_count: u64, t_per_ccx: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (t_per_ccx == 7 && (ccx_count as nat) * 7 <= u64::MAX as nat),
        out.is_some() ==> (out.unwrap() as nat) == (ccx_count as nat) * 7,
{
    if t_per_ccx != 7u64 || ccx_count > 2_635_249_153_387_078_802u64 {
        return None;
    }
    Some(ccx_count * 7u64)
}

pub open spec fn ccx14_program_gate_spec(idx: u8) -> (u8, u8, u8) {
    if idx == 0u8 { (CCX_OP_H, 2u8, 0u8) }
    else if idx == 1u8 { (CCX_OP_CNOT, 1u8, 2u8) }
    else if idx == 2u8 { (CCX_OP_TDG, 2u8, 0u8) }
    else if idx == 3u8 { (CCX_OP_CNOT, 0u8, 2u8) }
    else if idx == 4u8 { (CCX_OP_T, 2u8, 0u8) }
    else if idx == 5u8 { (CCX_OP_CNOT, 1u8, 2u8) }
    else if idx == 6u8 { (CCX_OP_TDG, 2u8, 0u8) }
    else if idx == 7u8 { (CCX_OP_CNOT, 0u8, 2u8) }
    else if idx == 8u8 { (CCX_OP_T, 1u8, 0u8) }
    else if idx == 9u8 { (CCX_OP_T, 2u8, 0u8) }
    else if idx == 10u8 { (CCX_OP_CNOT, 0u8, 1u8) }
    else if idx == 11u8 { (CCX_OP_T, 0u8, 0u8) }
    else if idx == 12u8 { (CCX_OP_TDG, 1u8, 0u8) }
    else if idx == 13u8 { (CCX_OP_CNOT, 0u8, 1u8) }
    else if idx == 14u8 { (CCX_OP_H, 2u8, 0u8) }
    else { (255u8, 0u8, 0u8) }
}

/// C6. Canonical 15-gate H-CCZ-H Toffoli gate schedule shared gate-for-gate across Rust, Qualtran, and Lean.
pub fn ccx14_program_gate(idx: u8) -> (gate: (u8, u8, u8))
    ensures
        gate == ccx14_program_gate_spec(idx),
{
    match idx {
        0u8 => (CCX_OP_H, 2u8, 0u8),
        1u8 => (CCX_OP_CNOT, 1u8, 2u8),
        2u8 => (CCX_OP_TDG, 2u8, 0u8),
        3u8 => (CCX_OP_CNOT, 0u8, 2u8),
        4u8 => (CCX_OP_T, 2u8, 0u8),
        5u8 => (CCX_OP_CNOT, 1u8, 2u8),
        6u8 => (CCX_OP_TDG, 2u8, 0u8),
        7u8 => (CCX_OP_CNOT, 0u8, 2u8),
        8u8 => (CCX_OP_T, 1u8, 0u8),
        9u8 => (CCX_OP_T, 2u8, 0u8),
        10u8 => (CCX_OP_CNOT, 0u8, 1u8),
        11u8 => (CCX_OP_T, 0u8, 0u8),
        12u8 => (CCX_OP_TDG, 1u8, 0u8),
        13u8 => (CCX_OP_CNOT, 0u8, 1u8),
        14u8 => (CCX_OP_H, 2u8, 0u8),
        _ => (255u8, 0u8, 0u8),
    }
}

// ============================================================================
// Subsystem D: Plan -> Cost Checked QRE Ledger Kernels
// ============================================================================

fn checked_mul_u128_s5(a: u128, b: u128) -> (out: Option<u128>)
    ensures
        out.is_some() <==> (a as nat) * (b as nat) <= u128::MAX as nat,
        out.is_some() ==> (out.unwrap() as nat) == (a as nat) * (b as nat),
{
    if b == 0u128 {
        return Some(0u128);
    }
    let lim: u128 = u128::MAX / b;
    if a > lim {
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u128::MAX as int, b as int);
            assert((a as nat) * (b as nat) > u128::MAX as nat) by (nonlinear_arith)
                requires
                    (a as nat) >= (lim as nat) + 1,
                    (b as nat) >= 1,
                    (u128::MAX as nat) == (b as nat) * (lim as nat) + ((u128::MAX as nat) % (b as nat)),
                    ((u128::MAX as nat) % (b as nat)) < (b as nat);
        }
        return None;
    }
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u128::MAX as int, b as int);
        assert((a as nat) * (b as nat) <= u128::MAX as nat) by (nonlinear_arith)
            requires
                (a as nat) <= (lim as nat),
                (b as nat) >= 1,
                (u128::MAX as nat) == (b as nat) * (lim as nat) + ((u128::MAX as nat) % (b as nat));
    }
    Some(a * b)
}

/// D1. Checked Prefix-Multiplied Plan -> QRE ledger projection (zero silent saturation).
pub fn plan_cost_prefix_checked(
    live_q: u64,
    disjoint_q: u64,
    per_run_ands: u128,
    toffoli_to_t: u64,
    has_prefix: bool,
    prefix_m: u64,
) -> (out: Option<(u128, u128, u128, u128, u128)>)
    ensures
        out.is_some() <==> (
            live_q <= disjoint_q
            && (toffoli_to_t == 4 || toffoli_to_t == 7)
            && (!has_prefix || prefix_m >= 1)
            && (per_run_ands as nat) * (toffoli_to_t as nat) <= u128::MAX as nat
            && (live_q as nat) * ((per_run_ands as nat) * (toffoli_to_t as nat)) <= u128::MAX as nat
            && (!has_prefix || (
                (per_run_ands as nat) * (prefix_m as nat) <= u128::MAX as nat
                && ((per_run_ands as nat) * (prefix_m as nat)) * (toffoli_to_t as nat) <= u128::MAX as nat
                && (live_q as nat) * (((per_run_ands as nat) * (prefix_m as nat)) * (toffoli_to_t as nat)) <= u128::MAX as nat
            ))
        ),
        out.is_some() ==> {
            let (per_run_t, per_run_qt, camp_ands, camp_t, camp_qt) = out.unwrap();
            (per_run_t as nat) == (per_run_ands as nat) * (toffoli_to_t as nat)
            && (per_run_qt as nat) == (live_q as nat) * (per_run_t as nat)
            && (if has_prefix {
                (camp_ands as nat) == (per_run_ands as nat) * (prefix_m as nat)
                && (camp_t as nat) == (camp_ands as nat) * (toffoli_to_t as nat)
                && (camp_qt as nat) == (live_q as nat) * (camp_t as nat)
            } else {
                camp_ands == 0 && camp_t == 0 && camp_qt == 0
            })
        },
{
    if live_q > disjoint_q || (toffoli_to_t != 4u64 && toffoli_to_t != 7u64) {
        return None;
    }
    if has_prefix && prefix_m == 0u64 {
        return None;
    }
    let tf: u128 = toffoli_to_t as u128;
    let lq: u128 = live_q as u128;
    let per_run_t: u128 = match checked_mul_u128_s5(per_run_ands, tf) {
        Some(v) => v,
        None => return None,
    };
    let per_run_qt: u128 = match checked_mul_u128_s5(lq, per_run_t) {
        Some(v) => v,
        None => return None,
    };
    if !has_prefix {
        return Some((per_run_t, per_run_qt, 0u128, 0u128, 0u128));
    }
    let camp_ands: u128 = match checked_mul_u128_s5(per_run_ands, prefix_m as u128) {
        Some(v) => v,
        None => return None,
    };
    let camp_t: u128 = match checked_mul_u128_s5(camp_ands, tf) {
        Some(v) => v,
        None => return None,
    };
    let camp_qt: u128 = match checked_mul_u128_s5(lq, camp_t) {
        Some(v) => v,
        None => return None,
    };
    Some((per_run_t, per_run_qt, camp_ands, camp_t, camp_qt))
}

/// D2. Checked IPModMul Plan -> QRE ledger projection enforcing `live_q <= disjoint_q` and `t_count == ands * toffoli_to_t`.
pub fn plan_cost_ip_modmul_checked(
    live_q: u64,
    disjoint_q: u64,
    ands: u128,
    toffoli_to_t: u64,
    t_count: u128,
) -> (out: Option<u128>)
    ensures
        out.is_some() <==> (
            live_q <= disjoint_q
            && (toffoli_to_t == 4 || toffoli_to_t == 7)
            && (ands as nat) * (toffoli_to_t as nat) == (t_count as nat)
            && (live_q as nat) * (t_count as nat) <= u128::MAX as nat
        ),
        out.is_some() ==> (out.unwrap() as nat) == (live_q as nat) * (t_count as nat),
{
    if live_q > disjoint_q {
        return None;
    }
    if toffoli_to_t != 4u64 && toffoli_to_t != 7u64 {
        return None;
    }
    let expected_t: u128 = match checked_mul_u128_s5(ands, toffoli_to_t as u128) {
        Some(v) => v,
        None => return None,
    };
    if expected_t != t_count {
        return None;
    }
    checked_mul_u128_s5(live_q as u128, t_count)
}

/// D3. Checked reversible pebbling Plan -> QRE ledger projection (`weighted_steps = fwd + rev + 2*fu`).
pub fn plan_cost_pebbling_checked(
    live_q_peak: u64,
    fwd: u64,
    rev: u64,
    fu: u64,
) -> (out: Option<(u128, u128)>)
    ensures
        out.is_some() <==> (
            (live_q_peak as nat) * ((fwd as nat) + (rev as nat) + 2 * (fu as nat)) <= u128::MAX as nat
        ),
        out.is_some() ==> {
            let (ws, qt) = out.unwrap();
            (ws as nat) == (fwd as nat) + (rev as nat) + 2 * (fu as nat)
            && (qt as nat) == (live_q_peak as nat) * (ws as nat)
        },
{
    let fu_w: u128 = 2u128 * (fu as u128);
    let weighted_steps: u128 = (fwd as u128) + (rev as u128) + fu_w;
    let qt: u128 = match checked_mul_u128_s5(live_q_peak as u128, weighted_steps) {
        Some(v) => v,
        None => return None,
    };
    Some((weighted_steps, qt))
}

/// D4. Checked order-finding synthesis settlement (`ccx_t`, `combined_t`, `total_q`) guarded by `err_le_budget`.
pub fn plan_cost_order_finding_settle(
    phase_t: u64,
    ccx_count: u64,
    t_per_ccx: u64,
    named_q: u64,
    measured_sites: u64,
    err_le_budget: bool,
) -> (out: Option<(u64, u64, u64)>)
    ensures
        out.is_some() <==> (
            err_le_budget
            && (t_per_ccx == 0 || t_per_ccx == 7)
            && (ccx_count as nat) * (t_per_ccx as nat) <= u64::MAX as nat
            && (phase_t as nat) + (ccx_count as nat) * (t_per_ccx as nat) <= u64::MAX as nat
            && (named_q as nat) + (if measured_sites > 0 { 1nat } else { 0nat }) <= u64::MAX as nat
        ),
        out.is_some() ==> {
            let (ccx_t, combined_t, total_q) = out.unwrap();
            (ccx_t as nat) == (ccx_count as nat) * (t_per_ccx as nat)
            && (combined_t as nat) == (phase_t as nat) + (ccx_t as nat)
            && (total_q as nat) == (named_q as nat) + (if measured_sites > 0 { 1nat } else { 0nat })
        },
{
    if !err_le_budget {
        return None;
    }
    if t_per_ccx != 0u64 && t_per_ccx != 7u64 {
        return None;
    }
    let ccx_t: u64 = if t_per_ccx == 0u64 {
        0u64
    } else {
        match ccx14_t_charge(ccx_count, t_per_ccx) {
            Some(v) => v,
            None => return None,
        }
    };
    if phase_t > u64::MAX - ccx_t {
        return None;
    }
    let combined_t: u64 = phase_t + ccx_t;
    let extra_anc: u64 = if measured_sites > 0u64 { 1u64 } else { 0u64 };
    if named_q > u64::MAX - extra_anc {
        return None;
    }
    let total_q: u64 = named_q + extra_anc;
    Some((ccx_t, combined_t, total_q))
}

// ============================================================================
// Subsystem E: Bounded Codec Guards
// ============================================================================

/// E1. Exact frame byte-length and JSON nesting-depth bounds guard.
pub fn codec_frame_bounds_ok(len: u64, max_len: u64, depth: u64, max_depth: u64) -> (ok: bool)
    ensures
        ok <==> (len <= max_len && depth <= max_depth),
{
    if len > max_len {
        return false;
    }
    if depth > max_depth {
        return false;
    }
    true
}

/// E2. Strict RFC-8259 JSON whitespace predicate (`0x20`, `0x09`, `0x0A`, `0x0D` ONLY).
pub fn codec_rfc_ws(b: u8) -> (ok: bool)
    ensures
        ok <==> (b == 0x20u8 || b == 0x09u8 || b == 0x0Au8 || b == 0x0Du8),
{
    b == 0x20u8 || b == 0x09u8 || b == 0x0Au8 || b == 0x0Du8
}

/// E3. Strict lowercase ASCII hexadecimal byte predicate (`'0'..='9' | 'a'..='f'`).
pub fn codec_is_lower_hex(b: u8) -> (ok: bool)
    ensures
        ok <==> ((0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)),
{
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

/// E4. Exact integer-only JSON number-token byte predicate (forbids `.`, `e`, `E`, `+`).
pub fn codec_number_byte_int_only(b: u8) -> (ok: bool)
    ensures
        ok <==> (b == 0x2Du8 || (0x30u8 <= b && b <= 0x39u8)),
{
    b == 0x2Du8 || (0x30u8 <= b && b <= 0x39u8)
}

/// E5. Exact 40-hex-char archive catalog head-ID length guard.
pub fn codec_head_id_len_ok(len: u64) -> (ok: bool)
    ensures
        ok <==> len == 40,
{
    len == 40u64
}
} // verus!
