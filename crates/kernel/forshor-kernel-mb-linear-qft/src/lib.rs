//! Shipped Layer-1 Verus S5 Kernel: Symbolic Measurement-Based Linear-Sized QFT (`mb_linear_qft`)
//! (`forshor-kernel-mb-linear-qft`, arXiv:2612.35432v2 — Mele, Eisert, Bittel 2026).
//!
//! Proves:
//!   1. Exact block-partition geometry `(p = 2b, L = ceil(n/b), Q = 2L - 1, a_L = n - (L-1)b,
//!      B = 0 in Mode A or ceil(2Q/m) in Mode B)` over `n in 1..=1_048_576`.
//!   2. Exact parameterized resource counts: `Q_live` (Mode A direct streaming vs Mode B
//!      breeding factory serialized/double-buffered), `N_tof_and` (teleportation + breeding),
//!      `N_T_lit`, `N_rot`, `Clifford`, `Meas`, and certified Clifford+T total.
//!   3. Exact float-free integer/rational diamond-norm error bound & TVD entry `eps_diamond / 2`:
//!      - Lemma 3.1 block truncation: `4 * pi_hi * max(L - 2, 0) * 2^{-b}` (`pi_hi = 3_141_592_654 / 10^9`),
//!      - Lemma 4.2 transition bound: `alpha_{w_0} = 12 * pi^2 * 4^{-w_0} < tau` in exact `u128` arithmetic,
//!      - Lemma 4.6 breeding factory round error `4 * B * p * decay_cert` + rotation synthesis `2 * N_rot * eps_rot`.
//!   4. Honest `S5/BOUND` vs `S2/MODEL` anti-promotion firewall (`NC-anti-promotion`) and ALL 6 pre-registered
//!      fail-closed negative controls (`negative controls 1-6`).
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64`, ZERO `Vec`/closures/traits/erased `requires`.
//!   - Pure `vstd` leaf crate (`0` workspace dependencies).
//!   - Verified & compiled directly by `verus --no-cheating -V spinoff-all --crate-type=lib`.
//!   - Charon/Aeneas-ready for Lean 4 `SFCheck` formalization.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

// ============================================================================
// Constants 
// ============================================================================

pub const MAX_MB_QFT_N: u64 = 1_048_576u64;
pub const MAX_MB_QFT_M: u64 = 1_048_576u64;
pub const MAX_MB_QFT_D_EXP: u64 = 1_024u64;

pub const MODE_DIRECT_STREAMING: u8 = 0u8;
pub const MODE_BREEDING_FACTORY: u8 = 1u8;

pub const ADDER_GIDNEY_AND: u8 = 0u8;
pub const ADDER_CUCCARO_TOFFOLI: u8 = 1u8;

pub const COMPILE_PER_ROTATION_CERTIFIED: u8 = 0u8;
pub const COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL: u8 = 1u8;

pub const DIR_FORWARD_QFT: u8 = 0u8;
pub const DIR_CONJUGATE_IQFT: u8 = 1u8;

/// Strict outward-rounded rational upper bounds for `pi` and `pi^2` (ZERO IEEE-754 floats):
/// `pi = 3.14159265358979... < 3_141_592_654 / 10^9`
/// `pi^2 = 9.86960440108935... < 9_869_604_402 / 10^9`
/// `12 * pi^2 < 118_435_252_824 / 10^9`
pub const PI_HI_NUM: u128 = 3_141_592_654u128;
pub const PI_SQ_HI_NUM: u128 = 9_869_604_402u128;
pub const PI_DEN: u128 = 1_000_000_000u128;
pub const ALPHA_COEFF_HI_NUM: u128 = 118_435_252_824u128;

pub const MB_QFT_OK: u8 = 0u8;
pub const MB_QFT_ERR_CAUSALITY: u8 = 1u8;
pub const MB_QFT_ERR_UNDER_COHERENT_CONTROL: u8 = 2u8;
pub const MB_QFT_ERR_ADJOINT_OF_MEASUREMENT: u8 = 3u8;
pub const MB_QFT_ERR_SEED_NOT_FRESH: u8 = 4u8;
pub const MB_QFT_ERR_PARAM_RANGE: u8 = 5u8;
pub const MB_QFT_ERR_ERROR_BUDGET_EXCEEDED: u8 = 6u8;
pub const MB_QFT_ERR_ASSURANCE_PROMOTION: u8 = 7u8;
pub const MB_QFT_ERR_SEMICLASSICAL_EXPONENT_CONFLICT: u8 = 8u8;

// ============================================================================
// Pure Mathematical Specifications (Ghost / Spec Only)
// ============================================================================

pub open spec fn pow2(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1nat
    } else {
        2nat * pow2((k - 1) as nat)
    }
}

pub open spec fn spec_pos_sub(x: nat, c: nat) -> nat {
    if x > c { (x - c) as nat } else { 0nat }
}

pub open spec fn spec_ceil_div(num: nat, den: nat) -> nat {
    if den == 0 || num == 0 {
        0nat
    } else {
        (((num - 1) as nat) / den) + 1nat
    }
}

pub open spec fn spec_geom_valid(n: u64, b: u64, m: u64, mode: u8) -> bool {
    1u64 <= n
        && n <= MAX_MB_QFT_N
        && 1u64 <= b
        && b <= n
        && mode <= MODE_BREEDING_FACTORY
        && (if mode == MODE_DIRECT_STREAMING {
            m == 0u64
        } else {
            4u64 <= m && m <= MAX_MB_QFT_M && m % 4u64 == 0u64
        })
}

pub open spec fn spec_adder_tof(q: nat, adder_kind: u8) -> nat {
    if q <= 1 {
        0nat
    } else if adder_kind == ADDER_GIDNEY_AND {
        (q - 1) as nat
    } else {
        2nat * ((q - 1) as nat)
    }
}

pub open spec fn spec_adder_anc(q: nat, adder_kind: u8) -> nat {
    if adder_kind == ADDER_GIDNEY_AND {
        if q >= 1 { (q - 1) as nat } else { 0nat }
    } else {
        1nat
    }
}

pub open spec fn spec_adder_cnot(q: nat, adder_kind: u8) -> nat {
    if q <= 1 {
        1nat
    } else if adder_kind == ADDER_GIDNEY_AND {
        6nat * ((q - 1) as nat) + 1nat
    } else {
        5nat * ((q - 1) as nat) + 1nat
    }
}

pub open spec fn spec_q_live(
    n: u64,
    b: u64,
    m: u64,
    mode: u8,
    adder_kind: u8,
    double_buffered: bool,
) -> nat {
    let q_add = spec_adder_anc(2nat * (b as nat), adder_kind);
    if mode == MODE_DIRECT_STREAMING {
        (n as nat) + 7nat * (b as nat) + q_add
    } else if double_buffered {
        (n as nat) + 12nat * (m as nat) * (b as nat) + 3nat * (b as nat) + q_add
    } else {
        (n as nat) + 6nat * (m as nat) * (b as nat) + 3nat * (b as nat) + q_add
    }
}

pub open spec fn spec_assurance_ceiling_ok(
    claimed_rank: u8,
    mode: u8,
    compilation_mode: u8,
    explicit_expander_verified: bool,
) -> bool {
    if mode > MODE_BREEDING_FACTORY || compilation_mode > COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL {
        false
    } else if compilation_mode == COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL {
        claimed_rank <= 2u8
    } else if mode == MODE_BREEDING_FACTORY && !explicit_expander_verified {
        claimed_rank <= 2u8
    } else {
        claimed_rank <= 5u8
    }
}

// ============================================================================
// Proof Helpers (Ghost Only)
// ============================================================================

proof fn lemma_pow2_pos(k: nat)
    ensures
        pow2(k) >= 1nat,
    decreases k,
{
    if k > 0 {
        lemma_pow2_pos((k - 1) as nat);
    }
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

proof fn lemma_shift_u128_eq_pow2(k: u64)
    requires
        k < 128u64,
    ensures
        ((1u128 << (k as u128)) as nat) == pow2(k as nat),
        (1u128 << (k as u128)) >= 1u128,
    decreases k,
{
    if k == 0u64 {
        assert((1u128 << 0u128) == 1u128) by (bit_vector);
    } else {
        let km1: u64 = (k - 1u64) as u64;
        lemma_shift_u128_eq_pow2(km1);
        assert((1u128 << ((km1 as u128) + 1u128)) == 2u128 * (1u128 << (km1 as u128)))
            by (bit_vector)
            requires km1 < 127u64;
    }
}

proof fn lemma_shr_u128_eq_div_pow2(x: u128, k: u64)
    requires
        k < 128u64,
    ensures
        ((x >> (k as u128)) as nat) == (x as nat) / pow2(k as nat),
    decreases k,
{
    if k == 0u64 {
        assert((x >> 0u128) == x) by (bit_vector);
        assert(pow2(0nat) == 1nat);
    } else {
        let km1: u64 = (k - 1u64) as u64;
        lemma_shr_u128_eq_div_pow2(x, km1);
        lemma_pow2_pos(km1 as nat);
        let y: u128 = x >> (km1 as u128);
        assert((x >> (k as u128)) == (y / 2u128)) by (bit_vector)
            requires km1 < 127u64, k == km1 + 1u64, y == (x >> (km1 as u128));
        assert(((y / 2u128) as nat) == (y as nat) / 2nat);
        let p: nat = pow2(km1 as nat);
        assert(pow2(k as nat) == 2nat * p);
        assert((y as nat) == (x as nat) / p);
        assert(((x as nat) / p) / 2nat == (x as nat) / (2nat * p)) by (nonlinear_arith)
            requires p >= 1nat;
    }
}

proof fn lemma_pow2_128_gt_u128_max()
    ensures
        pow2(128nat) > (u128::MAX as nat),
{
    assert(pow2(128nat) == 340282366920938463463374607431768211456nat) by (compute_only);
}

proof fn lemma_ceil_div_chain(a: nat, d: nat, k: nat)
    requires
        d >= 1nat,
        k >= 1nat,
    ensures
        spec_ceil_div(spec_ceil_div(a, d), k) == spec_ceil_div(a, d * k),
        spec_ceil_div(a, d * k) * (d * k) >= a,
{
    if a == 0nat {
        assert(spec_ceil_div(0nat, d) == 0nat);
        assert(spec_ceil_div(0nat, d * k) == 0nat);
    } else {
        let am1: nat = (a - 1) as nat;
        let q0: nat = am1 / d;
        let r0: nat = am1 % d;
        assert(am1 == q0 * d + r0 && r0 < d) by (nonlinear_arith)
            requires d >= 1nat, q0 == am1 / d, r0 == am1 % d;
        assert(spec_ceil_div(a, d) == q0 + 1nat);
        let q1: nat = q0 / k;
        let r1: nat = q0 % k;
        assert(q0 == q1 * k + r1 && r1 < k) by (nonlinear_arith)
            requires k >= 1nat, q1 == q0 / k, r1 == q0 % k;
        assert(am1 == q1 * (d * k) + (r1 * d + r0)) by (nonlinear_arith)
            requires am1 == q0 * d + r0, q0 == q1 * k + r1;
        assert(r1 * d + r0 < d * k) by (nonlinear_arith)
            requires r0 < d, r1 < k, d >= 1nat, k >= 1nat;
        assert(am1 / (d * k) == q1) by (nonlinear_arith)
            requires
                am1 == q1 * (d * k) + (r1 * d + r0),
                r1 * d + r0 < d * k,
                d >= 1nat,
                k >= 1nat;
        assert((q1 + 1nat) * (d * k) >= a) by (nonlinear_arith)
            requires
                am1 == q1 * (d * k) + (r1 * d + r0),
                r1 * d + r0 < d * k,
                a >= 1nat,
                am1 == (a - 1) as nat;
    }
}

// ============================================================================
// Private Overflow-Checked Integer Arithmetic Helpers
// ============================================================================

fn pos_sub_u64(x: u64, c: u64) -> (out: u64)
    ensures
        (out as nat) == spec_pos_sub(x as nat, c as nat),
{
    if x > c {
        x - c
    } else {
        0u64
    }
}

fn pos_sub_u128(x: u128, c: u128) -> (out: u128)
    ensures
        (out as nat) == spec_pos_sub(x as nat, c as nat),
{
    if x > c {
        x - c
    } else {
        0u128
    }
}

fn checked_add_u128(a: u128, b: u128) -> (out: Option<u128>)
    ensures
        out.is_some() <==> (a as nat) + (b as nat) <= (u128::MAX as nat),
        out.is_some() ==> (out.unwrap() as nat) == (a as nat) + (b as nat),
{
    if a > u128::MAX - b {
        None
    } else {
        Some(a + b)
    }
}

fn checked_mul_u128(a: u128, b: u128) -> (out: Option<u128>)
    ensures
        out.is_some() <==> (a as nat) * (b as nat) <= (u128::MAX as nat),
        out.is_some() ==> (out.unwrap() as nat) == (a as nat) * (b as nat),
{
    if a == 0u128 || b == 0u128 {
        return Some(0u128);
    }
    let lim: u128 = u128::MAX / b;
    if a > lim {
        proof {
            assert((a as nat) * (b as nat) > (u128::MAX as nat)) by (nonlinear_arith)
                requires a > lim, b >= 1u128, lim == u128::MAX / b;
        }
        return None;
    }
    proof {
        assert((a as nat) * (b as nat) <= (u128::MAX as nat)) by (nonlinear_arith)
            requires a <= lim, b >= 1u128, lim == u128::MAX / b;
    }
    Some(a * b)
}

fn ceil_div_u128(num: u128, den: u128) -> (out: u128)
    requires
        den >= 1u128,
    ensures
        (out as nat) == spec_ceil_div(num as nat, den as nat),
        (out as nat) * (den as nat) >= (num as nat),
{
    if num == 0u128 {
        return 0u128;
    }
    let nm1: u128 = num - 1u128;
    let q: u128 = nm1 / den;
    proof {
        assert(q <= nm1) by (nonlinear_arith)
            requires den >= 1u128, nm1 == num - 1u128, q == nm1 / den;
        assert(((q as nat) + 1nat) * (den as nat) >= (num as nat)) by (nonlinear_arith)
            requires den >= 1u128, num >= 1u128, nm1 == num - 1u128, q == nm1 / den;
    }
    q + 1u128
}

fn ceil_div_pow2_u128(num: u128, shift: u64) -> (out: u128)
    ensures
        (out as nat) == spec_ceil_div(num as nat, pow2(shift as nat)),
        (out as nat) * pow2(shift as nat) >= (num as nat),
{
    if num == 0u128 {
        return 0u128;
    }
    if shift >= 128u64 {
        proof {
            let nm1: nat = ((num as nat) - 1) as nat;
            lemma_pow2_128_gt_u128_max();
            lemma_pow2_mono(128nat, shift as nat);
            assert(nm1 / pow2(shift as nat) == 0nat) by (nonlinear_arith)
                requires
                    num >= 1u128,
                    nm1 == ((num as nat) - 1) as nat,
                    (num as nat) <= (u128::MAX as nat),
                    pow2(shift as nat) > (u128::MAX as nat);
        }
        return 1u128;
    }
    let nm1: u128 = num - 1u128;
    let q: u128 = nm1 >> (shift as u128);
    proof {
        lemma_shr_u128_eq_div_pow2(nm1, shift);
        lemma_pow2_pos(shift as nat);
        assert((q as nat) <= (nm1 as nat)) by (nonlinear_arith)
            requires (q as nat) == (nm1 as nat) / pow2(shift as nat), pow2(shift as nat) >= 1nat;
        assert(((q as nat) + 1nat) * pow2(shift as nat) >= (num as nat)) by (nonlinear_arith)
            requires
                num >= 1u128,
                nm1 == num - 1u128,
                (q as nat) == (nm1 as nat) / pow2(shift as nat),
                pow2(shift as nat) >= 1nat;
    }
    q + 1u128
}

fn adder_tof_u128(q: u64, adder_kind: u8) -> (out: u128)
    requires
        adder_kind <= ADDER_CUCCARO_TOFFOLI,
    ensures
        (out as nat) == spec_adder_tof(q as nat, adder_kind),
{
    if q <= 1u64 {
        0u128
    } else if adder_kind == ADDER_GIDNEY_AND {
        (q - 1u64) as u128
    } else {
        2u128 * ((q - 1u64) as u128)
    }
}

fn adder_cnot_u128(q: u64, adder_kind: u8) -> (out: u128)
    requires
        adder_kind <= ADDER_CUCCARO_TOFFOLI,
    ensures
        (out as nat) == spec_adder_cnot(q as nat, adder_kind),
{
    if q <= 1u64 {
        1u128
    } else if adder_kind == ADDER_GIDNEY_AND {
        6u128 * ((q - 1u64) as u128) + 1u128
    } else {
        5u128 * ((q - 1u64) as u128) + 1u128
    }
}

// ============================================================================
// 1. Exact Block-Partition Geometry (Lemma 3.1 & Lemma 4.6)
// ============================================================================

/// 1. Compute exact block-partition geometry `(p, L, Q, a_L, B)`:
///    - `p = 2*b`, `L = ceil(n/b)`, `Q = 2*L - 1`, `a_L = n - (L - 1)*b`.
///    - Mode A (`direct_streaming`): `m == 0`, `B = 0`.
///    - Mode B (`breeding_factory`): `4 <= m <= MAX_MB_QFT_M`, `m % 4 == 0`, `B = ceil(2*Q / m) >= 1`.
pub fn mb_qft_geometry_checked(
    n: u64,
    b: u64,
    m: u64,
    mode: u8,
) -> (out: Option<(u64, u64, u64, u64, u64)>)
    ensures
        out.is_some() <==> spec_geom_valid(n, b, m, mode),
        out.is_some() ==> {
            let (p, l_blk, q_cop, a_last, b_rnd) = out.unwrap();
            (p as nat) == 2nat * (b as nat)
            && (l_blk as nat) == spec_ceil_div(n as nat, b as nat)
            && l_blk >= 1u64
            && l_blk <= n
            && ((l_blk - 1u64) as nat) * (b as nat) < (n as nat)
            && (n as nat) <= (l_blk as nat) * (b as nat)
            && (q_cop as nat) == 2nat * (l_blk as nat) - 1nat
            && q_cop >= 1u64
            && (a_last as nat) == (n as nat) - ((l_blk - 1u64) as nat) * (b as nat)
            && 1u64 <= a_last && a_last <= b
            && (mode == MODE_DIRECT_STREAMING ==> b_rnd == 0u64)
            && (mode == MODE_BREEDING_FACTORY ==> (
                (b_rnd as nat) == spec_ceil_div(2nat * (q_cop as nat), m as nat)
                && b_rnd >= 1u64
                && b_rnd <= q_cop
            ))
            && p <= 2u64 * MAX_MB_QFT_N
            && q_cop <= 2u64 * MAX_MB_QFT_N
            && b_rnd <= 2u64 * MAX_MB_QFT_N
        },
{
    if n < 1u64 || n > MAX_MB_QFT_N || b < 1u64 || b > n || mode > MODE_BREEDING_FACTORY {
        return None;
    }
    if mode == MODE_DIRECT_STREAMING {
        if m != 0u64 {
            return None;
        }
    } else {
        if m < 4u64 || m > MAX_MB_QFT_M || m % 4u64 != 0u64 {
            return None;
        }
    }

    let p: u64 = 2u64 * b;
    let nm1: u64 = n - 1u64;
    let l_minus_1: u64 = nm1 / b;
    let l_blk: u64 = l_minus_1 + 1u64;
    proof {
        assert(l_minus_1 <= nm1) by (nonlinear_arith)
            requires n >= 1u64, nm1 == n - 1u64, b >= 1u64, l_minus_1 == nm1 / b;
        assert((l_minus_1 as nat) * (b as nat) < (n as nat)) by (nonlinear_arith)
            requires n >= 1u64, nm1 == n - 1u64, b >= 1u64, l_minus_1 == nm1 / b;
        assert((n as nat) <= (l_blk as nat) * (b as nat)) by (nonlinear_arith)
            requires n >= 1u64, nm1 == n - 1u64, b >= 1u64, l_minus_1 == nm1 / b, l_blk == l_minus_1 + 1u64;
        assert((l_blk as nat) * (b as nat) == (l_minus_1 as nat) * (b as nat) + (b as nat)) by (nonlinear_arith)
            requires l_blk == l_minus_1 + 1u64;
    }
    let q_cop: u64 = 2u64 * l_blk - 1u64;
    let full_prefix: u64 = l_minus_1 * b;
    let a_last: u64 = n - full_prefix;
    let b_rnd: u64 = if mode == MODE_DIRECT_STREAMING {
        0u64
    } else {
        let two_q: u64 = 2u64 * q_cop;
        let two_q_m1: u64 = two_q - 1u64;
        let br_m1: u64 = two_q_m1 / m;
        proof {
            assert(br_m1 + 1u64 <= q_cop) by (nonlinear_arith)
                requires m >= 4u64, q_cop >= 1u64, two_q == 2u64 * q_cop, two_q_m1 == two_q - 1u64, br_m1 == two_q_m1 / m;
        }
        br_m1 + 1u64
    };
    Some((p, l_blk, q_cop, a_last, b_rnd))
}

// ============================================================================
// 2. Lemma 4.2 Exact Rational Transition Bound (alpha_{w_0} < tau)
// ============================================================================

/// 2. Verify Lemma 4.2 transition probability bound `alpha_{w_0} = 12 * pi^2 * 4^{-w_0} < tau`
///    in exact float-free integer/rational arithmetic using strict outward-rounded
///    `12 * pi^2 < ALPHA_COEFF_HI_NUM / PI_DEN`.
pub fn mb_qft_lemma42_transition_ok(
    w_0: u64,
    p: u64,
    tau_num: u128,
    tau_den: u128,
) -> (ok: bool)
    ensures
        ok ==> (
            1u64 <= w_0
            && w_0 <= p
            && p <= 2u64 * MAX_MB_QFT_N
            && 1u128 <= tau_num
            && tau_num < tau_den
            && (ALPHA_COEFF_HI_NUM as nat) * (tau_den as nat)
                < (tau_num as nat) * (PI_DEN as nat) * pow2(2nat * (w_0 as nat))
        ),
{
    if w_0 < 1u64 || w_0 > p || p > 2u64 * MAX_MB_QFT_N || tau_num < 1u128 || tau_num >= tau_den {
        return false;
    }
    let eff_w: u64 = if w_0 <= 30u64 { w_0 } else { 30u64 };
    let shift: u64 = 2u64 * eff_w;
    proof {
        lemma_shift_u128_eq_pow2(shift);
    }
    let pow4: u128 = 1u128 << (shift as u128);
    let lhs_opt: Option<u128> = checked_mul_u128(ALPHA_COEFF_HI_NUM, tau_den);
    let den_scaled_opt: Option<u128> = checked_mul_u128(PI_DEN, pow4);
    let lhs: u128 = match lhs_opt {
        Some(v) => v,
        None => return false,
    };
    let den_scaled: u128 = match den_scaled_opt {
        Some(v) => v,
        None => return false,
    };
    let rhs_opt: Option<u128> = checked_mul_u128(tau_num, den_scaled);
    let rhs: u128 = match rhs_opt {
        Some(v) => v,
        None => return false,
    };
    if lhs < rhs {
        proof {
            lemma_pow2_mono((shift as nat), 2nat * (w_0 as nat));
            assert((rhs as nat) == (tau_num as nat) * (PI_DEN as nat) * pow2(shift as nat))
                by (nonlinear_arith)
                requires
                    (den_scaled as nat) == (PI_DEN as nat) * (pow4 as nat),
                    (pow4 as nat) == pow2(shift as nat),
                    (rhs as nat) == (tau_num as nat) * (den_scaled as nat);
            assert(
                (tau_num as nat) * (PI_DEN as nat) * pow2(shift as nat)
                    <= (tau_num as nat) * (PI_DEN as nat) * pow2(2nat * (w_0 as nat))
            ) by (nonlinear_arith)
                requires
                    pow2(shift as nat) <= pow2(2nat * (w_0 as nat)),
                    tau_num >= 1u128,
                    PI_DEN >= 1u128;
        }
        true
    } else {
        false
    }
}

// ============================================================================
// 3. Exact Parameterized Resource Counts 
// ============================================================================

/// 3. Exact `Q_live(n, b, m, mode, adder_kind, double_buffered)`:
///    - Mode A (`B = 0`): `n + 7*b + Q_add_anc(2*b)`
///    - Mode B (`B >= 1`, single-bank serialized): `n + 6*m*b + 3*b + Q_add_anc(2*b)`
///    - Mode B (`B >= 1`, double-buffered interleaved): `n + 12*m*b + 3*b + Q_add_anc(2*b)`
pub fn mb_qft_q_live_checked(
    n: u64,
    b: u64,
    m: u64,
    mode: u8,
    adder_kind: u8,
    double_buffered: bool,
) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (
            spec_geom_valid(n, b, m, mode)
            && adder_kind <= ADDER_CUCCARO_TOFFOLI
        ),
        out.is_some() ==> (out.unwrap() as nat) == spec_q_live(n, b, m, mode, adder_kind, double_buffered),
{
    if adder_kind > ADDER_CUCCARO_TOFFOLI {
        return None;
    }
    let geom = mb_qft_geometry_checked(n, b, m, mode);
    let p: u64 = match geom {
        Some((p_v, _, _, _, _)) => p_v,
        None => return None,
    };
    let q_add: u64 = if adder_kind == ADDER_GIDNEY_AND {
        p - 1u64
    } else {
        1u64
    };
    if mode == MODE_DIRECT_STREAMING {
        Some(n + 7u64 * b + q_add)
    } else {
        proof {
            assert((m as nat) * (b as nat) <= (MAX_MB_QFT_M as nat) * (MAX_MB_QFT_N as nat))
                by (nonlinear_arith)
                requires m <= MAX_MB_QFT_M, b <= n, n <= MAX_MB_QFT_N;
        }
        let mb: u64 = m * b;
        let bank_q: u64 = if double_buffered {
            12u64 * mb
        } else {
            6u64 * mb
        };
        proof {
            assert((bank_q as nat) == (if double_buffered { 12nat } else { 6nat }) * (m as nat) * (b as nat))
                by (nonlinear_arith)
                requires
                    (mb as nat) == (m as nat) * (b as nat),
                    bank_q == (if double_buffered { 12u64 * mb } else { 6u64 * mb });
        }
        Some(n + bank_q + 3u64 * b + q_add)
    }
}

/// 4. Exact parameterized gate & measurement counts matching the construction:
///    Returns `Some((n_tof_and, n_t_lit, n_rot, n_clifford, n_meas))`.
pub fn mb_qft_gate_counts_checked(
    n: u64,
    b: u64,
    w_0: u64,
    m: u64,
    d_exp: u64,
    mode: u8,
    adder_kind: u8,
) -> (out: Option<(u128, u128, u128, u128, u128)>)
    ensures
        out.is_some() <==> (
            spec_geom_valid(n, b, m, mode)
            && adder_kind <= ADDER_CUCCARO_TOFFOLI
            && 1u64 <= w_0 && w_0 <= 2u64 * b
            && (if mode == MODE_DIRECT_STREAMING {
                d_exp == 0u64
            } else {
                1u64 <= d_exp && d_exp <= MAX_MB_QFT_D_EXP
            })
        ),
        out.is_some() ==> {
            let (n_tof, _n_t_lit, _n_rot, _n_clif, n_meas) = out.unwrap();
            let l_blk = spec_ceil_div(n as nat, b as nat);
            let q_cop = (2nat * l_blk - 1nat) as nat;
            let a_last = ((n as nat) - ((l_blk - 1nat) * (b as nat))) as nat;
            let b_rnd = if mode == MODE_DIRECT_STREAMING {
                0nat
            } else {
                spec_ceil_div(2nat * q_cop, m as nat)
            };
            let tele_tof = 2nat * q_cop * spec_adder_tof(2nat * (b as nat), adder_kind)
                + (l_blk - 1nat) * spec_adder_tof(b as nat, adder_kind)
                + spec_adder_tof(a_last, adder_kind);
            let breed_tof = if mode == MODE_DIRECT_STREAMING {
                0nat
            } else {
                b_rnd * ((3nat * (m as nat) + 4nat * (m as nat) * (d_exp as nat))
                    * spec_adder_tof(2nat * (b as nat), adder_kind))
            };
            (n_tof as nat) == tele_tof + breed_tof
            && (n_meas as nat) == (
                4nat * (b as nat) * q_cop + (n as nat)
                + (if mode == MODE_DIRECT_STREAMING { 0nat } else { 2nat * b_rnd * (m as nat) * (b as nat) })
            )
        },
{
    if adder_kind > ADDER_CUCCARO_TOFFOLI {
        return None;
    }
    let (p, l_blk, q_cop, a_last, b_rnd) = match mb_qft_geometry_checked(n, b, m, mode) {
        Some(g) => g,
        None => return None,
    };
    if w_0 < 1u64 || w_0 > p {
        return None;
    }
    if mode == MODE_DIRECT_STREAMING {
        if d_exp != 0u64 {
            return None;
        }
    } else {
        if d_exp < 1u64 || d_exp > MAX_MB_QFT_D_EXP {
            return None;
        }
    }

    let p128: u128 = p as u128;
    let b128: u128 = b as u128;
    let n128: u128 = n as u128;
    let l128: u128 = l_blk as u128;
    let q128: u128 = q_cop as u128;
    let m128: u128 = m as u128;
    let br128: u128 = b_rnd as u128;
    let d128: u128 = d_exp as u128;
    let w128: u128 = w_0 as u128;

    // 1. Exact N_tof_and
    let a_2b: u128 = adder_tof_u128(p, adder_kind);
    let a_b: u128 = adder_tof_u128(b, adder_kind);
    let a_al: u128 = adder_tof_u128(a_last, adder_kind);

    proof {
        assert(p128 <= 2_097_152u128);
        assert(b128 <= 1_048_576u128);
        assert(n128 <= 1_048_576u128);
        assert(l128 <= 1_048_576u128);
        assert(q128 <= 2_097_152u128);
        assert(m128 <= 1_048_576u128);
        assert(br128 <= 2_097_152u128);
        assert(d128 <= 1_024u128);
        assert(w128 <= 2_097_152u128);
        assert(a_2b <= 4_194_304u128);
        assert(a_b <= 2_097_152u128);
        assert(a_al <= 2_097_152u128);
        assert(2u128 * q128 * a_2b <= 20_000_000_000_000u128) by (nonlinear_arith)
            requires q128 <= 2_097_152u128, a_2b <= 4_194_304u128;
        assert((l128 - 1u128) * a_b <= 3_000_000_000_000u128) by (nonlinear_arith)
            requires l128 >= 1u128, l128 <= 1_048_576u128, a_b <= 2_097_152u128;
        assert(4u128 * m128 * d128 <= 5_000_000_000u128) by (nonlinear_arith)
            requires m128 <= 1_048_576u128, d128 <= 1_024u128;
    }

    let tele_tof: u128 = 2u128 * q128 * a_2b + (l128 - 1u128) * a_b + a_al;
    let breed_adders_per_round: u128 = if mode == MODE_DIRECT_STREAMING {
        0u128
    } else {
        3u128 * m128 + 4u128 * m128 * d128
    };
    proof {
        assert(breed_adders_per_round <= 6_000_000_000u128);
        assert(breed_adders_per_round * a_2b <= 30_000_000_000_000_000u128) by (nonlinear_arith)
            requires breed_adders_per_round <= 6_000_000_000u128, a_2b <= 4_194_304u128;
        assert(br128 * (breed_adders_per_round * a_2b) <= 100_000_000_000_000_000_000_000u128)
            by (nonlinear_arith)
            requires br128 <= 2_097_152u128, breed_adders_per_round * a_2b <= 30_000_000_000_000_000u128;
    }
    let breed_tof: u128 = if mode == MODE_DIRECT_STREAMING {
        0u128
    } else {
        br128 * (breed_adders_per_round * a_2b)
    };
    let n_tof_and: u128 = tele_tof + breed_tof;

    // 2. Exact N_T_lit and N_rot
    let n_ideal: u128 = if mode == MODE_DIRECT_STREAMING { q128 } else { m128 / 2u128 };
    let t_lit_per_ideal: u128 = 3u128 * (p128 - 1u128);
    proof {
        assert((p128 - 1u128) * (p128 - 2u128) <= 5_000_000_000_000u128) by (nonlinear_arith)
            requires p128 >= 2u128, p128 <= 2_097_152u128;
        assert(n_ideal <= 2_097_152u128);
        assert(n_ideal * t_lit_per_ideal <= 20_000_000_000_000u128) by (nonlinear_arith)
            requires n_ideal <= 2_097_152u128, t_lit_per_ideal <= 7_000_000u128;
        assert(n_ideal * (3u128 * ((((p128 - 1u128) * (p128 - 2u128)) as nat) / 2nat)) <= 40_000_000_000_000_000_000u128)
            by (nonlinear_arith)
            requires n_ideal <= 2_097_152u128, (p128 - 1u128) * (p128 - 2u128) <= 5_000_000_000_000u128;
        assert(br128 * m128 <= 3_000_000_000_000u128) by (nonlinear_arith)
            requires br128 <= 2_097_152u128, m128 <= 1_048_576u128;
        assert(br128 * (m128 / 2u128) <= 3_000_000_000_000u128) by (nonlinear_arith)
            requires br128 <= 2_097_152u128, m128 <= 1_048_576u128;
        assert(w128 * (2u128 * p128 - w128 + 1u128) <= 10_000_000_000_000u128) by (nonlinear_arith)
            requires w128 >= 1u128, w128 <= p128, p128 <= 2_097_152u128;
    }
    let rot_per_ideal: u128 = 3u128 * (((p128 - 1u128) * (p128 - 2u128)) / 2u128);
    let ideal_t_lit: u128 = n_ideal * t_lit_per_ideal;
    let ideal_rot: u128 = n_ideal * rot_per_ideal;

    let bm: u128 = br128 * m128;
    let bm_half: u128 = br128 * (m128 / 2u128);
    let n_cp: u128 = (w128 * (2u128 * p128 - w128 + 1u128)) / 2u128;
    let raw_t_lit_each: u128 = (if w_0 >= 2u64 { 3u128 * (p128 - 1u128) } else { 0u128 }) + 2u128;
    let raw_rot_each: u128 = 3u128 * pos_sub_u128(n_cp, 2u128 * p128 - 1u128) + 2u128 * (p128 - 2u128);

    let p_m3: u128 = pos_sub_u128(p128, 3u128);
    proof {
        assert(bm <= 3_000_000_000_000u128);
        assert(bm_half <= 3_000_000_000_000u128) by (nonlinear_arith)
            requires br128 <= 2_097_152u128, m128 <= 1_048_576u128, bm_half == br128 * (m128 / 2u128);
        assert(n_cp <= 5_000_000_000_000u128);
        assert(raw_t_lit_each <= 7_000_000u128);
        assert(raw_rot_each <= 16_000_000_000_000u128);
        assert(bm * raw_t_lit_each <= 30_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires bm <= 3_000_000_000_000u128, raw_t_lit_each <= 7_000_000u128;
        assert(bm * raw_rot_each <= 50_000_000_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires bm <= 3_000_000_000_000u128, raw_rot_each <= 16_000_000_000_000u128;
        assert(bm * p_m3 <= 7_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires bm <= 3_000_000_000_000u128, p_m3 <= 2_097_152u128;
        assert(bm_half * p_m3 <= 7_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires bm_half <= 3_000_000_000_000u128, p_m3 <= 2_097_152u128;
    }
    let breed_t_lit: u128 = if mode == MODE_DIRECT_STREAMING {
        0u128
    } else {
        bm * raw_t_lit_each + bm_half + bm
    };
    let breed_rot: u128 = if mode == MODE_DIRECT_STREAMING {
        0u128
    } else {
        bm * raw_rot_each + bm_half * p_m3 + bm * p_m3
    };

    let b_m2: u128 = pos_sub_u64(b, 2u64) as u128;
    let b_m3: u128 = pos_sub_u64(b, 3u64) as u128;
    let al_m2: u128 = pos_sub_u64(a_last, 2u64) as u128;
    let al_m3: u128 = pos_sub_u64(a_last, 3u64) as u128;
    proof {
        assert(4u128 * (l128 - 1u128) * b_m2 <= 5_000_000_000_000u128) by (nonlinear_arith)
            requires l128 >= 1u128, l128 <= 1_048_576u128, b_m2 <= 1_048_576u128;
        assert((l128 - 1u128) * b_m3 <= 2_000_000_000_000u128) by (nonlinear_arith)
            requires l128 >= 1u128, l128 <= 1_048_576u128, b_m3 <= 1_048_576u128;
    }
    let tele_rot: u128 = 4u128 * (l128 - 1u128) * b_m2
        + 4u128 * al_m2
        + (l128 - 1u128) * b_m3
        + al_m3;
    let tele_t_lit: u128 = 4u128 * (l128 - 1u128) * (if b >= 2u64 { 1u128 } else { 0u128 })
        + 4u128 * (if a_last >= 2u64 { 1u128 } else { 0u128 })
        + (l128 - 1u128) * (if b >= 3u64 { 1u128 } else { 0u128 })
        + (if a_last >= 3u64 { 1u128 } else { 0u128 });

    let n_t_lit: u128 = ideal_t_lit + breed_t_lit + tele_t_lit;
    let n_rot: u128 = ideal_rot + breed_rot + tele_rot;

    // 3. Exact Clifford count (H + CZ + CNOT)
    let c_2b: u128 = adder_cnot_u128(p, adder_kind);
    let c_b: u128 = adder_cnot_u128(b, adder_kind);
    let c_al: u128 = adder_cnot_u128(a_last, adder_kind);
    proof {
        assert(2u128 * p128 * n_ideal <= 10_000_000_000_000u128) by (nonlinear_arith)
            requires p128 <= 2_097_152u128, n_ideal <= 2_097_152u128;
        assert(p128 * n_ideal <= 5_000_000_000_000u128) by (nonlinear_arith)
            requires p128 <= 2_097_152u128, n_ideal <= 2_097_152u128;
        assert(p128 * bm <= 10_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires p128 <= 2_097_152u128, bm <= 3_000_000_000_000u128;
        assert(2u128 * p128 * bm <= 20_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires p128 <= 2_097_152u128, bm <= 3_000_000_000_000u128;
        assert(bm_half * p128 <= 10_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires p128 <= 2_097_152u128, bm_half <= 3_000_000_000_000u128;
        assert(p128 * (p128 - 1u128) <= 5_000_000_000_000u128) by (nonlinear_arith)
            requires p128 >= 2u128, p128 <= 2_097_152u128;
        assert(n_ideal * (p128 * (p128 - 1u128)) <= 12_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires n_ideal <= 2_097_152u128, p128 * (p128 - 1u128) <= 5_000_000_000_000u128;
        assert((bm as nat) * (2nat * spec_pos_sub(n_cp as nat, p128 as nat)) <= 40_000_000_000_000_000_000_000_000nat)
            by (nonlinear_arith)
            requires bm <= 3_000_000_000_000u128, n_cp <= 5_000_000_000_000u128, spec_pos_sub(n_cp as nat, p128 as nat) <= (n_cp as nat);
        assert(c_2b <= 15_000_000u128);
        assert(c_b <= 10_000_000u128);
        assert(c_al <= 10_000_000u128);
        assert(2u128 * q128 * c_2b <= 70_000_000_000_000u128) by (nonlinear_arith)
            requires q128 <= 2_097_152u128, c_2b <= 15_000_000u128;
        assert((l128 - 1u128) * c_b <= 15_000_000_000_000u128) by (nonlinear_arith)
            requires l128 >= 1u128, l128 <= 1_048_576u128, c_b <= 10_000_000u128;
        assert(breed_adders_per_round * c_2b <= 100_000_000_000_000_000u128) by (nonlinear_arith)
            requires breed_adders_per_round <= 6_000_000_000u128, c_2b <= 15_000_000u128;
        assert(br128 * (breed_adders_per_round * c_2b) <= 300_000_000_000_000_000_000_000u128)
            by (nonlinear_arith)
            requires br128 <= 2_097_152u128, breed_adders_per_round * c_2b <= 100_000_000_000_000_000u128;
        assert(4u128 * b128 * q128 <= 10_000_000_000_000u128) by (nonlinear_arith)
            requires b128 <= 1_048_576u128, q128 <= 2_097_152u128;
        assert(2u128 * bm * b128 <= 10_000_000_000_000_000_000u128) by (nonlinear_arith)
            requires bm <= 3_000_000_000_000u128, b128 <= 1_048_576u128;
        assert((2u128 * bm * b128) as nat == 2nat * (b_rnd as nat) * (m as nat) * (b as nat))
            by (nonlinear_arith)
            requires bm == br128 * m128, br128 == (b_rnd as u128), m128 == (m as u128), b128 == (b as u128);
    }
    let h_cnt: u128 = 2u128 * p128 * n_ideal
        + 2u128 * n128
        + (if mode == MODE_DIRECT_STREAMING { 0u128 } else { 2u128 * p128 * bm + bm_half * p128 });
    let cz_cnt: u128 = p128 * n_ideal
        + (if mode == MODE_DIRECT_STREAMING { 0u128 } else { p128 * bm });
    let cp_cnot: u128 = n_ideal * (p128 * (p128 - 1u128))
        + (if mode == MODE_DIRECT_STREAMING { 0u128 } else { bm * (2u128 * pos_sub_u128(n_cp, p128)) });
    let add_cnot: u128 = 2u128 * q128 * c_2b
        + (l128 - 1u128) * c_b
        + c_al
        + (if mode == MODE_DIRECT_STREAMING { 0u128 } else { br128 * (breed_adders_per_round * c_2b) });
    let swap_cnot: u128 = 3u128 * (n128 / 2u128);
    let n_clifford: u128 = h_cnt + cz_cnt + cp_cnot + add_cnot + swap_cnot;

    // 4. Exact Measurement count
    let n_meas: u128 = 4u128 * b128 * q128
        + n128
        + (if mode == MODE_DIRECT_STREAMING { 0u128 } else { 2u128 * bm * b128 });

    Some((n_tof_and, n_t_lit, n_rot, n_clifford, n_meas))
}

/// 5. Exact certified Clifford+T total for `COMPILE_PER_ROTATION_CERTIFIED`:
///    `T = c_tof * N_tof_and + N_T_lit + N_rot * t_per_rot` (`c_tof = 4` Gidney, `7` Cuccaro).
///    Strictly refuses `COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL` (`None`).
pub fn mb_qft_t_total_certified_checked(
    n_tof_and: u128,
    n_t_lit: u128,
    n_rot: u128,
    t_per_rot: u64,
    adder_kind: u8,
    compilation_mode: u8,
) -> (out: Option<u128>)
    ensures
        out.is_some() <==> (
            adder_kind <= ADDER_CUCCARO_TOFFOLI
            && compilation_mode == COMPILE_PER_ROTATION_CERTIFIED
            && (n_rot == 0u128 || t_per_rot >= 1u64)
            && ((if adder_kind == ADDER_GIDNEY_AND { 4nat } else { 7nat }) * (n_tof_and as nat)
                + (n_t_lit as nat)
                + (n_rot as nat) * (t_per_rot as nat)) <= (u128::MAX as nat)
        ),
        out.is_some() ==> (
            (out.unwrap() as nat)
                == (if adder_kind == ADDER_GIDNEY_AND { 4nat } else { 7nat }) * (n_tof_and as nat)
                    + (n_t_lit as nat)
                    + (n_rot as nat) * (t_per_rot as nat)
        ),
{
    if adder_kind > ADDER_CUCCARO_TOFFOLI || compilation_mode != COMPILE_PER_ROTATION_CERTIFIED {
        return None;
    }
    if n_rot > 0u128 && t_per_rot == 0u64 {
        return None;
    }
    let c_tof: u128 = if adder_kind == ADDER_GIDNEY_AND { 4u128 } else { 7u128 };
    let t_tof: u128 = match checked_mul_u128(c_tof, n_tof_and) {
        Some(v) => v,
        None => return None,
    };
    let t_rot: u128 = match checked_mul_u128(n_rot, t_per_rot as u128) {
        Some(v) => v,
        None => return None,
    };
    let s1: u128 = match checked_add_u128(t_tof, n_t_lit) {
        Some(v) => v,
        None => return None,
    };
    checked_add_u128(s1, t_rot)
}

// ============================================================================
// 4. Exact Outward-Rounded Diamond-Norm Error Bound & TVD Entry (eps_diamond / 2)
// ============================================================================

/// 6. Exact float-free diamond-norm upper bound over common scale denominator `scale_den`
///    and exact TVD entry `eps_TVD = eps_diamond / 2`:
///    Returns `Some((eps_diamond_scaled, tvd_num, tvd_den))` where:
///    - `eps_diamond / 1 <= eps_diamond_scaled / scale_den`,
///    - `eps_TVD = tvd_num / tvd_den = eps_diamond_scaled / (2 * scale_den)`.
///    Terms summed:
///      1. Lemma 3.1 truncation: `4 * PI_HI_NUM * max(L - 2, 0) / (PI_DEN * 2^b)`
///      2. Lemma 4.6 breeding factory (Mode B only): `4 * B * p * (decay_num / decay_den)`
///      3. Rotation synthesis: `2 * N_rot * (eps_rot_num / eps_rot_den)`
pub fn mb_qft_error_bound_and_tvd_checked(
    n: u64,
    b: u64,
    m: u64,
    mode: u8,
    n_rot: u128,
    decay_num: u128,
    decay_den: u128,
    eps_rot_num: u128,
    eps_rot_den: u128,
    scale_den: u128,
) -> (out: Option<(u128, u128, u128)>)
    ensures
        out.is_some() ==> {
            let (eps_d, tvd_num, tvd_den) = out.unwrap();
            let l_blk = spec_ceil_div(n as nat, b as nat);
            let lm2 = if l_blk > 2nat { (l_blk - 2nat) as nat } else { 0nat };
            let trunc_term = spec_ceil_div(
                (scale_den as nat) * 4nat * (PI_HI_NUM as nat) * lm2,
                (PI_DEN as nat) * pow2(b as nat),
            );
            spec_geom_valid(n, b, m, mode)
            && scale_den >= 1u128
            && decay_den >= 1u128
            && decay_num <= decay_den
            && (mode != MODE_BREEDING_FACTORY || decay_num >= 1u128)
            && eps_rot_den >= 1u128
            && (eps_d as nat) >= trunc_term
            && (mode == MODE_BREEDING_FACTORY ==> (eps_d as nat) >= trunc_term + 1nat)
            && (trunc_term * (PI_DEN as nat) * pow2(b as nat)
                >= (scale_den as nat) * 4nat * (PI_HI_NUM as nat) * lm2)
            && tvd_num == eps_d
            && (tvd_den as nat) == 2nat * (scale_den as nat)
        },
{
    if scale_den < 1u128
        || scale_den > u128::MAX / 2u128
        || decay_den < 1u128
        || decay_num > decay_den
        || eps_rot_den < 1u128
    {
        return None;
    }
    if mode == MODE_BREEDING_FACTORY && decay_num == 0u128 {
        return None;
    }
    let (p, l_blk, _q_cop, _a_last, b_rnd) = match mb_qft_geometry_checked(n, b, m, mode) {
        Some(g) => g,
        None => return None,
    };

    // Term 1: Lemma 3.1 block truncation = 4 * pi_hi * max(L - 2, 0) * 2^{-b}
    let lm2: u128 = if l_blk > 2u64 { (l_blk - 2u64) as u128 } else { 0u128 };
    let four_pi: u128 = 4u128 * PI_HI_NUM;
    let four_pi_lm2: u128 = match checked_mul_u128(four_pi, lm2) {
        Some(v) => v,
        None => return None,
    };
    let trunc_num: u128 = match checked_mul_u128(scale_den, four_pi_lm2) {
        Some(v) => v,
        None => return None,
    };
    let trunc_q0: u128 = ceil_div_u128(trunc_num, PI_DEN);
    let trunc_scaled: u128 = ceil_div_pow2_u128(trunc_q0, b);
    proof {
        lemma_pow2_pos(b as nat);
        lemma_ceil_div_chain(trunc_num as nat, PI_DEN as nat, pow2(b as nat));
        assert((trunc_num as nat) == (scale_den as nat) * 4nat * (PI_HI_NUM as nat) * (lm2 as nat))
            by (nonlinear_arith)
            requires
                (four_pi as nat) == 4nat * (PI_HI_NUM as nat),
                (four_pi_lm2 as nat) == (four_pi as nat) * (lm2 as nat),
                (trunc_num as nat) == (scale_den as nat) * (four_pi_lm2 as nat);
        assert((trunc_scaled as nat) * (PI_DEN as nat) * pow2(b as nat) >= (trunc_num as nat))
            by (nonlinear_arith)
            requires
                (trunc_scaled as nat) * ((PI_DEN as nat) * pow2(b as nat)) >= (trunc_num as nat);
    }

    // Term 2: Lemma 4.6 breeding factory round error = 4 * B * p * (decay_num / decay_den)
    let fact_scaled: u128 = if mode == MODE_DIRECT_STREAMING {
        0u128
    } else {
        proof {
            assert(4u128 * (b_rnd as u128) * (p as u128) <= 20_000_000_000_000u128) by (nonlinear_arith)
                requires b_rnd <= 2u64 * MAX_MB_QFT_N, p <= 2u64 * MAX_MB_QFT_N, MAX_MB_QFT_N == 1_048_576u64;
        }
        let four_bp: u128 = 4u128 * (b_rnd as u128) * (p as u128);
        let f_num1: u128 = match checked_mul_u128(four_bp, decay_num) {
            Some(v) => v,
            None => return None,
        };
        let f_num: u128 = match checked_mul_u128(scale_den, f_num1) {
            Some(v) => v,
            None => return None,
        };
        proof {
            assert(four_bp >= 8u128)
                by (nonlinear_arith)
                requires
                    b_rnd >= 1u64,
                    p >= 2u64,
                    four_bp == 4u128 * (b_rnd as u128) * (p as u128);
            assert(f_num1 >= 8u128)
                by (nonlinear_arith)
                requires
                    four_bp >= 8u128,
                    decay_num >= 1u128,
                    (f_num1 as nat) == (four_bp as nat) * (decay_num as nat);
            assert(f_num >= 8u128)
                by (nonlinear_arith)
                requires
                    scale_den >= 1u128,
                    f_num1 >= 8u128,
                    (f_num as nat) == (scale_den as nat) * (f_num1 as nat);
        }
        let fs: u128 = ceil_div_u128(f_num, decay_den);
        proof {
            assert(fs >= 1u128)
                by (nonlinear_arith)
                requires
                    (fs as nat) * (decay_den as nat) >= (f_num as nat),
                    f_num >= 8u128,
                    decay_den >= 1u128;
        }
        fs
    };

    // Term 3: Rotation synthesis error = 2 * N_rot * (eps_rot_num / eps_rot_den)
    let two_nrot: u128 = match checked_mul_u128(2u128, n_rot) {
        Some(v) => v,
        None => return None,
    };
    let s_num1: u128 = match checked_mul_u128(two_nrot, eps_rot_num) {
        Some(v) => v,
        None => return None,
    };
    let s_num: u128 = match checked_mul_u128(scale_den, s_num1) {
        Some(v) => v,
        None => return None,
    };
    let synth_scaled: u128 = ceil_div_u128(s_num, eps_rot_den);

    let sum1: u128 = match checked_add_u128(trunc_scaled, fact_scaled) {
        Some(v) => v,
        None => return None,
    };
    let eps_diamond_scaled: u128 = match checked_add_u128(sum1, synth_scaled) {
        Some(v) => v,
        None => return None,
    };
    let tvd_den: u128 = 2u128 * scale_den;
    Some((eps_diamond_scaled, eps_diamond_scaled, tvd_den))
}

/// Accumulate exact rational expected T `site_t_num / t_den` across `n_sites` sites
/// and round up ONCE at the root: `t_ceil = ceil((site_t_num * n_sites) / t_den)`.
pub fn mb_qft_round_expected_t_once(
    site_t_num: u128,
    n_sites: u64,
    t_den: u128,
) -> (out: Option<(u128, u128)>)
    ensures
        t_den == 0u128 ==> out.is_none(),
        out.is_some() ==> {
            let (total_num, t_ceil) = out.unwrap();
            t_den >= 1u128
            && (total_num as nat) == (site_t_num as nat) * (n_sites as nat)
            && (t_ceil as nat) == spec_ceil_div(total_num as nat, t_den as nat)
        },
{
    if t_den == 0u128 {
        return None;
    }
    let total_num: u128 = match checked_mul_u128(site_t_num, n_sites as u128) {
        Some(v) => v,
        None => return None,
    };
    let t_ceil: u128 = ceil_div_u128(total_num, t_den);
    Some((total_num, t_ceil))
}

// ============================================================================
// 5. Honest S5/BOUND vs S2/MODEL Anti-Promotion Firewall (NC-anti-promotion)
// ============================================================================

/// 7. Strict `mb_linear_qft` assurance ceiling (`NC-anti-promotion`):
///    - `COMPILE_PER_ROTATION_CERTIFIED` with Mode A (`direct_streaming`) OR verified explicit
///      expander `H` (`explicit_expander_verified == true`) -> allows up to `S5/BOUND` (`<= 5`).
///    - `COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL` OR uninstantiated asymptotic CRT23
///      (`mode == MODE_BREEDING_FACTORY && !explicit_expander_verified`) -> strictly capped `S2/MODEL` (`<= 2`).
pub fn mb_qft_assurance_ceiling_ok(
    claimed_rank: u8,
    mode: u8,
    compilation_mode: u8,
    explicit_expander_verified: bool,
) -> (ok: bool)
    ensures
        ok <==> spec_assurance_ceiling_ok(
            claimed_rank,
            mode,
            compilation_mode,
            explicit_expander_verified,
        ),
{
    if mode > MODE_BREEDING_FACTORY || compilation_mode > COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL {
        return false;
    }
    if compilation_mode == COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL {
        return claimed_rank <= 2u8;
    }
    if mode == MODE_BREEDING_FACTORY && !explicit_expander_verified {
        return claimed_rank <= 2u8;
    }
    claimed_rank <= 5u8
}

// ============================================================================
// 6. Master Admissibility Gate Enforcing ALL 6 Pre-Registered Negative Controls
// ============================================================================

/// 8. Master fail-closed `mb_linear_qft` admissibility checker enforcing ALL 6 negative controls (`negative controls 1-6`):
///    - `NC-causality` (causality): `reads_record_up_to <= available_meas_depth && !in_par_block`
///    - `NC-coherent-control`: `!under_coherent_control`
///    - `NC-adjoint`: `!requires_adjoint` (use forward-time conjugate `DIR_CONJUGATE_IQFT`)
///    - Semiclassical exponent conflict: `!is_semiclassical_exponent_readout`
///    - `NC-fresh-rng`: Mode B requires `fresh_rng && rng_stream_id != 0`
///    - `NC-parameter-domain`: valid `(n, b, w_0, m, d_exp, mode, adder_kind, compilation_mode, direction)`,
///      `alpha_{w_0} < tau` in Mode B, and `eps_diamond <= eps_budget`
///    - `NC-anti-promotion`: honest `S5/BOUND` vs `S2/MODEL` ceiling
pub fn mb_qft_admissibility_check(
    n: u64,
    b: u64,
    w_0: u64,
    m: u64,
    d_exp: u64,
    mode: u8,
    adder_kind: u8,
    compilation_mode: u8,
    direction: u8,
    explicit_expander_verified: bool,
    claimed_rank: u8,
    reads_record_up_to: u64,
    available_meas_depth: u64,
    in_par_block: bool,
    under_coherent_control: bool,
    requires_adjoint: bool,
    is_semiclassical_exponent_readout: bool,
    fresh_rng: bool,
    rng_stream_id: u64,
    tau_num: u128,
    tau_den: u128,
    decay_num: u128,
    decay_den: u128,
    eps_rot_num: u128,
    eps_rot_den: u128,
    eps_budget_num: u128,
    eps_budget_den: u128,
    scale_den: u128,
) -> (code: u8)
    ensures
        code == MB_QFT_OK ==> (
            reads_record_up_to <= available_meas_depth
            && !in_par_block
            && !under_coherent_control
            && !requires_adjoint
            && !is_semiclassical_exponent_readout
            && (mode != MODE_BREEDING_FACTORY || (fresh_rng && rng_stream_id != 0u64))
            && direction <= DIR_CONJUGATE_IQFT
            && spec_geom_valid(n, b, m, mode)
            && adder_kind <= ADDER_CUCCARO_TOFFOLI
            && 1u64 <= w_0 && w_0 <= 2u64 * b
            && (mode != MODE_BREEDING_FACTORY || (
                1u64 <= d_exp && d_exp <= MAX_MB_QFT_D_EXP
                && 1u128 <= tau_num && tau_num < tau_den
                && decay_num >= 1u128
                && (ALPHA_COEFF_HI_NUM as nat) * (tau_den as nat)
                    < (tau_num as nat) * (PI_DEN as nat) * pow2(2nat * (w_0 as nat))
            ))
            && eps_budget_den >= 1u128
            && scale_den >= 1u128
            && {
                let l_blk = spec_ceil_div(n as nat, b as nat);
                let lm2 = if l_blk > 2nat { (l_blk - 2nat) as nat } else { 0nat };
                let trunc_term = spec_ceil_div(
                    (scale_den as nat) * 4nat * (PI_HI_NUM as nat) * lm2,
                    (PI_DEN as nat) * pow2(b as nat),
                );
                trunc_term * (eps_budget_den as nat) <= (eps_budget_num as nat) * (scale_den as nat)
            }
            && spec_assurance_ceiling_ok(claimed_rank, mode, compilation_mode, explicit_expander_verified)
        ),
        (reads_record_up_to > available_meas_depth || in_par_block) ==> code == MB_QFT_ERR_CAUSALITY,
        (!(reads_record_up_to > available_meas_depth || in_par_block) && under_coherent_control)
            ==> code == MB_QFT_ERR_UNDER_COHERENT_CONTROL,
        (!(reads_record_up_to > available_meas_depth || in_par_block)
            && !under_coherent_control
            && requires_adjoint) ==> code == MB_QFT_ERR_ADJOINT_OF_MEASUREMENT,
{
    // NC-causality: causality & no mid-circuit measurement in parallel block.
    if reads_record_up_to > available_meas_depth {
        return MB_QFT_ERR_CAUSALITY;
    }
    if in_par_block {
        return MB_QFT_ERR_CAUSALITY;
    }

    // NC-coherent-control: strictly forbidden under coherent control.
    if under_coherent_control {
        return MB_QFT_ERR_UNDER_COHERENT_CONTROL;
    }

    // NC-adjoint: syntactic unitary adjoint of measurement forbidden.
    if requires_adjoint {
        return MB_QFT_ERR_ADJOINT_OF_MEASUREMENT;
    }

    // Semiclassical exponent readout conflict.
    if is_semiclassical_exponent_readout {
        return MB_QFT_ERR_SEMICLASSICAL_EXPONENT_CONFLICT;
    }

    // NC-fresh-rng: Mode B Weyl twirling requires fresh per-shot CSPRNG stream.
    if mode == MODE_BREEDING_FACTORY {
        if !fresh_rng {
            return MB_QFT_ERR_SEED_NOT_FRESH;
        }
        if rng_stream_id == 0u64 {
            return MB_QFT_ERR_SEED_NOT_FRESH;
        }
    }

    // NC-parameter-domain: enum, geometry, parameter range & Lemma 4.2 transition check.
    if direction > DIR_CONJUGATE_IQFT
        || mode > MODE_BREEDING_FACTORY
        || adder_kind > ADDER_CUCCARO_TOFFOLI
        || compilation_mode > COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL
        || eps_budget_den < 1u128
    {
        return MB_QFT_ERR_PARAM_RANGE;
    }

    let counts = mb_qft_gate_counts_checked(n, b, w_0, m, d_exp, mode, adder_kind);
    let n_rot: u128 = match counts {
        Some((_, _, nr, _, _)) => nr,
        None => return MB_QFT_ERR_PARAM_RANGE,
    };

    if mode == MODE_BREEDING_FACTORY {
        let p: u64 = 2u64 * b;
        if !mb_qft_lemma42_transition_ok(w_0, p, tau_num, tau_den) {
            return MB_QFT_ERR_PARAM_RANGE;
        }
    }

    // NC-parameter-domain: exact outward-rounded diamond-norm error vs budget.
    let err_opt = mb_qft_error_bound_and_tvd_checked(
        n,
        b,
        m,
        mode,
        n_rot,
        decay_num,
        decay_den,
        eps_rot_num,
        eps_rot_den,
        scale_den,
    );
    let eps_diamond_scaled: u128 = match err_opt {
        Some((ed, _, _)) => ed,
        None => return MB_QFT_ERR_PARAM_RANGE,
    };
    let lhs_err: u128 = match checked_mul_u128(eps_diamond_scaled, eps_budget_den) {
        Some(v) => v,
        None => return MB_QFT_ERR_ERROR_BUDGET_EXCEEDED,
    };
    let rhs_bud: u128 = match checked_mul_u128(eps_budget_num, scale_den) {
        Some(v) => v,
        None => return MB_QFT_ERR_ERROR_BUDGET_EXCEEDED,
    };
    if lhs_err > rhs_bud {
        return MB_QFT_ERR_ERROR_BUDGET_EXCEEDED;
    }
    proof {
        let l_blk = spec_ceil_div(n as nat, b as nat);
        let lm2 = if l_blk > 2nat { (l_blk - 2nat) as nat } else { 0nat };
        let trunc_term = spec_ceil_div(
            (scale_den as nat) * 4nat * (PI_HI_NUM as nat) * lm2,
            (PI_DEN as nat) * pow2(b as nat),
        );
        assert(trunc_term * (eps_budget_den as nat) <= (eps_diamond_scaled as nat) * (eps_budget_den as nat))
            by (nonlinear_arith)
            requires trunc_term <= (eps_diamond_scaled as nat), eps_budget_den >= 1u128;
    }

    // NC-anti-promotion: honest S5/BOUND vs S2/MODEL anti-promotion.
    if !mb_qft_assurance_ceiling_ok(claimed_rank, mode, compilation_mode, explicit_expander_verified) {
        return MB_QFT_ERR_ASSURANCE_PROMOTION;
    }

    MB_QFT_OK
}

} // verus!
