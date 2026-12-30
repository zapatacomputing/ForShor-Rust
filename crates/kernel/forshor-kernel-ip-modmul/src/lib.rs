//! Shipped Layer-1 Verus S5 Kernel: In-Place Modular Multiplication & Bridges
//! (`forshor-kernel-ip-modmul`).
//!
//! Strictly framed as in-place modular multiplication `|x> |-> |a * x mod N>`
//! in the multiplicative unit group `(Z/NZ)^x` across production bit widths
//! `n in 128..=16_384`, plus an explicit small-width witness mode `n in 2..=127`
//! (e.g. `N = 15, a = 7, a^{-1} = 13`) for concrete non-vacuity checks.
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64`, ZERO `Vec`/`HashMap`/closures/traits/erased `requires`.
//!   - Pure `vstd` leaf crate (`0` workspace dependencies), Charon/Aeneas-ready.
//!   - Zero silent clamping (no `.min()`, `.max()`, or `saturating_sub()`).
//!   - Verified by `verus --no-cheating -V spinoff-all --crate-type=lib`.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

/// Minimum bit-width for small concrete non-vacuity witnesses (e.g., `N = 15, a = 7`).
pub const MIN_WITNESS_BITS: u64 = 2u64;
/// Minimum production modulus bit-width.
pub const MIN_MODULUS_BITS: u64 = 128u64;
/// Maximum production modulus bit-width.
pub const MAX_MODULUS_BITS: u64 = 16_384u64;
/// Shared upper bound on flat register wire indices (aligned with `MAX_OP_WIDTH_BITS`).
pub const MAX_REGISTER_END: u64 = 1_048_576u64;

/// In-place modular multiplication variants.
pub const VARIANT_BEAUREGARD_PAIR: u8 = 1u8;
pub const VARIANT_DIALOG_EXACT: u8 = 2u8;
pub const VARIANT_DIALOG_APPROX: u8 = 3u8;

/// Underlying adder / phase-addition backend basis.
pub const ADDER_CUCCARO_CLEAN: u8 = 1u8;
pub const ADDER_GIDNEY_MX: u8 = 2u8;
pub const ADDER_QFT_DRAPER: u8 = 3u8;

/// Cost-basis ranks (honest `S0..S5` meet-semilattice).
pub const BASIS_EMPIRICAL: u8 = 1u8;
pub const BASIS_MODEL: u8 = 2u8;
pub const BASIS_FIT: u8 = 3u8;
pub const BASIS_BOUND: u8 = 4u8;
pub const BASIS_EXACT: u8 = 5u8;

/// Assurance grades `S0..S5`.
pub const ASSURANCE_S0: u8 = 0u8;
pub const ASSURANCE_S1: u8 = 1u8;
pub const ASSURANCE_S2: u8 = 2u8;
pub const ASSURANCE_S3: u8 = 3u8;
pub const ASSURANCE_S4: u8 = 4u8;
pub const ASSURANCE_S5: u8 = 5u8;

/// Machine-checked refusal / status codes:
/// - `0`: OK
/// - `1`: `E:ipmul-width-range`
/// - `2`: `E:ipmul-variant-invalid`
/// - `3`: `E:ipmul-multiplier-unit`
/// - `4`: `E:ipmul-exactness-mismatch`
/// - `5`: `E:ipmul-zero-approx-error`
/// - `6`: `E:ipmul-control-unsafe`
/// - `7`: `E:assurance-promotion`
/// - `8`: `E:ipmul-param-range`
/// - `9`: `E:reserve-register-alias`
/// - `10`: `E:dirty-garbage-leak`
/// - `11`: `E:non-canonical-mod`
/// - `12`: `E:global-phase-minus-i`
pub const ERR_OK: u8 = 0u8;
pub const ERR_WIDTH_RANGE: u8 = 1u8;
pub const ERR_VARIANT_INVALID: u8 = 2u8;
pub const ERR_MULTIPLIER_NOT_UNIT: u8 = 3u8;
pub const ERR_EXACTNESS_MISMATCH: u8 = 4u8;
pub const ERR_ZERO_APPROX_ERROR: u8 = 5u8;
pub const ERR_COHERENT_CONTROL_UNSAFE: u8 = 6u8;
pub const ERR_ASSURANCE_PROMOTION: u8 = 7u8;
pub const ERR_PARAM_RANGE: u8 = 8u8;
pub const ERR_RESERVE_REGISTER_ALIAS: u8 = 9u8;
pub const ERR_DIRTY_GARBAGE_LEAK: u8 = 10u8;
pub const ERR_NON_CANONICAL_MOD: u8 = 11u8;
pub const ERR_GLOBAL_PHASE_MINUS_I: u8 = 12u8;

pub open spec fn ip_modmul_width_ok_spec(n: u64, is_small_witness: bool) -> bool {
    if is_small_witness {
        MIN_WITNESS_BITS <= n && n < MIN_MODULUS_BITS
    } else {
        MIN_MODULUS_BITS <= n && n <= MAX_MODULUS_BITS
    }
}

pub open spec fn variant_adder_valid_spec(variant: u8, adder_kind: u8) -> bool {
    if variant == VARIANT_BEAUREGARD_PAIR {
        adder_kind == ADDER_CUCCARO_CLEAN
            || adder_kind == ADDER_GIDNEY_MX
            || adder_kind == ADDER_QFT_DRAPER
    } else if variant == VARIANT_DIALOG_EXACT || variant == VARIANT_DIALOG_APPROX {
        adder_kind == ADDER_CUCCARO_CLEAN || adder_kind == ADDER_GIDNEY_MX
    } else {
        false
    }
}

pub open spec fn max_assurance_spec(
    variant: u8,
    adder_kind: u8,
    has_certified_synthesis_bound: bool,
) -> u8 {
    if variant == VARIANT_DIALOG_EXACT {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            ASSURANCE_S5
        } else if adder_kind == ADDER_GIDNEY_MX {
            ASSURANCE_S2
        } else {
            0u8
        }
    } else if variant == VARIANT_DIALOG_APPROX {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            ASSURANCE_S4
        } else if adder_kind == ADDER_GIDNEY_MX {
            ASSURANCE_S2
        } else {
            0u8
        }
    } else if variant == VARIANT_BEAUREGARD_PAIR {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            ASSURANCE_S4
        } else if adder_kind == ADDER_QFT_DRAPER {
            if has_certified_synthesis_bound { ASSURANCE_S4 } else { ASSURANCE_S2 }
        } else if adder_kind == ADDER_GIDNEY_MX {
            ASSURANCE_S2
        } else {
            0u8
        }
    } else {
        0u8
    }
}

pub open spec fn cost_basis_spec(
    variant: u8,
    adder_kind: u8,
    has_certified_synthesis_bound: bool,
) -> u8 {
    if variant == VARIANT_DIALOG_EXACT {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            BASIS_EXACT
        } else if adder_kind == ADDER_GIDNEY_MX {
            BASIS_MODEL
        } else {
            0u8
        }
    } else if variant == VARIANT_DIALOG_APPROX {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            BASIS_BOUND
        } else if adder_kind == ADDER_GIDNEY_MX {
            BASIS_MODEL
        } else {
            0u8
        }
    } else if variant == VARIANT_BEAUREGARD_PAIR {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            BASIS_BOUND
        } else if adder_kind == ADDER_QFT_DRAPER {
            if has_certified_synthesis_bound { BASIS_BOUND } else { BASIS_MODEL }
        } else if adder_kind == ADDER_GIDNEY_MX {
            BASIS_MODEL
        } else {
            0u8
        }
    } else {
        0u8
    }
}

pub open spec fn interval_valid_spec(lo: u64, len: u64) -> bool {
    len >= 1u64 && (lo as nat) + (len as nat) <= MAX_REGISTER_END as nat
}

pub open spec fn intervals_disjoint_spec(lo_a: u64, len_a: u64, lo_b: u64, len_b: u64) -> bool {
    (lo_a as nat) + (len_a as nat) <= (lo_b as nat)
        || (lo_b as nat) + (len_b as nat) <= (lo_a as nat)
}

pub open spec fn b2_bridge_ok_spec(
    has_bennett_wrap: bool,
    inside_outer_ctrl: bool,
    output_canonical_mod_n: bool,
    has_s_fix_minus_i_cancel: bool,
    under_coherent_control: bool,
) -> bool {
    has_bennett_wrap
        && (!under_coherent_control || inside_outer_ctrl)
        && output_canonical_mod_n
        && (!under_coherent_control || has_s_fix_minus_i_cancel)
}

/// 1. Checked modulus width admissibility: `128..=16_384` in production mode,
///    or `2..=127` when explicitly flagged as a small concrete non-vacuity witness.
pub fn ip_modmul_width_ok(n: u64, is_small_witness: bool) -> (ok: bool)
    ensures
        ok <==> ip_modmul_width_ok_spec(n, is_small_witness),
{
    if is_small_witness {
        n >= MIN_WITNESS_BITS && n < MIN_MODULUS_BITS
    } else {
        n >= MIN_MODULUS_BITS && n <= MAX_MODULUS_BITS
    }
}

/// 2. Concrete small-width unit-group witness checker in `(Z/NZ)^x`:
///    verifies odd modulus `N >= 3`, `1 <= a < N`, `1 <= a_inv < N`, and
///    `a * a_inv == 1 (mod N)` (e.g., `N = 15, a = 7, a_inv = 13`).
pub fn small_unit_coprime_witness_ok(n_val: u64, a_val: u64, a_inv_val: u64) -> (ok: bool)
    ensures
        ok <==> (
            n_val >= 3u64
                && n_val % 2u64 == 1u64
                && 1u64 <= a_val
                && a_val < n_val
                && 1u64 <= a_inv_val
                && a_inv_val < n_val
                && (((a_val as nat) * (a_inv_val as nat)) % (n_val as nat) == 1nat)
        ),
{
    if n_val < 3u64 || (n_val % 2u64) != 1u64 {
        return false;
    }
    if a_val < 1u64 || a_val >= n_val || a_inv_val < 1u64 || a_inv_val >= n_val {
        return false;
    }
    proof {
        assert((a_val as nat) * (a_inv_val as nat) <= (u64::MAX as nat) * (u64::MAX as nat))
            by (nonlinear_arith)
            requires
                a_val <= u64::MAX,
                a_inv_val <= u64::MAX;
    }
    let prod: u128 = (a_val as u128) * (a_inv_val as u128);
    let rem: u128 = prod % (n_val as u128);
    rem == 1u128
}

/// 3. Honest assurance ceiling and cost basis for all 3 in-place modular multiplication variants:
///    - `DialogExact` (`Cuccaro`) -> `S5/EXACT`; `DialogExact` (`Gidney`) -> `S2/MODEL`
///    - `DialogApprox` -> `S4/BOUND` (NEVER `S5`)
///    - `BeauregardPair` -> `S4/BOUND` (`Cuccaro` or certified-bound `QftDraper`), `S2/MODEL` otherwise.
pub fn ip_modmul_max_assurance_and_basis(
    variant: u8,
    adder_kind: u8,
    has_certified_synthesis_bound: bool,
) -> (out: (bool, u8, u8))
    ensures
        out.0 <==> variant_adder_valid_spec(variant, adder_kind),
        out.0 ==> (
            out.1 == max_assurance_spec(variant, adder_kind, has_certified_synthesis_bound)
                && out.2 == cost_basis_spec(variant, adder_kind, has_certified_synthesis_bound)
                && out.1 <= ASSURANCE_S5
        ),
        !out.0 ==> (out.1 == 0u8 && out.2 == 0u8),
        (variant == VARIANT_DIALOG_EXACT && adder_kind == ADDER_CUCCARO_CLEAN)
            ==> (out.0 && out.1 == ASSURANCE_S5 && out.2 == BASIS_EXACT),
        (variant == VARIANT_DIALOG_APPROX && adder_kind == ADDER_CUCCARO_CLEAN)
            ==> (out.0 && out.1 == ASSURANCE_S4 && out.2 == BASIS_BOUND),
        (variant == VARIANT_DIALOG_APPROX && adder_kind == ADDER_GIDNEY_MX)
            ==> (out.0 && out.1 == ASSURANCE_S2 && out.2 == BASIS_MODEL),
        (variant == VARIANT_BEAUREGARD_PAIR && adder_kind == ADDER_GIDNEY_MX)
            ==> (out.0 && out.1 == ASSURANCE_S2 && out.2 == BASIS_MODEL),
        (variant == VARIANT_BEAUREGARD_PAIR
            && adder_kind == ADDER_QFT_DRAPER
            && !has_certified_synthesis_bound)
            ==> (out.0 && out.1 == ASSURANCE_S2 && out.2 == BASIS_MODEL),
        (variant == VARIANT_BEAUREGARD_PAIR
            && adder_kind == ADDER_QFT_DRAPER
            && has_certified_synthesis_bound)
            ==> (out.0 && out.1 == ASSURANCE_S4 && out.2 == BASIS_BOUND),
{
    if variant == VARIANT_DIALOG_EXACT {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            (true, ASSURANCE_S5, BASIS_EXACT)
        } else if adder_kind == ADDER_GIDNEY_MX {
            (true, ASSURANCE_S2, BASIS_MODEL)
        } else {
            (false, 0u8, 0u8)
        }
    } else if variant == VARIANT_DIALOG_APPROX {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            (true, ASSURANCE_S4, BASIS_BOUND)
        } else if adder_kind == ADDER_GIDNEY_MX {
            (true, ASSURANCE_S2, BASIS_MODEL)
        } else {
            (false, 0u8, 0u8)
        }
    } else if variant == VARIANT_BEAUREGARD_PAIR {
        if adder_kind == ADDER_CUCCARO_CLEAN {
            (true, ASSURANCE_S4, BASIS_BOUND)
        } else if adder_kind == ADDER_QFT_DRAPER {
            if has_certified_synthesis_bound {
                (true, ASSURANCE_S4, BASIS_BOUND)
            } else {
                (true, ASSURANCE_S2, BASIS_MODEL)
            }
        } else if adder_kind == ADDER_GIDNEY_MX {
            (true, ASSURANCE_S2, BASIS_MODEL)
        } else {
            (false, 0u8, 0u8)
        }
    } else {
        (false, 0u8, 0u8)
    }
}

/// 4. Complete admissibility checker across `BeauregardPair`, `DialogExact`, and `DialogApprox`
///    enforcing width bounds, unit-group multiplier coprimality, coherent-control safety,
///    approx failure-probability bounds, and strict `S0..S5` anti-promotion.
pub fn ip_modmul_admissible(
    n: u64,
    is_small_witness: bool,
    operand_bits: u64,
    variant: u8,
    adder_kind: u8,
    a_in_unit_range: bool,
    gcd_a_n_is_one: bool,
    iterations: u64,
    u_pad: u64,
    cmp_msb_bits: u64,
    failure_prob_valid: bool,
    failure_prob_nonzero: bool,
    require_worst_case_exact: bool,
    require_coherent_control: bool,
    global_phase_exact: bool,
    has_certified_synthesis_bound: bool,
    claimed_assurance: u8,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            ip_modmul_width_ok_spec(n, is_small_witness)
                && 1u64 <= operand_bits
                && operand_bits <= n
                && variant_adder_valid_spec(variant, adder_kind)
                && a_in_unit_range
                && gcd_a_n_is_one
                && (variant != VARIANT_DIALOG_APPROX || (
                    !require_worst_case_exact
                        && failure_prob_valid
                        && failure_prob_nonzero
                        && n <= iterations
                        && iterations <= 16u64 * n
                        && u_pad <= 16u64 * n
                        && (if is_small_witness { 1u64 } else { 16u64 }) <= cmp_msb_bits
                        && cmp_msb_bits <= n
                ))
                && (!require_coherent_control || (
                    global_phase_exact
                        && variant != VARIANT_DIALOG_APPROX
                        && adder_kind != ADDER_GIDNEY_MX
                ))
                && claimed_assurance <= max_assurance_spec(variant, adder_kind, has_certified_synthesis_bound)
        ),
        (code == ERR_WIDTH_RANGE) ==> !ip_modmul_width_ok_spec(n, is_small_witness),
        (code == ERR_VARIANT_INVALID) ==> !variant_adder_valid_spec(variant, adder_kind),
        (code == ERR_MULTIPLIER_NOT_UNIT) ==> (!a_in_unit_range || !gcd_a_n_is_one),
        (code == ERR_EXACTNESS_MISMATCH) ==> (variant == VARIANT_DIALOG_APPROX && require_worst_case_exact),
        (code == ERR_ZERO_APPROX_ERROR) ==> (variant == VARIANT_DIALOG_APPROX && (!failure_prob_valid || !failure_prob_nonzero)),
        (code == ERR_COHERENT_CONTROL_UNSAFE) ==> (
            require_coherent_control
                && (!global_phase_exact || variant == VARIANT_DIALOG_APPROX || adder_kind == ADDER_GIDNEY_MX)
        ),
        (code == ERR_ASSURANCE_PROMOTION) ==> (
            claimed_assurance > max_assurance_spec(variant, adder_kind, has_certified_synthesis_bound)
        ),
{
    if !ip_modmul_width_ok(n, is_small_witness) {
        return ERR_WIDTH_RANGE;
    }
    if operand_bits < 1u64 || operand_bits > n {
        return ERR_PARAM_RANGE;
    }
    let (valid_va, max_a, _basis) =
        ip_modmul_max_assurance_and_basis(variant, adder_kind, has_certified_synthesis_bound);
    if !valid_va {
        return ERR_VARIANT_INVALID;
    }
    if !a_in_unit_range || !gcd_a_n_is_one {
        return ERR_MULTIPLIER_NOT_UNIT;
    }
    if variant == VARIANT_DIALOG_APPROX {
        if require_worst_case_exact {
            return ERR_EXACTNESS_MISMATCH;
        }
        if !failure_prob_valid || !failure_prob_nonzero {
            return ERR_ZERO_APPROX_ERROR;
        }
        let max_iter: u64 = 16u64 * n;
        let min_cmp: u64 = if is_small_witness { 1u64 } else { 16u64 };
        if iterations < n || iterations > max_iter || u_pad > max_iter || cmp_msb_bits < min_cmp || cmp_msb_bits > n {
            return ERR_PARAM_RANGE;
        }
    }
    if require_coherent_control {
        if !global_phase_exact || variant == VARIANT_DIALOG_APPROX || adder_kind == ADDER_GIDNEY_MX {
            return ERR_COHERENT_CONTROL_UNSAFE;
        }
    }
    if claimed_assurance > max_a {
        return ERR_ASSURANCE_PROMOTION;
    }
    ERR_OK
}

/// 5. Exact checked resource costs for `BeauregardPair`:
///    returns `(ok, live_q, ancilla_q, toffoli_and_count, rotations_count)`.
///    Fail-closed on out-of-range `avail_dirty` (zero silent clamping!).
pub fn beauregard_pair_costs_checked(
    n: u64,
    m: u64,
    adder_kind: u8,
    avail_dirty: u64,
    is_small_witness: bool,
) -> (out: (bool, u64, u64, u128, u128))
    ensures
        out.0 <==> (
            ip_modmul_width_ok_spec(n, is_small_witness)
                && 1u64 <= m
                && m <= n
                && (
                    (adder_kind == ADDER_CUCCARO_CLEAN && avail_dirty <= n - 1u64)
                    || (adder_kind == ADDER_GIDNEY_MX && avail_dirty <= n - 1u64)
                    || (adder_kind == ADDER_QFT_DRAPER && avail_dirty == 0u64)
                )
        ),
        (out.0 && adder_kind == ADDER_CUCCARO_CLEAN) ==> (
            out.2 as nat == ((n as nat) - (avail_dirty as nat)) + 2nat * (n as nat) + 4nat
                && out.1 as nat == 4nat * (n as nat) + (out.2 as nat)
                && out.3 as nat == 45nat * ((n as nat) * (m as nat) + (n as nat) * (n as nat))
                && out.4 == 0u128
        ),
        (out.0 && adder_kind == ADDER_GIDNEY_MX) ==> (
            out.2 as nat == ((n as nat) - (avail_dirty as nat)) + 3nat * (n as nat) + 4nat
                && out.1 as nat == 4nat * (n as nat) + (out.2 as nat)
                && out.3 as nat == 24nat * ((n as nat) * (m as nat) + (n as nat) * (n as nat))
                && out.4 == 0u128
        ),
        (out.0 && adder_kind == ADDER_QFT_DRAPER) ==> (
            out.2 == 3u64
                && out.1 as nat == 2nat * (n as nat) + 3nat
                && out.3 == 0u128
                && out.4 as nat == 12nat * (m as nat) * ((n as nat) + 1nat) * ((n as nat) + 2nat)
        ),
        !out.0 ==> (out.1 == 0u64 && out.2 == 0u64 && out.3 == 0u128 && out.4 == 0u128),
{
    if !ip_modmul_width_ok(n, is_small_witness) || m < 1u64 || m > n {
        return (false, 0u64, 0u64, 0u128, 0u128);
    }
    if adder_kind == ADDER_CUCCARO_CLEAN {
        if avail_dirty > n - 1u64 {
            return (false, 0u64, 0u64, 0u128, 0u128);
        }
        let g_clean: u64 = n - avail_dirty;
        let ancilla_q: u64 = g_clean + 2u64 * n + 4u64;
        let live_q: u64 = 4u64 * n + ancilla_q;
        let n128: u128 = n as u128;
        let m128: u128 = m as u128;
        proof {
            assert((n as nat) * (m as nat) <= 16_384nat * 16_384nat
                && (n as nat) * (n as nat) <= 16_384nat * 16_384nat)
                by (nonlinear_arith)
                requires
                    n <= 16_384u64,
                    m <= 16_384u64;
        }
        let nm: u128 = n128 * m128;
        let nn: u128 = n128 * n128;
        let sum_nm_nn: u128 = nm + nn;
        let tofs: u128 = 45u128 * sum_nm_nn;
        (true, live_q, ancilla_q, tofs, 0u128)
    } else if adder_kind == ADDER_GIDNEY_MX {
        if avail_dirty > n - 1u64 {
            return (false, 0u64, 0u64, 0u128, 0u128);
        }
        let g_clean: u64 = n - avail_dirty;
        let ancilla_q: u64 = g_clean + 3u64 * n + 4u64;
        let live_q: u64 = 4u64 * n + ancilla_q;
        let n128: u128 = n as u128;
        let m128: u128 = m as u128;
        proof {
            assert((n as nat) * (m as nat) <= 16_384nat * 16_384nat
                && (n as nat) * (n as nat) <= 16_384nat * 16_384nat)
                by (nonlinear_arith)
                requires
                    n <= 16_384u64,
                    m <= 16_384u64;
        }
        let nm: u128 = n128 * m128;
        let nn: u128 = n128 * n128;
        let sum_nm_nn: u128 = nm + nn;
        let tofs: u128 = 24u128 * sum_nm_nn;
        (true, live_q, ancilla_q, tofs, 0u128)
    } else if adder_kind == ADDER_QFT_DRAPER {
        if avail_dirty != 0u64 {
            return (false, 0u64, 0u64, 0u128, 0u128);
        }
        let ancilla_q: u64 = 3u64;
        let live_q: u64 = 2u64 * n + ancilla_q;
        let n128: u128 = n as u128;
        let m128: u128 = m as u128;
        let np1: u128 = n128 + 1u128;
        let np2: u128 = n128 + 2u128;
        proof {
            assert((12nat * (m as nat)) * ((n as nat) + 1nat) <= (12nat * 16_384nat) * 16_385nat
                && ((12nat * (m as nat)) * ((n as nat) + 1nat)) * ((n as nat) + 2nat)
                    <= ((12nat * 16_384nat) * 16_385nat) * 16_386nat)
                by (nonlinear_arith)
                requires
                    n <= 16_384u64,
                    m <= 16_384u64;
        }
        let fm: u128 = 12u128 * m128;
        let fmn1: u128 = fm * np1;
        let rots: u128 = fmn1 * np2;
        (true, live_q, ancilla_q, 0u128, rots)
    } else {
        (false, 0u64, 0u64, 0u128, 0u128)
    }
}

/// 6. Exact checked resource costs for `DialogExact`:
///    returns `(ok, live_q, ancilla_q, toffoli_and_count, rotations_count)`.
pub fn dialog_exact_costs_checked(
    n: u64,
    adder_kind: u8,
    compress_3to5: bool,
    is_small_witness: bool,
) -> (out: (bool, u64, u64, u128, u128))
    ensures
        out.0 <==> (
            ip_modmul_width_ok_spec(n, is_small_witness)
                && (adder_kind == ADDER_CUCCARO_CLEAN || adder_kind == ADDER_GIDNEY_MX)
        ),
        out.0 ==> ({
            let base: nat = if compress_3to5 {
                (16nat * (n as nat) + 2nat) / 3nat + 8nat
            } else {
                6nat * (n as nat) + 8nat
            };
            let carry_ws: nat = if adder_kind == ADDER_CUCCARO_CLEAN { 0nat } else { n as nat };
            let slope: nat = if adder_kind == ADDER_CUCCARO_CLEAN { 60nat } else { 40nat };
            let comp_extra: nat = if compress_3to5 {
                (5nat * ((2nat * (n as nat) - 1nat) as nat) + 2nat) / 3nat
            } else {
                0nat
            };
            out.1 as nat == base + carry_ws
                && out.2 as nat == (out.1 as nat) - 2nat * (n as nat)
                && out.3 as nat == slope * (n as nat) * (n as nat) + comp_extra
                && out.4 == 0u128
        }),
        !out.0 ==> (out.1 == 0u64 && out.2 == 0u64 && out.3 == 0u128 && out.4 == 0u128),
{
    if !ip_modmul_width_ok(n, is_small_witness) {
        return (false, 0u64, 0u64, 0u128, 0u128);
    }
    if adder_kind != ADDER_CUCCARO_CLEAN && adder_kind != ADDER_GIDNEY_MX {
        return (false, 0u64, 0u64, 0u128, 0u128);
    }
    let base: u64 = if compress_3to5 {
        (16u64 * n + 2u64) / 3u64 + 8u64
    } else {
        6u64 * n + 8u64
    };
    let carry_ws: u64 = if adder_kind == ADDER_CUCCARO_CLEAN { 0u64 } else { n };
    let live_q: u64 = base + carry_ws;
    let ancilla_q: u64 = live_q - 2u64 * n;
    let n128: u128 = n as u128;
    let slope: u128 = if adder_kind == ADDER_CUCCARO_CLEAN { 60u128 } else { 40u128 };
    let comp_extra: u128 = if compress_3to5 {
        (5u128 * (2u128 * n128 - 1u128) + 2u128) / 3u128
    } else {
        0u128
    };
    proof {
        assert((slope as nat) * (n as nat) <= 60nat * 16_384nat
            && (slope as nat) * (n as nat) * (n as nat) <= 60nat * 16_384nat * 16_384nat)
            by (nonlinear_arith)
            requires
                n <= 16_384u64,
                slope <= 60u128;
    }
    let sn: u128 = slope * n128;
    let snn: u128 = sn * n128;
    let tofs: u128 = snn + comp_extra;
    (true, live_q, ancilla_q, tofs, 0u128)
}

/// 7. Exact checked resource costs for `DialogApprox`:
///    returns `(ok, live_q, ancilla_q, toffoli_and_count, rotations_count)`.
pub fn dialog_approx_costs_checked(
    n: u64,
    adder_kind: u8,
    is_pseudo_mersenne: bool,
    compress_3to5: bool,
    iterations: u64,
    u_pad: u64,
    cmp_msb_bits: u64,
    is_small_witness: bool,
) -> (out: (bool, u64, u64, u128, u128))
    ensures
        out.0 <==> (
            ip_modmul_width_ok_spec(n, is_small_witness)
                && (adder_kind == ADDER_CUCCARO_CLEAN || adder_kind == ADDER_GIDNEY_MX)
                && n <= iterations
                && iterations <= 16u64 * n
                && u_pad <= 16u64 * n
                && (if is_small_witness { 1u64 } else { 16u64 }) <= cmp_msb_bits
                && cmp_msb_bits <= n
        ),
        out.0 ==> ({
            let dialog_bits: nat = if compress_3to5 {
                (5nat * (iterations as nat) + 2nat) / 3nat
            } else {
                2nat * (iterations as nat)
            };
            let slope: nat = if adder_kind == ADDER_CUCCARO_CLEAN {
                if is_pseudo_mersenne { 24nat } else { 27nat }
            } else {
                if is_pseudo_mersenne { 16nat } else { 18nat }
            };
            let carry_ws: nat = if adder_kind == ADDER_GIDNEY_MX { n as nat } else { 0nat };
            out.2 as nat == dialog_bits + (u_pad as nat) + (cmp_msb_bits as nat) + carry_ws
                && out.1 as nat == 2nat * (n as nat) + (out.2 as nat)
                && out.3 as nat == slope * (n as nat) * (iterations as nat)
                && out.4 == 0u128
        }),
        !out.0 ==> (out.1 == 0u64 && out.2 == 0u64 && out.3 == 0u128 && out.4 == 0u128),
{
    if !ip_modmul_width_ok(n, is_small_witness) {
        return (false, 0u64, 0u64, 0u128, 0u128);
    }
    if adder_kind != ADDER_CUCCARO_CLEAN && adder_kind != ADDER_GIDNEY_MX {
        return (false, 0u64, 0u64, 0u128, 0u128);
    }
    let max_iter: u64 = 16u64 * n;
    let min_cmp: u64 = if is_small_witness { 1u64 } else { 16u64 };
    if iterations < n || iterations > max_iter || u_pad > max_iter || cmp_msb_bits < min_cmp || cmp_msb_bits > n {
        return (false, 0u64, 0u64, 0u128, 0u128);
    }
    let dialog_bits: u64 = if compress_3to5 {
        (5u64 * iterations + 2u64) / 3u64
    } else {
        2u64 * iterations
    };
    let carry_ws: u64 = if adder_kind == ADDER_GIDNEY_MX { n } else { 0u64 };
    let ancilla_q: u64 = dialog_bits + u_pad + cmp_msb_bits + carry_ws;
    let live_q: u64 = 2u64 * n + ancilla_q;
    let slope: u128 = if adder_kind == ADDER_CUCCARO_CLEAN {
        if is_pseudo_mersenne { 24u128 } else { 27u128 }
    } else {
        if is_pseudo_mersenne { 16u128 } else { 18u128 }
    };
    proof {
        assert((slope as nat) * (n as nat) <= 27nat * 16_384nat
            && (slope as nat) * (n as nat) * (iterations as nat)
                <= 27nat * 16_384nat * (16nat * 16_384nat))
            by (nonlinear_arith)
            requires
                n <= 16_384u64,
                iterations <= 16u64 * n,
                slope <= 27u128;
    }
    let sn: u128 = slope * (n as u128);
    proof {
        assert((sn as nat) * (iterations as nat) <= u128::MAX as nat)
            by (nonlinear_arith)
            requires
                sn <= 27u128 * 16_384u128,
                iterations <= 16u64 * 16_384u64;
    }
    let tofs: u128 = sn * (iterations as u128);
    (true, live_q, ancilla_q, tofs, 0u128)
}

/// 8. `ExtReg.reserve` disjointness:
///    proves `ExtReg.reserve` is explicitly included in `touchedQubits` and pairwise
///    disjoint from both `active` and all `other` operand/control registers.
///    Refuses any aliased reserve register with `ERR_RESERVE_REGISTER_ALIAS` (`E:reserve-register-alias`).
pub fn extreg_reserve_disjoint_ok(
    active_lo: u64,
    active_len: u64,
    reserve_lo: u64,
    reserve_len: u64,
    other_lo: u64,
    other_len: u64,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            interval_valid_spec(active_lo, active_len)
                && interval_valid_spec(reserve_lo, reserve_len)
                && interval_valid_spec(other_lo, other_len)
                && intervals_disjoint_spec(active_lo, active_len, reserve_lo, reserve_len)
                && intervals_disjoint_spec(reserve_lo, reserve_len, other_lo, other_len)
                && intervals_disjoint_spec(active_lo, active_len, other_lo, other_len)
        ),
        (code == ERR_RESERVE_REGISTER_ALIAS) <==> (
            interval_valid_spec(active_lo, active_len)
                && interval_valid_spec(reserve_lo, reserve_len)
                && interval_valid_spec(other_lo, other_len)
                && !(
                    intervals_disjoint_spec(active_lo, active_len, reserve_lo, reserve_len)
                        && intervals_disjoint_spec(reserve_lo, reserve_len, other_lo, other_len)
                        && intervals_disjoint_spec(active_lo, active_len, other_lo, other_len)
                )
        ),
        (code == ERR_PARAM_RANGE) <==> !(
            interval_valid_spec(active_lo, active_len)
                && interval_valid_spec(reserve_lo, reserve_len)
                && interval_valid_spec(other_lo, other_len)
        ),
{
    if active_len < 1u64 || reserve_len < 1u64 || other_len < 1u64 {
        return ERR_PARAM_RANGE;
    }
    if active_lo > MAX_REGISTER_END || active_len > MAX_REGISTER_END - active_lo {
        return ERR_PARAM_RANGE;
    }
    if reserve_lo > MAX_REGISTER_END || reserve_len > MAX_REGISTER_END - reserve_lo {
        return ERR_PARAM_RANGE;
    }
    if other_lo > MAX_REGISTER_END || other_len > MAX_REGISTER_END - other_lo {
        return ERR_PARAM_RANGE;
    }
    let active_hi: u64 = active_lo + active_len;
    let reserve_hi: u64 = reserve_lo + reserve_len;
    let other_hi: u64 = other_lo + other_len;
    let disj_ar: bool = active_hi <= reserve_lo || reserve_hi <= active_lo;
    let disj_ro: bool = reserve_hi <= other_lo || other_hi <= reserve_lo;
    let disj_ao: bool = active_hi <= other_lo || other_hi <= active_lo;
    if !disj_ar || !disj_ro || !disj_ao {
        return ERR_RESERVE_REGISTER_ALIAS;
    }
    ERR_OK
}

/// 9. Exact `touchedQubits` cardinality including `ExtReg.reserve`:
///    only succeeds when all three intervals are valid and pairwise disjoint, returning
///    `active_len + reserve_len + other_len`.
pub fn extreg_touched_qubits_checked(
    active_lo: u64,
    active_len: u64,
    reserve_lo: u64,
    reserve_len: u64,
    other_lo: u64,
    other_len: u64,
) -> (out: (bool, u64))
    ensures
        out.0 <==> (
            interval_valid_spec(active_lo, active_len)
                && interval_valid_spec(reserve_lo, reserve_len)
                && interval_valid_spec(other_lo, other_len)
                && intervals_disjoint_spec(active_lo, active_len, reserve_lo, reserve_len)
                && intervals_disjoint_spec(reserve_lo, reserve_len, other_lo, other_len)
                && intervals_disjoint_spec(active_lo, active_len, other_lo, other_len)
        ),
        out.0 ==> (out.1 as nat == (active_len as nat) + (reserve_len as nat) + (other_len as nat)),
        !out.0 ==> out.1 == 0u64,
{
    if extreg_reserve_disjoint_ok(active_lo, active_len, reserve_lo, reserve_len, other_lo, other_len) != ERR_OK {
        return (false, 0u64);
    }
    (true, active_len + reserve_len + other_len)
}

/// 10. Disjoint Reserve Allocator Cost:
///     proves exact additive qubit billing (`live_q == base_q + reserve_extra`, e.g. `+4`),
///     NEVER absorbed via `.max()`!
pub fn disjoint_reserve_allocator_cost(
    base_q: u64,
    reserve_extra: u64,
) -> (out: (bool, u64))
    ensures
        out.0 <==> (reserve_extra >= 1u64 && (base_q as nat) + (reserve_extra as nat) <= u64::MAX as nat),
        out.0 ==> (out.1 as nat == (base_q as nat) + (reserve_extra as nat) && out.1 > base_q),
        !out.0 ==> out.1 == 0u64,
{
    if reserve_extra < 1u64 || base_q > u64::MAX - reserve_extra {
        return (false, 0u64);
    }
    (true, base_q + reserve_extra)
}

/// 11. 3-Step Dirty-Adder Bridge:
///     Bennett clean uncompute (inside outer `.ctrl` when controlled)
///     + unsigned-to-canonical reduction mod `N`
///     + Clifford `S = diag(1, i)` phase fixup cancelling the `-i` when coherently controlled.
pub fn b2_dirty_adder_bridge_ok(
    has_bennett_wrap: bool,
    inside_outer_ctrl: bool,
    output_canonical_mod_n: bool,
    has_s_fix_minus_i_cancel: bool,
    under_coherent_control: bool,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> b2_bridge_ok_spec(
            has_bennett_wrap,
            inside_outer_ctrl,
            output_canonical_mod_n,
            has_s_fix_minus_i_cancel,
            under_coherent_control,
        ),
        (code == ERR_DIRTY_GARBAGE_LEAK) ==> (
            !has_bennett_wrap || (under_coherent_control && !inside_outer_ctrl)
        ),
        (code == ERR_NON_CANONICAL_MOD) ==> !output_canonical_mod_n,
        (code == ERR_GLOBAL_PHASE_MINUS_I) ==> (under_coherent_control && !has_s_fix_minus_i_cancel),
{
    if !has_bennett_wrap || (under_coherent_control && !inside_outer_ctrl) {
        return ERR_DIRTY_GARBAGE_LEAK;
    }
    if !output_canonical_mod_n {
        return ERR_NON_CANONICAL_MOD;
    }
    if under_coherent_control && !has_s_fix_minus_i_cancel {
        return ERR_GLOBAL_PHASE_MINUS_I;
    }
    ERR_OK
}

/// 12. Exact Dirty-Adder Bridge Cost Checker:
///     proves exact `Delta Q = +1` (`live_q == base_q + 1`) and
///     exact `Delta T = 2 * t_prim + t_copy_cnot + t_compare_sub_mod` (`0` extra T for 1 Clifford `S = diag(1, i)`).
pub fn b2_bridge_cost_checked(
    t_prim: u128,
    t_copy_cnot: u128,
    t_compare_sub_mod: u128,
    base_q: u64,
) -> (out: (bool, u64, u128))
    ensures
        out.0 <==> (
            (base_q as nat) + 1nat <= u64::MAX as nat
                && 2nat * (t_prim as nat) + (t_copy_cnot as nat) + (t_compare_sub_mod as nat)
                    <= u128::MAX as nat
        ),
        out.0 ==> (
            out.1 as nat == (base_q as nat) + 1nat
                && out.2 as nat == 2nat * (t_prim as nat) + (t_copy_cnot as nat) + (t_compare_sub_mod as nat)
        ),
        !out.0 ==> (out.1 == 0u64 && out.2 == 0u128),
{
    if base_q == u64::MAX {
        return (false, 0u64, 0u128);
    }
    let half_max: u128 = u128::MAX / 2u128;
    if t_prim > half_max {
        proof {
            assert(2nat * (t_prim as nat) > u128::MAX as nat) by (nonlinear_arith)
                requires
                    t_prim > half_max,
                    half_max == u128::MAX / 2u128;
        }
        return (false, 0u64, 0u128);
    }
    let two_prim: u128 = 2u128 * t_prim;
    if two_prim > u128::MAX - t_copy_cnot {
        return (false, 0u64, 0u128);
    }
    let sum1: u128 = two_prim + t_copy_cnot;
    if sum1 > u128::MAX - t_compare_sub_mod {
        return (false, 0u64, 0u128);
    }
    let total_t: u128 = sum1 + t_compare_sub_mod;
    (true, base_q + 1u64, total_t)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// A controlled phase is emitted as 3 uncontrolled words + 2 CNOT, so the
    /// Draper path bills `3 * 4 * m * (n + 1) * (n + 2)` rotation words.
    fn draper_words(n: u128, m: u128) -> u128 {
        3 * 4 * m * (n + 1) * (n + 2)
    }

    #[test]
    fn draper_bills_three_words_per_controlled_phase() {
        for &(n, m) in &[(128u64, 1u64), (128, 128), (2048, 2048), (2048, 7), (16_384, 16_384)] {
            let out = beauregard_pair_costs_checked(n, m, ADDER_QFT_DRAPER, 0, false);
            assert!(out.0);
            assert_eq!(out.1, 2 * n + 3);
            assert_eq!(out.2, 3);
            assert_eq!(out.3, 0);
            assert_eq!(out.4, draper_words(n as u128, m as u128), "n={n} m={m}");
        }
    }

    #[test]
    fn draper_refusals_stay_fail_closed() {
        for out in [
            beauregard_pair_costs_checked(2048, 2048, ADDER_QFT_DRAPER, 1, false),
            beauregard_pair_costs_checked(2048, 0, ADDER_QFT_DRAPER, 0, false),
            beauregard_pair_costs_checked(2048, 2049, ADDER_QFT_DRAPER, 0, false),
        ] {
            assert_eq!(out, (false, 0, 0, 0, 0));
        }
    }

    #[test]
    fn toffoli_adders_unchanged_and_rotation_free() {
        let c = beauregard_pair_costs_checked(2048, 2048, ADDER_CUCCARO_CLEAN, 0, false);
        assert_eq!((c.3, c.4), (45 * 2 * 2048u128 * 2048, 0));
        let g = beauregard_pair_costs_checked(2048, 2048, ADDER_GIDNEY_MX, 0, false);
        assert_eq!((g.3, g.4), (24 * 2 * 2048u128 * 2048, 0));
    }
}
