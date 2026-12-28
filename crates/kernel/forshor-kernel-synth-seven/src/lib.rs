//! Shipped Layer-1 Verus S5 Kernel: Seven-Regime Rotation Synthesis, per-role AQFT
//! Binding, and fresh-RNG & `-i` Kickback Contracts
//! (`forshor-kernel-synth-seven`).
//!
//! Strictly framed as math-first single-qubit Z-rotation synthesis and AQFT residual-rotation
//! binding for quantum order finding in `(Z/NZ)^x`.
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64`, ZERO `Vec`/`HashMap`/closures/traits/erased `requires`.
//!   - Pure `vstd` leaf crate (`0` workspace dependencies), Charon/Aeneas-ready.
//!   - Zero silent clamping (no `.min()`, `.max()`, or `saturating_sub()`).
//!   - Verified by `verus --no-cheating -V spinoff-all --crate-type=lib`.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

/// All 7 clean public rotation-synthesis regimes.
pub const SYNTH_DIRECT: u8 = 1u8;
pub const SYNTH_FALLBACK: u8 = 2u8;
pub const SYNTH_MIXED_FALLBACK: u8 = 3u8;
pub const SYNTH_ROSS_SELINGER: u8 = 4u8;
pub const SYNTH_CONSTRUCTIVE_4LOG10: u8 = 5u8;
pub const SYNTH_CATALYTIC_CMA: u8 = 6u8;
pub const SYNTH_MIXED_ROUNDING_B1: u8 = 7u8;

/// Direct cyclotomic table precision profiles (`direct_ext_72`, `direct_ext_128`).
pub const DIRECT_TABLE_EXT_72: u8 = 1u8;
pub const DIRECT_TABLE_EXT_128: u8 = 2u8;
pub const MAX_DIRECT_EXT_72_BITS: u64 = 72u64;
pub const MAX_DIRECT_EXT_128_BITS: u64 = 128u64;

/// Extended precision ceiling (`k_bits <= 200`, covering rational `eps >= 10^-60`).
pub const MAX_EXTENDED_PRECISION_BITS: u64 = 200u64;

/// Ross-Selinger integer constant upper bound (`1 <= c_rs <= 64`).
pub const MAX_RS_CONST: u64 = 64u64;

/// Catalytic CMA bounds (`1 <= w_bits <= 512`, shift headroom `<= 65_536` for `n = 16_384` / `scratchW = 33_070`).
pub const MAX_CMA_W_BITS: u64 = 512u64;
pub const MAX_CMA_SHIFT_HEADROOM: u64 = 65_536u64;
pub const MAX_REGISTER_END: u64 = 1_048_576u64;

/// Mixed-Rounding B1 catalyst width bounds (`4 <= catalyst_bits <= 512`).
pub const MIN_B1_CATALYST_BITS: u64 = 4u64;
pub const MAX_B1_CATALYST_BITS: u64 = 512u64;

/// All 5 QFT roles.
pub const QFT_ROLE_DATA: u8 = 0u8;
pub const QFT_ROLE_WORK: u8 = 1u8;
pub const QFT_ROLE_SCRATCH: u8 = 2u8;
pub const QFT_ROLE_COMPARATOR: u8 = 3u8;
pub const QFT_ROLE_EXPONENT: u8 = 4u8;

/// All 3 AQFT drivers.
pub const AQFT_DRIVER_CLASSIC: u8 = 0u8;
pub const AQFT_DRIVER_DIRECT_CT: u8 = 1u8;
pub const AQFT_DRIVER_ARITHMETIC_CT: u8 = 2u8;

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

/// Machine-checked status / refusal codes:
/// - `0`: OK
/// - `1`: `E:synth-mode-invalid`
/// - `2`: `E:direct-precision-exceeded`
/// - `3`: `E:seed-not-fresh`
/// - `4`: `E:cma-width-exceeded`
/// - `5`: `E:cma-register-alias`
/// - `6`: `E:cma-shift-headroom`
/// - `7`: `E:mixed-rounding-eps`
/// - `8`: `E:mixed-rounding-catalyst`
/// - `9`: `E:synth-precision-range`
/// - `10`: `E:global-phase-minus-i`
/// - `11`: `E:g1-role-driver-invalid`
/// - `12`: `E:assurance-promotion`
/// - `13`: `E:synth-overflow`
pub const ERR_OK: u8 = 0u8;
pub const ERR_SYNTH_MODE_INVALID: u8 = 1u8;
pub const ERR_DIRECT_PRECISION_EXCEEDED: u8 = 2u8;
pub const ERR_SEED_NOT_FRESH: u8 = 3u8;
pub const ERR_CMA_WIDTH_EXCEEDED: u8 = 4u8;
pub const ERR_CMA_REGISTER_ALIAS: u8 = 5u8;
pub const ERR_CMA_SHIFT_HEADROOM: u8 = 6u8;
pub const ERR_B1_QUADRATIC_BOUND: u8 = 7u8;
pub const ERR_B1_CATALYST_RANGE: u8 = 8u8;
pub const ERR_PRECISION_RANGE: u8 = 9u8;
pub const ERR_GLOBAL_PHASE_MINUS_I: u8 = 10u8;
pub const ERR_ROLE_OR_DRIVER_INVALID: u8 = 11u8;
pub const ERR_ASSURANCE_PROMOTION: u8 = 12u8;
pub const ERR_OVERFLOW: u8 = 13u8;

pub open spec fn synth_mode_valid_spec(mode: u8) -> bool {
    SYNTH_DIRECT <= mode && mode <= SYNTH_MIXED_ROUNDING_B1
}

pub open spec fn direct_profile_max_bits_spec(table_profile: u8) -> u64 {
    if table_profile == DIRECT_TABLE_EXT_72 {
        MAX_DIRECT_EXT_72_BITS
    } else if table_profile == DIRECT_TABLE_EXT_128 {
        MAX_DIRECT_EXT_128_BITS
    } else {
        0u64
    }
}

pub open spec fn fresh_rng_ok_spec(
    fresh_rng: bool,
    rng_stream_id: u64,
    deterministic_lane: bool,
) -> bool {
    fresh_rng && rng_stream_id != 0u64 && !deterministic_lane
}

pub open spec fn interval_valid_spec(lo: u64, len: u64) -> bool {
    len >= 1u64 && (lo as nat) + (len as nat) <= MAX_REGISTER_END as nat
}

pub open spec fn intervals_disjoint_spec(lo_a: u64, len_a: u64, lo_b: u64, len_b: u64) -> bool {
    (lo_a as nat) + (len_a as nat) <= (lo_b as nat)
        || (lo_b as nat) + (len_b as nat) <= (lo_a as nat)
}

pub open spec fn synth_mode_max_assurance_spec(
    synth_mode: u8,
    has_certified_table: bool,
) -> u8 {
    if synth_mode == SYNTH_DIRECT {
        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S2 }
    } else if synth_mode == SYNTH_FALLBACK {
        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S2 }
    } else if synth_mode == SYNTH_MIXED_FALLBACK {
        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S2 }
    } else if synth_mode == SYNTH_ROSS_SELINGER {
        ASSURANCE_S4
    } else if synth_mode == SYNTH_CONSTRUCTIVE_4LOG10 {
        ASSURANCE_S5
    } else if synth_mode == SYNTH_CATALYTIC_CMA {
        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S4 }
    } else if synth_mode == SYNTH_MIXED_ROUNDING_B1 {
        ASSURANCE_S4
    } else {
        0u8
    }
}

pub open spec fn synth_mode_cost_basis_spec(
    synth_mode: u8,
    has_certified_table: bool,
) -> u8 {
    if synth_mode == SYNTH_DIRECT {
        if has_certified_table { BASIS_EXACT } else { BASIS_MODEL }
    } else if synth_mode == SYNTH_FALLBACK {
        if has_certified_table { BASIS_BOUND } else { BASIS_MODEL }
    } else if synth_mode == SYNTH_MIXED_FALLBACK {
        if has_certified_table { BASIS_BOUND } else { BASIS_MODEL }
    } else if synth_mode == SYNTH_ROSS_SELINGER {
        BASIS_FIT
    } else if synth_mode == SYNTH_CONSTRUCTIVE_4LOG10 {
        BASIS_BOUND
    } else if synth_mode == SYNTH_CATALYTIC_CMA {
        if has_certified_table { BASIS_EXACT } else { BASIS_BOUND }
    } else if synth_mode == SYNTH_MIXED_ROUNDING_B1 {
        BASIS_BOUND
    } else {
        0u8
    }
}

/// 1. Regime 1 — `Direct` (`SYNTH_DIRECT = 1`, `direct_ext_72` & `direct_ext_128`):
///    strictly enforces certified cyclotomic table precision envelope (`<= 72` or `<= 128`),
///    refusing extrapolation with `ERR_DIRECT_PRECISION_EXCEEDED` (`E:direct-precision-exceeded`),
///    and admitting `S5/EXACT` only when a certified word table entry matched.
pub fn synth_direct_admissible(
    table_profile: u8,
    k_bits: u64,
    has_certified_table_match: bool,
    claimed_assurance: u8,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            (table_profile == DIRECT_TABLE_EXT_72 || table_profile == DIRECT_TABLE_EXT_128)
                && 1u64 <= k_bits
                && k_bits <= direct_profile_max_bits_spec(table_profile)
                && claimed_assurance <= synth_mode_max_assurance_spec(SYNTH_DIRECT, has_certified_table_match)
        ),
        (code == ERR_DIRECT_PRECISION_EXCEEDED) ==> (
            (table_profile == DIRECT_TABLE_EXT_72 || table_profile == DIRECT_TABLE_EXT_128)
                && k_bits > direct_profile_max_bits_spec(table_profile)
        ),
        (code == ERR_ASSURANCE_PROMOTION) ==> (
            claimed_assurance > synth_mode_max_assurance_spec(SYNTH_DIRECT, has_certified_table_match)
        ),
{
    let cap: u64 = if table_profile == DIRECT_TABLE_EXT_72 {
        MAX_DIRECT_EXT_72_BITS
    } else if table_profile == DIRECT_TABLE_EXT_128 {
        MAX_DIRECT_EXT_128_BITS
    } else {
        return ERR_PRECISION_RANGE;
    };
    if k_bits < 1u64 {
        return ERR_PRECISION_RANGE;
    }
    if k_bits > cap {
        return ERR_DIRECT_PRECISION_EXCEEDED;
    }
    let max_a: u8 = if has_certified_table_match { ASSURANCE_S5 } else { ASSURANCE_S2 };
    if claimed_assurance > max_a {
        return ERR_ASSURANCE_PROMOTION;
    }
    ERR_OK
}

/// 2. Regime 2 — `Fallback` (`SYNTH_FALLBACK = 2`):
///    admits `S5/BOUND` when exact interval-certified word bounds are attached,
///    and caps honestly at `S2/MODEL` if uncertified expected-T only.
pub fn synth_fallback_admissible(
    k_bits: u64,
    has_interval_certified_words: bool,
    claimed_assurance: u8,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            1u64 <= k_bits
                && k_bits <= MAX_EXTENDED_PRECISION_BITS
                && claimed_assurance <= synth_mode_max_assurance_spec(SYNTH_FALLBACK, has_interval_certified_words)
        ),
        (code == ERR_ASSURANCE_PROMOTION) ==> (
            claimed_assurance > synth_mode_max_assurance_spec(SYNTH_FALLBACK, has_interval_certified_words)
        ),
{
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {
        return ERR_PRECISION_RANGE;
    }
    let max_a: u8 = if has_interval_certified_words { ASSURANCE_S5 } else { ASSURANCE_S2 };
    if claimed_assurance > max_a {
        return ERR_ASSURANCE_PROMOTION;
    }
    ERR_OK
}

/// 3. Regime 3 — `MixedFallback` (`SYNTH_MIXED_FALLBACK = 3`):
///    strictly requires `fresh_rng == true && rng_stream_id != 0 && !deterministic_lane`
///    (-> `ERR_SEED_NOT_FRESH` / `E:seed-not-fresh`) and explicit diamond-norm `D/2` billing.
pub fn synth_mixed_fallback_admissible(
    k_bits: u64,
    fresh_rng: bool,
    rng_stream_id: u64,
    deterministic_lane: bool,
    has_interval_certified_words: bool,
    diamond_half_error_billed: bool,
    claimed_assurance: u8,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            1u64 <= k_bits
                && k_bits <= MAX_EXTENDED_PRECISION_BITS
                && fresh_rng_ok_spec(fresh_rng, rng_stream_id, deterministic_lane)
                && diamond_half_error_billed
                && claimed_assurance <= synth_mode_max_assurance_spec(SYNTH_MIXED_FALLBACK, has_interval_certified_words)
        ),
        (code == ERR_SEED_NOT_FRESH) ==> !fresh_rng_ok_spec(fresh_rng, rng_stream_id, deterministic_lane),
        (code == ERR_ASSURANCE_PROMOTION) ==> (
            claimed_assurance > synth_mode_max_assurance_spec(SYNTH_MIXED_FALLBACK, has_interval_certified_words)
        ),
{
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {
        return ERR_PRECISION_RANGE;
    }
    if !fresh_rng || rng_stream_id == 0u64 || deterministic_lane {
        return ERR_SEED_NOT_FRESH;
    }
    if !diamond_half_error_billed {
        return ERR_PRECISION_RANGE;
    }
    let max_a: u8 = if has_interval_certified_words { ASSURANCE_S5 } else { ASSURANCE_S2 };
    if claimed_assurance > max_a {
        return ERR_ASSURANCE_PROMOTION;
    }
    ERR_OK
}

/// 4. Regime 4 — `RossSelinger` (`SYNTH_ROSS_SELINGER = 4`):
///    float-free integer upper bound `3 * k_bits + c_rs` valid across `1 <= k_bits <= 200`
///    (arbitrary precision past `2^-72` up to `10^-60`), honest `S4/FIT` ceiling.
pub fn synth_ross_selinger_bound_checked(
    k_bits: u64,
    c_rs: u64,
    rotations: u128,
    claimed_assurance: u8,
) -> (out: (u8, u128, u128))
    ensures
        (out.0 == ERR_OK) <==> (
            1u64 <= k_bits
                && k_bits <= MAX_EXTENDED_PRECISION_BITS
                && 1u64 <= c_rs
                && c_rs <= MAX_RS_CONST
                && claimed_assurance <= ASSURANCE_S4
                && (rotations as nat) * (3nat * (k_bits as nat) + (c_rs as nat)) <= u128::MAX as nat
        ),
        (out.0 == ERR_OK) ==> (
            out.1 as nat == 3nat * (k_bits as nat) + (c_rs as nat)
                && out.2 as nat == (rotations as nat) * (3nat * (k_bits as nat) + (c_rs as nat))
        ),
        (out.0 == ERR_ASSURANCE_PROMOTION) ==> claimed_assurance > ASSURANCE_S4,
        (out.0 != ERR_OK) ==> (out.1 == 0u128 && out.2 == 0u128),
{
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS || c_rs < 1u64 || c_rs > MAX_RS_CONST {
        return (ERR_PRECISION_RANGE, 0u128, 0u128);
    }
    if claimed_assurance > ASSURANCE_S4 {
        return (ERR_ASSURANCE_PROMOTION, 0u128, 0u128);
    }
    let per_rot: u128 = 3u128 * (k_bits as u128) + (c_rs as u128);
    let lim: u128 = u128::MAX / per_rot;
    if rotations > lim {
        proof {
            assert((rotations as nat) * (per_rot as nat) > u128::MAX as nat) by (nonlinear_arith)
                requires
                    rotations > lim,
                    per_rot >= 4u128,
                    lim == u128::MAX / per_rot;
        }
        return (ERR_OVERFLOW, 0u128, 0u128);
    }
    proof {
        assert((rotations as nat) * (per_rot as nat) <= u128::MAX as nat) by (nonlinear_arith)
            requires
                rotations <= lim,
                per_rot >= 4u128,
                lim == u128::MAX / per_rot;
    }
    let total: u128 = rotations * per_rot;
    (ERR_OK, per_rot, total)
}

/// 5. Float-free rational ceiling for Ross-Selinger fit:
///    exact integer ceiling of `(123/40) * k_bits + (43/50) = (615 * k_bits + 172) / 200`.
pub fn ross_selinger_rational_ceil_checked(k_bits: u64) -> (out: (bool, u64))
    ensures
        out.0 <==> (1u64 <= k_bits && k_bits <= MAX_EXTENDED_PRECISION_BITS),
        out.0 ==> (out.1 as nat == (615nat * (k_bits as nat) + 172nat + 199nat) / 200nat),
        !out.0 ==> out.1 == 0u64,
{
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {
        return (false, 0u64);
    }
    let num: u64 = 615u64 * k_bits + 172u64 + 199u64;
    (true, num / 200u64)
}

/// 6. Regime 5 — `ConstructiveBound4Log10` (`SYNTH_CONSTRUCTIVE_4LOG10 = 5`):
///    exact universal upper bound `4 * k_bits + 10` T-gates per rotation valid for ANY
///    rational `eps >= 10^-60` (`1 <= k_bits <= 200`), honest `S5/BOUND`.
pub fn synth_constructive_4log10_checked(
    k_bits: u64,
    rotations: u128,
    claimed_assurance: u8,
) -> (out: (u8, u128, u128))
    ensures
        (out.0 == ERR_OK) <==> (
            1u64 <= k_bits
                && k_bits <= MAX_EXTENDED_PRECISION_BITS
                && claimed_assurance <= ASSURANCE_S5
                && (rotations as nat) * (4nat * (k_bits as nat) + 10nat) <= u128::MAX as nat
        ),
        (out.0 == ERR_OK) ==> (
            out.1 as nat == 4nat * (k_bits as nat) + 10nat
                && out.1 >= 14u128
                && out.2 as nat == (rotations as nat) * (4nat * (k_bits as nat) + 10nat)
        ),
        (out.0 == ERR_ASSURANCE_PROMOTION) ==> claimed_assurance > ASSURANCE_S5,
        (out.0 != ERR_OK) ==> (out.1 == 0u128 && out.2 == 0u128),
{
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {
        return (ERR_PRECISION_RANGE, 0u128, 0u128);
    }
    if claimed_assurance > ASSURANCE_S5 {
        return (ERR_ASSURANCE_PROMOTION, 0u128, 0u128);
    }
    let per_rot: u128 = 4u128 * (k_bits as u128) + 10u128;
    let lim: u128 = u128::MAX / per_rot;
    if rotations > lim {
        proof {
            assert((rotations as nat) * (per_rot as nat) > u128::MAX as nat) by (nonlinear_arith)
                requires
                    rotations > lim,
                    per_rot >= 14u128,
                    lim == u128::MAX / per_rot;
        }
        return (ERR_OVERFLOW, 0u128, 0u128);
    }
    proof {
        assert((rotations as nat) * (per_rot as nat) <= u128::MAX as nat) by (nonlinear_arith)
            requires
                rotations <= lim,
                per_rot >= 14u128,
                lim == u128::MAX / per_rot;
    }
    let total: u128 = rotations * per_rot;
    (ERR_OK, per_rot, total)
}

/// 7. Regime 6 — `CatalyticCMA` (`SYNTH_CATALYTIC_CMA = 6`):
///    enforces `1 <= k_bits <= 200`, `1 <= w_bits <= 512`, exact gradient precision bound
///    `w_bits >= k_bits + 2` (ensuring `4 / 2^{w_bits} <= 2^{-k_bits} <= eps`),
///    exact BigUint shift headroom `shift_bits + w_bits <= 65_536` (for `n = 16_384`),
///    catalyst register disjointness, and honest `S5/EXACT` / `S4/BOUND`.
pub fn synth_catalytic_cma_admissible(
    k_bits: u64,
    w_bits: u64,
    shift_bits: u64,
    data_lo: u64,
    data_len: u64,
    cat_lo: u64,
    cat_len: u64,
    exact_catalyst_cert: bool,
    claimed_assurance: u8,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            1u64 <= k_bits
                && k_bits <= MAX_EXTENDED_PRECISION_BITS
                && 1u64 <= w_bits
                && w_bits <= MAX_CMA_W_BITS
                && (w_bits as nat) >= (k_bits as nat) + 2nat
                && (shift_bits as nat) + (w_bits as nat) <= MAX_CMA_SHIFT_HEADROOM as nat
                && interval_valid_spec(data_lo, data_len)
                && interval_valid_spec(cat_lo, cat_len)
                && cat_len >= w_bits
                && intervals_disjoint_spec(data_lo, data_len, cat_lo, cat_len)
                && claimed_assurance <= synth_mode_max_assurance_spec(SYNTH_CATALYTIC_CMA, exact_catalyst_cert)
        ),
        (code == ERR_CMA_WIDTH_EXCEEDED) ==> (w_bits < 1u64 || w_bits > MAX_CMA_W_BITS),
        (code == ERR_CMA_SHIFT_HEADROOM) ==> ((shift_bits as nat) + (w_bits as nat) > MAX_CMA_SHIFT_HEADROOM as nat),
        (code == ERR_CMA_REGISTER_ALIAS) ==> (
            !intervals_disjoint_spec(data_lo, data_len, cat_lo, cat_len) || cat_len < w_bits
        ),
        (code == ERR_ASSURANCE_PROMOTION) ==> (
            claimed_assurance > synth_mode_max_assurance_spec(SYNTH_CATALYTIC_CMA, exact_catalyst_cert)
        ),
{
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {
        return ERR_PRECISION_RANGE;
    }
    if w_bits < 1u64 || w_bits > MAX_CMA_W_BITS {
        return ERR_CMA_WIDTH_EXCEEDED;
    }
    if w_bits < k_bits + 2u64 {
        return ERR_PRECISION_RANGE;
    }
    if shift_bits > MAX_CMA_SHIFT_HEADROOM - w_bits {
        return ERR_CMA_SHIFT_HEADROOM;
    }
    if data_len < 1u64 || cat_len < 1u64 {
        return ERR_PRECISION_RANGE;
    }
    if data_lo > MAX_REGISTER_END || data_len > MAX_REGISTER_END - data_lo {
        return ERR_PRECISION_RANGE;
    }
    if cat_lo > MAX_REGISTER_END || cat_len > MAX_REGISTER_END - cat_lo {
        return ERR_PRECISION_RANGE;
    }
    if cat_len < w_bits {
        return ERR_CMA_REGISTER_ALIAS;
    }
    let data_hi: u64 = data_lo + data_len;
    let cat_hi: u64 = cat_lo + cat_len;
    if !(data_hi <= cat_lo || cat_hi <= data_lo) {
        return ERR_CMA_REGISTER_ALIAS;
    }
    let max_a: u8 = if exact_catalyst_cert { ASSURANCE_S5 } else { ASSURANCE_S4 };
    if claimed_assurance > max_a {
        return ERR_ASSURANCE_PROMOTION;
    }
    ERR_OK
}

/// 8. Exact checked `CatalyticCMA` resource billing:
///    proves additive resident catalyst qubits (`live_q == base_q + w_bits`, NEVER `.max()`)
///    and exact T-count `4 * w_bits * calls`.
pub fn synth_catalytic_cma_cost_checked(
    base_q: u64,
    w_bits: u64,
    calls: u128,
) -> (out: (bool, u64, u128))
    ensures
        out.0 <==> (
            1u64 <= w_bits
                && w_bits <= MAX_CMA_W_BITS
                && (base_q as nat) + (w_bits as nat) <= u64::MAX as nat
                && (calls as nat) * (4nat * (w_bits as nat)) <= u128::MAX as nat
        ),
        out.0 ==> (
            out.1 as nat == (base_q as nat) + (w_bits as nat)
                && out.1 > base_q
                && out.2 as nat == (calls as nat) * (4nat * (w_bits as nat))
        ),
        !out.0 ==> (out.1 == 0u64 && out.2 == 0u128),
{
    if w_bits < 1u64 || w_bits > MAX_CMA_W_BITS || base_q > u64::MAX - w_bits {
        return (false, 0u64, 0u128);
    }
    let per_call_t: u128 = 4u128 * (w_bits as u128);
    let lim: u128 = u128::MAX / per_call_t;
    if calls > lim {
        proof {
            assert((calls as nat) * (per_call_t as nat) > u128::MAX as nat) by (nonlinear_arith)
                requires
                    calls > lim,
                    per_call_t >= 4u128,
                    lim == u128::MAX / per_call_t;
        }
        return (false, 0u64, 0u128);
    }
    proof {
        assert((calls as nat) * (per_call_t as nat) <= u128::MAX as nat) by (nonlinear_arith)
            requires
                calls <= lim,
                per_call_t >= 4u128,
                lim == u128::MAX / per_call_t;
    }
    (true, base_q + w_bits, calls * per_call_t)
}

/// 9. Regime 7 — `MixedRoundingB1` (`SYNTH_MIXED_ROUNDING_B1 = 7`):
///    enforces quadratic precision bound `2 * precision_bits >= k_bits + 3`,
///    `catalyst_bits >= precision_bits`, mandatory `fresh_rng == true && rng_stream_id != 0 && !deterministic_lane`
///   , and honest `S4/BOUND` ceiling.
pub fn synth_mixed_rounding_b1_admissible(
    k_bits: u64,
    precision_bits: u64,
    catalyst_bits: u64,
    fresh_rng: bool,
    rng_stream_id: u64,
    deterministic_lane: bool,
    claimed_assurance: u8,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            1u64 <= k_bits
                && k_bits <= MAX_EXTENDED_PRECISION_BITS
                && fresh_rng_ok_spec(fresh_rng, rng_stream_id, deterministic_lane)
                && MIN_B1_CATALYST_BITS <= catalyst_bits
                && catalyst_bits <= MAX_B1_CATALYST_BITS
                && 2u64 <= precision_bits
                && precision_bits <= catalyst_bits
                && 2nat * (precision_bits as nat) >= (k_bits as nat) + 3nat
                && claimed_assurance <= ASSURANCE_S4
        ),
        (code == ERR_SEED_NOT_FRESH) ==> !fresh_rng_ok_spec(fresh_rng, rng_stream_id, deterministic_lane),
        (code == ERR_B1_QUADRATIC_BOUND) ==> (2nat * (precision_bits as nat) < (k_bits as nat) + 3nat),
        (code == ERR_ASSURANCE_PROMOTION) ==> claimed_assurance > ASSURANCE_S4,
{
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {
        return ERR_PRECISION_RANGE;
    }
    if !fresh_rng || rng_stream_id == 0u64 || deterministic_lane {
        return ERR_SEED_NOT_FRESH;
    }
    if catalyst_bits < MIN_B1_CATALYST_BITS || catalyst_bits > MAX_B1_CATALYST_BITS {
        return ERR_B1_CATALYST_RANGE;
    }
    if precision_bits < 2u64 || precision_bits > catalyst_bits {
        return ERR_B1_CATALYST_RANGE;
    }
    if 2u64 * precision_bits < k_bits + 3u64 {
        return ERR_B1_QUADRATIC_BOUND;
    }
    if claimed_assurance > ASSURANCE_S4 {
        return ERR_ASSURANCE_PROMOTION;
    }
    ERR_OK
}

/// 10. Exact checked `MixedRoundingB1` cost billing:
///     proves resident `+catalyst_bits` ancilla qubits charged additively (`live_q == base_q + catalyst_bits`)
///     and exact T-count `rotations * (4 * precision_bits) + (catalyst_bits - 3) * (4 * k_bits + 10) + 1`.
pub fn synth_mixed_rounding_b1_cost_checked(
    base_q: u64,
    k_bits: u64,
    precision_bits: u64,
    catalyst_bits: u64,
    rotations: u128,
) -> (out: (bool, u64, u128))
    ensures
        ({
            let prep_t: nat = if catalyst_bits >= MIN_B1_CATALYST_BITS {
                (((catalyst_bits as nat) - 3nat) as nat) * (4nat * (k_bits as nat) + 10nat) + 1nat
            } else {
                0nat
            };
            let rot_t: nat = (rotations as nat) * (4nat * (precision_bits as nat));
            (out.0 <==> (
                1u64 <= k_bits
                    && k_bits <= MAX_EXTENDED_PRECISION_BITS
                    && MIN_B1_CATALYST_BITS <= catalyst_bits
                    && catalyst_bits <= MAX_B1_CATALYST_BITS
                    && 2u64 <= precision_bits
                    && precision_bits <= catalyst_bits
                    && 2nat * (precision_bits as nat) >= (k_bits as nat) + 3nat
                    && (base_q as nat) + (catalyst_bits as nat) <= u64::MAX as nat
                    && rot_t + prep_t <= u128::MAX as nat
            ))
            && (out.0 ==> (
                out.1 as nat == (base_q as nat) + (catalyst_bits as nat)
                    && out.1 > base_q
                    && out.2 as nat == rot_t + prep_t
            ))
            && (!out.0 ==> (out.1 == 0u64 && out.2 == 0u128))
        }),
{
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {
        return (false, 0u64, 0u128);
    }
    if catalyst_bits < MIN_B1_CATALYST_BITS || catalyst_bits > MAX_B1_CATALYST_BITS {
        return (false, 0u64, 0u128);
    }
    if precision_bits < 2u64 || precision_bits > catalyst_bits || 2u64 * precision_bits < k_bits + 3u64 {
        return (false, 0u64, 0u128);
    }
    if base_q > u64::MAX - catalyst_bits {
        return (false, 0u64, 0u128);
    }
    let live_q: u64 = base_q + catalyst_bits;
    let cat_m3: u128 = (catalyst_bits - 3u64) as u128;
    let bound_k: u128 = 4u128 * (k_bits as u128) + 10u128;
    proof {
        assert((cat_m3 as nat) * (bound_k as nat) <= 509nat * 810nat) by (nonlinear_arith)
            requires
                cat_m3 <= 509u128,
                bound_k <= 810u128;
    }
    let prep_t: u128 = cat_m3 * bound_k + 1u128;
    let per_rot: u128 = 4u128 * (precision_bits as u128);
    let lim: u128 = u128::MAX / per_rot;
    if rotations > lim {
        proof {
            assert((rotations as nat) * (per_rot as nat) > u128::MAX as nat) by (nonlinear_arith)
                requires
                    rotations > lim,
                    per_rot >= 8u128,
                    lim == u128::MAX / per_rot;
        }
        return (false, 0u64, 0u128);
    }
    proof {
        assert((rotations as nat) * (per_rot as nat) <= u128::MAX as nat) by (nonlinear_arith)
            requires
                rotations <= lim,
                per_rot >= 8u128,
                lim == u128::MAX / per_rot;
    }
    let rot_t: u128 = rotations * per_rot;
    if rot_t > u128::MAX - prep_t {
        return (false, 0u64, 0u128);
    }
    (true, live_q, rot_t + prep_t)
}

/// 11. (`load_free_leaf_p` bridge checker):
///     enforces `fresh_rng == true && rng_stream_id != 0 && !deterministic_lane`,
///     per-sub-site `controlled` check with `S^\dagger` `-i` kickback cancellation,
///     and honest `S4/BOUND` assurance ceiling.
pub fn b9_load_free_leaf_p_ok(
    fresh_rng: bool,
    rng_stream_id: u64,
    deterministic_lane: bool,
    sub_site_controlled: bool,
    has_s_fix_minus_i_cancel: bool,
    claimed_assurance: u8,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            fresh_rng_ok_spec(fresh_rng, rng_stream_id, deterministic_lane)
                && (!sub_site_controlled || has_s_fix_minus_i_cancel)
                && claimed_assurance <= ASSURANCE_S4
        ),
        (code == ERR_SEED_NOT_FRESH) ==> !fresh_rng_ok_spec(fresh_rng, rng_stream_id, deterministic_lane),
        (code == ERR_GLOBAL_PHASE_MINUS_I) ==> (sub_site_controlled && !has_s_fix_minus_i_cancel),
        (code == ERR_ASSURANCE_PROMOTION) ==> claimed_assurance > ASSURANCE_S4,
{
    if !fresh_rng || rng_stream_id == 0u64 || deterministic_lane {
        return ERR_SEED_NOT_FRESH;
    }
    if sub_site_controlled && !has_s_fix_minus_i_cancel {
        return ERR_GLOBAL_PHASE_MINUS_I;
    }
    if claimed_assurance > ASSURANCE_S4 {
        return ERR_ASSURANCE_PROMOTION;
    }
    ERR_OK
}

/// 12. per-role AQFT Residual-Rotation Synthesis Binding:
///     supports all 5 QFT roles (`Data=0`, `Work=1`, `Scratch=2`, `Comparator=3`, `Exponent=4`),
///     all 3 AQFT drivers (`classic=0`, `directCT=1`, `arithmeticCT=2`), and all 7 synthesis regimes,
///     enforcing precision envelopes, fresh RNG, and strict `S0..S5` anti-promotion.
pub fn g1_role_synthesis_binding_ok(
    qft_role: u8,
    aqft_driver: u8,
    synth_mode: u8,
    table_profile: u8,
    residual_rotations: u64,
    k_bits: u64,
    fresh_rng: bool,
    rng_stream_id: u64,
    deterministic_lane: bool,
    has_certified_table: bool,
    claimed_assurance: u8,
) -> (code: u8)
    ensures
        (code == ERR_OK) <==> (
            qft_role <= QFT_ROLE_EXPONENT
                && aqft_driver <= AQFT_DRIVER_ARITHMETIC_CT
                && synth_mode_valid_spec(synth_mode)
                && 1u64 <= k_bits
                && k_bits <= MAX_EXTENDED_PRECISION_BITS
                && (synth_mode != SYNTH_DIRECT || (
                    (table_profile == DIRECT_TABLE_EXT_72 || table_profile == DIRECT_TABLE_EXT_128)
                        && k_bits <= direct_profile_max_bits_spec(table_profile)
                ))
                && ((synth_mode != SYNTH_MIXED_FALLBACK && synth_mode != SYNTH_MIXED_ROUNDING_B1)
                    || fresh_rng_ok_spec(fresh_rng, rng_stream_id, deterministic_lane))
                && claimed_assurance <= synth_mode_max_assurance_spec(synth_mode, has_certified_table)
                && residual_rotations == residual_rotations
        ),
        (code == ERR_ROLE_OR_DRIVER_INVALID) ==> (
            qft_role > QFT_ROLE_EXPONENT || aqft_driver > AQFT_DRIVER_ARITHMETIC_CT
        ),
        (code == ERR_SYNTH_MODE_INVALID) ==> !synth_mode_valid_spec(synth_mode),
        (code == ERR_DIRECT_PRECISION_EXCEEDED) ==> (
            synth_mode == SYNTH_DIRECT
                && (table_profile == DIRECT_TABLE_EXT_72 || table_profile == DIRECT_TABLE_EXT_128)
                && k_bits > direct_profile_max_bits_spec(table_profile)
        ),
        (code == ERR_SEED_NOT_FRESH) ==> (
            (synth_mode == SYNTH_MIXED_FALLBACK || synth_mode == SYNTH_MIXED_ROUNDING_B1)
                && !fresh_rng_ok_spec(fresh_rng, rng_stream_id, deterministic_lane)
        ),
        (code == ERR_ASSURANCE_PROMOTION) ==> (
            claimed_assurance > synth_mode_max_assurance_spec(synth_mode, has_certified_table)
        ),
{
    let _rot_count: u64 = residual_rotations;
    if qft_role > QFT_ROLE_EXPONENT || aqft_driver > AQFT_DRIVER_ARITHMETIC_CT {
        return ERR_ROLE_OR_DRIVER_INVALID;
    }
    if synth_mode < SYNTH_DIRECT || synth_mode > SYNTH_MIXED_ROUNDING_B1 {
        return ERR_SYNTH_MODE_INVALID;
    }
    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {
        return ERR_PRECISION_RANGE;
    }
    if synth_mode == SYNTH_DIRECT {
        let cap: u64 = if table_profile == DIRECT_TABLE_EXT_72 {
            MAX_DIRECT_EXT_72_BITS
        } else if table_profile == DIRECT_TABLE_EXT_128 {
            MAX_DIRECT_EXT_128_BITS
        } else {
            return ERR_PRECISION_RANGE;
        };
        if k_bits > cap {
            return ERR_DIRECT_PRECISION_EXCEEDED;
        }
    }
    if synth_mode == SYNTH_MIXED_FALLBACK || synth_mode == SYNTH_MIXED_ROUNDING_B1 {
        if !fresh_rng || rng_stream_id == 0u64 || deterministic_lane {
            return ERR_SEED_NOT_FRESH;
        }
    }
    let max_a: u8 = if synth_mode == SYNTH_DIRECT {
        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S2 }
    } else if synth_mode == SYNTH_FALLBACK {
        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S2 }
    } else if synth_mode == SYNTH_MIXED_FALLBACK {
        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S2 }
    } else if synth_mode == SYNTH_ROSS_SELINGER {
        ASSURANCE_S4
    } else if synth_mode == SYNTH_CONSTRUCTIVE_4LOG10 {
        ASSURANCE_S5
    } else if synth_mode == SYNTH_CATALYTIC_CMA {
        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S4 }
    } else {
        ASSURANCE_S4
    };
    if claimed_assurance > max_a {
        return ERR_ASSURANCE_PROMOTION;
    }
    ERR_OK
}

/// 13. Exact Residual-Rotation T-Cost & Rational Error-Budget Composition:
///     verifies `total_t == residual_rotations * per_rot_t` and
///     `(residual_rotations * eps_num) / eps_den <= budget_num / budget_den`
///     via exact overflow-checked cross-multiplication in `u128` (zero floats).
pub fn g1_residual_cost_and_error_checked(
    residual_rotations: u64,
    per_rot_t: u64,
    eps_num: u64,
    eps_den: u64,
    budget_num: u64,
    budget_den: u64,
) -> (out: (bool, u128, u128))
    ensures
        out.0 <==> (
            eps_den >= 1u64
                && budget_den >= 1u64
                && eps_num <= eps_den
                && budget_num <= budget_den
                && ((residual_rotations as nat) * (eps_num as nat)) * (budget_den as nat)
                    <= u128::MAX as nat
                && ((residual_rotations as nat) * (eps_num as nat)) * (budget_den as nat)
                    <= (budget_num as nat) * (eps_den as nat)
        ),
        out.0 ==> (
            out.1 as nat == (residual_rotations as nat) * (per_rot_t as nat)
                && out.2 as nat == (residual_rotations as nat) * (eps_num as nat)
        ),
        !out.0 ==> (out.1 == 0u128 && out.2 == 0u128),
{
    if eps_den < 1u64 || budget_den < 1u64 || eps_num > eps_den || budget_num > budget_den {
        return (false, 0u128, 0u128);
    }
    proof {
        assert((residual_rotations as nat) * (per_rot_t as nat) <= (u64::MAX as nat) * (u64::MAX as nat))
            by (nonlinear_arith)
            requires
                residual_rotations <= u64::MAX,
                per_rot_t <= u64::MAX;
        assert((residual_rotations as nat) * (eps_num as nat) <= (u64::MAX as nat) * (u64::MAX as nat))
            by (nonlinear_arith)
            requires
                residual_rotations <= u64::MAX,
                eps_num <= u64::MAX;
        assert((budget_num as nat) * (eps_den as nat) <= (u64::MAX as nat) * (u64::MAX as nat))
            by (nonlinear_arith)
            requires
                budget_num <= u64::MAX,
                eps_den <= u64::MAX;
    }
    let total_t: u128 = (residual_rotations as u128) * (per_rot_t as u128);
    let total_eps_num: u128 = (residual_rotations as u128) * (eps_num as u128);
    let bden128: u128 = budget_den as u128;
    let lim: u128 = u128::MAX / bden128;
    if total_eps_num > lim {
        proof {
            assert((total_eps_num as nat) * (bden128 as nat) > u128::MAX as nat) by (nonlinear_arith)
                requires
                    total_eps_num > lim,
                    bden128 >= 1u128,
                    lim == u128::MAX / bden128;
        }
        return (false, 0u128, 0u128);
    }
    proof {
        assert((total_eps_num as nat) * (bden128 as nat) <= u128::MAX as nat) by (nonlinear_arith)
            requires
                total_eps_num <= lim,
                bden128 >= 1u128,
                lim == u128::MAX / bden128;
    }
    let lhs: u128 = total_eps_num * bden128;
    let rhs: u128 = (budget_num as u128) * (eps_den as u128);
    if lhs > rhs {
        return (false, 0u128, 0u128);
    }
    (true, total_t, total_eps_num)
}

/// 14. Honest `S0..S5` cost-basis & assurance ceiling lookup across all 7 synthesis regimes.
pub fn synth_mode_assurance_and_basis(
    synth_mode: u8,
    has_certified_table: bool,
) -> (out: (bool, u8, u8))
    ensures
        out.0 <==> synth_mode_valid_spec(synth_mode),
        out.0 ==> (
            out.1 == synth_mode_max_assurance_spec(synth_mode, has_certified_table)
                && out.2 == synth_mode_cost_basis_spec(synth_mode, has_certified_table)
        ),
        !out.0 ==> (out.1 == 0u8 && out.2 == 0u8),
{
    if synth_mode == SYNTH_DIRECT {
        if has_certified_table {
            (true, ASSURANCE_S5, BASIS_EXACT)
        } else {
            (true, ASSURANCE_S2, BASIS_MODEL)
        }
    } else if synth_mode == SYNTH_FALLBACK {
        if has_certified_table {
            (true, ASSURANCE_S5, BASIS_BOUND)
        } else {
            (true, ASSURANCE_S2, BASIS_MODEL)
        }
    } else if synth_mode == SYNTH_MIXED_FALLBACK {
        if has_certified_table {
            (true, ASSURANCE_S5, BASIS_BOUND)
        } else {
            (true, ASSURANCE_S2, BASIS_MODEL)
        }
    } else if synth_mode == SYNTH_ROSS_SELINGER {
        (true, ASSURANCE_S4, BASIS_FIT)
    } else if synth_mode == SYNTH_CONSTRUCTIVE_4LOG10 {
        (true, ASSURANCE_S5, BASIS_BOUND)
    } else if synth_mode == SYNTH_CATALYTIC_CMA {
        if has_certified_table {
            (true, ASSURANCE_S5, BASIS_EXACT)
        } else {
            (true, ASSURANCE_S4, BASIS_BOUND)
        }
    } else if synth_mode == SYNTH_MIXED_ROUNDING_B1 {
        (true, ASSURANCE_S4, BASIS_BOUND)
    } else {
        (false, 0u8, 0u8)
    }
}

} // verus!
