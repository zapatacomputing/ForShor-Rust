//! Shipped Modular RNS / Lookup / Phase-Fixup / ModDiv / Dyadic-Torus S5 Verified Kernel
//! (`rns_arith_s5_core`).
//!
//! This EXACT file is:
//!   1. Verified & compiled directly by `verus --no-cheating --compile` into
//!      `librns_arith_s5_core.rlib` linked into the shipped unified `forshor` CLI binary.
//!   2. Designed for deterministic Charon (`nightly-2026-11-25`) -> Aeneas -> Lean `v4.36.0`
//!      extraction with ZERO erased `requires`, ZERO `Vec`/closures/traits, ZERO floats,
//!      `#![forbid(unsafe_code)]`, ZERO Verus escapes, and live callers across
//!      modular schema, cost, and verification crates.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

pub const ENC_UNSIGNED: u8 = 0;
pub const ENC_SIGNED_2C: u8 = 1;
pub const ENC_CANONICAL_MOD: u8 = 2;
pub const ENC_OFFSET_UNSIGNED: u8 = 3;
pub const ENC_LAZY_BOUNDED: u8 = 4;
pub const ENC_COSET_PADDED: u8 = 5;
pub const ENC_DYADIC_TORUS: u8 = 6;
pub const ENC_TRIMMED_UNSIGNED: u8 = 7;
pub const ENC_RESERVED_8: u8 = 8;
pub const ENC_RESERVED_9: u8 = 9;

pub const COERCION_TIER_FREE: u8 = 0;
pub const COERCION_TIER_EXACT: u8 = 1;
pub const COERCION_TIER_MODEL: u8 = 2;
pub const COERCION_TIER_FORBIDDEN: u8 = 3;

pub const MAX_LOOKUP_A: u64 = 20;
pub const MAX_ANF_A: u64 = 16;
pub const MAX_PHASE_A: u64 = 24;
pub const MAX_K_LANES: u64 = 1024;
pub const MAX_LANE_W: u64 = 65_536;
pub const MAX_PAYLOAD_W: u64 = 128;
pub const MAX_TORUS_F: u64 = 64;
pub const MAX_TORUS_DIFF: u64 = 30;
pub const MAX_TORUS_MCRT: u64 = 100_000_000;
pub const MAX_TORUS_DEN: u64 = 1_000_000_000;

pub const R_INJECT_NONE_R1: u8 = 0;
pub const R_INJECT_STAGE1_WINDOW0: u8 = 1;
pub const R_INJECT_STAGE4_CRT: u8 = 4;

pub const LANE_MODE_OFFSET_UNSIGNED: u8 = 0;
pub const LANE_MODE_TRIMMED_UNSIGNED: u8 = 1;

pub const RETENTION_MODE_NONE_PER_SHOT: u8 = 0;
pub const RETENTION_MODE_EQ_A5_REFUTED_S2: u8 = 1;
pub const RETENTION_MODE_ABEL_STAGE1_PROVED: u8 = 2;

pub const Q32_ONE: u64 = 4_294_967_296u64; // 2^32
pub const Q48_ONE: u128 = 281_474_976_710_656u128; // 2^48
pub const PPB_SCALE: u64 = 1_000_000_000u64; // 10^9
pub const MAX_ABEL_T: u64 = 1_152_921_504_606_846_976u64; // 2^60
pub const MAX_ABEL_DEN: u64 = 1_152_921_504_606_846_976u64; // 2^60
pub const MAX_ABEL_SHOTS: u64 = 1_024u64;
/// Exact ceiling ceil(2^32 * ln(2) / pi) = 947_622_687.
pub const Q32_LN2_OVER_PI_HI: u64 = 947_622_687u64;
/// Exact ceiling ceil(2^32 * 2.30 / ln(2)) = 14_251_554_444.
pub const Q32_C_ABEL_OVER_LN2_HI: u64 = 14_251_554_444u64;

pub open spec fn pow2(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        2 * pow2((k - 1) as nat)
    }
}

proof fn lemma_shift_u64_eq_pow2(k: u64)
    requires
        k < 64,
    ensures
        ((1u64 << k) as nat) == pow2(k as nat),
    decreases k,
{
    if k == 0 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    } else {
        lemma_shift_u64_eq_pow2((k - 1) as u64);
        let km1 = (k - 1) as u64;
        assert(km1 < 63);
        assert((1u64 << (km1 + 1)) == 2u64 * (1u64 << km1)) by (bit_vector)
            requires km1 < 63;
    }
}

proof fn lemma_shift_u128_eq_pow2(k: u64)
    requires
        k < 128,
    ensures
        ((1u128 << k) as nat) == pow2(k as nat),
    decreases k,
{
    if k == 0 {
        assert((1u128 << 0u64) == 1u128) by (bit_vector);
    } else {
        lemma_shift_u128_eq_pow2((k - 1) as u64);
        let km1 = (k - 1) as u64;
        assert(km1 < 127);
        assert((1u128 << (km1 + 1)) == 2u128 * (1u128 << km1)) by (bit_vector)
            requires km1 < 127;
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

proof fn lemma_pow2_ge_add1(k: nat)
    ensures
        pow2(k) >= k + 1,
    decreases k,
{
    if k > 0 {
        lemma_pow2_ge_add1((k - 1) as nat);
    }
}

// ============================================================================
// 1. Algebraic Type-Compatibility & Anti-Promotion Guards
// ============================================================================

/// 1. Bidirectional encoding + ContextAlgebra unification guard (blocks measurement under coherent control, -I kickback,
///    unnormalized LazyBounded/OffsetUnsigned leaks, and unverified MX modules).
pub fn compat_check_ok(
    req_coherent_ctrl: bool,
    req_adjoint: bool,
    prov_coherent_ctrl: bool,
    prov_global_phase_exact: bool,
    prov_adjoint: bool,
    prov_uses_mx: bool,
    prov_f2_verified: bool,
    consumer_enc: u8,
    provider_enc: u8,
    has_normalizer: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            (!req_coherent_ctrl || (prov_coherent_ctrl && prov_global_phase_exact && !prov_uses_mx))
            && (!req_adjoint || (prov_adjoint && !prov_uses_mx))
            && (!prov_uses_mx || prov_f2_verified)
            && (consumer_enc <= 6u8 && provider_enc <= 6u8)
            && (provider_enc == consumer_enc
                || (has_normalizer && consumer_enc == 2u8 && (provider_enc == 3u8 || provider_enc == 4u8)))
        ),
{
    let coh_ok: bool = !req_coherent_ctrl || (prov_coherent_ctrl && prov_global_phase_exact && !prov_uses_mx);
    let adj_ok: bool = !req_adjoint || (prov_adjoint && !prov_uses_mx);
    let mx_ok: bool = !prov_uses_mx || prov_f2_verified;
    let enc_ok: bool = (consumer_enc <= 6u8 && provider_enc <= 6u8)
        && (provider_enc == consumer_enc
            || (has_normalizer && consumer_enc == 2u8 && (provider_enc == 3u8 || provider_enc == 4u8)));
    coh_ok && adj_ok && mx_ok && enc_ok
}

/// 2. Mechanical S0-S5 anti-promotion ceiling enforcing honest MODEL/S2 caps on
///    model-based retention assumptions, wide floor(sqrt(2^a)) phase-lookup shortcuts,
///    and unverified MX routes, and S4 cap on fallbacks.
pub fn rns_assurance_ceiling_ok(
    claimed_rank: u8,
    has_model_retention: bool,
    has_vphase_shortcut: bool,
    used_fallback: bool,
    uses_mx_unverified: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            claimed_rank
                <= (if has_model_retention || has_vphase_shortcut || uses_mx_unverified {
                    2u8
                } else if used_fallback {
                    4u8
                } else {
                    5u8
                })
        ),
{
    let max_rank: u8 = if has_model_retention || has_vphase_shortcut || uses_mx_unverified {
        2u8
    } else if used_fallback {
        4u8
    } else {
        5u8
    };
    claimed_rank <= max_rank
}

/// 2b. Full 10-encoding Coercion Graph edge classifier (`0..9` -> Tiers `0..3`).
///     - `0`: Tier-0 free (0 ANDs, EXACT, S5)
///     - `1`: Tier-1 exact reversible cost (EXACT/BOUND, S5)
///     - `2`: Tier-2 lossy / MODEL-capped (S2/MODEL ceiling, e.g., FixedUnit DyadicTorus)
///     - `3`: Tier-3 MATHEMATICALLY FORBIDDEN (`⊥`, hard static refusal!)
///     NOTE: `ENC_DYADIC_TORUS (6)` enforces host torus admissibility and FixedUnit (Tier-2)
///     even on identity `6 -> 6` transitions!
pub fn coercion_edge_tier(
    from_enc: u8,
    to_enc: u8,
    has_normalizer: bool,
    allow_torus_host: bool,
    fixed_torus_unit: bool,
) -> (tier: u8)
    ensures
        tier <= 3u8,
        tier == (if from_enc > 9u8 || to_enc > 9u8 {
            3u8
        } else if from_enc == 6u8 && to_enc == 6u8 {
            if !allow_torus_host { 3u8 } else if fixed_torus_unit { 2u8 } else { 0u8 }
        } else if from_enc == to_enc {
            0u8
        } else if (from_enc == 2u8 && to_enc == 7u8)
            || (from_enc == 2u8 && to_enc == 4u8)
            || (from_enc == 0u8 && to_enc == 1u8)
            || (from_enc == 8u8 && to_enc == 9u8)
        {
            0u8
        } else if (from_enc == 1u8 && (to_enc == 0u8 || to_enc == 3u8))
            || (has_normalizer && (from_enc == 4u8 || from_enc == 3u8) && to_enc == 2u8)
            || (from_enc == 2u8 && to_enc == 5u8)
            || (from_enc == 5u8 && to_enc == 2u8)
            || (from_enc == 2u8 && to_enc == 0u8)
            || (from_enc == 9u8 && to_enc == 8u8)
        {
            1u8
        } else if (from_enc == 0u8 || from_enc == 2u8) && to_enc == 6u8 && allow_torus_host {
            if fixed_torus_unit { 2u8 } else { 1u8 }
        } else {
            3u8
        }),
{
    if from_enc > 9u8 || to_enc > 9u8 {
        return 3u8;
    }
    if from_enc == 6u8 && to_enc == 6u8 {
        if !allow_torus_host {
            return 3u8;
        }
        if fixed_torus_unit {
            return 2u8;
        }
        return 0u8;
    }
    if from_enc == to_enc {
        return 0u8;
    }
    match from_enc {
        0u8 => {
            if to_enc == 1u8 {
                0u8
            } else if to_enc == 6u8 && allow_torus_host {
                if fixed_torus_unit { 2u8 } else { 1u8 }
            } else {
                3u8
            }
        }
        1u8 => {
            if to_enc == 0u8 || to_enc == 3u8 { 1u8 } else { 3u8 }
        }
        2u8 => {
            if to_enc == 7u8 || to_enc == 4u8 {
                0u8
            } else if to_enc == 5u8 || to_enc == 0u8 {
                1u8
            } else if to_enc == 6u8 && allow_torus_host {
                if fixed_torus_unit { 2u8 } else { 1u8 }
            } else {
                3u8
            }
        }
        3u8 => {
            if has_normalizer && to_enc == 2u8 { 1u8 } else { 3u8 }
        }
        4u8 => {
            if has_normalizer && to_enc == 2u8 { 1u8 } else { 3u8 }
        }
        5u8 => {
            if to_enc == 2u8 { 1u8 } else { 3u8 }
        }
        8u8 => {
            if to_enc == 9u8 { 0u8 } else { 3u8 }
        }
        9u8 => {
            if to_enc == 8u8 { 1u8 } else { 3u8 }
        }
        _ => 3u8,
    }
}

/// 2c. Single unified S0-S5 anti-promotion firewall over `MetricBasisVec::aggregate_basis`,
///     `used_fallback`, `uses_mx_unverified`, and 10-encoding `coercion_tier`.
///     - `agg_basis_rank`: `6=EXACT, 5=CONVENTION, 4=BOUND, 3=FIT` -> S5 (`5`),
///       `2=MODEL` -> S2 (`2`), `1=EMPIRICAL, 0=HEURISTIC` -> S0 (`0`).
///     - `coercion_tier >= 3` (Tier-3 FORBIDDEN) ALWAYS returns `false`.
pub fn unified_assurance_ceiling_ok(
    claimed_rank: u8,
    agg_basis_rank: u8,
    used_fallback: bool,
    uses_mx_unverified: bool,
    coercion_tier: u8,
) -> (ok: bool)
    ensures
        ok <==> (
            coercion_tier < 3u8
            && agg_basis_rank <= 6u8
            && claimed_rank <= (
                if agg_basis_rank <= 1u8 {
                    0u8
                } else if agg_basis_rank == 2u8 || coercion_tier == 2u8 || uses_mx_unverified {
                    2u8
                } else if used_fallback {
                    4u8
                } else {
                    5u8
                }
            )
        ),
{
    if coercion_tier >= 3u8 || agg_basis_rank > 6u8 {
        return false;
    }
    let cap: u8 = if agg_basis_rank <= 1u8 {
        0u8
    } else if agg_basis_rank == 2u8 || coercion_tier == 2u8 || uses_mx_unverified {
        2u8
    } else if used_fallback {
        4u8
    } else {
        5u8
    };
    claimed_rank <= cap
}

// ============================================================================
// 2. Table Lookup Providers (Shared Unary-Iteration; Rolling/Bilinear ANF)
// ============================================================================

/// 3. Shared unary-iteration lookup ANDs: `2^a - a - 1` (output-width-independent).
pub fn unary_shared_lookup_ands(a: u64, k: u64, lane_w: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1 <= a && a <= MAX_LOOKUP_A && 1 <= k && k <= MAX_K_LANES && 1 <= lane_w && lane_w <= MAX_LANE_W),
        out.is_some() ==> (out.unwrap() as nat) == pow2(a as nat) - (a as nat) - 1,
{
    let ok: bool = a >= 1u64 && a <= 20u64 && k >= 1u64 && k <= 1024u64 && lane_w >= 1u64 && lane_w <= 65_536u64;
    if !ok {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(a);
        lemma_pow2_ge_add1(a as nat);
    }
    let p: u64 = 1u64 << a;
    Some(p - a - 1u64)
}

/// 4. Rolling ANF degree->=2 subset product ANDs: `2^a - a - 1`.
pub fn rolling_anf_lookup_ands(a: u64, k: u64, payload_w: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (2 <= a && a <= MAX_ANF_A && 1 <= k && k <= MAX_K_LANES && 1 <= payload_w && payload_w <= MAX_PAYLOAD_W),
        out.is_some() ==> (out.unwrap() as nat) == pow2(a as nat) - (a as nat) - 1,
{
    let ok: bool = a >= 2u64 && a <= 16u64 && k >= 1u64 && k <= 1024u64 && payload_w >= 1u64 && payload_w <= 128u64;
    if !ok {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(a);
        lemma_pow2_ge_add1(a as nat);
    }
    let p: u64 = 1u64 << a;
    Some(p - a - 1u64)
}

/// 5. Rolling ANF scratch qubits: `(2^a - a - 1) + payload_w` (decoupled from `k`).
pub fn rolling_anf_scratch_q(a: u64, payload_w: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (2 <= a && a <= MAX_ANF_A && 1 <= payload_w && payload_w <= MAX_PAYLOAD_W),
        out.is_some() ==> (out.unwrap() as nat) == pow2(a as nat) - (a as nat) - 1 + (payload_w as nat),
{
    let ok: bool = a >= 2u64 && a <= 16u64 && payload_w >= 1u64 && payload_w <= 128u64;
    if !ok {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(a);
        lemma_pow2_ge_add1(a as nat);
        lemma_pow2_mono(a as nat, 16);
        assert(pow2(16) == 65_536) by (compute_only);
    }
    let p: u64 = 1u64 << a;
    Some((p - a - 1u64) + payload_w)
}

/// 6. Bilinear ANF forward table lookup (`a = n1 + n2`):
///    `(2^n1 - n1 - 1) + (2^n2 - n2 - 1) + cross_nnz` with `cross_nnz <= (2^n1 - 1)*(2^n2 - 1)`.
///    At dense worst case `cross_nnz = (2^n1 - 1)*(2^n2 - 1)`, total equals `2^(n1+n2) - n1 - n2 - 1`
///    (247 ANDs at `n1 = n2 = 4`).
pub fn bilinear_anf_lookup_ands(n1: u64, n2: u64, cross_nnz: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (
            1 <= n1 && 1 <= n2 && n1 + n2 <= MAX_ANF_A
            && (cross_nnz as nat) <= (pow2(n1 as nat) - 1) * (pow2(n2 as nat) - 1)
        ),
        out.is_some() ==> (
            (out.unwrap() as nat)
                == (pow2(n1 as nat) - (n1 as nat) - 1)
                    + (pow2(n2 as nat) - (n2 as nat) - 1)
                    + (cross_nnz as nat)
        ),
{
    let dims_ok: bool = n1 >= 1u64 && n2 >= 1u64 && n1 <= 16u64 && n2 <= 16u64 && n1 + n2 <= 16u64;
    if !dims_ok {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(n1);
        lemma_shift_u64_eq_pow2(n2);
        lemma_pow2_ge_add1(n1 as nat);
        lemma_pow2_ge_add1(n2 as nat);
        lemma_pow2_mono(n1 as nat, 16);
        lemma_pow2_mono(n2 as nat, 16);
        assert(pow2(16) == 65_536) by (compute_only);
        assert((pow2(n1 as nat) - 1) * (pow2(n2 as nat) - 1) <= 65_535 * 65_535) by (nonlinear_arith)
            requires pow2(n1 as nat) <= 65_536, pow2(n2 as nat) <= 65_536,
                     pow2(n1 as nat) >= 2, pow2(n2 as nat) >= 2;
    }
    let p1: u64 = 1u64 << n1;
    let p2: u64 = 1u64 << n2;
    let max_cross: u64 = (p1 - 1u64) * (p2 - 1u64);
    if cross_nnz > max_cross {
        return None;
    }
    let s1: u64 = p1 - n1 - 1u64;
    let s2: u64 = p2 - n2 - 1u64;
    Some(s1 + s2 + cross_nnz)
}

// ============================================================================
// 3. Boolean Phase-Fixup Providers (Split-ANF, Half-DFS, Universal-CZ, BenchSqrt)
// ============================================================================

/// 7. Constructive Split-ANF phase lookup ANDs (= scratch Q):
///    `2^floor(a/2) + 2^ceil(a/2) - a - 2`.
pub fn split_anf_phase_ands(a: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1 <= a && a <= MAX_PHASE_A),
        out.is_some() ==> (
            (out.unwrap() as nat) == pow2((a as nat) / 2) + pow2(((a as nat) + 1) / 2) - (a as nat) - 2
        ),
{
    if a < 1u64 || a > 24u64 {
        return None;
    }
    let lo: u64 = a / 2u64;
    let hi: u64 = (a + 1u64) / 2u64;
    proof {
        assert(lo <= 12u64 && hi <= 12u64);
        assert((lo as nat) + (hi as nat) == a as nat);
        lemma_shift_u64_eq_pow2(lo);
        lemma_shift_u64_eq_pow2(hi);
        lemma_pow2_ge_add1(lo as nat);
        lemma_pow2_ge_add1(hi as nat);
        lemma_pow2_mono(lo as nat, 12);
        lemma_pow2_mono(hi as nat, 12);
        assert(pow2(12) == 4_096) by (compute_only);
    }
    let p_lo: u64 = 1u64 << lo;
    let p_hi: u64 = 1u64 << hi;
    Some(p_lo + p_hi - a - 2u64)
}

/// 8. Half-DFS Boolean phase table AND count:
///    `(2^n1 - n1 - 1) + (2^n2 - n2 - 1)`.
pub fn half_dfs_phase_ands(n1: u64, n2: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1 <= n1 && 1 <= n2 && n1 + n2 <= MAX_PHASE_A),
        out.is_some() ==> (
            (out.unwrap() as nat) == (pow2(n1 as nat) - (n1 as nat) - 1) + (pow2(n2 as nat) - (n2 as nat) - 1)
        ),
{
    let ok: bool = n1 >= 1u64 && n2 >= 1u64 && n1 <= 24u64 && n2 <= 24u64 && n1 + n2 <= 24u64;
    if !ok {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(n1);
        lemma_shift_u64_eq_pow2(n2);
        lemma_pow2_ge_add1(n1 as nat);
        lemma_pow2_ge_add1(n2 as nat);
        lemma_pow2_mono(n1 as nat, 24);
        lemma_pow2_mono(n2 as nat, 24);
        assert(pow2(24) == 16_777_216) by (compute_only);
    }
    let p1: u64 = (1u64 << n1) - n1 - 1u64;
    let p2: u64 = (1u64 << n2) - n2 - 1u64;
    Some(p1 + p2)
}

/// 9. Half-DFS peak ancilla count: `(2^n1 - n1 - 1) + (n2 - 1)`.
pub fn half_dfs_phase_anc_q(n1: u64, n2: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1 <= n1 && 1 <= n2 && n1 + n2 <= MAX_PHASE_A),
        out.is_some() ==> (
            (out.unwrap() as nat) == (pow2(n1 as nat) - (n1 as nat) - 1) + ((n2 as nat) - 1)
        ),
{
    let ok: bool = n1 >= 1u64 && n2 >= 1u64 && n1 <= 24u64 && n2 <= 24u64 && n1 + n2 <= 24u64;
    if !ok {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(n1);
        lemma_pow2_ge_add1(n1 as nat);
        lemma_pow2_mono(n1 as nat, 24);
        assert(pow2(24) == 16_777_216) by (compute_only);
    }
    let p1: u64 = (1u64 << n1) - n1 - 1u64;
    Some(p1 + (n2 - 1u64))
}

/// 10. Universal all-to-all CZ phase recipes (`a in 5..=8`): `K = 4, 7, 11, 17` ANDs.
pub fn universal_cz_phase_ands(a: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (5 <= a && a <= 8),
        a == 5 ==> out == Some(4u64),
        a == 6 ==> out == Some(7u64),
        a == 7 ==> out == Some(11u64),
        a == 8 ==> out == Some(17u64),
{
    if a == 5u64 {
        Some(4u64)
    } else if a == 6u64 {
        Some(7u64)
    } else if a == 7u64 {
        Some(11u64)
    } else if a == 8u64 {
        Some(17u64)
    } else {
        None
    }
}

/// 11. Benchmark `floor(sqrt(2^a))` phase lookup (`0` for `a <= 2`); callers MUST enforce
///     the `S2/MODEL` cap whenever `a >= 7`.
pub fn bench_sqrt_phase_ands(a: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1 <= a && a <= MAX_PHASE_A),
        out.is_some() && a <= 2 ==> out.unwrap() == 0u64,
        out.is_some() && a > 2 ==> (
            (out.unwrap() as nat) * (out.unwrap() as nat) <= pow2(a as nat)
            && pow2(a as nat) < ((out.unwrap() as nat) + 1) * ((out.unwrap() as nat) + 1)
        ),
{
    if a < 1u64 || a > 24u64 {
        return None;
    }
    if a <= 2u64 {
        return Some(0u64);
    }
    proof {
        lemma_shift_u64_eq_pow2(a);
        lemma_pow2_mono(0, a as nat);
        lemma_pow2_mono(a as nat, 24);
        assert(pow2(0) == 1) by (compute_only);
        assert(pow2(24) == 16_777_216) by (compute_only);
    }
    let val: u64 = 1u64 << a;
    let mut lo: u64 = 1u64;
    let mut hi: u64 = 4_097u64;
    while lo + 1u64 < hi
        invariant
            1u64 <= lo && lo < hi && hi <= 4_097u64,
            val as nat == pow2(a as nat),
            1u64 <= val && val <= 16_777_216u64,
            (lo as nat) * (lo as nat) <= val as nat,
            (val as nat) < (hi as nat) * (hi as nat),
        decreases hi - lo,
    {
        let mid: u64 = lo + (hi - lo) / 2u64;
        proof {
            assert((mid as nat) * (mid as nat) <= 4_097 * 4_097) by (nonlinear_arith)
                requires mid <= 4_097u64;
        }
        let sq: u64 = mid * mid;
        if sq <= val {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

// ============================================================================
// 4. Signed Lane Add, Trimmed/Lazy Width Bounds & Non-Restoring ctz Divider
// ============================================================================

/// 12. Sign-extension-free signed-into-unsigned lane add ANDs (`b2 - 1`, 0 sign-ext wires).
pub fn signed_lane_add_ands(b1: u64, b2: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1 <= b1 && b1 <= b2 && b2 <= 64),
        out.is_some() ==> out.unwrap() == b2 - 1u64,
{
    if b1 < 1u64 || b1 > b2 || b2 > 64u64 {
        return None;
    }
    Some(b2 - 1u64)
}

/// 13. Trimmed unsigned lane width check: `L <= 32 && W1 <= 2^(L - ell)`.
pub fn trimmed_width_ok(ell: u64, w1_count: u64, l_bits: u64) -> (ok: bool)
    ensures
        ok <==> (
            1 <= ell && ell <= 31 && ell < l_bits && l_bits <= 32
            && 1 <= w1_count && (w1_count as nat) <= pow2((l_bits - ell) as nat)
        ),
{
    let range_ok: bool = ell >= 1u64 && ell <= 31u64 && l_bits > ell && l_bits <= 32u64 && w1_count >= 1u64;
    if !range_ok {
        return false;
    }
    let diff: u64 = l_bits - ell;
    proof {
        lemma_shift_u64_eq_pow2(diff);
    }
    let cap: u64 = 1u64 << diff;
    w1_count <= cap
}

/// 14. Lazy residue width check: `ceil(R / w3b) <= 2^(R - ell)`.
///     Exact tightness: `ell=21, w3b=3, R=24 => true`; `R=23 => false`!
pub fn lazy_residue_width_ok(ell: u64, w3b: u64, r_bits: u64) -> (ok: bool)
    ensures
        ok <==> (
            1 <= ell && ell <= 60 && 1 <= w3b && w3b <= 16
            && ell <= r_bits && r_bits <= ell + 16
            && ((((r_bits as nat) + (w3b as nat) - 1) as nat) / (w3b as nat)) <= pow2((r_bits - ell) as nat)
        ),
{
    let range_ok: bool = ell >= 1u64 && ell <= 60u64 && w3b >= 1u64 && w3b <= 16u64
        && r_bits >= ell && r_bits <= ell + 16u64;
    if !range_ok {
        return false;
    }
    let diff: u64 = r_bits - ell;
    proof {
        lemma_shift_u64_eq_pow2(diff);
    }
    let w3: u64 = (r_bits + w3b - 1u64) / w3b;
    let cap: u64 = 1u64 << diff;
    w3 <= cap
}

/// 15. Non-restoring `ctz(p-1)`-sliced conjugated divider ANDs (fwd + rev):
///     `2 * (D - ell + 1) * (ell - 1 - ctz_t)` for odd ell-bit prime (`1 <= ctz_t < ell`).
pub fn non_restoring_ctz_div_ands(d_bits: u64, ell: u64, ctz_t: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (2 <= ell && ell <= 64 && ell < d_bits && d_bits <= 128 && 1 <= ctz_t && ctz_t < ell),
        out.is_some() ==> (
            (out.unwrap() as nat)
                == 2 * (((d_bits - ell) as nat) + 1) * ((ell - 1 - ctz_t) as nat)
        ),
{
    let ok: bool = ell >= 2u64 && ell <= 64u64 && d_bits > ell && d_bits <= 128u64 && ctz_t >= 1u64 && ctz_t < ell;
    if !ok {
        return None;
    }
    let k_div: u64 = d_bits - ell;
    let step: u64 = ell - 1u64 - ctz_t;
    proof {
        assert((2u64 * (k_div + 1u64)) as nat * (step as nat) <= 2 * 128 * 64) by (nonlinear_arith)
            requires k_div <= 126u64, step <= 64u64;
    }
    Some(2u64 * (k_div + 1u64) * step)
}

// ============================================================================
// 5. Dyadic Torus Diameter & RNS Prime-Pool Certificate Guards
// ============================================================================

/// 16. Exact rational dyadic torus diameter AND strict nonwrapping check (zero floats):
///     - Strict nonwrapping: `M_CRT * (2^(-f) + 2^(-g_gap)) < 2^(mask_bits - f)`
///     - Caller bound: `M_CRT * (2^(-f) + 2^(-g_gap)) <= bound_num / bound_den` with `1 <= mask_bits < f_bits`.
pub fn dyadic_torus_diameter_ok(
    f_bits: u64,
    mask_bits: u64,
    m_crt: u64,
    g_gap: u64,
    bound_num: u64,
    bound_den: u64,
) -> (ok: bool)
    ensures
        ok <==> (
            2 <= f_bits && f_bits <= MAX_TORUS_F
            && 1 <= mask_bits && mask_bits < f_bits
            && 1 <= m_crt && m_crt <= MAX_TORUS_MCRT
            && 1 <= g_gap && g_gap <= MAX_TORUS_F
            && (if f_bits >= g_gap { f_bits - g_gap } else { g_gap - f_bits }) <= MAX_TORUS_DIFF
            && 1 <= bound_den && bound_den <= MAX_TORUS_DEN
            && bound_num <= bound_den
            && {
                let s: nat = if f_bits >= g_gap { f_bits as nat } else { g_gap as nat };
                (m_crt as nat) * (pow2((s - (f_bits as nat)) as nat) + pow2((s - (g_gap as nat)) as nat))
                    < pow2(((mask_bits as nat) + (s - (f_bits as nat))) as nat)
                && (m_crt as nat) * (pow2((s - (f_bits as nat)) as nat) + pow2((s - (g_gap as nat)) as nat)) * (bound_den as nat)
                    <= (bound_num as nat) * pow2(s)
            }
        ),
{
    let diff: u64 = if f_bits >= g_gap { f_bits - g_gap } else { g_gap - f_bits };
    let ok: bool = f_bits >= 2u64 && f_bits <= 64u64
        && mask_bits >= 1u64 && mask_bits < f_bits
        && m_crt >= 1u64 && m_crt <= 100_000_000u64
        && g_gap >= 1u64 && g_gap <= 64u64
        && diff <= 30u64
        && bound_den >= 1u64 && bound_den <= 1_000_000_000u64
        && bound_num <= bound_den;
    if !ok {
        return false;
    }
    let s: u64 = if f_bits >= g_gap { f_bits } else { g_gap };
    let sf: u64 = s - f_bits;
    let sg: u64 = s - g_gap;
    let nw_exp: u64 = mask_bits + sf;
    proof {
        lemma_shift_u128_eq_pow2(sf);
        lemma_shift_u128_eq_pow2(sg);
        lemma_shift_u128_eq_pow2(s);
        lemma_shift_u128_eq_pow2(nw_exp);
        lemma_pow2_mono(sf as nat, 30);
        lemma_pow2_mono(sg as nat, 30);
        lemma_pow2_mono(s as nat, 64);
        assert(pow2(30) == 1_073_741_824) by (compute_only);
        assert(pow2(64) == 18_446_744_073_709_551_616) by (compute_only);
    }
    let tf: u128 = 1u128 << sf;
    let tg: u128 = 1u128 << sg;
    let sum_t: u128 = tf + tg;
    proof {
        assert((m_crt as u128) * sum_t <= 100_000_000u128 * 2_147_483_648u128) by (nonlinear_arith)
            requires m_crt <= 100_000_000u64, sum_t <= 2_147_483_648u128;
    }
    let m_sum: u128 = (m_crt as u128) * sum_t;
    proof {
        assert(m_sum * (bound_den as u128) <= 214_748_364_800_000_000u128 * 1_000_000_000u128) by (nonlinear_arith)
            requires m_sum <= 214_748_364_800_000_000u128, bound_den <= 1_000_000_000u64;
        assert((bound_num as u128) * (1u128 << s) <= 1_000_000_000u128 * 18_446_744_073_709_551_616u128) by (nonlinear_arith)
            requires bound_num <= 1_000_000_000u64, (1u128 << s) <= 18_446_744_073_709_551_616u128;
    }
    let rhs_nw: u128 = 1u128 << nw_exp;
    let lhs: u128 = m_sum * (bound_den as u128);
    let rhs: u128 = (bound_num as u128) * (1u128 << s);
    m_sum < rhs_nw && lhs <= rhs
}

/// 17. Full RNS prime-pool admissibility guard: enforces `is_full_pool`,
///     exact capacity `log2(prod P) >= n_bits * W`, guard gap `>= f_bits`, and `zero_free_for_bases`
///     (ensuring zero-free residues across all `base_count` bases).
pub fn rns_pool_capacity_ok(
    n_bits: u64,
    w_windows: u64,
    log2_prod_lower: u64,
    guard_gap: u64,
    f_bits: u64,
    is_full_pool: bool,
    base_count: u64,
    zero_free_for_bases: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            is_full_pool
            && zero_free_for_bases
            && 1 <= n_bits && n_bits <= 65_536
            && 1 <= w_windows && w_windows <= 65_536
            && 1 <= base_count && base_count <= 64
            && 2 <= f_bits && f_bits <= 64
            && guard_gap >= f_bits
            && (log2_prod_lower as nat) >= (n_bits as nat) * (w_windows as nat)
        ),
{
    let flags_ok: bool = is_full_pool && zero_free_for_bases;
    let dims_ok: bool = n_bits >= 1u64 && n_bits <= 65_536u64
        && w_windows >= 1u64 && w_windows <= 65_536u64
        && base_count >= 1u64 && base_count <= 64u64
        && f_bits >= 2u64 && f_bits <= 64u64
        && guard_gap >= f_bits;
    if !(flags_ok && dims_ok) {
        return false;
    }
    proof {
        assert((n_bits as nat) * (w_windows as nat) <= 65_536 * 65_536) by (nonlinear_arith)
            requires n_bits <= 65_536u64, w_windows <= 65_536u64;
    }
    let req_bits: u64 = n_bits * w_windows;
    log2_prod_lower >= req_bits
}

// ============================================================================
// 6. Stage-(i) Random-r Injection, Correlated-Window Guard & Abel Q32 Bounds
// ============================================================================

/// 18. Stage-(i) Window-0 randomized-r injection admissibility guard:
///     - `r_injection_stage == 4` (`stage4_crt`) is ALWAYS forbidden (CRT drift blowup
///       `q(x)*(r*delta mod+- N)/N = Theta(1)` because `gcd(L, N) = 1 => delta != 0`).
///     - `is_random_unit == true` REQUIRES `r_injection_stage == 1` (`stage1_window0`).
///     - `is_random_unit == false` (`r = 1`) REQUIRES `r_injection_stage == 0` (`none_r1`).
pub fn rns_r_injection_ok(is_random_unit: bool, r_injection_stage: u8) -> (ok: bool)
    ensures
        ok <==> (
            r_injection_stage != R_INJECT_STAGE4_CRT
            && (if is_random_unit {
                r_injection_stage == R_INJECT_STAGE1_WINDOW0
            } else {
                r_injection_stage == R_INJECT_NONE_R1
            })
        ),
{
    if r_injection_stage == R_INJECT_STAGE4_CRT {
        return false;
    }
    if is_random_unit {
        r_injection_stage == R_INJECT_STAGE1_WINDOW0
    } else {
        r_injection_stage == R_INJECT_NONE_R1
    }
}

/// 19. Correlated-window lane-encoding guard:
///     - `lane_mode` must be `0` (`offset_unsigned`) or `1` (`trimmed_unsigned`).
///     - Correlated windows (`correlated_windows == true`) MUST use
///       `trimmed_unsigned` (`p_bad == 0`), refusing `offset_unsigned`.
pub fn rns_correlated_windows_lane_ok(correlated_windows: bool, lane_mode: u8) -> (ok: bool)
    ensures
        ok <==> (
            (lane_mode == LANE_MODE_OFFSET_UNSIGNED || lane_mode == LANE_MODE_TRIMMED_UNSIGNED)
            && (!correlated_windows || lane_mode == LANE_MODE_TRIMMED_UNSIGNED)
        ),
{
    if lane_mode != LANE_MODE_OFFSET_UNSIGNED && lane_mode != LANE_MODE_TRIMMED_UNSIGNED {
        return false;
    }
    if correlated_windows {
        lane_mode == LANE_MODE_TRIMMED_UNSIGNED
    } else {
        true
    }
}

/// 20. Verus-verified retention & Stage-(i) injection assurance ceiling:
///     - `stage4_crt` (4) or unknown `retention_mode` (> 2) -> ALWAYS `false`.
///     - `eq_a5_refuted_s2` (1): strictly capped at `S2/MODEL`.
///     - `abel_stage1_proved` (2): REQUIRES `is_random_unit && r_injection_stage == 1 && !fixed_torus_unit`,
///       and permits `S5/BOUND` (capped at `S2` under phase-lookup shortcut, `S4` under `used_fallback`) —
///       verified by the Aeneas-extracted Lean 4 bridge (`RnsArithS5V2Bridge`).
///     - `none_per_shot` (0): caps `dyadic_torus_random_unit` without `stage1_window0` at `S2/MODEL`,
///       caps `fixed_torus_unit` / phase-lookup shortcut at `S2`,
///       caps `used_fallback` at `S4`, and permits `S5` for Stage-(i)-verified per-shot circuits.
pub fn rns_retention_ceiling_ok(
    claimed_rank: u8,
    is_random_unit: bool,
    r_injection_stage: u8,
    retention_mode: u8,
    fixed_torus_unit: bool,
    has_vphase_shortcut: bool,
    used_fallback: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            r_injection_stage != R_INJECT_STAGE4_CRT
            && retention_mode <= RETENTION_MODE_ABEL_STAGE1_PROVED
            && (if retention_mode == RETENTION_MODE_EQ_A5_REFUTED_S2 {
                claimed_rank <= 2u8
            } else if retention_mode == RETENTION_MODE_ABEL_STAGE1_PROVED {
                is_random_unit
                    && r_injection_stage == R_INJECT_STAGE1_WINDOW0
                    && !fixed_torus_unit
                    && claimed_rank <= (if has_vphase_shortcut { 2u8 } else if used_fallback { 4u8 } else { 5u8 })
            } else {
                claimed_rank <= (if has_vphase_shortcut
                    || fixed_torus_unit
                    || (is_random_unit && r_injection_stage != R_INJECT_STAGE1_WINDOW0)
                {
                    2u8
                } else if used_fallback {
                    4u8
                } else {
                    5u8
                })
            })
        ),
{
    if r_injection_stage == R_INJECT_STAGE4_CRT || retention_mode > RETENTION_MODE_ABEL_STAGE1_PROVED {
        return false;
    }
    if retention_mode == RETENTION_MODE_EQ_A5_REFUTED_S2 {
        return claimed_rank <= 2u8;
    }
    if retention_mode == RETENTION_MODE_ABEL_STAGE1_PROVED {
        if !is_random_unit || r_injection_stage != R_INJECT_STAGE1_WINDOW0 || fixed_torus_unit {
            return false;
        }
        let cap: u8 = if has_vphase_shortcut { 2u8 } else if used_fallback { 4u8 } else { 5u8 };
        return claimed_rank <= cap;
    }
    let cap: u8 = if has_vphase_shortcut
        || fixed_torus_unit
        || (is_random_unit && r_injection_stage != R_INJECT_STAGE1_WINDOW0)
    {
        2u8
    } else if used_fallback {
        4u8
    } else {
        5u8
    };
    claimed_rank <= cap
}

/// 21. Prime-factor pre-screening guard: `p_min(N) > floor(T / 2)`.
///     Guarantees `gcd(xi, N) = 1` for every nonzero Fourier frequency `1 <= |xi| <= floor(T / 2)`.
pub fn rns_pmin_guard_ok(t_mod: u64, p_min_lower: u64) -> (ok: bool)
    ensures
        ok <==> (2u64 <= t_mod && t_mod <= MAX_ABEL_T && p_min_lower > t_mod / 2u64),
{
    if t_mod < 2u64 || t_mod > MAX_ABEL_T {
        return false;
    }
    p_min_lower > t_mod / 2u64
}

pub open spec fn ceil_div_nat(num: nat, den: nat) -> nat {
    if den == 0 {
        0
    } else {
        ((num + den - 1) as nat) / den
    }
}

pub open spec fn abel_u_q48_ceil(u_num: nat, u_den: nat) -> nat {
    ceil_div_nat(u_num * pow2(48), u_den)
}

pub open spec fn abel_bound_with_log2(u_num: nat, u_den: nat, log2_inv_u_q32: nat) -> nat {
    let u_q48 = abel_u_q48_ceil(u_num, u_den);
    let u_ln2_pi_q48 = ceil_div_nat(u_q48 * (Q32_LN2_OVER_PI_HI as nat), Q32_ONE as nat);
    let bracket = log2_inv_u_q32 + (Q32_C_ABEL_OVER_LN2_HI as nat);
    let raw = ceil_div_nat(u_ln2_pi_q48 * bracket, Q48_ONE as nat);
    if raw > (Q32_ONE as nat) { Q32_ONE as nat } else { raw }
}

proof fn lemma_ceil_div_unique(q: nat, num: nat, den: nat)
    requires
        den >= 1,
        q * den >= num,
        q > 0 ==> ((q - 1) as nat) * den < num,
        num == 0 ==> q == 0,
    ensures
        q == ceil_div_nat(num, den),
{
    if num == 0 {
        assert(((0nat + den - 1) as nat) / den == 0nat) by (nonlinear_arith)
            requires den >= 1;
    } else {
        assert(q >= 1) by (nonlinear_arith)
            requires q * den >= num, num >= 1, den >= 1;
        let nd1: nat = (num + den - 1) as nat;
        assert(q * den <= nd1) by (nonlinear_arith)
            requires ((q - 1) as nat) * den < num, q >= 1, den >= 1, nd1 == ((num + den - 1) as nat);
        assert(nd1 < (q + 1) * den) by (nonlinear_arith)
            requires q * den >= num, den >= 1, nd1 == ((num + den - 1) as nat);
        assert(q == nd1 / den) by (nonlinear_arith)
            requires q * den <= nd1, nd1 < (q + 1) * den, den >= 1;
    }
}

/// Private zero-overflow exact ceiling `ceil(num * 2^bits / den)` for `0 <= num < den <= 2^120`
/// and `1 <= bits <= 48`.
fn ceil_div_pow2_bits(num: u128, den: u128, bits: u64) -> (q: u128)
    requires
        1u128 <= den && (den as nat) <= pow2(120),
        num < den,
        1u64 <= bits && bits <= 48u64,
    ensures
        (q as nat) <= pow2(bits as nat),
        (q as nat) == ceil_div_nat((num as nat) * pow2(bits as nat), den as nat),
{
    let mut q: u128 = 0u128;
    let mut rem: u128 = num;
    let mut k: u64 = 0u64;
    proof {
        assert(pow2(0) == 1);
        assert(pow2(120) == 1_329_227_995_784_915_872_903_807_060_280_344_576nat) by (compute_only);
        assert(pow2(48) == 281_474_976_710_656nat) by (compute_only);
    }
    while k < bits
        invariant
            k <= bits && bits <= 48u64,
            1u128 <= den && (den as nat) <= 1_329_227_995_784_915_872_903_807_060_280_344_576nat,
            rem < den,
            (q as nat) < pow2(k as nat),
            (q as nat) * (den as nat) + (rem as nat) == (num as nat) * pow2(k as nat),
        decreases bits - k,
    {
        proof {
            lemma_pow2_mono(k as nat, 48nat);
            assert(pow2(48) == 281_474_976_710_656nat) by (compute_only);
            assert(pow2((k + 1) as nat) == 2 * pow2(k as nat));
        }
        let rem2: u128 = rem * 2u128;
        let q2: u128 = q * 2u128;
        if rem2 >= den {
            proof {
                assert(((q2 + 1u128) as nat) * (den as nat) + ((rem2 - den) as nat) == (num as nat) * pow2((k + 1) as nat))
                    by (nonlinear_arith)
                    requires
                        (q as nat) * (den as nat) + (rem as nat) == (num as nat) * pow2(k as nat),
                        pow2((k + 1) as nat) == 2 * pow2(k as nat),
                        q2 == 2 * q,
                        rem2 == 2 * rem,
                        rem2 >= den;
            }
            rem = rem2 - den;
            q = q2 + 1u128;
        } else {
            proof {
                assert((q2 as nat) * (den as nat) + (rem2 as nat) == (num as nat) * pow2((k + 1) as nat))
                    by (nonlinear_arith)
                    requires
                        (q as nat) * (den as nat) + (rem as nat) == (num as nat) * pow2(k as nat),
                        pow2((k + 1) as nat) == 2 * pow2(k as nat),
                        q2 == 2 * q,
                        rem2 == 2 * rem;
            }
            rem = rem2;
            q = q2;
        }
        k = k + 1u64;
    }
    proof {
        lemma_pow2_mono(bits as nat, 48nat);
        assert(pow2(48) == 281_474_976_710_656nat) by (compute_only);
    }
    let out: u128 = if rem > 0u128 { q + 1u128 } else { q };
    proof {
        if num == 0u128 {
            assert((q as nat) * (den as nat) + (rem as nat) == 0nat);
            assert(q == 0u128 && rem == 0u128) by (nonlinear_arith)
                requires (q as nat) * (den as nat) + (rem as nat) == 0nat, den >= 1u128;
        }
        if rem > 0u128 {
            assert((out as nat) * (den as nat) >= (num as nat) * pow2(bits as nat)) by (nonlinear_arith)
                requires (q as nat) * (den as nat) + (rem as nat) == (num as nat) * pow2(bits as nat),
                         rem < den, out == q + 1u128;
            assert(((out as nat) - 1) * (den as nat) < (num as nat) * pow2(bits as nat)) by (nonlinear_arith)
                requires (q as nat) * (den as nat) + (rem as nat) == (num as nat) * pow2(bits as nat),
                         rem > 0u128, out == q + 1u128;
        } else {
            assert((out as nat) * (den as nat) == (num as nat) * pow2(bits as nat));
            if out > 0u128 {
                assert(((out as nat) - 1) * (den as nat) < (num as nat) * pow2(bits as nat)) by (nonlinear_arith)
                    requires (out as nat) * (den as nat) == (num as nat) * pow2(bits as nat), den >= 1u128;
            }
        }
        lemma_ceil_div_unique(out as nat, (num as nat) * pow2(bits as nat), den as nat);
    }
    out
}

/// 22. Exact float-free Q32 outward-rounded upper bound for the Fourier-basis Abel retention loss
///     `B_Abel(T, W, eps_diam) = min(1, (u / pi) * (ln(1/u) + 2.30))`, where `u = (T / W) * (eps_num / eps_den)`.
///     Provably upper-bounds `exact_B_fourier` AND `abel_B_fourier` across all `2 <= T <= 2^60`, `1 <= W <= T/2`,
///     while remaining strictly conservative (>=).
pub fn rns_abel_retention_bound_q32(
    t_mod: u64,
    w_mask: u64,
    eps_num: u64,
    eps_den: u64,
) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (
            2u64 <= t_mod && t_mod <= MAX_ABEL_T
            && 1u64 <= w_mask && w_mask <= t_mod / 2u64
            && 1u64 <= eps_den && eps_den <= MAX_ABEL_DEN
            && eps_num <= eps_den
        ),
        out.is_some() ==> out.unwrap() <= Q32_ONE,
        out.is_some() && eps_num == 0u64 ==> out.unwrap() == 0u64,
        out.is_some() && (t_mod as nat) * (eps_num as nat) >= (w_mask as nat) * (eps_den as nat)
            ==> out.unwrap() == Q32_ONE,
        out.is_some() && eps_num > 0u64 && (t_mod as nat) * (eps_num as nat) < (w_mask as nat) * (eps_den as nat)
            ==> (
                out.unwrap() >= 1u64
                && forall|e: nat|
                    e < 120nat
                    && (t_mod as nat) * (eps_num as nat) * #[trigger] pow2(e) <= (w_mask as nat) * (eps_den as nat)
                    && (w_mask as nat) * (eps_den as nat) < (t_mod as nat) * (eps_num as nat) * pow2(e + 1)
                    ==> (
                        abel_bound_with_log2((t_mod as nat) * (eps_num as nat), (w_mask as nat) * (eps_den as nat), e * (Q32_ONE as nat))
                            <= (out.unwrap() as nat)
                        && (out.unwrap() as nat)
                            <= abel_bound_with_log2((t_mod as nat) * (eps_num as nat), (w_mask as nat) * (eps_den as nat), (e + 1) * (Q32_ONE as nat))
                    )
            ),
{
    let ok: bool = t_mod >= 2u64 && t_mod <= MAX_ABEL_T
        && w_mask >= 1u64 && w_mask <= t_mod / 2u64
        && eps_den >= 1u64 && eps_den <= MAX_ABEL_DEN
        && eps_num <= eps_den;
    if !ok {
        return None;
    }
    if eps_num == 0u64 {
        proof {
            assert((w_mask as nat) * (eps_den as nat) >= 1nat) by (nonlinear_arith)
                requires w_mask >= 1u64, eps_den >= 1u64;
        }
        return Some(0u64);
    }
    proof {
        assert((t_mod as u128) * (eps_num as u128) <= (MAX_ABEL_T as u128) * (MAX_ABEL_DEN as u128))
            by (nonlinear_arith)
            requires t_mod <= MAX_ABEL_T, eps_num <= MAX_ABEL_DEN;
        assert((t_mod as u128) * (eps_num as u128) >= 1u128)
            by (nonlinear_arith)
            requires t_mod >= 2u64, eps_num >= 1u64;
        assert((w_mask as u128) * (eps_den as u128) <= (MAX_ABEL_T as u128) * (MAX_ABEL_DEN as u128))
            by (nonlinear_arith)
            requires w_mask <= MAX_ABEL_T, eps_den <= MAX_ABEL_DEN;
        assert(pow2(120) == 1_329_227_995_784_915_872_903_807_060_280_344_576nat) by (compute_only);
        assert((MAX_ABEL_T as nat) * (MAX_ABEL_DEN as nat) == pow2(120)) by (nonlinear_arith)
            requires MAX_ABEL_T == 1_152_921_504_606_846_976u64,
                     MAX_ABEL_DEN == 1_152_921_504_606_846_976u64,
                     pow2(120) == 1_329_227_995_784_915_872_903_807_060_280_344_576nat;
    }
    let u_num: u128 = (t_mod as u128) * (eps_num as u128);
    let u_den: u128 = (w_mask as u128) * (eps_den as u128);
    if u_num >= u_den {
        return Some(Q32_ONE);
    }

    let mut e_exp: u64 = 0u64;
    let mut scaled_num: u128 = u_num;
    let half_den: u128 = u_den / 2u128;
    proof {
        assert(pow2(0) == 1);
    }
    while scaled_num <= half_den && e_exp < 120u64
        invariant
            e_exp <= 120u64,
            1u128 <= u_num && u_num < u_den && (u_den as nat) <= pow2(120),
            half_den == u_den / 2u128,
            1u128 <= scaled_num && scaled_num <= u_den,
            (scaled_num as nat) == (u_num as nat) * pow2(e_exp as nat),
        decreases 120u64 - e_exp,
    {
        proof {
            assert(pow2((e_exp + 1) as nat) == 2 * pow2(e_exp as nat));
            assert(2 * (scaled_num as nat) <= (u_den as nat)) by (nonlinear_arith)
                requires scaled_num <= half_den, half_den == u_den / 2u128;
            assert(2 * (scaled_num as nat) == (u_num as nat) * pow2((e_exp + 1) as nat)) by (nonlinear_arith)
                requires (scaled_num as nat) == (u_num as nat) * pow2(e_exp as nat),
                         pow2((e_exp + 1) as nat) == 2 * pow2(e_exp as nat);
        }
        scaled_num = scaled_num * 2u128;
        e_exp = e_exp + 1u64;
    }

    if e_exp == 120u64 && scaled_num <= half_den {
        proof {
            assert forall|e: nat|
                e < 120nat
                && (u_num as nat) * #[trigger] pow2(e) <= (u_den as nat)
                && (u_den as nat) < (u_num as nat) * pow2(e + 1)
                implies false by {
                lemma_pow2_mono(e + 1, 120nat);
                assert((u_num as nat) * pow2(e + 1) <= (u_num as nat) * pow2(120)) by (nonlinear_arith)
                    requires pow2(e + 1) <= pow2(120);
                assert(2 * ((u_num as nat) * pow2(120)) <= (u_den as nat)) by (nonlinear_arith)
                    requires (scaled_num as nat) == (u_num as nat) * pow2(120),
                             scaled_num <= half_den, half_den == u_den / 2u128;
            };
        }
        return Some(1u64);
    }

    // Now scaled_num <= u_den < 2 * scaled_num, with e_exp <= 120 (in fact e_exp < 120 because u_num >= 1, u_den <= 2^120).
    let rem0: u128 = u_den - scaled_num;
    let q32_u128: u128 = Q32_ONE as u128;
    let two_q32: u128 = 2u128 * q32_u128;
    let log2_inv_u_q32: u64 = if rem0 == 0u128 {
        e_exp * Q32_ONE
    } else {
        proof {
            assert(rem0 < scaled_num) by (nonlinear_arith)
                requires scaled_num > half_den, half_den == u_den / 2u128, rem0 == u_den - scaled_num;
            assert((scaled_num as nat) <= pow2(120));
        }
        let frac_y: u128 = ceil_div_pow2_bits(rem0, scaled_num, 32u64);
        proof {
            assert(pow2(32) == 4_294_967_296nat) by (compute_only);
        }
        if frac_y >= q32_u128 {
            (e_exp + 1u64) * Q32_ONE
        } else {
            let mut y: u128 = q32_u128 + frac_y;
            let mut lfrac: u64 = 0u64;
            let mut step: u64 = 0u64;
            proof {
                lemma_shift_u64_eq_pow2(32u64);
                assert((1u64 << 32u64) == Q32_ONE) by (bit_vector);
            }
            while step < 32u64
                invariant
                    step <= 32u64,
                    q32_u128 == 4_294_967_296u128,
                    two_q32 == 8_589_934_592u128,
                    q32_u128 <= y && y < two_q32,
                    (lfrac as nat) + pow2((32u64 - step) as nat) <= (Q32_ONE as nat),
                decreases 32u64 - step,
            {
                let bit_shift: u64 = 31u64 - step;
                let bit: u64 = 1u64 << bit_shift;
                proof {
                    lemma_shift_u64_eq_pow2(bit_shift);
                    assert(pow2((32u64 - step) as nat) == 2 * pow2(bit_shift as nat));
                    assert((y as nat) * (y as nat) >= (q32_u128 as nat) * (q32_u128 as nat))
                        by (nonlinear_arith)
                        requires y >= q32_u128, q32_u128 == 4_294_967_296u128;
                    assert((y as nat) * (y as nat) + (q32_u128 as nat) - 1 <= 4 * (q32_u128 as nat) * (q32_u128 as nat) - 3 * (q32_u128 as nat))
                        by (nonlinear_arith)
                        requires y >= q32_u128, y < two_q32, q32_u128 == 4_294_967_296u128, two_q32 == 8_589_934_592u128;
                }
                let sq: u128 = (y * y + (q32_u128 - 1u128)) / q32_u128;
                proof {
                    assert((sq as int) >= (q32_u128 as int)) by (nonlinear_arith)
                        requires
                            (y as int) * (y as int) >= (q32_u128 as int) * (q32_u128 as int),
                            q32_u128 == 4_294_967_296u128,
                            (sq as int) == ((y as int) * (y as int) + (q32_u128 as int) - 1) / (q32_u128 as int);
                    assert((sq as int) <= 4 * (q32_u128 as int) - 3) by (nonlinear_arith)
                        requires
                            (y as int) * (y as int) + (q32_u128 as int) - 1 <= 4 * (q32_u128 as int) * (q32_u128 as int) - 3 * (q32_u128 as int),
                            q32_u128 == 4_294_967_296u128,
                            (sq as int) == ((y as int) * (y as int) + (q32_u128 as int) - 1) / (q32_u128 as int);
                }
                if sq >= two_q32 {
                    lfrac = lfrac + bit;
                    y = (sq + 1u128) / 2u128;
                } else {
                    y = sq;
                }
                step = step + 1u64;
            }
            proof {
                assert(pow2(0) == 1);
            }
            e_exp * Q32_ONE + lfrac + 1u64
        }
    };

    let u_q48: u128 = ceil_div_pow2_bits(u_num, u_den, 48u64);
    proof {
        assert(pow2(48) == 281_474_976_710_656nat) by (compute_only);
        assert((u_q48 as int) >= 1) by (nonlinear_arith)
            requires
                (u_q48 as int) == ((u_num as int) * 281_474_976_710_656 + (u_den as int) - 1) / (u_den as int),
                u_num >= 1u128, u_den >= 1u128;
        assert(u_q48 * (Q32_LN2_OVER_PI_HI as u128) <= Q48_ONE * (Q32_LN2_OVER_PI_HI as u128))
            by (nonlinear_arith)
            requires u_q48 <= Q48_ONE, Q48_ONE == 281_474_976_710_656u128;
    }
    let u_ln2_pi_q48: u128 = (u_q48 * (Q32_LN2_OVER_PI_HI as u128) + (q32_u128 - 1u128)) / q32_u128;
    let bracket_q32: u128 = (log2_inv_u_q32 as u128) + (Q32_C_ABEL_OVER_LN2_HI as u128);
    proof {
        assert((u_ln2_pi_q48 as int) >= 1) by (nonlinear_arith)
            requires u_q48 >= 1u128, Q32_LN2_OVER_PI_HI == 947_622_687u64, q32_u128 == 4_294_967_296u128,
                     (u_ln2_pi_q48 as int) == ((u_q48 as int) * (Q32_LN2_OVER_PI_HI as int) + (q32_u128 as int) - 1) / (q32_u128 as int);
        assert((u_ln2_pi_q48 as int) <= (Q48_ONE as int)) by (nonlinear_arith)
            requires u_q48 <= Q48_ONE, Q32_LN2_OVER_PI_HI == 947_622_687u64, q32_u128 == 4_294_967_296u128,
                     Q48_ONE == 281_474_976_710_656u128,
                     (u_ln2_pi_q48 as int) == ((u_q48 as int) * (Q32_LN2_OVER_PI_HI as int) + (q32_u128 as int) - 1) / (q32_u128 as int);
        assert(bracket_q32 <= 125u128 * q32_u128) by (nonlinear_arith)
            requires e_exp <= 120u64, log2_inv_u_q32 <= (e_exp + 1u64) * Q32_ONE,
                     Q32_ONE == 4_294_967_296u64, q32_u128 == 4_294_967_296u128,
                     Q32_C_ABEL_OVER_LN2_HI == 14_251_554_444u64,
                     bracket_q32 == (log2_inv_u_q32 as u128) + (Q32_C_ABEL_OVER_LN2_HI as u128);
        assert(u_ln2_pi_q48 * bracket_q32 <= Q48_ONE * (125u128 * q32_u128)) by (nonlinear_arith)
            requires u_ln2_pi_q48 <= Q48_ONE, bracket_q32 <= 125u128 * q32_u128;
    }
    let prod: u128 = u_ln2_pi_q48 * bracket_q32;
    let raw_b_q32: u128 = (prod + (Q48_ONE - 1u128)) / Q48_ONE;
    let clamped_b_q32: u64 = if raw_b_q32 > q32_u128 {
        Q32_ONE
    } else {
        raw_b_q32 as u64
    };
    proof {
        assert((raw_b_q32 as int) >= 1) by (nonlinear_arith)
            requires u_ln2_pi_q48 >= 1u128, bracket_q32 >= 1u128, Q48_ONE == 281_474_976_710_656u128,
                     prod == u_ln2_pi_q48 * bracket_q32,
                     (raw_b_q32 as int) == ((prod as int) + (Q48_ONE as int) - 1) / (Q48_ONE as int);
        assert forall|e: nat|
            e < 120nat
            && (u_num as nat) * #[trigger] pow2(e) <= (u_den as nat)
            && (u_den as nat) < (u_num as nat) * pow2(e + 1)
            implies (
                abel_bound_with_log2(u_num as nat, u_den as nat, e * (Q32_ONE as nat))
                    <= (clamped_b_q32 as nat)
                && (clamped_b_q32 as nat)
                    <= abel_bound_with_log2(u_num as nat, u_den as nat, (e + 1) * (Q32_ONE as nat))
            ) by {
            // Prove e == e_exp from uniqueness of the power-of-2 bracket!
            if e < (e_exp as nat) {
                lemma_pow2_mono(e + 1, e_exp as nat);
                assert((u_num as nat) * pow2(e + 1) <= (u_num as nat) * pow2(e_exp as nat)) by (nonlinear_arith)
                    requires pow2(e + 1) <= pow2(e_exp as nat);
                assert(false);
            }
            if e > (e_exp as nat) {
                lemma_pow2_mono((e_exp as nat) + 1, e);
                assert(pow2((e_exp as nat) + 1) == 2 * pow2(e_exp as nat));
                assert((u_den as nat) < 2 * (scaled_num as nat)) by (nonlinear_arith)
                    requires scaled_num > half_den, half_den == u_den / 2u128;
                assert(2 * (scaled_num as nat) == (u_num as nat) * pow2((e_exp as nat) + 1)) by (nonlinear_arith)
                    requires (scaled_num as nat) == (u_num as nat) * pow2(e_exp as nat),
                             pow2((e_exp as nat) + 1) == 2 * pow2(e_exp as nat);
                assert((u_num as nat) * pow2((e_exp as nat) + 1) <= (u_num as nat) * pow2(e)) by (nonlinear_arith)
                    requires pow2((e_exp as nat) + 1) <= pow2(e);
                assert(false);
            }
            assert(e == (e_exp as nat));
            assert((e_exp as nat) * (Q32_ONE as nat) <= (log2_inv_u_q32 as nat));
            assert((log2_inv_u_q32 as nat) <= ((e_exp as nat) + 1) * (Q32_ONE as nat));
            let b_lo: nat = (e * (Q32_ONE as nat)) + (Q32_C_ABEL_OVER_LN2_HI as nat);
            let b_hi: nat = ((e + 1) * (Q32_ONE as nat)) + (Q32_C_ABEL_OVER_LN2_HI as nat);
            assert((u_ln2_pi_q48 as int) * (b_lo as int) <= (prod as int) && (prod as int) <= (u_ln2_pi_q48 as int) * (b_hi as int))
                by (nonlinear_arith)
                requires b_lo <= (bracket_q32 as nat), (bracket_q32 as nat) <= b_hi,
                         (prod as int) == (u_ln2_pi_q48 as int) * (bracket_q32 as int);
            assert(ceil_div_nat((u_ln2_pi_q48 as nat) * b_lo, Q48_ONE as nat) <= (raw_b_q32 as nat))
                by (nonlinear_arith)
                requires (u_ln2_pi_q48 as int) * (b_lo as int) <= (prod as int),
                         (raw_b_q32 as int) == ((prod as int) + (Q48_ONE as int) - 1) / (Q48_ONE as int),
                         Q48_ONE == 281_474_976_710_656u128;
            assert((raw_b_q32 as nat) <= ceil_div_nat((u_ln2_pi_q48 as nat) * b_hi, Q48_ONE as nat))
                by (nonlinear_arith)
                requires (prod as int) <= (u_ln2_pi_q48 as int) * (b_hi as int),
                         (raw_b_q32 as int) == ((prod as int) + (Q48_ONE as int) - 1) / (Q48_ONE as int),
                         Q48_ONE == 281_474_976_710_656u128;
        };
    }
    Some(clamped_b_q32)
}

pub open spec fn abel_p_keep_rej_spec(
    t_mod: nat,
    w_mask: nat,
    r_shots: nat,
    b_abel_q32: nat,
    eta_ppb: nat,
    eps_qft_ppb: nat,
    nonunit_ppb: nat,
    p_post_ppb: nat,
    p_ex0_ppb: nat,
) -> nat {
    let ppb: nat = PPB_SCALE as nat;
    let w_ppb: nat = ceil_div_nat(w_mask * ppb, t_mod);
    let b_ppb: nat = ceil_div_nat(b_abel_q32 * ppb, Q32_ONE as nat);
    let delta_u: nat = b_ppb + eta_ppb + eps_qft_ppb + nonunit_ppb;
    let p_a_loss: nat = w_ppb + p_ex0_ppb + delta_u;
    let ex0_loss: nat = r_shots * p_ex0_ppb;
    let r_delta: nat = r_shots * delta_u;
    if p_a_loss >= ppb || ex0_loss >= p_post_ppb {
        0nat
    } else {
        let p_a: nat = (ppb - p_a_loss) as nat;
        let eff_post: nat = (p_post_ppb - ex0_loss) as nat;
        let prod: nat = (p_a * eff_post) / ppb;
        if r_delta >= prod {
            0nat
        } else {
            (((prod - r_delta) as nat) * ppb) / p_post_ppb
        }
    }
}

pub open spec fn abel_p_keep_batch_spec(
    t_mod: nat,
    w_mask: nat,
    r_shots: nat,
    b_abel_q32: nat,
    eta_ppb: nat,
    eps_qft_ppb: nat,
    nonunit_ppb: nat,
    p_post_ppb: nat,
) -> nat {
    let ppb: nat = PPB_SCALE as nat;
    let w_ppb: nat = ceil_div_nat(w_mask * ppb, t_mod);
    let b_ppb: nat = ceil_div_nat(b_abel_q32 * ppb, Q32_ONE as nat);
    let delta_u: nat = b_ppb + eta_ppb + eps_qft_ppb + nonunit_ppb;
    let batch_loss: nat = r_shots * (w_ppb + delta_u);
    if batch_loss >= p_post_ppb {
        0nat
    } else {
        (((p_post_ppb - batch_loss) as nat) * ppb) / p_post_ppb
    }
}

/// 23. Exact inward-rounded ppb retention lower bounds `(p_keep_k_nonzero_rej_ppb, p_keep_batch_only_ppb)`
///     under Abel Fourier-basis retention conditioning, enforcing `p_min_lower > floor(T / 2)`.
pub fn rns_abel_p_keep_bounds_ppb(
    t_mod: u64,
    w_mask: u64,
    p_min_lower: u64,
    r_shots: u64,
    b_abel_q32: u64,
    eta_ppb: u64,
    eps_qft_ppb: u64,
    nonunit_ppb: u64,
    p_post_ppb: u64,
    p_ex0_ppb: u64,
) -> (out: Option<(u64, u64)>)
    ensures
        out.is_some() <==> (
            2u64 <= t_mod && t_mod <= MAX_ABEL_T
            && 1u64 <= w_mask && w_mask <= t_mod / 2u64
            && p_min_lower > t_mod / 2u64
            && 1u64 <= r_shots && r_shots <= MAX_ABEL_SHOTS
            && b_abel_q32 <= Q32_ONE
            && eta_ppb <= PPB_SCALE
            && eps_qft_ppb <= PPB_SCALE
            && nonunit_ppb <= PPB_SCALE
            && 1u64 <= p_post_ppb && p_post_ppb <= PPB_SCALE
            && p_ex0_ppb <= PPB_SCALE
        ),
        out.is_some() ==> (
            (out.unwrap().0 as nat) == abel_p_keep_rej_spec(
                t_mod as nat, w_mask as nat, r_shots as nat, b_abel_q32 as nat,
                eta_ppb as nat, eps_qft_ppb as nat, nonunit_ppb as nat,
                p_post_ppb as nat, p_ex0_ppb as nat
            )
            && (out.unwrap().1 as nat) == abel_p_keep_batch_spec(
                t_mod as nat, w_mask as nat, r_shots as nat, b_abel_q32 as nat,
                eta_ppb as nat, eps_qft_ppb as nat, nonunit_ppb as nat,
                p_post_ppb as nat
            )
            && out.unwrap().0 <= PPB_SCALE
            && out.unwrap().1 <= PPB_SCALE
        ),
{
    let ok: bool = rns_pmin_guard_ok(t_mod, p_min_lower)
        && w_mask >= 1u64 && w_mask <= t_mod / 2u64
        && r_shots >= 1u64 && r_shots <= MAX_ABEL_SHOTS
        && b_abel_q32 <= Q32_ONE
        && eta_ppb <= PPB_SCALE
        && eps_qft_ppb <= PPB_SCALE
        && nonunit_ppb <= PPB_SCALE
        && p_post_ppb >= 1u64 && p_post_ppb <= PPB_SCALE
        && p_ex0_ppb <= PPB_SCALE;
    if !ok {
        return None;
    }
    let ppb: u128 = PPB_SCALE as u128;
    let q32: u128 = Q32_ONE as u128;
    let t128: u128 = t_mod as u128;
    let w128: u128 = w_mask as u128;
    let r128: u128 = r_shots as u128;
    let post128: u128 = p_post_ppb as u128;
    let ex0_128: u128 = p_ex0_ppb as u128;

    proof {
        assert(w128 * ppb <= (MAX_ABEL_T as u128) * ppb) by (nonlinear_arith)
            requires w128 <= MAX_ABEL_T as u128;
        assert((b_abel_q32 as u128) * ppb <= q32 * ppb) by (nonlinear_arith)
            requires b_abel_q32 <= Q32_ONE, q32 == Q32_ONE as u128;
    }
    let w_ppb: u128 = (w128 * ppb + (t128 - 1u128)) / t128;
    let b_ppb: u128 = ((b_abel_q32 as u128) * ppb + (q32 - 1u128)) / q32;
    proof {
        assert((w_ppb as int) <= (ppb as int)) by (nonlinear_arith)
            requires w128 <= t128, t128 >= 2u128,
                     (w_ppb as int) == ((w128 as int) * (ppb as int) + (t128 as int) - 1) / (t128 as int);
        assert((b_ppb as int) <= (ppb as int)) by (nonlinear_arith)
            requires (b_abel_q32 as u128) <= q32, q32 == 4_294_967_296u128,
                     (b_ppb as int) == ((b_abel_q32 as int) * (ppb as int) + (q32 as int) - 1) / (q32 as int);
    }
    let delta_u: u128 = b_ppb + (eta_ppb as u128) + (eps_qft_ppb as u128) + (nonunit_ppb as u128);
    proof {
        assert(delta_u <= 4u128 * ppb);
        assert(r128 * (w_ppb + delta_u) <= (MAX_ABEL_SHOTS as u128) * (5u128 * ppb)) by (nonlinear_arith)
            requires r128 <= MAX_ABEL_SHOTS as u128, w_ppb <= ppb, delta_u <= 4u128 * ppb;
        assert(r128 * ex0_128 <= (MAX_ABEL_SHOTS as u128) * ppb) by (nonlinear_arith)
            requires r128 <= MAX_ABEL_SHOTS as u128, ex0_128 <= ppb;
        assert(r128 * delta_u <= (MAX_ABEL_SHOTS as u128) * (4u128 * ppb)) by (nonlinear_arith)
            requires r128 <= MAX_ABEL_SHOTS as u128, delta_u <= 4u128 * ppb;
    }

    // 1. Batch-only lower bound (zero k != 0 conditioning; valid for arbitrary input distributions)
    let batch_loss: u128 = r128 * (w_ppb + delta_u);
    let p_keep_batch: u64 = if batch_loss >= post128 {
        0u64
    } else {
        proof {
            assert((post128 - batch_loss) * ppb <= ppb * ppb) by (nonlinear_arith)
                requires post128 <= ppb, batch_loss < post128;
        }
        let num_b: u128 = (post128 - batch_loss) * ppb;
        let q_b: u128 = num_b / post128;
        proof {
            assert((q_b as int) <= (ppb as int)) by (nonlinear_arith)
                requires post128 >= 1u128, batch_loss < post128,
                         (num_b as int) == ((post128 as int) - (batch_loss as int)) * (ppb as int),
                         (q_b as int) == (num_b as int) / (post128 as int);
        }
        q_b as u64
    };

    // 2. Single-shot k != 0 rejection lower bound (Shor uniform-input order finding)
    let p_a_loss: u128 = w_ppb + ex0_128 + delta_u;
    let ex0_loss: u128 = r128 * ex0_128;
    let r_delta: u128 = r128 * delta_u;
    let p_keep_rej: u64 = if p_a_loss >= ppb || ex0_loss >= post128 {
        0u64
    } else {
        let p_a: u128 = ppb - p_a_loss;
        let eff_post: u128 = post128 - ex0_loss;
        proof {
            assert(p_a * eff_post <= ppb * post128) by (nonlinear_arith)
                requires p_a <= ppb, eff_post <= post128;
        }
        let prod: u128 = (p_a * eff_post) / ppb;
        proof {
            assert((prod as int) <= (post128 as int)) by (nonlinear_arith)
                requires (p_a as int) * (eff_post as int) <= (ppb as int) * (post128 as int),
                         ppb == 1_000_000_000u128,
                         (prod as int) == ((p_a as int) * (eff_post as int)) / (ppb as int);
        }
        if r_delta >= prod {
            0u64
        } else {
            proof {
                assert((prod - r_delta) * ppb <= ppb * ppb) by (nonlinear_arith)
                    requires prod <= post128, post128 <= ppb, r_delta < prod;
            }
            let num_r: u128 = (prod - r_delta) * ppb;
            let q_r: u128 = num_r / post128;
            proof {
                assert((q_r as int) <= (ppb as int)) by (nonlinear_arith)
                    requires post128 >= 1u128, r_delta < prod, prod <= post128,
                             (num_r as int) == ((prod as int) - (r_delta as int)) * (ppb as int),
                             (q_r as int) == (num_r as int) / (post128 as int);
            }
            q_r as u64
        }
    };
    Some((p_keep_rej, p_keep_batch))
}

/// 24. Boolean verifier checking a claimed retention probability `claimed_p_keep_ppb`
///     against the proved `B_Abel` lower bound (k != 0 rejection OR batch-only).
pub fn rns_abel_p_keep_ok(
    t_mod: u64,
    w_mask: u64,
    p_min_lower: u64,
    r_shots: u64,
    b_abel_q32: u64,
    eta_ppb: u64,
    eps_qft_ppb: u64,
    nonunit_ppb: u64,
    p_post_ppb: u64,
    p_ex0_ppb: u64,
    claimed_p_keep_ppb: u64,
    use_k_nonzero_rejection: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            2u64 <= t_mod && t_mod <= MAX_ABEL_T
            && 1u64 <= w_mask && w_mask <= t_mod / 2u64
            && p_min_lower > t_mod / 2u64
            && 1u64 <= r_shots && r_shots <= MAX_ABEL_SHOTS
            && b_abel_q32 <= Q32_ONE
            && eta_ppb <= PPB_SCALE
            && eps_qft_ppb <= PPB_SCALE
            && nonunit_ppb <= PPB_SCALE
            && 1u64 <= p_post_ppb && p_post_ppb <= PPB_SCALE
            && p_ex0_ppb <= PPB_SCALE
            && claimed_p_keep_ppb >= 1u64
            && (claimed_p_keep_ppb as nat) <= (if use_k_nonzero_rejection {
                abel_p_keep_rej_spec(
                    t_mod as nat, w_mask as nat, r_shots as nat, b_abel_q32 as nat,
                    eta_ppb as nat, eps_qft_ppb as nat, nonunit_ppb as nat,
                    p_post_ppb as nat, p_ex0_ppb as nat
                )
            } else {
                abel_p_keep_batch_spec(
                    t_mod as nat, w_mask as nat, r_shots as nat, b_abel_q32 as nat,
                    eta_ppb as nat, eps_qft_ppb as nat, nonunit_ppb as nat,
                    p_post_ppb as nat
                )
            })
        ),
{
    let bounds = rns_abel_p_keep_bounds_ppb(
        t_mod, w_mask, p_min_lower, r_shots, b_abel_q32,
        eta_ppb, eps_qft_ppb, nonunit_ppb, p_post_ppb, p_ex0_ppb,
    );
    match bounds {
        None => false,
        Some((p_rej, p_bat)) => {
            let cap: u64 = if use_k_nonzero_rejection { p_rej } else { p_bat };
            claimed_p_keep_ppb >= 1u64 && claimed_p_keep_ppb <= cap
        }
    }
}

} // verus!
