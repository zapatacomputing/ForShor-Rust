//! Shipped Layer-1 Verus S5 Kernel: Algebraic Normal Form (ANF) Window & QROM
//! Lookup Encoding Verification (`forshor-kernel-anf-window`).
//!
//! Proves:
//!   1. Strict topological acyclicity of ANF monomial DAGs (`node.id == idx`, `lhs < idx`,
//!      `rhs < idx`, `lhs != rhs` refusing degenerate `x & x`), exact variable-mask propagation,
//!      exact degree bound `popcount(mask) <= d`, and exact multiplicative complexity `M_AND`.
//!   2. Pluggable encoding lattice admissibility (`identity`, `gray`, `bit_plane`, `offset`,
//!      `trimmed`, `coset`) and exact encoding-coercion tier checks.
//!   3. AND-node accounting rule: Strict separation of `declared_and_nodes` vs `declared_clean_ancilla_peak`
//!      (NEVER aliasing ancilla into AND nodes for `unverified_external_model`) and strictly
//!      additive concurrent workspace (`live_q >= persistent_q + clean_ancilla_peak`).
//!   4. uncompute rule: Strict coherent-control & adjoint uncompute discipline
//!      (`under_coherent_control || under_adjoint ==> uncompute_mode == CleanReversibleBennett`;
//!      BOTH `MeasurementPhaseFixup` and `CleanReset` fail closed).
//!   5. Exhaustive truth-table replay verification over all `2^a` inputs (`1 <= a <= 16`)
//!      and honest anti-promotion assurance ceiling (`exhaustive_truth_table` /
//!      `algebraic_witness` -> `S5`; `unverified_external_model` -> strictly capped `S2`).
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

pub const MIN_ANF_INPUT_BITS: u64 = 1u64;
pub const MAX_ANF_INPUT_BITS: u64 = 32u64;
pub const MAX_ANF_TRUTH_TABLE_INPUT_BITS: u64 = 16u64;
pub const MAX_ANF_OUTPUT_BITS: u64 = 65_536u64;
pub const MAX_ANF_DEGREE: u64 = 16u64;
pub const MAX_MONOMIAL_NODES: usize = 65_536usize;
pub const MAX_OUTPUT_XOR_EDGES: usize = 2_097_152usize;
pub const MAX_BIT_SLICED_WIRES: u64 = 64u64;
pub const MAX_BIT_SLICED_OUTPUTS: u64 = 64u64;
pub const MAX_F2_FIXUP_ANDS: u64 = 1_048_576u64;

pub const ANF_UNCOMPUTE_CLEAN_BENNETT: u8 = 0u8;
pub const ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP: u8 = 1u8;
pub const ANF_UNCOMPUTE_CLEAN_RESET: u8 = 2u8;

pub const ANF_CERT_EXHAUSTIVE_TRUTH_TABLE: u8 = 0u8;
pub const ANF_CERT_ALGEBRAIC_WITNESS: u8 = 1u8;
pub const ANF_CERT_UNVERIFIED_EXTERNAL_MODEL: u8 = 2u8;

pub const ANF_WITNESS_UNARY_SHARED: u8 = 0u8;
pub const ANF_WITNESS_ROLLING_ANF: u8 = 1u8;
pub const ANF_WITNESS_BILINEAR_ANF: u8 = 2u8;
pub const ANF_WITNESS_PACKED_ZERO_TAIL: u8 = 3u8;
pub const ANF_WITNESS_SELECT_SWAP: u8 = 4u8;

pub const ENC_IDENTITY: u8 = 0u8;
pub const ENC_GRAY: u8 = 1u8;
pub const ENC_BIT_PLANE: u8 = 2u8;
pub const ENC_OFFSET: u8 = 3u8;
pub const ENC_TRIMMED: u8 = 4u8;
pub const ENC_COSET: u8 = 5u8;

pub const COERCE_TIER_ZERO_FREE: u8 = 0u8;
pub const COERCE_TIER_ONE_BILLED_NORM: u8 = 1u8;
pub const COERCE_TIER_REFUSED: u8 = 3u8;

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

pub open spec fn spec_bit_at(word: u64, idx: u64) -> u64 {
    if idx < 64u64 {
        (word >> idx) & 1u64
    } else {
        0u64
    }
}

pub open spec fn spec_popcount_prefix(word: u64, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0nat
    } else {
        let prev = spec_popcount_prefix(word, (k - 1) as nat);
        let b = spec_bit_at(word, (k - 1) as u64);
        prev + (b as nat)
    }
}

pub open spec fn spec_popcount_u64(word: u64) -> nat {
    spec_popcount_prefix(word, 64nat)
}

pub open spec fn spec_parity_prefix(word: u64, k: nat) -> u64
    decreases k,
{
    if k == 0 {
        0u64
    } else {
        let prev = spec_parity_prefix(word, (k - 1) as nat);
        let b = spec_bit_at(word, (k - 1) as u64);
        prev ^ b
    }
}

pub open spec fn spec_wire_mask_fits(mask: u64, total_wires: u64) -> bool {
    total_wires <= 64u64
        && (total_wires == 64u64 || (mask >> total_wires) == 0u64)
}

pub open spec fn spec_encoding_valid(enc: u8) -> bool {
    enc <= ENC_COSET
}

pub open spec fn spec_encoding_clifford_zero_t(enc: u8) -> bool {
    enc == ENC_IDENTITY || enc == ENC_GRAY || enc == ENC_BIT_PLANE
}

pub open spec fn spec_encoding_coercion_tier(
    from_enc: u8,
    to_enc: u8,
    has_normalizer: bool,
) -> u8 {
    if !spec_encoding_valid(from_enc) || !spec_encoding_valid(to_enc) {
        COERCE_TIER_REFUSED
    } else if from_enc == to_enc {
        COERCE_TIER_ZERO_FREE
    } else if spec_encoding_clifford_zero_t(from_enc) && spec_encoding_clifford_zero_t(to_enc) {
        COERCE_TIER_ZERO_FREE
    } else if has_normalizer {
        COERCE_TIER_ONE_BILLED_NORM
    } else {
        COERCE_TIER_REFUSED
    }
}

pub open spec fn spec_monomial_dag_well_formed(
    input_bits: u64,
    output_bits: u64,
    max_degree: u64,
    node_id: Seq<u64>,
    node_lhs: Seq<u64>,
    node_rhs: Seq<u64>,
    node_input_mask: Seq<u64>,
    output_edge_out_idx: Seq<u64>,
    output_edge_wire_idx: Seq<u64>,
) -> bool {
    MIN_ANF_INPUT_BITS <= input_bits
        && input_bits <= MAX_ANF_INPUT_BITS
        && 1u64 <= output_bits
        && output_bits <= MAX_ANF_OUTPUT_BITS
        && max_degree <= input_bits
        && max_degree <= MAX_ANF_DEGREE
        && node_id.len() == node_lhs.len()
        && node_id.len() == node_rhs.len()
        && node_id.len() == node_input_mask.len()
        && node_id.len() >= (input_bits as nat)
        && (node_id.len() - (input_bits as nat)) <= (MAX_MONOMIAL_NODES as nat)
        && output_edge_out_idx.len() == output_edge_wire_idx.len()
        && output_edge_out_idx.len() <= (MAX_OUTPUT_XOR_EDGES as nat)
        && (forall|idx: int| #![auto] 0 <= idx < (input_bits as int) ==> (
            node_id[idx] == (idx as u64)
            && node_input_mask[idx] == (1u64 << (idx as u64))
        ))
        && (forall|idx: int| #![auto] (input_bits as int) <= idx && idx < node_id.len() ==> (
            node_id[idx] == (idx as u64)
            && (node_lhs[idx] as int) < idx
            && (node_rhs[idx] as int) < idx
            && node_lhs[idx] != node_rhs[idx]
            && node_input_mask[idx]
                == (node_input_mask[node_lhs[idx] as int] | node_input_mask[node_rhs[idx] as int])
            && spec_popcount_u64(node_input_mask[idx]) <= (max_degree as nat)
        ))
        && (forall|e: int| #![auto] 0 <= e < output_edge_out_idx.len() ==> (
            output_edge_out_idx[e] < output_bits
            && (output_edge_wire_idx[e] as nat) < node_id.len()
            && spec_popcount_u64(node_input_mask[output_edge_wire_idx[e] as int]) <= (max_degree as nat)
        ))
}

pub open spec fn spec_packed_dag_well_formed(
    input_bits: u64,
    output_bits: u64,
    max_degree: u64,
    node_id: Seq<u64>,
    node_lhs: Seq<u64>,
    node_rhs: Seq<u64>,
    node_input_mask: Seq<u64>,
    output_xor_masks: Seq<u64>,
) -> bool {
    MIN_ANF_INPUT_BITS <= input_bits
        && input_bits <= MAX_ANF_TRUTH_TABLE_INPUT_BITS
        && 1u64 <= output_bits
        && output_bits <= MAX_BIT_SLICED_OUTPUTS
        && max_degree <= input_bits
        && max_degree <= MAX_ANF_DEGREE
        && node_id.len() == node_lhs.len()
        && node_id.len() == node_rhs.len()
        && node_id.len() == node_input_mask.len()
        && node_id.len() >= (input_bits as nat)
        && node_id.len() <= (MAX_BIT_SLICED_WIRES as nat)
        && output_xor_masks.len() == (output_bits as nat)
        && (forall|idx: int| #![auto] 0 <= idx < (input_bits as int) ==> (
            node_id[idx] == (idx as u64)
            && node_input_mask[idx] == (1u64 << (idx as u64))
        ))
        && (forall|idx: int| #![auto] (input_bits as int) <= idx && idx < node_id.len() ==> (
            node_id[idx] == (idx as u64)
            && (node_lhs[idx] as int) < idx
            && (node_rhs[idx] as int) < idx
            && node_lhs[idx] != node_rhs[idx]
            && node_input_mask[idx]
                == (node_input_mask[node_lhs[idx] as int] | node_input_mask[node_rhs[idx] as int])
            && spec_popcount_u64(node_input_mask[idx]) <= (max_degree as nat)
        ))
        && (forall|o: int| #![auto] 0 <= o < output_xor_masks.len() ==>
            spec_wire_mask_fits(output_xor_masks[o], node_id.len() as u64)
        )
}

pub open spec fn spec_eval_monomial_wires_prefix(
    input_bits: u64,
    node_lhs: Seq<u64>,
    node_rhs: Seq<u64>,
    x: u64,
    k: nat,
) -> u64
    decreases k,
{
    if k <= (input_bits as nat) {
        x
    } else {
        let idx: nat = (k - 1) as nat;
        let wires = spec_eval_monomial_wires_prefix(input_bits, node_lhs, node_rhs, x, idx);
        let a = spec_bit_at(wires, node_lhs[idx as int]);
        let b = spec_bit_at(wires, node_rhs[idx as int]);
        let val: u64 = a & b;
        if val == 1u64 && idx < 64nat {
            wires | (1u64 << (idx as u64))
        } else {
            wires
        }
    }
}

pub open spec fn spec_pack_outputs_prefix(
    wires: u64,
    output_xor_masks: Seq<u64>,
    k: nat,
) -> u64
    decreases k,
{
    if k == 0 {
        0u64
    } else {
        let idx: nat = (k - 1) as nat;
        let prev = spec_pack_outputs_prefix(wires, output_xor_masks, idx);
        let bit = spec_parity_prefix(wires & output_xor_masks[idx as int], 64nat);
        if bit == 1u64 && idx < 64nat {
            prev | (1u64 << (idx as u64))
        } else {
            prev
        }
    }
}

pub open spec fn spec_anf_eval_point(
    input_bits: u64,
    node_lhs: Seq<u64>,
    node_rhs: Seq<u64>,
    output_xor_masks: Seq<u64>,
    x: u64,
) -> u64 {
    let wires = spec_eval_monomial_wires_prefix(input_bits, node_lhs, node_rhs, x, node_lhs.len());
    spec_pack_outputs_prefix(wires, output_xor_masks, output_xor_masks.len())
}

pub open spec fn spec_anf_assurance_ceiling_ok(
    claimed_rank: u8,
    cert_kind: u8,
    witness_kind: u8,
    cert_verified: bool,
    coercion_tier: u8,
) -> bool {
    if cert_kind > ANF_CERT_UNVERIFIED_EXTERNAL_MODEL || coercion_tier > COERCE_TIER_ONE_BILLED_NORM {
        false
    } else if cert_kind == ANF_CERT_EXHAUSTIVE_TRUTH_TABLE && cert_verified {
        claimed_rank <= 5u8
    } else if cert_kind == ANF_CERT_ALGEBRAIC_WITNESS {
        witness_kind <= ANF_WITNESS_SELECT_SWAP
            && (if cert_verified { claimed_rank <= 5u8 } else { claimed_rank <= 2u8 })
    } else {
        claimed_rank <= 2u8
    }
}

// ============================================================================
// Proof Helpers (Ghost Only)
// ============================================================================

proof fn lemma_shift_u64_eq_pow2(k: u64)
    requires
        k < 64u64,
    ensures
        ((1u64 << k) as nat) == pow2(k as nat),
        (1u64 << k) >= 1u64,
    decreases k,
{
    if k == 0u64 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    } else {
        let km1: u64 = (k - 1u64) as u64;
        lemma_shift_u64_eq_pow2(km1);
        assert((1u64 << (km1 + 1u64)) == 2u64 * (1u64 << km1)) by (bit_vector)
            requires km1 < 63u64;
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

// ============================================================================
// Private Exact Bit Helpers (Popcount & Parity)
// ============================================================================

fn popcount_u64(word: u64) -> (cnt: u64)
    ensures
        (cnt as nat) == spec_popcount_u64(word),
        cnt <= 64u64,
{
    let mut acc: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < 64u64
        invariant
            i <= 64u64,
            acc <= i,
            (acc as nat) == spec_popcount_prefix(word, i as nat),
        decreases 64u64 - i,
    {
        let bit: u64 = (word >> i) & 1u64;
        proof {
            assert(bit == 0u64 || bit == 1u64) by (bit_vector)
                requires bit == ((word >> i) & 1u64);
        }
        acc = acc + bit;
        i = i + 1u64;
    }
    acc
}

fn parity_u64(word: u64) -> (p: u64)
    ensures
        p == spec_parity_prefix(word, 64nat),
        p == 0u64 || p == 1u64,
{
    let mut acc: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < 64u64
        invariant
            i <= 64u64,
            acc == spec_parity_prefix(word, i as nat),
            acc == 0u64 || acc == 1u64,
        decreases 64u64 - i,
    {
        let bit: u64 = (word >> i) & 1u64;
        proof {
            assert(bit == 0u64 || bit == 1u64) by (bit_vector)
                requires bit == ((word >> i) & 1u64);
            assert((acc ^ bit) == 0u64 || (acc ^ bit) == 1u64) by (bit_vector)
                requires (acc == 0u64 || acc == 1u64), (bit == 0u64 || bit == 1u64);
        }
        acc = acc ^ bit;
        i = i + 1u64;
    }
    acc
}

// ============================================================================
// 1. General Monomial DAG Acyclicity, Degree Bound & Multiplicative Complexity
// ============================================================================

/// 1. Verify full `forshor.anf_encoding/v1` monomial DAG over `F_2^a -> F_2^b`
///    (`1 <= a <= 32`, `1 <= b <= 65_536`, `0 <= d <= min(a, 16)`, `<= 65_536` monomial nodes,
///    `<= 2_097_152` output XOR edges):
///    - Strict topological acyclicity: `node_id[idx] == idx`, `lhs < idx`, `rhs < idx`, `lhs != rhs`
///      (refusing degenerate `x & x`).
///    - Exact variable-mask propagation & degree bound `popcount(mask) <= max_degree`.
///    - Returns `Some(M_AND)` = exact multiplicative complexity `n_wires - input_bits`.
pub fn anf_monomial_dag_check(
    input_bits: u64,
    output_bits: u64,
    max_degree: u64,
    node_id: &[u64],
    node_lhs: &[u64],
    node_rhs: &[u64],
    node_input_mask: &[u64],
    output_edge_out_idx: &[u64],
    output_edge_wire_idx: &[u64],
) -> (out: Option<u64>)
    ensures
        out.is_some() <==> spec_monomial_dag_well_formed(
            input_bits,
            output_bits,
            max_degree,
            node_id@,
            node_lhs@,
            node_rhs@,
            node_input_mask@,
            output_edge_out_idx@,
            output_edge_wire_idx@,
        ),
        out.is_some() ==> (out.unwrap() as nat) == node_id@.len() - (input_bits as nat),
{
    if input_bits < MIN_ANF_INPUT_BITS
        || input_bits > MAX_ANF_INPUT_BITS
        || output_bits < 1u64
        || output_bits > MAX_ANF_OUTPUT_BITS
        || max_degree > input_bits
        || max_degree > MAX_ANF_DEGREE
    {
        return None;
    }
    let n_wires: usize = node_id.len();
    let in_usize: usize = input_bits as usize;
    if n_wires != node_lhs.len()
        || n_wires != node_rhs.len()
        || n_wires != node_input_mask.len()
        || n_wires < in_usize
        || n_wires - in_usize > MAX_MONOMIAL_NODES
    {
        return None;
    }
    let n_edges: usize = output_edge_out_idx.len();
    if n_edges != output_edge_wire_idx.len() || n_edges > MAX_OUTPUT_XOR_EDGES {
        return None;
    }

    // Check primary input wires 0..input_bits.
    let mut i: usize = 0usize;
    while i < in_usize
        invariant
            i <= in_usize,
            in_usize == (input_bits as usize),
            in_usize <= n_wires,
            n_wires == node_id@.len() && n_wires == node_input_mask@.len(),
            input_bits <= MAX_ANF_INPUT_BITS,
            forall|k: int| #![auto] 0 <= k < (i as int) ==> (
                node_id@[k] == (k as u64)
                && node_input_mask@[k] == (1u64 << (k as u64))
            ),
        decreases in_usize - i,
    {
        let i_u64: u64 = i as u64;
        if node_id[i] != i_u64 || node_input_mask[i] != (1u64 << i_u64) {
            return None;
        }
        i = i + 1usize;
    }

    // Check monomial AND nodes input_bits..n_wires.
    let mut idx: usize = in_usize;
    while idx < n_wires
        invariant
            in_usize <= idx && idx <= n_wires,
            in_usize == (input_bits as usize),
            n_wires == node_id@.len()
                && n_wires == node_lhs@.len()
                && n_wires == node_rhs@.len()
                && n_wires == node_input_mask@.len(),
            n_wires - in_usize <= MAX_MONOMIAL_NODES,
            input_bits <= MAX_ANF_INPUT_BITS,
            forall|k: int| #![auto] (in_usize as int) <= k && k < (idx as int) ==> (
                node_id@[k] == (k as u64)
                && (node_lhs@[k] as int) < k
                && (node_rhs@[k] as int) < k
                && node_lhs@[k] != node_rhs@[k]
                && node_input_mask@[k]
                    == (node_input_mask@[node_lhs@[k] as int] | node_input_mask@[node_rhs@[k] as int])
                && spec_popcount_u64(node_input_mask@[k]) <= (max_degree as nat)
            ),
        decreases n_wires - idx,
    {
        let idx_u64: u64 = idx as u64;
        if node_id[idx] != idx_u64 {
            return None;
        }
        let lhs: u64 = node_lhs[idx];
        let rhs: u64 = node_rhs[idx];
        if lhs >= idx_u64 || rhs >= idx_u64 {
            return None;
        }
        if lhs == rhs {
            return None;
        }
        let expected_mask: u64 = node_input_mask[lhs as usize] | node_input_mask[rhs as usize];
        let got_mask: u64 = node_input_mask[idx];
        if got_mask != expected_mask {
            return None;
        }
        let pop: u64 = popcount_u64(got_mask);
        if pop > max_degree {
            return None;
        }
        idx = idx + 1usize;
    }

    // Check output XOR edges.
    let mut e: usize = 0usize;
    while e < n_edges
        invariant
            e <= n_edges,
            n_edges == output_edge_out_idx@.len() && n_edges == output_edge_wire_idx@.len(),
            n_wires == node_id@.len() && n_wires == node_input_mask@.len(),
            n_wires - in_usize <= MAX_MONOMIAL_NODES,
            input_bits <= MAX_ANF_INPUT_BITS,
            forall|k: int| #![auto] 0 <= k < (e as int) ==> (
                output_edge_out_idx@[k] < output_bits
                && (output_edge_wire_idx@[k] as nat) < node_id@.len()
                && spec_popcount_u64(node_input_mask@[output_edge_wire_idx@[k] as int]) <= (max_degree as nat)
            ),
        decreases n_edges - e,
    {
        let o_idx: u64 = output_edge_out_idx[e];
        let w_idx: u64 = output_edge_wire_idx[e];
        if o_idx >= output_bits || w_idx >= (n_wires as u64) {
            return None;
        }
        let pop_w: u64 = popcount_u64(node_input_mask[w_idx as usize]);
        if pop_w > max_degree {
            return None;
        }
        e = e + 1usize;
    }

    Some((n_wires - in_usize) as u64)
}

// ============================================================================
// 2. Pluggable Encoding Lattice Admissibility & Coercion Tier
// ============================================================================

/// 2. Check whether `enc` is in the 6-encoding ANF lattice
///    (`identity`, `gray`, `bit_plane`, `offset`, `trimmed`, `coset`).
pub fn anf_encoding_valid(enc: u8) -> (ok: bool)
    ensures
        ok <==> spec_encoding_valid(enc),
{
    enc <= ENC_COSET
}

/// 3. Classify ANF encoding coercion tier:
///    - `COERCE_TIER_ZERO_FREE` (0): identical encoding or Clifford-only `identity <-> gray <-> bit_plane` (0 T).
///    - `COERCE_TIER_ONE_BILLED_NORM` (1): arithmetic tier crossing with explicit `has_normalizer == true`.
///    - `COERCE_TIER_REFUSED` (3): invalid encoding or missing required normalizer.
pub fn anf_encoding_coercion_tier(
    from_enc: u8,
    to_enc: u8,
    has_normalizer: bool,
) -> (tier: u8)
    ensures
        tier == spec_encoding_coercion_tier(from_enc, to_enc, has_normalizer),
{
    if !anf_encoding_valid(from_enc) || !anf_encoding_valid(to_enc) {
        return COERCE_TIER_REFUSED;
    }
    if from_enc == to_enc {
        return COERCE_TIER_ZERO_FREE;
    }
    let from_cliff: bool = from_enc == ENC_IDENTITY || from_enc == ENC_GRAY || from_enc == ENC_BIT_PLANE;
    let to_cliff: bool = to_enc == ENC_IDENTITY || to_enc == ENC_GRAY || to_enc == ENC_BIT_PLANE;
    if from_cliff && to_cliff {
        return COERCE_TIER_ZERO_FREE;
    }
    if has_normalizer {
        COERCE_TIER_ONE_BILLED_NORM
    } else {
        COERCE_TIER_REFUSED
    }
}

// ============================================================================
// 3. AND-node accounting rule Separation + Additive Workspace & uncompute rule Coherent-Control Discipline
// ============================================================================

/// 4. Exact ANF cost & workspace checker enforcing AND-node accounting rule, uncompute rule, and the ANF lookup rules:
///    - uncompute rule: under `under_coherent_control || under_adjoint`, strictly requires
///      `uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT` (refusing BOTH
///      `ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP` and `ANF_UNCOMPUTE_CLEAN_RESET`!).
///    - AND-node accounting rule: strictly separates `declared_and_nodes` from `declared_clean_ancilla_peak`
///      (never aliasing ancilla into AND count even for `unverified_external_model`; for
///      verified certificates requires `declared_and_nodes == dag_verified_and_nodes`), and
///      computes strictly additive `live_q = persistent_q + declared_clean_ancilla_peak + b3_bridge_delta_q`
///      (proving `live_q >= persistent_q + declared_clean_ancilla_peak`).
///    - Returns `Some((total_and_pairs, live_q, uses_non_unitary_u64))`.
pub fn anf_window_cost_and_liveness_checked(
    cert_kind: u8,
    dag_verified_and_nodes: u64,
    declared_and_nodes: u64,
    declared_clean_ancilla_peak: u64,
    persistent_q: u64,
    b3_bridge_delta_q: u64,
    f2_phase_fixup_ands: u64,
    uncompute_mode: u8,
    under_coherent_control: bool,
    under_adjoint: bool,
) -> (out: Option<(u64, u64, u64)>)
    ensures
        out.is_some() <==> (
            cert_kind <= ANF_CERT_UNVERIFIED_EXTERNAL_MODEL
            && uncompute_mode <= ANF_UNCOMPUTE_CLEAN_RESET
            && !((under_coherent_control || under_adjoint)
                && uncompute_mode != ANF_UNCOMPUTE_CLEAN_BENNETT)
            && declared_and_nodes <= (MAX_MONOMIAL_NODES as u64)
            && f2_phase_fixup_ands <= MAX_F2_FIXUP_ANDS
            && (cert_kind == ANF_CERT_UNVERIFIED_EXTERNAL_MODEL
                || declared_and_nodes == dag_verified_and_nodes)
            && (persistent_q as nat) + (declared_clean_ancilla_peak as nat) + (b3_bridge_delta_q as nat)
                <= (u64::MAX as nat)
        ),
        out.is_some() ==> (
            (out.unwrap().0 as nat) == (
                if uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT {
                    2nat * (declared_and_nodes as nat)
                } else if uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {
                    (declared_and_nodes as nat) + (f2_phase_fixup_ands as nat)
                } else {
                    declared_and_nodes as nat
                }
            )
            && (out.unwrap().1 as nat)
                == (persistent_q as nat) + (declared_clean_ancilla_peak as nat) + (b3_bridge_delta_q as nat)
            && (out.unwrap().1 as nat) >= (persistent_q as nat) + (declared_clean_ancilla_peak as nat)
            && out.unwrap().2 == (if uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT { 0u64 } else { 1u64 })
        ),
{
    if cert_kind > ANF_CERT_UNVERIFIED_EXTERNAL_MODEL
        || uncompute_mode > ANF_UNCOMPUTE_CLEAN_RESET
        || declared_and_nodes > (MAX_MONOMIAL_NODES as u64)
        || f2_phase_fixup_ands > MAX_F2_FIXUP_ANDS
    {
        return None;
    }

    // uncompute rule: strict coherent-control & adjoint uncompute discipline.
    let coherent_ctx: bool = under_coherent_control || under_adjoint;
    if coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {
        return None;
    }
    if coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_CLEAN_RESET {
        return None;
    }

    // AND-node accounting rule: verified certs must match DAG M_AND; unverified external model still bills declared_and_nodes.
    if cert_kind != ANF_CERT_UNVERIFIED_EXTERNAL_MODEL && declared_and_nodes != dag_verified_and_nodes {
        return None;
    }

    let total_and_pairs: u64 = if uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT {
        2u64 * declared_and_nodes
    } else if uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {
        declared_and_nodes + f2_phase_fixup_ands
    } else {
        declared_and_nodes
    };

    // AND-node accounting rule: strictly additive concurrent workspace (NEVER max!).
    if persistent_q > u64::MAX - declared_clean_ancilla_peak {
        return None;
    }
    let live_base: u64 = persistent_q + declared_clean_ancilla_peak;
    if live_base > u64::MAX - b3_bridge_delta_q {
        return None;
    }
    let live_q: u64 = live_base + b3_bridge_delta_q;

    let uses_non_unitary: u64 = if uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT {
        0u64
    } else {
        1u64
    };
    Some((total_and_pairs, live_q, uses_non_unitary))
}

// ============================================================================
// 4. Exhaustive Truth-Table Replay Checker (a <= 16, <= 64 packed wires)
// ============================================================================

/// 5. Check packed monomial DAG well-formedness for exhaustive truth-table replay (`a <= 16`).
pub fn anf_packed_dag_well_formed(
    input_bits: u64,
    output_bits: u64,
    max_degree: u64,
    node_id: &[u64],
    node_lhs: &[u64],
    node_rhs: &[u64],
    node_input_mask: &[u64],
    output_xor_masks: &[u64],
) -> (ok: bool)
    ensures
        ok <==> spec_packed_dag_well_formed(
            input_bits,
            output_bits,
            max_degree,
            node_id@,
            node_lhs@,
            node_rhs@,
            node_input_mask@,
            output_xor_masks@,
        ),
{
    if input_bits < MIN_ANF_INPUT_BITS
        || input_bits > MAX_ANF_TRUTH_TABLE_INPUT_BITS
        || output_bits < 1u64
        || output_bits > MAX_BIT_SLICED_OUTPUTS
        || max_degree > input_bits
        || max_degree > MAX_ANF_DEGREE
    {
        return false;
    }
    let n_wires: usize = node_id.len();
    let in_usize: usize = input_bits as usize;
    if n_wires != node_lhs.len()
        || n_wires != node_rhs.len()
        || n_wires != node_input_mask.len()
        || n_wires < in_usize
        || n_wires > (MAX_BIT_SLICED_WIRES as usize)
        || output_xor_masks.len() != (output_bits as usize)
    {
        return false;
    }
    let total_wires: u64 = n_wires as u64;

    let mut i: usize = 0usize;
    while i < in_usize
        invariant
            i <= in_usize && in_usize == (input_bits as usize) && in_usize <= n_wires,
            n_wires == node_id@.len() && n_wires == node_input_mask@.len(),
            input_bits <= MAX_ANF_TRUTH_TABLE_INPUT_BITS,
            forall|k: int| #![auto] 0 <= k < (i as int) ==> (
                node_id@[k] == (k as u64)
                && node_input_mask@[k] == (1u64 << (k as u64))
            ),
        decreases in_usize - i,
    {
        let i_u64: u64 = i as u64;
        if node_id[i] != i_u64 || node_input_mask[i] != (1u64 << i_u64) {
            return false;
        }
        i = i + 1usize;
    }

    let mut idx: usize = in_usize;
    while idx < n_wires
        invariant
            in_usize <= idx && idx <= n_wires && n_wires <= 64usize,
            in_usize == (input_bits as usize),
            n_wires == node_id@.len()
                && n_wires == node_lhs@.len()
                && n_wires == node_rhs@.len()
                && n_wires == node_input_mask@.len(),
            forall|k: int| #![auto] (in_usize as int) <= k && k < (idx as int) ==> (
                node_id@[k] == (k as u64)
                && (node_lhs@[k] as int) < k
                && (node_rhs@[k] as int) < k
                && node_lhs@[k] != node_rhs@[k]
                && node_input_mask@[k]
                    == (node_input_mask@[node_lhs@[k] as int] | node_input_mask@[node_rhs@[k] as int])
                && spec_popcount_u64(node_input_mask@[k]) <= (max_degree as nat)
            ),
        decreases n_wires - idx,
    {
        let idx_u64: u64 = idx as u64;
        if node_id[idx] != idx_u64 {
            return false;
        }
        let lhs: u64 = node_lhs[idx];
        let rhs: u64 = node_rhs[idx];
        if lhs >= idx_u64 || rhs >= idx_u64 || lhs == rhs {
            return false;
        }
        let expected_mask: u64 = node_input_mask[lhs as usize] | node_input_mask[rhs as usize];
        let got_mask: u64 = node_input_mask[idx];
        if got_mask != expected_mask {
            return false;
        }
        if popcount_u64(got_mask) > max_degree {
            return false;
        }
        idx = idx + 1usize;
    }

    let mut o: usize = 0usize;
    while o < output_xor_masks.len()
        invariant
            o <= output_xor_masks@.len(),
            total_wires <= 64u64 && (total_wires as nat) == node_id@.len(),
            forall|k: int| #![auto] 0 <= k < (o as int) ==> spec_wire_mask_fits(output_xor_masks@[k], total_wires),
        decreases output_xor_masks.len() - o,
    {
        let mask: u64 = output_xor_masks[o];
        if total_wires < 64u64 && (mask >> total_wires) != 0u64 {
            proof {
                assert(!spec_wire_mask_fits(output_xor_masks@[o as int], total_wires));
            }
            return false;
        }
        o = o + 1usize;
    }
    true
}

/// 6. Evaluate a packed monomial DAG at a single input `x < 2^{input_bits}`.
pub fn anf_eval_point_packed(
    input_bits: u64,
    output_bits: u64,
    max_degree: u64,
    node_id: &[u64],
    node_lhs: &[u64],
    node_rhs: &[u64],
    node_input_mask: &[u64],
    output_xor_masks: &[u64],
    x: u64,
) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (
            spec_packed_dag_well_formed(
                input_bits,
                output_bits,
                max_degree,
                node_id@,
                node_lhs@,
                node_rhs@,
                node_input_mask@,
                output_xor_masks@,
            )
            && (x >> input_bits) == 0u64
        ),
        out.is_some() ==> out.unwrap() == spec_anf_eval_point(
            input_bits,
            node_lhs@,
            node_rhs@,
            output_xor_masks@,
            x,
        ),
{
    if !anf_packed_dag_well_formed(
        input_bits,
        output_bits,
        max_degree,
        node_id,
        node_lhs,
        node_rhs,
        node_input_mask,
        output_xor_masks,
    ) {
        return None;
    }
    if (x >> input_bits) != 0u64 {
        return None;
    }
    let n_wires: usize = node_id.len();
    let in_usize: usize = input_bits as usize;
    let mut wires: u64 = x;
    let mut idx: usize = in_usize;
    while idx < n_wires
        invariant
            in_usize <= idx && idx <= n_wires && n_wires <= 64usize,
            in_usize == (input_bits as usize),
            n_wires == node_id@.len(),
            spec_packed_dag_well_formed(
                input_bits,
                output_bits,
                max_degree,
                node_id@,
                node_lhs@,
                node_rhs@,
                node_input_mask@,
                output_xor_masks@,
            ),
            wires == spec_eval_monomial_wires_prefix(input_bits, node_lhs@, node_rhs@, x, idx as nat),
        decreases n_wires - idx,
    {
        let lhs: u64 = node_lhs[idx];
        let rhs: u64 = node_rhs[idx];
        let a: u64 = (wires >> lhs) & 1u64;
        let b: u64 = (wires >> rhs) & 1u64;
        let val: u64 = a & b;
        if val == 1u64 {
            wires = wires | (1u64 << (idx as u64));
        }
        idx = idx + 1usize;
    }

    let n_out: usize = output_xor_masks.len();
    let mut res: u64 = 0u64;
    let mut o: usize = 0usize;
    while o < n_out
        invariant
            o <= n_out && n_out == output_xor_masks@.len() && n_out <= 64usize,
            wires == spec_eval_monomial_wires_prefix(input_bits, node_lhs@, node_rhs@, x, n_wires as nat),
            res == spec_pack_outputs_prefix(wires, output_xor_masks@, o as nat),
        decreases n_out - o,
    {
        let bit: u64 = parity_u64(wires & output_xor_masks[o]);
        if bit == 1u64 {
            res = res | (1u64 << (o as u64));
        }
        o = o + 1usize;
    }
    Some(res)
}

/// 7. Exhaustive truth-table replay verifier over ALL `2^{input_bits}` inputs (`1 <= input_bits <= 16`).
///    Refuses ANY mismatch (`E:anf-truth-table-mismatch`).
pub fn anf_truth_table_equiv_check(
    input_bits: u64,
    output_bits: u64,
    max_degree: u64,
    node_id: &[u64],
    node_lhs: &[u64],
    node_rhs: &[u64],
    node_input_mask: &[u64],
    output_xor_masks: &[u64],
    expected_outputs: &[u64],
) -> (ok: bool)
    ensures
        ok <==> (
            spec_packed_dag_well_formed(
                input_bits,
                output_bits,
                max_degree,
                node_id@,
                node_lhs@,
                node_rhs@,
                node_input_mask@,
                output_xor_masks@,
            )
            && expected_outputs@.len() == pow2(input_bits as nat)
            && forall|x: int| #![auto] 0 <= x < expected_outputs@.len() ==> (
                spec_anf_eval_point(input_bits, node_lhs@, node_rhs@, output_xor_masks@, x as u64)
                    == expected_outputs@[x]
            )
        ),
{
    if !anf_packed_dag_well_formed(
        input_bits,
        output_bits,
        max_degree,
        node_id,
        node_lhs,
        node_rhs,
        node_input_mask,
        output_xor_masks,
    ) {
        return false;
    }
    proof {
        lemma_shift_u64_eq_pow2(input_bits);
        lemma_pow2_mono(input_bits as nat, 16nat);
        assert(pow2(16) == 65_536nat) by (compute_only);
    }
    let table_len: u64 = 1u64 << input_bits;
    if expected_outputs.len() != (table_len as usize) {
        return false;
    }

    let mut x: u64 = 0u64;
    while x < table_len
        invariant
            x <= table_len,
            table_len == (1u64 << input_bits),
            (table_len as nat) == pow2(input_bits as nat),
            table_len <= 65_536u64,
            expected_outputs@.len() == (table_len as nat),
            spec_packed_dag_well_formed(
                input_bits,
                output_bits,
                max_degree,
                node_id@,
                node_lhs@,
                node_rhs@,
                node_input_mask@,
                output_xor_masks@,
            ),
            forall|k: int| #![auto] 0 <= k < (x as int) ==> (
                spec_anf_eval_point(input_bits, node_lhs@, node_rhs@, output_xor_masks@, k as u64)
                    == expected_outputs@[k]
            ),
        decreases table_len - x,
    {
        proof {
            assert((x >> input_bits) == 0u64) by (bit_vector)
                requires input_bits <= 16u64, x < (1u64 << input_bits);
        }
        let eval_opt = anf_eval_point_packed(
            input_bits,
            output_bits,
            max_degree,
            node_id,
            node_lhs,
            node_rhs,
            node_input_mask,
            output_xor_masks,
            x,
        );
        match eval_opt {
            Some(actual) => {
                if actual != expected_outputs[x as usize] {
                    return false;
                }
            }
            None => return false,
        }
        x = x + 1u64;
    }
    true
}

// ============================================================================
// 5. Honest Anti-Promotion Assurance Ceiling
// ============================================================================

/// 8. Strict ANF anti-promotion assurance firewall:
///    - `ANF_CERT_EXHAUSTIVE_TRUTH_TABLE` or `ANF_CERT_ALGEBRAIC_WITNESS` (valid `witness_kind <= 4`)
///      with `cert_verified == true` and `coercion_tier <= 1` -> allows up to `S5`.
///    - `ANF_CERT_UNVERIFIED_EXTERNAL_MODEL` or `cert_verified == false` -> strictly capped at `S2`.
///    - Refused coercion tier (`>= 2`) or invalid enum code -> `false`.
pub fn anf_assurance_ceiling_ok(
    claimed_rank: u8,
    cert_kind: u8,
    witness_kind: u8,
    cert_verified: bool,
    coercion_tier: u8,
) -> (ok: bool)
    ensures
        ok <==> spec_anf_assurance_ceiling_ok(
            claimed_rank,
            cert_kind,
            witness_kind,
            cert_verified,
            coercion_tier,
        ),
{
    if cert_kind > ANF_CERT_UNVERIFIED_EXTERNAL_MODEL || coercion_tier > COERCE_TIER_ONE_BILLED_NORM {
        return false;
    }
    if cert_kind == ANF_CERT_EXHAUSTIVE_TRUTH_TABLE && cert_verified {
        return claimed_rank <= 5u8;
    }
    if cert_kind == ANF_CERT_ALGEBRAIC_WITNESS {
        if witness_kind > ANF_WITNESS_SELECT_SWAP {
            return false;
        }
        if cert_verified {
            return claimed_rank <= 5u8;
        } else {
            return claimed_rank <= 2u8;
        }
    }
    claimed_rank <= 2u8
}

} // verus!
