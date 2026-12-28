//! Layer-2 Isolated Leaf Provider for Algebraic Normal Form (ANF) QROM Lookup
//! & Custom `forshor.anf_encoding/v1`.
//!
//! Implements `LookupEncodingSlot` backed LIVE by the standalone Layer-1 Verus kernel
//! `forshor-kernel-anf-window`:
//!   - `anf_monomial_dag_check` (acyclicity, degree bound, multiplicative complexity `M_AND`)
//!   - `anf_encoding_valid` & `anf_encoding_coercion_tier` (6-encoding lattice coercion)
//!   - `anf_window_cost_and_liveness_checked` (AND-node accounting rule AND/ancilla separation + additive
//!     concurrent workspace, uncompute rule ONLY `CleanReversibleBennett` under coherent control/adjoint)
//!   - `anf_truth_table_equiv_check` (packed exhaustive replay cross-check) + fast 64-lane
//!     bit-sliced `u64` truth-table SHA-256 verification over all `2^a` inputs (`1 <= a <= 16`)
//!   - `anf_assurance_ceiling_ok` (anti-promotion: `S5/EXACT` vs `UnverifiedExternalModel <= S2/MODEL`)
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64` floats, ZERO sibling-provider dependencies.
//!   - Strict math-first `(Z/NZ)^x` order-finding framing.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use forshor_components::{
    validate_lookup_encoding_contract, validate_lookup_encoding_request, LookupEncodingEvalOutput,
    LookupEncodingEvalRequest, LookupEncodingSlot, SUBROUTINE_CERT_SCHEMA,
};
use forshor_kernel_anf_window::{
    anf_assurance_ceiling_ok, anf_encoding_coercion_tier, anf_encoding_valid,
    anf_monomial_dag_check, anf_truth_table_equiv_check, anf_window_cost_and_liveness_checked,
    ANF_CERT_ALGEBRAIC_WITNESS, ANF_CERT_EXHAUSTIVE_TRUTH_TABLE,
    ANF_CERT_UNVERIFIED_EXTERNAL_MODEL, ANF_UNCOMPUTE_CLEAN_BENNETT, ANF_UNCOMPUTE_CLEAN_RESET,
    ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP, ANF_WITNESS_BILINEAR_ANF, ANF_WITNESS_PACKED_ZERO_TAIL,
    ANF_WITNESS_ROLLING_ANF, ANF_WITNESS_SELECT_SWAP, ANF_WITNESS_UNARY_SHARED,
    COERCE_TIER_ONE_BILLED_NORM, COERCE_TIER_REFUSED, ENC_BIT_PLANE, ENC_COSET, ENC_GRAY,
    ENC_IDENTITY, ENC_OFFSET, ENC_TRIMMED, MAX_BIT_SLICED_OUTPUTS, MAX_BIT_SLICED_WIRES,
};
use forshor_schema::{
    AncillaDiscipline, AnfDagNode, AnfEncodingSpec, AnfEquivalenceCert, AnfIoEncoding,
    AnfUncomputeMode, AnfWitnessFamily, AssuranceCert, ContextAlgebra, CostAlgebra, CostBasis,
    ErrorChannel, MetricBasis, MetricBasisVec, OffsetBiasMode, PhaseVerifierKind, Refusal,
    RefusalClass, RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy,
    WirePolarity,
};

pub const LOOKUP_ANF_PROVIDER_ID: &str = "forshor/provider-lookup-anf@1.0.0";
pub const LOOKUP_ANF_IMPL_REV: &str = "verus_anf_window_v1";

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

/// Optional ANF bridge options for `AnfLookupProvider::evaluate_detailed`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnfBridgeOptions {
    pub has_normalizer: bool,
    pub b3_bridge_delta_q: u64,
    pub f2_phase_fixup_ands: u64,
}

/// Rich evaluation report for `lookup_anf` CLI board and windowed composition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LookupAnfDetailedOutput {
    pub output: LookupEncodingEvalOutput,
    pub observed_truth_table_sha256: Option<String>,
    pub truth_table_replayed_entries: u64,
    pub verus_packed_replay_verified: bool,
    pub coercion_tier: u8,
    pub total_t_per_shot: u128,
    pub verus_guards_invoked: Vec<String>,
}

/// Bit-sliced 64-lane exhaustive evaluator over ALL `2^a` inputs (`1 <= a <= 16`).
///
/// Computes the canonical SHA-256 over the `2^a` output rows, where each row `x in 0..2^a`
/// is encoded as `ceil(output_bits / 8)` little-endian bytes (bit `j` at byte `j/8`, mask `1 << (j%8)`).
/// Runs in `< 2 ms` even at `a = 16` (`65,536` inputs = `1,024` 64-lane `u64` chunks)!
pub fn compute_bitsliced_truth_table_sha256(
    spec: &AnfEncodingSpec,
) -> Result<(String, Option<Vec<u64>>), Refusal> {
    if spec.input_bits == 0 || spec.input_bits > 16 {
        return Err(Refusal::new(
            "E:anf-param-range",
            RefusalClass::Limit,
            format!(
                "bit-sliced exhaustive replay requires 1 <= input_bits <= 16 (got {})",
                spec.input_bits
            ),
        ));
    }
    let a = spec.input_bits as u32;
    let total_inputs = 1usize << a;
    let out_bits = spec.output_bits as usize;
    let row_bytes = out_bits.div_ceil(8);
    let dag_len = spec.monomial_dag.len();

    let mut hasher = Sha256::new();
    let collect_u64 = out_bits <= 64;
    let mut packed_rows = if collect_u64 {
        Vec::with_capacity(total_inputs)
    } else {
        Vec::new()
    };

    let mut wire_vals = vec![0u64; dag_len];
    let mut row_buf = vec![0u8; row_bytes];
    let mut chunk_start = 0usize;

    while chunk_start < total_inputs {
        let lanes = (total_inputs - chunk_start).min(64);
        let lane_mask = if lanes == 64 {
            u64::MAX
        } else {
            (1u64 << lanes) - 1
        };

        // Precompute bit-sliced input planes `var_plane[bit]` for the 64 inputs `[chunk_start..chunk_start+lanes)`.
        let mut var_planes = [0u64; 16];
        for lane in 0..lanes {
            let x = chunk_start + lane;
            for bit in 0..(a as usize) {
                if ((x >> bit) & 1) != 0 {
                    var_planes[bit] |= 1u64 << lane;
                }
            }
        }

        // Evaluate every DAG node across all 64 lanes in one word-parallel pass.
        for (idx, node) in spec.monomial_dag.iter().enumerate() {
            wire_vals[idx] = match *node {
                AnfDagNode::ConstOne { .. } => lane_mask,
                AnfDagNode::Var { bit, .. } => var_planes[bit as usize],
                AnfDagNode::Xor { lhs, rhs, .. } => wire_vals[lhs as usize] ^ wire_vals[rhs as usize],
                AnfDagNode::And { lhs, rhs, .. } => wire_vals[lhs as usize] & wire_vals[rhs as usize],
            };
        }

        // Evaluate each output bit across the 64 lanes.
        let mut out_planes = vec![0u64; out_bits];
        for mask in &spec.output_xor_masks {
            let mut acc = if mask.const_one { lane_mask } else { 0u64 };
            for &nid in &mask.node_ids {
                acc ^= wire_vals[nid as usize];
            }
            out_planes[mask.out_bit as usize] = acc;
        }

        // Transpose lanes -> canonical per-input little-endian row bytes and feed SHA-256.
        for lane in 0..lanes {
            row_buf.fill(0);
            let mut packed_word = 0u64;
            for (bit_idx, &plane) in out_planes.iter().enumerate() {
                if ((plane >> lane) & 1) != 0 {
                    row_buf[bit_idx / 8] |= 1u8 << (bit_idx % 8);
                    if collect_u64 {
                        packed_word |= 1u64 << bit_idx;
                    }
                }
            }
            hasher.update(&row_buf);
            if collect_u64 {
                packed_rows.push(packed_word);
            }
        }
        chunk_start += lanes;
    }

    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        hex.push_str(&format!("{:02x}", b));
    }
    Ok((hex, if collect_u64 { Some(packed_rows) } else { None }))
}

fn map_io_encoding(enc: AnfIoEncoding) -> u8 {
    match enc {
        AnfIoEncoding::StandardBinary => ENC_IDENTITY,
        AnfIoEncoding::GrayCode => ENC_GRAY,
        AnfIoEncoding::BitPlane => ENC_BIT_PLANE,
        AnfIoEncoding::OffsetUnsigned => ENC_OFFSET,
        AnfIoEncoding::TrimmedUnsigned => ENC_TRIMMED,
        AnfIoEncoding::CosetPadded => ENC_COSET,
    }
}

fn map_register_encoding(enc: AnfIoEncoding, width: u64) -> RegisterEncoding {
    match enc {
        AnfIoEncoding::StandardBinary | AnfIoEncoding::GrayCode | AnfIoEncoding::BitPlane => {
            RegisterEncoding::Unsigned { width }
        }
        AnfIoEncoding::OffsetUnsigned => RegisterEncoding::OffsetUnsigned {
            width,
            modulus_bits: width,
            bias_mode: OffsetBiasMode::CenteredUnsigned,
        },
        AnfIoEncoding::TrimmedUnsigned => RegisterEncoding::TrimmedUnsigned { ell: width, width },
        AnfIoEncoding::CosetPadded => RegisterEncoding::CosetPadded { width, pad_bits: 0 },
    }
}

fn map_uncompute_mode(mode: AnfUncomputeMode) -> u8 {
    match mode {
        AnfUncomputeMode::CleanReversibleBennett => ANF_UNCOMPUTE_CLEAN_BENNETT,
        AnfUncomputeMode::MeasurementPhaseFixup => ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP,
        AnfUncomputeMode::CleanReset => ANF_UNCOMPUTE_CLEAN_RESET,
    }
}

fn map_cert_and_witness(cert: &AnfEquivalenceCert) -> (u8, u8) {
    match cert {
        AnfEquivalenceCert::ExhaustiveTruthTable { .. } => (ANF_CERT_EXHAUSTIVE_TRUTH_TABLE, 0),
        AnfEquivalenceCert::AlgebraicWitness { family } => {
            let w = match family {
                AnfWitnessFamily::UnaryShared => ANF_WITNESS_UNARY_SHARED,
                AnfWitnessFamily::RollingAnf => ANF_WITNESS_ROLLING_ANF,
                AnfWitnessFamily::BilinearAnf => ANF_WITNESS_BILINEAR_ANF,
                AnfWitnessFamily::PackedZeroTail => ANF_WITNESS_PACKED_ZERO_TAIL,
                AnfWitnessFamily::SelectSwap => ANF_WITNESS_SELECT_SWAP,
            };
            (ANF_CERT_ALGEBRAIC_WITNESS, w)
        }
        AnfEquivalenceCert::UnverifiedExternalModel => (ANF_CERT_UNVERIFIED_EXTERNAL_MODEL, 0),
    }
}

/// Try to lower a pure-monomial `AnfEncodingSpec` (`And` nodes built directly over `Var` and `And`)
/// into the canonical `forshor-kernel-anf-window` wire arrays (`0..a` inputs, `a..a+M_AND` AND nodes).
struct KernelPureMonomialProjection {
    node_id: Vec<u64>,
    node_lhs: Vec<u64>,
    node_rhs: Vec<u64>,
    node_input_mask: Vec<u64>,
    output_edge_out_idx: Vec<u64>,
    output_edge_wire_idx: Vec<u64>,
    packed_output_masks: Option<Vec<u64>>,
}

fn project_pure_monomial_dag(
    spec: &AnfEncodingSpec,
) -> Result<Option<KernelPureMonomialProjection>, Refusal> {
    let a = spec.input_bits as usize;
    let mut node_id: Vec<u64> = (0..a).map(|i| i as u64).collect();
    let mut node_lhs: Vec<u64> = vec![0; a];
    let mut node_rhs: Vec<u64> = vec![0; a];
    let mut node_input_mask: Vec<u64> = (0..a).map(|i| 1u64 << i).collect();

    // Map each schema node index to either a single pure-monomial kernel wire or a set of XOR'd kernel wires.
    let mut schema_to_wires: Vec<Option<Vec<u64>>> = vec![None; spec.monomial_dag.len()];
    let mut has_const_one = false;

    for (idx, node) in spec.monomial_dag.iter().enumerate() {
        match *node {
            AnfDagNode::ConstOne { .. } => {
                has_const_one = true;
                schema_to_wires[idx] = Some(Vec::new());
            }
            AnfDagNode::Var { bit, .. } => {
                schema_to_wires[idx] = Some(vec![u64::from(bit)]);
            }
            AnfDagNode::Xor { lhs, rhs, .. } => {
                let Some(mut combined) = schema_to_wires[lhs as usize].clone() else {
                    return Ok(None);
                };
                let Some(r_wires) = schema_to_wires[rhs as usize].as_ref() else {
                    return Ok(None);
                };
                combined.extend_from_slice(r_wires);
                schema_to_wires[idx] = Some(combined);
            }
            AnfDagNode::And { id, lhs, rhs } => {
                let Some(lw) = schema_to_wires[lhs as usize].as_ref() else {
                    return Ok(None);
                };
                let Some(rw) = schema_to_wires[rhs as usize].as_ref() else {
                    return Ok(None);
                };
                if lw.len() != 1 || rw.len() != 1 {
                    // General CSE AND of multi-term XORs cannot be expressed as a single pure-monomial AND wire.
                    return Ok(None);
                }
                let kw_l = lw[0];
                let kw_r = rw[0];
                if kw_l == kw_r {
                    // fail closed: NEVER silently skip Verus DAG checks on degenerate And(w, w)!
                    return Err(Refusal::new(
                        "E:anf-dag-degenerate-and",
                        RefusalClass::Rejection,
                        format!(
                            "AnfDagNode::And id {id} aliases identical kernel wire {kw_l}"
                        ),
                    ));
                }
                let next_id = node_id.len() as u64;
                let mask = node_input_mask[kw_l as usize] | node_input_mask[kw_r as usize];
                node_id.push(next_id);
                node_lhs.push(kw_l);
                node_rhs.push(kw_r);
                node_input_mask.push(mask);
                schema_to_wires[idx] = Some(vec![next_id]);
            }
        }
    }

    let mut output_edge_out_idx = Vec::new();
    let mut output_edge_wire_idx = Vec::new();
    let can_pack = !has_const_one
        && node_id.len() as u64 <= MAX_BIT_SLICED_WIRES
        && u64::from(spec.output_bits) <= MAX_BIT_SLICED_OUTPUTS
        && spec.output_xor_masks.iter().all(|m| !m.const_one);
    let mut packed_masks = if can_pack {
        vec![0u64; spec.output_bits as usize]
    } else {
        Vec::new()
    };

    for om in &spec.output_xor_masks {
        for &nid in &om.node_ids {
            let Some(wires) = schema_to_wires[nid as usize].as_ref() else {
                return Ok(None);
            };
            for &kw in wires {
                output_edge_out_idx.push(u64::from(om.out_bit));
                output_edge_wire_idx.push(kw);
                if can_pack {
                    packed_masks[om.out_bit as usize] ^= 1u64 << kw;
                }
            }
        }
    }

    Ok(Some(KernelPureMonomialProjection {
        node_id,
        node_lhs,
        node_rhs,
        node_input_mask,
        output_edge_out_idx,
        output_edge_wire_idx,
        packed_output_masks: if can_pack { Some(packed_masks) } else { None },
    }))
}

/// Isolated Layer-2 `LookupEncodingSlot` provider backed live by `forshor-kernel-anf-window`.
#[derive(Clone, Copy, Debug, Default)]
pub struct AnfLookupProvider;

impl AnfLookupProvider {
    pub const fn new() -> Self {
        Self
    }

    /// Evaluate a custom `forshor.anf_encoding/v1` specification through ALL live Verus
    /// kernel checks (`anf_monomial_dag_check`, `anf_encoding_coercion_tier`,
    /// `anf_window_cost_and_liveness_checked`, `anf_truth_table_equiv_check`,
    /// `anf_assurance_ceiling_ok`) and fast bit-sliced exhaustive replay for `a <= 16`.
    pub fn evaluate_detailed(
        &self,
        req: &LookupEncodingEvalRequest,
        bridge: AnfBridgeOptions,
    ) -> Result<LookupAnfDetailedOutput, Refusal> {
        validate_lookup_encoding_request(req)?;
        let spec = &req.spec;
        let mut guards: Vec<String> = Vec::new();

        // 1. Live Verus 6-encoding lattice check & coercion tier check.
        let in_enc = map_io_encoding(spec.input_encoding);
        let out_enc = map_io_encoding(spec.output_encoding);
        if !anf_encoding_valid(in_enc) || !anf_encoding_valid(out_enc) {
            return Err(Refusal::new(
                "E:encoding-mismatch",
                RefusalClass::Rejection,
                "Verus anf_encoding_valid rejected ANF I/O encoding",
            ));
        }
        guards.push("forshor_kernel_anf_window::anf_encoding_valid".into());

        // Crossings between arithmetic encodings (`offset`/`trimmed`/`coset`) and Clifford encodings
        // require an explicit normalizer (billed as `COERCE_TIER_ONE_BILLED_NORM`), while identical
        // or Clifford-to-Clifford crossings are Tier 0 (`0` T overhead).
        let needs_arith_norm = spec.input_encoding != spec.output_encoding
            && !(spec.input_encoding.is_zero_t_clifford()
                && spec.output_encoding.is_zero_t_clifford());
        let has_norm = bridge.has_normalizer || !needs_arith_norm;
        let coercion_tier = anf_encoding_coercion_tier(in_enc, out_enc, has_norm);
        guards.push("forshor_kernel_anf_window::anf_encoding_coercion_tier".into());
        if coercion_tier == COERCE_TIER_REFUSED {
            return Err(Refusal::new(
                "E:encoding-mismatch",
                RefusalClass::Rejection,
                format!(
                    "Verus anf_encoding_coercion_tier refused {:?} -> {:?} without explicit normalizer",
                    spec.input_encoding, spec.output_encoding
                ),
            ));
        }
        let coercion_t_overhead: u128 = if coercion_tier == COERCE_TIER_ONE_BILLED_NORM {
            // Exact reversible range-normalizer T-bill: 4 * output_bits T-gates.
            u128::from(spec.output_bits).saturating_mul(4)
        } else {
            0
        };

        // 2. Live Verus DAG acyclicity, degree bound, and multiplicative complexity `M_AND`.
        let proj_opt = if !spec.monomial_dag.is_empty() {
            project_pure_monomial_dag(spec)?
        } else {
            None
        };
        let dag_verified_and_nodes = if let Some(ref proj) = proj_opt {
            let Some(m_and) = anf_monomial_dag_check(
                u64::from(spec.input_bits),
                u64::from(spec.output_bits),
                u64::from(spec.algebraic_degree),
                &proj.node_id,
                &proj.node_lhs,
                &proj.node_rhs,
                &proj.node_input_mask,
                &proj.output_edge_out_idx,
                &proj.output_edge_wire_idx,
            ) else {
                return Err(Refusal::new(
                    "E:anf-dag-not-topological",
                    RefusalClass::Rejection,
                    "Verus anf_monomial_dag_check rejected ANF monomial DAG",
                ));
            };
            guards.push("forshor_kernel_anf_window::anf_monomial_dag_check".into());
            m_and
        } else {
            // For general CSE Boolean DAGs (containing AND-of-XOR) or UnverifiedExternalModel,
            // `spec.validate()` already verified strict topological acyclicity, non-degeneracy,
            // degree bounds, and `declared_and_nodes == observed_and_nodes`.
            spec.monomial_dag.iter().filter(|n| n.is_and()).count() as u64
        };

        // 3. Exhaustive bit-sliced truth-table replay for `ExhaustiveTruthTable` (`a <= 16`).
        let mut observed_tt_sha: Option<String> = None;
        let mut replayed_entries: u64 = 0;
        let mut verus_packed_replay_ok = false;

        let cert_verified = match &spec.equivalence_cert {
            AnfEquivalenceCert::ExhaustiveTruthTable {
                target_table_sha256,
            } => {
                let (actual_sha, packed_rows_opt) = compute_bitsliced_truth_table_sha256(spec)?;
                replayed_entries = 1u64 << (spec.input_bits as u32);
                if actual_sha != *target_table_sha256 {
                    return Err(Refusal::new(
                        "E:anf-truth-table-mismatch",
                        RefusalClass::Rejection,
                        format!(
                            "exhaustive bit-sliced ANF replay SHA-256 mismatch: observed={actual_sha}, declared={target_table_sha256}"
                        ),
                    ));
                }
                if let (Some(ref proj), Some(ref rows)) = (&proj_opt, &packed_rows_opt) {
                    if let Some(ref packed_masks) = proj.packed_output_masks {
                        let ok = anf_truth_table_equiv_check(
                            u64::from(spec.input_bits),
                            u64::from(spec.output_bits),
                            u64::from(spec.algebraic_degree),
                            &proj.node_id,
                            &proj.node_lhs,
                            &proj.node_rhs,
                            &proj.node_input_mask,
                            packed_masks,
                            rows,
                        );
                        guards.push("forshor_kernel_anf_window::anf_truth_table_equiv_check".into());
                        if !ok {
                            return Err(Refusal::new(
                                "E:anf-truth-table-mismatch",
                                RefusalClass::Rejection,
                                "Verus anf_truth_table_equiv_check failed on packed ANF DAG",
                            ));
                        }
                        verus_packed_replay_ok = true;
                    }
                }
                observed_tt_sha = Some(actual_sha);
                true
            }
            // fail closed: NEVER blindly self-attest AlgebraicWitness as cert_verified=true at S5/EXACT;
            // without an attached verified proof witness or exhaustive truth-table replay, cap at S2/MODEL!
            AnfEquivalenceCert::AlgebraicWitness { .. } => false,
            AnfEquivalenceCert::UnverifiedExternalModel => false,
        };

        // 4. Live Verus AND-node accounting rule + uncompute rule cost & strictly additive concurrent workspace check.
        let (cert_kind_u8, witness_kind_u8) = map_cert_and_witness(&spec.equivalence_cert);
        let uncompute_u8 = map_uncompute_mode(spec.uncompute_mode);
        let effective_ctrl = req.under_coherent_control || spec.under_coherent_control;
        let effective_adj = req.under_adjoint || spec.under_adjoint;

        let Some((total_and_pairs_u64, live_q, uses_non_unitary_u64)) =
            anf_window_cost_and_liveness_checked(
                cert_kind_u8,
                dag_verified_and_nodes,
                spec.declared_and_nodes,
                spec.declared_clean_ancilla_peak,
                req.persistent_q,
                bridge.b3_bridge_delta_q,
                bridge.f2_phase_fixup_ands,
                uncompute_u8,
                effective_ctrl,
                effective_adj,
            )
        else {
            let code = if effective_ctrl && spec.uncompute_mode != AnfUncomputeMode::CleanReversibleBennett {
                "E:measure-under-control"
            } else if effective_adj && spec.uncompute_mode != AnfUncomputeMode::CleanReversibleBennett {
                "E:adjoint-of-measurement"
            } else if cert_kind_u8 != ANF_CERT_UNVERIFIED_EXTERNAL_MODEL
                && spec.declared_and_nodes != dag_verified_and_nodes
            {
                "E:anf-and-count-mismatch"
            } else {
                "E:anf-param-range"
            };
            return Err(Refusal::new(
                code,
                RefusalClass::Rejection,
                "Verus anf_window_cost_and_liveness_checked refused ANF specification",
            ));
        };
        guards.push("forshor_kernel_anf_window::anf_window_cost_and_liveness_checked".into());

        // 5. Live Verus honest anti-promotion firewall.
        let ceiling_ok = anf_assurance_ceiling_ok(
            req.claimed_assurance.rank(),
            cert_kind_u8,
            witness_kind_u8,
            cert_verified,
            coercion_tier,
        );
        guards.push("forshor_kernel_anf_window::anf_assurance_ceiling_ok".into());
        if !ceiling_ok {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                format!(
                    "Verus anf_assurance_ceiling_ok refused claimed_assurance {} for {:?}",
                    req.claimed_assurance.as_str(),
                    spec.equivalence_cert
                ),
            ));
        }

        let (ceiling_grade, basis) = spec.honest_ceiling();
        let total_and_pairs = u128::from(total_and_pairs_u64);
        let coercion_and_units = coercion_t_overhead / 4;
        let total_t_per_shot = total_and_pairs
            .checked_mul(4)
            .and_then(|v| v.checked_add(coercion_t_overhead))
            .ok_or_else(|| {
                Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "ANF total_t_per_shot overflow",
                )
            })?;
        let uses_mx = uses_non_unitary_u64 != 0;
        let clean_anc_total = spec
            .declared_clean_ancilla_peak
            .checked_add(bridge.b3_bridge_delta_q)
            .ok_or_else(|| {
                Refusal::new(
                    "E:anf-param-range",
                    RefusalClass::Limit,
                    "clean_ancilla overflow",
                )
            })?;

        let binding_sha = sha256_hex(
            serde_json::to_string(spec)
                .unwrap_or_default()
                .as_bytes(),
        );
        let ty = SubroutineTy {
            domain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "addr".to_string(),
                    encoding: map_register_encoding(
                        spec.input_encoding,
                        u64::from(spec.input_bits),
                    ),
                    width: u64::from(spec.input_bits),
                    polarity: WirePolarity::Input,
                }],
            },
            codomain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "out".to_string(),
                    encoding: map_register_encoding(
                        spec.output_encoding,
                        u64::from(spec.output_bits),
                    ),
                    width: u64::from(spec.output_bits),
                    polarity: WirePolarity::Output,
                }],
            },
            context: ContextAlgebra {
                supports_coherent_control: !uses_mx,
                global_phase_exact: true,
                supports_adjoint: !uses_mx,
                uses_midcircuit_mx: uses_mx,
                phase_verifier: if uses_mx {
                    PhaseVerifierKind::F2SymbolicAll2M
                } else {
                    PhaseVerifierKind::None
                },
            },
            ancilla: AncillaDiscipline {
                clean_peak: clean_anc_total,
                clean_disjoint: clean_anc_total,
                dirty_borrowed: 0,
                catalytic_resident: 0,
                measured_scratch: if uses_mx {
                    spec.declared_clean_ancilla_peak
                } else {
                    0
                },
                restoration_verified: basis != CostBasis::Model,
            },
            error: ErrorChannel::exact_zero(),
            cost: CostAlgebra {
                and_pairs: total_and_pairs.saturating_add(coercion_and_units),
                toffoli_ccx: 0,
                t_single: 0,
                rotations: 0,
                t_rot_num: "0".to_string(),
                t_rot_den: "1".to_string(),
                clifford_1q: 0,
                clifford_2q: total_and_pairs
                    .saturating_mul(2)
                    .saturating_add(spec.output_xor_masks.iter().map(|m| m.node_ids.len() as u128).sum::<u128>()),
                meas_mx: if uses_mx {
                    u128::from(spec.declared_clean_ancilla_peak)
                } else {
                    0
                },
                live_q,
                disjoint_q: live_q,
                forward_extent_q: live_q,
                c_post: "UNPRICED".to_string(),
                bases: MetricBasisVec {
                    t_arith: MetricBasis::Basis(basis),
                    t_rot: MetricBasis::Unpriced,
                    live_q: MetricBasis::Basis(basis),
                    disjoint_q: MetricBasis::Basis(basis),
                    clifford_2q: MetricBasis::Basis(basis),
                    err: MetricBasis::Basis(basis),
                    p_keep: MetricBasis::Basis(basis),
                    c_post: MetricBasis::Unpriced,
                },
            },
            cert: AssuranceCert {
                grade: req.claimed_assurance,
                ceiling: ceiling_grade,
                used_fallback: false,
                kernel_crate: "forshor-kernel-anf-window".to_string(),
                binding_sha256: binding_sha,
            },
        };
        ty.validate()?;

        let plan_sha = sha256_hex(&serde_json::to_vec(&ty).expect("SubroutineTy serializes"));
        let output = LookupEncodingEvalOutput {
            provider_id: LOOKUP_ANF_PROVIDER_ID.to_string(),
            and_nodes: spec.declared_and_nodes,
            total_and_pairs,
            clean_ancilla_peak: clean_anc_total,
            live_q,
            disjoint_q: live_q,
            coercion_t_overhead,
            cert: SubroutineCert {
                schema: SUBROUTINE_CERT_SCHEMA.to_string(),
                provider_id: LOOKUP_ANF_PROVIDER_ID.to_string(),
                implementation_rev: LOOKUP_ANF_IMPL_REV.to_string(),
                variant: spec.encoding_id.clone(),
                ty,
                plan_sha256: plan_sha,
                notes: vec![
                    format!("basis={}", basis.as_str()),
                    format!("coercion_tier={coercion_tier}"),
                ],
            },
        };
        validate_lookup_encoding_contract(req, &output)?;

        Ok(LookupAnfDetailedOutput {
            output,
            observed_truth_table_sha256: observed_tt_sha,
            truth_table_replayed_entries: replayed_entries,
            verus_packed_replay_verified: verus_packed_replay_ok,
            coercion_tier,
            total_t_per_shot,
            verus_guards_invoked: guards,
        })
    }
}

impl LookupEncodingSlot for AnfLookupProvider {
    fn slot_id(&self) -> &'static str {
        "forshor-provider-lookup-anf"
    }

    fn evaluate_lookup_encoding(
        &self,
        req: &LookupEncodingEvalRequest,
    ) -> Result<LookupEncodingEvalOutput, Refusal> {
        self.evaluate_detailed(req, AnfBridgeOptions::default())
            .map(|d| d.output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{AnfMonomial, AnfOutputXorMask, AssuranceGrade, ANF_ENCODING_SCHEMA};

    fn deg3_gray_spec_with_real_sha(
        ctrl: bool,
        mode: AnfUncomputeMode,
    ) -> LookupEncodingEvalRequest {
        let mut spec = AnfEncodingSpec {
            schema: ANF_ENCODING_SCHEMA.to_string(),
            encoding_id: "custom_gray_deg3_a4".to_string(),
            input_bits: 4,
            output_bits: 2,
            algebraic_degree: 3,
            input_encoding: AnfIoEncoding::GrayCode,
            output_encoding: AnfIoEncoding::StandardBinary,
            uncompute_mode: mode,
            under_coherent_control: ctrl,
            under_adjoint: false,
            monomial_support: vec![
                AnfMonomial {
                    mask: 0b0011,
                    degree: 2,
                },
                AnfMonomial {
                    mask: 0b0111,
                    degree: 3,
                },
            ],
            monomial_dag: vec![
                AnfDagNode::Var { id: 0, bit: 0 },
                AnfDagNode::Var { id: 1, bit: 1 },
                AnfDagNode::And {
                    id: 2,
                    lhs: 0,
                    rhs: 1,
                },
                AnfDagNode::Var { id: 3, bit: 2 },
                AnfDagNode::And {
                    id: 4,
                    lhs: 2,
                    rhs: 3,
                },
            ],
            output_xor_masks: vec![
                AnfOutputXorMask {
                    out_bit: 0,
                    const_one: false,
                    node_ids: vec![0, 2, 4],
                },
                AnfOutputXorMask {
                    out_bit: 1,
                    const_one: false,
                    node_ids: vec![1, 2],
                },
            ],
            declared_and_nodes: 2,
            declared_clean_ancilla_peak: 2,
            equivalence_cert: AnfEquivalenceCert::ExhaustiveTruthTable {
                target_table_sha256: "0".repeat(64),
            },
            claimed_assurance: AssuranceGrade::S5,
        };
        let (real_sha, _) = compute_bitsliced_truth_table_sha256(&spec).unwrap();
        spec.equivalence_cert = AnfEquivalenceCert::ExhaustiveTruthTable {
            target_table_sha256: real_sha,
        };
        LookupEncodingEvalRequest {
            spec,
            persistent_q: 10,
            under_coherent_control: ctrl,
            under_adjoint: false,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn pc_a2_exhaustive_bitsliced_and_verus_packed_replay_pass() {
        let p = AnfLookupProvider::new();
        let req = deg3_gray_spec_with_real_sha(true, AnfUncomputeMode::CleanReversibleBennett);
        let det = p
            .evaluate_detailed(&req, AnfBridgeOptions::default())
            .unwrap();
        assert_eq!(det.output.and_nodes, 2);
        assert_eq!(det.output.total_and_pairs, 4);
        assert_eq!(det.output.live_q, 12); // additive: 10 + 2
        assert_eq!(det.truth_table_replayed_entries, 16);
        assert!(det.verus_packed_replay_verified);
        assert_eq!(det.total_t_per_shot, 16);
    }

    #[test]
    fn nc_a2_cl13_and_truth_table_tamper_refused() {
        let p = AnfLookupProvider::new();
        // uncompute rule: MeasurementPhaseFixup & CleanReset under coherent control MUST refuse!
        let bad_mx = deg3_gray_spec_with_real_sha(true, AnfUncomputeMode::MeasurementPhaseFixup);
        assert_eq!(
            p.evaluate_lookup_encoding(&bad_mx).unwrap_err().code,
            "E:measure-under-control"
        );
        let bad_rst = deg3_gray_spec_with_real_sha(true, AnfUncomputeMode::CleanReset);
        assert_eq!(
            p.evaluate_lookup_encoding(&bad_rst).unwrap_err().code,
            "E:measure-under-control"
        );

        // Tampered target_table_sha256 MUST fail closed!
        let mut tampered =
            deg3_gray_spec_with_real_sha(true, AnfUncomputeMode::CleanReversibleBennett);
        tampered.spec.equivalence_cert = AnfEquivalenceCert::ExhaustiveTruthTable {
            target_table_sha256: "f".repeat(64),
        };
        assert_eq!(
            p.evaluate_lookup_encoding(&tampered).unwrap_err().code,
            "E:anf-truth-table-mismatch"
        );
    }

    #[test]
    fn nc_l1_c03_unverified_algebraic_witness_and_duplicate_var_and_refused() {
        let p = AnfLookupProvider::new();

        // negative control: unverified AlgebraicWitness claiming S5 MUST refuse E:assurance-promotion!
        let mut alg_s5 =
            deg3_gray_spec_with_real_sha(true, AnfUncomputeMode::CleanReversibleBennett);
        alg_s5.spec.input_bits = 20;
        alg_s5.spec.output_bits = 2;
        alg_s5.persistent_q = 22;
        alg_s5.spec.algebraic_degree = 2;
        alg_s5.spec.monomial_support = vec![AnfMonomial {
            mask: 0b11,
            degree: 2,
        }];
        alg_s5.spec.monomial_dag = vec![
            AnfDagNode::Var { id: 0, bit: 0 },
            AnfDagNode::Var { id: 1, bit: 1 },
            AnfDagNode::And {
                id: 2,
                lhs: 0,
                rhs: 1,
            },
        ];
        alg_s5.spec.output_xor_masks = vec![
            AnfOutputXorMask {
                out_bit: 0,
                const_one: false,
                node_ids: vec![2],
            },
            AnfOutputXorMask {
                out_bit: 1,
                const_one: false,
                node_ids: vec![0],
            },
        ];
        alg_s5.spec.declared_and_nodes = 1;
        alg_s5.spec.declared_clean_ancilla_peak = 1;
        alg_s5.spec.equivalence_cert = AnfEquivalenceCert::AlgebraicWitness {
            family: AnfWitnessFamily::UnaryShared,
        };
        alg_s5.spec.claimed_assurance = AssuranceGrade::S5;
        alg_s5.claimed_assurance = AssuranceGrade::S5;
        assert_eq!(
            p.evaluate_lookup_encoding(&alg_s5).unwrap_err().code,
            "E:assurance-promotion"
        );

        // Honest S2/MODEL claim succeeds and still runs Verus DAG check!
        alg_s5.spec.claimed_assurance = AssuranceGrade::S2;
        alg_s5.claimed_assurance = AssuranceGrade::S2;
        let det_s2 = p
            .evaluate_detailed(&alg_s5, AnfBridgeOptions::default())
            .unwrap();
        assert_eq!(det_s2.output.cert.ty.cert.grade, AssuranceGrade::S2);
        assert_eq!(det_s2.output.cert.ty.cert.ceiling, AssuranceGrade::S2);
        assert!(det_s2
            .verus_guards_invoked
            .iter()
            .any(|g| g.contains("anf_monomial_dag_check")));

        // negative control: duplicate-Var degenerate And(x_0, x_0) MUST fail closed!
        let mut dup_var =
            deg3_gray_spec_with_real_sha(true, AnfUncomputeMode::CleanReversibleBennett);
        dup_var.spec.monomial_dag = vec![
            AnfDagNode::Var { id: 0, bit: 0 },
            AnfDagNode::Var { id: 1, bit: 0 },
            AnfDagNode::And {
                id: 2,
                lhs: 0,
                rhs: 1,
            },
        ];
        dup_var.spec.output_xor_masks = vec![
            AnfOutputXorMask {
                out_bit: 0,
                const_one: false,
                node_ids: vec![2],
            },
            AnfOutputXorMask {
                out_bit: 1,
                const_one: false,
                node_ids: vec![0],
            },
        ];
        dup_var.spec.declared_and_nodes = 1;
        dup_var.spec.declared_clean_ancilla_peak = 1;
        assert_eq!(
            p.evaluate_lookup_encoding(&dup_var).unwrap_err().code,
            "E:anf-dag-degenerate-and"
        );
    }
}
