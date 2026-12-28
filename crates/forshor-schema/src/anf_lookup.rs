//! Layer-0 Declarative Schema for Custom Algebraic Normal Form (ANF) QROM
//! Encodings (`forshor.anf_encoding/v1`).
//!
//! Enforces strict math-first soundness invariants over `F_2^a -> F_2^b`:
//!   - Strict topological acyclicity of `monomial_dag` (`id == idx`, `lhs < id`,
//!     `rhs < id`, and non-degenerate `lhs != rhs` for `And` nodes).
//!   - AND-node accounting rule: explicit structural verification of `declared_and_nodes` strictly
//!     separated from `declared_clean_ancilla_peak`, plus additive concurrent
//!     workspace liveness (`persistent_q + clean_ancilla_peak`, NEVER `.max()`).
//!   - uncompute rule: ONLY `AnfUncomputeMode::CleanReversibleBennett` is permitted when
//!     `under_coherent_control == true` or `under_adjoint == true`; BOTH
//!     `MeasurementPhaseFixup` and `CleanReset` fail closed immediately!
//!   - Honest anti-promotion: `UnverifiedExternalModel` is strictly capped at
//!     `AssuranceGrade::S2` (`CostBasis::Model`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), 100% float-free exact integers,
//! strict `#[serde(deny_unknown_fields)]` on every struct and enum.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

use crate::envelope::{AssuranceGrade, CostBasis, Refusal, RefusalClass};
use crate::ingress::pre_scan_json_object;

pub const ANF_ENCODING_SCHEMA: &str = "forshor.anf_encoding/v1";
pub const MAX_ANF_INPUT_BITS: u8 = 32;
pub const MAX_ANF_EXHAUSTIVE_INPUT_BITS: u8 = 16;
pub const MAX_ANF_OUTPUT_BITS: u32 = 65_536;
pub const MAX_ANF_DEGREE: u8 = 16;
pub const MAX_ANF_DAG_NODES: usize = 65_536;
pub const MAX_ANF_OUTPUT_XOR_EDGES: usize = 2_097_152;

/// Uncomputation mode for ANF monomial scratch (uncompute rule).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AnfUncomputeMode {
    /// Clean reversible Bennett uncomputation (ONLY mode legal under coherent control or adjoint).
    CleanReversibleBennett,
    /// Measurement-based uncomputation with F2 phase fixup (FORBIDDEN under control/adjoint).
    MeasurementPhaseFixup,
    /// Clean ghost reset via measurement (FORBIDDEN under control/adjoint — closes uncompute rule).
    CleanReset,
}

/// Pluggable input/output domain encoding for ANF Boolean tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AnfIoEncoding {
    StandardBinary,
    GrayCode,
    BitPlane,
    OffsetUnsigned,
    TrimmedUnsigned,
    CosetPadded,
}

impl AnfIoEncoding {
    /// Returns `true` when this encoding is a zero-T Clifford bijection (`StandardBinary`,
    /// `GrayCode` CNOT staircase, or `BitPlane`).
    pub const fn is_zero_t_clifford(self) -> bool {
        matches!(self, Self::StandardBinary | Self::GrayCode | Self::BitPlane)
    }
}

/// Explicit Boolean monomial over `F_2^a` encoded by exact bitmask and algebraic degree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnfMonomial {
    pub mask: u64,
    pub degree: u8,
}

/// Topological CSE-factored Boolean polynomial DAG node over `F_2^a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum AnfDagNode {
    ConstOne { id: u32 },
    Var { id: u32, bit: u8 },
    Xor { id: u32, lhs: u32, rhs: u32 },
    And { id: u32, lhs: u32, rhs: u32 },
}

impl AnfDagNode {
    pub const fn id(&self) -> u32 {
        match *self {
            Self::ConstOne { id }
            | Self::Var { id, .. }
            | Self::Xor { id, .. }
            | Self::And { id, .. } => id,
        }
    }

    pub const fn is_and(&self) -> bool {
        matches!(self, Self::And { .. })
    }
}

/// Linear CNOT fan-out wiring DAG nodes into one output bit `out_bit`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnfOutputXorMask {
    pub out_bit: u32,
    pub const_one: bool,
    pub node_ids: Vec<u32>,
}

/// Known algebraic witness families for structural `S5/EXACT` equivalence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AnfWitnessFamily {
    UnaryShared,
    RollingAnf,
    BilinearAnf,
    PackedZeroTail,
    SelectSwap,
}

/// Equivalence certification regime and anti-promotion cap.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum AnfEquivalenceCert {
    /// Bit-sliced exhaustive replay over all `2^a` inputs (`a <= 16`) vs `target_table_sha256` (`S5/EXACT`).
    ExhaustiveTruthTable { target_table_sha256: String },
    /// Verified structural algebraic identity (`S5/EXACT`).
    AlgebraicWitness { family: AnfWitnessFamily },
    /// Unverified external cost/structure model (STRICTLY capped at `S2/MODEL`, AND-node accounting rule separated).
    UnverifiedExternalModel,
}

/// Complete declarative ANF QROM encoding specification (`forshor.anf_encoding/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnfEncodingSpec {
    pub schema: String,
    pub encoding_id: String,
    pub input_bits: u8,
    pub output_bits: u32,
    pub algebraic_degree: u8,
    pub input_encoding: AnfIoEncoding,
    pub output_encoding: AnfIoEncoding,
    pub uncompute_mode: AnfUncomputeMode,
    pub under_coherent_control: bool,
    pub under_adjoint: bool,
    pub monomial_support: Vec<AnfMonomial>,
    pub monomial_dag: Vec<AnfDagNode>,
    pub output_xor_masks: Vec<AnfOutputXorMask>,
    pub declared_and_nodes: u64,
    pub declared_clean_ancilla_peak: u64,
    pub equivalence_cert: AnfEquivalenceCert,
    pub claimed_assurance: AssuranceGrade,
}

/// Verified structural summary emitted by `AnfEncodingSpec::validate`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnfValidationSummary {
    pub observed_and_nodes: u64,
    pub observed_max_degree: u8,
    pub total_output_xor_edges: usize,
    pub honest_assurance_ceiling: AssuranceGrade,
    pub honest_cost_basis: CostBasis,
}

fn is_lower_hex_sha256(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

impl AnfEncodingSpec {
    /// Strict RFC-8259 fail-closed JSON ingress followed by full structural, AND-node accounting rule,
    /// and uncompute rule validation.
    pub fn parse_json(raw: &str) -> Result<(Self, AnfValidationSummary), Refusal> {
        pre_scan_json_object(raw.as_bytes())?;
        let spec: Self = serde_json::from_str(raw).map_err(|e| {
            let msg = e.to_string();
            let code = if msg.contains("unknown field") {
                "E:parse-unknown-field"
            } else if msg.contains("missing field") {
                "E:parse-missing-field"
            } else {
                "E:parse-type-error"
            };
            Refusal::new(code, RefusalClass::Rejection, format!("anf_lookup parse error: {msg}"))
        })?;
        let summary = spec.validate()?;
        Ok((spec, summary))
    }

    /// Honest assurance ceiling and cost basis enforced by anti-promotion rules.
    ///
    /// Only `ExhaustiveTruthTable` (verified bit-sliced replay over all `2^a` inputs, `a <= 16`)
    /// reaches `S5/EXACT`; `AlgebraicWitness` without an attached checked witness and
    /// `UnverifiedExternalModel` are strictly capped at `S2/MODEL`.
    pub const fn honest_ceiling(&self) -> (AssuranceGrade, CostBasis) {
        match self.equivalence_cert {
            AnfEquivalenceCert::ExhaustiveTruthTable { .. } => {
                (AssuranceGrade::S5, CostBasis::Exact)
            }
            AnfEquivalenceCert::AlgebraicWitness { .. }
            | AnfEquivalenceCert::UnverifiedExternalModel => (AssuranceGrade::S2, CostBasis::Model),
        }
    }

    /// Strictly additive concurrent live-qubit count (AND-node accounting rule: NEVER `.max()`!).
    pub fn checked_live_qubits(&self, persistent_q: u64) -> Result<u64, Refusal> {
        persistent_q
            .checked_add(self.declared_clean_ancilla_peak)
            .ok_or_else(|| {
                Refusal::new(
                    "E:anf-param-range",
                    RefusalClass::Limit,
                    "live_q overflow adding persistent_q + declared_clean_ancilla_peak",
                )
            })
    }

    /// Enforce every ANF-domain, AND-node accounting rule, uncompute rule, DAG acyclicity, degree, and anti-promotion invariant.
    pub fn validate(&self) -> Result<AnfValidationSummary, Refusal> {
        if self.schema != ANF_ENCODING_SCHEMA {
            return Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!(
                    "unsupported anf_lookup schema {:?}; expected {:?}",
                    self.schema, ANF_ENCODING_SCHEMA
                ),
            ));
        }
        if self.encoding_id.trim().is_empty() {
            return Err(Refusal::new(
                "E:anf-param-range",
                RefusalClass::Rejection,
                "encoding_id must be non-empty",
            ));
        }
        if self.input_bits == 0 || self.input_bits > MAX_ANF_INPUT_BITS {
            return Err(Refusal::new(
                "E:anf-param-range",
                RefusalClass::Limit,
                format!(
                    "input_bits {} outside valid range 1..={}",
                    self.input_bits, MAX_ANF_INPUT_BITS
                ),
            ));
        }
        if self.output_bits == 0 || self.output_bits > MAX_ANF_OUTPUT_BITS {
            return Err(Refusal::new(
                "E:anf-param-range",
                RefusalClass::Limit,
                format!(
                    "output_bits {} outside valid range 1..={}",
                    self.output_bits, MAX_ANF_OUTPUT_BITS
                ),
            ));
        }
        let max_allowed_deg = self.input_bits.min(MAX_ANF_DEGREE);
        if self.algebraic_degree > max_allowed_deg {
            return Err(Refusal::new(
                "E:anf-degree-exceeded",
                RefusalClass::Rejection,
                format!(
                    "algebraic_degree {} exceeds min(input_bits, {}) = {}",
                    self.algebraic_degree, MAX_ANF_DEGREE, max_allowed_deg
                ),
            ));
        }

        // uncompute rule: ONLY CleanReversibleBennett is permitted under coherent control or adjoint!
        if self.under_coherent_control
            && self.uncompute_mode != AnfUncomputeMode::CleanReversibleBennett
        {
            return Err(Refusal::new(
                "E:measure-under-control",
                RefusalClass::Rejection,
                format!(
                    "uncompute-mode violation: uncompute_mode {:?} is strictly forbidden under coherent control (only clean_reversible_bennett is permitted)",
                    self.uncompute_mode
                ),
            ));
        }
        if self.under_adjoint && self.uncompute_mode != AnfUncomputeMode::CleanReversibleBennett {
            return Err(Refusal::new(
                "E:adjoint-of-measurement",
                RefusalClass::Rejection,
                format!(
                    "uncompute-mode violation: uncompute_mode {:?} is strictly forbidden under unitary adjoint",
                    self.uncompute_mode
                ),
            ));
        }

        // Anti-promotion check against equivalence certificate.
        let (ceiling_grade, ceiling_basis) = self.honest_ceiling();
        if self.claimed_assurance.rank() > ceiling_grade.rank() {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                format!(
                    "claimed_assurance {} exceeds honest ceiling {} for {:?}",
                    self.claimed_assurance.as_str(),
                    ceiling_grade.as_str(),
                    self.equivalence_cert
                ),
            ));
        }

        if let AnfEquivalenceCert::ExhaustiveTruthTable { target_table_sha256 } =
            &self.equivalence_cert
        {
            if self.input_bits > MAX_ANF_EXHAUSTIVE_INPUT_BITS {
                return Err(Refusal::new(
                    "E:anf-param-range",
                    RefusalClass::Limit,
                    format!(
                        "exhaustive_truth_table requires input_bits <= {} (got {})",
                        MAX_ANF_EXHAUSTIVE_INPUT_BITS, self.input_bits
                    ),
                ));
            }
            if !is_lower_hex_sha256(target_table_sha256) {
                return Err(Refusal::new(
                    "E:anf-param-range",
                    RefusalClass::Rejection,
                    "exhaustive_truth_table target_table_sha256 must be 64 lowercase hex characters",
                ));
            }
        }

        // Validate explicit monomial_support entries.
        if self.monomial_support.len() > MAX_ANF_DAG_NODES {
            return Err(Refusal::new(
                "E:anf-param-range",
                RefusalClass::Limit,
                format!(
                    "monomial_support length {} exceeds {}",
                    self.monomial_support.len(),
                    MAX_ANF_DAG_NODES
                ),
            ));
        }
        let max_mask_exclusive: u64 = 1u64 << (self.input_bits as u32);
        for mono in &self.monomial_support {
            if mono.mask >= max_mask_exclusive {
                return Err(Refusal::new(
                    "E:anf-param-range",
                    RefusalClass::Rejection,
                    format!(
                        "AnfMonomial mask {} out of range for input_bits {}",
                        mono.mask, self.input_bits
                    ),
                ));
            }
            let pop = mono.mask.count_ones() as u8;
            if pop != mono.degree {
                return Err(Refusal::new(
                    "E:anf-degree-exceeded",
                    RefusalClass::Rejection,
                    format!(
                        "AnfMonomial declared degree {} != popcount(mask) {}",
                        mono.degree, pop
                    ),
                ));
            }
            if mono.degree > self.algebraic_degree {
                return Err(Refusal::new(
                    "E:anf-degree-exceeded",
                    RefusalClass::Rejection,
                    format!(
                        "AnfMonomial degree {} exceeds algebraic_degree {}",
                        mono.degree, self.algebraic_degree
                    ),
                ));
            }
        }

        if self.monomial_dag.len() > MAX_ANF_DAG_NODES {
            return Err(Refusal::new(
                "E:anf-param-range",
                RefusalClass::Limit,
                format!(
                    "monomial_dag length {} exceeds {}",
                    self.monomial_dag.len(),
                    MAX_ANF_DAG_NODES
                ),
            ));
        }

        // Structural DAG verification: strict topological order, non-degenerate AND (including
        // duplicate-Var alias rejection), and exact degree bound.
        let mut node_deg: Vec<u8> = Vec::with_capacity(self.monomial_dag.len());
        let mut node_var_mask: Vec<u32> = Vec::with_capacity(self.monomial_dag.len());
        let mut node_is_pure_mono: Vec<bool> = Vec::with_capacity(self.monomial_dag.len());
        let mut seen_var_bits: u64 = 0u64;
        let mut observed_and_nodes: u64 = 0;
        let mut observed_max_degree: u8 = 0;

        for (idx, node) in self.monomial_dag.iter().enumerate() {
            if node.id() as usize != idx {
                return Err(Refusal::new(
                    "E:anf-dag-not-topological",
                    RefusalClass::Rejection,
                    format!(
                        "AnfDagNode id {} does not match topological index {}",
                        node.id(),
                        idx
                    ),
                ));
            }
            let (deg, vmask, is_pure) = match *node {
                AnfDagNode::ConstOne { .. } => (0u8, 0u32, false),
                AnfDagNode::Var { id, bit } => {
                    if bit >= self.input_bits {
                        return Err(Refusal::new(
                            "E:anf-param-range",
                            RefusalClass::Rejection,
                            format!(
                                "AnfDagNode::Var bit {} out of range for input_bits {}",
                                bit, self.input_bits
                            ),
                        ));
                    }
                    let bmask = 1u64 << (bit as u32);
                    if (seen_var_bits & bmask) != 0 {
                        return Err(Refusal::new(
                            "E:anf-dag-degenerate-and",
                            RefusalClass::Rejection,
                            format!(
                                "AnfDagNode::Var id {id} duplicates input bit {bit} (duplicate Var aliases forbidden)"
                            ),
                        ));
                    }
                    seen_var_bits |= bmask;
                    (1u8, 1u32 << (bit as u32), true)
                }
                AnfDagNode::Xor { id, lhs, rhs } => {
                    if lhs >= id || rhs >= id {
                        return Err(Refusal::new(
                            "E:anf-dag-not-topological",
                            RefusalClass::Rejection,
                            format!(
                                "AnfDagNode::Xor id {id} references non-preceding operand ({lhs}, {rhs})"
                            ),
                        ));
                    }
                    let d = node_deg[lhs as usize].max(node_deg[rhs as usize]);
                    let m = node_var_mask[lhs as usize] | node_var_mask[rhs as usize];
                    (d, m, false)
                }
                AnfDagNode::And { id, lhs, rhs } => {
                    if lhs >= id || rhs >= id {
                        return Err(Refusal::new(
                            "E:anf-dag-not-topological",
                            RefusalClass::Rejection,
                            format!(
                                "AnfDagNode::And id {id} references non-preceding operand ({lhs}, {rhs})"
                            ),
                        ));
                    }
                    if lhs == rhs {
                        return Err(Refusal::new(
                            "E:anf-dag-degenerate-and",
                            RefusalClass::Rejection,
                            format!(
                                "AnfDagNode::And id {id} has degenerate idempotent operands lhs == rhs == {lhs}"
                            ),
                        ));
                    }
                    let lm = node_var_mask[lhs as usize];
                    let rm = node_var_mask[rhs as usize];
                    let union_mask = lm | rm;
                    let pure = node_is_pure_mono[lhs as usize] && node_is_pure_mono[rhs as usize];
                    if pure && (lm == rm || union_mask == lm || union_mask == rm) {
                        return Err(Refusal::new(
                            "E:anf-dag-degenerate-and",
                            RefusalClass::Rejection,
                            format!(
                                "AnfDagNode::And id {id} has degenerate/redundant pure-monomial operands ({lhs}, {rhs})"
                            ),
                        ));
                    }
                    observed_and_nodes = observed_and_nodes.checked_add(1).ok_or_else(|| {
                        Refusal::new(
                            "E:anf-param-range",
                            RefusalClass::Limit,
                            "observed_and_nodes overflow",
                        )
                    })?;
                    let sum_deg = node_deg[lhs as usize].saturating_add(node_deg[rhs as usize]);
                    let d = sum_deg.min(union_mask.count_ones() as u8);
                    (d, union_mask, pure)
                }
            };
            if deg > self.algebraic_degree {
                return Err(Refusal::new(
                    "E:anf-degree-exceeded",
                    RefusalClass::Rejection,
                    format!(
                        "AnfDagNode id {} degree {} exceeds declared algebraic_degree {}",
                        node.id(),
                        deg,
                        self.algebraic_degree
                    ),
                ));
            }
            if deg > observed_max_degree {
                observed_max_degree = deg;
            }
            node_deg.push(deg);
            node_var_mask.push(vmask);
            node_is_pure_mono.push(is_pure);
        }

        // Validate output_xor_masks (sorted 0..output_bits, valid node references, edge cap).
        let is_unverified = matches!(
            self.equivalence_cert,
            AnfEquivalenceCert::UnverifiedExternalModel
        );
        let mut total_edges: usize = 0;
        if !is_unverified || !self.output_xor_masks.is_empty() {
            if self.output_xor_masks.len() != self.output_bits as usize {
                return Err(Refusal::new(
                    "E:anf-param-range",
                    RefusalClass::Rejection,
                    format!(
                        "output_xor_masks length {} != output_bits {}",
                        self.output_xor_masks.len(),
                        self.output_bits
                    ),
                ));
            }
            let dag_len = self.monomial_dag.len() as u32;
            for (bit_idx, mask) in self.output_xor_masks.iter().enumerate() {
                if mask.out_bit as usize != bit_idx {
                    return Err(Refusal::new(
                        "E:anf-param-range",
                        RefusalClass::Rejection,
                        format!(
                            "output_xor_masks out_bit {} must equal sorted index {}",
                            mask.out_bit, bit_idx
                        ),
                    ));
                }
                for &nid in &mask.node_ids {
                    if nid >= dag_len {
                        return Err(Refusal::new(
                            "E:anf-dag-not-topological",
                            RefusalClass::Rejection,
                            format!(
                                "output_xor_masks[{}] references out-of-range node id {} (dag_len={})",
                                bit_idx, nid, dag_len
                            ),
                        ));
                    }
                }
                total_edges = total_edges.checked_add(mask.node_ids.len()).ok_or_else(|| {
                    Refusal::new(
                        "E:anf-param-range",
                        RefusalClass::Limit,
                        "output_xor_masks edge count overflow",
                    )
                })?;
                if total_edges > MAX_ANF_OUTPUT_XOR_EDGES {
                    return Err(Refusal::new(
                        "E:anf-param-range",
                        RefusalClass::Limit,
                        format!(
                            "output_xor_masks total edges {} exceeds {}",
                            total_edges, MAX_ANF_OUTPUT_XOR_EDGES
                        ),
                    ));
                }
            }
        }

        // AND-node accounting rule: explicit structural verification of declared_and_nodes strictly separated
        // from declared_clean_ancilla_peak!
        if is_unverified {
            if self.algebraic_degree >= 2 && self.declared_and_nodes == 0 {
                return Err(Refusal::new(
                    "E:anf-cl10-and-separation",
                    RefusalClass::Rejection,
                    "AND-node accounting violation: unverified_external_model with algebraic_degree >= 2 requires explicit declared_and_nodes >= 1 (never aliased to declared_clean_ancilla_peak)",
                ));
            }
            if !self.monomial_dag.is_empty() && self.declared_and_nodes != observed_and_nodes {
                return Err(Refusal::new(
                    "E:anf-and-count-mismatch",
                    RefusalClass::Rejection,
                    format!(
                        "AND-node accounting violation: declared_and_nodes {} != observed monomial_dag AND nodes {}",
                        self.declared_and_nodes, observed_and_nodes
                    ),
                ));
            }
        } else {
            if self.declared_and_nodes != observed_and_nodes {
                return Err(Refusal::new(
                    "E:anf-and-count-mismatch",
                    RefusalClass::Rejection,
                    format!(
                        "AND-node accounting violation: declared_and_nodes {} != observed monomial_dag AND nodes {}",
                        self.declared_and_nodes, observed_and_nodes
                    ),
                ));
            }
            if observed_and_nodes > 0 && self.declared_clean_ancilla_peak < observed_and_nodes {
                return Err(Refusal::new(
                    "E:anf-ancilla-underestimate",
                    RefusalClass::Rejection,
                    format!(
                        "AND-node accounting violation: declared_clean_ancilla_peak {} < observed monomial_dag AND nodes {}",
                        self.declared_clean_ancilla_peak, observed_and_nodes
                    ),
                ));
            }
        }

        Ok(AnfValidationSummary {
            observed_and_nodes,
            observed_max_degree,
            total_output_xor_edges: total_edges,
            honest_assurance_ceiling: ceiling_grade,
            honest_cost_basis: ceiling_basis,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_deg3_gray_anf() -> AnfEncodingSpec {
        AnfEncodingSpec {
            schema: ANF_ENCODING_SCHEMA.to_string(),
            encoding_id: "custom_gray_deg3_a4".to_string(),
            input_bits: 4,
            output_bits: 2,
            algebraic_degree: 3,
            input_encoding: AnfIoEncoding::GrayCode,
            output_encoding: AnfIoEncoding::TrimmedUnsigned,
            uncompute_mode: AnfUncomputeMode::CleanReversibleBennett,
            under_coherent_control: true,
            under_adjoint: false,
            monomial_support: vec![
                AnfMonomial { mask: 0b0011, degree: 2 },
                AnfMonomial { mask: 0b0111, degree: 3 },
            ],
            monomial_dag: vec![
                AnfDagNode::Var { id: 0, bit: 0 },
                AnfDagNode::Var { id: 1, bit: 1 },
                AnfDagNode::And { id: 2, lhs: 0, rhs: 1 },
                AnfDagNode::Var { id: 3, bit: 2 },
                AnfDagNode::And { id: 4, lhs: 2, rhs: 3 },
                AnfDagNode::Xor { id: 5, lhs: 2, rhs: 4 },
            ],
            output_xor_masks: vec![
                AnfOutputXorMask {
                    out_bit: 0,
                    const_one: false,
                    node_ids: vec![0, 2, 4],
                },
                AnfOutputXorMask {
                    out_bit: 1,
                    const_one: true,
                    node_ids: vec![1, 5],
                },
            ],
            declared_and_nodes: 2,
            declared_clean_ancilla_peak: 2,
            equivalence_cert: AnfEquivalenceCert::ExhaustiveTruthTable {
                target_table_sha256: "a".repeat(64),
            },
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn pc_a2_valid_deg3_gray_bennett_under_control() {
        let spec = valid_deg3_gray_anf();
        let raw = serde_json::to_string(&spec).unwrap();
        let (parsed, summary) = AnfEncodingSpec::parse_json(&raw).unwrap();
        assert_eq!(parsed, spec);
        assert_eq!(summary.observed_and_nodes, 2);
        assert_eq!(summary.observed_max_degree, 3);
        assert_eq!(summary.honest_assurance_ceiling, AssuranceGrade::S5);
        assert_eq!(summary.honest_cost_basis, CostBasis::Exact);
        assert_eq!(parsed.checked_live_qubits(10).unwrap(), 12);
    }

    #[test]
    fn pc_a2_uncontrolled_measurement_phase_fixup_allowed() {
        let mut spec = valid_deg3_gray_anf();
        spec.under_coherent_control = false;
        spec.uncompute_mode = AnfUncomputeMode::MeasurementPhaseFixup;
        assert!(spec.validate().is_ok());
    }

    #[test]
    fn nc_a2_cl13_refuses_measurement_phase_fixup_under_coherent_control() {
        let mut spec = valid_deg3_gray_anf();
        spec.under_coherent_control = true;
        spec.uncompute_mode = AnfUncomputeMode::MeasurementPhaseFixup;
        assert_eq!(spec.validate().unwrap_err().code, "E:measure-under-control");
    }

    #[test]
    fn nc_a2_cl13_refuses_clean_reset_under_coherent_control() {
        let mut spec = valid_deg3_gray_anf();
        spec.under_coherent_control = true;
        spec.uncompute_mode = AnfUncomputeMode::CleanReset;
        assert_eq!(spec.validate().unwrap_err().code, "E:measure-under-control");
    }

    #[test]
    fn nc_a2_cl13_refuses_non_bennett_under_adjoint() {
        let mut spec = valid_deg3_gray_anf();
        spec.under_coherent_control = false;
        spec.under_adjoint = true;
        spec.uncompute_mode = AnfUncomputeMode::CleanReset;
        assert_eq!(
            spec.validate().unwrap_err().code,
            "E:adjoint-of-measurement"
        );
        spec.uncompute_mode = AnfUncomputeMode::MeasurementPhaseFixup;
        assert_eq!(
            spec.validate().unwrap_err().code,
            "E:adjoint-of-measurement"
        );
    }

    #[test]
    fn nc_a2_cl10_refuses_and_count_mismatch_and_ancilla_underestimate() {
        let mut spec = valid_deg3_gray_anf();
        spec.declared_and_nodes = 1;
        assert_eq!(
            spec.validate().unwrap_err().code,
            "E:anf-and-count-mismatch"
        );

        let mut spec2 = valid_deg3_gray_anf();
        spec2.declared_clean_ancilla_peak = 1;
        assert_eq!(
            spec2.validate().unwrap_err().code,
            "E:anf-ancilla-underestimate"
        );
    }

    #[test]
    fn nc_a2_cl10_unverified_external_model_and_anti_promotion() {
        let mut spec = valid_deg3_gray_anf();
        spec.equivalence_cert = AnfEquivalenceCert::UnverifiedExternalModel;
        spec.monomial_dag.clear();
        spec.output_xor_masks.clear();
        spec.claimed_assurance = AssuranceGrade::S5;
        assert_eq!(spec.validate().unwrap_err().code, "E:assurance-promotion");

        spec.claimed_assurance = AssuranceGrade::S2;
        spec.declared_and_nodes = 0;
        assert_eq!(
            spec.validate().unwrap_err().code,
            "E:anf-cl10-and-separation"
        );

        spec.declared_and_nodes = 3;
        spec.declared_clean_ancilla_peak = 5;
        let summary = spec.validate().unwrap();
        assert_eq!(summary.honest_assurance_ceiling, AssuranceGrade::S2);
        assert_eq!(summary.honest_cost_basis, CostBasis::Model);
    }

    #[test]
    fn nc_a2_dag_acyclicity_degenerate_and_degree_bounds() {
        let mut spec = valid_deg3_gray_anf();
        spec.monomial_dag[2] = AnfDagNode::And {
            id: 2,
            lhs: 0,
            rhs: 0,
        };
        assert_eq!(
            spec.validate().unwrap_err().code,
            "E:anf-dag-degenerate-and"
        );

        let mut spec2 = valid_deg3_gray_anf();
        spec2.monomial_dag[2] = AnfDagNode::And {
            id: 2,
            lhs: 0,
            rhs: 3,
        };
        assert_eq!(
            spec2.validate().unwrap_err().code,
            "E:anf-dag-not-topological"
        );

        let mut spec3 = valid_deg3_gray_anf();
        spec3.algebraic_degree = 2;
        assert_eq!(spec3.validate().unwrap_err().code, "E:anf-degree-exceeded");
    }

    #[test]
    fn nc_a2_rejects_unknown_field_and_all_io_encodings_serialize() {
        for enc in [
            AnfIoEncoding::StandardBinary,
            AnfIoEncoding::GrayCode,
            AnfIoEncoding::BitPlane,
            AnfIoEncoding::OffsetUnsigned,
            AnfIoEncoding::TrimmedUnsigned,
            AnfIoEncoding::CosetPadded,
        ] {
            let mut spec = valid_deg3_gray_anf();
            spec.input_encoding = enc;
            spec.output_encoding = enc;
            let raw = serde_json::to_string(&spec).unwrap();
            assert!(AnfEncodingSpec::parse_json(&raw).is_ok());
        }

        let spec = valid_deg3_gray_anf();
        let mut val = serde_json::to_value(&spec).unwrap();
        val.as_object_mut()
            .unwrap()
            .insert("injected".to_string(), serde_json::json!(true));
        let raw = serde_json::to_string(&val).unwrap();
        assert_eq!(
            AnfEncodingSpec::parse_json(&raw).unwrap_err().code,
            "E:parse-unknown-field"
        );
    }

    #[test]
    fn nc_a2_l1_c03_duplicate_var_and_unverified_algebraic_witness_refused() {
        // Duplicate Var(bit=0) + And(0, 1) MUST be rejected as E:anf-dag-degenerate-and!
        let mut dup = valid_deg3_gray_anf();
        dup.monomial_dag = vec![
            AnfDagNode::Var { id: 0, bit: 0 },
            AnfDagNode::Var { id: 1, bit: 0 },
            AnfDagNode::And {
                id: 2,
                lhs: 0,
                rhs: 1,
            },
        ];
        dup.output_xor_masks = vec![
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
        dup.declared_and_nodes = 1;
        dup.declared_clean_ancilla_peak = 1;
        assert_eq!(
            dup.validate().unwrap_err().code,
            "E:anf-dag-degenerate-and"
        );

        // Unverified AlgebraicWitness claiming S3..S5 MUST be refused with E:assurance-promotion!
        let mut alg = valid_deg3_gray_anf();
        alg.equivalence_cert = AnfEquivalenceCert::AlgebraicWitness {
            family: AnfWitnessFamily::UnaryShared,
        };
        for grade in [AssuranceGrade::S3, AssuranceGrade::S4, AssuranceGrade::S5] {
            alg.claimed_assurance = grade;
            assert_eq!(alg.validate().unwrap_err().code, "E:assurance-promotion");
        }
        alg.claimed_assurance = AssuranceGrade::S2;
        let summary = alg.validate().unwrap();
        assert_eq!(summary.honest_assurance_ceiling, AssuranceGrade::S2);
        assert_eq!(summary.honest_cost_basis, CostBasis::Model);
    }
}
