//! Layer-2 provider: the N-independent ANF monomial lookup option.
//!
//! An ANF lookup evaluates a table as a Boolean polynomial: a DAG of AND nodes over the
//! address bits, XORed into the output lanes. The AND nodes are the monomial basis of the
//! family, so the AND count — and therefore the price — is fixed by the window geometry
//! alone. Which coefficients are set depends on the table, but that only moves Clifford
//! XORs, never ANDs. This is exactly the property the order-finding boards need, and the
//! reason only the N-independent families are priced here:
//!
//!   - `rolling_anf` at FULL degree: every monomial of degree `2..=a` over the `a`
//!     address bits, `2^a - a - 1` AND nodes;
//!   - `bilinear_anf` at FULL cross: the whole monomial basis of each half (`n1` and
//!     `a - n1` bits) and every one of the `(2^n1 - 1)(2^n2 - 1)` cross terms, which is
//!     the same `2^a - a - 1` AND nodes in a different build order;
//!   - `packed_zero_tail` at full degree over the `a - skip_prefix_bits` significant bits
//!     (the prefix is zero at this site by construction, not by the table's contents).
//!
//! A DAG that is narrower than the full basis of its family — `rolling_anf` truncated at
//! degree `d < a`, or `bilinear_anf` with fewer cross terms than the split has — computes
//! the window table only if the table happens to have no monomial outside that span, and
//! whether it does follows from `g^x mod N`. Such a parameter set is therefore priced for
//! one modulus and not another, and it is refused with `anf_n_dependent`, exactly like a
//! family whose cost follows the table contents (an exhaustive truth table against a
//! participant-supplied digest, or counts asserted by an external model).
//!
//! This provider BUILDS the DAG, has the Layer-1 Verus kernel `forshor-kernel-anf-window`
//! check it and count it, and cross-checks the count against the published closed form of
//! the family in `rns_arith_s5_core` wherever one exists — one pricer per concept. The
//! price covers the compute and the clean reversible (Bennett) uncompute, the only form
//! admissible under coherent control; an adapter that chooses the measured uncompute
//! re-prices from the `m_and` this cert reports.
//!
//! Hard invariants: `#![forbid(unsafe_code)]`, zero `f32`/`f64`, zero sibling-provider
//! dependencies, `checked_*` arithmetic only (an overflow is `cost_overflow`, never a
//! clamp), strict math-first order-finding framing. Coherent control is DERIVED from the
//! readout, never declared.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use forshor_components::{
    table_digest_well_formed, QromLookupProvider, QromLookupRequest, QromLookupVariant, TableFamily,
    ANF_N_DEPENDENT_CODE, ANF_N_DEPENDENT_MESSAGE, N_INDEPENDENT_FAMILY_FIX,
    SUBROUTINE_CERT_SCHEMA, TABLE_DIGEST_CODE, TABLE_DIGEST_FIX, TABLE_DIGEST_MESSAGE,
};
use forshor_kernel_anf_window::{
    anf_assurance_ceiling_ok, anf_monomial_dag_check, anf_window_cost_and_liveness_checked,
    ANF_CERT_ALGEBRAIC_WITNESS, ANF_UNCOMPUTE_CLEAN_BENNETT, ANF_WITNESS_BILINEAR_ANF,
    ANF_WITNESS_PACKED_ZERO_TAIL, ANF_WITNESS_ROLLING_ANF, COERCE_TIER_ZERO_FREE, MAX_ANF_DEGREE,
    MAX_ANF_INPUT_BITS, MAX_MONOMIAL_NODES,
};
use forshor_schema::{
    AncillaDiscipline, AssuranceCert, AssuranceGrade, ContextAlgebra, CostAlgebra, CostBasis,
    ErrorChannel, MetricBasis, MetricBasisVec, PhaseVerifierKind, Refusal, RefusalClass,
    RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy, WirePolarity,
};
use rns_arith_s5_core::{bilinear_anf_lookup_ands, rolling_anf_lookup_ands};
use sha2::{Digest, Sha256};

pub const LOOKUP_ANF_PROVIDER_ID: &str = "forshor/provider-lookup-anf@1.1.1";
pub const LOOKUP_ANF_IMPL_REV: &str = "verus_anf_window_v1";

/// The option id this provider serves on the full board.
pub const LOOKUP_ANF_OPTION_ID: &str = "full.modexp.windowed.lookup.anf";

/// The widest address this option admits, in bits (the window ceiling).
pub const MAX_TABLE_IN_BITS: u64 = MAX_ANF_INPUT_BITS;

/// The assurance this option can reach today: the shipped kernel is Verus-verified, and
/// the lowering lemma that would lift it further is not recorded on its rules row yet.
pub const LOOKUP_ANF_CEILING: AssuranceGrade = AssuranceGrade::S3;

/// One refusal this crate can emit, for the rules table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefusalRow {
    pub code: &'static str,
    pub class: &'static str,
    pub message: &'static str,
    pub fix: &'static str,
}

/// The fix text that names the families whose price does not depend on the modulus, owned
/// by the components layer so that every provider refuses this with one wording.
pub const N_INDEPENDENT_FIX: &str = N_INDEPENDENT_FAMILY_FIX;

/// Every refusal this provider emits, with the class and the fix the rules table shows.
pub const REFUSAL_ROWS: &[RefusalRow] = &[
    RefusalRow {
        code: "lookup_variant_unsupported",
        class: "rule",
        message: "this provider serves the ANF monomial lookup option only",
        fix: "send variant anf_monomial with its degree",
    },
    RefusalRow {
        code: "coherent_control_declared",
        class: "rule",
        message: "coherent control is derived from the readout, never declared",
        fix: "drop require_coherent_control and send the readout the lookup runs under",
    },
    RefusalRow {
        code: ANF_N_DEPENDENT_CODE,
        class: "rule",
        message: ANF_N_DEPENDENT_MESSAGE,
        fix: N_INDEPENDENT_FIX,
    },
    RefusalRow {
        code: "anf_family_not_monomial",
        class: "rule",
        message: "this family is not evaluated as a monomial DAG",
        fix: "send family rolling_anf, bilinear_anf or packed_zero_tail with the ANF option, or price unary_shared and select_swap on their own lookup option",
    },
    RefusalRow {
        code: "anf_full_basis_limit",
        class: "limit",
        message: "the full monomial basis of this family needs a degree above this option's degree ceiling",
        fix: "split the window so the ANF address is at most 16 bits, or use another lookup option",
    },
    RefusalRow {
        code: "anf_assurance_promotion",
        class: "rule",
        message: "the claimed assurance is above this option's ceiling",
        fix: "claim at most S3 for this option; the grade is never clamped down for you",
    },
    RefusalRow {
        code: "anf_degree_out_of_range",
        class: "rule",
        message: "the declared degree does not bound the monomials of this family",
        fix: "declare a degree of at least 2, at most 16, and at least the degree the family needs",
    },
    RefusalRow {
        code: TABLE_DIGEST_CODE,
        class: "rule",
        message: TABLE_DIGEST_MESSAGE,
        fix: TABLE_DIGEST_FIX,
    },
    RefusalRow {
        code: "anf_shape_invalid",
        class: "rule",
        message: "the table shape does not describe this family",
        fix: "send n1 and cross_nnz for bilinear_anf, skip_prefix_bits for packed_zero_tail, and at least one output lane",
    },
    RefusalRow {
        code: "lookup_width_out_of_range",
        class: "limit",
        message: "an ANF lookup address must be 1-27 bits and its output 1-65536 bits",
        fix: "split the window so that the address is at most 27 bits",
    },
    RefusalRow {
        code: "anf_dag_too_large",
        class: "limit",
        message: "the monomial DAG of this family at this width exceeds the node limit",
        fix: "lower the degree, or split the window so that fewer monomials are needed",
    },
    RefusalRow {
        code: "anf_dag_rejected",
        class: "rule",
        message: "the monomial DAG this family builds is not admissible",
        fix: "check the address width, the degree and the shape of the family",
    },
    RefusalRow {
        code: "anf_assurance_promotion",
        class: "rule",
        message: "the claimed assurance is above what this lookup can carry",
        fix: "claim at most the ceiling this option reports",
    },
    RefusalRow {
        code: "cost_overflow",
        class: "limit",
        message: "the lookup cost does not fit the exact cost type",
        fix: "narrow the window or lower the degree",
    },
];

fn row(code: &str) -> &'static RefusalRow {
    REFUSAL_ROWS
        .iter()
        .find(|r| r.code == code)
        .expect("every refusal this crate emits is declared in REFUSAL_ROWS")
}

fn refuse(code: &str, detail: impl AsRef<str>) -> Refusal {
    let r = row(code);
    let class = match r.class {
        "limit" => RefusalClass::Limit,
        _ => RefusalClass::Rejection,
    };
    Refusal::new(
        r.code,
        class,
        format!("{}: {}. Fix: {}", r.message, detail.as_ref(), r.fix),
    )
}

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

/// The monomial DAG of one family, in the exact form the Verus kernel checks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MonomialDag {
    pub node_id: Vec<u64>,
    pub node_lhs: Vec<u64>,
    pub node_rhs: Vec<u64>,
    pub node_input_mask: Vec<u64>,
}

impl MonomialDag {
    fn with_inputs(input_bits: u64) -> Self {
        let mut dag = Self::default();
        for i in 0..input_bits {
            dag.node_id.push(i);
            dag.node_lhs.push(0);
            dag.node_rhs.push(0);
            dag.node_input_mask.push(1u64 << i);
        }
        dag
    }

    /// Append one AND node over two existing wires; returns its wire index.
    fn and(&mut self, lhs: u64, rhs: u64) -> u64 {
        let idx = self.node_id.len() as u64;
        let mask = self.node_input_mask[lhs as usize] | self.node_input_mask[rhs as usize];
        self.node_id.push(idx);
        self.node_lhs.push(lhs);
        self.node_rhs.push(rhs);
        self.node_input_mask.push(mask);
        idx
    }

    pub fn and_nodes(&self, input_bits: u64) -> u64 {
        self.node_id.len() as u64 - input_bits
    }
}

fn too_large(extra: usize) -> Result<(), Refusal> {
    if extra > MAX_MONOMIAL_NODES {
        return Err(refuse(
            "anf_dag_too_large",
            format!("{extra} monomial nodes, the limit is {MAX_MONOMIAL_NODES}"),
        ));
    }
    Ok(())
}

/// Every monomial of degree `2..=degree` over the bits `bits` (given as wire indices),
/// built in increasing degree so that each node ANDs an existing monomial with one
/// further variable.
fn subset_monomials(
    dag: &mut MonomialDag,
    bits: &[u64],
    degree: u64,
    nodes_budget: &mut usize,
) -> Result<Vec<u64>, Refusal> {
    let mut by_mask: BTreeMap<u64, u64> = BTreeMap::new();
    let mut built: Vec<u64> = Vec::new();
    for &b in bits {
        by_mask.insert(dag.node_input_mask[b as usize], b);
    }
    let mut level: Vec<(u64, u64)> = bits
        .iter()
        .map(|&b| (dag.node_input_mask[b as usize], b))
        .collect();
    for _size in 2..=degree {
        let mut next: Vec<(u64, u64)> = Vec::new();
        for (mask, wire) in &level {
            for &b in bits {
                let bit_mask = dag.node_input_mask[b as usize];
                if bit_mask <= *mask || (mask & bit_mask) != 0 {
                    continue; // canonical order: extend only with a higher variable
                }
                let new_mask = mask | bit_mask;
                if by_mask.contains_key(&new_mask) {
                    continue;
                }
                *nodes_budget += 1;
                too_large(*nodes_budget)?;
                let idx = dag.and(*wire, b);
                by_mask.insert(new_mask, idx);
                next.push((new_mask, idx));
                built.push(idx);
            }
        }
        if next.is_empty() {
            break;
        }
        level = next;
    }
    Ok(built)
}

/// What one priced ANF lookup costs, beside its `SubroutineCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnfLookupReport {
    pub cert: SubroutineCert,
    /// Multiplicative complexity of the family's monomial DAG: its AND nodes.
    pub m_and: u64,
    /// AND pairs of the priced circuit: compute and clean reversible uncompute.
    pub and_pairs: u128,
    /// `4 * and_pairs`: the T count of the lookup.
    pub total_t: u128,
    pub live_q: u64,
    /// The closed form this count was cross-checked against, when the family has one.
    pub closed_form_crosscheck: Option<u64>,
    pub verus_guards: Vec<String>,
}

/// The N-independent ANF lookup option, backed live by `forshor-kernel-anf-window`.
#[derive(Clone, Copy, Debug, Default)]
pub struct AnfLookupProvider;

impl AnfLookupProvider {
    pub const fn new() -> Self {
        Self
    }

    /// Build the monomial DAG of the request's family, and the closed form to check it
    /// against when the family has a published one.
    fn build_dag(req: &QromLookupRequest, degree: u64) -> Result<(MonomialDag, Option<u64>), Refusal> {
        let a = req.shape.addr_bits;
        let lanes = req.shape.num_lanes;
        let lane_w = req.shape.lane_width;
        if lanes == 0 || lane_w == 0 {
            return Err(refuse("anf_shape_invalid", "num_lanes and lane_width must be >= 1"));
        }
        let payload = lanes
            .checked_mul(lane_w)
            .ok_or_else(|| refuse("cost_overflow", "payload width"))?;
        let mut dag = MonomialDag::with_inputs(a);
        let mut budget = 0usize;
        let closed: Option<u64>;
        match req.shape.family {
            TableFamily::RollingAnf => {
                // a truncated degree spans only the tables whose high-degree monomials
                // happen to vanish, which follows from the modulus: not priced here
                if degree < a {
                    return Err(refuse(
                        ANF_N_DEPENDENT_CODE,
                        format!("rolling_anf truncated at degree {degree} of {a} address bits"),
                    ));
                }
                let bits: Vec<u64> = (0..a).collect();
                subset_monomials(&mut dag, &bits, degree, &mut budget)?;
                closed = rolling_anf_lookup_ands(a, lanes, payload);
            }
            TableFamily::PackedZeroTail => {
                let p = req.shape.skip_prefix_bits;
                if p >= a {
                    return Err(refuse(
                        "anf_shape_invalid",
                        format!("skip_prefix_bits {p} leaves no significant address bit"),
                    ));
                }
                if degree < a - p {
                    return Err(refuse(
                        ANF_N_DEPENDENT_CODE,
                        format!(
                            "packed_zero_tail truncated at degree {degree} of {} significant bits",
                            a - p
                        ),
                    ));
                }
                let bits: Vec<u64> = (0..(a - p)).collect();
                subset_monomials(&mut dag, &bits, degree, &mut budget)?;
                // the significant bits carry the same full ANF basis, so the published
                // ANF closed form is the one that checks this count
                closed = rolling_anf_lookup_ands(a - p, lanes, payload);
            }
            TableFamily::BilinearAnf => {
                let n1 = req
                    .shape
                    .n1
                    .ok_or_else(|| refuse("anf_shape_invalid", "bilinear_anf needs n1"))?;
                let cross = req
                    .shape
                    .cross_nnz
                    .ok_or_else(|| refuse("anf_shape_invalid", "bilinear_anf needs cross_nnz"))?;
                if n1 == 0 || n1 >= a {
                    return Err(refuse(
                        "anf_shape_invalid",
                        format!("n1 = {n1} must split the {a}-bit address"),
                    ));
                }
                let n2 = a - n1;
                let left_bits: Vec<u64> = (0..n1).collect();
                let right_bits: Vec<u64> = (n1..a).collect();
                let mut left: Vec<u64> = left_bits.clone();
                left.extend(subset_monomials(&mut dag, &left_bits, n1, &mut budget)?);
                let mut right: Vec<u64> = right_bits.clone();
                right.extend(subset_monomials(&mut dag, &right_bits, n2, &mut budget)?);
                // every left wire times every right wire: (2^n1 - 1)(2^n2 - 1) terms, the
                // same basis the full rolling DAG builds in another order
                let max_cross = left.len().checked_mul(right.len()).unwrap_or(usize::MAX);
                if (cross as usize) > max_cross {
                    return Err(refuse(
                        "anf_shape_invalid",
                        format!("cross_nnz {cross} exceeds the {max_cross} cross terms of this split"),
                    ));
                }
                if (cross as usize) < max_cross {
                    // a sparse cross set spans only the tables whose missing cross terms
                    // happen to vanish, which follows from the modulus
                    return Err(refuse(
                        ANF_N_DEPENDENT_CODE,
                        format!(
                            "bilinear_anf with {cross} of the {max_cross} cross terms of this split"
                        ),
                    ));
                }
                let mut made = 0u64;
                'outer: for &l in &left {
                    for &r in &right {
                        if made == cross {
                            break 'outer;
                        }
                        budget += 1;
                        too_large(budget)?;
                        dag.and(l, r);
                        made += 1;
                    }
                }
                closed = bilinear_anf_lookup_ands(n1, n2, cross);
            }
            TableFamily::UnaryShared | TableFamily::SelectSwap => {
                return Err(refuse(
                    "anf_family_not_monomial",
                    format!("family {}", req.shape.family.as_str()),
                ))
            }
            TableFamily::SelectiveSkip
            | TableFamily::ExhaustiveTruthTable
            | TableFamily::UnverifiedExternalModel => {
                return Err(refuse(
                    "anf_n_dependent",
                    format!("family {}", req.shape.family.as_str()),
                ))
            }
        }
        Ok((dag, closed))
    }

    /// Price one ANF lookup and report what the circuit costs.
    pub fn evaluate_detailed(&self, req: &QromLookupRequest) -> Result<AnfLookupReport, Refusal> {
        let degree = match req.variant {
            QromLookupVariant::AnfMonomial { degree } => u64::from(degree),
            other => {
                return Err(refuse(
                    "lookup_variant_unsupported",
                    format!("got {other:?}"),
                ))
            }
        };
        let under_ctrl = req.under_coherent_control();
        if req.require_coherent_control && !under_ctrl {
            return Err(refuse(
                "coherent_control_declared",
                "require_coherent_control is set while the readout is semiclassical",
            ));
        }
        let under_adj = req.require_adjoint;
        if let Some(digest) = req.shape.target_table_sha256.as_deref() {
            if !table_digest_well_formed(digest) {
                return Err(refuse(TABLE_DIGEST_CODE, format!("{} characters", digest.len())));
            }
        }
        if !req.shape.family.n_independent() {
            return Err(refuse(
                "anf_n_dependent",
                format!("family {}", req.shape.family.as_str()),
            ));
        }
        let a = req.shape.addr_bits;
        if a < 1 || a > MAX_TABLE_IN_BITS {
            return Err(refuse(
                "lookup_width_out_of_range",
                format!("address of {a} bits"),
            ));
        }
        // the declared degree first: a degree outside 2..=min(16, a) is not a window too
        // wide for this option, it is a degree that describes no DAG
        if !(2..=MAX_ANF_DEGREE.min(a)).contains(&degree) {
            return Err(refuse(
                "anf_degree_out_of_range",
                format!("degree {degree} at {a} address bits"),
            ));
        }
        // only the FULL basis of a family is priced, so the degree ceiling is also the
        // widest address this option can reach
        let needed = Self::needed_degree(req, degree);
        if needed > MAX_ANF_DEGREE {
            return Err(refuse(
                "anf_full_basis_limit",
                format!(
                    "the full basis over {a} address bits needs degree {needed}, ceiling {MAX_ANF_DEGREE}"
                ),
            ));
        }
        let payload = req
            .shape
            .num_lanes
            .checked_mul(req.shape.lane_width)
            .ok_or_else(|| refuse("cost_overflow", "payload width"))?;

        let (dag, closed) = Self::build_dag(req, degree)?;
        let m_and = dag.and_nodes(a);

        // The Verus kernel checks the DAG and counts it: acyclic, degree-bounded, exact
        // variable masks, and the exact multiplicative complexity.
        let kernel_m_and = anf_monomial_dag_check(
            a,
            payload,
            needed,
            &dag.node_id,
            &dag.node_lhs,
            &dag.node_rhs,
            &dag.node_input_mask,
            &[],
            &[],
        )
        .ok_or_else(|| {
            refuse(
                "anf_dag_rejected",
                format!("{m_and} monomial nodes at degree {degree} over {a} address bits"),
            )
        })?;
        if kernel_m_and != m_and {
            return Err(refuse(
                "anf_dag_rejected",
                format!("the kernel counts {kernel_m_and} AND nodes, this build has {m_and}"),
            ));
        }
        if let Some(expected) = closed {
            if expected != m_and {
                return Err(refuse(
                    "anf_dag_rejected",
                    format!("the published closed form of this family is {expected}, the DAG has {m_and}"),
                ));
            }
        }

        let persistent_q = a
            .checked_add(payload)
            .ok_or_else(|| refuse("cost_overflow", "persistent qubits"))?;
        let (and_pairs_u64, live_q, uses_non_unitary) = anf_window_cost_and_liveness_checked(
            ANF_CERT_ALGEBRAIC_WITNESS,
            m_and,
            m_and,
            m_and,
            persistent_q,
            0,
            0,
            ANF_UNCOMPUTE_CLEAN_BENNETT,
            under_ctrl,
            under_adj,
        )
        .ok_or_else(|| refuse("cost_overflow", "lookup cost and liveness"))?;

        let witness = match req.shape.family {
            TableFamily::RollingAnf => ANF_WITNESS_ROLLING_ANF,
            TableFamily::BilinearAnf => ANF_WITNESS_BILINEAR_ANF,
            _ => ANF_WITNESS_PACKED_ZERO_TAIL,
        };
        if req.claimed_assurance > LOOKUP_ANF_CEILING {
            return Err(refuse(
                "anf_assurance_promotion",
                format!(
                    "claimed {:?}, ceiling {:?}",
                    req.claimed_assurance, LOOKUP_ANF_CEILING
                ),
            ));
        }
        // refused above when it is above the ceiling, never silently lowered
        let claimed = req.claimed_assurance;
        if !anf_assurance_ceiling_ok(
            Self::grade_rank(claimed),
            ANF_CERT_ALGEBRAIC_WITNESS,
            witness,
            // the DAG this grade rests on was checked by the kernel a few lines above
            true,
            COERCE_TIER_ZERO_FREE,
        ) {
            return Err(refuse(
                "anf_assurance_promotion",
                format!("claimed {claimed:?}"),
            ));
        }

        let and_pairs = u128::from(and_pairs_u64);
        let total_t = and_pairs
            .checked_mul(4)
            .ok_or_else(|| refuse("cost_overflow", "T count of the lookup"))?;

        let bases = MetricBasisVec {
            t_arith: MetricBasis::Basis(CostBasis::Exact),
            t_rot: MetricBasis::Unpriced,
            live_q: MetricBasis::Basis(CostBasis::Exact),
            disjoint_q: MetricBasis::Basis(CostBasis::Exact),
            clifford_2q: MetricBasis::Unpriced,
            err: MetricBasis::Basis(CostBasis::Exact),
            p_keep: MetricBasis::Basis(CostBasis::Exact),
            c_post: MetricBasis::Unpriced,
        };
        let ty = SubroutineTy {
            domain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "addr".to_string(),
                    encoding: RegisterEncoding::Unsigned { width: a },
                    width: a,
                    polarity: WirePolarity::Input,
                }],
            },
            codomain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "table".to_string(),
                    encoding: RegisterEncoding::Unsigned { width: payload },
                    width: payload,
                    polarity: WirePolarity::Output,
                }],
            },
            context: ContextAlgebra {
                supports_coherent_control: uses_non_unitary == 0,
                global_phase_exact: true,
                supports_adjoint: uses_non_unitary == 0,
                uses_midcircuit_mx: uses_non_unitary != 0,
                phase_verifier: if uses_non_unitary == 0 {
                    PhaseVerifierKind::None
                } else {
                    PhaseVerifierKind::Gf2Linear
                },
            },
            ancilla: AncillaDiscipline {
                clean_peak: m_and,
                clean_disjoint: m_and,
                dirty_borrowed: 0,
                catalytic_resident: 0,
                measured_scratch: 0,
                restoration_verified: true,
            },
            error: ErrorChannel::exact_zero(),
            cost: CostAlgebra {
                and_pairs,
                toffoli_ccx: 0,
                t_single: 0,
                rotations: 0,
                t_rot_num: "0".to_string(),
                t_rot_den: "1".to_string(),
                clifford_1q: 0,
                clifford_2q: 0,
                meas_mx: 0,
                live_q,
                disjoint_q: live_q,
                forward_extent_q: live_q,
                c_post: "UNPRICED".to_string(),
                bases,
            },
            cert: AssuranceCert {
                grade: claimed,
                ceiling: LOOKUP_ANF_CEILING,
                used_fallback: false,
                kernel_crate: "forshor-kernel-anf-window".to_string(),
                binding_sha256: sha256_hex(LOOKUP_ANF_IMPL_REV.as_bytes()),
            },
        };
        ty.validate()?;
        let bytes = serde_json::to_vec(&ty).expect("SubroutineTy serialization is infallible");
        let cert = SubroutineCert {
            schema: SUBROUTINE_CERT_SCHEMA.to_string(),
            provider_id: LOOKUP_ANF_PROVIDER_ID.to_string(),
            implementation_rev: LOOKUP_ANF_IMPL_REV.to_string(),
            variant: LOOKUP_ANF_OPTION_ID.to_string(),
            ty,
            plan_sha256: sha256_hex(&bytes),
            notes: vec![
                format!("family={}", req.shape.family.as_str()),
                format!("degree={degree}"),
                format!("m_and={m_and}"),
                format!("and_pairs={and_pairs} (compute and clean reversible uncompute)"),
                format!("t={total_t}"),
                format!("under_coherent_control={under_ctrl} (derived from the readout)"),
            ],
        };
        Ok(AnfLookupReport {
            cert,
            m_and,
            and_pairs,
            total_t,
            live_q,
            closed_form_crosscheck: closed,
            verus_guards: vec![
                "forshor_kernel_anf_window::anf_monomial_dag_check".to_string(),
                "forshor_kernel_anf_window::anf_window_cost_and_liveness_checked".to_string(),
                "forshor_kernel_anf_window::anf_assurance_ceiling_ok".to_string(),
            ],
        })
    }

    /// The degree the family's own monomials reach, which the kernel bound must cover.
    /// The degree the FULL basis of this family reaches, uncapped: the bound the DAG
    /// actually needs, so a window too wide for the degree ceiling is refused rather than
    /// quietly checked against a lower bound.
    fn needed_degree(req: &QromLookupRequest, degree: u64) -> u64 {
        let a = req.shape.addr_bits;
        match req.shape.family {
            TableFamily::BilinearAnf => a,
            TableFamily::RollingAnf => degree.max(a),
            TableFamily::PackedZeroTail => {
                let p = req.shape.skip_prefix_bits;
                // the empty-significant-range case is refused by name in build_dag
                degree.max(if p < a { a - p } else { 0 })
            }
            _ => degree,
        }
    }

    fn grade_rank(g: AssuranceGrade) -> u8 {
        match g {
            AssuranceGrade::S0 => 0,
            AssuranceGrade::S1 => 1,
            AssuranceGrade::S2 => 2,
            AssuranceGrade::S3 => 3,
            AssuranceGrade::S4 => 4,
            AssuranceGrade::S5 => 5,
        }
    }
}

impl QromLookupProvider for AnfLookupProvider {
    fn lookup_provider_id(&self) -> &'static str {
        LOOKUP_ANF_PROVIDER_ID
    }

    fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal> {
        self.evaluate_detailed(req).map(|r| r.cert)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::ReadoutTopology;

    const SEMI: ReadoutTopology = ReadoutTopology::SemiclassicalSequential { control_wires: 1 };
    const COHERENT: ReadoutTopology = ReadoutTopology::Coherent;

    fn request(
        family: TableFamily,
        a: u64,
        degree: u8,
        readout: ReadoutTopology,
    ) -> QromLookupRequest {
        QromLookupRequest {
            variant: QromLookupVariant::AnfMonomial { degree },
            shape: forshor_components::TableShape {
                addr_bits: a,
                n1: None,
                num_lanes: 1,
                lane_width: 8,
                skip_prefix_bits: 0,
                swap_c: None,
                cross_nnz: None,
                family,
                target_table_sha256: None,
            },
            require_coherent_control: false,
            require_adjoint: false,
            claimed_assurance: AssuranceGrade::S3,
            readout,
            merged: None,
        }
    }

    fn with_digest(mut req: QromLookupRequest, digest: &str) -> QromLookupRequest {
        req.shape.target_table_sha256 = Some(digest.to_string());
        req
    }

    fn binom(n: u64, k: u64) -> u64 {
        if k > n {
            return 0;
        }
        let mut acc = 1u64;
        for i in 0..k {
            acc = acc * (n - i) / (i + 1);
        }
        acc
    }

    fn expect_err(req: &QromLookupRequest) -> Refusal {
        AnfLookupProvider::new()
            .evaluate_qrom_lookup(req)
            .expect_err("expected a refusal")
    }

    // ---------------------------------------------------------------- pricing

    /// The price is the count of the DAG the option builds: every monomial of degree
    /// `2..=d` is one AND, and the clean reversible uncompute runs each one again.
    #[test]
    fn rolling_anf_prices_the_full_basis_of_its_address() {
        for a in [4u64, 8, 12] {
            let rep = AnfLookupProvider::new()
                .evaluate_detailed(&request(TableFamily::RollingAnf, a, a as u8, SEMI))
                .unwrap_or_else(|e| panic!("a = {a}: {e:?}"));
            let expected: u64 = (2..=a).map(|k| binom(a, k)).sum();
            assert_eq!(rep.m_and, expected, "a = {a}");
            assert_eq!(expected, (1u64 << a) - a - 1, "the full basis of {a} bits");
            assert_eq!(rep.and_pairs, 2 * u128::from(expected));
            assert_eq!(rep.total_t, 8 * u128::from(expected));
            assert_eq!(rep.live_q, a + 8 + expected);
            assert_eq!(rep.closed_form_crosscheck, Some(expected));
        }
    }

    /// A DAG narrower than the family's full basis computes the window table only if the
    /// table's missing monomials happen to vanish, which follows from the modulus.
    #[test]
    fn a_truncated_rolling_degree_is_refused_as_n_dependent() {
        for (a, d) in [(4u64, 2u8), (8, 3), (12, 2), (12, 11)] {
            let err = expect_err(&request(TableFamily::RollingAnf, a, d, SEMI));
            assert_eq!(err.code, "anf_n_dependent", "a = {a}, d = {d}");
            assert_eq!(err.class, RefusalClass::Rejection);
            assert!(err.reason.contains("rolling_anf"), "{}", err.reason);
        }
    }

    #[test]
    fn bilinear_anf_at_full_cross_is_the_same_basis_in_another_order() {
        for (a, n1) in [(4u64, 2u64), (8, 4), (12, 6)] {
            let n2 = a - n1;
            let cross = ((1u64 << n1) - 1) * ((1u64 << n2) - 1);
            let mut req = request(TableFamily::BilinearAnf, a, a as u8, SEMI);
            req.shape.n1 = Some(n1);
            req.shape.cross_nnz = Some(cross);
            let rep = AnfLookupProvider::new()
                .evaluate_detailed(&req)
                .unwrap_or_else(|e| panic!("a = {a}: {e:?}"));
            let expected = ((1u64 << n1) - n1 - 1) + ((1u64 << n2) - n2 - 1) + cross;
            assert_eq!(rep.m_and, expected, "a = {a}, n1 = {n1}");
            assert_eq!(expected, (1u64 << a) - a - 1, "the whole basis, split in two");
            assert_eq!(rep.closed_form_crosscheck, Some(expected));
        }
    }

    #[test]
    fn a_sparse_bilinear_cross_set_is_refused_as_n_dependent() {
        for (a, n1, cross) in [(8u64, 4u64, 5u64), (8, 4, 0), (12, 6, 20)] {
            let mut req = request(TableFamily::BilinearAnf, a, a as u8, SEMI);
            req.shape.n1 = Some(n1);
            req.shape.cross_nnz = Some(cross);
            let err = AnfLookupProvider::new()
                .evaluate_qrom_lookup(&req)
                .expect_err("a sparse cross set is priced for one modulus only");
            assert_eq!(err.code, "anf_n_dependent", "a = {a}, cross = {cross}");
            assert!(err.reason.contains("cross terms"), "{}", err.reason);
        }
    }

    #[test]
    fn packed_zero_tail_prices_only_its_significant_bits() {
        for (a, skip) in [(4u64, 1u64), (8, 3), (12, 6)] {
            let sig = a - skip;
            let mut req = request(TableFamily::PackedZeroTail, a, sig as u8, SEMI);
            req.shape.skip_prefix_bits = skip;
            let rep = AnfLookupProvider::new()
                .evaluate_detailed(&req)
                .unwrap_or_else(|e| panic!("a = {a}, skip = {skip}: {e:?}"));
            assert_eq!(rep.m_and, (1u64 << sig) - sig - 1);
            assert_eq!(rep.closed_form_crosscheck, Some((1u64 << sig) - sig - 1));
        }
    }

    #[test]
    fn a_truncated_packed_degree_is_refused_as_n_dependent() {
        let mut req = request(TableFamily::PackedZeroTail, 8, 3, SEMI);
        req.shape.skip_prefix_bits = 3;
        let err = expect_err(&req);
        assert_eq!(err.code, "anf_n_dependent");
    }

    /// The widest window this option reaches: the FULL basis is what is priced, and the
    /// DAG check bounds the degree at 16, so 16 address bits is the ceiling in practice.
    #[test]
    fn an_anf_lookup_at_the_full_basis_ceiling_prices() {
        let rep = AnfLookupProvider::new()
            .evaluate_detailed(&request(TableFamily::RollingAnf, 16, 16, SEMI))
            .expect("16 address bits price");
        assert_eq!(rep.m_and, (1u64 << 16) - 16 - 1);
        assert_eq!(MAX_ANF_DEGREE, 16);
        assert_eq!(MAX_TABLE_IN_BITS, 27);
    }

    #[test]
    fn a_window_whose_full_basis_passes_the_degree_ceiling_is_a_limit_refusal() {
        for (family, a) in [
            (TableFamily::RollingAnf, 17u64),
            (TableFamily::RollingAnf, 27),
            (TableFamily::BilinearAnf, 20),
        ] {
            let mut req = request(family, a, 16, SEMI);
            req.shape.n1 = Some(a / 2);
            req.shape.cross_nnz = Some(0);
            let err = expect_err(&req);
            assert_eq!(err.code, "anf_full_basis_limit", "{} at {a}", family.as_str());
            assert_eq!(err.class, RefusalClass::Limit);
        }
    }

    #[test]
    fn an_address_past_the_window_ceiling_is_refused() {
        let err = expect_err(&request(TableFamily::RollingAnf, 28, 2, SEMI));
        assert_eq!(err.code, "lookup_width_out_of_range");
        assert_eq!(err.class, RefusalClass::Limit);
    }

    // ------------------------------------------------- the N-dependent refusal

    #[test]
    fn anf_n_dependent_refused_with_fix() {
        let req = request(TableFamily::ExhaustiveTruthTable, 8, 8, SEMI);
        let err = expect_err(&req);
        assert_eq!(err.code, "anf_n_dependent");
        assert_eq!(err.class, RefusalClass::Rejection);
        assert_eq!(row("anf_n_dependent").class, "rule");
        for family in [
            "rolling_anf",
            "bilinear_anf",
            "packed_zero_tail",
            "select_swap",
            "unary_shared",
        ] {
            assert!(err.reason.contains(family), "fix misses {family}: {}", err.reason);
        }
    }

    /// The counts `oracle/tests/test_binary_lookup.py` executed, as it wrote them.
    /// Nothing here is typed twice: a drift fails on one side or the other.
    fn oracle(key: &str) -> u128 {
        let fixture = include_str!("oracle_counts.json");
        let needle = format!("\"{key}\":");
        let at = fixture
            .find(&needle)
            .unwrap_or_else(|| panic!("the oracle fixture has no {key}"))
            + needle.len();
        let rest = &fixture[at..];
        let end = rest
            .find(|c: char| c == ',' || c == '\n' || c == '}')
            .expect("a value ends");
        rest[..end].trim().parse().expect("an integer count")
    }

    /// Parity with the circuit oracle, for every family this option prices: the DAG the
    /// oracle executed costs two ANDs per monomial (compute and Bennett uncompute).
    #[test]
    fn lookup_oracle_parity() {
        let prov = AnfLookupProvider::new();
        for a in [4u64, 8, 12] {
            let rep = prov
                .evaluate_detailed(&request(TableFamily::RollingAnf, a, a as u8, SEMI))
                .expect("rolling_anf lookup");
            assert_eq!(rep.and_pairs, oracle(&format!("rolling_{a}")), "rolling a = {a}");
            assert_eq!(u128::from(rep.m_and), oracle(&format!("rolling_m_and_{a}")));
            assert_eq!(rep.total_t, 4 * rep.and_pairs);
        }
        for (a, n1) in [(4u64, 2u64), (8, 4), (12, 6)] {
            let n2 = a - n1;
            let mut req = request(TableFamily::BilinearAnf, a, a as u8, SEMI);
            req.shape.n1 = Some(n1);
            req.shape.cross_nnz = Some(((1u64 << n1) - 1) * ((1u64 << n2) - 1));
            let rep = prov.evaluate_detailed(&req).expect("bilinear_anf lookup");
            assert_eq!(
                rep.and_pairs,
                oracle(&format!("bilinear_{a}_{n1}")),
                "bilinear a = {a}"
            );
        }
        for (a, skip) in [(4u64, 1u64), (8, 3), (12, 6)] {
            let mut req = request(TableFamily::PackedZeroTail, a, (a - skip) as u8, SEMI);
            req.shape.skip_prefix_bits = skip;
            let rep = prov.evaluate_detailed(&req).expect("packed_zero_tail lookup");
            assert_eq!(
                rep.and_pairs,
                oracle(&format!("packed_{a}_{skip}")),
                "packed a = {a}, skip = {skip}"
            );
        }
    }

    #[test]
    fn a_selectively_skipped_table_is_refused_the_same_way() {
        // which prefixes may be skipped follows the table's contents, so the cost of this
        // family depends on the modulus
        let err = expect_err(&request(TableFamily::SelectiveSkip, 8, 8, SEMI));
        assert_eq!(err.code, "anf_n_dependent");
        assert_eq!(err.class, RefusalClass::Rejection);
        assert!(err.reason.contains("packed_zero_tail"));
    }

    #[test]
    fn a_truth_table_digest_is_read_well_enough_to_refuse_it_honestly() {
        let good = "a".repeat(64);
        let err = expect_err(&with_digest(
            request(TableFamily::ExhaustiveTruthTable, 8, 8, SEMI),
            &good,
        ));
        assert_eq!(err.code, "anf_n_dependent", "a well-formed digest reaches the family rule");
        for bad in ["", "ABCD", &"a".repeat(63), &"g".repeat(64)] {
            let err = expect_err(&with_digest(
                request(TableFamily::ExhaustiveTruthTable, 8, 8, SEMI),
                bad,
            ));
            assert_eq!(err.code, "table_digest_malformed", "bad digest {bad:?}");
            assert_eq!(row("table_digest_malformed").class, "rule");
        }
        // a digest on an N-independent family is carried, validated and never priced
        let ok = AnfLookupProvider::new()
            .evaluate_detailed(&with_digest(
                request(TableFamily::RollingAnf, 8, 8, SEMI),
                &good,
            ))
            .expect("rolling_anf with a well-formed digest");
        assert!(ok.m_and > 0);
    }

    #[test]
    fn counts_asserted_by_an_external_model_are_refused_the_same_way() {
        let err = expect_err(&request(TableFamily::UnverifiedExternalModel, 8, 8, SEMI));
        assert_eq!(err.code, "anf_n_dependent");
        assert!(err.reason.contains("rolling_anf"));
    }

    #[test]
    fn the_n_dependent_families_are_the_only_ones_outside_the_flag() {
        for f in TableFamily::N_INDEPENDENT {
            assert!(f.n_independent(), "{}", f.as_str());
        }
        assert!(!TableFamily::ExhaustiveTruthTable.n_independent());
        assert!(!TableFamily::UnverifiedExternalModel.n_independent());
        assert!(!TableFamily::SelectiveSkip.n_independent());
    }

    // ------------------------------------------------------- shape and degree

    #[test]
    fn a_family_that_is_not_a_monomial_dag_is_refused() {
        for f in [TableFamily::UnaryShared, TableFamily::SelectSwap] {
            let err = expect_err(&request(f, 8, 8, SEMI));
            assert_eq!(err.code, "anf_family_not_monomial", "{}", f.as_str());
        }
    }

    #[test]
    fn a_degree_outside_the_admissible_range_is_refused() {
        for d in [0u8, 1, 17] {
            let err = expect_err(&request(TableFamily::RollingAnf, 8, d, SEMI));
            assert_eq!(err.code, "anf_degree_out_of_range", "degree {d}");
        }
    }

    #[test]
    fn a_bilinear_split_without_its_shape_is_refused() {
        let err = expect_err(&request(TableFamily::BilinearAnf, 8, 8, SEMI));
        assert_eq!(err.code, "anf_shape_invalid");
    }

    #[test]
    fn a_packed_prefix_that_eats_the_address_is_refused() {
        let mut req = request(TableFamily::PackedZeroTail, 8, 8, SEMI);
        req.shape.skip_prefix_bits = 8;
        let err = expect_err(&req);
        assert_eq!(err.code, "anf_shape_invalid");
    }

    // ------------------------------------------- derived coherent control only

    #[test]
    fn declaring_coherent_control_refused() {
        let mut req = request(TableFamily::RollingAnf, 8, 8, SEMI);
        req.require_coherent_control = true;
        let err = expect_err(&req);
        assert_eq!(err.code, "coherent_control_declared");
        assert!(err.reason.contains("readout"), "{}", err.reason);
    }

    /// Under a coherent readout the lookup still prices: its uncompute is the clean
    /// reversible one, which is admissible under control.
    #[test]
    fn a_coherent_readout_prices_the_reversible_lookup() {
        let rep = AnfLookupProvider::new()
            .evaluate_detailed(&request(TableFamily::RollingAnf, 8, 8, COHERENT))
            .expect("coherent ANF lookup prices");
        assert!(rep.cert.ty.context.supports_coherent_control);
        assert!(!rep.cert.ty.context.uses_midcircuit_mx);
        assert_eq!(rep.and_pairs, 2 * u128::from(rep.m_and));
    }

    // ------------------------------------------------------------- the rules

    #[test]
    fn every_refusal_this_crate_emits_is_declared() {
        let whole = include_str!("lib.rs");
        // the pricing code only: the tests below name codes too
        let src = &whole[..whole.find("#[cfg(test)]").expect("a test module")];
        let mut emitted: Vec<String> = Vec::new();
        for (idx, _) in src.match_indices("refuse(") {
            let arg = src[idx + "refuse(".len()..].trim_start();
            let code = if let Some(q) = arg.strip_prefix('"') {
                q[..q.find('"').expect("a closing quote")].to_string()
            } else {
                let name: String = arg
                    .chars()
                    .take_while(|c| c.is_ascii_uppercase() || *c == '_')
                    .collect();
                match name.as_str() {
                    "ANF_N_DEPENDENT_CODE" => ANF_N_DEPENDENT_CODE.to_string(),
                    "TABLE_DIGEST_CODE" => TABLE_DIGEST_CODE.to_string(),
                    _ => continue,
                }
            };
            if !emitted.contains(&code) {
                emitted.push(code);
            }
        }
        assert!(emitted.len() >= 11, "found only {emitted:?}");
        for code in &emitted {
            assert!(
                REFUSAL_ROWS.iter().any(|r| &r.code == code),
                "undeclared refusal code {code}"
            );
        }
        for r in REFUSAL_ROWS {
            let reachable =
                emitted.iter().any(|c| c == r.code) || src.contains(&format!("\"{}\"", r.code));
            assert!(reachable, "declared but never emitted: {}", r.code);
        }
        // the digest row is reachable and shares the components layer's wording
        assert_eq!(row(TABLE_DIGEST_CODE).fix, forshor_components::TABLE_DIGEST_FIX);
        assert_eq!(row(ANF_N_DEPENDENT_CODE).fix, N_INDEPENDENT_FAMILY_FIX);
    }

    #[test]
    fn an_assurance_claim_above_the_ceiling_is_refused_not_clamped() {
        for grade in [AssuranceGrade::S4, AssuranceGrade::S5] {
            let mut req = request(TableFamily::RollingAnf, 8, 8, SEMI);
            req.claimed_assurance = grade;
            let err = expect_err(&req);
            assert_eq!(err.code, "anf_assurance_promotion", "{grade:?}");
            assert_eq!(err.class, RefusalClass::Rejection);
        }
        for grade in [AssuranceGrade::S0, AssuranceGrade::S3] {
            let mut req = request(TableFamily::RollingAnf, 8, 8, SEMI);
            req.claimed_assurance = grade;
            let cert = AnfLookupProvider::new()
                .evaluate_qrom_lookup(&req)
                .expect("a claim at or below the ceiling prices");
            assert_eq!(cert.ty.cert.grade, grade, "the claim is carried, not clamped");
            assert_eq!(cert.ty.cert.ceiling, LOOKUP_ANF_CEILING);
        }
    }

    #[test]
    fn no_clamping_arithmetic_on_the_pricing_path() {
        let banned = concat!("satur", "ating_"); // the clamping family of methods
        assert!(!include_str!("lib.rs").contains(banned));
    }
}
