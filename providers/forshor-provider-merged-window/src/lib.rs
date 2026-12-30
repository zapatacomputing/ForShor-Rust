//! Layer-2 provider: the merged-window table lookup option.
//!
//! A merged-window lookup redefines ONE table per window step, whose address is the
//! concatenation of disjoint bit slices taken from several registers, instead of one
//! table per window. The price is the count of the circuit the option builds:
//!
//!   - a coherent redefinition loads the table over the merged `c`-bit address with one
//!     unary iteration (`2^c - 2` AND pairs) and erases it by running that load again
//!     (`2^c - 2` more): `2 * (2^c - 2)` AND pairs, workspace `(c - 1) + w_out` qubits;
//!   - a measured redefinition loads the table (`2^c - 2` AND pairs) and erases it with a
//!     measured unlookup whose phase fixup holds the low half of the address one-hot and
//!     iterates the high half over it (`2^(c/2) + 2^((c+1)/2) - 4` AND pairs). Its
//!     workspace is the larger of the load's and the fixup's, because the table register
//!     is measured out before the fixup runs. It is admissible only when the lookup is
//!     NOT under coherent control and NOT under the adjoint.
//!
//! An ANF monomial DAG is NOT priced here: this crate builds no DAG, so it would be
//! billing a count it cannot check. `MergedRedefinition::AnfRedef` is refused with
//! `anf_redef_not_built_here` and belongs on the ANF lookup option.
//!
//! Only the N-independent table families are priced (the shared rule of the components
//! layer): a family whose cost follows the table contents depends on the modulus and is
//! refused with `anf_n_dependent`.
//!
//! Every admissibility decision and every count comes from the Layer-1 Verus kernel
//! `forshor-kernel-merged-window`; this crate only marshals the request and builds the
//! `SubroutineCert`. Coherent control is DERIVED from the readout, never declared.
//!
//! Hard invariants: `#![forbid(unsafe_code)]`, zero `f32`/`f64`, zero sibling-provider
//! dependencies, `checked_*` arithmetic only (an overflow is `cost_overflow`, never a
//! clamp), strict math-first order-finding framing.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use forshor_components::{
    table_digest_well_formed, MergedRedefinition, MergedStep, QromLookupProvider,
    QromLookupRequest, QromLookupVariant, UnlookupPhaseFixupProvider, UnlookupRequest,
    UnlookupVariant, ANF_N_DEPENDENT_CODE, ANF_N_DEPENDENT_MESSAGE, N_INDEPENDENT_FAMILY_FIX,
    SUBROUTINE_CERT_SCHEMA, TABLE_DIGEST_CODE, TABLE_DIGEST_FIX, TABLE_DIGEST_MESSAGE,
};
use forshor_kernel_merged_window::{
    merged_window_bit_partition_check, merged_window_liveness_and_aliasing_check,
    merged_window_schedule_cost_checked, merged_window_step_live_q_checked,
    merged_window_step_redef_cost, merged_window_unlookup_ands,
    merged_window_unlookup_live_q, merged_window_unlookup_workspace_q,
    LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL,
    LIVENESS_ERR_DIRTY_REUSE, LIVENESS_ERR_MEASURE_UNDER_CONTROL, LIVENESS_ERR_REGISTER_ALIAS,
    LIVENESS_ERR_REG_ID_RANGE, LIVENESS_OK, PARTITION_ERR_OVERLAP, PARTITION_OK,
    REDEF_ANF_REDEF, REDEF_COHERENT_QROM, REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP,
};
use forshor_schema::{
    AncillaDiscipline, AssuranceCert, AssuranceGrade, ContextAlgebra, CostAlgebra, CostBasis,
    ErrorChannel, MetricBasis, MetricBasisVec, PhaseVerifierKind, Refusal, RefusalClass,
    RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy, WirePolarity,
};
use sha2::{Digest, Sha256};

/// Identity of this provider, as it appears in every `SubroutineCert` it signs.
pub const MERGED_WINDOW_PROVIDER_ID: &str = "forshor/provider-merged-window@1.1.1";
pub const MERGED_WINDOW_IMPL_REV: &str = "verus_merged_window_v1";

/// The option id this provider serves on the full board.
pub const MERGED_WINDOW_OPTION_ID: &str = "full.modexp.windowed.lookup.merged";

/// The widest merged address this option admits, in bits (the window ceiling).
pub const MAX_TABLE_IN_BITS: u64 = forshor_kernel_merged_window::MAX_TABLE_IN_BITS;

/// The assurance this option can reach today: the shipped kernel is Verus-verified, and
/// the lowering lemma that would lift it further is not recorded on its rules row yet.
pub const MERGED_WINDOW_CEILING: AssuranceGrade = AssuranceGrade::S3;

/// One refusal this crate can emit, for the rules table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefusalRow {
    pub code: &'static str,
    pub class: &'static str,
    pub message: &'static str,
    pub fix: &'static str,
}

/// Every refusal this provider emits, with the class and the fix the rules table shows.
pub const REFUSAL_ROWS: &[RefusalRow] = &[
    RefusalRow {
        code: "lookup_variant_unsupported",
        class: "rule",
        message: "this provider serves the merged-window lookup option only",
        fix: "send variant merged_window, or use the lookup provider of the variant you want",
    },
    RefusalRow {
        code: "lookup_plan_missing",
        class: "rule",
        message: "a merged-window lookup needs its window schedule",
        fix: "send merged: {max_register_id, persistent_q, steps: [...]}",
    },
    RefusalRow {
        code: "coherent_control_declared",
        class: "rule",
        message: "coherent control is derived from the readout, never declared",
        fix: "drop require_coherent_control and send the readout the lookup runs under",
    },
    RefusalRow {
        code: "lookup_width_out_of_range",
        class: "limit",
        message: "a merged window address must be 1-27 bits and its output 1-65536 bits",
        fix: "split the window so that the merged address is at most 27 bits",
    },
    RefusalRow {
        code: "lookup_bit_overlap",
        class: "rule",
        message: "two slices of one register cover the same bit",
        fix: "make the slices of each register disjoint half-open ranges",
    },
    RefusalRow {
        code: "lookup_bit_uncovered",
        class: "rule",
        message: "the slice widths do not add up to the declared address width",
        fix: "declare addr_bits equal to the sum of the slice widths of each step",
    },
    RefusalRow {
        code: "measure_under_control",
        class: "rule",
        message: "a measured unlookup is not admissible under coherent control or the adjoint",
        fix: "use the coherent redefinition, or run the lookup under the semiclassical readout",
    },
    RefusalRow {
        code: "lookup_register_alias",
        class: "rule",
        message: "a slice register aliases the step target or a register a prior step wrote",
        fix: "take the address slices from registers no step of the schedule targets",
    },
    RefusalRow {
        code: "lookup_register_id_range",
        class: "rule",
        message: "a register id is outside 1..=max_register_id",
        fix: "number every register in 1..=max_register_id; ids are never clamped",
    },
    RefusalRow {
        code: "lookup_dirty_reuse",
        class: "rule",
        message: "a step needs a clean target that an earlier step left dirty",
        fix: "erase the target in the earlier step, or target a different register",
    },
    RefusalRow {
        code: "lookup_dirty_exit_under_control",
        class: "rule",
        message: "a schedule under coherent control or the adjoint exits with a dirty register",
        fix: "erase every table the schedule writes before it ends",
    },
    RefusalRow {
        code: "cost_overflow",
        class: "limit",
        message: "the schedule cost does not fit the exact cost type",
        fix: "shorten the schedule or narrow the windows",
    },
    RefusalRow {
        // one concept, one wording: both lookup providers refuse this with the text the
        // components layer owns
        code: ANF_N_DEPENDENT_CODE,
        class: "rule",
        message: ANF_N_DEPENDENT_MESSAGE,
        fix: N_INDEPENDENT_FAMILY_FIX,
    },
    RefusalRow {
        code: TABLE_DIGEST_CODE,
        class: "rule",
        message: TABLE_DIGEST_MESSAGE,
        fix: TABLE_DIGEST_FIX,
    },
    RefusalRow {
        code: "anf_redef_not_built_here",
        class: "rule",
        message: "this provider builds no monomial DAG, so it never bills one",
        fix: "price the ANF monomial DAG on the ANF lookup option (full.modexp.windowed.lookup.anf)",
    },
    RefusalRow {
        code: "lookup_assurance_promotion",
        class: "rule",
        message: "the claimed assurance is above this option's ceiling",
        fix: "claim at most S3 for this option; the grade is never clamped down for you",
    },
    RefusalRow {
        code: "lookup_plan_malformed",
        class: "rule",
        message: "the schedule is outside the kernel input bounds",
        fix: "send at most 65536 steps, each with at most 64 slices and register ids in 1..=65536",
    },
    RefusalRow {
        code: "lookup_erase_width_missing",
        class: "rule",
        message: "an erase acts on the table register, so its width must be declared: it is live while the erase runs, and a measured erase measures it",
        fix: "send table_width_out (the width of the table register being erased) with every erase",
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

/// What one priced merged-window schedule costs, beside its `SubroutineCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MergedWindowReport {
    pub cert: SubroutineCert,
    /// AND pairs of the whole schedule (one AND pair = one Toffoli = 4 T).
    pub and_pairs: u128,
    /// `4 * and_pairs`: the T count of the schedule.
    pub total_t: u128,
    /// `persistent + max over steps of the step workspace`, never a sum over steps.
    pub peak_live_q: u64,
    pub per_step_and_pairs: Vec<u64>,
    /// The Verus kernel entry points this price went through.
    pub verus_guards: Vec<String>,
}

/// The merged-window lookup option, backed live by `forshor-kernel-merged-window`.
#[derive(Clone, Copy, Debug, Default)]
pub struct MergedWindowProvider;

impl MergedWindowProvider {
    pub const fn new() -> Self {
        Self
    }

    fn redef_code(mode: MergedRedefinition) -> u8 {
        match mode {
            MergedRedefinition::CoherentQrom => REDEF_COHERENT_QROM,
            MergedRedefinition::MeasuredUnlookupPhaseFixup => REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP,
            MergedRedefinition::AnfRedef => REDEF_ANF_REDEF,
        }
    }

    /// Width of one step's merged address: the sum of its slice widths, checked.
    fn step_address_bits(step: &MergedStep) -> Result<u64, Refusal> {
        if step.slices.is_empty() {
            return Err(refuse("lookup_bit_uncovered", "the step has no address slice"));
        }
        let mut total: u64 = 0;
        for s in &step.slices {
            if s.hi_bit <= s.lo_bit {
                return Err(refuse(
                    "lookup_bit_uncovered",
                    format!(
                        "slice [{}, {}) of register {} is empty",
                        s.lo_bit, s.hi_bit, s.register_id
                    ),
                ));
            }
            let w = s
                .hi_bit
                .checked_sub(s.lo_bit)
                .ok_or_else(|| refuse("cost_overflow", "slice width"))?;
            total = total
                .checked_add(w)
                .ok_or_else(|| refuse("cost_overflow", "address width"))?;
        }
        Ok(total)
    }

    /// Two slices of ONE register must never cover the same bit.
    fn check_source_slices_disjoint(step: &MergedStep) -> Result<(), Refusal> {
        let mut by_reg: BTreeMap<u64, Vec<(u64, u64)>> = BTreeMap::new();
        for s in &step.slices {
            by_reg
                .entry(s.register_id)
                .or_default()
                .push((s.lo_bit, s.hi_bit));
        }
        for (reg, mut spans) in by_reg {
            spans.sort_unstable();
            for pair in spans.windows(2) {
                if pair[1].0 < pair[0].1 {
                    return Err(refuse(
                        "lookup_bit_overlap",
                        format!(
                            "register {reg} slices [{}, {}) and [{}, {}) overlap",
                            pair[0].0, pair[0].1, pair[1].0, pair[1].1
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// The assembled address must be an exact partition of `[0, addr_bits)`:
    /// slice `k` occupies `[off_k, off_k + width_k)`. Checked by the Verus kernel.
    fn check_address_partition(step: &MergedStep, addr_bits: u64) -> Result<(), Refusal> {
        let mut lo: Vec<u64> = Vec::with_capacity(step.slices.len());
        let mut hi: Vec<u64> = Vec::with_capacity(step.slices.len());
        let mut off: u64 = 0;
        for s in &step.slices {
            let w = s.hi_bit - s.lo_bit;
            let end = off
                .checked_add(w)
                .ok_or_else(|| refuse("cost_overflow", "address assembly"))?;
            lo.push(off);
            hi.push(end);
            off = end;
        }
        match merged_window_bit_partition_check(addr_bits, &lo, &hi) {
            PARTITION_OK => Ok(()),
            PARTITION_ERR_OVERLAP => Err(refuse(
                "lookup_bit_overlap",
                "two slices land on the same merged address bit",
            )),
            _ => Err(refuse(
                "lookup_bit_uncovered",
                format!("the slice widths add up to {off}, not the declared {addr_bits}"),
            )),
        }
    }

    /// Price one merged-window schedule and report what the circuit costs.
    pub fn evaluate_detailed(&self, req: &QromLookupRequest) -> Result<MergedWindowReport, Refusal> {
        if !matches!(req.variant, QromLookupVariant::MergedWindow) {
            return Err(refuse(
                "lookup_variant_unsupported",
                format!("got {:?}", req.variant),
            ));
        }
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
        // a merged window still reads a table of some family: price only the families
        // whose circuit, and therefore whose count, is fixed by the geometry alone
        if !req.shape.family.n_independent() {
            return Err(refuse(
                ANF_N_DEPENDENT_CODE,
                format!("family {}", req.shape.family.as_str()),
            ));
        }
        if req.claimed_assurance > MERGED_WINDOW_CEILING {
            return Err(refuse(
                "lookup_assurance_promotion",
                format!("claimed {:?}, ceiling {:?}", req.claimed_assurance, MERGED_WINDOW_CEILING),
            ));
        }
        let plan = req
            .merged
            .as_ref()
            .ok_or_else(|| refuse("lookup_plan_missing", "merged is absent"))?;
        if plan.steps.is_empty() {
            return Err(refuse("lookup_plan_missing", "the schedule has no step"));
        }

        let mut guards: Vec<String> = Vec::new();
        let mut target_regs: Vec<u64> = Vec::with_capacity(plan.steps.len());
        let mut redef_modes: Vec<u8> = Vec::with_capacity(plan.steps.len());
        let mut req_clean: Vec<bool> = Vec::with_capacity(plan.steps.len());
        let mut leaves_clean: Vec<bool> = Vec::with_capacity(plan.steps.len());
        let mut slice_counts: Vec<u64> = Vec::with_capacity(plan.steps.len());
        let mut slice_regs: Vec<u64> = Vec::new();
        let mut addr_bits: Vec<u64> = Vec::with_capacity(plan.steps.len());

        for step in &plan.steps {
            if matches!(step.redefinition, MergedRedefinition::AnfRedef) {
                return Err(refuse(
                    "anf_redef_not_built_here",
                    format!(
                        "a step declares {} ANF AND nodes this crate never built",
                        step.anf_and_nodes
                    ),
                ));
            }
            let bits = Self::step_address_bits(step)?;
            if req.shape.addr_bits < 1 || req.shape.addr_bits > MAX_TABLE_IN_BITS {
                return Err(refuse(
                    "lookup_width_out_of_range",
                    format!("merged address of {} bits", req.shape.addr_bits),
                ));
            }
            Self::check_source_slices_disjoint(step)?;
            Self::check_address_partition(step, req.shape.addr_bits)?;
            addr_bits.push(bits);
            target_regs.push(step.target_register_id);
            redef_modes.push(Self::redef_code(step.redefinition));
            req_clean.push(step.requires_clean_target_before);
            leaves_clean.push(step.leaves_clean_after);
            slice_counts.push(step.slices.len() as u64);
            for s in &step.slices {
                slice_regs.push(s.register_id);
            }
        }
        guards.push("forshor_kernel_merged_window::merged_window_bit_partition_check".into());

        let live_code = merged_window_liveness_and_aliasing_check(
            &target_regs,
            &redef_modes,
            &req_clean,
            &leaves_clean,
            &slice_counts,
            &slice_regs,
            plan.max_register_id,
            under_ctrl,
            under_adj,
        );
        guards
            .push("forshor_kernel_merged_window::merged_window_liveness_and_aliasing_check".into());
        if live_code != LIVENESS_OK {
            let (code, detail) = match live_code {
                LIVENESS_ERR_MEASURE_UNDER_CONTROL => (
                    "measure_under_control",
                    "a step erases its table by measurement".to_string(),
                ),
                LIVENESS_ERR_REG_ID_RANGE => (
                    "lookup_register_id_range",
                    format!("max_register_id is {}", plan.max_register_id),
                ),
                LIVENESS_ERR_REGISTER_ALIAS => (
                    "lookup_register_alias",
                    "a slice register is also a target register".to_string(),
                ),
                LIVENESS_ERR_DIRTY_REUSE => (
                    "lookup_dirty_reuse",
                    "a step requires a clean target".to_string(),
                ),
                LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL => (
                    "lookup_dirty_exit_under_control",
                    "the schedule ends with a table still loaded".to_string(),
                ),
                _ => (
                    "lookup_plan_malformed",
                    "the kernel rejected the shape of the schedule".to_string(),
                ),
            };
            return Err(refuse(code, detail));
        }

        let mut step_ands: Vec<u64> = Vec::with_capacity(plan.steps.len());
        let mut step_rots: Vec<u64> = Vec::with_capacity(plan.steps.len());
        let mut step_live: Vec<u64> = Vec::with_capacity(plan.steps.len());
        let mut peak_workspace: u64 = 0;
        let mut uses_mx = false;
        // every mid-circuit measurement the schedule makes: the table register of each
        // measured step, measured out before its phase fixup runs (a Gidney AND-dagger
        // is not a mid-circuit measurement of the computation, and is not counted here)
        let mut measured_qubits: u128 = 0;
        for (idx, step) in plan.steps.iter().enumerate() {
            let (ands, rots, workspace) = merged_window_step_redef_cost(
                Self::redef_code(step.redefinition),
                addr_bits[idx],
                step.table_width_out,
                step.anf_and_nodes,
                step.anf_clean_uncompute,
                under_ctrl,
                under_adj,
            )
            .ok_or_else(|| {
                refuse(
                    "lookup_width_out_of_range",
                    format!(
                        "step {idx}: address {} bits, output {} bits",
                        addr_bits[idx], step.table_width_out
                    ),
                )
            })?;
            if matches!(
                step.redefinition,
                MergedRedefinition::MeasuredUnlookupPhaseFixup
            ) {
                uses_mx = true;
                measured_qubits = measured_qubits
                    .checked_add(u128::from(step.table_width_out))
                    .ok_or_else(|| refuse("cost_overflow", "measured qubits"))?;
            }
            let live = merged_window_step_live_q_checked(plan.persistent_q, workspace, 0)
                .ok_or_else(|| refuse("cost_overflow", format!("step {idx} live qubits")))?;
            if workspace > peak_workspace {
                peak_workspace = workspace;
            }
            step_ands.push(ands);
            step_rots.push(rots);
            step_live.push(live);
        }
        guards.push("forshor_kernel_merged_window::merged_window_step_redef_cost".into());
        guards.push("forshor_kernel_merged_window::merged_window_step_live_q_checked".into());

        let (and_pairs, rotations, peak_live_q) =
            merged_window_schedule_cost_checked(&step_ands, &step_rots, &step_live)
                .ok_or_else(|| refuse("cost_overflow", "schedule accumulation"))?;
        guards.push("forshor_kernel_merged_window::merged_window_schedule_cost_checked".into());

        let total_t = and_pairs
            .checked_mul(4)
            .ok_or_else(|| refuse("cost_overflow", "T count of the schedule"))?;

        let widest_out = plan
            .steps
            .iter()
            .map(|s| s.table_width_out)
            .max()
            .unwrap_or(1);
        let widest_addr = addr_bits.iter().copied().max().unwrap_or(1);
        let all_clean = plan.steps.iter().all(|s| s.leaves_clean_after);

        let context = ContextAlgebra {
            supports_coherent_control: !uses_mx,
            global_phase_exact: true,
            supports_adjoint: !uses_mx,
            uses_midcircuit_mx: uses_mx,
            // the fixup applies whatever phase f(x) the measured outcomes produce, which
            // is non-linear in general: a GF(2)-linear verifier cannot cover it, the
            // all-2^m symbolic one does
            phase_verifier: if uses_mx {
                PhaseVerifierKind::F2SymbolicAll2M
            } else {
                PhaseVerifierKind::None
            },
        };
        let ancilla = AncillaDiscipline {
            clean_peak: peak_workspace,
            clean_disjoint: peak_workspace,
            dirty_borrowed: 0,
            catalytic_resident: 0,
            measured_scratch: if uses_mx { peak_workspace } else { 0 },
            restoration_verified: all_clean,
        };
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
        let cost = CostAlgebra {
            and_pairs,
            toffoli_ccx: 0,
            t_single: 0,
            rotations,
            t_rot_num: "0".to_string(),
            t_rot_den: "1".to_string(),
            clifford_1q: 0,
            clifford_2q: 0,
            meas_mx: measured_qubits,
            live_q: peak_live_q,
            disjoint_q: peak_live_q,
            forward_extent_q: peak_live_q,
            c_post: "UNPRICED".to_string(),
            bases,
        };
        let ty = SubroutineTy {
            domain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "addr".to_string(),
                    encoding: RegisterEncoding::Unsigned { width: widest_addr },
                    width: widest_addr,
                    polarity: WirePolarity::Input,
                }],
            },
            codomain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "table".to_string(),
                    encoding: RegisterEncoding::Unsigned { width: widest_out },
                    width: widest_out,
                    polarity: WirePolarity::Output,
                }],
            },
            context,
            ancilla,
            error: ErrorChannel::exact_zero(),
            cost,
            cert: AssuranceCert {
                // refused above when it is above the ceiling, never silently lowered
                grade: req.claimed_assurance,
                ceiling: MERGED_WINDOW_CEILING,
                used_fallback: false,
                kernel_crate: "forshor-kernel-merged-window".to_string(),
                binding_sha256: sha256_hex(MERGED_WINDOW_IMPL_REV.as_bytes()),
            },
        };
        ty.validate()?;
        let bytes = serde_json::to_vec(&ty).expect("SubroutineTy serialization is infallible");
        let cert = SubroutineCert {
            schema: SUBROUTINE_CERT_SCHEMA.to_string(),
            provider_id: MERGED_WINDOW_PROVIDER_ID.to_string(),
            implementation_rev: MERGED_WINDOW_IMPL_REV.to_string(),
            variant: MERGED_WINDOW_OPTION_ID.to_string(),
            ty,
            plan_sha256: sha256_hex(&bytes),
            notes: vec![
                format!("steps={}", plan.steps.len()),
                format!("and_pairs={and_pairs}"),
                format!("t={total_t}"),
                format!("peak_live_q={peak_live_q}"),
                format!(
                    "under_coherent_control={under_ctrl} (derived from the readout)"
                ),
            ],
        };
        Ok(MergedWindowReport {
            cert,
            and_pairs,
            total_t,
            peak_live_q,
            per_step_and_pairs: step_ands,
            verus_guards: guards,
        })
    }
}

impl QromLookupProvider for MergedWindowProvider {
    fn lookup_provider_id(&self) -> &'static str {
        MERGED_WINDOW_PROVIDER_ID
    }

    fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal> {
        self.evaluate_detailed(req).map(|r| r.cert)
    }
}

impl UnlookupPhaseFixupProvider for MergedWindowProvider {
    fn unlookup_provider_id(&self) -> &'static str {
        MERGED_WINDOW_PROVIDER_ID
    }

    /// Erase one merged table, priced as the circuit it builds:
    ///   - the coherent inverse of the unary load: `2^c - 2` AND pairs over the `c - 1`
    ///     qubits of the iteration path, admissible under coherent control;
    ///   - a measured unlookup: the table register is measured out, and the phase fixup
    ///     holds the low half of the address one-hot (`2^(c/2)` qubits) while it iterates
    ///     the high half over it, `2^(c/2) + 2^((c+1)/2) - 4` AND pairs over
    ///     `2^(c/2) + (c+1)/2 - 1` qubits. Never under coherent control or the adjoint.
    fn evaluate_unlookup(&self, req: &UnlookupRequest) -> Result<SubroutineCert, Refusal> {
        let measured = match req.variant {
            UnlookupVariant::CoherentUnaryAdjoint => false,
            UnlookupVariant::MeasuredGeneralSplit => true,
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
        if req.claimed_assurance > MERGED_WINDOW_CEILING {
            return Err(refuse(
                "lookup_assurance_promotion",
                format!("claimed {:?}, ceiling {:?}", req.claimed_assurance, MERGED_WINDOW_CEILING),
            ));
        }
        // every erase acts on the table register: it is live while a coherent erase runs,
        // and a measured erase measures it out. Its width is part of the circuit, so it is
        // declared for both variants, never assumed.
        let table_width = match req.table_width_out {
            Some(w) if w >= 1 => w,
            _ => {
                return Err(refuse(
                    "lookup_erase_width_missing",
                    format!("erasing a table over {} address bits", req.addr_bits),
                ))
            }
        };
        let measured_width = if measured { table_width } else { 0u64 };
        let ands = merged_window_unlookup_ands(measured, req.addr_bits, under_ctrl, req.under_adjoint)
            .ok_or_else(|| {
                if measured && (under_ctrl || req.under_adjoint) {
                    refuse(
                        "measure_under_control",
                        "the erase measures its scratch register",
                    )
                } else {
                    refuse(
                        "lookup_width_out_of_range",
                        format!("address of {} bits", req.addr_bits),
                    )
                }
            })?;
        // the ancilla peak of that same circuit, from the same kernel
        let workspace_q = merged_window_unlookup_workspace_q(measured, req.addr_bits)
            .ok_or_else(|| {
                refuse(
                    "lookup_width_out_of_range",
                    format!("address of {} bits", req.addr_bits),
                )
            })?;
        // live qubits at the busiest instant, from the kernel: the address, the table
        // register and the erase's workspace -- but a measured erase drops the table
        // register before its fixup allocates anything, so there it is the larger of the
        // two, never their sum
        let live_q = merged_window_unlookup_live_q(measured, req.addr_bits, table_width)
            .ok_or_else(|| {
                refuse(
                    "lookup_width_out_of_range",
                    format!(
                        "address of {} bits, table register of {table_width} bits",
                        req.addr_bits
                    ),
                )
            })?;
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
                    encoding: RegisterEncoding::Unsigned {
                        width: req.addr_bits,
                    },
                    width: req.addr_bits,
                    polarity: WirePolarity::Input,
                }],
            },
            codomain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "erased".to_string(),
                    encoding: RegisterEncoding::Unsigned {
                        width: req.addr_bits,
                    },
                    width: req.addr_bits,
                    polarity: WirePolarity::InPlace,
                }],
            },
            context: ContextAlgebra {
                supports_coherent_control: !measured,
                global_phase_exact: true,
                supports_adjoint: !measured,
                uses_midcircuit_mx: measured,
                // an arbitrary, generally non-linear f(x): see the lookup cert above
                phase_verifier: if measured {
                    PhaseVerifierKind::F2SymbolicAll2M
                } else {
                    PhaseVerifierKind::None
                },
            },
            ancilla: AncillaDiscipline {
                clean_peak: workspace_q,
                clean_disjoint: workspace_q,
                dirty_borrowed: 0,
                catalytic_resident: 0,
                measured_scratch: if measured { workspace_q } else { 0 },
                restoration_verified: true,
            },
            error: ErrorChannel::exact_zero(),
            cost: CostAlgebra {
                and_pairs: u128::from(ands),
                toffoli_ccx: 0,
                t_single: 0,
                rotations: 0,
                t_rot_num: "0".to_string(),
                t_rot_den: "1".to_string(),
                clifford_1q: 0,
                clifford_2q: 0,
                // the mid-circuit measurement is of the table register, once
                meas_mx: u128::from(measured_width),
                live_q,
                disjoint_q: live_q,
                forward_extent_q: live_q,
                c_post: "UNPRICED".to_string(),
                bases,
            },
            cert: AssuranceCert {
                // refused above when it is above the ceiling, never silently lowered
                grade: req.claimed_assurance,
                ceiling: MERGED_WINDOW_CEILING,
                used_fallback: false,
                kernel_crate: "forshor-kernel-merged-window".to_string(),
                binding_sha256: sha256_hex(MERGED_WINDOW_IMPL_REV.as_bytes()),
            },
        };
        ty.validate()?;
        let bytes = serde_json::to_vec(&ty).expect("SubroutineTy serialization is infallible");
        Ok(SubroutineCert {
            schema: SUBROUTINE_CERT_SCHEMA.to_string(),
            provider_id: MERGED_WINDOW_PROVIDER_ID.to_string(),
            implementation_rev: MERGED_WINDOW_IMPL_REV.to_string(),
            variant: format!("{MERGED_WINDOW_OPTION_ID}.erase"),
            ty,
            plan_sha256: sha256_hex(&bytes),
            notes: vec![
                format!("and_pairs={ands}"),
                format!("workspace_q={workspace_q}"),
                format!("measured={measured}"),
                format!("under_coherent_control={under_ctrl} (derived from the readout)"),
            ],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_kernel_merged_window::{unary_iteration_ands, unary_iteration_workspace_q};
    use forshor_components::{
        MergedRedefinition, MergedSlice, MergedStep, MergedWindowPlan, QromLookupProvider,
        QromLookupRequest, QromLookupVariant, TableFamily, TableShape, UnlookupPhaseFixupProvider,
        UnlookupRequest, UnlookupVariant,
    };
    use forshor_schema::{AssuranceGrade, ReadoutTopology, RefusalClass};

    const SEMI: ReadoutTopology = ReadoutTopology::SemiclassicalSequential { control_wires: 1 };
    const COHERENT: ReadoutTopology = ReadoutTopology::Coherent;

    fn slice(register_id: u64, lo_bit: u64, hi_bit: u64) -> MergedSlice {
        MergedSlice {
            register_id,
            lo_bit,
            hi_bit,
        }
    }

    fn step(target: u64, slices: Vec<MergedSlice>, w_out: u64) -> MergedStep {
        MergedStep {
            target_register_id: target,
            slices,
            table_width_out: w_out,
            requires_clean_target_before: true,
            leaves_clean_after: true,
            redefinition: MergedRedefinition::CoherentQrom,
            anf_and_nodes: 0,
            anf_clean_uncompute: true,
        }
    }

    fn plan(steps: Vec<MergedStep>) -> MergedWindowPlan {
        MergedWindowPlan {
            max_register_id: 16,
            persistent_q: 64,
            steps,
        }
    }

    fn request(c: u64, plan: MergedWindowPlan, readout: ReadoutTopology) -> QromLookupRequest {
        QromLookupRequest {
            variant: QromLookupVariant::MergedWindow,
            shape: TableShape {
                addr_bits: c,
                n1: None,
                num_lanes: 1,
                lane_width: 8,
                skip_prefix_bits: 0,
                swap_c: None,
                cross_nnz: None,
                family: TableFamily::UnaryShared,
                target_table_sha256: None,
            },
            require_coherent_control: false,
            require_adjoint: false,
            claimed_assurance: AssuranceGrade::S3,
            readout,
            merged: Some(plan),
        }
    }

    /// One step whose merged address is two slices of widths `c - 2` and `2`.
    fn one_step(c: u64, w_out: u64) -> MergedWindowPlan {
        plan(vec![step(
            1,
            vec![slice(2, 0, c - 2), slice(3, 5, 7)],
            w_out,
        )])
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

    fn erase_request(
        variant: UnlookupVariant,
        addr_bits: u64,
        readout: ReadoutTopology,
    ) -> UnlookupRequest {
        UnlookupRequest {
            variant,
            addr_bits,
            n1: None,
            require_coherent_control: false,
            handles_const_term_under_ctrl: false,
            claimed_assurance: AssuranceGrade::S3,
            readout,
            under_adjoint: false,
            table_width_out: Some(8),
        }
    }

    fn code_of(c: u64, p: MergedWindowPlan, r: ReadoutTopology) -> (String, RefusalClass) {
        let err = MergedWindowProvider::new()
            .evaluate_qrom_lookup(&request(c, p, r))
            .expect_err("expected a refusal");
        (err.code.clone(), err.class)
    }

    // ---------------------------------------------------------------- pricing

    /// The merged lookup is priced as the circuit it builds: a unary table load over the
    /// merged `c`-bit address (`2^c - 2` AND pairs) and the erase that runs it again.
    #[test]
    fn merged_prices_the_unary_load_and_its_inverse() {
        for c in [4u64, 8, 12] {
            let rep = MergedWindowProvider::new()
                .evaluate_detailed(&request(c, one_step(c, 8), SEMI))
                .expect("merged lookup prices");
            // one unary-iteration load (2^c - 2 ANDs) and its coherent inverse
            let expected = 2u128 * ((1u128 << c) - 2);
            assert_eq!(rep.and_pairs, expected, "c = {c}");
            assert_eq!(rep.total_t, 4 * expected, "c = {c}");
            // peak = persistent + iteration scratch (c - 1) + the table register
            assert_eq!(rep.peak_live_q, 64 + (c - 1) + 8, "c = {c}");
            assert_eq!(rep.cert.ty.cost.and_pairs, expected);
            assert_eq!(rep.cert.ty.cost.live_q, 64 + (c - 1) + 8);
        }
    }

    /// Parity with the circuit oracle: every count this option serves is the count
    /// `oracle/sim/lookup.py` executed, read from the fixture the oracle wrote.
    #[test]
    fn lookup_oracle_parity() {
        let prov = MergedWindowProvider::new();
        for c in [4u64, 8, 12] {
            // the coherent arm: the load and the erase that returns the register to |0>
            let rep = prov
                .evaluate_detailed(&request(c, one_step(c, 8), SEMI))
                .expect("coherent merged lookup");
            assert_eq!(rep.and_pairs, oracle(&format!("coherent_{c}")), "coherent c = {c}");
            assert_eq!(rep.total_t, 4 * rep.and_pairs);
            assert_eq!(
                rep.peak_live_q,
                64 + oracle(&format!("coherent_workspace_{c}")) as u64,
                "coherent workspace c = {c}"
            );

            // the measured arm, at every width
            let mut p = one_step(c, 8);
            p.steps[0].redefinition = MergedRedefinition::MeasuredUnlookupPhaseFixup;
            let rep = prov
                .evaluate_detailed(&request(c, p, SEMI))
                .expect("measured merged lookup");
            assert_eq!(rep.and_pairs, oracle(&format!("measured_{c}")), "measured c = {c}");
            assert_eq!(
                rep.peak_live_q,
                64 + oracle(&format!("measured_workspace_{c}")) as u64,
                "measured workspace c = {c}"
            );

            // and both erases on their own
            let coh = prov
                .evaluate_unlookup(&erase_request(UnlookupVariant::CoherentUnaryAdjoint, c, COHERENT))
                .expect("coherent erase");
            assert_eq!(coh.ty.cost.and_pairs, oracle(&format!("coherent_erase_{c}")));
            assert_eq!(
                u128::from(coh.ty.ancilla.clean_peak),
                oracle(&format!("coherent_erase_workspace_{c}"))
            );
            assert_eq!(
                u128::from(coh.ty.cost.live_q),
                oracle(&format!("coherent_erase_live_{c}")),
                "coherent erase live c = {c}"
            );
            let meas = prov
                .evaluate_unlookup(&erase_request(UnlookupVariant::MeasuredGeneralSplit, c, SEMI))
                .expect("measured erase");
            assert_eq!(meas.ty.cost.and_pairs, oracle(&format!("measured_erase_{c}")));
            assert_eq!(
                u128::from(meas.ty.ancilla.clean_peak),
                oracle(&format!("measured_erase_workspace_{c}"))
            );
            assert_eq!(
                u128::from(meas.ty.cost.live_q),
                oracle(&format!("measured_erase_live_{c}")),
                "measured erase live c = {c}"
            );
        }
    }

    /// One pricer per concept: the unary iteration the `unary_shared` family and every
    /// merged step share. The numbers are pinned here and cross-checked against the
    /// counts the oracle executed, so neither side can drift alone.
    #[test]
    fn the_one_unary_iteration_pricer_is_the_built_circuit() {
        for (a, measured_ands, coherent_ands, path) in
            [(4u64, 14u64, 28u64, 3u64), (8, 254, 508, 7)]
        {
            // the load alone, and the load followed by the reload that erases it
            assert_eq!(unary_iteration_ands(a, false), Some(measured_ands), "a = {a}");
            assert_eq!(unary_iteration_ands(a, true), Some(coherent_ands), "a = {a}");
            assert_eq!(unary_iteration_workspace_q(a), Some(path), "a = {a}");
            // the same numbers the circuit oracle executed
            assert_eq!(u128::from(measured_ands), oracle(&format!("coherent_erase_{a}")));
            assert_eq!(u128::from(coherent_ands), oracle(&format!("coherent_{a}")));
            assert_eq!(u128::from(path), oracle(&format!("coherent_erase_workspace_{a}")));
            // 2^a - 2, never 2^a - a - 1: the root split is Clifford, the rest are ANDs
            assert_eq!(measured_ands, (1u64 << a) - 2);
            assert_eq!(coherent_ands, (1u64 << (a + 1)) - 4);
        }
        assert_eq!(unary_iteration_ands(0, true), None);
        assert_eq!(unary_iteration_ands(28, true), None);
    }

    #[test]
    fn window_27_accepted() {
        let rep = MergedWindowProvider::new()
            .evaluate_detailed(&request(27, one_step(27, 8), SEMI))
            .expect("c = 27 prices");
        assert_eq!(rep.and_pairs, 2 * ((1u128 << 27) - 2));
        assert_eq!(MAX_TABLE_IN_BITS, 27);
    }

    #[test]
    fn window_28_refused() {
        let (code, class) = code_of(28, one_step(28, 8), SEMI);
        assert_eq!(code, "lookup_width_out_of_range");
        assert_eq!(class, RefusalClass::Limit);
    }

    /// Several steps: the AND pairs add, the peak is the max over steps, never the sum.
    #[test]
    fn schedule_adds_ands_and_takes_the_max_peak() {
        let p = plan(vec![
            step(1, vec![slice(2, 0, 4)], 8),
            step(4, vec![slice(3, 0, 4)], 32),
        ]);
        let rep = MergedWindowProvider::new()
            .evaluate_detailed(&request(4, p, SEMI))
            .expect("schedule prices");
        let per_step = 2u128 * ((1u128 << 4) - 2);
        assert_eq!(rep.and_pairs, 2 * per_step);
        assert_eq!(rep.per_step_and_pairs, vec![per_step as u64; 2]);
        // the peak is the widest step's workspace on top of the persistent register,
        // never the sum of the two steps
        assert_eq!(rep.peak_live_q, 64 + (4 - 1) + 32);
    }

    // ------------------------------------------------- measurement discipline

    #[test]
    fn measured_redefinition_under_coherent_readout_refused() {
        let mut p = one_step(8, 8);
        p.steps[0].redefinition = MergedRedefinition::MeasuredUnlookupPhaseFixup;
        let (code, class) = code_of(8, p, COHERENT);
        assert_eq!(code, "measure_under_control");
        assert_eq!(class, RefusalClass::Rejection);
    }

    #[test]
    fn measured_unlookup_under_coherent_readout_refused() {
        let err = MergedWindowProvider::new()
            .evaluate_unlookup(&erase_request(
                UnlookupVariant::MeasuredGeneralSplit,
                8,
                COHERENT,
            ))
            .expect_err("measured unlookup is not admissible under coherent control");
        assert_eq!(err.code, "measure_under_control");
    }

    #[test]
    fn measured_redefinition_under_adjoint_refused() {
        let mut p = one_step(8, 8);
        p.steps[0].redefinition = MergedRedefinition::MeasuredUnlookupPhaseFixup;
        let mut req = request(8, p, SEMI);
        req.require_adjoint = true;
        let err = MergedWindowProvider::new()
            .evaluate_qrom_lookup(&req)
            .expect_err("adjoint forbids a measured unlookup");
        assert_eq!(err.code, "measure_under_control");
    }

    /// Under a semiclassical readout the measured redefinition is admissible and priced
    /// as its own circuit: the `2^c - 2` load ANDs plus the measured erase's
    /// `2^(c/2) + 2^((c+1)/2) - 4`.
    #[test]
    fn measured_redefinition_under_semiclassical_readout_prices() {
        let mut p = one_step(8, 8);
        p.steps[0].redefinition = MergedRedefinition::MeasuredUnlookupPhaseFixup;
        let rep = MergedWindowProvider::new()
            .evaluate_detailed(&request(8, p, SEMI))
            .expect("measured redefinition prices");
        // the load (2^8 - 2) plus the measured erase's two half-address loads
        assert_eq!(rep.and_pairs, ((1u128 << 8) - 2) + ((1u128 << 4) + (1u128 << 4) - 4));
        assert!(rep.cert.ty.context.uses_midcircuit_mx);
        assert!(!rep.cert.ty.context.supports_coherent_control);
    }

    // ------------------------------------------------- aliasing & reg-id range

    #[test]
    fn slice_aliasing_the_step_target_refused() {
        let p = plan(vec![step(1, vec![slice(1, 0, 8)], 8)]);
        let (code, class) = code_of(8, p, SEMI);
        assert_eq!(code, "lookup_register_alias");
        assert_eq!(class, RefusalClass::Rejection);
    }

    #[test]
    fn slice_aliasing_a_prior_step_target_refused() {
        let p = plan(vec![
            step(5, vec![slice(2, 0, 8)], 8),
            step(1, vec![slice(5, 0, 8)], 8),
        ]);
        let (code, _) = code_of(8, p, SEMI);
        assert_eq!(code, "lookup_register_alias");
    }

    #[test]
    fn register_id_zero_refused() {
        let p = plan(vec![step(1, vec![slice(0, 0, 8)], 8)]);
        let (code, class) = code_of(8, p, SEMI);
        assert_eq!(code, "lookup_register_id_range");
        assert_eq!(class, RefusalClass::Rejection);
    }

    #[test]
    fn register_id_past_the_declared_maximum_refused() {
        let p = plan(vec![step(1, vec![slice(17, 0, 8)], 8)]);
        let (code, _) = code_of(8, p, SEMI);
        assert_eq!(code, "lookup_register_id_range");
    }

    // ------------------------------------------------------------ dirty reuse

    #[test]
    fn reusing_a_dirty_target_refused() {
        let mut p = plan(vec![
            step(1, vec![slice(2, 0, 8)], 8),
            step(1, vec![slice(3, 0, 8)], 8),
        ]);
        p.steps[0].leaves_clean_after = false;
        let (code, _) = code_of(8, p, SEMI);
        assert_eq!(code, "lookup_dirty_reuse");
    }

    #[test]
    fn a_coherent_schedule_leaving_a_register_dirty_refused() {
        let mut p = one_step(8, 8);
        p.steps[0].leaves_clean_after = false;
        p.steps[0].requires_clean_target_before = false;
        let (code, _) = code_of(8, p, COHERENT);
        assert_eq!(code, "lookup_dirty_exit_under_control");
    }

    // ------------------------------------------------------- the bit partition

    #[test]
    fn overlapping_slices_refused() {
        let p = plan(vec![step(1, vec![slice(2, 0, 6), slice(2, 4, 10)], 8)]);
        let (code, _) = code_of(12, p, SEMI);
        assert_eq!(code, "lookup_bit_overlap");
    }

    #[test]
    fn slices_that_do_not_cover_the_address_refused() {
        let p = plan(vec![step(1, vec![slice(2, 0, 4)], 8)]);
        let (code, _) = code_of(8, p, SEMI);
        assert_eq!(code, "lookup_bit_uncovered");
    }

    // ------------------------------------------- derived coherent control only

    #[test]
    fn declaring_coherent_control_refused() {
        let mut req = request(8, one_step(8, 8), SEMI);
        req.require_coherent_control = true;
        let err = MergedWindowProvider::new()
            .evaluate_qrom_lookup(&req)
            .expect_err("coherent control is derived from the readout");
        assert_eq!(err.code, "coherent_control_declared");
        assert!(err.reason.contains("readout"), "{}", err.reason);
    }

    #[test]
    fn coherent_readout_marks_the_cert_controlled_without_any_declaration() {
        let rep = MergedWindowProvider::new()
            .evaluate_detailed(&request(8, one_step(8, 8), COHERENT))
            .expect("coherent merged lookup prices");
        assert!(rep.cert.ty.context.supports_coherent_control);
        assert!(!rep.cert.ty.context.uses_midcircuit_mx);
    }

    // -------------------------------------------------------------- unlookup

    #[test]
    fn unlookup_variants_price_their_own_circuits() {
        let p = MergedWindowProvider::new();
        let coherent = p
            .evaluate_unlookup(&erase_request(UnlookupVariant::CoherentUnaryAdjoint, 8, COHERENT))
            .expect("adjoint unlookup prices");
        assert_eq!(coherent.ty.cost.and_pairs, (1u128 << 8) - 2);
        // the coherent erase holds the iteration path, c - 1 qubits
        assert_eq!(coherent.ty.ancilla.clean_peak, 7);
        // the address, the table register still holding its value, and the path
        assert_eq!(coherent.ty.cost.live_q, 8 + 8 + 7);
        assert_eq!(coherent.ty.cost.meas_mx, 0);

        let measured = p
            .evaluate_unlookup(&erase_request(UnlookupVariant::MeasuredGeneralSplit, 8, SEMI))
            .expect("measured unlookup prices");
        assert_eq!(measured.ty.cost.and_pairs, (1u128 << 4) + (1u128 << 4) - 4);
        // the low half held one-hot, plus the high half's path
        assert_eq!(measured.ty.ancilla.clean_peak, (1 << 4) + 4 - 1);
        // the table register is measured out before the fixup allocates: the larger of
        // the two, 8 + max(8, 19) = 27, never 8 + 19 + 8
        assert_eq!(measured.ty.cost.live_q, 8 + 19);
        // the mid-circuit measurement is the table register, not one per AND
        assert_eq!(measured.ty.cost.meas_mx, 8);

        for (variant, readout) in [
            (UnlookupVariant::MeasuredGeneralSplit, SEMI),
            (UnlookupVariant::CoherentUnaryAdjoint, COHERENT),
        ] {
            let no_width = p.evaluate_unlookup(&UnlookupRequest {
                table_width_out: None,
                ..erase_request(variant, 8, readout)
            });
            assert_eq!(
                no_width.expect_err("every erase declares the register it acts on").code,
                "lookup_erase_width_missing",
                "{variant:?}"
            );
        }
    }

    // ------------------------------------------------------------- the rules

    // ------------------------------------------- families this option never prices

    #[test]
    fn a_table_family_whose_cost_follows_the_modulus_is_refused() {
        for family in [
            TableFamily::SelectiveSkip,
            TableFamily::ExhaustiveTruthTable,
            TableFamily::UnverifiedExternalModel,
        ] {
            let mut req = request(8, one_step(8, 8), SEMI);
            req.shape.family = family;
            req.shape.target_table_sha256 = Some("a".repeat(64));
            let err = MergedWindowProvider::new()
                .evaluate_qrom_lookup(&req)
                .expect_err("an N-dependent family prices nowhere");
            assert_eq!(err.code, "anf_n_dependent", "family {}", family.as_str());
            assert_eq!(err.class, RefusalClass::Rejection);
            // the same wording as the ANF option: one concept, one fix
            for named in [
                "rolling_anf",
                "bilinear_anf",
                "packed_zero_tail",
                "select_swap",
                "unary_shared",
            ] {
                assert!(err.reason.contains(named), "{}", err.reason);
            }
        }
        // and the N-independent families still price
        for family in TableFamily::N_INDEPENDENT {
            let mut req = request(8, one_step(8, 8), SEMI);
            req.shape.family = family;
            assert!(
                MergedWindowProvider::new().evaluate_qrom_lookup(&req).is_ok(),
                "{} should price",
                family.as_str()
            );
        }
    }

    #[test]
    fn a_malformed_table_digest_is_refused_before_anything_is_priced() {
        for bad in ["", "ABCD", &"a".repeat(63), &"g".repeat(64)] {
            let mut req = request(8, one_step(8, 8), SEMI);
            req.shape.target_table_sha256 = Some(bad.to_string());
            let err = MergedWindowProvider::new()
                .evaluate_qrom_lookup(&req)
                .expect_err("a digest is read well enough to refuse it honestly");
            assert_eq!(err.code, "table_digest_malformed", "digest {bad:?}");
        }
    }

    /// This crate builds no monomial DAG, so it never bills one: an `anf_and_nodes` the
    /// caller asserts (0 by default, which would price a step at no T at all) is refused.
    #[test]
    fn an_anf_redefinition_is_refused_rather_than_billed_from_the_request() {
        for nodes in [0u64, 7, 4096] {
            let mut p = one_step(8, 8);
            p.steps[0].redefinition = MergedRedefinition::AnfRedef;
            p.steps[0].anf_and_nodes = nodes;
            let (code, class) = code_of(8, p, SEMI);
            assert_eq!(code, "anf_redef_not_built_here", "nodes = {nodes}");
            assert_eq!(class, RefusalClass::Rejection);
            assert!(row("anf_redef_not_built_here")
                .fix
                .contains("full.modexp.windowed.lookup.anf"));
        }
    }

    // --------------------------------------------------------- assurance claims

    #[test]
    fn an_assurance_claim_above_the_ceiling_is_refused_not_clamped() {
        for grade in [AssuranceGrade::S4, AssuranceGrade::S5] {
            let mut req = request(8, one_step(8, 8), SEMI);
            req.claimed_assurance = grade;
            let err = MergedWindowProvider::new()
                .evaluate_qrom_lookup(&req)
                .expect_err("a promotion is refused, never lowered in silence");
            assert_eq!(err.code, "lookup_assurance_promotion", "{grade:?}");

            let mut er = erase_request(UnlookupVariant::CoherentUnaryAdjoint, 8, COHERENT);
            er.claimed_assurance = grade;
            assert_eq!(
                MergedWindowProvider::new()
                    .evaluate_unlookup(&er)
                    .expect_err("the erase refuses it too")
                    .code,
                "lookup_assurance_promotion"
            );
        }
        // at or below the ceiling the grade is the claim, carried through untouched
        for grade in [AssuranceGrade::S0, AssuranceGrade::S3] {
            let mut req = request(8, one_step(8, 8), SEMI);
            req.claimed_assurance = grade;
            let cert = MergedWindowProvider::new()
                .evaluate_qrom_lookup(&req)
                .expect("a claim at or below the ceiling prices");
            assert_eq!(cert.ty.cert.grade, grade);
            assert_eq!(cert.ty.cert.ceiling, MERGED_WINDOW_CEILING);
        }
    }

    // ------------------------------------------------------------- the rules

    /// Every code this crate can emit, gathered from the code itself rather than a list
    /// kept by hand: a refusal that is not declared would be a row the rules table misses.
    #[test]
    fn every_refusal_this_crate_emits_is_declared() {
        let whole = include_str!("lib.rs");
        // the pricing code only: the tests below name codes too
        let src = &whole[..whole.find("#[cfg(test)]").expect("a test module")];
        let mut emitted: Vec<String> = Vec::new();
        for (idx, _) in src.match_indices("refuse(") {
            let rest = &src[idx + "refuse(".len()..];
            let arg = rest.trim_start();
            let code = if let Some(q) = arg.strip_prefix('"') {
                q[..q.find('"').expect("a closing quote")].to_string()
            } else {
                // a shared constant: resolve the two this crate uses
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
        assert!(emitted.len() >= 13, "found only {emitted:?}");
        for code in &emitted {
            assert!(
                REFUSAL_ROWS.iter().any(|r| &r.code == code),
                "undeclared refusal code {code}"
            );
        }
        // and nothing is declared that the pricing code cannot reach: the liveness codes
        // are refused through a mapping table, so look for the literal as well
        for r in REFUSAL_ROWS {
            let reachable = emitted.iter().any(|c| c == r.code)
                || src.contains(&format!("\"{}\"", r.code));
            assert!(reachable, "declared but never emitted: {}", r.code);
        }
    }

    #[test]
    fn no_clamping_arithmetic_on_the_pricing_path() {
        let banned = concat!("satur", "ating_");  // the clamping family of methods
        assert!(!include_str!("lib.rs").contains(banned));
    }
}
