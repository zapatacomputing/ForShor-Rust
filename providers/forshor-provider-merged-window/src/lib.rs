//! Layer-2 Isolated Leaf Provider for Merged Windowing Schedules.
//!
//! Implements `WindowScheduleSlot` backed LIVE by the standalone Layer-1 Verus kernel
//! `forshor-kernel-merged-window`:
//!   - `merged_window_liveness_and_aliasing_check` (control-propagation rule, target-register rule)
//!   - `merged_window_bit_partition_check` (pairwise slice disjointness & width partition)
//!   - `merged_window_b6_offset_to_trimmed_checked` (`offset_to_trimmed_adapter` + zero bad-tail)
//!   - `merged_window_step_redef_cost` & `merged_window_step_live_q_checked`
//!   - `merged_window_schedule_cost_checked` (overflow-checked totals & `max_step Q_live(step)`)
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64` floats, ZERO sibling-provider dependencies.
//!   - Strict math-first `(Z/NZ)^x` order-finding framing.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use forshor_components::{
    validate_window_schedule_contract, validate_window_schedule_request,
    LookupEncodingEvalRequest, LookupEncodingSlot, WindowScheduleEvalOutput,
    WindowScheduleEvalRequest, WindowScheduleSlot, SUBROUTINE_CERT_SCHEMA,
};
use forshor_kernel_merged_window::{
    merged_window_b6_offset_to_trimmed_checked, merged_window_bit_partition_check,
    merged_window_liveness_and_aliasing_check, merged_window_schedule_cost_checked,
    merged_window_step_live_q_checked, merged_window_step_redef_cost,
    LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL, LIVENESS_ERR_DIRTY_REUSE,
    LIVENESS_ERR_MEASURE_UNDER_CONTROL, LIVENESS_ERR_REGISTER_ALIAS, LIVENESS_ERR_REG_ID_RANGE,
    LIVENESS_OK, PARTITION_ERR_OVERLAP, PARTITION_OK, REDEF_ANF_REDEF, REDEF_COHERENT_QROM,
    REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP,
};
use forshor_schema::{
    AncillaDiscipline, AnfEncodingSpec, AnfUncomputeMode, AssuranceCert, AssuranceGrade,
    ContextAlgebra, CostAlgebra, CostBasis, ErrorChannel, MergedWindowOutputEncoding, MetricBasis,
    MetricBasisVec, OffsetBiasMode, PhaseVerifierKind, RedefinitionCostMode, Refusal, RefusalClass,
    RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy, WirePolarity,
};

pub const MERGED_WINDOW_PROVIDER_ID: &str = "forshor/provider-merged-window@1.0.0";
pub const MERGED_WINDOW_IMPL_REV: &str = "verus_merged_window_v1";

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

/// Optional (`offset_to_trimmed_adapter` + optional `disjoint_reserve_allocator`) configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct B6OffsetToTrimmedConfig {
    pub offset_bits: u64,
    pub w_trim: u64,
    pub bad_tail_count: u64,
    pub uses_disjoint_reserve: bool,
}

/// Rich evaluation output carrying the trait-compliant `WindowScheduleEvalOutput`
/// plus exact trimmed-output bridge deltas and Verus kernel audit trail.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedWindowDetailedOutput {
    pub output: WindowScheduleEvalOutput,
    pub persistent_q: u64,
    pub peak_workspace_q: u64,
    pub b6_bridge_applied: bool,
    pub b6_delta_q: u64,
    pub b6_delta_t: u64,
    pub total_t_per_shot: u128,
    pub verus_guards_invoked: Vec<String>,
}

/// Isolated Layer-2 `WindowScheduleSlot` provider backed live by `forshor-kernel-merged-window`.
#[derive(Clone, Copy, Debug, Default)]
pub struct MergedWindowProvider;

impl MergedWindowProvider {
    pub const fn new() -> Self {
        Self
    }

    fn map_redef_mode(mode: RedefinitionCostMode) -> u8 {
        match mode {
            RedefinitionCostMode::CoherentQromRedef => REDEF_COHERENT_QROM,
            RedefinitionCostMode::MeasuredUnlookupPhaseFixup => REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP,
            RedefinitionCostMode::AnfRedef => REDEF_ANF_REDEF,
        }
    }

    /// Evaluate a merged-window schedule through ALL live Layer-1 Verus kernel checks
    /// (control-propagation rule, target-register rule, bit-partition disjointness, optional `offset_to_trimmed_adapter`,
    /// per-step redefinition AND/workspace billing, and schedule peak-live-Q accumulation).
    pub fn evaluate_detailed(
        &self,
        req: &WindowScheduleEvalRequest,
        lookup_slot: Option<&dyn LookupEncodingSlot>,
        b6_cfg: Option<B6OffsetToTrimmedConfig>,
        anf_and_nodes_override: Option<u64>,
    ) -> Result<MergedWindowDetailedOutput, Refusal> {
        self.evaluate_detailed_with_anf_specs(
            req,
            lookup_slot,
            None,
            b6_cfg,
            anf_and_nodes_override,
        )
    }

    /// Evaluate a merged-window schedule with optional attested `anf_encoding_id -> AnfEncodingSpec`
    /// definitions invoked live via `lookup_slot.evaluate_lookup_encoding(...)`.
    ///
    /// Anti-promotion: any `AnfRedef` step without a live attested `AnfEncodingSpec`
    /// evaluated through `lookup_slot` is strictly capped at `S2/MODEL` (NEVER `S5/EXACT`),
    /// and `"anf_and_nodes": 0` is strictly refused for non-linear lookup tables.
    pub fn evaluate_detailed_with_anf_specs(
        &self,
        req: &WindowScheduleEvalRequest,
        lookup_slot: Option<&dyn LookupEncodingSlot>,
        anf_specs: Option<&BTreeMap<String, AnfEncodingSpec>>,
        b6_cfg: Option<B6OffsetToTrimmedConfig>,
        anf_and_nodes_override: Option<u64>,
    ) -> Result<MergedWindowDetailedOutput, Refusal> {
        validate_window_schedule_request(req, lookup_slot.is_some())?;

        let sched = &req.schedule;
        let n_steps = sched.steps.len();
        let mut guards: Vec<String> = Vec::new();

        // 1. Live Verus control-propagation rule + target-register rule liveness, register-ID range & non-aliasing check.
        let mut target_regs = Vec::with_capacity(n_steps);
        let mut redef_modes = Vec::with_capacity(n_steps);
        let mut req_clean = Vec::with_capacity(n_steps);
        let mut leaves_clean = Vec::with_capacity(n_steps);
        let mut slice_counts = Vec::with_capacity(n_steps);
        let mut slice_reg_ids = Vec::new();

        for step in &sched.steps {
            target_regs.push(step.target_register_id);
            redef_modes.push(Self::map_redef_mode(step.redefinition_cost_mode));
            req_clean.push(step.req_clean_before);
            leaves_clean.push(step.leaves_clean_after);
            slice_counts.push(step.slices.len() as u64);
            for sl in &step.slices {
                slice_reg_ids.push(sl.register_id);
            }
        }

        let effective_ctrl = req.under_coherent_control || sched.under_coherent_control;
        let effective_adj = req.under_adjoint || sched.under_adjoint;
        let live_code = merged_window_liveness_and_aliasing_check(
            &target_regs,
            &redef_modes,
            &req_clean,
            &leaves_clean,
            &slice_counts,
            &slice_reg_ids,
            sched.max_register_id,
            effective_ctrl,
            effective_adj,
        );
        guards.push("forshor_kernel_merged_window::merged_window_liveness_and_aliasing_check".into());
        if live_code != LIVENESS_OK {
            let (code, detail) = match live_code {
                LIVENESS_ERR_MEASURE_UNDER_CONTROL => (
                    "E:measure-under-control",
                    "Verus coherent-control propagation refusal: measured_unlookup_phase_fixup forbidden under coherent control or adjoint",
                ),
                LIVENESS_ERR_REG_ID_RANGE => (
                    "E:merged-window-reg-id-range",
                    "Verus target-cleanliness refusal: register_id outside 1..=max_register_id (zero silent clamping)",
                ),
                LIVENESS_ERR_REGISTER_ALIAS => (
                    "E:merged-window-register-alias",
                    "Verus target-cleanliness refusal: slice register aliases current or prior target register",
                ),
                LIVENESS_ERR_DIRTY_REUSE => (
                    "E:merged-window-dirty-reuse",
                    "Verus target-cleanliness refusal: step requires clean target register left dirty by prior step",
                ),
                LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL => (
                    "E:dirty-garbage-leak",
                    "Verus target-cleanliness refusal: coherent/adjoint schedule exits with dirty target register",
                ),
                _ => (
                    "E:merged-window-limit",
                    "Verus merged-window schedule input bounds violated",
                ),
            };
            return Err(Refusal::new(code, RefusalClass::Rejection, detail));
        }

        // 2. Live Verus bit-partition check per step (pairwise disjointness + exact table_width_in coverage).
        for step in &sched.steps {
            let mut per_reg: BTreeMap<u64, Vec<(u64, u64)>> = BTreeMap::new();
            let mut packed_lo = Vec::with_capacity(step.slices.len());
            let mut packed_hi = Vec::with_capacity(step.slices.len());
            let mut cursor: u64 = 0;

            for sl in &step.slices {
                let w = sl.width()?;
                packed_lo.push(cursor);
                cursor = cursor.checked_add(w).ok_or_else(|| {
                    Refusal::new(
                        "E:merged-window-limit",
                        RefusalClass::Limit,
                        "merged-window slice width sum overflow",
                    )
                })?;
                packed_hi.push(cursor);
                per_reg
                    .entry(sl.register_id)
                    .or_default()
                    .push((sl.bit_lo, sl.bit_hi));
            }

            let pack_code =
                merged_window_bit_partition_check(step.table_width_in, &packed_lo, &packed_hi);
            if pack_code != PARTITION_OK {
                return Err(Refusal::new(
                    "E:merged-window-slice-invalid",
                    RefusalClass::Rejection,
                    format!(
                        "Verus bit-partition check failed on step {} (code={pack_code})",
                        step.step_id
                    ),
                ));
            }

            for (rid, mut spans) in per_reg {
                spans.sort_unstable();
                let max_hi = spans.iter().map(|&(_, hi)| hi).max().unwrap_or(0);
                let mut part_lo = Vec::with_capacity(spans.len() * 2 + 1);
                let mut part_hi = Vec::with_capacity(spans.len() * 2 + 1);
                let mut prev: u64 = 0;
                for &(lo, hi) in &spans {
                    if lo > prev {
                        part_lo.push(prev);
                        part_hi.push(lo);
                    }
                    part_lo.push(lo);
                    part_hi.push(hi);
                    if hi > prev {
                        prev = hi;
                    }
                }
                let pcode = merged_window_bit_partition_check(max_hi, &part_lo, &part_hi);
                if pcode != PARTITION_OK {
                    let err_code = if pcode == PARTITION_ERR_OVERLAP {
                        "E:merged-window-slice-overlap"
                    } else {
                        "E:merged-window-slice-invalid"
                    };
                    return Err(Refusal::new(
                        err_code,
                        RefusalClass::Rejection,
                        format!(
                            "Verus bit-partition disjointness failed on step {} register {} (code={pcode})",
                            step.step_id, rid
                        ),
                    ));
                }
            }
        }
        guards.push("forshor_kernel_merged_window::merged_window_bit_partition_check".into());

        // 3. Optional `offset_to_trimmed_adapter` (+ optional `disjoint_reserve_allocator`) check.
        let (b6_applied, b6_delta_q, b6_delta_t) = if let Some(cfg) = b6_cfg {
            let Some((dq, dt)) = merged_window_b6_offset_to_trimmed_checked(
                cfg.offset_bits,
                cfg.w_trim,
                cfg.bad_tail_count,
                cfg.uses_disjoint_reserve,
            ) else {
                let code = if cfg.bad_tail_count != 0 {
                    "E:correlated-windows-require-trimmed"
                } else {
                    "E:merged-window-limit"
                };
                return Err(Refusal::new(
                    code,
                    RefusalClass::Rejection,
                    format!(
                        "Verus offset_to_trimmed_adapter refused (offset_bits={}, w_trim={}, bad_tail_count={})",
                        cfg.offset_bits, cfg.w_trim, cfg.bad_tail_count
                    ),
                ));
            };
            guards.push(
                "forshor_kernel_merged_window::merged_window_b6_offset_to_trimmed_checked".into(),
            );
            (true, dq, dt)
        } else {
            (false, 0u64, 0u64)
        };

        // 4. Per-step redefinition AND/workspace costs & live-qubit checks via Verus kernel.
        let persistent_q = sched
            .total_exponent_bits
            .checked_add(sched.total_operand_bits)
            .ok_or_else(|| {
                Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "persistent_q overflow adding exponent + operand widths",
                )
            })?;

        let mut step_ands = Vec::with_capacity(n_steps);
        let mut step_rots = Vec::with_capacity(n_steps);
        let mut step_live_qs = Vec::with_capacity(n_steps);
        let mut dirty_targets: BTreeMap<u64, u64> = BTreeMap::new();
        let mut peak_workspace_q: u64 = 0;
        let mut uses_mx = false;
        let mut max_out_w: u64 = 0;
        let mut effective_ceiling = AssuranceGrade::S5;
        let mut effective_basis = CostBasis::Exact;

        for step in &sched.steps {
            if step.table_width_out > max_out_w {
                max_out_w = step.table_width_out;
            }
            if step.redefinition_cost_mode == RedefinitionCostMode::MeasuredUnlookupPhaseFixup {
                uses_mx = true;
            }
            let step_ctrl = effective_ctrl || step.under_coherent_control;
            let mode_u8 = Self::map_redef_mode(step.redefinition_cost_mode);
            let (anf_ands, anf_clean_uncompute, extra_anf_anc_q) =
                if step.redefinition_cost_mode == RedefinitionCostMode::AnfRedef {
                    let enc_id = step.anf_encoding_id.as_deref().unwrap_or("");
                    if let (Some(slot), Some(spec)) =
                        (lookup_slot, anf_specs.and_then(|m| m.get(enc_id)))
                    {
                        if u64::from(spec.input_bits) != step.table_width_in
                            || u64::from(spec.output_bits) != step.table_width_out
                        {
                            return Err(Refusal::new(
                                "E:anf-param-range",
                                RefusalClass::Rejection,
                                format!(
                                    "step {} AnfRedef encoding `{enc_id}` dimensions ({} -> {}) disagree with step ({} -> {})",
                                    step.step_id,
                                    spec.input_bits,
                                    spec.output_bits,
                                    step.table_width_in,
                                    step.table_width_out
                                ),
                            ));
                        }
                        if spec.algebraic_degree >= 2 && spec.declared_and_nodes == 0 {
                            return Err(Refusal::new(
                                "E:anf-cl10-and-separation",
                                RefusalClass::Rejection,
                                format!(
                                    "step {} AnfRedef encoding `{enc_id}` has degree {} >= 2 with 0 AND nodes",
                                    step.step_id, spec.algebraic_degree
                                ),
                            ));
                        }
                        let (spec_ceil, spec_basis) = spec.honest_ceiling();
                        if spec_ceil.rank() < effective_ceiling.rank() {
                            effective_ceiling = spec_ceil;
                        }
                        effective_basis = CostBasis::weakest(effective_basis, spec_basis);
                        let anf_req = LookupEncodingEvalRequest {
                            spec: spec.clone(),
                            persistent_q,
                            under_coherent_control: step_ctrl,
                            under_adjoint: effective_adj,
                            claimed_assurance: req.claimed_assurance.min(spec_ceil),
                        };
                        let anf_out = slot.evaluate_lookup_encoding(&anf_req)?;
                        let cert_ceil = anf_out.cert.ty.cert.ceiling;
                        if cert_ceil.rank() < effective_ceiling.rank() {
                            effective_ceiling = cert_ceil;
                        }
                        let clean_uncomp =
                            spec.uncompute_mode == AnfUncomputeMode::CleanReversibleBennett;
                        if !clean_uncomp {
                            uses_mx = true;
                        }
                        let extra_anc = anf_out
                            .clean_ancilla_peak
                            .saturating_sub(anf_out.and_nodes);
                        (anf_out.and_nodes, clean_uncomp, extra_anc)
                    } else {
                        // fail closed: Unattested AnfRedef (no live verified AnfEncodingSpec):
                        // NEVER allow zero AND nodes (non-linear table lookup), and NEVER
                        // certify above S2/MODEL!
                        let raw_ands = anf_and_nodes_override.unwrap_or(step.table_width_in);
                        if raw_ands == 0 {
                            return Err(Refusal::new(
                                "E:anf-cl10-and-separation",
                                RefusalClass::Rejection,
                                format!(
                                    "anti-promotion refusal: step {} AnfRedef cannot bill 0 AND nodes on untrusted override",
                                    step.step_id
                                ),
                            ));
                        }
                        if AssuranceGrade::S2.rank() < effective_ceiling.rank() {
                            effective_ceiling = AssuranceGrade::S2;
                        }
                        effective_basis = CostBasis::weakest(effective_basis, CostBasis::Model);
                        (raw_ands, step.leaves_clean_after, 0u64)
                    }
                } else {
                    (0u64, true, 0u64)
                };

            let Some((ands_i, rots_i, ws_i)) = merged_window_step_redef_cost(
                mode_u8,
                step.table_width_in,
                step.table_width_out,
                anf_ands,
                anf_clean_uncompute,
                step_ctrl,
                effective_adj,
            ) else {
                return Err(Refusal::new(
                    "E:measure-under-control",
                    RefusalClass::Rejection,
                    format!(
                        "Verus merged_window_step_redef_cost refused step {}",
                        step.step_id
                    ),
                ));
            };

            // soundness check: Include still-dirty target registers from prior steps in concurrent live_q!
            let mut concurrent_dirty_q: u64 = 0;
            for (&rid, &dirty_w) in &dirty_targets {
                let add_w = if rid == step.target_register_id {
                    dirty_w.saturating_sub(step.table_width_out)
                } else {
                    dirty_w
                };
                concurrent_dirty_q = concurrent_dirty_q.checked_add(add_w).ok_or_else(|| {
                    Refusal::new(
                        "E:cost-qubit-invariant",
                        RefusalClass::Limit,
                        "concurrent dirty target width overflow",
                    )
                })?;
            }
            let total_ws_i = ws_i
                .checked_add(extra_anf_anc_q)
                .and_then(|v| v.checked_add(concurrent_dirty_q))
                .ok_or_else(|| {
                    Refusal::new(
                        "E:cost-qubit-invariant",
                        RefusalClass::Limit,
                        "step concurrent workspace overflow",
                    )
                })?;
            let Some(live_i) =
                merged_window_step_live_q_checked(persistent_q, total_ws_i, b6_delta_q)
            else {
                return Err(Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "Verus step live_q overflow",
                ));
            };
            if total_ws_i > peak_workspace_q {
                peak_workspace_q = total_ws_i;
            }
            if step.leaves_clean_after {
                dirty_targets.remove(&step.target_register_id);
            } else {
                let entry = dirty_targets.entry(step.target_register_id).or_insert(0);
                if step.table_width_out > *entry {
                    *entry = step.table_width_out;
                }
            }
            step_ands.push(ands_i);
            step_rots.push(rots_i);
            step_live_qs.push(live_i);
        }
        guards.push("forshor_kernel_merged_window::merged_window_step_redef_cost".into());
        guards.push("forshor_kernel_merged_window::merged_window_step_live_q_checked".into());

        // fail closed: Honest anti-promotion meet-semilattice check!
        if req.claimed_assurance.rank() > effective_ceiling.rank() {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                format!(
                    "claimed_assurance {} exceeds honest merged-window ceiling {} (basis={})",
                    req.claimed_assurance.as_str(),
                    effective_ceiling.as_str(),
                    effective_basis.as_str()
                ),
            ));
        }

        // 5. Schedule accumulation via Verus kernel (`peak_live_q == max_step Q_live(step)`).
        let Some((total_redef_ands, total_redef_rots, peak_live_q)) =
            merged_window_schedule_cost_checked(&step_ands, &step_rots, &step_live_qs)
        else {
            return Err(Refusal::new(
                "E:merged-window-limit",
                RefusalClass::Limit,
                "Verus merged_window_schedule_cost_checked refused schedule",
            ));
        };
        guards.push("forshor_kernel_merged_window::merged_window_schedule_cost_checked".into());

        // Charge the trimmed-output adapter T-cost cleanly (`b6_delta_t = 4 * w_trim + 8 = 4 * (w_trim + 2)` AND units).
        let b6_and_units = u128::from(b6_delta_t / 4);
        let total_and_pairs = total_redef_ands.checked_add(b6_and_units).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "total_and_pairs overflow adding trimmed-output adapter",
            )
        })?;
        let total_t_per_shot = total_and_pairs.checked_mul(4).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "total_t_per_shot overflow",
            )
        })?;

        let all_clean = {
            let mut reg_clean: BTreeMap<u64, bool> = BTreeMap::new();
            for step in &sched.steps {
                reg_clean.insert(step.target_register_id, step.leaves_clean_after);
            }
            reg_clean.values().all(|&c| c)
        };

        let out_enc = match sched
            .steps
            .last()
            .map(|s| s.output_encoding)
            .unwrap_or(MergedWindowOutputEncoding::TrimmedUnsigned)
        {
            MergedWindowOutputEncoding::Unsigned => RegisterEncoding::Unsigned { width: max_out_w },
            MergedWindowOutputEncoding::CanonicalMod => RegisterEncoding::CanonicalMod {
                modulus_bits: max_out_w,
            },
            MergedWindowOutputEncoding::OffsetUnsigned => RegisterEncoding::OffsetUnsigned {
                width: max_out_w,
                modulus_bits: max_out_w,
                bias_mode: OffsetBiasMode::CenteredUnsigned,
            },
            MergedWindowOutputEncoding::TrimmedUnsigned => RegisterEncoding::TrimmedUnsigned {
                ell: max_out_w,
                width: max_out_w,
            },
        };

        let clean_peak = peak_workspace_q
            .checked_add(b6_delta_q)
            .ok_or_else(|| {
                Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "clean_peak overflow",
                )
            })?;
        let disjoint_q = peak_live_q;
        let clifford_2q = total_and_pairs.saturating_mul(2);

        let binding_sha = sha256_hex(
            serde_json::to_string(sched)
                .unwrap_or_default()
                .as_bytes(),
        );

        let ty = SubroutineTy {
            domain: RegisterSig {
                pins: vec![
                    RegisterPin {
                        name: "exponent".to_string(),
                        encoding: RegisterEncoding::Unsigned {
                            width: sched.total_exponent_bits,
                        },
                        width: sched.total_exponent_bits,
                        polarity: WirePolarity::Input,
                    },
                    RegisterPin {
                        name: "operand".to_string(),
                        encoding: RegisterEncoding::CanonicalMod {
                            modulus_bits: sched.total_operand_bits,
                        },
                        width: sched.total_operand_bits,
                        polarity: WirePolarity::InPlace,
                    },
                ],
            },
            codomain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "window_target".to_string(),
                    encoding: out_enc,
                    width: max_out_w,
                    polarity: WirePolarity::Output,
                }],
            },
            context: ContextAlgebra {
                supports_coherent_control: !uses_mx && all_clean,
                global_phase_exact: true,
                supports_adjoint: !uses_mx && all_clean,
                uses_midcircuit_mx: uses_mx,
                phase_verifier: if uses_mx {
                    PhaseVerifierKind::F2SymbolicAll2M
                } else {
                    PhaseVerifierKind::None
                },
            },
            ancilla: AncillaDiscipline {
                clean_peak,
                clean_disjoint: clean_peak,
                dirty_borrowed: 0,
                catalytic_resident: 0,
                measured_scratch: if uses_mx { max_out_w } else { 0 },
                restoration_verified: all_clean && effective_basis != CostBasis::Model,
            },
            error: ErrorChannel::exact_zero(),
            cost: CostAlgebra {
                and_pairs: total_and_pairs,
                toffoli_ccx: 0,
                t_single: 0,
                rotations: total_redef_rots,
                t_rot_num: "0".to_string(),
                t_rot_den: "1".to_string(),
                clifford_1q: 0,
                clifford_2q,
                meas_mx: if uses_mx { n_steps as u128 } else { 0 },
                live_q: peak_live_q,
                disjoint_q,
                forward_extent_q: peak_live_q,
                c_post: "UNPRICED".to_string(),
                bases: MetricBasisVec {
                    t_arith: MetricBasis::Basis(effective_basis),
                    t_rot: if total_redef_rots == 0 {
                        MetricBasis::Unpriced
                    } else {
                        MetricBasis::Basis(effective_basis)
                    },
                    live_q: MetricBasis::Basis(effective_basis),
                    disjoint_q: MetricBasis::Basis(effective_basis),
                    clifford_2q: MetricBasis::Basis(effective_basis),
                    err: MetricBasis::Basis(effective_basis),
                    p_keep: MetricBasis::Basis(effective_basis),
                    c_post: MetricBasis::Unpriced,
                },
            },
            cert: AssuranceCert {
                grade: req.claimed_assurance,
                ceiling: effective_ceiling,
                used_fallback: false,
                kernel_crate: "forshor-kernel-merged-window".to_string(),
                binding_sha256: binding_sha.clone(),
            },
        };
        ty.validate()?;

        let plan_sha = sha256_hex(&serde_json::to_vec(&ty).expect("SubroutineTy serializes"));
        let mut notes = vec![format!("basis={}", effective_basis.as_str())];
        if b6_applied {
            notes.push(format!(
                "B6_offset_to_trimmed_adapter:delta_q=+{b6_delta_q},delta_t=+{b6_delta_t}"
            ));
        }

        let output = WindowScheduleEvalOutput {
            provider_id: MERGED_WINDOW_PROVIDER_ID.to_string(),
            step_count: n_steps as u64,
            peak_live_q,
            disjoint_q,
            total_redef_and_pairs: total_and_pairs,
            total_redef_rotations: total_redef_rots,
            all_targets_clean_on_exit: all_clean,
            cert: SubroutineCert {
                schema: SUBROUTINE_CERT_SCHEMA.to_string(),
                provider_id: MERGED_WINDOW_PROVIDER_ID.to_string(),
                implementation_rev: MERGED_WINDOW_IMPL_REV.to_string(),
                variant: if b6_applied {
                    "merged_window_b6_trimmed".to_string()
                } else {
                    "merged_window".to_string()
                },
                ty,
                plan_sha256: plan_sha,
                notes,
            },
        };
        validate_window_schedule_contract(req, &output, lookup_slot.is_some())?;

        Ok(MergedWindowDetailedOutput {
            output,
            persistent_q,
            peak_workspace_q,
            b6_bridge_applied: b6_applied,
            b6_delta_q,
            b6_delta_t,
            total_t_per_shot,
            verus_guards_invoked: guards,
        })
    }
}

impl WindowScheduleSlot for MergedWindowProvider {
    fn slot_id(&self) -> &'static str {
        "forshor-provider-merged-window"
    }

    fn evaluate_window_schedule(
        &self,
        req: &WindowScheduleEvalRequest,
        lookup_slot: Option<&dyn LookupEncodingSlot>,
    ) -> Result<WindowScheduleEvalOutput, Refusal> {
        self.evaluate_detailed(req, lookup_slot, None, None)
            .map(|d| d.output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{
        MergedBitSlice, MergedWindowScheduleSpec, MergedWindowStep, MERGED_WINDOW_SCHEMA,
    };

    fn sample_coherent_req() -> WindowScheduleEvalRequest {
        WindowScheduleEvalRequest {
            schedule: MergedWindowScheduleSpec {
                schema: MERGED_WINDOW_SCHEMA.to_string(),
                total_exponent_bits: 4096,
                total_operand_bits: 2048,
                base_count: 1,
                max_register_id: 8,
                under_coherent_control: true,
                under_adjoint: false,
                correlated_windows: true,
                claimed_assurance: AssuranceGrade::S5,
                steps: vec![
                    MergedWindowStep {
                        step_id: 0,
                        target_register_id: 3,
                        slices: vec![
                            MergedBitSlice {
                                register_id: 1,
                                bit_lo: 0,
                                bit_hi: 4,
                            },
                            MergedBitSlice {
                                register_id: 2,
                                bit_lo: 0,
                                bit_hi: 4,
                            },
                        ],
                        table_width_in: 8,
                        table_width_out: 2048,
                        req_clean_before: true,
                        leaves_clean_after: true,
                        under_coherent_control: true,
                        redefinition_cost_mode: RedefinitionCostMode::CoherentQromRedef,
                        output_encoding: MergedWindowOutputEncoding::TrimmedUnsigned,
                        anf_encoding_id: None,
                    },
                    MergedWindowStep {
                        step_id: 1,
                        target_register_id: 3,
                        slices: vec![
                            MergedBitSlice {
                                register_id: 1,
                                bit_lo: 4,
                                bit_hi: 8,
                            },
                            MergedBitSlice {
                                register_id: 2,
                                bit_lo: 4,
                                bit_hi: 8,
                            },
                        ],
                        table_width_in: 8,
                        table_width_out: 2048,
                        req_clean_before: true,
                        leaves_clean_after: true,
                        under_coherent_control: true,
                        redefinition_cost_mode: RedefinitionCostMode::CoherentQromRedef,
                        output_encoding: MergedWindowOutputEncoding::TrimmedUnsigned,
                        anf_encoding_id: None,
                    },
                ],
            },
            under_coherent_control: true,
            under_adjoint: false,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn pc_a1_and_b6_verus_backed_provider_passes() {
        let p = MergedWindowProvider::new();
        let req = sample_coherent_req();
        let out = p.evaluate_window_schedule(&req, None).unwrap();
        assert_eq!(out.step_count, 2);
        // Each coherent QROM step: 2 * (2^8 - 1) = 510 ANDs => 2 steps = 1020 ANDs.
        assert_eq!(out.total_redef_and_pairs, 1020);
        // persistent = 4096 + 2048 = 6144; step_ws = 8 + 2048 = 2056 => live_q = 8200.
        assert_eq!(out.peak_live_q, 8200);
        assert!(out.all_targets_clean_on_exit);

        // offset_to_trimmed_adapter (+2 Q, +(4*16 + 8)=72 T => +18 AND units)
        let det = p
            .evaluate_detailed(
                &req,
                None,
                Some(B6OffsetToTrimmedConfig {
                    offset_bits: 8,
                    w_trim: 16,
                    bad_tail_count: 0,
                    uses_disjoint_reserve: false,
                }),
                None,
            )
            .unwrap();
        assert_eq!(det.b6_delta_q, 2);
        assert_eq!(det.b6_delta_t, 72);
        assert_eq!(det.output.peak_live_q, 8202);
        assert_eq!(det.output.total_redef_and_pairs, 1038);
    }

    #[test]
    fn nc_a1_cl05_cl06_b6_refused_fail_closed() {
        let p = MergedWindowProvider::new();
        let mut cl05 = sample_coherent_req();
        cl05.schedule.steps[0].redefinition_cost_mode =
            RedefinitionCostMode::MeasuredUnlookupPhaseFixup;
        assert_eq!(
            p.evaluate_window_schedule(&cl05, None).unwrap_err().code,
            "E:measure-under-control"
        );

        let mut alias = sample_coherent_req();
        alias.schedule.steps[0].slices[0].register_id = 3;
        assert_eq!(
            p.evaluate_window_schedule(&alias, None).unwrap_err().code,
            "E:merged-window-register-alias"
        );

        let mut dirty = sample_coherent_req();
        dirty.schedule.steps[0].leaves_clean_after = false;
        assert_eq!(
            p.evaluate_window_schedule(&dirty, None).unwrap_err().code,
            "E:merged-window-dirty-reuse"
        );

        let req = sample_coherent_req();
        let bad_b6 = p.evaluate_detailed(
            &req,
            None,
            Some(B6OffsetToTrimmedConfig {
                offset_bits: 8,
                w_trim: 16,
                bad_tail_count: 1,
                uses_disjoint_reserve: false,
            }),
            None,
        );
        assert_eq!(
            bad_b6.unwrap_err().code,
            "E:correlated-windows-require-trimmed"
        );
    }

    #[test]
    fn nc_l1_c02_h03_anf_redef_anti_promotion_zero_override_adjoint_alias_and_dirty_live_q() {
        use forshor_components::{LookupEncodingEvalOutput, LookupEncodingSlot};

        struct DummyLookup;
        impl LookupEncodingSlot for DummyLookup {
            fn slot_id(&self) -> &'static str {
                "dummy_lookup"
            }
            fn evaluate_lookup_encoding(
                &self,
                _req: &LookupEncodingEvalRequest,
            ) -> Result<LookupEncodingEvalOutput, Refusal> {
                Err(Refusal::new(
                    "E:provider-unknown",
                    RefusalClass::Unsupported,
                    "dummy",
                ))
            }
        }

        // soundness check: Verus kernel forbids non-clean ANF under coherent control or adjoint!
        assert!(merged_window_step_redef_cost(REDEF_ANF_REDEF, 8, 64, 10, false, true, false).is_none());
        assert!(merged_window_step_redef_cost(REDEF_ANF_REDEF, 8, 64, 10, false, false, true).is_none());
        assert!(merged_window_step_redef_cost(REDEF_ANF_REDEF, 8, 64, 10, true, true, false).is_some());

        // soundness check: Verus kernel catches future-target aliasing (p > s) under adjoint!
        assert_eq!(
            merged_window_liveness_and_aliasing_check(
                &[3, 4],
                &[REDEF_COHERENT_QROM, REDEF_COHERENT_QROM],
                &[true, true],
                &[true, true],
                &[1, 1],
                &[4, 1],
                8,
                false,
                true,
            ),
            LIVENESS_ERR_REGISTER_ALIAS
        );

        let p = MergedWindowProvider::new();
        let dummy = DummyLookup;

        // negative control: Untrusted anf_and_nodes=0 MUST be refused!
        let mut anf_req = sample_coherent_req();
        anf_req.schedule.steps.truncate(1);
        anf_req.schedule.steps[0].redefinition_cost_mode = RedefinitionCostMode::AnfRedef;
        anf_req.schedule.steps[0].anf_encoding_id = Some("nonexistent_table".into());
        assert_eq!(
            p.evaluate_detailed(&anf_req, Some(&dummy), None, Some(0))
                .unwrap_err()
                .code,
            "E:anf-cl10-and-separation"
        );

        // negative control: Unattested AnfRedef claiming S5 MUST fail with E:assurance-promotion!
        assert_eq!(
            p.evaluate_detailed(&anf_req, Some(&dummy), None, Some(10))
                .unwrap_err()
                .code,
            "E:assurance-promotion"
        );
        assert_eq!(
            p.evaluate_detailed(&anf_req, Some(&dummy), None, None)
                .unwrap_err()
                .code,
            "E:assurance-promotion"
        );

        // Unattested AnfRedef honestly capped at S2/MODEL succeeds at S2!
        anf_req.schedule.claimed_assurance = AssuranceGrade::S2;
        anf_req.claimed_assurance = AssuranceGrade::S2;
        let det_s2 = p
            .evaluate_detailed(&anf_req, Some(&dummy), None, Some(10))
            .unwrap();
        assert_eq!(det_s2.output.cert.ty.cert.ceiling, AssuranceGrade::S2);
        assert_eq!(
            det_s2.output.cert.ty.cost.bases.t_arith,
            MetricBasis::Basis(CostBasis::Model)
        );

        // soundness check: Uncontrolled schedule leaving reg 3 dirty while writing reg 4 MUST include
        // dirty reg 3's 2048 qubits concurrently in step 1's live_q!
        let mut multi_dirty = sample_coherent_req();
        multi_dirty.under_coherent_control = false;
        multi_dirty.schedule.under_coherent_control = false;
        multi_dirty.schedule.claimed_assurance = AssuranceGrade::S2;
        multi_dirty.claimed_assurance = AssuranceGrade::S2;
        multi_dirty.schedule.steps[0].under_coherent_control = false;
        multi_dirty.schedule.steps[1].under_coherent_control = false;
        multi_dirty.schedule.steps[0].target_register_id = 3;
        multi_dirty.schedule.steps[0].leaves_clean_after = false;
        multi_dirty.schedule.steps[1].target_register_id = 4;
        multi_dirty.schedule.steps[1].leaves_clean_after = true;
        let det_dirty = p.evaluate_detailed(&multi_dirty, None, None, None).unwrap();
        // persistent = 6144; step 1 ws = 8 + 2048 = 2056; plus dirty reg 3 (+2048) => 10248!
        assert_eq!(det_dirty.output.peak_live_q, 6144 + 2056 + 2048);
    }
}
