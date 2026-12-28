//! Layer-0 Declarative Schema for Merged Windowing Schedules (trait
//! `forshor.merged_window/v1`).
//!
//! Enforces strict math-first order-finding invariants in `(Z/NZ)^*`:
//!   - control-propagation rule: explicit `under_coherent_control` propagation (NEVER silently
//!     defaulted `false`; `MeasuredUnlookupPhaseFixup` fails closed with
//!     `E:measure-under-control` under coherent control or `E:adjoint-of-measurement`
//!     under adjoint).
//!   - target-register rule: strict non-aliasing (`slice.register_id != step.target_register_id`,
//!     no prior-target aliasing, and no future-target aliasing under `under_adjoint`),
//!     zero silent clamping on `register_id` (`1..=max_register_id <= 65_536`),
//!     cross-step bit-slice disjointness aligned with the Verus kernel and Qualtran, and live per-register
//!     cleanliness state-machine checks for `req_clean_before`, `leaves_clean_after`,
//!     and clean exit under control.
//!   - correlated window schedules require trimmed output encoding
//!     (`E:correlated-windows-require-trimmed`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), 100% float-free exact integer
//! arithmetic, strict `#[serde(deny_unknown_fields)]` on every type.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::envelope::{AssuranceGrade, Refusal, RefusalClass};
use crate::ingress::pre_scan_json_object;

pub const MERGED_WINDOW_SCHEMA: &str = "forshor.merged_window/v1";
pub const MAX_MERGED_STEPS: usize = 65_536;
pub const MAX_SLICES_PER_STEP: usize = 64;
pub const MAX_TABLE_IN_BITS: u64 = 20;
pub const MAX_ANF_TABLE_IN_BITS: u64 = 32;
pub const MAX_TABLE_OUT_BITS: u64 = 65_536;
pub const MAX_REGISTER_ID: u64 = 65_536;

/// Table redefinition / unlookup cost regime for a merged-window step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RedefinitionCostMode {
    /// Clean reversible coherent QROM redefinition/unlookup (safe under coherent control).
    CoherentQromRedef,
    /// Measurement-based unlookup with F2 phase fixup (FORBIDDEN under coherent control/adjoint).
    MeasuredUnlookupPhaseFixup,
    /// Algebraic Normal Form (ANF) polynomial lookup/redefinition (delegated to `LookupEncodingSlot`).
    AnfRedef,
}

/// Output register domain encoding of a merged-window lookup step (correlated-window rule).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MergedWindowOutputEncoding {
    Unsigned,
    CanonicalMod,
    OffsetUnsigned,
    TrimmedUnsigned,
}

/// Disjoint bit slice `[bit_lo, bit_hi)` drawn from source register `register_id`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedBitSlice {
    pub register_id: u64,
    pub bit_lo: u64,
    pub bit_hi: u64,
}

impl MergedBitSlice {
    /// Width of the half-open slice `[bit_lo, bit_hi)`.
    pub fn width(&self) -> Result<u64, Refusal> {
        if self.bit_lo >= self.bit_hi {
            return Err(Refusal::new(
                "E:merged-window-slice-invalid",
                RefusalClass::Rejection,
                format!(
                    "MergedBitSlice on register {} requires bit_lo ({}) < bit_hi ({})",
                    self.register_id, self.bit_lo, self.bit_hi
                ),
            ));
        }
        Ok(self.bit_hi - self.bit_lo)
    }
}

/// One step in a merged-window schedule.
///
/// Note (control-propagation rule): `under_coherent_control` is an explicit REQUIRED field with NO
/// `#[serde(default)]` so callers can never silently drop into `false`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedWindowStep {
    pub step_id: u32,
    pub target_register_id: u64,
    pub slices: Vec<MergedBitSlice>,
    pub table_width_in: u64,
    pub table_width_out: u64,
    pub req_clean_before: bool,
    pub leaves_clean_after: bool,
    pub under_coherent_control: bool,
    pub redefinition_cost_mode: RedefinitionCostMode,
    pub output_encoding: MergedWindowOutputEncoding,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub anf_encoding_id: Option<String>,
}

/// Complete declarative merged-window schedule (`forshor.merged_window/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedWindowScheduleSpec {
    pub schema: String,
    pub total_exponent_bits: u64,
    pub total_operand_bits: u64,
    pub base_count: u64,
    pub max_register_id: u64,
    pub under_coherent_control: bool,
    pub under_adjoint: bool,
    pub correlated_windows: bool,
    pub claimed_assurance: AssuranceGrade,
    pub steps: Vec<MergedWindowStep>,
}

/// Verified structural summary emitted by `MergedWindowScheduleSpec::validate`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MergedWindowValidationSummary {
    pub step_count: usize,
    pub total_merged_address_bits: u64,
    pub max_table_in_bits: u64,
    pub max_table_out_bits: u64,
    pub touched_target_registers: BTreeSet<u64>,
    pub all_targets_clean_on_exit: bool,
}

impl MergedWindowScheduleSpec {
    /// Strict RFC-8259 fail-closed JSON ingress (rejects floats, duplicate keys,
    /// `$serde_json::private::*`, and unknown fields) followed by full validation.
    pub fn parse_json(raw: &str) -> Result<(Self, MergedWindowValidationSummary), Refusal> {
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
            Refusal::new(code, RefusalClass::Rejection, format!("merged_window parse error: {msg}"))
        })?;
        let summary = spec.validate()?;
        Ok((spec, summary))
    }

    /// Enforce every control-propagation rule, target-register rule, trimmed-output encoding, slice-disjointness, and cap invariant.
    pub fn validate(&self) -> Result<MergedWindowValidationSummary, Refusal> {
        if self.schema != MERGED_WINDOW_SCHEMA {
            return Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!(
                    "unsupported merged_window schema {:?}; expected {:?}",
                    self.schema, MERGED_WINDOW_SCHEMA
                ),
            ));
        }
        if self.total_exponent_bits == 0 || self.total_operand_bits == 0 || self.base_count == 0 {
            return Err(Refusal::new(
                "E:merged-window-limit",
                RefusalClass::Rejection,
                "total_exponent_bits, total_operand_bits, and base_count must all be >= 1",
            ));
        }
        if self.max_register_id == 0 || self.max_register_id > MAX_REGISTER_ID {
            return Err(Refusal::new(
                "E:merged-window-reg-id-range",
                RefusalClass::Limit,
                format!(
                    "max_register_id {} outside valid range 1..={}",
                    self.max_register_id, MAX_REGISTER_ID
                ),
            ));
        }
        if self.steps.is_empty() || self.steps.len() > MAX_MERGED_STEPS {
            return Err(Refusal::new(
                "E:merged-window-limit",
                RefusalClass::Limit,
                format!(
                    "merged_window steps length {} outside 1..={}",
                    self.steps.len(),
                    MAX_MERGED_STEPS
                ),
            ));
        }

        // target-register rule live cleanliness state machine: every register in 1..=max_register_id starts clean.
        // Pre-collect all target registers so `under_adjoint` enforces reverse-order (`p > s`) non-aliasing too.
        let all_targets: BTreeSet<u64> = self
            .steps
            .iter()
            .map(|s| s.target_register_id)
            .collect();
        let mut reg_clean: BTreeMap<u64, bool> = BTreeMap::new();
        let mut touched_targets: BTreeSet<u64> = BTreeSet::new();
        let mut schedule_reg_intervals: BTreeMap<u64, Vec<(u64, u64)>> = BTreeMap::new();
        let mut total_addr_bits: u64 = 0;
        let mut max_in_bits: u64 = 0;
        let mut max_out_bits: u64 = 0;

        for (idx, step) in self.steps.iter().enumerate() {
            if step.step_id as usize != idx {
                return Err(Refusal::new(
                    "E:merged-window-limit",
                    RefusalClass::Rejection,
                    format!(
                        "merged_window step_id {} must match sequential index {}",
                        step.step_id, idx
                    ),
                ));
            }

            // target-register rule: zero silent clamping on target_register_id!
            if step.target_register_id == 0 || step.target_register_id > self.max_register_id {
                return Err(Refusal::new(
                    "E:merged-window-reg-id-range",
                    RefusalClass::Rejection,
                    format!(
                        "step {} target_register_id {} outside 1..={} (zero silent clamping)",
                        step.step_id, step.target_register_id, self.max_register_id
                    ),
                ));
            }

            // control-propagation rule: enclosing coherent control MUST propagate to every step (never downgraded to false).
            if self.under_coherent_control && !step.under_coherent_control {
                return Err(Refusal::new(
                    "E:measure-under-control",
                    RefusalClass::Rejection,
                    format!(
                        "coherent-control propagation violation: step {} declares under_coherent_control=false inside coherent schedule",
                        step.step_id
                    ),
                ));
            }

            let effective_ctrl = self.under_coherent_control || step.under_coherent_control;
            if step.redefinition_cost_mode == RedefinitionCostMode::MeasuredUnlookupPhaseFixup {
                if effective_ctrl {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        format!(
                            "coherent-control propagation violation: step {} cannot use measured_unlookup_phase_fixup under coherent control",
                            step.step_id
                        ),
                    ));
                }
                if self.under_adjoint {
                    return Err(Refusal::new(
                        "E:adjoint-of-measurement",
                        RefusalClass::Rejection,
                        format!(
                            "step {} cannot use measured_unlookup_phase_fixup under unitary adjoint",
                            step.step_id
                        ),
                    ));
                }
            }

            if step.redefinition_cost_mode == RedefinitionCostMode::AnfRedef {
                match step.anf_encoding_id.as_deref() {
                    Some(id) if !id.trim().is_empty() => {}
                    _ => {
                        return Err(Refusal::new(
                            "E:parse-missing-field",
                            RefusalClass::Rejection,
                            format!(
                                "step {} uses anf_redef and requires non-empty anf_encoding_id",
                                step.step_id
                            ),
                        ));
                    }
                }
            }

            // Correlated windows require trimmed output encoding (never raw offset_unsigned).
            if self.correlated_windows
                && step.output_encoding == MergedWindowOutputEncoding::OffsetUnsigned
            {
                return Err(Refusal::new(
                    "E:correlated-windows-require-trimmed",
                    RefusalClass::Rejection,
                    format!(
                        "trimmed-output-encoding violation: step {} uses offset_unsigned under correlated_windows=true; apply offset_to_trimmed_adapter",
                        step.step_id
                    ),
                ));
            }

            let max_table_in = if step.redefinition_cost_mode == RedefinitionCostMode::AnfRedef {
                MAX_ANF_TABLE_IN_BITS
            } else {
                MAX_TABLE_IN_BITS
            };
            if step.table_width_in == 0 || step.table_width_in > max_table_in {
                return Err(Refusal::new(
                    "E:merged-window-limit",
                    RefusalClass::Limit,
                    format!(
                        "step {} table_width_in {} outside 1..={}",
                        step.step_id, step.table_width_in, max_table_in
                    ),
                ));
            }
            if step.table_width_out == 0 || step.table_width_out > MAX_TABLE_OUT_BITS {
                return Err(Refusal::new(
                    "E:merged-window-limit",
                    RefusalClass::Limit,
                    format!(
                        "step {} table_width_out {} outside 1..={}",
                        step.step_id, step.table_width_out, MAX_TABLE_OUT_BITS
                    ),
                ));
            }

            if step.slices.is_empty() || step.slices.len() > MAX_SLICES_PER_STEP {
                return Err(Refusal::new(
                    "E:merged-window-limit",
                    RefusalClass::Limit,
                    format!(
                        "step {} slice count {} outside 1..={}",
                        step.step_id,
                        step.slices.len(),
                        MAX_SLICES_PER_STEP
                    ),
                ));
            }

            // Check every slice for range, non-aliasing (target-register rule), and intra-step overlap.
            let mut per_reg_intervals: BTreeMap<u64, Vec<(u64, u64)>> = BTreeMap::new();
            let mut slice_width_sum: u64 = 0;

            for slice in &step.slices {
                if slice.register_id == 0 || slice.register_id > self.max_register_id {
                    return Err(Refusal::new(
                        "E:merged-window-reg-id-range",
                        RefusalClass::Rejection,
                        format!(
                            "step {} slice register_id {} outside 1..={} (zero silent clamping)",
                            step.step_id, slice.register_id, self.max_register_id
                        ),
                    ));
                }
                // target-register rule: strict source-target non-aliasing (current target, prior targets, AND future targets under adjoint)!
                if slice.register_id == step.target_register_id
                    || touched_targets.contains(&slice.register_id)
                    || (self.under_adjoint && all_targets.contains(&slice.register_id))
                {
                    return Err(Refusal::new(
                        "E:merged-window-register-alias",
                        RefusalClass::Rejection,
                        format!(
                            "target-cleanliness violation: step {} source slice register_id {} aliases a step target register",
                            step.step_id, slice.register_id
                        ),
                    ));
                }
                let w = slice.width()?;
                slice_width_sum = slice_width_sum.checked_add(w).ok_or_else(|| {
                    Refusal::new(
                        "E:merged-window-limit",
                        RefusalClass::Limit,
                        "slice width sum overflow",
                    )
                })?;
                per_reg_intervals
                    .entry(slice.register_id)
                    .or_default()
                    .push((slice.bit_lo, slice.bit_hi));
                schedule_reg_intervals
                    .entry(slice.register_id)
                    .or_default()
                    .push((slice.bit_lo, slice.bit_hi));
            }

            for (reg_id, mut intervals) in per_reg_intervals {
                intervals.sort_unstable();
                for pair in intervals.windows(2) {
                    if pair[0].1 > pair[1].0 {
                        return Err(Refusal::new(
                            "E:merged-window-slice-overlap",
                            RefusalClass::Rejection,
                            format!(
                                "step {} has overlapping slices [{}, {}) and [{}, {}) on register {}",
                                step.step_id, pair[0].0, pair[0].1, pair[1].0, pair[1].1, reg_id
                            ),
                        ));
                    }
                }
            }

            if slice_width_sum != step.table_width_in {
                return Err(Refusal::new(
                    "E:merged-window-slice-invalid",
                    RefusalClass::Rejection,
                    format!(
                        "step {} slice widths sum to {} != table_width_in {}",
                        step.step_id, slice_width_sum, step.table_width_in
                    ),
                ));
            }

            // target-register rule: live req_clean_before state machine check!
            let is_target_clean = *reg_clean.get(&step.target_register_id).unwrap_or(&true);
            if step.req_clean_before && !is_target_clean {
                return Err(Refusal::new(
                    "E:merged-window-dirty-reuse",
                    RefusalClass::Rejection,
                    format!(
                        "target-cleanliness violation: step {} requires clean target register {}, which was left dirty by a prior step",
                        step.step_id, step.target_register_id
                    ),
                ));
            }
            reg_clean.insert(step.target_register_id, step.leaves_clean_after);
            touched_targets.insert(step.target_register_id);

            total_addr_bits = total_addr_bits
                .checked_add(step.table_width_in)
                .ok_or_else(|| {
                    Refusal::new(
                        "E:merged-window-limit",
                        RefusalClass::Limit,
                        "total_merged_address_bits overflow",
                    )
                })?;
            if step.table_width_in > max_in_bits {
                max_in_bits = step.table_width_in;
            }
            if step.table_width_out > max_out_bits {
                max_out_bits = step.table_width_out;
            }
        }

        // Cross-step bit-slice disjointness across the schedule (aligned with Qualtran MergedWindowScheduleBloq).
        for (reg_id, mut intervals) in schedule_reg_intervals {
            intervals.sort_unstable();
            for pair in intervals.windows(2) {
                if pair[0].1 > pair[1].0 {
                    return Err(Refusal::new(
                        "E:merged-window-slice-overlap",
                        RefusalClass::Rejection,
                        format!(
                            "cross-step overlapping slices [{}, {}) and [{}, {}) on register {}",
                            pair[0].0, pair[0].1, pair[1].0, pair[1].1, reg_id
                        ),
                    ));
                }
            }
        }

        let all_clean = reg_clean.values().all(|&c| c);
        let any_coherent_ctrl = self.under_coherent_control
            || self.steps.iter().any(|s| s.under_coherent_control);
        if (any_coherent_ctrl || self.under_adjoint) && !all_clean {
            return Err(Refusal::new(
                "E:dirty-garbage-leak",
                RefusalClass::Rejection,
                "target-cleanliness violation: coherent or adjoint merged-window schedule exits with dirty target register(s)",
            ));
        }

        Ok(MergedWindowValidationSummary {
            step_count: self.steps.len(),
            total_merged_address_bits: total_addr_bits,
            max_table_in_bits: max_in_bits,
            max_table_out_bits: max_out_bits,
            touched_target_registers: touched_targets,
            all_targets_clean_on_exit: all_clean,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_coherent_schedule() -> MergedWindowScheduleSpec {
        MergedWindowScheduleSpec {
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
        }
    }

    #[test]
    fn pc_a1_valid_coherent_two_step_reused_target() {
        let sched = valid_coherent_schedule();
        let json = serde_json::to_string(&sched).unwrap();
        let (parsed, summary) = MergedWindowScheduleSpec::parse_json(&json).unwrap();
        assert_eq!(parsed, sched);
        assert_eq!(summary.step_count, 2);
        assert_eq!(summary.total_merged_address_bits, 16);
        assert!(summary.all_targets_clean_on_exit);
    }

    #[test]
    fn pc_a1_valid_semiclassical_measured_unlookup() {
        let mut sched = valid_coherent_schedule();
        sched.under_coherent_control = false;
        sched.correlated_windows = false;
        for s in &mut sched.steps {
            s.under_coherent_control = false;
            s.redefinition_cost_mode = RedefinitionCostMode::MeasuredUnlookupPhaseFixup;
            s.output_encoding = MergedWindowOutputEncoding::Unsigned;
        }
        assert!(sched.validate().is_ok());
    }

    #[test]
    fn nc_a1_cl05_refuses_measured_unlookup_under_coherent_control() {
        let mut sched = valid_coherent_schedule();
        sched.steps[0].redefinition_cost_mode = RedefinitionCostMode::MeasuredUnlookupPhaseFixup;
        let err = sched.validate().unwrap_err();
        assert_eq!(err.code, "E:measure-under-control");
    }

    #[test]
    fn nc_a1_cl05_refuses_step_downgrading_coherent_control() {
        let mut sched = valid_coherent_schedule();
        sched.steps[1].under_coherent_control = false;
        let err = sched.validate().unwrap_err();
        assert_eq!(err.code, "E:measure-under-control");
    }

    #[test]
    fn nc_a1_cl05_refuses_omitted_under_coherent_control_field() {
        let sched = valid_coherent_schedule();
        let mut val = serde_json::to_value(&sched).unwrap();
        val["steps"][0]
            .as_object_mut()
            .unwrap()
            .remove("under_coherent_control");
        let raw = serde_json::to_string(&val).unwrap();
        let err = MergedWindowScheduleSpec::parse_json(&raw).unwrap_err();
        assert_eq!(err.code, "E:parse-missing-field");
    }

    #[test]
    fn nc_a1_cl06_refuses_source_target_register_alias() {
        let mut sched = valid_coherent_schedule();
        sched.steps[0].slices[0].register_id = sched.steps[0].target_register_id;
        let err = sched.validate().unwrap_err();
        assert_eq!(err.code, "E:merged-window-register-alias");
    }

    #[test]
    fn nc_a1_cl06_refuses_out_of_range_reg_id_no_silent_clamp() {
        let mut sched = valid_coherent_schedule();
        sched.steps[0].target_register_id = 0;
        assert_eq!(
            sched.validate().unwrap_err().code,
            "E:merged-window-reg-id-range"
        );

        let mut sched2 = valid_coherent_schedule();
        sched2.steps[0].slices[0].register_id = 999;
        assert_eq!(
            sched2.validate().unwrap_err().code,
            "E:merged-window-reg-id-range"
        );
    }

    #[test]
    fn nc_a1_cl06_refuses_dirty_reuse_when_req_clean_before() {
        let mut sched = valid_coherent_schedule();
        sched.steps[0].leaves_clean_after = false;
        sched.steps[1].req_clean_before = true;
        let err = sched.validate().unwrap_err();
        assert_eq!(err.code, "E:merged-window-dirty-reuse");
    }

    #[test]
    fn nc_a1_cl06_refuses_dirty_exit_under_coherent_control() {
        let mut sched = valid_coherent_schedule();
        sched.steps[1].leaves_clean_after = false;
        let err = sched.validate().unwrap_err();
        assert_eq!(err.code, "E:dirty-garbage-leak");
    }

    #[test]
    fn nc_a1_b6_refuses_offset_unsigned_under_correlated_windows() {
        let mut sched = valid_coherent_schedule();
        sched.steps[0].output_encoding = MergedWindowOutputEncoding::OffsetUnsigned;
        let err = sched.validate().unwrap_err();
        assert_eq!(err.code, "E:correlated-windows-require-trimmed");
    }

    #[test]
    fn nc_a1_refuses_overlapping_slices_and_unknown_fields() {
        let mut sched = valid_coherent_schedule();
        sched.steps[0].slices = vec![
            MergedBitSlice {
                register_id: 1,
                bit_lo: 0,
                bit_hi: 5,
            },
            MergedBitSlice {
                register_id: 1,
                bit_lo: 4,
                bit_hi: 7,
            },
        ];
        assert_eq!(
            sched.validate().unwrap_err().code,
            "E:merged-window-slice-overlap"
        );

        let sched2 = valid_coherent_schedule();
        let mut val = serde_json::to_value(&sched2).unwrap();
        val.as_object_mut()
            .unwrap()
            .insert("unknown_extra".to_string(), serde_json::json!(1));
        let raw = serde_json::to_string(&val).unwrap();
        assert_eq!(
            MergedWindowScheduleSpec::parse_json(&raw).unwrap_err().code,
            "E:parse-unknown-field"
        );

        let private_tok = r#"{"$serde_json::private::Number":"1"}"#;
        assert_eq!(
            MergedWindowScheduleSpec::parse_json(private_tok)
                .unwrap_err()
                .code,
            "E:parse-private-token"
        );
    }

    #[test]
    fn nc_a1_l1_h03_l03_cross_step_aliasing_adjoint_and_slice_overlap() {
        // Prior-target aliasing (step 1 reads target of step 0) -> E:merged-window-register-alias
        let mut prior = valid_coherent_schedule();
        prior.steps[0].target_register_id = 3;
        prior.steps[1].target_register_id = 4;
        prior.steps[1].slices[0].register_id = 3;
        assert_eq!(
            prior.validate().unwrap_err().code,
            "E:merged-window-register-alias"
        );

        // Future-target aliasing under adjoint (step 0 reads target of step 1) -> E:merged-window-register-alias
        let mut adj_future = valid_coherent_schedule();
        adj_future.under_adjoint = true;
        adj_future.steps[0].target_register_id = 3;
        adj_future.steps[0].slices[0].register_id = 4;
        adj_future.steps[1].target_register_id = 4;
        assert_eq!(
            adj_future.validate().unwrap_err().code,
            "E:merged-window-register-alias"
        );

        // Cross-step bit-slice overlap -> E:merged-window-slice-overlap
        let mut xoverlap = valid_coherent_schedule();
        xoverlap.steps[1].slices[0] = MergedBitSlice {
            register_id: 1,
            bit_lo: 2,
            bit_hi: 6,
        };
        assert_eq!(
            xoverlap.validate().unwrap_err().code,
            "E:merged-window-slice-overlap"
        );
    }
}
