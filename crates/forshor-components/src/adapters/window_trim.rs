//! Trimmed merged-window lookup adapter (`TrimAdapter<L: QromLookupProvider>`) behind `QromLookupProvider`.
//!
//! Bills the domain-trimming bridge per window:
//!   - `ΔT = 4 * w_trim + 8` per window (`w_trim + 2` AND pairs), `ΔQ = +2` per window.
//!   - Schedule window count for `steps` steps of `n`-bit width at window width `w`:
//!     `windows = steps * ceil(n / w)` (or `ceil(exponent_bits / w)` when `steps == 2` and `exponent_bits == 2*n`).
//!   - Schedule total T delta is deterministically `windows * (4 * w_trim + 8)`.
//!   - Receipt includes both `per_window` and `per_schedule`.
//!   - If a merged slice aliases the target register, the adapter first runs the disjoint reserve
//!     allocator (`+4 Q` from `RegisterSet`) and refuses with `window_reserve_alias` (class `rule`)
//!     only if the reserve itself aliases.
//!   - A nonzero bad tail is refused with `correlated_windows_require_trimmed` (class `rule`).
//!   - Any window-site error items enter the one exact `Cost` ledger as ordinary `ErrorItem`s.
#![forbid(unsafe_code)]

use crate::adapters::disjoint_reserve::RegisterSet;
use crate::universal_traits::{QromLookupProvider, QromLookupRequest, QromLookupVariant};
use forshor_schema::cost::{Cost, ErrorItem};
use forshor_schema::geometry::OrderFindingGeometry;
use forshor_schema::rational::Rational;
use forshor_schema::{Refusal, RefusalClass, SubroutineCert};
use serde_json::{json, Value};

/// Receipt emitted by `TrimAdapter::price_schedule`, showing both `per_window` and `per_schedule`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrimReceipt {
    pub windows_per_step: u64,
    pub steps: u64,
    pub total_windows: u64,
    pub per_window_t: u128,
    pub per_window_q: u64,
    pub per_schedule_t: u128,
    pub reserve_q_added: u64,
    pub cost: Cost,
    pub receipt: Value,
}

/// Generic merged-window trim adapter wrapping `L: QromLookupProvider`.
#[derive(Clone, Debug)]
pub struct TrimAdapter<L: QromLookupProvider> {
    pub inner: L,
    pub offset_bits: u32,
    pub w_trim: u32,
    /// Bad-tail weight (must be 0; nonzero refuses `correlated_windows_require_trimmed`).
    pub bad_tail_bits: u32,
    /// Optional disjoint reserve available to resolve an aliased slice (+4 Q).
    pub reserve: Option<RegisterSet>,
}

impl<L: QromLookupProvider> TrimAdapter<L> {
    pub const fn new(inner: L, offset_bits: u32, w_trim: u32) -> Self {
        Self {
            inner,
            offset_bits,
            w_trim,
            bad_tail_bits: 0,
            reserve: None,
        }
    }

    pub fn with_reserve(mut self, reserve: RegisterSet) -> Self {
        self.reserve = Some(reserve);
        self
    }

    pub fn with_bad_tail(mut self, bad_tail_bits: u32) -> Self {
        self.bad_tail_bits = bad_tail_bits;
        self
    }

    /// Per-window T surcharge: `4 * w_trim + 8`.
    pub fn per_window_delta_t(&self) -> u128 {
        4u128 * u128::from(self.w_trim) + 8u128
    }

    /// Per-window qubit surcharge: `+2`.
    pub const fn per_window_delta_q(&self) -> u64 {
        2
    }

    /// Number of windows per step for an `n`-bit operand at window width `w`: `ceil(n / w)`.
    pub fn windows_per_step(geom: &OrderFindingGeometry, w: u32) -> Result<u64, Refusal> {
        if w == 0 {
            return Err(Refusal::new(
                "window_width_out_of_range",
                RefusalClass::Rejection,
                "rule: window width w must be positive",
            ));
        }
        let n = u64::from(geom.n);
        let w64 = u64::from(w);
        Ok((n + w64 - 1) / w64)
    }

    /// Price the trimmed merged-window schedule across `steps` modular-multiplication steps
    /// of `geom` at window width `w`, folding `site_error_items` into the one exact `Cost` ledger.
    pub fn price_schedule(
        &self,
        req: &QromLookupRequest,
        geom: &OrderFindingGeometry,
        w: u32,
        steps: u64,
        site_error_items: Vec<ErrorItem>,
    ) -> Result<TrimReceipt, Refusal> {
        if self.bad_tail_bits > 0 {
            return Err(Refusal::new(
                "correlated_windows_require_trimmed",
                RefusalClass::Rejection,
                "rule: correlated windows have a nonzero bad tail and require a trimmed domain with zero bad tail",
            ));
        }
        if self.w_trim == 0 {
            return Err(Refusal::new(
                "E:invalid-parameter",
                RefusalClass::Rejection,
                "rule: w_trim must be positive",
            ));
        }
        let win_per_step = Self::windows_per_step(geom, w)?;
        let total_windows = steps.checked_mul(win_per_step).ok_or_else(|| {
            Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "window count overflow")
        })?;

        // Check whether any merged slice aliases its step's target_register_id.
        let mut reserve_q_added = 0u64;
        let mut cleaned_req = req.clone();
        if let Some(plan) = &mut cleaned_req.merged {
            let mut had_alias = false;
            for step in &mut plan.steps {
                for slice in &mut step.slices {
                    if slice.register_id == step.target_register_id {
                        had_alias = true;
                    }
                }
            }
            if had_alias {
                let res = self.reserve.as_ref().ok_or_else(|| {
                    Refusal::new(
                        "window_reserve_alias",
                        RefusalClass::Rejection,
                        "rule: a merged window slice aliases the target register and no disjoint reserve is available",
                    )
                })?;
                if !guard::active_reserve_disjoint(&res.active, &res.reserve) {
                    return Err(Refusal::new(
                        "window_reserve_alias",
                        RefusalClass::Rejection,
                        "rule: the window reserve register aliases an active register",
                    ));
                }
                // Check if any step's target_register_id aliases the reserve registers themselves.
                let targets: Vec<u64> = plan.steps.iter().map(|s| s.target_register_id).collect();
                if !guard::active_reserve_disjoint(&targets, &res.reserve) {
                    return Err(Refusal::new(
                        "window_reserve_alias",
                        RefusalClass::Rejection,
                        "rule: the window reserve register aliases a merged step target register",
                    ));
                }
                reserve_q_added = res.reserve_width();
                let rerouted_reg = res.reserve[0];
                if rerouted_reg > plan.max_register_id {
                    plan.max_register_id = rerouted_reg;
                }
                for step in &mut plan.steps {
                    for slice in &mut step.slices {
                        if slice.register_id == step.target_register_id {
                            slice.register_id = rerouted_reg;
                        }
                    }
                }
            }
        }

        let inner_cert = self.inner.evaluate_qrom_lookup(&cleaned_req)?;
        let inner_t_per_win = inner_cert
            .ty
            .cost
            .and_pairs
            .checked_add(inner_cert.ty.cost.toffoli_ccx)
            .and_then(|v| v.checked_mul(4))
            .and_then(|v| v.checked_add(inner_cert.ty.cost.t_single))
            .ok_or_else(|| Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "inner lookup T overflow"))?;

        let dt_win = self.per_window_delta_t();
        let dq_win = self.per_window_delta_q();
        let per_schedule_trim_t = u128::from(total_windows)
            .checked_mul(dt_win)
            .ok_or_else(|| Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "schedule trim T overflow"))?;
        let per_schedule_inner_t = u128::from(total_windows)
            .checked_mul(inner_t_per_win)
            .ok_or_else(|| Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "schedule lookup T overflow"))?;
        let total_t = per_schedule_inner_t
            .checked_add(per_schedule_trim_t)
            .ok_or_else(|| Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "schedule total T overflow"))?;
        let peak_qubits = inner_cert
            .ty
            .cost
            .live_q
            .checked_add(dq_win)
            .and_then(|q| q.checked_add(reserve_q_added))
            .ok_or_else(|| Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "schedule peak_qubits overflow"))?;

        let cost = Cost {
            t_exact: Rational::from_int(total_t),
            toffoli: total_t / 4,
            peak_qubits,
            error_items: site_error_items,
            leaf_items: Vec::new(),
        };
        let receipt = json!({
            "offset_bits": self.offset_bits,
            "w_trim": self.w_trim,
            "windows_per_step": win_per_step,
            "steps": steps,
            "windows": total_windows,
            "per_window": {
                "delta_T": dt_win.to_string(),
                "delta_Q": dq_win,
            },
            "per_schedule": {
                "delta_T": per_schedule_trim_t.to_string(),
                "total_T": total_t.to_string(),
                "reserve_delta_Q": reserve_q_added,
            },
            "ledger_total": cost.ledger_total().to_string(),
        });

        Ok(TrimReceipt {
            windows_per_step: win_per_step,
            steps,
            total_windows,
            per_window_t: dt_win,
            per_window_q: dq_win,
            per_schedule_t: per_schedule_trim_t,
            reserve_q_added,
            cost,
            receipt,
        })
    }
}

impl<L: QromLookupProvider> QromLookupProvider for TrimAdapter<L> {
    fn lookup_provider_id(&self) -> &'static str {
        "forshor/adapter-window-trim@1.1.1"
    }

    fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal> {
        if self.bad_tail_bits > 0 {
            return Err(Refusal::new(
                "correlated_windows_require_trimmed",
                RefusalClass::Rejection,
                "rule: correlated windows have a nonzero bad tail and require a trimmed domain with zero bad tail",
            ));
        }
        if req.variant != QromLookupVariant::MergedWindow {
            return Err(Refusal::new(
                "lookup_variant_unsupported",
                RefusalClass::Rejection,
                "rule: TrimAdapter requires QromLookupVariant::MergedWindow",
            ));
        }
        let mut cert = self.inner.evaluate_qrom_lookup(req)?;
        let extra_ands = u128::from(self.w_trim) + 2; // 4 * (w_trim + 2) = 4 * w_trim + 8 T
        let dq = self.per_window_delta_q();
        cert.ty.cost.and_pairs = cert
            .ty
            .cost
            .and_pairs
            .checked_add(extra_ands)
            .ok_or_else(|| Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "trim AND overflow"))?;
        cert.ty.cost.live_q = cert
            .ty
            .cost
            .live_q
            .checked_add(dq)
            .ok_or_else(|| Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "trim Q overflow"))?;
        cert.ty.cost.disjoint_q = cert.ty.cost.live_q;
        cert.ty.cost.forward_extent_q = cert.ty.cost.live_q;
        cert.ty.ancilla.clean_peak = cert
            .ty
            .ancilla
            .clean_peak
            .checked_add(dq)
            .ok_or_else(|| Refusal::new("windowed_cost_overflow", RefusalClass::Limit, "trim ancilla overflow"))?;
        cert.ty.ancilla.clean_disjoint = cert.ty.ancilla.clean_peak;
        cert.ty.validate()?;
        Ok(cert)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::universal_traits::{
        MergedRedefinition, MergedSlice, MergedStep, MergedWindowPlan, TableFamily, TableShape,
        SUBROUTINE_CERT_SCHEMA,
    };
    use forshor_schema::budget::ErrorUnit;
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, AssuranceGrade, ContextAlgebra, CostAlgebra, CostBasis,
        ErrorChannel, MetricBasis, MetricBasisVec, PhaseVerifierKind, ReadoutTopology,
        RegisterEncoding, RegisterPin, RegisterSig, SubroutineTy, WirePolarity,
    };
    use num_bigint::BigUint;

    struct StubMergedInner;

    impl QromLookupProvider for StubMergedInner {
        fn lookup_provider_id(&self) -> &'static str {
            "stub_merged_inner"
        }

        fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal> {
            if let Some(plan) = &req.merged {
                for step in &plan.steps {
                    for s in &step.slices {
                        if s.register_id == step.target_register_id {
                            return Err(Refusal::new(
                                "E:merged-window-register-alias",
                                RefusalClass::Rejection,
                                "slice aliases target",
                            ));
                        }
                    }
                }
            }
            let a = req.shape.addr_bits;
            let ty = SubroutineTy {
                domain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "addr".into(),
                        encoding: RegisterEncoding::Unsigned { width: a },
                        width: a,
                        polarity: WirePolarity::Input,
                    }],
                },
                codomain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "out".into(),
                        encoding: RegisterEncoding::Unsigned { width: 16 },
                        width: 16,
                        polarity: WirePolarity::Output,
                    }],
                },
                context: ContextAlgebra {
                    supports_coherent_control: true,
                    global_phase_exact: true,
                    supports_adjoint: true,
                    uses_midcircuit_mx: false,
                    phase_verifier: PhaseVerifierKind::None,
                },
                ancilla: AncillaDiscipline {
                    clean_peak: a,
                    clean_disjoint: a,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: 0,
                    restoration_verified: true,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs: 0,
                    toffoli_ccx: 0,
                    t_single: 0,
                    rotations: 0,
                    t_rot_num: "0".into(),
                    t_rot_den: "1".into(),
                    clifford_1q: 0,
                    clifford_2q: 0,
                    meas_mx: 0,
                    live_q: 100,
                    disjoint_q: 100,
                    forward_extent_q: 100,
                    c_post: "UNPRICED".into(),
                    bases: MetricBasisVec {
                        t_arith: MetricBasis::Basis(CostBasis::Exact),
                        t_rot: MetricBasis::Unpriced,
                        live_q: MetricBasis::Basis(CostBasis::Exact),
                        disjoint_q: MetricBasis::Basis(CostBasis::Exact),
                        clifford_2q: MetricBasis::Unpriced,
                        err: MetricBasis::Basis(CostBasis::Exact),
                        p_keep: MetricBasis::Basis(CostBasis::Exact),
                        c_post: MetricBasis::Unpriced,
                    },
                },
                cert: AssuranceCert {
                    grade: AssuranceGrade::S3,
                    ceiling: AssuranceGrade::S3,
                    used_fallback: false,
                    kernel_crate: "stub".into(),
                    binding_sha256: "0".repeat(64),
                },
            };
            Ok(SubroutineCert {
                schema: SUBROUTINE_CERT_SCHEMA.into(),
                provider_id: "stub_merged_inner".into(),
                implementation_rev: "v1".into(),
                variant: "merged".into(),
                ty,
                plan_sha256: "1".repeat(64),
                notes: vec![],
            })
        }
    }

    fn merged_req(target_reg: u64, slice_reg: u64) -> QromLookupRequest {
        QromLookupRequest {
            variant: QromLookupVariant::MergedWindow,
            shape: TableShape {
                addr_bits: 8,
                n1: None,
                num_lanes: 1,
                lane_width: 16,
                skip_prefix_bits: 0,
                swap_c: None,
                cross_nnz: None,
                family: TableFamily::SelectSwap,
                target_table_sha256: None,
            },
            require_coherent_control: false,
            require_adjoint: false,
            claimed_assurance: AssuranceGrade::S3,
            readout: ReadoutTopology::SemiclassicalSequential { control_wires: 1 },
            merged: Some(MergedWindowPlan {
                max_register_id: 8,
                persistent_q: 100,
                steps: vec![MergedStep {
                    target_register_id: target_reg,
                    slices: vec![MergedSlice {
                        register_id: slice_reg,
                        lo_bit: 0,
                        hi_bit: 8,
                    }],
                    table_width_out: 16,
                    requires_clean_target_before: true,
                    leaves_clean_after: true,
                    redefinition: MergedRedefinition::CoherentQrom,
                    anf_and_nodes: 0,
                    anf_clean_uncompute: false,
                }],
            }),
        }
    }

    #[test]
    fn trim_bills_every_window_ceil() {
        // n = 2050, w = 8 -> windows = ceil(2050 / 8) = 257 per step.
        // For steps = 2 and w_trim = 6: per_window = 4*6 + 8 = 32 T,
        // per_schedule = 2 * 257 * 32 = 16_448 T.
        let geom = OrderFindingGeometry::for_n(2050).unwrap();
        let adapter = TrimAdapter::new(StubMergedInner, 2, 6);
        let rep = adapter
            .price_schedule(&merged_req(2, 1), &geom, 8, 2, vec![])
            .unwrap();
        assert_eq!(rep.windows_per_step, 257);
        assert_eq!(rep.total_windows, 514);
        assert_eq!(rep.per_window_t, 32);
        assert_eq!(rep.per_window_q, 2);
        assert_eq!(rep.per_schedule_t, 2 * 257 * 32);
        assert_eq!(rep.cost.t_exact, Rational::from_int(16_448));
        assert_eq!(rep.receipt["per_window"]["delta_T"], "32");
        assert_eq!(rep.receipt["per_schedule"]["delta_T"], "16448");
    }

    #[test]
    fn trim_aliased_slice_uses_reserve_then_prices() {
        let geom = OrderFindingGeometry::for_n(2048).unwrap();
        let reserve = RegisterSet {
            active: vec![1, 2],
            reserve: vec![3, 4, 5, 6],
        };
        let adapter = TrimAdapter::new(StubMergedInner, 2, 4).with_reserve(reserve);
        // slice_reg == target_reg == 2 -> aliased slice uses reserve (+4 Q) and prices.
        let rep = adapter
            .price_schedule(&merged_req(2, 2), &geom, 8, 1, vec![])
            .unwrap();
        assert_eq!(rep.reserve_q_added, 4);
        assert_eq!(rep.cost.peak_qubits, 100 + 2 + 4);
    }

    #[test]
    fn trim_reserve_alias_refuses() {
        let geom = OrderFindingGeometry::for_n(2048).unwrap();
        // Reserve itself aliases target register 2 -> refused with window_reserve_alias.
        let bad_reserve = RegisterSet {
            active: vec![1],
            reserve: vec![2, 4, 5, 6],
        };
        let adapter = TrimAdapter::new(StubMergedInner, 2, 4).with_reserve(bad_reserve);
        let r = adapter
            .price_schedule(&merged_req(2, 2), &geom, 8, 1, vec![])
            .unwrap_err();
        assert_eq!(r.code, "window_reserve_alias");
        assert!(r.reason.starts_with("rule:"));
    }

    #[test]
    fn trim_bad_tail_refuses() {
        let geom = OrderFindingGeometry::for_n(2048).unwrap();
        let adapter = TrimAdapter::new(StubMergedInner, 2, 4).with_bad_tail(1);
        let r = adapter
            .price_schedule(&merged_req(2, 1), &geom, 8, 1, vec![])
            .unwrap_err();
        assert_eq!(r.code, "correlated_windows_require_trimmed");
    }

    #[test]
    fn trim_error_items_in_one_ledger() {
        let geom = OrderFindingGeometry::for_n(2048).unwrap();
        let adapter = TrimAdapter::new(StubMergedInner, 2, 4);
        let items = vec![
            ErrorItem {
                name: "window.site.u1".into(),
                unit: ErrorUnit::OperatorNorm,
                units60: BigUint::from(1000u32),
                weight: Rational::from_int(1),
                node: 0,
                occurrences: 2,
            },
            ErrorItem {
                name: "window.site.u2".into(),
                unit: ErrorUnit::OperatorNorm,
                units60: BigUint::from(500u32),
                weight: Rational::from_int(1),
                node: 1,
                occurrences: 1,
            },
        ];
        let rep = adapter
            .price_schedule(&merged_req(2, 1), &geom, 8, 1, items.clone())
            .unwrap();
        assert_eq!(rep.cost.error_items, items);
        assert_eq!(
            rep.cost.ledger_total(),
            Rational::from_units_1e60(&BigUint::from(2500u32))
        );
    }
}
