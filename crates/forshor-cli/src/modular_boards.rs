//! Modular `BoardRegistry` Dispatcher (`comp_plan`), machine-readable
//! `capabilities_v2` inventory across all 15 ForShor-Rust boards,
//! `UnifiedQftReadoutProvider` host bridge, and `StandardF2PhaseTraceVerifier`
//! trace certificate seam.
#![forbid(unsafe_code)]

use forshor_components::{
    BoardProvider, BoardRegistry, ControlMode, QftReadoutProvider, QftReadoutRequest,
    SubroutineDirection, SubroutineKind, SubroutineRequest, TraceVerifierProvider,
};
use forshor_consumer_qft_readout::{verify_single_phase_block, UnifiedQftReadoutProvider};
use forshor_provider_f2_phase_trace::StandardF2PhaseTraceVerifier;
use forshor_provider_mb_linear_qft::{MbLinearQftModeAProvider, MbLinearQftModeBProvider};
use forshor_schema::{
    strict_opt_bool_or, strict_opt_str, strict_opt_u64, strict_opt_u64_or,
    strict_parse_assurance, strict_reject_unknown_keys, AssuranceGrade, BoardMetadata, CompPlanIR,
    CostBasis, ExponentSpec, ReadoutTopology, Refusal, RefusalClass, RotationPricingMode,
    COMP_PLAN_SCHEMA, ENVELOPE_V2_SCHEMA, PROFILE_V2,
};
use serde_json::{json, Value};

/// Exact canonical 15 retained ForShor-Rust boards.
pub const RETAINED_BOARDS: [&str; 15] = [
    "full",
    "pp",
    "ptp",
    "compose",
    "comp_plan",
    "substitute",
    "capabilities",
    "capabilities_v2",
    "qft",
    "iqft",
    "comparator",
    "reference",
    "refine",
    "word",
    "cache_stats",
];

/// Layer-5 shared `UnifiedQftReadoutProvider` evaluator for `qft` and `comp_plan`.
pub fn evaluate_host_qft_readout(
    rp: &str,
    widths: Vec<u64>,
    measured: bool,
    aqft_cutoff: Option<u64>,
    eps_num: String,
    eps_den: String,
    claimed: AssuranceGrade,
) -> Result<Value, Refusal> {
    if !matches!(
        rp,
        "ext_phase_arith"
            | "baseline_phase_arith"
            | "qft_readout"
            | "mb_linear_a"
            | "mb_linear_b"
            | "mb_linear_qft_a"
            | "mb_linear_qft_b"
    ) {
        return Err(Refusal::new(
            "E:invalid-readout-provider",
            RefusalClass::Rejection,
            format!(
                "unknown readout_provider `{rp}` (supported: default, ext_phase_arith, baseline_phase_arith, qft_readout, mb_linear_a, mb_linear_b)"
            ),
        ));
    }
    let readout = if measured {
        ReadoutTopology::SemiclassicalSequential { control_wires: 1 }
    } else {
        ReadoutTopology::Coherent
    };
    let exponent = ExponentSpec::new(widths, readout)
        .map_err(|e| Refusal::new("E:qft-invalid-exponent", RefusalClass::Rejection, e))?;
    if !measured && matches!(rp, "ext_phase_arith" | "baseline_phase_arith") {
        let eff_cut = aqft_cutoff.unwrap_or_else(|| exponent.max_width());
        if eff_cut > 59 {
            return Err(Refusal::new(
                "E:qft-invalid-cutoff",
                RefusalClass::Rejection,
                format!(
                    "readout_provider `{rp}` coherent QFT requires aqft_cutoff <= 59 (angle_den_exp <= 60; got {eff_cut})"
                ),
            ));
        }
    }
    let qft_req = QftReadoutRequest {
        exponent,
        aqft_cutoff,
        rotation_pricing: RotationPricingMode::RossSelingerFit,
        eps_num,
        eps_den,
        claimed_assurance: claimed,
    };
    let rep = match rp {
        "mb_linear_a" | "mb_linear_qft_a" => {
            MbLinearQftModeAProvider.evaluate_qft_readout(&qft_req)?
        }
        "mb_linear_b" | "mb_linear_qft_b" => {
            MbLinearQftModeBProvider::without_cert().evaluate_qft_readout(&qft_req)?
        }
        _ => UnifiedQftReadoutProvider.evaluate_qft_readout(&qft_req)?,
    };
    let mut sub_meta = Value::Null;
    if matches!(rp, "ext_phase_arith" | "baseline_phase_arith") {
        let reg = crate::subroutine_cli::build_registry(&[]);
        if let Ok(prov) = crate::subroutine_cli::resolve_provider(&reg, rp) {
            let ctrl = if measured {
                ControlMode::Uncontrolled
            } else {
                ControlMode::CoherentControl { ctrl_wire: 1 }
            };
            let sreq = SubroutineRequest {
                kind: SubroutineKind::QftPhaseBlock,
                direction: SubroutineDirection::Adjoint,
                control: ctrl,
                target_wires: vec![0],
                work_wires: vec![],
                ancilla_wires: vec![2],
                angle_num: 1,
                angle_den_exp: 4,
                modulus: 0,
                multiplier: 0,
            };
            if let Ok((plan, binding)) = verify_single_phase_block(prov, &sreq) {
                sub_meta = json!({
                    "provider_key": rp,
                    "provider_id": prov.provider_id(),
                    "implementation_rev": prov.implementation_rev(),
                    "sample_block_t_exact": plan.t_exact,
                    "sample_block_rotations": plan.rotation_count,
                    "binding_sha256": binding.binding_sha256,
                });
            }
        }
    }
    Ok(json!({
        "provider": rp,
        "qft_provider_id": rep.provider_id,
        "readout_mode": rep.readout_mode,
        "exponent_wires": rep.exponent_wires,
        "feedback_rotations": rep.feedback_rotations,
        "coherent_cphase_rotations": rep.coherent_cphase_rotations,
        "exact_clifford_t_gates": rep.exact_clifford_t_gates,
        "aqft_truncation_err": rep.aqft_truncation_err,
        "rotation_price": rep.rotation_price,
        "cost_basis": rep.cost_basis.as_str(),
        "subroutine_witness": sub_meta,
    }))
}

/// Layer-5 `comp_plan` board (`forshor.comp_plan/v1` + retained trait actions).
struct CliCompPlanBoard;

impl CliCompPlanBoard {
    fn refuse(r: &Refusal) -> Value {
        json!({
            "ok": false,
            "board": "comp_plan",
            "state": match r.class {
                RefusalClass::Limit => "resource_limit",
                RefusalClass::Stop => "execution_error",
                RefusalClass::Unsupported => "unsupported",
                _ => "refused",
            },
            "refusal_code": r.code,
            "reason": r.code,
            "detail": r.reason,
        })
    }

    fn dispatch_trait_action(
        action: &str,
        obj: &serde_json::Map<String, Value>,
    ) -> Result<Value, Refusal> {
        match action {
            "evaluate_qft_readout" => {
                strict_reject_unknown_keys(
                    obj,
                    &[
                        "board",
                        "action",
                        "widths",
                        "measured",
                        "control_wires",
                        "aqft_cutoff",
                        "rotation_pricing",
                        "eps_num",
                        "eps_den",
                        "claimed_assurance",
                    ],
                    "comp_plan.evaluate_qft_readout",
                )?;
                let widths: Vec<u64> = obj
                    .get("widths")
                    .and_then(Value::as_array)
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:parse-missing-field",
                            RefusalClass::Rejection,
                            "widths array required",
                        )
                    })?
                    .iter()
                    .map(|v| {
                        v.as_u64().ok_or_else(|| {
                            Refusal::new(
                                "E:parse-type-error",
                                RefusalClass::Rejection,
                                "widths must be u64",
                            )
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let measured = strict_opt_bool_or(obj, "measured", true, "evaluate_qft_readout")?;
                let control_wires =
                    strict_opt_u64_or(obj, "control_wires", 1, "evaluate_qft_readout")?;
                let readout = if measured {
                    ReadoutTopology::SemiclassicalSequential { control_wires }
                } else {
                    ReadoutTopology::Coherent
                };
                let exponent = ExponentSpec::new(widths, readout)
                    .map_err(|e| Refusal::new("E:qft-invalid-exponent", RefusalClass::Rejection, e))?;
                let aqft_cutoff = strict_opt_u64(obj, "aqft_cutoff", "evaluate_qft_readout")?;
                let pricing_val = obj
                    .get("rotation_pricing")
                    .cloned()
                    .unwrap_or_else(|| json!({"mode": "ross_selinger_fit"}));
                let rotation_pricing: RotationPricingMode = serde_json::from_value(pricing_val)
                    .map_err(|e| {
                        let msg = e.to_string();
                        let code = if msg.contains("unknown field") {
                            "E:parse-unknown-field"
                        } else {
                            "E:parse-type-error"
                        };
                        Refusal::new(code, RefusalClass::Rejection, msg)
                    })?;
                let eps_num = strict_opt_str(obj, "eps_num", "evaluate_qft_readout")?
                    .unwrap_or("1")
                    .to_string();
                let eps_den = strict_opt_str(obj, "eps_den", "evaluate_qft_readout")?
                    .unwrap_or("1000000")
                    .to_string();
                let claimed =
                    strict_parse_assurance(obj, AssuranceGrade::S5, "evaluate_qft_readout")?;
                let req = QftReadoutRequest {
                    exponent,
                    aqft_cutoff,
                    rotation_pricing,
                    eps_num,
                    eps_den,
                    claimed_assurance: claimed,
                };
                let rep = UnifiedQftReadoutProvider.evaluate_qft_readout(&req)?;
                let total_rots = rep
                    .feedback_rotations
                    .saturating_add(rep.coherent_cphase_rotations);
                let mode_max = if total_rots > 0 {
                    rotation_pricing.max_assurance_grade(Some(rep.cost_basis))
                } else {
                    AssuranceGrade::S5
                };
                let eff_grade = if (rep.cost_basis == CostBasis::Model
                    && claimed.rank() > AssuranceGrade::S2.rank())
                    || claimed.rank() > mode_max.rank()
                {
                    return Err(Refusal::new(
                        "E:assurance-promotion",
                        RefusalClass::Rejection,
                        format!(
                            "claimed assurance {} exceeds rotation pricing ceiling {} on evaluate_qft_readout",
                            claimed.as_str(),
                            mode_max.as_str(),
                        ),
                    ));
                } else {
                    claimed
                };
                Ok(json!({
                    "ok": true,
                    "board": "comp_plan",
                    "action": action,
                    "state": "verified",
                    "assurance_grade": eff_grade.as_str(),
                    "cost_basis": rep.cost_basis.as_str(),
                    "used_fallback": false,
                    "c_post": "UNPRICED",
                    "report": rep,
                }))
            }
            "verify_trace_cert" => {
                strict_reject_unknown_keys(
                    obj,
                    &["board", "action", "trace"],
                    "comp_plan.verify_trace_cert",
                )?;
                let trace_val = obj.get("trace").ok_or_else(|| {
                    Refusal::new(
                        "E:parse-missing-field",
                        RefusalClass::Rejection,
                        "trace object required",
                    )
                })?;
                let cert = StandardF2PhaseTraceVerifier.verify_trace_cert(trace_val)?;
                Ok(json!({
                    "ok": true,
                    "board": "comp_plan",
                    "action": action,
                    "state": "verified",
                    "assurance_grade": cert.assurance_grade.as_str(),
                    "cost_basis": "EXACT",
                    "used_fallback": false,
                    "c_post": "UNPRICED",
                    "cert": cert,
                }))
            }
            other => Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!("unknown comp_plan action {other:?}"),
            )),
        }
    }
}

impl BoardProvider for CliCompPlanBoard {
    fn board_name(&self) -> &'static str {
        "comp_plan"
    }

    fn metadata(&self) -> BoardMetadata {
        BoardMetadata {
            board: "comp_plan".into(),
            family: "hierarchical_compositional_plan_ir".into(),
            schema_id: COMP_PLAN_SCHEMA.into(),
            required_fields: vec![
                "board".into(),
                "schema".into(),
                "plan_id".into(),
                "algorithm".into(),
                "allow_torus_encoding".into(),
                "toffoli_to_t".into(),
                "rotation_pricing".into(),
                "rot_eps_num".into(),
                "rot_eps_den".into(),
                "claimed_assurance".into(),
                "root".into(),
            ],
            optional_fields: vec!["env".into(), "action".into()],
            refusal_codes: vec![
                "E:compat-encoding-mismatch".into(),
                "E:compat-torus-disallowed".into(),
                "E:measure-under-control".into(),
                "E:global-phase-violation".into(),
                "E:compat-coherent-control".into(),
                "E:adjoint-unsupported".into(),
                "E:par-wire-alias".into(),
                "E:ctrl-wire-alias".into(),
                "E:pebble-uncompute-required".into(),
                "E:comp-plan-sym-mismatch".into(),
                "E:assurance-promotion".into(),
            ],
            provenance_tags: vec![
                "EXACT (Verus rns_arith_s5_core::{coercion_edge_tier, unified_assurance_ceiling_ok} + gadget_dag_core::dag_op_context_admissible + f2_phase_verus)".into(),
                "FLOAT-FREE (forshor-cost::rotation_pricing 4-regime pricing + MetricBasisVec semilattice)".into(),
                "UNPRICED (c_post)".into(),
            ],
            compiled_assurance_ceiling: AssuranceGrade::S5,
            aggregate_cost_basis: "EXACT".into(),
            c_post: "UNPRICED".into(),
        }
    }

    fn evaluate_json(&self, data: &Value) -> Value {
        let Some(obj) = data.as_object() else {
            return Self::refuse(&Refusal::new(
                "E:parse-type-error",
                RefusalClass::Rejection,
                "comp_plan request must be a JSON object",
            ));
        };
        if let Some(act_val) = obj.get("action") {
            let Some(act) = act_val.as_str() else {
                return Self::refuse(&Refusal::new(
                    "E:parse-type-error",
                    RefusalClass::Rejection,
                    "comp_plan action must be a string",
                ));
            };
            return match Self::dispatch_trait_action(act, obj) {
                Ok(v) => v,
                Err(r) => Self::refuse(&r),
            };
        }
        let mut stripped = obj.clone();
        stripped.remove("board");
        let stripped_s = serde_json::to_string(&Value::Object(stripped)).unwrap_or_default();
        let ir: CompPlanIR = match serde_json::from_str(&stripped_s) {
            Ok(v) => v,
            Err(e) => {
                return Self::refuse(&Refusal::new(
                    "E:parse-unknown-field",
                    RefusalClass::Rejection,
                    format!("comp_plan schema error: {e}"),
                ));
            }
        };
        match forshor_cost::compile_comp_plan(&ir) {
            Ok(rep) => json!({
                "ok": true,
                "board": "comp_plan",
                "state": "compiled_verified",
                "assurance_grade": rep.assurance_grade.as_str(),
                "max_assurance": rep.max_assurance.as_str(),
                "cost_basis": rep.aggregate_cost_basis.as_str(),
                "used_fallback": rep.used_fallback,
                "c_post": rep.c_post,
                "report": rep,
            }),
            Err(r) => Self::refuse(&r),
        }
    }
}

/// Build the canonical Layer-2 `BoardRegistry` for modular ForShor-Rust providers.
pub fn build_board_registry() -> BoardRegistry {
    let mut reg = BoardRegistry::new();
    reg.register(Box::new(CliCompPlanBoard));
    reg
}

/// Dispatch modular boards (`comp_plan`) via the unified `BoardRegistry` trait seam.
pub fn try_evaluate(data: &Value) -> Option<Value> {
    let board = data.get("board").and_then(Value::as_str)?;
    let reg = build_board_registry();
    reg.dispatch(board, data)
}

/// Complete machine-readable `capabilities_v2` inventory publishing strictly the 15 retained
/// ForShor-Rust boards, schemas, refusal codes, provenance tags, and live compiled S5 ceilings.
pub fn capabilities_v2_inventory() -> Value {
    let reg = build_board_registry();
    let mut boards: Vec<BoardMetadata> = Vec::with_capacity(15);

    // 1..3. Core ForShor.ai Challenges: full, pp, ptp
    boards.push(BoardMetadata {
        board: "full".into(),
        family: "order_finding_with_phase_product".into(),
        schema_id: "forshor.full/v2".into(),
        required_fields: vec!["board".into(), "request or head or phaseProductEntry".into()],
        optional_fields: vec![
            "head".into(), "request".into(), "submitted".into(), "phaseProductEntry".into(),
            "experiment".into(), "power_order".into(), "delta".into(),
        ],
        refusal_codes: vec![
            "board".into(), "unknown_head".into(), "pp_input_policy".into(),
            "noncausal_feedback_order".into(), "error_pool_exhausted".into(),
            "transform_pool_exhausted".into(), "missing_phase_product_entry".into(),
        ],
        provenance_tags: vec![
            "EXACT (arithmetic Toffoli-class + Verus op-ir CircuitIr)".into(),
            "BOUND (error pool delta/2)".into(),
            "FIT (Ross-Selinger rotation T)".into(),
            "UNPRICED (c_post)".into(),
        ],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "FIT".into(),
        c_post: "UNPRICED".into(),
    });
    boards.push(BoardMetadata {
        board: "pp".into(),
        family: "phase_product_circuit".into(),
        schema_id: "forshor.pp/v2".into(),
        required_fields: vec!["board".into(), "request or head".into()],
        optional_fields: vec!["head".into(), "request".into(), "submitted".into(), "delta".into()],
        refusal_codes: vec![
            "board".into(), "unknown_head".into(), "schema".into(),
            "invalid_delta".into(), "uncovered_shave".into(),
        ],
        provenance_tags: vec![
            "EXACT (forshor_product + ToomCookFastCheck S5 + Verus op-ir CircuitIr)".into(),
            "FIT (Ross-Selinger rotation T)".into(),
            "UNPRICED (c_post)".into(),
        ],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "FIT".into(),
        c_post: "UNPRICED".into(),
    });
    boards.push(BoardMetadata {
        board: "ptp".into(),
        family: "phase_triple_product_circuit".into(),
        schema_id: "forshor.ptp/v2".into(),
        required_fields: vec!["board".into(), "request or head".into()],
        optional_fields: vec!["head".into(), "request".into(), "submitted".into(), "delta".into()],
        refusal_codes: vec![
            "board".into(), "unknown_head".into(), "schema".into(),
            "invalid_delta".into(), "uncovered_shave".into(),
        ],
        provenance_tags: vec![
            "EXACT (forshor_product trees/forests + Verus op-ir CircuitIr)".into(),
            "FIT (Ross-Selinger rotation T)".into(),
            "UNPRICED (c_post)".into(),
        ],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "FIT".into(),
        c_post: "UNPRICED".into(),
    });

    // 4. compose
    boards.push(BoardMetadata {
        board: "compose".into(),
        family: "modular_order_finding_composition".into(),
        schema_id: "forshor.compose/v1".into(),
        required_fields: vec!["board".into(), "modules".into(), "use".into()],
        optional_fields: vec![
            "contract_version".into(), "readout".into(), "power_order".into(), "sizes".into(),
            "comparator".into(), "synthesis".into(), "transforms".into(), "fourier".into(),
            "preparations".into(), "pool_ppb".into(), "exponents".into(), "bases".into(),
        ],
        refusal_codes: vec![
            "unknown_field".into(), "noncausal_feedback_order".into(),
            "noncausal_interleaving".into(), "error_pool_exhausted".into(),
        ],
        provenance_tags: vec![
            "EXACT (Verus method_rules + op-ir CircuitIr)".into(),
            "FIT (Ross-Selinger rotation T)".into(),
            "UNPRICED (c_post)".into(),
        ],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "FIT".into(),
        c_post: "UNPRICED".into(),
    });

    // 5. comp_plan (from BoardRegistry)
    boards.extend(reg.list_metadata());

    // 6. substitute
    boards.push(BoardMetadata {
        board: "substitute".into(),
        family: "modular_component_substitution".into(),
        schema_id: "forshor.substitute/v1".into(),
        required_fields: vec!["board".into(), "contract_version".into()],
        optional_fields: vec!["base".into(), "replace".into(), "sizes".into()],
        refusal_codes: vec!["unknown_field".into(), "invalid_substitution".into()],
        provenance_tags: vec!["EXACT (compositional substitution delta)".into(), "UNPRICED (c_post)".into()],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "FIT".into(),
        c_post: "UNPRICED".into(),
    });

    // 7..8. capabilities & capabilities_v2
    boards.push(BoardMetadata {
        board: "capabilities".into(),
        family: "compose_contract_capabilities".into(),
        schema_id: "forshor.capabilities/v1".into(),
        required_fields: vec!["board".into()],
        optional_fields: vec!["contract_version".into()],
        refusal_codes: vec!["unknown_field".into()],
        provenance_tags: vec!["UNPRICED (metadata)".into()],
        compiled_assurance_ceiling: AssuranceGrade::S2,
        aggregate_cost_basis: "UNPRICED".into(),
        c_post: "UNPRICED".into(),
    });
    boards.push(BoardMetadata {
        board: "capabilities_v2".into(),
        family: "forshor_rust_capability_inventory".into(),
        schema_id: "forshor.capabilities/v2".into(),
        required_fields: vec!["board".into()],
        optional_fields: vec![],
        refusal_codes: vec!["unknown_field".into()],
        provenance_tags: vec!["UNPRICED (metadata)".into()],
        compiled_assurance_ceiling: AssuranceGrade::S2,
        aggregate_cost_basis: "UNPRICED".into(),
        c_post: "UNPRICED".into(),
    });

    // 9..10. qft & iqft
    boards.push(BoardMetadata {
        board: "qft".into(),
        family: "standalone_qft_aqft_driver_pricing".into(),
        schema_id: "forshor.qft/v1".into(),
        required_fields: vec!["board".into(), "width or rounds or widths".into()],
        optional_fields: vec![
            "driver".into(), "choice".into(), "m".into(), "t".into(), "cutoff".into(),
            "aqft_cut".into(), "backend".into(), "target".into(), "readout".into(),
            "control_wires".into(), "synthesis".into(), "delta".into(), "max_error".into(),
            "calls".into(), "provider".into(), "claimed_assurance".into(),
        ],
        refusal_codes: vec![
            "classic_depth_exceeds_width".into(), "invalid_delta".into(),
            "direct_precision_unavailable".into(), "E:assurance-promotion".into(),
        ],
        provenance_tags: vec![
            "EXACT (zero-rotation exact/catalytic sites)".into(),
            "BOUND (exact omitted-tail rational bound)".into(),
            "FIT (float-free Ross-Selinger rational fit)".into(),
            "UNPRICED (c_post)".into(),
        ],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "FIT".into(),
        c_post: "UNPRICED".into(),
    });
    boards.push(BoardMetadata {
        board: "iqft".into(),
        family: "standalone_parity_iqft_pricing".into(),
        schema_id: "forshor.iqft/v1".into(),
        required_fields: vec!["board".into(), "width".into()],
        optional_fields: vec!["cutoff".into(), "method".into(), "word".into()],
        refusal_codes: vec!["unknown_field".into(), "integer_range".into()],
        provenance_tags: vec!["EXACT (parity IQFT synthesis)".into(), "UNPRICED (c_post)".into()],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "FIT".into(),
        c_post: "UNPRICED".into(),
    });

    // 11. comparator
    boards.push(BoardMetadata {
        board: "comparator".into(),
        family: "standalone_scratch_and_hrs_comparator_pricing".into(),
        schema_id: "forshor.comparator/v1".into(),
        required_fields: vec!["board".into(), "n or width".into()],
        optional_fields: vec![
            "kind".into(), "comparator".into(), "work".into(), "rounds".into(),
            "step3".into(), "cuts".into(), "kernel".into(), "request".into(),
            "synthesis".into(), "delta".into(), "readout".into(), "claimed_assurance".into(),
        ],
        refusal_codes: vec![
            "unknown_comparator".into(), "hrs_required".into(),
            "invalid_delta".into(), "E:assurance-promotion".into(),
        ],
        provenance_tags: vec![
            "EXACT (native_assembly / native_compare12 logical census)".into(),
            "FIT (float-free Ross-Selinger rational fit)".into(),
            "UNPRICED (c_post)".into(),
        ],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "FIT".into(),
        c_post: "UNPRICED".into(),
    });

    // 12..14. reference, refine, word
    boards.push(BoardMetadata {
        board: "reference".into(),
        family: "finite_modulus_reference_order_finding".into(),
        schema_id: "forshor.reference/v1".into(),
        required_fields: vec!["board".into(), "modulus".into()],
        optional_fields: vec!["base".into(), "bases".into(), "h".into(), "providers".into()],
        refusal_codes: vec!["unknown_field".into(), "integer_range".into()],
        provenance_tags: vec!["EXACT (finite-domain arithmetic reference)".into(), "UNPRICED (c_post)".into()],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "EXACT".into(),
        c_post: "UNPRICED".into(),
    });
    boards.push(BoardMetadata {
        board: "refine".into(),
        family: "phase_trace_refinement_and_provider_verification".into(),
        schema_id: "forshor.refine/v1".into(),
        required_fields: vec!["board".into(), "version".into()],
        optional_fields: vec!["spec".into(), "reference".into(), "trace".into(), "implementation_sha256".into()],
        refusal_codes: vec!["refinement_version".into(), "primitive_mismatch".into(), "unknown_field".into()],
        provenance_tags: vec!["EXACT (phase trace refinement)".into(), "UNPRICED (c_post)".into()],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "EXACT".into(),
        c_post: "UNPRICED".into(),
    });
    boards.push(BoardMetadata {
        board: "word".into(),
        family: "clifford_t_rotation_word_verification".into(),
        schema_id: "forshor.word/v1".into(),
        required_fields: vec!["board".into(), "word".into()],
        optional_fields: vec!["angle".into(), "precision".into()],
        refusal_codes: vec!["unknown_field".into(), "invalid_word".into()],
        provenance_tags: vec!["EXACT (native_words Clifford+T matrix verification)".into(), "UNPRICED (c_post)".into()],
        compiled_assurance_ceiling: AssuranceGrade::S5,
        aggregate_cost_basis: "EXACT".into(),
        c_post: "UNPRICED".into(),
    });

    // 15. cache_stats
    boards.push(BoardMetadata {
        board: "cache_stats".into(),
        family: "dependency_dag_cache_telemetry".into(),
        schema_id: "forshor.cache_stats/v1".into(),
        required_fields: vec!["board".into()],
        optional_fields: vec![],
        refusal_codes: vec!["unknown_field".into()],
        provenance_tags: vec!["UNPRICED (telemetry)".into()],
        compiled_assurance_ceiling: AssuranceGrade::S2,
        aggregate_cost_basis: "UNPRICED".into(),
        c_post: "UNPRICED".into(),
    });

    json!({
        "ok": true,
        "board": "capabilities_v2",
        "state": "capability_inventory_v2",
        "contract_version": 2,
        "repo": "https://github.com/zapatacomputing/ForShor-Rust",
        "profile": PROFILE_V2,
        "envelope_schema": ENVELOPE_V2_SCHEMA,
        "verus_crates": 28,
        "s5_kernels": 6,
        "compat_modes": ["default (compat-v1 JSONL)", "--envelope-v2 (forshor.envelope/v2)", "--legacy-compat"],
        "cache_modes": ["--clean", "--cache (in-memory DAG)", "--cache-dir <dir> (persistent atomic FS5 across all 15 boards)"],
        "cli_flags": ["--version", "--provenance", "--catalog <path>", "--clean", "--cache", "--cache-dir <dir>", "--envelope-v2", "--compat-v1", "--seal", "--verify <path>", "--legacy-compat"],
        "boards_count": boards.len(),
        "retained_boards": RETAINED_BOARDS,
        "boards": boards,
        "catalytic_parameter_ranges": native_catalytic::parameter_ranges(),
        "c_post": "UNPRICED",
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capabilities_v2_reports_exact_15_retained_boards() {
        let inv = capabilities_v2_inventory();
        assert_eq!(inv["ok"], true);
        assert_eq!(inv["boards_count"], 15);
        assert_eq!(inv["verus_crates"], 28);
        assert_eq!(inv["s5_kernels"], 6);
        assert_eq!(inv["repo"], "https://github.com/zapatacomputing/ForShor-Rust");
    }

    #[test]
    fn comp_plan_verify_trace_cert_and_qft_readout_work_live() {
        let qft_rep = try_evaluate(&json!({
            "board": "comp_plan",
            "action": "evaluate_qft_readout",
            "widths": [16],
            "measured": true,
            "claimed_assurance": "S5"
        }))
        .unwrap();
        assert_eq!(qft_rep["ok"], true, "{qft_rep}");

        let trace_rep = try_evaluate(&json!({
            "board": "comp_plan",
            "action": "verify_trace_cert",
            "trace": {
                "num_qubits": 3,
                "data_qubits": [0, 1],
                "ancilla_qubits": [2],
                "require_coherent_control": false,
                "claimed_assurance": "S5",
                "ops": [
                    {"op": "AND", "q0": 0, "q1": 1, "q2": 2},
                    {"op": "AND_DAGGER", "q0": 0, "q1": 1, "q2": 2}
                ]
            }
        }))
        .unwrap();
        assert_eq!(trace_rep["ok"], true, "{trace_rep}");
        assert_eq!(trace_rep["cert"]["verified"], true);
        assert_eq!(trace_rep["assurance_grade"], "S5");
    }
}
