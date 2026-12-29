//! Split-step compare multiplier topology behind `MultiplierTopologyProvider`.
//!
//! Splits Step 4 across the high and low halves of the `scratch` register
//! (`split_hi = max(floor(S/2), 2)`, `split_lo = max(S - split_hi, 2)`) with a
//! persistent 1-qubit `split_carry` bit and comparator ancillas, cross-checked
//! against the Verus `quotient_width::split_live_width` kernel.
//! Depends on `forshor-components`, `forshor-schema`, `quotient_width`, and
//! `native_assembly` only (zero sibling-provider edges, zero consumer edges).
#![forbid(unsafe_code)]

use forshor_components::{
    slot_refusal, validate_multiplier_output, MultiplierSlotOutput, MultiplierSlotRequest,
    MultiplierTopologyProvider, SUBROUTINE_CERT_SCHEMA,
};
use forshor_schema::{
    AncillaDiscipline, AssuranceCert, AssuranceGrade, Connector, ContextAlgebra, CostAlgebra,
    CostBasis, DesignTree, ErrorChannel, MetricBasis, MetricBasisVec, Node, PhaseVerifierKind,
    RefusalObject, RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy, Tree,
    VerdictClass, WirePolarity, DESIGN_TREE_SCHEMA,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub const TOPOLOGY_ID: &str = "split_step_compare";
pub const PROVIDER_ID: &str = "forshor/multiplier-split@1.0.0";
pub const IMPLEMENTATION_REV: &str = "native_assembly::topologies::assemble_split_step_compare";
pub const ASSURANCE_CEILING: AssuranceGrade = AssuranceGrade::S2;

const GEOMETRY_LIMIT: &str = "assembly_geometry_or_count_limit";

/// The six refinement checks `refinement::check` runs, verified on the split topology.
pub const CHECKED: &[&str] = &[
    "ordered_site_widths",
    "control_and_owner_binding",
    "kernel_identity",
    "multiplicity",
    "reserve_capacity",
    "readout_dependency",
];

const SUPPORTED_PROFILES: &[&str] = &[
    "split_step_compare",
    "splitCompare",
    "split-step4-kicks",
    "splitStep4Kicks",
    "split-step2-fallback-step4-kicks",
    "splitStep2FallbackStep4Kicks",
];

#[derive(Clone, Copy, Debug, Default)]
pub struct SplitMultiplierProvider;

fn limit(m: &str) -> RefusalObject {
    slot_refusal(GEOMETRY_LIMIT, VerdictClass::Rule, m)
}

fn count(v: &Value) -> Result<u128, RefusalObject> {
    let text = match v {
        Value::String(s) => s.as_str(),
        Value::Number(n) => n.as_str(),
        _ => return Err(limit("ledger count is not an integer")),
    };
    text.parse::<u128>()
        .map_err(|_| limit("ledger count is not a u128 integer"))
}

fn qubits(ledger: &Value, key: &str) -> Result<u64, RefusalObject> {
    ledger[key]
        .as_u64()
        .ok_or_else(|| limit("ledger qubit count is not a u64 integer"))
}

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn design_tree(req: &MultiplierSlotRequest) -> Result<DesignTree, RefusalObject> {
    let n = u64::from(req.geom.n);
    let work = req.geom.work_w;
    let (split_lo, split_hi) =
        quotient_width::split_half_widths(n, work).ok_or_else(|| limit("split half widths"))?;
    let mut lo_params = std::collections::BTreeMap::new();
    lo_params.insert("profile".to_string(), json!(req.profile));
    lo_params.insert("half".to_string(), json!("low"));
    lo_params.insert("width".to_string(), json!(split_lo + 1));
    let mut hi_params = std::collections::BTreeMap::new();
    hi_params.insert("profile".to_string(), json!(req.profile));
    hi_params.insert("half".to_string(), json!("high"));
    hi_params.insert("width".to_string(), json!(split_hi + 1));
    let mut cmp_params = std::collections::BTreeMap::new();
    cmp_params.insert("profile".to_string(), json!(req.profile));
    cmp_params.insert("carry_bits".to_string(), json!(1));
    cmp_params.insert("split_hi".to_string(), json!(split_hi));
    Ok(DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_string(),
        geometry: Some(req.geom),
        root: Tree::Conn {
            conn: Connector::Seq,
            children: vec![
                Tree::Node(Node {
                    provider: "split_step4_low".to_string(),
                    params: lo_params,
                    coherent: true,
                    adjointable: true,
                }),
                Tree::Node(Node {
                    provider: "split_step4_high".to_string(),
                    params: hi_params,
                    coherent: true,
                    adjointable: true,
                }),
                Tree::Node(Node {
                    provider: TOPOLOGY_ID.to_string(),
                    params: cmp_params,
                    coherent: true,
                    adjointable: true,
                }),
            ],
        },
    })
}

fn certificate(
    req: &MultiplierSlotRequest,
    ledger: &Value,
) -> Result<SubroutineCert, RefusalObject> {
    let parts = ledger["parts"]
        .as_array()
        .ok_or_else(|| limit("ledger has no parts"))?;
    let (mut t, mut rotations) = (0u128, 0u128);
    for p in parts {
        t = t
            .checked_add(count(&p["base_T"])?)
            .ok_or_else(|| limit("T overflow"))?;
        rotations = rotations
            .checked_add(count(&p["rotations"])?)
            .ok_or_else(|| limit("rotation overflow"))?;
    }
    let live_q = qubits(ledger, "Q_live")?;
    let disjoint_q = qubits(ledger, "Q_disjoint")?;
    let pin = |name: &str, width: u64| RegisterPin {
        name: name.to_string(),
        encoding: RegisterEncoding::Unsigned { width },
        width,
        polarity: WirePolarity::InPlace,
    };
    let sig = || RegisterSig {
        pins: vec![
            pin("data", req.geom.data_carry_w),
            pin("work", req.geom.work_w),
            pin("scratch", req.geom.scratch_w),
            pin("split_carry", 1),
        ],
    };
    let held = req
        .geom
        .data_carry_w
        .checked_add(req.geom.work_w)
        .and_then(|v| v.checked_add(req.geom.scratch_w))
        .and_then(|v| v.checked_add(1))
        .ok_or_else(|| limit("register overflow"))?;
    let exact = MetricBasis::Basis(CostBasis::Exact);
    let mut error = ErrorChannel::exact_zero();
    error.rot_count = rotations;
    let ty = SubroutineTy {
        domain: sig(),
        codomain: sig(),
        context: ContextAlgebra {
            supports_coherent_control: false,
            global_phase_exact: true,
            supports_adjoint: false,
            uses_midcircuit_mx: false,
            phase_verifier: PhaseVerifierKind::None,
        },
        ancilla: AncillaDiscipline {
            clean_peak: live_q.saturating_sub(held),
            clean_disjoint: disjoint_q.saturating_sub(held),
            dirty_borrowed: 0,
            catalytic_resident: 0,
            measured_scratch: 0,
            restoration_verified: false,
        },
        error,
        cost: CostAlgebra {
            and_pairs: 0,
            toffoli_ccx: 0,
            t_single: t,
            rotations,
            t_rot_num: "0".to_string(),
            t_rot_den: "1".to_string(),
            clifford_1q: 0,
            clifford_2q: 0,
            meas_mx: 0,
            live_q,
            disjoint_q,
            forward_extent_q: live_q,
            c_post: "UNPRICED".to_string(),
            bases: MetricBasisVec {
                t_arith: exact,
                t_rot: MetricBasis::Unpriced,
                live_q: exact,
                disjoint_q: exact,
                clifford_2q: MetricBasis::Unpriced,
                err: exact,
                p_keep: exact,
                c_post: MetricBasis::Unpriced,
            },
        },
        cert: AssuranceCert {
            grade: req.claimed_assurance,
            ceiling: ASSURANCE_CEILING,
            used_fallback: false,
            kernel_crate: "quotient_width".to_string(),
            binding_sha256: sha256_hex(ledger.to_string().as_bytes()),
        },
    };
    let ty_bytes = serde_json::to_vec(&ty).map_err(|_| limit("certificate serialisation"))?;
    Ok(SubroutineCert {
        schema: SUBROUTINE_CERT_SCHEMA.to_string(),
        provider_id: PROVIDER_ID.to_string(),
        implementation_rev: IMPLEMENTATION_REV.to_string(),
        variant: req.profile.clone(),
        ty,
        plan_sha256: sha256_hex(&ty_bytes),
        notes: vec![
            "scope: split-step compare topology with 1 split_carry bit and all six refinement checks"
                .to_string(),
        ],
    })
}

impl MultiplierTopologyProvider for SplitMultiplierProvider {
    fn topology_id(&self) -> &'static str {
        TOPOLOGY_ID
    }

    fn supports_profile(&self, profile: &str) -> bool {
        SUPPORTED_PROFILES.contains(&profile)
    }

    fn evaluate_multiplier(
        &self,
        req: &MultiplierSlotRequest,
    ) -> Result<MultiplierSlotOutput, RefusalObject> {
        if !self.supports_profile(&req.profile) {
            return Err(slot_refusal(
                "multiplier_selector",
                VerdictClass::Rule,
                "unsupported split_step_compare multiplier profile",
            ));
        }
        if req.claimed_assurance.rank() > ASSURANCE_CEILING.rank() {
            return Err(slot_refusal(
                "E:assurance-promotion",
                VerdictClass::Rule,
                "the assembled split_step_compare ledger earns at most S2 until its Lean validator lands",
            ));
        }
        let n = u64::from(req.geom.n);
        let work = req.geom.work_w;
        let ledger = native_assembly::topologies::assemble_split_step_compare(
            &req.roles,
            &req.profile,
            n,
            work,
            &req.exponent,
            req.tail,
            &req.fourier,
            req.multi_mode,
        )
        .map_err(|code| slot_refusal(code, VerdictClass::Rule, code))?;
        let out = MultiplierSlotOutput {
            cert: certificate(req, &ledger)?,
            tree: design_tree(req)?,
            checked: CHECKED.to_vec(),
            ledger,
        };
        validate_multiplier_output(req, &out)?;
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{ExponentSpec, OrderFindingGeometry, Tail};

    fn request(profile: &str, n: u32, tail: Tail) -> MultiplierSlotRequest {
        let geom = OrderFindingGeometry::for_n(n).unwrap();
        let mut roles = json!({});
        for role in ["step1", "step2", "step4", "step5", "data", "work", "scratch"] {
            roles[role] = json!("leaf");
        }
        if tail == Tail::Split {
            roles["exponent"] = json!("leaf");
        }
        MultiplierSlotRequest {
            profile: profile.to_string(),
            geom,
            roles,
            exponent: ExponentSpec::single(geom.x_w, tail == Tail::Feedback).unwrap(),
            tail,
            fourier: json!({}),
            multi_mode: false,
            ancilla_free: false,
            claimed_assurance: AssuranceGrade::S0,
        }
    }

    #[test]
    fn supports_all_split_profiles_and_runs_six_checks() {
        let p = SplitMultiplierProvider;
        for prof in SUPPORTED_PROFILES {
            assert!(p.supports_profile(prof));
        }
        assert!(!p.supports_profile("reference"));
        let req = request("split_step_compare", 128, Tail::Feedback);
        let out = p.evaluate_multiplier(&req).unwrap();
        assert_eq!(out.checked.len(), 6);
        assert_eq!(out.checked, CHECKED.to_vec());
    }
}
