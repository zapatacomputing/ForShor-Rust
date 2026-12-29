//! Reference multiplier topology behind `MultiplierTopologyProvider`.
//!
//! The reference topology is the order-finding run whose controlled
//! multiplications use the five-step layout with a scratch comparator register.
//! Its ledger is `native_assembly`'s, unchanged: this provider only moves the
//! call behind the slot, so every priced byte stays what it was.
//! Depends on `forshor-components`, `forshor-schema` and `native_assembly` only
//! (no sibling provider, no consumer). Zero unsafe code, zero floating point.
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

pub const TOPOLOGY_ID: &str = "reference";
pub const PROVIDER_ID: &str = "forshor/multiplier-reference@1.0.0";
pub const IMPLEMENTATION_REV: &str = "native_assembly";
/// No whole-lowering proof backs the assembled ledger, so restoration is not
/// verified and the grade stays at or below S2.
pub const ASSURANCE_CEILING: AssuranceGrade = AssuranceGrade::S2;

const GEOMETRY_LIMIT: &str = "assembly_geometry_or_count_limit";
const CLASSIC_DEPTH: &str = "classic_depth_exceeds_width";

/// The checks `native_assembly` runs while it assembles the ledger.
const CHECKED: &[&str] = &[
    "role_set",
    "register_geometry",
    "fourier_sites",
    "owner_capacity",
];

#[derive(Clone, Copy, Debug, Default)]
pub struct ReferenceMultiplierProvider;

fn assembly_refusal(e: &str) -> RefusalObject {
    if e.contains(CLASSIC_DEPTH) {
        slot_refusal(CLASSIC_DEPTH, VerdictClass::Rule, e)
    } else {
        slot_refusal(GEOMETRY_LIMIT, VerdictClass::Rule, e)
    }
}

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

fn design_tree(req: &MultiplierSlotRequest) -> DesignTree {
    let mut params = std::collections::BTreeMap::new();
    params.insert("profile".to_string(), json!(req.profile));
    params.insert("n".to_string(), json!(req.geom.n));
    params.insert("work".to_string(), json!(req.geom.work_w));
    params.insert("rounds".to_string(), json!(req.exponent.total_rounds()));
    DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_string(),
        geometry: Some(req.geom),
        root: Tree::Conn {
            conn: Connector::Seq,
            children: vec![Tree::Node(Node {
                provider: TOPOLOGY_ID.to_string(),
                params,
                coherent: true,
                adjointable: true,
            })],
        },
    }
}

/// The certificate of the assembled run: the data and work registers in place,
/// the ledger's qubits and pre-synthesis T, and its unsynthesised rotations
/// (priced later by the one rotation pricer, so `t_rot` stays unpriced here).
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
        ],
    };
    let held = req
        .geom
        .data_carry_w
        .checked_add(req.geom.work_w)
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
            kernel_crate: "native_assembly".to_string(),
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
            "scope: the assembled run before rotation synthesis; readout measurements are outside this certificate"
                .to_string(),
        ],
    })
}

impl MultiplierTopologyProvider for ReferenceMultiplierProvider {
    fn topology_id(&self) -> &'static str {
        TOPOLOGY_ID
    }

    fn supports_profile(&self, profile: &str) -> bool {
        profile == TOPOLOGY_ID
    }

    fn evaluate_multiplier(
        &self,
        req: &MultiplierSlotRequest,
    ) -> Result<MultiplierSlotOutput, RefusalObject> {
        if !self.supports_profile(&req.profile) || req.ancilla_free {
            return Err(slot_refusal(
                "multiplier_selector",
                VerdictClass::Rule,
                "the reference topology prices the profile `reference` with its scratch register",
            ));
        }
        if req.claimed_assurance.rank() > ASSURANCE_CEILING.rank() {
            return Err(slot_refusal(
                "E:assurance-promotion",
                VerdictClass::Rule,
                "the assembled reference ledger earns at most S2",
            ));
        }
        let n = u64::from(req.geom.n);
        let work = req.geom.work_w;
        let ledger = if req.multi_mode {
            native_assembly::assemble_multi(
                &req.roles,
                n,
                work,
                &req.exponent,
                req.tail,
                &req.fourier,
            )
        } else {
            if req.exponent.num_registers() != 1 {
                return Err(limit("a single-register request carries one exponent register"));
            }
            native_assembly::assemble_selected(
                &req.roles,
                n,
                work,
                req.exponent.total_rounds(),
                req.tail,
                &req.fourier,
            )
        }
        .map_err(|e| assembly_refusal(&e))?;
        let out = MultiplierSlotOutput {
            cert: certificate(req, &ledger)?,
            tree: design_tree(req),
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

    fn request(n: u32, tail: Tail) -> MultiplierSlotRequest {
        let geom = OrderFindingGeometry::for_n(n).unwrap();
        let mut roles = json!({});
        for role in ["step1", "step2", "step4", "step5", "data", "work", "scratch"] {
            roles[role] = json!("leaf");
        }
        if tail == Tail::Split {
            roles["exponent"] = json!("leaf");
        }
        MultiplierSlotRequest {
            profile: TOPOLOGY_ID.to_string(),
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
    fn the_ledger_is_native_assembly_unchanged() {
        for (n, tail) in [(128, Tail::Feedback), (2048, Tail::Split)] {
            let req = request(n, tail);
            let out = ReferenceMultiplierProvider.evaluate_multiplier(&req).unwrap();
            let direct = native_assembly::assemble_selected(
                &req.roles,
                u64::from(n),
                req.geom.work_w,
                req.geom.x_w,
                tail,
                &json!({}),
            )
            .unwrap();
            assert_eq!(out.ledger.to_string(), direct.to_string());
            assert_eq!(out.cert.ty.cost.live_q, direct["Q_live"].as_u64().unwrap());
            assert_eq!(out.tree.geometry.unwrap().n, n);
            assert_eq!(out.checked, CHECKED.to_vec());
        }
    }

    #[test]
    fn refusals_stay_with_the_provider() {
        let p = ReferenceMultiplierProvider;
        assert!(p.supports_profile("reference"));
        assert!(!p.supports_profile("quotient_stream"));
        let mut af = request(2048, Tail::Feedback);
        af.ancilla_free = true;
        assert_eq!(p.evaluate_multiplier(&af).unwrap_err().code, "multiplier_selector");
        let mut promoted = request(2048, Tail::Feedback);
        promoted.claimed_assurance = AssuranceGrade::S3;
        assert_eq!(p.evaluate_multiplier(&promoted).unwrap_err().code, "E:assurance-promotion");
        let mut roles = request(2048, Tail::Feedback);
        roles.roles = json!({"step1": "leaf"});
        assert_eq!(p.evaluate_multiplier(&roles).unwrap_err().code, GEOMETRY_LIMIT);
    }
}
