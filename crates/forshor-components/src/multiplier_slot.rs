//! Layer-2 trait slot for the controlled-multiplier topology of an order-finding run
//! (`MultiplierTopologySlot`).
//!
//! A topology provider turns one request (profile, register geometry, module roles,
//! exponent, readout tail, Fourier selection) into the assembled ledger of the run
//! before rotation synthesis, a design tree, the refinement checks it ran and a
//! subroutine certificate. Each topology lives in its own provider crate; the
//! consumer holds a [`MultiplierTopologyRegistry`] and dispatches on the profile
//! without knowing any individual topology. Zero sibling-provider coupling, zero floats.
#![forbid(unsafe_code)]

use forshor_schema::{
    AssuranceGrade, DesignTree, ExponentSpec, OrderFindingGeometry, RefusalObject, SubroutineCert,
    Tail, VerdictClass,
};

/// One multiplier-topology evaluation request.
#[derive(Clone, Debug, PartialEq)]
pub struct MultiplierSlotRequest {
    /// `"reference"`, `"quotient-*"` or `"split-*"`, as the selector names it.
    pub profile: String,
    /// Register geometry (`n`, work, scratch); never bare width literals.
    pub geom: OrderFindingGeometry,
    /// The checked module bound to each role.
    pub roles: serde_json::Value,
    pub exponent: ExponentSpec,
    pub tail: Tail,
    /// The Fourier selection (`{}` when none).
    pub fourier: serde_json::Value,
    /// `true` when the request names its exponent registers explicitly.
    pub multi_mode: bool,
    pub ancilla_free: bool,
    pub claimed_assurance: AssuranceGrade,
}

/// One multiplier-topology evaluation result.
#[derive(Clone, Debug, PartialEq)]
pub struct MultiplierSlotOutput {
    /// The assembled ledger, byte-for-byte what the consumer prices.
    pub ledger: serde_json::Value,
    pub tree: DesignTree,
    /// The refinement checks this topology ran.
    pub checked: Vec<&'static str>,
    pub cert: SubroutineCert,
}

/// A multiplier topology behind the slot.
pub trait MultiplierTopologyProvider: Send + Sync {
    fn topology_id(&self) -> &'static str;
    fn supports_profile(&self, profile: &str) -> bool;
    fn evaluate_multiplier(
        &self,
        req: &MultiplierSlotRequest,
    ) -> Result<MultiplierSlotOutput, RefusalObject>;
}

/// A refusal raised by a provider. `rule_id` is the code, which is how the rule
/// table keys its rows; the consumer resolves message and fix from that table.
pub fn slot_refusal(code: &str, class: VerdictClass, message: impl Into<String>) -> RefusalObject {
    RefusalObject {
        code: code.to_string(),
        class,
        rule_id: code.to_string(),
        message: message.into(),
        fix: String::new(),
        facts: None,
    }
}

/// Check an output against the request: a valid tree, a valid certificate whose
/// grade does not exceed the request's claim, and a non-empty check list.
pub fn validate_multiplier_output(
    req: &MultiplierSlotRequest,
    out: &MultiplierSlotOutput,
) -> Result<(), RefusalObject> {
    let refuse = |m: String| slot_refusal("E:multiplier-slot-contract", VerdictClass::Fault, m);
    out.tree
        .validate()
        .map_err(|r| refuse(format!("design tree: {}", r.reason)))?;
    out.cert
        .ty
        .validate()
        .map_err(|r| refuse(format!("certificate: {}", r.reason)))?;
    if out.cert.ty.cert.grade.rank() > req.claimed_assurance.rank() {
        return Err(refuse("certificate grade exceeds the claimed assurance".into()));
    }
    if out.checked.is_empty() {
        return Err(refuse("a topology must name the checks it ran".into()));
    }
    Ok(())
}

/// Deterministic registry of multiplier-topology providers, first match wins.
#[derive(Default)]
pub struct MultiplierTopologyRegistry {
    providers: Vec<Box<dyn MultiplierTopologyProvider>>,
}

impl MultiplierTopologyRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register(&mut self, provider: Box<dyn MultiplierTopologyProvider>) {
        self.providers.push(provider);
    }

    pub fn find(&self, profile: &str) -> Option<&dyn MultiplierTopologyProvider> {
        self.providers
            .iter()
            .find(|p| p.supports_profile(profile))
            .map(|p| p.as_ref())
    }

    pub fn topology_ids(&self) -> Vec<&'static str> {
        self.providers.iter().map(|p| p.topology_id()).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, ContextAlgebra, CostAlgebra, CostBasis, Connector,
        ErrorChannel, MetricBasis, MetricBasisVec, Node, PhaseVerifierKind, RegisterEncoding,
        RegisterPin, RegisterSig, SubroutineTy, Tree, WirePolarity, DESIGN_TREE_SCHEMA,
    };
    use serde_json::json;

    struct Mock;

    fn cert(grade: AssuranceGrade, live_q: u64) -> SubroutineCert {
        let pin = |name: &str| RegisterPin {
            name: name.into(),
            encoding: RegisterEncoding::Unsigned { width: 8 },
            width: 8,
            polarity: WirePolarity::InPlace,
        };
        let exact = MetricBasis::Basis(CostBasis::Exact);
        SubroutineCert {
            schema: crate::SUBROUTINE_CERT_SCHEMA.into(),
            provider_id: "mock".into(),
            implementation_rev: "mock".into(),
            variant: "mock".into(),
            ty: SubroutineTy {
                domain: RegisterSig { pins: vec![pin("x")] },
                codomain: RegisterSig { pins: vec![pin("x")] },
                context: ContextAlgebra {
                    supports_coherent_control: false,
                    global_phase_exact: true,
                    supports_adjoint: false,
                    uses_midcircuit_mx: false,
                    phase_verifier: PhaseVerifierKind::None,
                },
                ancilla: AncillaDiscipline {
                    clean_peak: 0,
                    clean_disjoint: 0,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: 0,
                    restoration_verified: false,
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
                    live_q,
                    disjoint_q: live_q,
                    forward_extent_q: live_q,
                    c_post: "UNPRICED".into(),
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
                    grade,
                    ceiling: AssuranceGrade::S2,
                    used_fallback: false,
                    kernel_crate: "mock".into(),
                    binding_sha256: "0".repeat(64),
                },
            },
            plan_sha256: "0".repeat(64),
            notes: vec![],
        }
    }

    fn tree(geom: OrderFindingGeometry) -> DesignTree {
        DesignTree {
            schema: DESIGN_TREE_SCHEMA.into(),
            geometry: Some(geom),
            root: Tree::Conn {
                conn: Connector::Seq,
                children: vec![Tree::Node(Node {
                    provider: "mock".into(),
                    params: Default::default(),
                    coherent: true,
                    adjointable: true,
                })],
            },
        }
    }

    impl MultiplierTopologyProvider for Mock {
        fn topology_id(&self) -> &'static str {
            "mock"
        }
        fn supports_profile(&self, profile: &str) -> bool {
            profile == "mock" || profile == "mock-variant"
        }
        fn evaluate_multiplier(
            &self,
            req: &MultiplierSlotRequest,
        ) -> Result<MultiplierSlotOutput, RefusalObject> {
            if req.ancilla_free {
                return Err(slot_refusal("multiplier_selector", VerdictClass::Rule, "no"));
            }
            let out = MultiplierSlotOutput {
                ledger: json!({"Q_live": 8}),
                tree: tree(req.geom),
                checked: vec!["mock_check"],
                cert: cert(req.claimed_assurance, 8),
            };
            validate_multiplier_output(req, &out)?;
            Ok(out)
        }
    }

    fn request(profile: &str) -> MultiplierSlotRequest {
        let geom = OrderFindingGeometry::for_n(2048).unwrap();
        MultiplierSlotRequest {
            profile: profile.into(),
            geom,
            roles: json!({}),
            exponent: ExponentSpec::single(geom.x_w, true).unwrap(),
            tail: Tail::Feedback,
            fourier: json!({}),
            multi_mode: false,
            ancilla_free: false,
            claimed_assurance: AssuranceGrade::S1,
        }
    }

    #[test]
    fn registry_dispatches_on_profile_and_refuses_through_the_provider() {
        let mut reg = MultiplierTopologyRegistry::new();
        assert!(reg.find("mock").is_none());
        reg.register(Box::new(Mock));
        assert_eq!(reg.topology_ids(), vec!["mock"]);
        let p = reg.find("mock-variant").expect("a variant profile finds its topology");
        assert_eq!(p.topology_id(), "mock");
        assert!(reg.find("reference").is_none());

        let out = p.evaluate_multiplier(&request("mock")).unwrap();
        assert_eq!(out.ledger["Q_live"], 8);
        assert_eq!(out.tree.geometry.unwrap().n, 2048);
        assert_eq!(out.checked, vec!["mock_check"]);

        let mut af = request("mock");
        af.ancilla_free = true;
        let err = p.evaluate_multiplier(&af).unwrap_err();
        assert_eq!((err.code.as_str(), err.rule_id.as_str()), ("multiplier_selector", "multiplier_selector"));
    }

    #[test]
    fn contract_refuses_promotion_empty_checks_and_bad_trees() {
        let req = request("mock");
        let good = MultiplierSlotOutput {
            ledger: json!({}),
            tree: tree(req.geom),
            checked: vec!["c"],
            cert: cert(AssuranceGrade::S1, 8),
        };
        assert!(validate_multiplier_output(&req, &good).is_ok());

        let mut promoted = good.clone();
        promoted.cert = cert(AssuranceGrade::S2, 8);
        assert_eq!(
            validate_multiplier_output(&req, &promoted).unwrap_err().code,
            "E:multiplier-slot-contract"
        );

        let mut unchecked = good.clone();
        unchecked.checked.clear();
        assert!(validate_multiplier_output(&req, &unchecked).is_err());

        let mut empty = good.clone();
        empty.tree.root = Tree::Conn { conn: Connector::Seq, children: vec![] };
        assert!(validate_multiplier_output(&req, &empty).is_err());

        let mut zero_q = good;
        zero_q.cert = cert(AssuranceGrade::S1, 0);
        assert!(validate_multiplier_output(&req, &zero_q).is_err());
    }
}
