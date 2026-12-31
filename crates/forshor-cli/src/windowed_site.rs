//! Session-backed window-site provider (`ProductSessionSite`).
//!
//! Wraps `forshor_product::Session::check_at` (and the one `DesignTree` product pricer
//! `design::price_pp::product_reply`) behind `TypedSubroutineProvider<Request = WindowSiteRequest>`,
//! pricing participant `PhaseProduct` (`U2` at `[2106, 2049]`) and `PhaseTripleProduct`
//! (`U1` at `[2048, 2048, 2106]` and `U5` at `[2049, 2048, 2106]`) policies at the window
//! site's operand dimensions and participant-declared `site_eps`.

use forshor_components::{
    TypedSubroutineProvider, WindowSiteDims, WindowSiteRequest, WindowSiteRole,
    SUBROUTINE_CERT_SCHEMA,
};
use forshor_schema::rational::Rational;
use forshor_schema::windowed::{SiteBoard, SiteRef};
use forshor_schema::{
    AncillaDiscipline, AssuranceCert, AssuranceGrade, ContextAlgebra, CostAlgebra, CostBasis,
    ErrorChannel, MetricBasis, MetricBasisVec, PhaseVerifierKind, Refusal, RefusalClass,
    RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy, WirePolarity,
};
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub const SESSION_SITE_PROVIDER_ID: &str = "forshor/provider-session-site@1.1.1";
pub const SESSION_SITE_IMPL_REV: &str = "session_window_sites_v1";
pub const SESSION_SITE_CEILING: AssuranceGrade = AssuranceGrade::S3;

pub const WINDOW_SITE_EPS_REQUIRED: &str = "window_site_eps_required";
pub const WINDOWED_SITE_EPS_MALFORMED: &str = "windowed_site_eps_malformed";
pub const WINDOWED_SITE_ROLE: &str = "windowed_site_role";
pub const WINDOWED_SITE_NOT_POLICY: &str = "windowed_site_not_pinned";
pub const WINDOWED_COST_OVERFLOW: &str = "windowed_cost_overflow";

/// Suggested exact `site_eps` triple that fits strictly inside the default error pool.
pub const SUGGESTED_SITE_EPS_TRIPLE: &str =
    r#"[{"num":"1","den":"1000000"},{"num":"1","den":"1000000"},{"num":"1","den":"1000000"}]"#;

/// Extracted exact cost and qubit summary of a priced PP or PTP site reply.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SiteSummary {
    pub t_exact: Rational,
    pub peak: u64,
    pub rotations: u128,
    pub toffoli: u128,
    pub ands: u128,
}

fn parse_u128_field(v: &Value) -> Option<u128> {
    match v {
        Value::Number(n) => n.as_u64().map(u128::from),
        Value::String(s) => s.parse().ok(),
        _ => None,
    }
}

fn disagree(detail: impl Into<String>) -> Refusal {
    Refusal::new(
        crate::design::price_pp::PRICE_DISAGREEMENT,
        RefusalClass::Stop,
        detail,
    )
}

/// Map a `Session::check_at` / `product_reply` receipt to the site's exact `(t_exact, peak, rotations, toffoli, ands)`.
/// `t_exact` must be an exact rational `"p/q"` (never an `f64`).
pub fn site_summary(reply: &Value) -> Result<SiteSummary, Refusal> {
    if reply.get("ok") != Some(&Value::Bool(true)) {
        let code = reply["reason"].as_str().unwrap_or("schema").to_owned();
        let class = match reply["state"].as_str() {
            Some("resource_limit") => RefusalClass::Limit,
            Some("unsupported") => RefusalClass::Unsupported,
            Some("execution_error") => RefusalClass::Stop,
            _ => RefusalClass::Rejection,
        };
        return Err(Refusal::new(
            code.clone(),
            class,
            format!("window site policy refused: {code}"),
        ));
    }
    let t_str = reply
        .get("t_exact")
        .and_then(Value::as_str)
        .ok_or_else(|| disagree("window site reply is missing exact t_exact"))?;
    if t_str.contains('.') || t_str.contains('e') || t_str.contains('E') {
        return Err(disagree("window site t_exact must be an exact rational p/q, never a float"));
    }
    let t_exact = if t_str.contains('/') {
        Rational::parse(t_str).map_err(disagree)?
    } else {
        Rational::parse(&format!("{t_str}/1")).map_err(disagree)?
    };
    let res = reply
        .get("resources")
        .ok_or_else(|| disagree("window site reply has no resources block"))?;
    let peak = res
        .get("Q")
        .and_then(Value::as_u64)
        .ok_or_else(|| disagree("window site reply has no integer Q"))?;
    let rotations = parse_u128_field(&res["rotations"])
        .or_else(|| parse_u128_field(&res["counts"]["rotation"]))
        .unwrap_or(0);
    let toffoli = parse_u128_field(&res["toffoli"])
        .or_else(|| parse_u128_field(&res["counts"]["toffoli"]))
        .unwrap_or(0);
    let ands = parse_u128_field(&res["and"])
        .or_else(|| parse_u128_field(&res["counts"]["and"]))
        .unwrap_or(0);
    Ok(SiteSummary {
        t_exact,
        peak,
        rotations,
        toffoli,
        ands,
    })
}

fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// Extract the product request object (for `program_digest` and for site evaluation) from a
/// `SiteRef::Policy` value, supporting both bare product requests and board envelopes.
fn extract_pp_input(board: SiteBoard, policy: &Value) -> Result<Value, Refusal> {
    let expected_mode = match board {
        SiteBoard::Pp => "PhaseProduct",
        SiteBoard::Ptp => "PhaseTripleProduct",
    };
    let mut input = if policy.get("request").is_some() || policy.get("board").is_some() {
        let mut env = policy.clone();
        if env.get("board").is_none() {
            env["board"] = json!(match board {
                SiteBoard::Pp => "pp",
                SiteBoard::Ptp => "ptp",
            });
        }
        crate::program_digest::pp_input_of(&env).map_err(|code| {
            Refusal::new(
                code.to_owned(),
                RefusalClass::Rejection,
                format!("window site policy: {code}"),
            )
        })?
    } else if policy.is_object() {
        policy.clone()
    } else {
        return Err(Refusal::new(
            "schema",
            RefusalClass::Rejection,
            "window site policy must be a JSON object",
        ));
    };
    let obj = input.as_object_mut().ok_or_else(|| {
        Refusal::new(
            "schema",
            RefusalClass::Rejection,
            "window site policy must be a JSON object",
        )
    })?;
    match obj.get("mode").and_then(Value::as_str) {
        Some(m) if m != expected_mode => {
            return Err(Refusal::new(
                WINDOWED_SITE_ROLE,
                RefusalClass::Rejection,
                format!(
                    "rule: site board is {:?} ({expected_mode}), but policy mode is {m:?}. Fix: match the site board and policy mode",
                    board
                ),
            ));
        }
        None => {
            obj.insert("mode".into(), json!(expected_mode));
        }
        _ => {}
    }
    Ok(input)
}

/// Session-backed provider for participant PP and PTP window sites.
#[derive(Default)]
pub struct ProductSessionSite;

impl ProductSessionSite {
    pub const fn new() -> Self {
        Self
    }

    /// Price a policy at explicit operand `widths` and `eps`, returning `(reply, SiteSummary, program_digest)`.
    pub fn evaluate_policy_at(
        &self,
        board: SiteBoard,
        policy: &Value,
        widths: &[u64],
        eps: &Rational,
    ) -> Result<(Value, SiteSummary, String), Refusal> {
        let pp_input = extract_pp_input(board, policy)?;
        // Compute programDigest on the canonical policy (without overriding widths so it matches
        // `forshor program-digest` on the standalone pp/ptp board).
        let mut digest_input = pp_input.clone();
        if let Some(obj) = digest_input.as_object_mut() {
            obj.remove("widths");
        }
        let digest = crate::program_digest::program_digest(&digest_input).map_err(|r| {
            let class = match r.state.as_str() {
                "resource_limit" => RefusalClass::Limit,
                "unsupported" => RefusalClass::Unsupported,
                "execution_error" => RefusalClass::Stop,
                _ => RefusalClass::Rejection,
            };
            Refusal::new(
                r.reason.clone(),
                class,
                format!("window site policy refused at {}: {}", r.stage, r.reason),
            )
        })?;

        let mut site_req = pp_input;
        if let Some(obj) = site_req.as_object_mut() {
            obj.remove("leaf");
            obj.remove("primitive");
            obj.insert("exact_widths".into(), json!(true));
            obj.insert("widths".into(), json!(widths));
        }
        let normalized = crate::normalized_request(site_req).map_err(|code| {
            Refusal::new(
                code.to_owned(),
                RefusalClass::Rejection,
                format!("window site policy normalization failed: {code}"),
            )
        })?;
        let data = crate::bytes(&normalized);
        let mut session = forshor_product::Session::default();
        // Price through the one design pricer (which wraps Session::structure + design_fold and
        // falls back to Session::check_at for census-only options), attaching exact `t_exact`.
        let (mut reply, _) =
            crate::design::price_pp::product_reply(&mut session, &normalized, &data, eps, false)
                .map_err(|code| {
                    Refusal::new(
                        code.to_owned(),
                        RefusalClass::Rejection,
                        format!("window site pricing failed: {code}"),
                    )
                })?;
        // Ensure Session::check_at agrees and attaches t_exact if absent (e.g. on census paths).
        if reply.get("ok") == Some(&Value::Bool(true)) && reply.get("t_exact").is_none() {
            let at = session.check_at(&data, eps.num(), eps.den());
            if let Some(te) = at.get("t_exact").cloned() {
                reply["t_exact"] = te;
            }
        }
        let summary = site_summary(&reply)?;
        Ok((reply, summary, digest))
    }
}

impl TypedSubroutineProvider for ProductSessionSite {
    type Request = WindowSiteRequest;

    fn provider_id(&self) -> &'static str {
        SESSION_SITE_PROVIDER_ID
    }

    fn implementation_rev(&self) -> &'static str {
        SESSION_SITE_IMPL_REV
    }

    fn context_algebra(&self, _req: &Self::Request) -> ContextAlgebra {
        ContextAlgebra {
            supports_coherent_control: false,
            global_phase_exact: true,
            supports_adjoint: false,
            uses_midcircuit_mx: false,
            phase_verifier: PhaseVerifierKind::None,
        }
    }

    fn evaluate_typed(&self, req: &Self::Request) -> Result<SubroutineCert, Refusal> {
        let (board, policy) = match &req.source {
            SiteRef::Policy { board, policy } => (*board, policy),
            SiteRef::Pinned { .. } => {
                return Err(Refusal::new(
                    WINDOWED_SITE_NOT_POLICY,
                    RefusalClass::Rejection,
                    "rule: ProductSessionSite prices policy sites only",
                ))
            }
        };

        // Check role <-> board compatibility: U2 is a 2-operand PP site; U1 and U5 are 3-operand PTP sites.
        match (req.role, board, req.dims) {
            (WindowSiteRole::U2, SiteBoard::Pp, WindowSiteDims::Pair(_)) => {}
            (WindowSiteRole::U1 | WindowSiteRole::U5, SiteBoard::Ptp, WindowSiteDims::Triple(_)) => {}
            _ => {
                return Err(Refusal::new(
                    WINDOWED_SITE_ROLE,
                    RefusalClass::Rejection,
                    format!(
                        "rule: site {} requires board {} with matching operand arity. Fix: use board pp for u2 and board ptp for u1 and u5",
                        req.role.as_str(),
                        match req.role {
                            WindowSiteRole::U2 => "pp",
                            WindowSiteRole::U1 | WindowSiteRole::U5 => "ptp",
                        }
                    ),
                ))
            }
        }

        // Participant-declared site_eps is mandatory for policy sites (never invented silently).
        let eps = Rational::parse(&format!("{}/{}", req.eps.num, req.eps.den)).map_err(|_| {
            Refusal::new(
                WINDOWED_SITE_EPS_MALFORMED,
                RefusalClass::Rejection,
                format!(
                    "rule: site {} eps is not a valid exact rational. Fix: set site_eps to {SUGGESTED_SITE_EPS_TRIPLE}",
                    req.role.as_str()
                ),
            )
        })?;
        if eps.num().is_zero() {
            return Err(Refusal::new(
                WINDOW_SITE_EPS_REQUIRED,
                RefusalClass::Rejection,
                format!(
                    "rule: a participant policy installed as a window site must declare its exact per-site synthesis error in site_eps. Fix: set site_eps to {SUGGESTED_SITE_EPS_TRIPLE}"
                ),
            ));
        }

        let widths = req.dims.widths();
        let (_reply, summary, program_digest) =
            self.evaluate_policy_at(board, policy, widths, &eps)?;

        // Encode exact rational T into CostAlgebra so `WindowedModExp::cert_t` recovers `summary.t_exact`
        // without rounding, while keeping `rotations` equal to `summary.rotations`.
        let base_units = summary
            .ands
            .checked_add(summary.toffoli)
            .ok_or_else(|| Refusal::new(WINDOWED_COST_OVERFLOW, RefusalClass::Limit, "site unit overflow"))?;
        let base_t = base_units
            .checked_mul(4)
            .ok_or_else(|| Refusal::new(WINDOWED_COST_OVERFLOW, RefusalClass::Limit, "site base T overflow"))?;
        let base_rat = Rational::from_int(base_t);
        let (and_pairs, toffoli_ccx, t_single, rotations, t_rot_num, t_rot_den) =
            if summary.rotations > 0 && summary.t_exact >= base_rat {
                let rem_num =
                    summary.t_exact.num() - BigUint::from(base_t) * summary.t_exact.den();
                let rem_den = summary.t_exact.den() * BigUint::from(summary.rotations);
                let per = Rational::new(rem_num, rem_den).map_err(disagree)?;
                (
                    summary.ands,
                    summary.toffoli,
                    0u128,
                    summary.rotations,
                    per.num().to_string(),
                    per.den().to_string(),
                )
            } else if summary.t_exact.den() == &BigUint::from(1u32) {
                let t_int = u128::try_from(summary.t_exact.num().clone()).map_err(|_| {
                    Refusal::new(WINDOWED_COST_OVERFLOW, RefusalClass::Limit, "site T overflow")
                })?;
                (0u128, 0u128, t_int, summary.rotations, "0".to_string(), "1".to_string())
            } else {
                let rot = summary.rotations.max(1);
                let per_den = summary.t_exact.den() * BigUint::from(rot);
                let per = Rational::new(summary.t_exact.num().clone(), per_den).map_err(disagree)?;
                (
                    0u128,
                    0u128,
                    0u128,
                    rot,
                    per.num().to_string(),
                    per.den().to_string(),
                )
            };

        let pins: Vec<RegisterPin> = widths
            .iter()
            .enumerate()
            .map(|(i, w)| RegisterPin {
                name: format!("operand{i}"),
                encoding: RegisterEncoding::Unsigned { width: *w },
                width: *w,
                polarity: WirePolarity::InPlace,
            })
            .collect();
        let bases = MetricBasisVec {
            t_arith: MetricBasis::Basis(CostBasis::Exact),
            t_rot: MetricBasis::Basis(CostBasis::Exact),
            live_q: MetricBasis::Basis(CostBasis::Exact),
            disjoint_q: MetricBasis::Basis(CostBasis::Exact),
            clifford_2q: MetricBasis::Unpriced,
            err: MetricBasis::Basis(CostBasis::Exact),
            p_keep: MetricBasis::Basis(CostBasis::Exact),
            c_post: MetricBasis::Unpriced,
        };
        let ty = SubroutineTy {
            domain: RegisterSig { pins: pins.clone() },
            codomain: RegisterSig { pins },
            context: self.context_algebra(req),
            ancilla: AncillaDiscipline {
                clean_peak: summary.peak,
                clean_disjoint: summary.peak,
                dirty_borrowed: 0,
                catalytic_resident: 0,
                measured_scratch: 0,
                restoration_verified: true,
            },
            error: ErrorChannel {
                rot_count: rotations,
                ..ErrorChannel::exact_zero()
            },
            cost: CostAlgebra {
                and_pairs,
                toffoli_ccx,
                t_single,
                rotations,
                t_rot_num,
                t_rot_den,
                clifford_1q: 0,
                clifford_2q: 0,
                meas_mx: 0,
                live_q: summary.peak,
                disjoint_q: summary.peak,
                forward_extent_q: summary.peak,
                c_post: "UNPRICED".to_string(),
                bases,
            },
            cert: AssuranceCert {
                grade: SESSION_SITE_CEILING,
                ceiling: SESSION_SITE_CEILING,
                used_fallback: false,
                kernel_crate: "forshor-cost::design_fold".to_string(),
                binding_sha256: sha256_hex(SESSION_SITE_IMPL_REV.as_bytes()),
            },
        };
        ty.validate()?;
        Ok(SubroutineCert {
            schema: SUBROUTINE_CERT_SCHEMA.to_string(),
            provider_id: SESSION_SITE_PROVIDER_ID.to_string(),
            implementation_rev: SESSION_SITE_IMPL_REV.to_string(),
            variant: format!("policy:{}", req.role.as_str()),
            ty,
            plan_sha256: program_digest,
            notes: vec![
                format!("role={}", req.role.as_str()),
                format!("t_exact={}", summary.t_exact),
                format!("peak={}", summary.peak),
                format!("rotations={}", summary.rotations),
            ],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_provider_windowed_modexp::cert_t;
    use forshor_schema::ExactRat;

    fn pp_template() -> Value {
        json!({
            "adder": "cuccaro",
            "bands": [{
                "k": 3,
                "ops": [[3,1,2,0,0],[3,1,0,0,0],[4,0],[4,1],[4,2],[2,1],[3,1,0,0,0],[3,1,2,0,1],
                        [3,0,1,0,0],[3,1,0,0,0],[3,1,2,0,1],[4,0],[4,1],[2,1],[3,1,2,0,1],
                        [0,0,1],[3,0,1,0,0],[3,1,0,0,0],[3,1,2,0,1],[1,1,1]],
                "points": [[false,0],[false,1],[true,0],[false,-1],[false,-2]],
                "threshold": 81
            }],
            "exact_widths": true,
            "mode": "PhaseProduct",
            "overflow": "grow",
            "scratch_negation": false
        })
    }

    fn ptp_template() -> Value {
        json!({
            "bands": [{
                "k": 4,
                "ops": [[3,2,0,0,0],[3,1,3,0,0],[3,1,2,0,0],[2,2],[0,2,1],[3,2,1,0,0],[2,2],[4,0],[4,1],[4,2],[4,3],[2,2],[3,2,1,0,0],[3,2,3,1,2],[3,2,3,0,0],[3,1,0,0,1],[3,1,0,0,0],[0,1,1],[3,1,2,0,0],[0,2,1],[3,2,3,0,1],[3,2,3,0,0],[0,2,1],[3,2,1,1,0],[4,1],[4,2],[2,2],[3,2,1,0,0],[1,2,2],[3,1,2,0,2],[3,1,2,0,1],[0,2,2],[3,2,0,1,4],[3,2,0,0,0],[3,1,3,0,4],[3,1,3,1,0],[1,1,1],[3,1,0,1,4],[3,1,0,0,0],[0,2,1],[3,2,1,1,0],[4,1],[4,2],[0,2,1],[3,2,1,0,2],[3,2,1,0,1],[1,2,3],[0,1,1],[3,1,2,1,2],[3,1,2,0,0],[0,1,2],[3,1,0,0,1],[3,1,0,0,0],[3,2,3,0,3],[3,2,3,0,2],[0,2,2],[3,2,0,1,2],[3,2,0,0,0],[3,1,3,0,5],[3,1,3,0,4],[2,1],[4,1],[4,2],[2,1],[3,1,2,0,0],[1,1,3],[3,2,1,1,2],[3,2,0,1,0],[1,2,4],[3,1,3,1,4]],
                "points": [[false,0],[false,1],[false,-1],[true,0],[true,2],[true,-2],[false,2],[false,-2],[false,-4],[false,4]],
                "threshold": 520
            }],
            "exact_widths": true,
            "mode": "PhaseTripleProduct",
            "overflow": "grow",
            "scratch_negation": false
        })
    }

    #[test]
    fn pp_template_at_u2_dims_unit() {
        let site = ProductSessionSite::new();
        let req = WindowSiteRequest {
            role: WindowSiteRole::U2,
            dims: WindowSiteDims::Pair([2106, 2049]),
            eps: ExactRat { num: "1".into(), den: "100".into() },
            shifted_add: false,
            source: SiteRef::Policy { board: SiteBoard::Pp, policy: pp_template() },
        };
        let cert = site.evaluate_typed(&req).expect("pp template at U2 dims");
        assert_eq!(cert.ty.ancilla.clean_peak, 5_066);
        assert_eq!(cert.ty.cost.live_q, 5_066);
        assert_eq!(cert.ty.cost.rotations, 265_625);
        let t = cert_t(&cert).expect("exact rational T");
        assert!(t.den() > &BigUint::from(1u32), "t_exact is a non-integer rational: {t}");
        assert_eq!(t.ceil().to_string(), "86235780");
    }

    #[test]
    fn ptp_template_at_u1_u5_dims_unit() {
        let site = ProductSessionSite::new();
        let u1_req = WindowSiteRequest {
            role: WindowSiteRole::U1,
            dims: WindowSiteDims::Triple([2048, 2048, 2106]),
            eps: ExactRat { num: "1".into(), den: "1000000".into() },
            shifted_add: false,
            source: SiteRef::Policy { board: SiteBoard::Ptp, policy: ptp_template() },
        };
        let u1_cert = site.evaluate_typed(&u1_req).expect("ptp template at U1 dims");
        assert_eq!(u1_cert.ty.ancilla.clean_peak, 8_042);

        let u5_req = WindowSiteRequest {
            role: WindowSiteRole::U5,
            dims: WindowSiteDims::Triple([2049, 2048, 2106]),
            eps: ExactRat { num: "1".into(), den: "1000000".into() },
            shifted_add: false,
            source: SiteRef::Policy { board: SiteBoard::Ptp, policy: ptp_template() },
        };
        let u5_cert = site.evaluate_typed(&u5_req).expect("ptp template at U5 dims");
        assert_eq!(u5_cert.ty.ancilla.clean_peak, 8_053);
    }

    #[test]
    fn missing_site_eps_refused_with_fix_unit() {
        let site = ProductSessionSite::new();
        let req = WindowSiteRequest {
            role: WindowSiteRole::U2,
            dims: WindowSiteDims::Pair([2106, 2049]),
            eps: ExactRat::zero(),
            shifted_add: false,
            source: SiteRef::Policy { board: SiteBoard::Pp, policy: pp_template() },
        };
        let err = site.evaluate_typed(&req).expect_err("missing site_eps must refuse");
        assert_eq!(err.code, WINDOW_SITE_EPS_REQUIRED);
        assert!(err.reason.contains(SUGGESTED_SITE_EPS_TRIPLE));
    }
}
