//! Layer-2 provider: the built-in catalog of window sites, as pinned receipts.
//!
//! A windowed modular exponentiation installs three phase-product sites per window
//! (U1, U2 and U5). This crate answers for the six built-in ones: three two-operand
//! sites for U2 and three three-operand sites for U1 and U5. Each entry is a
//! RECEIPT, not a model: its T count and its workspace were read off one reviewed
//! construction at one pinned set of operand widths, and this crate hands them back
//! unchanged. It derives nothing and scales nothing, so a design that asks for other
//! widths is refused (`windowed_catalog_width`) rather than extrapolated.
//!
//! The shifted-add form of a site is a different circuit, so it carries its own
//! pinned saving; the caller never subtracts anything itself.
//!
//! Hard invariants: `#![forbid(unsafe_code)]`, zero `f32`/`f64`, zero sibling-provider
//! dependencies, `checked_*` arithmetic only.
#![forbid(unsafe_code)]

use forshor_components::{
    TypedSubroutineProvider, WindowSiteDims, WindowSiteRequest, WindowSiteRole,
    SUBROUTINE_CERT_SCHEMA, WINDOWED_CATALOG_WIDTH_CODE, WINDOWED_CATALOG_WIDTH_FIX,
    WINDOWED_CATALOG_WIDTH_MESSAGE,
};
use forshor_schema::windowed::SiteRef;
use forshor_schema::{
    AncillaDiscipline, AssuranceCert, AssuranceGrade, ContextAlgebra, CostAlgebra, CostBasis,
    ErrorChannel, MetricBasis, MetricBasisVec, PhaseVerifierKind, Refusal, RefusalClass,
    RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy, WirePolarity,
};
use sha2::{Digest, Sha256};

pub const PINNED_SITE_PROVIDER_ID: &str = "forshor/provider-pinned-site@1.1.1";
pub const PINNED_SITE_IMPL_REV: &str = "pinned_window_sites_v1";
/// Assurance ceiling: these are receipts of a reviewed construction, not a
/// kernel-checked derivation, so they never claim more than S3.
pub const PINNED_SITE_CEILING: AssuranceGrade = AssuranceGrade::S3;

/// A site this catalog does not hold.
pub const SITE_UNKNOWN_CODE: &str = "windowed_site_unknown";
/// A site asked of this catalog in a role it was not pinned for.
pub const SITE_ROLE_CODE: &str = "windowed_site_role";
/// A policy site asked of the built-in catalog.
pub const SITE_NOT_PINNED_CODE: &str = "windowed_site_not_pinned";

/// The operand widths every catalog receipt was pinned at.
pub const PINNED_U2_DIMS: [u64; 2] = [2106, 2049];
pub const PINNED_U1_DIMS: [u64; 3] = [2048, 2048, 2106];
pub const PINNED_U5_DIMS: [u64; 3] = [2049, 2048, 2106];

/// One pinned site receipt: the total T of the site as it is installed in a
/// window, the saving its shifted-add form makes, and the workspace it holds at
/// its busiest instant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SiteReceipt {
    pub id: &'static str,
    pub role: WindowSiteRole,
    pub total_t: u128,
    pub shifted_add_saving_t: u128,
    pub workspace_q: u64,
}

impl SiteReceipt {
    /// The T this receipt bills for the form the request installs.
    pub fn t_for(&self, shifted_add: bool) -> Result<u128, Refusal> {
        if !shifted_add {
            return Ok(self.total_t);
        }
        self.total_t.checked_sub(self.shifted_add_saving_t).ok_or_else(|| {
            refuse(
                "cost_overflow",
                format!("the shifted-add saving of {} exceeds its T", self.id),
                "report the catalog entry",
            )
        })
    }

    pub fn dims(&self) -> WindowSiteDims {
        match self.role {
            WindowSiteRole::U2 => WindowSiteDims::Pair(PINNED_U2_DIMS),
            WindowSiteRole::U1 => WindowSiteDims::Triple(PINNED_U1_DIMS),
            WindowSiteRole::U5 => WindowSiteDims::Triple(PINNED_U5_DIMS),
        }
    }
}

/// The six built-in sites: three for U2, three each for U1 and U5.
///
/// Provenance: each row is the reviewed construction's own count at the pinned
/// widths above, as published with the windowed track.
pub const CATALOG: &[SiteReceipt] = &[
    // --- two-operand sites, installed at U2 ---
    SiteReceipt {
        id: "native-u2-2106x2049",
        role: WindowSiteRole::U2,
        total_t: 2_635_376,
        shifted_add_saving_t: 6_192,
        workspace_q: 96_886,
    },
    SiteReceipt {
        id: "shaved-pp",
        role: WindowSiteRole::U2,
        total_t: 255_883_804,
        shifted_add_saving_t: 14_976,
        workspace_q: 96_886,
    },
    SiteReceipt {
        id: "shaved-tree-pp",
        role: WindowSiteRole::U2,
        total_t: 279_447_338,
        shifted_add_saving_t: 2_304,
        workspace_q: 96_886,
    },
    // --- three-operand sites, installed at U1 ---
    SiteReceipt {
        id: "native-u1u5-2049x2048x2106",
        role: WindowSiteRole::U1,
        total_t: 18_381_624,
        shifted_add_saving_t: 6_192,
        workspace_q: 358_579,
    },
    SiteReceipt {
        id: "ptp21",
        role: WindowSiteRole::U1,
        total_t: 84_373_052_601,
        shifted_add_saving_t: 8_184,
        workspace_q: 358_579,
    },
    SiteReceipt {
        id: "p01-roster",
        role: WindowSiteRole::U1,
        total_t: 136_557_563_009,
        shifted_add_saving_t: 34_428,
        workspace_q: 358_579,
    },
    // --- the same three constructions, installed at U5 ---
    SiteReceipt {
        id: "native-u1u5-2049x2048x2106",
        role: WindowSiteRole::U5,
        total_t: 18_382_260,
        shifted_add_saving_t: 6_192,
        workspace_q: 358_228,
    },
    SiteReceipt {
        id: "ptp21",
        role: WindowSiteRole::U5,
        total_t: 84_546_721_523,
        shifted_add_saving_t: 8_184,
        workspace_q: 358_228,
    },
    SiteReceipt {
        id: "p01-roster",
        role: WindowSiteRole::U5,
        total_t: 134_729_265_690,
        shifted_add_saving_t: 34_428,
        workspace_q: 358_228,
    },
];

/// The catalog row for one id in one role.
pub fn receipt(id: &str, role: WindowSiteRole) -> Option<&'static SiteReceipt> {
    CATALOG.iter().find(|r| r.id == id && r.role == role)
}

/// Every id this catalog holds, in catalog order, without repeats.
pub fn ids() -> Vec<&'static str> {
    let mut out: Vec<&'static str> = Vec::new();
    for r in CATALOG {
        if !out.contains(&r.id) {
            out.push(r.id);
        }
    }
    out
}

fn refuse(code: &str, detail: impl AsRef<str>, fix: &str) -> Refusal {
    Refusal::new(
        code,
        RefusalClass::Rejection,
        format!("{}. Fix: {fix}", detail.as_ref()),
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

pub struct PinnedSiteProvider;

impl PinnedSiteProvider {
    pub const fn new() -> Self {
        Self
    }

    /// The catalog row this request names, with its widths checked against the
    /// widths the row was pinned at.
    pub fn lookup(&self, req: &WindowSiteRequest) -> Result<&'static SiteReceipt, Refusal> {
        let id = match &req.source {
            SiteRef::Pinned { id } => id.as_str(),
            SiteRef::Policy { .. } => {
                return Err(refuse(
                    SITE_NOT_PINNED_CODE,
                    "this provider holds the built-in catalog only, and the design names a policy site",
                    "price the policy on its own board",
                ))
            }
        };
        let any_role = CATALOG.iter().any(|r| r.id == id);
        let row = receipt(id, req.role).ok_or_else(|| {
            if any_role {
                refuse(
                    SITE_ROLE_CODE,
                    format!("the catalog site {id:?} is not pinned for the {} role", req.role.as_str()),
                    "install it in the role it was pinned for",
                )
            } else {
                refuse(
                    SITE_UNKNOWN_CODE,
                    format!("no built-in site is named {id:?}"),
                    "name one of the built-in sites, or use a pp/ptp policy site",
                )
            }
        })?;
        if req.dims != row.dims() {
            return Err(Refusal::new(
                WINDOWED_CATALOG_WIDTH_CODE,
                RefusalClass::Rejection,
                format!(
                    "{WINDOWED_CATALOG_WIDTH_MESSAGE}: {} is pinned at {:?}, the design asks for {:?}. Fix: {WINDOWED_CATALOG_WIDTH_FIX}",
                    row.id,
                    row.dims().widths(),
                    req.dims.widths()
                ),
            ));
        }
        Ok(row)
    }
}

impl Default for PinnedSiteProvider {
    fn default() -> Self {
        Self::new()
    }
}

impl TypedSubroutineProvider for PinnedSiteProvider {
    type Request = WindowSiteRequest;

    fn provider_id(&self) -> &'static str {
        PINNED_SITE_PROVIDER_ID
    }

    fn implementation_rev(&self) -> &'static str {
        PINNED_SITE_IMPL_REV
    }

    fn context_algebra(&self, _req: &Self::Request) -> ContextAlgebra {
        // Each site is a diagonal phase construction with a measured suffix: it
        // is never run under coherent control and never adjointed in place.
        ContextAlgebra {
            supports_coherent_control: false,
            global_phase_exact: true,
            supports_adjoint: false,
            uses_midcircuit_mx: true,
            phase_verifier: PhaseVerifierKind::F2SymbolicAll2M,
        }
    }

    fn evaluate_typed(&self, req: &Self::Request) -> Result<SubroutineCert, Refusal> {
        let row = self.lookup(req)?;
        let t = row.t_for(req.shifted_add)?;
        let widths = req.dims.widths();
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
        let ty = SubroutineTy {
            domain: RegisterSig { pins: pins.clone() },
            codomain: RegisterSig { pins },
            context: self.context_algebra(req),
            ancilla: AncillaDiscipline {
                clean_peak: row.workspace_q,
                clean_disjoint: row.workspace_q,
                dirty_borrowed: 0,
                catalytic_resident: 0,
                measured_scratch: row.workspace_q,
                restoration_verified: true,
            },
            error: ErrorChannel::exact_zero(),
            cost: CostAlgebra {
                // the receipt counts T gates, not AND pairs: it is carried as T
                // and never re-derived from a gate count this crate did not see
                and_pairs: 0,
                toffoli_ccx: 0,
                t_single: t,
                rotations: 0,
                t_rot_num: "0".to_string(),
                t_rot_den: "1".to_string(),
                clifford_1q: 0,
                clifford_2q: 0,
                meas_mx: 0,
                live_q: row.workspace_q,
                disjoint_q: row.workspace_q,
                forward_extent_q: row.workspace_q,
                c_post: "UNPRICED".to_string(),
                bases,
            },
            cert: AssuranceCert {
                grade: PINNED_SITE_CEILING,
                ceiling: PINNED_SITE_CEILING,
                used_fallback: false,
                kernel_crate: "none (pinned receipt)".to_string(),
                binding_sha256: sha256_hex(PINNED_SITE_IMPL_REV.as_bytes()),
            },
        };
        ty.validate()?;
        let bytes = serde_json::to_vec(&ty).expect("SubroutineTy serialization is infallible");
        Ok(SubroutineCert {
            schema: SUBROUTINE_CERT_SCHEMA.to_string(),
            provider_id: PINNED_SITE_PROVIDER_ID.to_string(),
            implementation_rev: PINNED_SITE_IMPL_REV.to_string(),
            variant: format!("{}:{}", row.id, row.role.as_str()),
            ty,
            plan_sha256: sha256_hex(&bytes),
            notes: vec![
                format!("site={}", row.id),
                format!("role={}", row.role.as_str()),
                format!("t={t}"),
                format!("shifted_add={}", req.shifted_add),
                format!("workspace_q={}", row.workspace_q),
            ],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::ExactRat;

    fn request(id: &str, role: WindowSiteRole, dims: WindowSiteDims) -> WindowSiteRequest {
        WindowSiteRequest {
            role,
            dims,
            eps: ExactRat::zero(),
            shifted_add: false,
            source: SiteRef::Pinned { id: id.to_string() },
        }
    }

    fn native(role: WindowSiteRole) -> WindowSiteRequest {
        match role {
            WindowSiteRole::U2 => request(
                "native-u2-2106x2049",
                role,
                WindowSiteDims::Pair(PINNED_U2_DIMS),
            ),
            WindowSiteRole::U1 => request(
                "native-u1u5-2049x2048x2106",
                role,
                WindowSiteDims::Triple(PINNED_U1_DIMS),
            ),
            WindowSiteRole::U5 => request(
                "native-u1u5-2049x2048x2106",
                role,
                WindowSiteDims::Triple(PINNED_U5_DIMS),
            ),
        }
    }

    fn t_of(cert: &SubroutineCert) -> u128 {
        cert.ty.cost.t_single
    }

    #[test]
    fn native_sites_carry_their_pinned_t() {
        let p = PinnedSiteProvider::new();
        let u1 = t_of(&p.evaluate_typed(&native(WindowSiteRole::U1)).expect("u1"));
        let u2 = t_of(&p.evaluate_typed(&native(WindowSiteRole::U2)).expect("u2"));
        let u5 = t_of(&p.evaluate_typed(&native(WindowSiteRole::U5)).expect("u5"));
        assert_eq!(u1, 18_381_624);
        assert_eq!(u2, 2_635_376);
        assert_eq!(u5, 18_382_260);
        assert_eq!(u1 + u2 + u5, 39_399_260);
    }

    #[test]
    fn shifted_add_is_its_own_price() {
        let p = PinnedSiteProvider::new();
        let mut req = native(WindowSiteRole::U2);
        req.shifted_add = true;
        assert_eq!(t_of(&p.evaluate_typed(&req).expect("u2")), 2_635_376 - 6_192);
    }

    #[test]
    fn workspace_travels_with_the_receipt() {
        let p = PinnedSiteProvider::new();
        let cert = p.evaluate_typed(&native(WindowSiteRole::U1)).expect("u1");
        assert_eq!(cert.ty.ancilla.clean_peak, 358_579);
        let cert = p.evaluate_typed(&native(WindowSiteRole::U5)).expect("u5");
        assert_eq!(cert.ty.ancilla.clean_peak, 358_228);
        let cert = p.evaluate_typed(&native(WindowSiteRole::U2)).expect("u2");
        assert_eq!(cert.ty.ancilla.clean_peak, 96_886);
    }

    #[test]
    fn other_widths_are_refused_not_extrapolated() {
        let p = PinnedSiteProvider::new();
        let req = request(
            "native-u2-2106x2049",
            WindowSiteRole::U2,
            WindowSiteDims::Pair([4154, 4097]),
        );
        let e = p.evaluate_typed(&req).expect_err("other widths");
        assert_eq!(e.code, WINDOWED_CATALOG_WIDTH_CODE);
        assert!(e.reason.contains("pp/ptp policy site"), "{}", e.reason);
    }

    #[test]
    fn unknown_site_and_wrong_role_are_told_apart() {
        let p = PinnedSiteProvider::new();
        let e = p
            .evaluate_typed(&request(
                "no-such-site",
                WindowSiteRole::U2,
                WindowSiteDims::Pair(PINNED_U2_DIMS),
            ))
            .expect_err("unknown");
        assert_eq!(e.code, SITE_UNKNOWN_CODE);
        let e = p
            .evaluate_typed(&request(
                "ptp21",
                WindowSiteRole::U2,
                WindowSiteDims::Pair(PINNED_U2_DIMS),
            ))
            .expect_err("wrong role");
        assert_eq!(e.code, SITE_ROLE_CODE);
    }

    #[test]
    fn a_policy_site_is_not_this_catalog_s_business() {
        let p = PinnedSiteProvider::new();
        let mut req = native(WindowSiteRole::U2);
        req.source = SiteRef::Policy {
            board: forshor_schema::windowed::SiteBoard::Pp,
            policy: serde_json::json!({}),
        };
        assert_eq!(
            p.evaluate_typed(&req).expect_err("policy").code,
            SITE_NOT_PINNED_CODE
        );
    }

    #[test]
    fn the_catalog_holds_three_sites_in_each_shape() {
        assert_eq!(ids().len(), 6);
        for role in [WindowSiteRole::U1, WindowSiteRole::U2, WindowSiteRole::U5] {
            assert_eq!(CATALOG.iter().filter(|r| r.role == role).count(), 3);
        }
    }
}
