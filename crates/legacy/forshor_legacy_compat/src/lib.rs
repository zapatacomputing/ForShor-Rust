#![forbid(unsafe_code)]

pub mod groups;
mod json_scan;
pub mod rules;
pub mod selectors;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub use groups::{find_group, GroupCategory, ParityGroup, PARITY_GROUPS_33};
pub use selectors::{
    disposition_for, find_selector, CompatDisposition, ProfileMode, SelectorRow, MENU_SELECTORS_123,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BehaviorVersion {
    #[serde(rename = "legacy-397-102")]
    Legacy397_102,
    #[serde(rename = "legacy-102-typed")]
    Legacy102Typed,
    #[serde(rename = "legacy-397-python-pool-permissive")]
    Legacy397PythonPoolPermissive,
    #[serde(rename = "e1-f1-uncontrolled-kicks")]
    E1F1UncontrolledKicks,
    #[serde(rename = "g1-l1-controlled-kicks")]
    G1L1ControlledKicks,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum RefusalCode {
    #[serde(rename = "E:legacy-capability-unsupported")]
    CapabilityUnsupported,
    #[serde(rename = "E:legacy-staged-disabled")]
    StagedDisabled,
    #[serde(rename = "E:legacy-ex06-bound")]
    Ex06Bound,
    #[serde(rename = "E:legacy-ex07-version-mismatch")]
    Ex07VersionMismatch,
    #[serde(rename = "E:legacy-con-conflict")]
    ConConflict,
    #[serde(rename = "E:legacy-malformed")]
    Malformed,
    #[serde(rename = "E:legacy-unknown-selector")]
    UnknownSelector,
}

impl RefusalCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CapabilityUnsupported => "E:legacy-capability-unsupported",
            Self::StagedDisabled => "E:legacy-staged-disabled",
            Self::Ex06Bound => "E:legacy-ex06-bound",
            Self::Ex07VersionMismatch => "E:legacy-ex07-version-mismatch",
            Self::ConConflict => "E:legacy-con-conflict",
            Self::Malformed => "E:legacy-malformed",
            Self::UnknownSelector => "E:legacy-unknown-selector",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Refusal {
    pub code: RefusalCode,
    pub stage: String,
    pub reason: String,
}

impl Refusal {
    pub fn new(code: RefusalCode, stage: &str, reason: &str) -> Self {
        Self { code, stage: stage.to_owned(), reason: reason.to_owned() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CompatRequest {
    Selector {
        axis: String,
        value: String,
        mode: ProfileMode,
    },
    Ex06Pool {
        ceilings: Vec<String>,
        behavior_version: BehaviorVersion,
    },
    Ex07Kick {
        step: u8,
        max_gradient_bits: u32,
        readout: String,
        behavior_version: BehaviorVersion,
    },
    Ex07PredictionCheck {
        source_index: u16,
        claimed_priced: bool,
        behavior_version: BehaviorVersion,
    },
    Con01Driver {
        route: String,
        has_driver: bool,
        overflow: String,
        parent_route_matched: bool,
    },
    Con02Rule125 {
        scaled_route: String,
        comparator_backend: Option<String>,
        comparator_approx: bool,
        has_comparator_method: bool,
        approx_on_cut_family: bool,
    },
    Con03Composed {
        readout: String,
        hybrid: bool,
        has_b2: bool,
        has_rotations_leaf: bool,
        has_cma: bool,
        has_catalytic_step: bool,
        has_step4_cat: bool,
        method_on_driver_family: bool,
        has_any_method: bool,
        coherent_non_exp_design: bool,
    },
    Con04Profile {
        profile: String,
    },
    StagedFeature {
        feature: String,
        plain_band_shave_only: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompatVerdict {
    pub ok: bool,
    pub disposition: CompatDisposition,
    pub detail: String,
    pub refusal: Option<Refusal>,
    pub request_sha256: String,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn ok_verdict(disposition: CompatDisposition, detail: &str, req_sha: String) -> CompatVerdict {
    CompatVerdict { ok: true, disposition, detail: detail.to_owned(), refusal: None, request_sha256: req_sha }
}

fn err_verdict(refusal: Refusal, req_sha: String) -> CompatVerdict {
    let detail = format!("{} ({}): {}", refusal.code.as_str(), refusal.stage, refusal.reason);
    CompatVerdict {
        ok: false,
        disposition: CompatDisposition::ExplicitUnsupportedWithCode,
        detail,
        refusal: Some(refusal),
        request_sha256: req_sha,
    }
}

pub fn classify_request(req: &CompatRequest) -> CompatVerdict {
    let req_bytes = serde_json::to_vec(req).unwrap_or_default();
    let req_sha = sha256_hex(&req_bytes);
    classify_request_with_sha(req, req_sha)
}

fn classify_request_with_sha(req: &CompatRequest, req_sha: String) -> CompatVerdict {
    match req {
        CompatRequest::Selector { axis, value, mode } => {
            let Some(row) = find_selector(axis, value) else {
                return err_verdict(
                    Refusal::new(RefusalCode::UnknownSelector, "menu", "unknown legacy axis/value"),
                    req_sha,
                );
            };
            let disp = disposition_for(row, *mode);
            if disp == CompatDisposition::ExplicitUnsupportedWithCode {
                return err_verdict(
                    Refusal::new(
                        RefusalCode::CapabilityUnsupported,
                        "compose",
                        &format!("{} ({}={}) lacks parameterized compose route", row.id, row.axis, row.value),
                    ),
                    req_sha,
                );
            }
            ok_verdict(disp, &format!("{}:{} ({})", row.id, row.group, row.route), req_sha)
        }
        CompatRequest::Ex06Pool { ceilings, behavior_version } => {
            match rules::check_ex06_ceilings(ceilings, *behavior_version) {
                Ok(()) => ok_verdict(CompatDisposition::SupportedParametric, "pool_admitted", req_sha),
                Err(r) => err_verdict(r, req_sha),
            }
        }
        CompatRequest::Ex07Kick { step, max_gradient_bits, readout, behavior_version } => {
            match rules::check_ex07_kick(*step, *max_gradient_bits, readout, *behavior_version) {
                Ok(tag) => ok_verdict(CompatDisposition::SupportedFixedCompat, tag, req_sha),
                Err(r) => err_verdict(r, req_sha),
            }
        }
        CompatRequest::Ex07PredictionCheck { source_index, claimed_priced, behavior_version } => {
            match rules::verify_ex07_index_prediction(*source_index, *claimed_priced, *behavior_version) {
                Ok(state) => ok_verdict(CompatDisposition::SupportedFixedCompat, state, req_sha),
                Err(r) => err_verdict(r, req_sha),
            }
        }
        CompatRequest::Con01Driver { route, has_driver, overflow, parent_route_matched } => {
            match rules::check_con01_driver_route(route, *has_driver, overflow, *parent_route_matched) {
                Ok(tag) => ok_verdict(CompatDisposition::SupportedFixedCompat, tag, req_sha),
                Err(r) => err_verdict(r, req_sha),
            }
        }
        CompatRequest::Con02Rule125 {
            scaled_route, comparator_backend, comparator_approx, has_comparator_method, approx_on_cut_family,
        } => match rules::check_con02_rule125(
            scaled_route, comparator_backend.as_deref(), *comparator_approx, *has_comparator_method, *approx_on_cut_family,
        ) {
            Ok(tag) => ok_verdict(CompatDisposition::SupportedFixedCompat, tag, req_sha),
            Err(r) => err_verdict(r, req_sha),
        },
        CompatRequest::Con03Composed {
            readout, hybrid, has_b2, has_rotations_leaf, has_cma, has_catalytic_step,
            has_step4_cat, method_on_driver_family, has_any_method, coherent_non_exp_design,
        } => match rules::check_con03_composed(
            readout, *hybrid, *has_b2, *has_rotations_leaf, *has_cma, *has_catalytic_step,
            *has_step4_cat, *method_on_driver_family, *has_any_method, *coherent_non_exp_design,
        ) {
            Ok(tag) => ok_verdict(CompatDisposition::SupportedFixedCompat, tag, req_sha),
            Err(r) => err_verdict(r, req_sha),
        },
        CompatRequest::Con04Profile { profile } => match rules::check_con04_profile(profile) {
            Ok(tag) => ok_verdict(CompatDisposition::SupportedFixedCompat, tag, req_sha),
            Err(r) => err_verdict(r, req_sha),
        },
        CompatRequest::StagedFeature { feature, plain_band_shave_only } => {
            match rules::check_staged_profile(feature, *plain_band_shave_only) {
                Ok(tag) => ok_verdict(CompatDisposition::SupportedFixedCompat, tag, req_sha),
                Err(r) => err_verdict(r, req_sha),
            }
        }
    }
}

pub fn classify_json_bytes(input: &[u8]) -> CompatVerdict {
    let req_sha = sha256_hex(input);
    if input.is_empty() || input.len() > 65_536 {
        return err_verdict(
            Refusal::new(RefusalCode::Malformed, "decode", "empty or oversized legacy request"),
            req_sha,
        );
    }
    let trimmed = match json_scan::pre_scan_json_object(input) {
        Ok(s) => s,
        Err(reason) => {
            return err_verdict(
                Refusal::new(RefusalCode::Malformed, "decode", reason),
                req_sha,
            );
        }
    };
    match serde_json::from_str::<CompatRequest>(trimmed) {
        Ok(req) => classify_request_with_sha(&req, req_sha),
        Err(_) => err_verdict(
            Refusal::new(RefusalCode::Malformed, "decode", "invalid JSON or schema for legacy compat request"),
            req_sha,
        ),
    }
}
