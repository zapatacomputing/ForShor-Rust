use crate::{BehaviorVersion, Refusal, RefusalCode};

/// Zero-float exact decimal ceiling parser for `<units>e-<scale>`.
/// Enforces `#102 ErrorCeiling.scale <= 60` under `Legacy102Typed` and exact pool `< 5/1000`.
pub fn check_ex06_ceilings(ceilings: &[String], version: BehaviorVersion) -> Result<(), Refusal> {
    if ceilings.is_empty() {
        return Err(Refusal::new(RefusalCode::Malformed, "pool", "empty ceiling list"));
    }
    let mut max_scale: usize = 3;
    let mut parsed: Vec<(Vec<u8>, usize)> = Vec::with_capacity(ceilings.len());
    for raw in ceilings {
        let Some((u_str, s_str)) = raw.split_once("e-") else {
            return Err(Refusal::new(RefusalCode::Malformed, "pool", "expected <units>e-<scale>"));
        };
        if u_str.is_empty()
            || s_str.is_empty()
            || !u_str.bytes().all(|b| b.is_ascii_digit())
            || !s_str.bytes().all(|b| b.is_ascii_digit())
        {
            return Err(Refusal::new(RefusalCode::Malformed, "pool", "non-digit decimal ceiling"));
        }
        if (u_str.len() > 1 && u_str.starts_with('0')) || (s_str.len() > 1 && s_str.starts_with('0')) {
            return Err(Refusal::new(RefusalCode::Ex06Bound, "pool", "noncanonical_ceiling"));
        }
        let scale: usize = s_str
            .parse()
            .map_err(|_| Refusal::new(RefusalCode::Ex06Bound, "pool", "noncanonical_ceiling"))?;
        let nonzero = u_str.bytes().any(|b| b != b'0');
        if !nonzero || scale == 0 || u_str.len() > scale {
            return Err(Refusal::new(RefusalCode::Ex06Bound, "pool", "allowance_out_of_unit_interval"));
        }
        if scale > 60 && version != BehaviorVersion::Legacy397PythonPoolPermissive {
            return Err(Refusal::new(RefusalCode::Ex06Bound, "pool", "noncanonical_ceiling"));
        }
        if scale > 256 {
            return Err(Refusal::new(RefusalCode::Malformed, "pool", "scale exceeds hard cap 256"));
        }
        if scale > max_scale {
            max_scale = scale;
        }
        let digits: Vec<u8> = u_str.bytes().map(|b| b - b'0').collect();
        parsed.push((digits, scale));
    }
    // Exact base-10 fractional sum over [0..max_scale] compared strictly against 0.005.
    let mut frac = vec![0u8; max_scale];
    let mut int_carry: u32 = 0;
    for (digits, scale) in parsed {
        let mut carry: u8 = 0;
        for idx in 0..digits.len() {
            let pos = scale - 1 - idx;
            let d = digits[digits.len() - 1 - idx];
            let sum = frac[pos] + d + carry;
            frac[pos] = sum % 10;
            carry = sum / 10;
        }
        let mut p = scale.saturating_sub(digits.len());
        while carry > 0 {
            if p == 0 {
                int_carry += u32::from(carry);
                break;
            }
            p -= 1;
            let sum = frac[p] + carry;
            frac[p] = sum % 10;
            carry = sum / 10;
        }
    }
    let strictly_below_pool = int_carry == 0 && frac[0] == 0 && frac[1] == 0 && frac[2] < 5;
    if !strictly_below_pool {
        return Err(Refusal::new(RefusalCode::Ex06Bound, "pool", "budget_exhausted"));
    }
    Ok(())
}

pub fn check_ex07_kick(
    step: u8,
    max_gradient_bits: u32,
    readout: &str,
    version: BehaviorVersion,
) -> Result<&'static str, Refusal> {
    if !(4..=32).contains(&max_gradient_bits) {
        return Err(Refusal::new(RefusalCode::ConConflict, "kick", "R:kick-bits"));
    }
    match version {
        BehaviorVersion::Legacy397_102 | BehaviorVersion::Legacy102Typed | BehaviorVersion::Legacy397PythonPoolPermissive => {
            if step != 2 && step != 4 {
                return Err(Refusal::new(RefusalCode::ConConflict, "kick", "R:kick-step"));
            }
            if readout != "semiclassical" {
                return Err(Refusal::new(RefusalCode::ConConflict, "kick", "R:kick-route"));
            }
            Ok("legacy_selective_kick_admitted")
        }
        BehaviorVersion::E1F1UncontrolledKicks => {
            if step != 2 && step != 4 {
                return Err(Refusal::new(RefusalCode::ConConflict, "kick", "selective_kick_conflict"));
            }
            Ok("e1_f1_kick_admitted")
        }
        BehaviorVersion::G1L1ControlledKicks => {
            if !matches!(step, 1 | 2 | 4 | 5) {
                return Err(Refusal::new(RefusalCode::ConConflict, "kick", "selective_kick_conflict"));
            }
            if step == 1 || step == 5 {
                Ok("G1:controlled_kick|legacy:selective_kick_scope")
            } else {
                Ok("g1_l1_kick_admitted")
            }
        }
    }
}

pub fn verify_ex07_index_prediction(
    source_index: u16,
    claimed_priced: bool,
    version: BehaviorVersion,
) -> Result<&'static str, Refusal> {
    if source_index != 121 && source_index != 131 {
        return Err(Refusal::new(RefusalCode::Malformed, "ex07", "index must be 121 or 131"));
    }
    let expected_priced = matches!(version, BehaviorVersion::G1L1ControlledKicks);
    if claimed_priced != expected_priced {
        return Err(Refusal::new(
            RefusalCode::Ex07VersionMismatch,
            "ex07",
            "EX-07 prediction disagrees with adjudicated behavior_version",
        ));
    }
    Ok(if expected_priced { "native_kick" } else { "refused" })
}

pub fn check_con01_driver_route(
    route: &str,
    has_driver: bool,
    overflow: &str,
    parent_route_matched: bool,
) -> Result<&'static str, Refusal> {
    if !matches!(route, "band" | "tree_bands") || !matches!(overflow, "grow" | "shave") {
        return Err(Refusal::new(RefusalCode::Malformed, "route", "unknown CON-01 route or overflow"));
    }
    if route == "tree_bands" && overflow == "shave" {
        return Err(Refusal::new(RefusalCode::StagedDisabled, "source", "R:shave-pending"));
    }
    if !has_driver {
        return Ok("plain_coherent_no_driver_control");
    }
    if !parent_route_matched {
        return Err(Refusal::new(RefusalCode::ConConflict, "parent", "R:pp-input-policy"));
    }
    match (route, overflow) {
        ("band", "grow") => Err(Refusal::new(RefusalCode::ConConflict, "format", "driver-flag")),
        ("tree_bands", "grow") => Ok("tree_selection_record_dispatched"),
        (_, "shave") => Err(Refusal::new(RefusalCode::StagedDisabled, "source", "R:shave-pending")),
        _ => Err(Refusal::new(RefusalCode::Malformed, "route", "unknown CON-01 route")),
    }
}

pub fn check_con02_rule125(
    scaled_route: &str,
    comparator_backend: Option<&str>,
    comparator_approx: bool,
    has_comparator_method: bool,
    approx_on_cut_family: bool,
) -> Result<&'static str, Refusal> {
    if approx_on_cut_family {
        return Err(Refusal::new(RefusalCode::ConConflict, "hybrid", "R:cmp-approx-stacked"));
    }
    let is_b = matches!(scaled_route, "B-Y" | "B-ext" | "B-pp");
    if !is_b && scaled_route != "A" {
        return Err(Refusal::new(RefusalCode::Malformed, "hybrid", "unknown scaled_route"));
    }
    if comparator_approx {
        if is_b || comparator_backend != Some("catalytic") {
            return Err(Refusal::new(RefusalCode::ConConflict, "hybrid", "R:cmp-approx-inside"));
        }
        return Ok("route_A_catalytic_approx_admitted");
    }
    let scaled_member_only = is_b && comparator_backend != Some("catalytic");
    if scaled_member_only && has_comparator_method {
        return Err(Refusal::new(RefusalCode::ConConflict, "hybrid", "R:fallback-catalytic"));
    }
    Ok(if scaled_member_only { "scaledMemberOnly" } else { "full_comparator_admitted" })
}

pub fn check_con03_composed(
    readout: &str,
    hybrid: bool,
    has_b2: bool,
    has_rotations_leaf: bool,
    has_cma: bool,
    has_catalytic_step: bool,
    has_step4_cat: bool,
    method_on_driver_family: bool,
    has_any_method: bool,
    coherent_non_exp_design: bool,
) -> Result<&'static str, Refusal> {
    if has_catalytic_step && readout != "semiclassical" {
        return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:semiclassical"));
    }
    if hybrid {
        if has_step4_cat {
            return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:cmp-step4-method"));
        }
        return Ok("composed_hybrid_driver_admitted");
    }
    if has_cma {
        return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:leaf-aqft"));
    }
    if readout != "semiclassical" {
        if coherent_non_exp_design {
            return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:semiclassical"));
        }
        if has_b2 {
            return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:exclusive"));
        }
        if has_rotations_leaf {
            return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:leaf-aqft"));
        }
        return Ok("composed_coherent_driver_admitted");
    }
    if method_on_driver_family || (has_b2 && has_any_method) {
        return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:aqft-synthesis"));
    }
    if has_b2 && has_catalytic_step {
        return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:exclusive"));
    }
    if has_rotations_leaf && has_catalytic_step {
        return Err(Refusal::new(RefusalCode::ConConflict, "driver", "R:leaf-aqft"));
    }
    Ok("composed_measured_driver_admitted")
}

pub const CON04_EXCLUDED_PROFILES: [&str; 7] = [
    "splitStep4Kicks",
    "splitStep2FallbackStep4Kicks",
    "quotientExact",
    "quotientCatalytic",
    "quotientBandedDataCatalyticWork",
    "quotientFallbackDataCatalyticWork",
    "quotientStep2Fallback",
];

pub fn check_con04_profile(profile: &str) -> Result<&'static str, Refusal> {
    if CON04_EXCLUDED_PROFILES.contains(&profile) {
        return Err(Refusal::new(
            RefusalCode::CapabilityUnsupported,
            "source",
            "typed-only #102 profile is not offered on legacy #397 source menu",
        ));
    }
    if profile == "reference" {
        return Ok("reference_profile_admitted");
    }
    Err(Refusal::new(RefusalCode::UnknownSelector, "source", "unknown full-run profile"))
}

pub fn check_staged_profile(kind: &str, plain_band_shave_only: bool) -> Result<&'static str, Refusal> {
    match kind {
        "shave_plain_band" if plain_band_shave_only => Ok("legacy_397_plain_shave_admitted"),
        "shave_plain_band" | "shave_expanded" | "shave_tree" | "shave_with_explicit_default" => {
            Err(Refusal::new(
                RefusalCode::StagedDisabled,
                "source",
                "R:shave-pending",
            ))
        }
        "windowed_submission" => Err(Refusal::new(
            RefusalCode::StagedDisabled,
            "source",
            "R:window-staged-held",
        )),
        _ => Err(Refusal::new(RefusalCode::UnknownSelector, "source", "unknown staged kind")),
    }
}
