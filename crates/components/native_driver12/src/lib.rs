//! Replace selected transforms in a pristine native_assembly::assemble ledger.
//! Inputs are I1's expanded role requests, not module identifiers. An omitted
//! role (or choice:exact) keeps its original split transform and placement.
//! Use {choice:classic,m}, {choice:directCT,t}, {choice:arithmeticCT,t}, or
//! I1 {target:exact|approximate,backend:ross_selinger|catalytic,max_error?}.
//! Rotation counts, including one shared catalyst preparation if needed,
//! remain unpriced. The caller owns synthesis per role and the run budget.
#![forbid(unsafe_code)]

pub mod transforms;

use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use transforms::Scale;

#[derive(Clone, Debug)]
pub enum Choice {
    Native,
    Classic(u64),
    Ct { t: u64, arithmetic: bool },
    Band { catalytic: bool, allowance: Option<(BigUint, u32)> },
    MbLinear { mode_b: bool, allowance: Option<(BigUint, u32)> },
}

fn number(value: &Value, key: &str) -> Result<u64, String> {
    value[key].as_u64().ok_or_else(|| format!("driver integer required: {key}"))
}

// I1 max_error is a family-total decimal in (0,1), never a binary float.
fn allowance(value: &Value) -> Result<(BigUint, u32), String> {
    let (digits, exponent) = value.as_str().and_then(|s| s.split_once("e-"))
        .ok_or("expected max_error as <units>e-<scale>")?;
    let scale = exponent.parse::<u32>().map_err(|_| "max_error scale")?;
    if exponent != scale.to_string()
        || !method_rules::ceiling(digits.as_bytes(), scale)
        || digits.ends_with('0')
    {
        return Err("noncanonical max_error; require (0,1), scale at most 60".into());
    }
    let units = digits.parse::<BigUint>().map_err(|_| "max_error units")?;
    Ok((units, scale))
}

pub fn parse(value: &Value) -> Result<Choice, String> {
    let fields = value.as_object().ok_or("expected driver object")?.len();
    let positive = |key: &str| value[key].as_u64().filter(|n| *n > 0)
        .ok_or_else(|| format!("driver {key} must be positive"));
    if let Some(kind) = value.get("choice") {
        return match (kind.as_str(), fields) {
            (Some("exact"), 1) => Ok(Choice::Native),
            (Some("classic"), 2) => Ok(Choice::Classic(positive("m")?)),
            (Some("directCT" | "arithmeticCT"), 2) => Ok(Choice::Ct {
                t: positive("t")?, arithmetic: kind == "arithmeticCT",
            }),
            _ => Err("unknown driver or stacked fields".into()),
        };
    }
    match value["backend"].as_str() {
        Some("mb_linear_a" | "mb_linear_b") => {
            let mode_b = value["backend"] == "mb_linear_b";
            let has_cert = value.get("expander_cert").is_some();
            if has_cert && !mode_b {
                return Err("unknown QFT target or stacked fields".into());
            }
            if let Some(cert) = value.get("expander_cert") {
                if !cert.is_object()
                    || cert.get("m").and_then(Value::as_u64).is_none_or(|m| m < 4 || m % 4 != 0)
                    || cert.get("d").and_then(Value::as_u64).is_none_or(|d| d == 0)
                    || cert.get("h_rows").and_then(Value::as_array).is_none_or(Vec::is_empty)
                {
                    return Err("E:mb-qft-no-certificate".into());
                }
            }
            let base_fields = fields - usize::from(has_cert);
            match (value["target"].as_str(), base_fields) {
                (Some("exact"), 2) => Ok(Choice::MbLinear { mode_b, allowance: None }),
                (Some("approximate"), 3) => Ok(Choice::MbLinear {
                    mode_b,
                    allowance: Some(allowance(&value["max_error"])?),
                }),
                _ => Err("unknown QFT target or stacked fields".into()),
            }
        }
        Some("ross_selinger" | "catalytic") => {
            let catalytic = value["backend"] == "catalytic";
            match (value["target"].as_str(), fields) {
                (Some("exact"), 2) if !catalytic => Ok(Choice::Native),
                (Some("exact"), 2) => Ok(Choice::Band { catalytic, allowance: None }),
                (Some("approximate"), 3) => Ok(Choice::Band {
                    catalytic, allowance: Some(allowance(&value["max_error"])?),
                }),
                _ => Err("unknown QFT target or stacked fields".into()),
            }
        }
        _ => Err("unsupported QFT backend".into()),
    }
}

fn is_driver_role(role: &str) -> bool {
    if matches!(role, "data" | "work" | "scratch" | "exponent") {
        return true;
    }
    role.strip_prefix("exponent_")
        .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
}

fn selections<'a>(roles: &Value, choices: &'a Value) -> Result<Vec<(&'a str, Choice)>, String> {
    let roles = roles.as_object().ok_or("expected I1 role object")?;
    let mut selected = Vec::new();
    for (role, value) in choices.as_object().ok_or("expected driver choices object")? {
        if !is_driver_role(role.as_str())
            || roles.get(role).is_none_or(Value::is_null)
        {
            return Err(format!("inactive driver role: {role}"));
        }
        let choice = parse(value).map_err(|e| format!("{role}: {e}"))?;
        selected.push((role.as_str(), choice));
    }
    Ok(selected)
}

/// Check the choice grammar and role activity before widths are available.
pub fn validate(roles: &Value, choices: &Value) -> Result<(), String> {
    selections(roles, choices).map(drop)
}

fn add(a: u64, b: u64) -> Result<u64, String> {
    a.checked_add(b).ok_or_else(|| "driver layout overflow".into())
}

fn span(ledger: &Value, role: &str) -> Result<u64, String> {
    let range = &ledger["disjoint_half_open"][role];
    let start = range[0].as_u64().ok_or("missing window start")?;
    range[1].as_u64().and_then(|end| end.checked_sub(start)).ok_or_else(|| "invalid window".into())
}

// A dimension match alone is insufficient: data and work can coincide.
fn locate(
    ledger: &Value,
    parts: &[Value],
    role: &str,
    request: &Value,
) -> Result<(usize, u64, u64), String> {
    let mut hits = parts.iter().enumerate().filter(|(_, part)| part["role"] == role);
    let (index, part) = hits.next().ok_or("missing QFT part")?;
    let reference = &part["reference"];
    let w = number(reference, "xw")?;
    let calls = number(part, "count")?;
    if hits.next().is_some()
        || reference["zw"] != 0
        || reference["controlled"] != false
        || span(ledger, role)? != w
        || !(1..=native_param::MAX_WIDTH).contains(&w)
        || calls == 0
    {
        return Err(format!("invalid, ambiguous or out-of-range QFT: {role}"));
    }
    let kernel = if request == "leaf" {
        "unbalanced_terminal"
    } else {
        let raw = serde_json::to_vec(request).map_err(|e| e.to_string())?;
        if reference["request_sha256"] != format!("{:x}", Sha256::digest(raw)) {
            return Err(format!("QFT request mismatch: {role}"));
        }
        match request["overflow"].as_str() {
            Some("grow") => "grow",
            Some("shave") => "internal_borrow",
            _ => return Err("unsupported QFT request".into()),
        }
    };
    if reference["kernel"] != kernel {
        return Err(format!("expected pristine I1 QFT at {role}"));
    }
    Ok((index, w, calls))
}

fn charged_part(
    role: &str,
    calls: u64,
    base: &BigUint,
    rotations: &BigUint,
    peak: u64,
    reference: Value,
) -> Value {
    json!({"role":role, "count":calls, "phase_extra":peak, "reference":reference,
        "per_call":{"base_T":base.to_string(), "rotations":rotations.to_string()},
        "base_T":(base * calls).to_string(), "rotations":(rotations * calls).to_string()})
}

/// One run. error_ppb_ceil rounds the aggregate omission bound up ONCE;
/// reserved_ppb_ceil also respects full #397 max_error declarations. Neither
/// includes synthesis, preparation error, repetitions or a fitted T price.
pub fn apply(roles: &Value, ledger: &Value, choices: &Value) -> Result<Value, String> {
    let mut parts = ledger["parts"].as_array().ok_or("missing I1 parts")?.clone();
    let mut sites = Vec::new();
    let mut max_width = 0;
    for (role, choice) in selections(roles, choices)? {
        let (index, w, calls) = locate(ledger, &parts, role, &roles[role])?;
        max_width = max_width.max(w);
        sites.push((role, choice, index, w, calls));
    }
    let scale = Scale::new(max_width);
    let mut omitted = BigUint::zero();
    let mut reserved = BigUint::zero();
    let mut changes = json!({});
    let mut required_synthesis = json!({});
    let (mut owner_growth, mut serial, mut catalyst) = (0, 0, 0);
    for (role, choice, index, w, calls) in sites {
        if choices[role]["backend"] == "ross_selinger" {
            required_synthesis[role] = json!("ross_selinger");
        }
        if matches!(choice, Choice::Native) {
            changes[role] = json!({"choice":choices[role],"width":w,"calls":calls,"native":true});
            continue;
        }
        let change = scale.evaluate(&roles[role], w, calls, choice)
            .map_err(|e| format!("{role}: {e}"))?;
        let need = add(change.halves[0], change.halves[1])?;
        let growth = need.saturating_sub(number(&ledger["reserve_need"], role)?);
        owner_growth = add(owner_growth, growth)?;
        serial = serial.max(change.serial);
        catalyst = catalyst.max(change.catalyst);
        omitted += &change.bound;
        reserved += change.declaration.as_ref().unwrap_or(&change.bound);
        let reference = json!({"kernel":"driver12", "selection":choices[role], "xw":w,
            "zw":0,"controlled":false,"half_reserves":change.halves, "workspace":need,
            "serial":change.serial,"catalyst":change.catalyst,"source":parts[index]["reference"]});
        parts[index] = charged_part(
            role, calls, &change.base, &change.rotations, change.workspace, reference,
        );
        changes[role] = json!({"choice":choices[role], "width":w, "calls":calls,
            "parameter":change.parameter, "owner_increment":growth,
            "error_ppb_ceil":scale.ppb(&change.bound)?, "workspace":change.workspace,
            "catalyst":change.catalyst});
    }
    if catalyst > 0 {
        if catalyst < 4 {
            return Err("#397 requires a shared catalyst of at least four bits".into());
        }
        // One persistent gradient: one T, b-3 independently priced rotations.
        required_synthesis["catalyst"] = json!("ross_selinger");
        parts.push(charged_part(
            "catalyst", 1, &1u32.into(), &(catalyst - 3).into(), 0,
            json!({"kernel":"phase_gradient_prep", "width":catalyst}),
        ));
    }
    // Frozen product placements still own their original windows. Grow only
    // a deficient owner; ladder temporaries reuse the serial window. The
    // gradient cannot share either pool and stays live throughout the run.
    let mut peak = 0;
    for part in &parts {
        peak = peak.max(number(part, "phase_extra")?);
    }
    let original = number(ledger, "disjoint_extra")?;
    let serial_growth = serial.saturating_sub(span(ledger, "serial_temporaries")?);
    let disjoint = add(original, add(owner_growth, serial_growth)?)?.max(peak);
    let extra = add(disjoint - original, catalyst)?;
    add(number(ledger, "Q_disjoint")?, extra)?;
    Ok(json!({"parts":parts, "extra_q":extra, "total_live_extra":add(peak,catalyst)?,
        "evidence":{"error_ppb_ceil":scale.ppb(&omitted)?, "reserved_ppb_ceil":scale.ppb(&reserved)?, "reserved_units60":scale.units60(&reserved),
            "scope":"one run; omission only; price all rotations including catalyst preparation by role",
            "changes":changes, "required_synthesis":required_synthesis,
            "catalyst":catalyst, "owner_increment":owner_growth,
            "serial_increment":serial_growth}}))
}

