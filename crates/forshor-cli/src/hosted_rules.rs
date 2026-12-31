//! `--hosted-rules`: the rows that hosted intake applies and the raw binary does not, so that a local run with
//! the flag refuses exactly what the hosted check refuses for the same request.
//!
//! Applied here (decidable from the request alone): `split_step_compare_not_offered`,
//! `shave_options` (overflow `shave` beside adder `gidney`), `delta_not_preset` and, on board `compose`,
//! `compose_ancilla_free_not_offered`. Each reply carries the code and
//! the message and fix of the row of the same id in the rule table (`rules_table::RULES`).
//!
//! Not applied here:
//! - Rows that need the submission index (a policy the participant or anyone else already submitted); only the
//!   hosted check can see the index.
//! - `compose_ancilla_free_not_offered` for a `full` board design that routes to the composed wire format: that
//!   request is rewritten by the board before the composed options exist, so only the composed request itself
//!   (board `compose`) is checked here.
//! - The shape of a PhaseProduct input (`pp_input`), which the hosted check reads from the catalog entry it names.
//!
//! Without the flag nothing here runs and every reply is byte-identical to a build without this module.

use serde_json::Value;

/// The error budgets of the boards.
const DELTA_PRESETS: [(u128, u128); 4] = [(1, 100), (3, 10_000), (1, 10_000), (1, 1_000_000)];
const DELTA_PRESET_NAMES: [&str; 4] = ["1e-2", "3e-4", "1e-4", "1e-6"];

/// Multiplier tags that route to the split_step_compare topology.
const SPLIT_TAGS: [&str; 6] = [
    "split_step_compare",
    "splitCompare",
    "split-step4-kicks",
    "splitStep4Kicks",
    "split-step2-fallback-step4-kicks",
    "splitStep2FallbackStep4Kicks",
];

/// The code of the first hosted-only row the request breaks, if any.
pub fn refusal(request: &Value) -> Option<&'static str> {
    if let Some(code) = delta_refusal(request) {
        return Some(code);
    }
    if let Some(code) = walk(request) {
        return Some(code);
    }
    if request.get("board").and_then(Value::as_str) == Some("compose") && compose_ancilla_free_refused(request) {
        return Some("compose_ancilla_free_not_offered");
    }
    if let Some(code) = transform_instance_refusal(request) {
        return Some(code);
    }
    None
}

fn transform_instance_refusal(request: &Value) -> Option<&'static str> {
    let req = request.as_object()?;
    let transforms = present(req, "transforms")?.as_object()?;
    if present(transforms, "bases").is_some() {
        return Some("transform_instance_not_board");
    }
    let n_bits = req
        .get("sizes")
        .and_then(Value::as_array)
        .and_then(|s| s.first())
        .and_then(|s| s.get("n"))
        .and_then(Value::as_u64)
        .and_then(|n| u32::try_from(n).ok())
        .unwrap_or(2048);
    if let Some(m) = present(transforms, "modulus") {
        let parsed = forshor_schema::parse_positive_biguint(m, 4933).ok();
        if parsed.as_ref() != Some(&forshor_schema::geometry::board_modulus_for_n(n_bits)) {
            return Some("transform_instance_not_board");
        }
    }
    if let Some(a) = present(transforms, "base") {
        let parsed = forshor_schema::parse_positive_biguint(a, 4933).ok();
        if parsed.as_ref() != Some(&forshor_schema::geometry::board_base(n_bits)) {
            return Some("transform_instance_not_board");
        }
    }
    None
}

/// The composed wire keys an ancilla-free design may carry, and its module keys, transforms and multipliers.
const AF_COMPOSE_KEYS: [&str; 22] = [
    "schema", "title", "legacyCompat", "delta", "phaseProductEntry", "experiment", "board", "contract_version", "modules",
    "use", "readout", "power_order", "synthesis", "pool_ppb", "shares_ppb", "limit_ppb", "sizes", "plan_sha256", "fourier",
    "transforms", "leaf", "multiplier",
];
const AF_MODULE_KEYS: [&str; 6] = ["mode", "bands", "exact_widths", "overflow", "scratch_negation", "sliced_add"];
const AF_TRANSFORM_KEYS: [&str; 3] = ["modulus", "selective_kick", "catalytic"];
const AF_UNCONTROLLED_STEPS: [&str; 2] = ["step2", "step4"];
const AF_MULTIPLIERS: [&str; 3] = ["reference", "quotient_stream", "quotientStream"];

fn present<'a>(map: &'a serde_json::Map<String, Value>, key: &str) -> Option<&'a Value> {
    map.get(key).filter(|v| !v.is_null())
}

/// True when a composed request runs an ancilla-free product (a module at overflow `shave`) beside an option that is
/// not offered with it; a design whose modules all grow is never refused here.
fn compose_ancilla_free_refused(request: &Value) -> bool {
    let Some(req) = request.as_object() else { return false };
    let Some(modules) = req.get("modules").and_then(Value::as_object) else { return false };
    if !modules.values().any(|m| m.get("overflow").is_some_and(has_shave)) {
        return false;
    }
    for m in modules.values() {
        let Some(m) = m.as_object() else { return true };
        if m.get("overflow").is_some_and(Value::is_array) || m.keys().any(|k| !AF_MODULE_KEYS.contains(&k.as_str())) {
            return true;
        }
        if m.get("scratch_negation") == Some(&Value::Bool(true)) || m.get("sliced_add") == Some(&Value::Bool(true)) {
            return true;
        }
    }
    if req.keys().any(|k| !AF_COMPOSE_KEYS.contains(&k.as_str())) {
        return true;
    }
    if let Some(mult) = present(req, "multiplier") {
        let ok = match mult {
            Value::String(t) => AF_MULTIPLIERS.contains(&t.as_str()),
            Value::Object(o) => {
                o.len() == 1 && o.get("topology").and_then(Value::as_str).is_some_and(|t| AF_MULTIPLIERS.contains(&t))
            }
            _ => false,
        };
        if !ok {
            return true;
        }
    }
    if let Some(leaf) = present(req, "leaf") {
        if leaf.get("form").and_then(Value::as_str) != Some("rotations") {
            return true;
        }
    }
    if let Some(transforms) = present(req, "transforms") {
        let Some(t) = transforms.as_object() else { return true };
        if t.keys().any(|k| !AF_TRANSFORM_KEYS.contains(&k.as_str())) {
            return true;
        }
        for key in ["selective_kick", "catalytic"] {
            if let Some(steps) = present(t, key) {
                match steps.as_object() {
                    Some(s) if s.keys().all(|k| AF_UNCONTROLLED_STEPS.contains(&k.as_str())) => {}
                    _ => return true,
                }
            }
        }
    }
    false
}

fn delta_refusal(request: &Value) -> Option<&'static str> {
    let delta = request.get("delta")?.as_str()?;
    if DELTA_PRESET_NAMES.contains(&delta) {
        return None;
    }
    // Only a well-formed value that is not a preset is refused here; anything else is for the ordinary checks.
    let (num, den) = if let Some((p, q)) = delta.split_once('/') {
        (parse_positive(p)?, parse_positive(q)?)
    } else if let Some((c, s)) = delta.split_once("e-") {
        let scale: u32 = parse_positive(s)?.try_into().ok()?;
        (parse_positive(c)?, 10u128.checked_pow(scale)?)
    } else {
        return None;
    };
    for (a, b) in DELTA_PRESETS {
        if num.checked_mul(b)? == a.checked_mul(den)? {
            return None;
        }
    }
    Some("delta_not_preset")
}

fn parse_positive(text: &str) -> Option<u128> {
    if text.is_empty() || text.starts_with('0') || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

fn multiplier_is_split(value: &Value) -> bool {
    match value {
        Value::String(tag) => SPLIT_TAGS.contains(&tag.as_str()),
        Value::Object(map) => ["topology", "profile"]
            .iter()
            .any(|k| map.get(*k).and_then(Value::as_str).is_some_and(|t| SPLIT_TAGS.contains(&t))),
        _ => false,
    }
}

fn has_shave(overflow: &Value) -> bool {
    match overflow {
        Value::String(s) => s == "shave",
        Value::Array(items) => items.iter().any(|x| x == "shave"),
        _ => false,
    }
}

fn walk(value: &Value) -> Option<&'static str> {
    match value {
        Value::Object(map) => {
            if map.get("multiplier").is_some_and(multiplier_is_split) {
                return Some("split_step_compare_not_offered");
            }
            if map.get("overflow").is_some_and(has_shave) && map.get("adder").and_then(Value::as_str) == Some("gidney") {
                return Some("shave_options");
            }
            map.values().find_map(walk)
        }
        Value::Array(items) => items.iter().find_map(walk),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn every_code_it_returns_is_a_registered_row() {
        for code in [
            "split_step_compare_not_offered",
            "shave_options",
            "delta_not_preset",
            "compose_ancilla_free_not_offered",
            "transform_instance_not_board",
        ] {
            let r = crate::rules_table::find_rule(code).unwrap_or_else(|| panic!("{code} has no row"));
            assert_eq!(r.id, code);
        }
    }

    #[test]
    fn split_step_compare_in_every_spelling_is_refused() {
        for m in [
            json!("split_step_compare"),
            json!("splitCompare"),
            json!("split-step4-kicks"),
            json!({"topology": "splitCompare"}),
            json!({"profile": "splitStep2FallbackStep4Kicks"}),
        ] {
            let req = json!({"board": "compose", "modules": {"a": {"multiplier": m.clone()}}, "multiplier": m});
            assert_eq!(refusal(&req), Some("split_step_compare_not_offered"), "{req}");
        }
        assert_eq!(refusal(&json!({"board": "compose", "multiplier": "reference"})), None);
        assert_eq!(refusal(&json!({"board": "compose", "multiplier": {"topology": "quotient_stream"}})), None);
    }

    #[test]
    fn tap_merge_is_routed_to_the_shave_and_compose_checks() {
        assert_eq!(refusal(&json!({"overflow": "shave", "tap_merge": true})), None);
        assert_eq!(refusal(&json!({"modules": {"m": {"overflow": "shave", "u4_merge": true}}})), None);
        assert_eq!(refusal(&json!({"tap_merge": false, "u4_merge": false})), None);
    }

    #[test]
    fn shave_beside_gidney_only() {
        assert_eq!(refusal(&json!({"overflow": "shave", "adder": "gidney"})), Some("shave_options"));
        assert_eq!(refusal(&json!({"overflow": ["grow", "shave"], "adder": "gidney"})), Some("shave_options"));
        assert_eq!(refusal(&json!({"overflow": "grow", "adder": "gidney"})), None);
        assert_eq!(refusal(&json!({"overflow": "shave", "adder": "cuccaro"})), None);
    }

    #[test]
    fn delta_presets_and_exact_spellings_pass_everything_else_is_refused() {
        for ok in ["1e-2", "3e-4", "1e-4", "1e-6", "1/100", "10e-3", "30e-5", "2/200"] {
            assert_eq!(refusal(&json!({"delta": ok})), None, "{ok}");
        }
        for bad in ["5e-3", "1/50", "2e-2"] {
            assert_eq!(refusal(&json!({"delta": bad})), Some("delta_not_preset"), "{bad}");
        }
        // Not well formed, or not a string: left to the ordinary checks.
        for other in [json!("abc"), json!(0.01), json!("")] {
            assert_eq!(refusal(&json!({"delta": other})), None);
        }
    }

    #[test]
    fn ancilla_free_compose_beside_unoffered_options() {
        let base = |extra: Value| {
            let mut r = json!({"board": "compose", "modules": {"a": {"mode": "PhaseProduct", "overflow": "shave"}},
                               "multiplier": "reference"});
            for (k, v) in extra.as_object().unwrap() {
                r[k] = v.clone();
            }
            r
        };
        let code = Some("compose_ancilla_free_not_offered");
        assert_eq!(refusal(&base(json!({}))), None);
        assert_eq!(refusal(&base(json!({"multiplier": {"topology": "quotient_stream"}}))), None);
        assert_eq!(refusal(&base(json!({"leaf": {"form": "rotations"}, "leaf_x": null}))), code);
        assert_eq!(refusal(&base(json!({"leaf": {"form": "rotations"}}))), None);
        assert_eq!(refusal(&base(json!({"leaf": {"form": "signed_product"}}))), code);
        assert_eq!(refusal(&base(json!({"multiplier": {"topology": "reference", "profile": "p"}}))), code);
        assert_eq!(refusal(&base(json!({"iqft": "x"}))), code);
        assert_eq!(refusal(&base(json!({"transforms": {"catalytic": {"step2": {}}}}))), None);
        assert_eq!(refusal(&base(json!({"transforms": {"catalytic": {"step1": {}}}}))), code);
        assert_eq!(refusal(&json!({"board": "compose", "modules": {"a": {"overflow": ["grow", "shave"]}}})), code);
        assert_eq!(refusal(&json!({"board": "compose", "modules": {"a": {"overflow": "shave", "tree": {}}}})), code);
        // A growing design, or another board, is not this row's business.
        assert_eq!(refusal(&json!({"board": "compose", "modules": {"a": {"overflow": "grow"}}, "iqft": "x"})), None);
        assert_eq!(refusal(&base(json!({"board": "full", "iqft": "x"}))), None);
    }
}
