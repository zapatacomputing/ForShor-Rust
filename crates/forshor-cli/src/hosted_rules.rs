//! `--hosted-rules`: the rows that hosted intake applies and the raw binary does not, so that a local run with
//! the flag refuses exactly what the hosted check refuses for the same request.
//!
//! Applied here (decidable from the request alone): `split_step_compare_not_offered`, `tap_merge_not_offered`,
//! `shave_options` (overflow `shave` beside adder `gidney`) and `delta_not_preset`. Each reply carries the code and
//! the message and fix of the row of the same id in the rule table (`rules_table::RULES`).
//!
//! Not applied here:
//! - Rows that need the submission index (a policy the participant or anyone else already submitted); only the
//!   hosted check can see the index.
//! - `compose_ancilla_free_not_offered`, whose check reads the whole composed design (every module, transform and
//!   leaf together) and is applied by the hosted check and the starter pack alone.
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
    walk(request)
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
            if ["tap_merge", "u4_merge"].iter().any(|k| map.get(*k) == Some(&Value::Bool(true))) {
                return Some("tap_merge_not_offered");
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
        for code in ["split_step_compare_not_offered", "tap_merge_not_offered", "shave_options", "delta_not_preset"] {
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
    fn tap_merge_only_when_true() {
        assert_eq!(refusal(&json!({"tap_merge": true})), Some("tap_merge_not_offered"));
        assert_eq!(refusal(&json!({"modules": {"m": {"u4_merge": true}}})), Some("tap_merge_not_offered"));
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
}
