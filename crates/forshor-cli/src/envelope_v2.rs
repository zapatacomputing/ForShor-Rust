//! Unified `forshor.envelope/v2` wrapper guaranteeing ZERO response/refusal
//! envelope divergence across all 15 ForShor-Rust boards.
#![forbid(unsafe_code)]

use forshor_schema::{EnvelopeV2, RefusalClass, RefusalObject, VerdictClass};
use serde_json::Value;

/// Extract requested board name from raw bytes or parsed JSON without panicking.
pub fn sniff_board(raw: &[u8]) -> String {
    if let Ok(v) = serde_json::from_slice::<Value>(raw) {
        if let Some(b) = v.get("board").and_then(Value::as_str) {
            return b.to_string();
        }
    }
    "unknown".to_string()
}

/// Check whether a JSON value contains a fallback / mixed_fallback synthesis selector.
fn value_uses_fallback_synth(v: &Value) -> bool {
    match v {
        Value::String(s) => matches!(s.as_str(), "fallback" | "mixed_fallback"),
        Value::Array(arr) => arr.iter().any(value_uses_fallback_synth),
        Value::Object(map) => map.iter().any(|(k, val)| {
            if matches!(
                k.as_str(),
                "global" | "rotation_backend" | "method" | "rest" | "synthesis"
            ) && val
                .as_str()
                .is_some_and(|s| matches!(s, "fallback" | "mixed_fallback"))
            {
                return true;
            }
            if k == "rate_kind" && val.as_str() == Some("expected_channel_model") {
                return true;
            }
            value_uses_fallback_synth(val)
        }),
        _ => false,
    }
}

fn cap_grade_at_s2(grade: &str) -> String {
    match grade {
        "S0" | "S1" | "S2" => grade.to_string(),
        _ => "S2".to_string(),
    }
}

/// Reasons that are limits of the pricing model (a fix exists inside the request), whatever board raised them.
const LIMIT_REASONS: &[&str] = &["direct_below_floor"];

/// The envelope class of a refusal reply, from its `state` and `reason`: the one mapping shared by every board.
/// The refusal object takes its class from here too (`VerdictClass::of_refusal`), so the two never disagree; the
/// rule table's class is only the default.
pub fn refusal_class_of(state: &str, reason: &str) -> RefusalClass {
    if LIMIT_REASONS.contains(&reason) {
        return RefusalClass::Limit;
    }
    match state {
        "resource_limit" => RefusalClass::Limit,
        "execution_error" => RefusalClass::Stop,
        "unsupported" => RefusalClass::Unsupported,
        _ => RefusalClass::Rejection,
    }
}

/// Normalize any ForShor-Rust raw JSON reply into canonical `forshor.envelope/v2`.
pub fn wrap_value_v2(
    raw_reply: &Value,
    fallback_board: &str,
    edition: &str,
    input_sha256: &str,
) -> Value {
    let ok = raw_reply.get("ok").and_then(Value::as_bool).unwrap_or(false);
    let board = raw_reply
        .get("board")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or(fallback_board);

    if ok {
        let state = raw_reply
            .get("state")
            .and_then(Value::as_str)
            .unwrap_or("accepted");
        let status = if state.contains("verified") {
            "verified"
        } else {
            "accepted"
        };
        let bill = raw_reply.get("bill");
        let bill_t_kind_expected = bill
            .and_then(|b| b.get("T_kind"))
            .and_then(Value::as_str)
            == Some("expected")
            || raw_reply
                .get("estimate_basis")
                .and_then(|e| e.get("aggregation"))
                .and_then(Value::as_str)
                == Some("expected");
        let is_shave = state == "native_shave"
            || raw_reply
                .get("binding")
                .and_then(|b| b.get("request"))
                .and_then(|r| r.get("overflow"))
                .and_then(Value::as_str)
                == Some("shave");
        let req_uses_fallback = raw_reply
            .get("binding")
            .and_then(|b| b.get("submitted"))
            .is_some_and(value_uses_fallback_synth)
            || raw_reply
                .get("evaluations")
                .is_some_and(value_uses_fallback_synth)
            || (matches!(board, "qft" | "comparator")
                && raw_reply
                    .get("synthesis")
                    .and_then(Value::as_str)
                    .is_some_and(|s| matches!(s, "fallback" | "mixed_fallback"))
                && raw_reply
                    .get("rotations")
                    .or_else(|| raw_reply.get("full_round_rotations"))
                    .and_then(Value::as_str)
                    .is_some_and(|s| s != "0"));

        // Never promote fallback/expected or shave bills to S5 / used_fallback: false.
        let degraded_fallback_or_shave = bill_t_kind_expected || req_uses_fallback || is_shave;
        let used_fallback = raw_reply
            .get("used_fallback")
            .and_then(Value::as_bool)
            .unwrap_or(false)
            || degraded_fallback_or_shave;

        let raw_grade = raw_reply
            .get("assurance_grade")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned)
            .unwrap_or_else(|| match board {
                "capabilities" | "capabilities_v2" | "cache_stats" => "S2".to_string(),
                "pp" | "ptp" | "full" | "compose" | "comp_plan" | "substitute" | "qft"
                | "iqft" | "comparator" | "reference" | "refine" | "word" => {
                    if state == "archived_reference" || state == "needs_derivation" {
                        "S2".to_string()
                    } else {
                        "S5".to_string()
                    }
                }
                _ => "S2".to_string(),
            });
        let assurance_grade = if degraded_fallback_or_shave {
            cap_grade_at_s2(&raw_grade)
        } else {
            raw_grade
        };
        let cost_basis = if degraded_fallback_or_shave {
            "MODEL".to_string()
        } else {
            raw_reply
                .get("cost_basis")
                .and_then(Value::as_str)
                .map(ToOwned::to_owned)
                .unwrap_or_else(|| match board {
                    "capabilities" | "capabilities_v2" | "cache_stats" => "UNPRICED".to_string(),
                    "comp_plan" | "word" | "refine" => "EXACT".to_string(),
                    _ => "FIT".to_string(),
                })
        };
        let env = EnvelopeV2::accepted(
            board,
            status,
            edition,
            input_sha256,
            assurance_grade,
            used_fallback,
            cost_basis,
            raw_reply.clone(),
        );
        serde_json::to_value(env).expect("EnvelopeV2 serialize")
    } else {
        let state = raw_reply
            .get("state")
            .and_then(Value::as_str)
            .unwrap_or("refused");
        let reason = raw_reply
            .get("reason")
            .and_then(Value::as_str)
            .unwrap_or("refused");
        let class = refusal_class_of(state, reason);
        let code = match raw_reply.get("refusal_code") {
            Some(Value::String(s)) => s.clone(),
            _ if reason.starts_with("E:") => reason.to_string(),
            _ => format!("E:{reason}"),
        };
        let detail = raw_reply
            .get("detail")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned);
        // The object's class is the envelope's class, whatever the raw reply carried.
        let refusal_object = raw_reply
            .get("refusal_object")
            .and_then(|v| serde_json::from_value::<RefusalObject>(v.clone()).ok())
            .map(|o| RefusalObject {
                class: crate::refusal_object::emitted_class(reason, VerdictClass::of_refusal(class)),
                ..o
            });
        let env = EnvelopeV2::refused(board, edition, input_sha256, code, class, reason, detail)
            .with_refusal_object(refusal_object);
        serde_json::to_value(env).expect("EnvelopeV2 serialize")
    }
}

/// Emit a canonical `forshor.envelope/v2` refusal for oversized frames.
pub fn limit_refusal_v2(board: &str, edition: &str, input_sha256: &str, reason: &str) -> Value {
    let env = EnvelopeV2::refused(
        board,
        edition,
        input_sha256,
        "E:parse-oversized",
        RefusalClass::Limit,
        reason,
        None,
    )
    .with_refusal_object(crate::refusal_object::try_refusal_object_in(reason, VerdictClass::Limit));
    serde_json::to_value(env).expect("EnvelopeV2 serialize")
}
