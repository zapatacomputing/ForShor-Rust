//! The machine-readable refusal: the code, its class, the rule row it belongs to, and the message and fix of
//! that row. An unregistered code is a build failure (the coverage tests), never a runtime fallback.
#![allow(dead_code)]

use crate::rules_table::{find_rule, PENDING_WIDTH_ROWS};
use forshor_schema::{RefusalObject, VerdictClass};
use serde_json::Value;

/// The refusal object of a registered code, or `None` for a code the table does not hold.
pub fn try_refusal_object(code: &str) -> Option<RefusalObject> {
    let r = find_rule(code)?;
    Some(RefusalObject {
        code: code.to_string(),
        class: r.class,
        rule_id: r.id.to_string(),
        message: r.message.to_string(),
        fix: r.fix.to_string(),
        facts: None,
    })
}

/// The refusal object of a registered code as a reply in `class` emits it. The table's class is the default of
/// the code's main emitting path; a reply's own state decides the class it carries.
pub fn try_refusal_object_in(code: &str, class: VerdictClass) -> Option<RefusalObject> {
    try_refusal_object(code).map(|o| RefusalObject { class: emitted_class(code, class), ..o })
}

/// The refusal object of `code`. Panics when the code is not registered in `RULES`.
pub fn refusal_object(code: &str) -> RefusalObject {
    try_refusal_object(code).unwrap_or_else(|| panic!("refusal code {code:?} is not registered in RULES"))
}

/// As `refusal_object`, with machine-readable facts behind the refusal.
pub fn refusal_object_with(code: &str, facts: Value) -> RefusalObject {
    RefusalObject { facts: Some(facts), ..refusal_object(code) }
}

/// As `refusal_object`, with the class of the reply that emits it. Panics when the code is not registered.
pub fn refusal_object_in(code: &str, class: VerdictClass) -> RefusalObject {
    RefusalObject { class, ..refusal_object(code) }
}

/// A design whose price at the run's width is pending is a `wait`, whatever envelope class carries it.
pub fn emitted_class(code: &str, class: VerdictClass) -> VerdictClass {
    if PENDING_WIDTH_ROWS.contains(&code) {
        VerdictClass::Wait
    } else {
        class
    }
}
