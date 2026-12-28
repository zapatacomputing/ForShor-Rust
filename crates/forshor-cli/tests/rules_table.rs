//! The rule table, `forshor rules --json`, the message hygiene gate and the refusal object.
#![allow(dead_code)]

#[path = "../src/rules_table.rs"]
mod rules_table;

#[path = "../src/refusal_object.rs"]
mod refusal_object;

use forshor_schema::VerdictClass;
use refusal_object::*;
use rules_table::*;
use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Stdio};

const A2Z_REQUEST: &str = include_str!("data/probes/a2z_ptp.json");
const A2Z_V110_RAW: &str = include_str!("data/probes/a2z_ptp.v110.raw.out");
const A2Z_V110_ENV: &str = include_str!("data/probes/a2z_ptp.v110.env.out");

/// The six participant sentences v1.1.0 attached as `detail`; `message + " " + fix` must reproduce them.
const V110_DETAILS: &[(&str, &str)] = &[
    (
        "a2z_not_phase_triple_product",
        "This design squares one register (an A^2 Z circuit) instead of multiplying three registers, so it is not a PhaseTripleProduct; remove \"ptp_squarer_a2z\".",
    ),
    (
        "unpriced_leaf",
        "The selected phase leaf cannot be priced on this board, so there is no complete qubit and T count for this design; choose a leaf this board prices.",
    ),
    (
        "unpriced_result",
        "This design could not be given a complete qubit count, T count and circuit record, so it cannot be scored.",
    ),
    (
        "kick_b3_atlas",
        "Each adaptive B3 site is certified by the pinned B3 atlas to a loss of at most 1/225000000000, and a run's losses add up to at most delta/2, so a run may have at most 225000000000 x delta/2 B3 sites (atlas_max_sites; 1125000000 at delta = 1e-2). This design has more (kick_sites), so no circuit built from this atlas keeps its error within the budget: it would need delta/2 of at least required_ppb parts per billion. Choose a kick form or phase leaf whose error fits, or a larger delta.",
    ),
    (
        "j5_hybrid_kick_form",
        "Under a kick form (kick_form, or the uniform or cma phase leaf) every rotation of the HRS-PP-hybrid's Steps 1, 2, 4 and 5 is already a kick site on the run's shared catalyst, so a selective_kick on one of those steps has no rotation left to screen: the two declarations describe two different circuits for the same sites. Keep the kick form, or the selective kick without the kick form.",
    ),
    (
        "phase_leaf_beside_kick_form",
        "The selected phase leaf and the request's kick_form each choose how the ancilla-free walk's tap rotations are made, so together they name two different circuits; keep one of them.",
    ),
];

/// The binary under test: `FORSHOR_BIN` when set (the verified build), else the one cargo built.
fn bin() -> String {
    std::env::var("FORSHOR_BIN")
        .ok()
        .or_else(|| option_env!("CARGO_BIN_EXE_forshor").map(str::to_owned))
        .expect("set FORSHOR_BIN to the forshor binary")
}

fn manifest_dir() -> String {
    std::env::var("FORSHOR_CLI_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_owned())
}

fn run(args: &[&str], stdin: &str) -> String {
    let mut child = Command::new(bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn forshor");
    child.stdin.take().unwrap().write_all(stdin.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    String::from_utf8(out.stdout).unwrap()
}

fn rule(id: &str) -> &'static Rule {
    RULES.iter().find(|r| r.id == id).unwrap_or_else(|| panic!("rule {id} is not registered"))
}

#[test]
fn rules_json_is_canonical_and_sorted() {
    let a = run(&["rules", "--json"], "");
    let b = run(&["rules", "--json"], "");
    assert_eq!(a, b, "two runs differ");
    assert!(a.ends_with('\n') && a.matches('\n').count() == 1, "one line");
    let v: Value = serde_json::from_str(a.trim_end()).unwrap();
    assert_eq!(v["schema"], "forshor.rules/v1");
    assert!(v["edition"].as_str().is_some_and(|e| !e.is_empty()));
    let rules = v["rules"].as_array().unwrap();
    assert_eq!(rules.len(), RULES.len());
    let ids: Vec<&str> = rules.iter().map(|r| r["id"].as_str().unwrap()).collect();
    assert!(ids.windows(2).all(|w| w[0] < w[1]), "ids strictly increasing");
    // Canonical: re-serialising the parsed value reproduces the bytes.
    assert_eq!(serde_json::to_string(&v).unwrap() + "\n", a);
    // Optional keys are omitted, never null.
    assert!(rules.iter().all(|r| r.as_object().unwrap().values().all(|x| !x.is_null())));
    let mut sorted = ids.clone();
    sorted.sort();
    assert_eq!(ids, sorted);
}

#[test]
fn rules_table_is_well_formed() {
    rules_table_invariants().unwrap();
    assert!(RULES.len() > 1000);
    for r in RULES {
        assert!(!r.applies_to.is_empty(), "{}", r.id);
        assert!(!r.message.is_empty() && !r.fix.is_empty(), "{}", r.id);
    }
}

#[test]
fn rankable_iff_lean_and_build_sha() {
    for r in RULES {
        assert_eq!(r.rankable, r.lean.is_some() && r.s4_build_sha256.is_some(), "{}", r.id);
    }
    // Negative control: rankable without a Lean lemma is refused.
    let bad = [Rule {
        id: "zz_fixture",
        class: VerdictClass::Rule,
        applies_to: &[Layer::Binary],
        message: "A fixture row.",
        fix: "Change nothing.",
        value: None,
        rankable: true,
        lean: None,
        s4_build_sha256: None,
    }];
    assert!(rules_table_invariants_of(&bad).is_err());
    let half = [Rule { rankable: false, lean: Some("ForShor.X.y"), ..bad[0] }];
    assert!(rules_table_invariants_of(&half).is_ok(), "lean without a build log is allowed, not rankable");
    let good = [Rule { rankable: true, lean: Some("ForShor.X.y"), s4_build_sha256: Some("0000"), ..bad[0] }];
    assert!(rules_table_invariants_of(&good).is_ok());
    // This release ships every option row unranked.
    assert!(RULES.iter().all(|r| !r.rankable && r.lean.is_none() && r.s4_build_sha256.is_none()));
}

#[test]
fn wait_class_serializes_and_binary_never_emits_it() {
    assert_eq!(serde_json::to_string(&VerdictClass::Wait).unwrap(), "\"wait\"");
    assert_eq!(serde_json::to_string(&VerdictClass::Rule).unwrap(), "\"rule\"");
    assert_eq!(serde_json::to_string(&VerdictClass::Limit).unwrap(), "\"limit\"");
    assert_eq!(serde_json::to_string(&VerdictClass::Fault).unwrap(), "\"fault\"");
    assert!(RULES.iter().all(|r| r.class != VerdictClass::Wait || !r.applies_to.contains(&Layer::Binary)));
    for p in ["a2z_ptp", "unknown_field", "not_json", "empty_object", "unknown_board", "qft_bad"] {
        let req = std::fs::read_to_string(format!("{}/tests/data/probes/{p}.json", manifest_dir())).unwrap();
        for mode in [&["--clean"][..], &["--clean", "--envelope-v2"][..]] {
            let reply = run(mode, &req);
            assert!(!reply.contains("\"class\":\"wait\""), "{p}: {reply}");
        }
    }
}

#[test]
fn legacy_details_reproduced_byte_for_byte() {
    for (code, v110) in V110_DETAILS {
        let r = rule(code);
        assert_eq!(format!("{} {}", r.message, r.fix), *v110, "{code}");
        assert_eq!(r.class, VerdictClass::Rule, "{code}");
    }
}

#[test]
fn public_messages_have_no_audit_codes() {
    for r in RULES {
        for text in [r.message, r.fix] {
            assert_eq!(message_hygiene_violation(text), None, "{}: {text}", r.id);
        }
    }
    // Negative controls: the gate has teeth.
    // Built from pieces so that this file itself carries no such labels.
    let bad_texts = [
        ["see F", "-02 for details"].concat(),
        ["L1", "-C04 failed"].concat(),
        ["the wa", "ve of fixes"].concat(),
        ["in pha", "se1 only"].concat(),
        ["after gree", "ning"].concat(),
        ["one la", "ne of the run"].concat(),
        ["W", "S5 owns this"].concat(),
        "audit C04 says".to_string(),
    ];
    for bad in &bad_texts {
        assert!(message_hygiene_violation(bad).is_some(), "{bad}");
    }
    for ok in ["RULE-130 and S5 and B3 and B2u apply", "a 4 MB frame and 1e-2", "HRS, PP, PTP, AF, CMA, KLMPP, AQFT, IQFT, QFT, CCX, A2Z, T, Q", "Table 15"] {
        assert_eq!(message_hygiene_violation(ok), None, "{ok}");
    }
}

#[test]
fn required_rows_are_registered() {
    let w = rule("width_out_of_range");
    assert_eq!(w.class, VerdictClass::Rule);
    assert!(w.message.contains("128 ≤ n ≤ 16384"), "{}", w.message);
    for id in [
        "design_tree_arity", "design_tree_empty", "design_tree_repeat_zero", "design_tree_too_deep",
        "design_tree_too_large", "design_tree_ctrl_incoherent", "design_tree_adj_not_adjointable",
        "design_tree_window_step_unavailable", "design_tree_overlay_unknown",
        "design_tree_overlay_measured_ctrl", "design_tree_module_unknown", "design_tree_board_pending",
        "fold_overflow", "provider_unknown", "phase_product_input_absent", "rational_malformed",
        "rational_zero_denominator", "work_extra_out_of_range", "exponent_bits_out_of_range", "geometry_overflow",
    ] {
        rule(id);
    }
    assert_eq!(rule("fold_overflow").class, VerdictClass::Limit);
    assert_eq!(rule("design_tree_board_pending").class, VerdictClass::Fault);
    assert_eq!(rule("provider_unknown").class, VerdictClass::Rule);
    // hosted-only policy rules and a subs rule id
    for id in ["R:pp-input-missing", "R:duplicate-own", "R:duplicate-published", "R:delta-preset", "R:aqft-budget"] {
        assert!(rule(id).applies_to.iter().all(|l| *l != Layer::Binary), "{id}");
    }
}

#[test]
fn class_mapping_agrees_with_the_envelope() {
    use forshor_schema::RefusalClass::*;
    assert_eq!(VerdictClass::of_refusal(Rejection), VerdictClass::Rule);
    assert_eq!(VerdictClass::of_refusal(Unsupported), VerdictClass::Rule);
    assert_eq!(VerdictClass::of_refusal(Limit), VerdictClass::Limit);
    assert_eq!(VerdictClass::of_refusal(Stop), VerdictClass::Fault);
    for p in ["a2z_ptp", "unknown_field", "not_json", "empty_object", "unknown_board", "qft_bad"] {
        let req = std::fs::read_to_string(format!("{}/tests/data/probes/{p}.json", manifest_dir())).unwrap();
        let env: Value = serde_json::from_str(run(&["--clean", "--envelope-v2"], &req).trim()).unwrap();
        let class = env["refusal"]["class"].as_str().unwrap();
        let reason = env["refusal"]["reason"].as_str().unwrap();
        let want = match class {
            "REJECTION" | "UNSUPPORTED" => "rule",
            "LIMIT" => "limit",
            "STOP" => "fault",
            other => panic!("{other}"),
        };
        assert_eq!(rule(reason).class.as_str(), want, "{p} {reason}");
        assert_eq!(env["refusal_object"]["class"], want, "{p}");
    }
}

fn strip_refusal_additions(mut v: Value, v110: &Value) -> Value {
    let o = v.as_object_mut().unwrap();
    o.remove("refusal_object");
    let had_detail = v110.get("detail").is_some() || v110["refusal"].get("detail").is_some();
    if !had_detail {
        o.remove("detail");
        if let Some(r) = o.get_mut("refusal").and_then(Value::as_object_mut) {
            r.remove("detail");
        }
    }
    o.remove("edition");
    v
}

#[test]
fn refusal_object_on_raw_and_envelope() {
    let raw: Value = serde_json::from_str(run(&["--clean"], A2Z_REQUEST).trim()).unwrap();
    let env: Value = serde_json::from_str(run(&["--clean", "--envelope-v2"], A2Z_REQUEST).trim()).unwrap();
    let r = rule("a2z_not_phase_triple_product");
    let want = json!({
        "code": "a2z_not_phase_triple_product", "class": "rule", "rule_id": r.id,
        "message": r.message, "fix": r.fix,
    });
    assert_eq!(raw["refusal_object"], want);
    assert_eq!(env["refusal_object"], want);
    // The envelope refusal is unchanged against the v1.1.0 capture; the raw reply differs only by the additive key.
    let old_raw: Value = serde_json::from_str(A2Z_V110_RAW.trim()).unwrap();
    let old_env: Value = serde_json::from_str(A2Z_V110_ENV.trim()).unwrap();
    assert_eq!(env["refusal"], old_env["refusal"]);
    assert_eq!(strip_refusal_additions(raw, &old_raw), {
        let mut o = old_raw.clone();
        o.as_object_mut().unwrap().remove("edition");
        o
    });
    assert_eq!(strip_refusal_additions(env, &old_env), {
        let mut o = old_env.clone();
        o.as_object_mut().unwrap().remove("edition");
        o
    });
}

#[test]
fn refusals_match_v110_apart_from_additive_keys() {
    for p in ["a2z_ptp", "unknown_field", "not_json", "empty_object", "unknown_board", "qft_bad"] {
        let dir = format!("{}/tests/data/probes", manifest_dir());
        let req = std::fs::read_to_string(format!("{dir}/{p}.json")).unwrap();
        for (mode, old_file) in [(&["--clean"][..], "raw"), (&["--clean", "--envelope-v2"][..], "env")] {
            let old: Value = serde_json::from_str(std::fs::read_to_string(format!("{dir}/{p}.v110.{old_file}.out")).unwrap().trim()).unwrap();
            let new: Value = serde_json::from_str(run(mode, &req).trim()).unwrap();
            assert!(new.get("refusal_object").is_some(), "{p} {old_file}: no refusal object");
            let mut want = old.clone();
            want.as_object_mut().unwrap().remove("edition");
            assert_eq!(strip_refusal_additions(new, &old), want, "{p} {old_file}");
        }
    }
}

#[test]
fn refusal_object_with_carries_facts() {
    let o = refusal_object_with("a2z_not_phase_triple_product", json!({"scopes": [1, 2]}));
    assert_eq!(o.facts, Some(json!({"scopes": [1, 2]})));
    assert_eq!(serde_json::to_value(refusal_object("unpriced_leaf")).unwrap().get("facts"), None);
}

#[test]
#[should_panic(expected = "not registered")]
fn unregistered_code_is_not_a_runtime_fallback() {
    refusal_object("definitely_not_a_registered_code");
}

const PLACEHOLDER_FIXES: &[&str] = &[
    "Change the part of the submission that this names",
    "Reduce the size or the number of the items this names",
];

#[test]
fn fixes_are_actionable_not_placeholders() {
    for r in RULES {
        for p in PLACEHOLDER_FIXES {
            assert!(!r.fix.starts_with(p), "{}: placeholder fix {:?}", r.id, r.fix);
        }
        assert!(!r.fix.contains("this names, then run it again"), "{}", r.id);
    }
}

#[test]
fn no_internal_rule_numbers_in_public_text() {
    for r in RULES {
        for text in [r.message, r.fix] {
            assert!(!text.contains("RULE-"), "{}: {text}", r.id);
        }
    }
}

#[test]
fn range_fixes_name_the_bounds() {
    for id in ["width_out_of_range", "work_extra_out_of_range", "exponent_bits_out_of_range", "geometry_overflow"] {
        let r = rule(id);
        assert!(r.fix.chars().any(|c| c.is_ascii_digit()), "{id}: {}", r.fix);
        assert!(r.message.chars().any(|c| c.is_ascii_digit()) || id != "width_out_of_range");
    }
    // Any code whose own text gives a numeric range (for example `PTP k outside 2..8`) repeats it in the fix.
    let mut checked = 0;
    for r in RULES {
        let b = r.id.as_bytes();
        let has_range = r.id.contains("..") && b.iter().any(u8::is_ascii_digit);
        if has_range && (r.id.contains("outside") || r.id.contains("range")) {
            checked += 1;
            assert!(r.fix.chars().any(|c| c.is_ascii_digit()), "{}: {}", r.id, r.fix);
        }
    }
    assert!(checked >= 1);
}

const GENERIC_PHRASES: &[&str] = &[
    "a value the board accepts",
    "a value this board accepts",
    "this board accepts for",
    "the reply lists the accepted fields",
    "this names, then run it again",
];
/// Phrases that only the fix may not use (a message may say the value is outside its accepted range).
const GENERIC_FIX_PHRASES: &[&str] = &["accepted range", "positive whole number within the width of the design"];
/// The published fix of the maintainer-only checks of the submission tools.
const MAINTAINER_SENTENCE: &str = "Change nothing. Report the message to the maintainers.";
const INTERNAL_SENTENCE: &str = "This is an internal check that a valid submission cannot trigger; send the request that produced it to the maintainers.";

#[test]
fn no_generic_phrase_in_any_fix() {
    for r in RULES {
        for p in GENERIC_PHRASES {
            assert!(!r.fix.contains(p) && !r.message.contains(p), "{}: {p}", r.id);
        }
        for p in GENERIC_FIX_PHRASES {
            assert!(!r.fix.contains(p), "{}: {p}", r.id);
        }
        assert!(!r.fix.contains("UNSURE"), "{}", r.id);
    }
}

#[test]
fn setting_rows_name_a_field_or_are_internal_checks() {
    let mut setting_rows = 0;
    for r in RULES {
        if r.message.starts_with("The setting \"") || r.message.starts_with("The field `") {
            setting_rows += 1;
            assert!(r.fix == INTERNAL_SENTENCE || r.fix.contains('`'), "{}: {}", r.id, r.fix);
        }
    }
    assert!(setting_rows > 100, "{setting_rows}");
}

#[test]
fn no_template_fix_is_shared_by_twenty_rows() {
    let mut count: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    for r in RULES {
        if r.fix != INTERNAL_SENTENCE && r.fix != MAINTAINER_SENTENCE {
            *count.entry(r.fix).or_default() += 1;
        }
    }
    for (fix, n) in &count {
        assert!(*n < 20, "{n} rows share the fix {fix:?}");
    }
}
