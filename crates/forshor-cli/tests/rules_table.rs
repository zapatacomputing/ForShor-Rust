//! The rule table, `forshor rules --json`, the message hygiene gate and the refusal object.
#![allow(dead_code)]

#[path = "../src/rules_table.rs"]
mod rules_table;

#[path = "../src/refusal_object.rs"]
mod refusal_object;

#[path = "../src/envelope_v2.rs"]
mod envelope_v2;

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
    // Every option row is unranked unless its Lean theorem and kernel build digest are recorded.
    assert!(RULES.iter().all(|r| {
        if matches!(
            r.id,
            "V120PoolDelta"
                | "adder"
                | "band.asym_toom"
                | "budget_rule"
                | "full.modexp.windowed.any_n"
                | "full.modexp.windowed.catalog"
                | "full.modexp.windowed.lookup.anf"
                | "full.modexp.windowed.lookup.merged"
                | "full.modexp.windowed.user_site"
                | "full.multiplier.ip_modmul"
                | "leaf.hwp.measured_uncompute"
                | "leaf_form"
                | "negation_method"
                | "pool-delta-factor-one/v1"
                | "pp_input_policy"
                | "qft.mb_linear_a"
                | "qft.mb_linear_b"
                | "readout_route"
                | "synthesis.direct.ext"
                | "tap_merge"
                | "unknown_comparator"
                | "width.geometry"
                | "width.measured_hybrid"
                | "width.peak"
        ) {
            r.rankable && r.lean.is_some() && r.s4_build_sha256.is_some()
        } else {
            !r.rankable && r.s4_build_sha256.is_none()
        }
    }));
    assert_eq!(rule("band.asym_toom").lean, Some("ForShor.Lowering.Tree.node_sound_rect_band_step"));
    assert_eq!(rule("leaf.hwp.measured_uncompute").lean, Some("node_sound_leafForm_hwp"));
    assert_eq!(rule("qft.mb_linear_a").lean, Some("ForShor.Lowering.Tree.Node.MbQft.node_sound_mb_qft_a"));
    assert_eq!(rule("qft.mb_linear_b").lean, Some("ForShor.Lowering.Tree.Node.MbQft.node_sound_mb_qft_b"));
    assert_eq!(rule("width.geometry").lean, Some("ForShor.Lowering.Tree.width_geometry_universal"));
    assert_eq!(rule("width.peak").lean, Some("ForShor.Lowering.Tree.peak_universal"));
    assert_eq!(rule("width.measured_hybrid").lean, Some("ForShor.Lowering.Tree.measuredHybrid_universal"));
    assert_eq!(rule("leaf.uniform").lean, Some("node_sound_ptp_leaf_uniform"));
    assert_eq!(rule("product.controlled").lean, Some("node_sound_ppLeafCtrl,node_sound_ptp_ctrl"));
    assert_eq!(rule("shave.adder.gidney").lean, Some("node_sound_shave_gidney"));
    assert_eq!(rule("quotient_stream").lean, Some("node_sound_quotientStream"));
    assert_eq!(rule("split_step_compare").lean, Some("node_sound_splitCompare"));
    assert_eq!(rule("tap_merge").lean, Some("node_sound_tapMerge"));
}

#[test]
fn wait_class_serializes_and_binary_never_emits_it() {
    assert_eq!(serde_json::to_string(&VerdictClass::Wait).unwrap(), "\"wait\"");
    assert_eq!(serde_json::to_string(&VerdictClass::Rule).unwrap(), "\"rule\"");
    assert_eq!(serde_json::to_string(&VerdictClass::Limit).unwrap(), "\"limit\"");
    assert_eq!(serde_json::to_string(&VerdictClass::Fault).unwrap(), "\"fault\"");
    // The binary emits `wait` only for the pending-width rows and the pebble parameter row.
    for r in RULES.iter().filter(|r| r.class == VerdictClass::Wait && r.applies_to.contains(&Layer::Binary)) {
        assert!(
            PENDING_WIDTH_ROWS.contains(&r.id)
                || (r.id == "design_tree_pebble_wait" && r.message.contains("arrives in v1.2.0")),
            "{}: {}",
            r.id,
            r.message
        );
    }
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
        ["L", "1-C04 failed"].concat(),
        ["the wa", "ve of fixes"].concat(),
        ["in pha", "se1 only"].concat(),
        ["after gree", "ning"].concat(),
        ["one la", "ne of the run"].concat(),
        "QQ5 owns this".to_string(),
        "audit Z77 says".to_string(),
    ];
    for bad in &bad_texts {
        assert!(message_hygiene_violation(bad).is_some(), "{bad}");
    }
    // The rule-number allowance, also built from pieces.
    let rule_number = ["RU", "LE-", "130 and S5 and B3 and B2u apply"].concat();
    for ok in [rule_number.as_str(), "a 4 MB frame and 1e-2", "HRS, PP, PTP, AF, CMA, KLMPP, AQFT, IQFT, QFT, CCX, A2Z, T, Q", "Table 15"] {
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
fn option_refusal_rows_are_registered_hosted_only_and_unranked() {
    for id in [
        "split_step_compare_not_offered", "compose_ancilla_free_not_offered",
        "delta_not_preset", "transform_instance_not_board",
    ] {
        let r = rule(id);
        assert_eq!(r.class, VerdictClass::Rule, "{id}");
        assert!(r.applies_to.iter().all(|l| *l != Layer::Binary), "{id}");
        assert!(!r.rankable && r.lean.is_none() && r.s4_build_sha256.is_none(), "{id}");
    }
    assert!(rule("shave_options").applies_to.contains(&Layer::Intake));
    assert!(rule("shave_options").fix.contains("gidney"));
    assert_eq!(rule("module_node_option_ignored").class, VerdictClass::Fault);
    assert_eq!(rule("ancilla_free_census_mismatch").class, VerdictClass::Fault);
    let budget = rule("census_budget_exceeded");
    assert_eq!(budget.class, VerdictClass::Limit);
    assert!(budget.message.contains("operations"), "{}", budget.message);
}

/// The class the envelope gives a refusal, as the refusal object spells it.
fn mapped(envelope_class: &str) -> &'static str {
    match envelope_class {
        "REJECTION" | "UNSUPPORTED" => "rule",
        "LIMIT" => "limit",
        "STOP" => "fault",
        other => panic!("{other}"),
    }
}

/// The request probes whose refusals the class test drives: the rejection probes and the compose probes (one of
/// them, a component wider than 2^20, is refused as UNSUPPORTED).
fn class_probes() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for p in ["a2z_ptp", "unknown_field", "not_json", "empty_object", "unknown_board", "qft_bad"] {
        out.push((p.to_string(), format!("{}/tests/data/probes/{p}.json", manifest_dir())));
    }
    for p in ["width_over_2_20", "contract_version_2", "unknown_field", "limit_ppb_1", "use_unknown_module"] {
        out.push((format!("compose/{p}"), format!("{}/tests/data/compose_probes/{p}.json", manifest_dir())));
    }
    out
}

#[test]
fn class_mapping_agrees_with_the_envelope() {
    use forshor_schema::RefusalClass::*;
    assert_eq!(VerdictClass::of_refusal(Rejection), VerdictClass::Rule);
    assert_eq!(VerdictClass::of_refusal(Unsupported), VerdictClass::Rule);
    assert_eq!(VerdictClass::of_refusal(Limit), VerdictClass::Limit);
    assert_eq!(VerdictClass::of_refusal(Stop), VerdictClass::Fault);
    let mut unsupported = 0;
    for (p, path) in class_probes() {
        let req = std::fs::read_to_string(&path).unwrap();
        let raw: Value = serde_json::from_str(run(&["--clean"], &req).lines().next().unwrap()).unwrap();
        let env: Value = serde_json::from_str(run(&["--clean", "--envelope-v2"], &req).lines().next().unwrap()).unwrap();
        let class = env["refusal"]["class"].as_str().unwrap();
        unsupported += usize::from(class == "UNSUPPORTED");
        let reason = env["refusal"]["reason"].as_str().unwrap();
        let want = mapped(class);
        // The object follows the reply, on the raw reply and in the envelope.
        assert_eq!(env["refusal_object"]["class"], want, "{p}");
        assert_eq!(raw["refusal_object"]["class"], want, "{p}");
        let from_reply = envelope_v2::refusal_class_of(
            raw["state"].as_str().unwrap_or("refused"),
            raw["reason"].as_str().unwrap_or("refused"),
        );
        assert_eq!(VerdictClass::of_refusal(from_reply).as_str(), want, "{p}");
        // These probes hit each code's main emitting path, so the table's default agrees too.
        assert_eq!(rule(reason).class.as_str(), want, "{p} {reason}");
    }
    assert!(unsupported >= 2, "the compose probes must include UNSUPPORTED refusals");
}

/// The width probe is refused by the compose contract as UNSUPPORTED, whose class is `rule`.
#[test]
fn compose_width_limit_is_unsupported_and_rule() {
    let req = std::fs::read_to_string(format!("{}/tests/data/compose_probes/width_over_2_20.json", manifest_dir())).unwrap();
    let env: Value = serde_json::from_str(run(&["--clean", "--envelope-v2"], &req).lines().next().unwrap()).unwrap();
    assert_eq!(env["refusal"]["reason"], "component_width_limit", "{env}");
    assert_eq!(env["refusal"]["class"], "UNSUPPORTED", "{env}");
    assert_eq!(env["refusal_object"]["class"], "rule", "{env}");
    assert_eq!(env["refusal_object"]["code"], "component_width_limit");
}

/// A cache directory that is a plain file is refused on the cache path (state `refused`, although the inner
/// refusal says STOP); the object carries the class the envelope gives that state.
#[test]
fn cache_refusal_object_follows_the_envelope_class() {
    let dir = std::env::temp_dir().join(format!("forshor-rules-cache-{}", std::process::id()));
    std::fs::write(&dir, b"not a directory").unwrap();
    let path = dir.to_str().unwrap().to_owned();
    for mode in [&["--cache", "--cache-dir", path.as_str()][..], &["--cache", "--cache-dir", path.as_str(), "--envelope-v2"][..]] {
        let out = run(mode, "{}\n");
        let raw: Value = serde_json::from_str(out.lines().next().unwrap_or_else(|| panic!("no reply"))).unwrap();
        assert_eq!(raw["ok"], false, "{raw}");
        assert_eq!(raw["stage"], "cache", "{raw}");
        let code = raw["reason"].as_str().unwrap();
        assert!(code.starts_with("E:cache") || code.starts_with("E:io"), "{raw}");
        let object = &raw["refusal_object"];
        assert_eq!(object["code"], code, "{raw}");
        let env = envelope_v2::wrap_value_v2(&raw, "cache", "edition", "sha");
        let want = mapped(env["refusal"]["class"].as_str().unwrap());
        assert_eq!(object["class"], want, "{raw}");
        assert_eq!(env["refusal_object"]["class"], want, "{env}");
        assert_eq!(want, "rule");
    }
    let _ = std::fs::remove_file(&dir);
}

/// The envelope sets the object's class from its own class even when the raw reply carried another one.
#[test]
fn envelope_overrides_a_stale_object_class() {
    let mut raw = json!({"ok": false, "state": "execution_error", "reason": "workspace_mismatch"});
    raw["refusal_object"] = serde_json::to_value(refusal_object_in("workspace_mismatch", VerdictClass::Rule)).unwrap();
    let env = envelope_v2::wrap_value_v2(&raw, "full", "edition", "sha");
    assert_eq!(env["refusal"]["class"], "STOP");
    assert_eq!(env["refusal_object"]["class"], "fault");
    // The envelope's own refusal is built as before: the object is the only addition.
    let mut bare = raw.clone();
    bare.as_object_mut().unwrap().remove("refusal_object");
    let env_bare = envelope_v2::wrap_value_v2(&bare, "full", "edition", "sha");
    let mut stripped = env.clone();
    stripped.as_object_mut().unwrap().remove("refusal_object");
    assert_eq!(stripped, env_bare);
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

/// Stems of the template families a review rejected; no fix may use them.
const TEMPLATE_STEMS: &[&str] = &[
    "the part of the request",
    "write the same value",
    "in every place the request names it",
    "Change the request so that this holds",
    "the number of rotations that feed",
    "Lower the allowances or the ceiling",
    "Run the request again with smaller widths and counts",
];

#[test]
fn no_template_stem_in_any_fix() {
    for r in RULES {
        for stem in TEMPLATE_STEMS {
            assert!(!r.fix.to_lowercase().contains(&stem.to_lowercase()), "{}: template stem {stem:?} in {:?}", r.id, r.fix);
        }
    }
}

/// The words of a rule id, lower-cased (`E:cache-io` gives `e`, `cache`, `io`).
fn id_words(id: &str) -> Vec<String> {
    id.to_lowercase().split(|c: char| !c.is_alphanumeric()).filter(|w| !w.is_empty()).map(str::to_owned).collect()
}

/// A fix with the words of its own id removed: a template that only inserts the code collapses to one string.
fn fix_without_id_words(r: &Rule) -> String {
    let words = id_words(r.id);
    r.fix
        .to_lowercase()
        .split(|c: char| !c.is_alphanumeric())
        .filter(|w| !w.is_empty() && !words.iter().any(|x| x == w))
        .collect::<Vec<_>>()
        .join(" ")
}

/// True when the backticked name is the row's own id (or its words joined by `_`, `-` or a space).
fn is_own_id(name: &str, id: &str) -> bool {
    let n = name.to_lowercase();
    let bare = id.strip_prefix("E:").or_else(|| id.strip_prefix("R:")).unwrap_or(id).to_lowercase();
    let words = id_words(&bare);
    n == id.to_lowercase() || n == bare || [" ", "_", "-"].iter().any(|sep| n == words.join(sep))
}

fn backticked(text: &str) -> Vec<&str> {
    text.split('`').skip(1).step_by(2).collect()
}

/// The exempt shared fixes: the internal-check sentence (a real action: report the request), and the published
/// maintainer sentence of the submission tools' own checks (only on rows the binary does not emit).
fn exempt_fix(r: &Rule) -> bool {
    r.fix == INTERNAL_SENTENCE || (r.fix == MAINTAINER_SENTENCE && !r.applies_to.contains(&Layer::Binary))
}

#[test]
fn setting_rows_name_a_field_or_are_internal_checks() {
    let mut setting_rows = 0;
    for r in RULES {
        if r.message.starts_with("The setting \"") || r.message.starts_with("The field `") {
            setting_rows += 1;
            if r.fix == INTERNAL_SENTENCE {
                continue;
            }
            let names = backticked(r.fix);
            assert!(names.iter().any(|n| !is_own_id(n, r.id)), "{}: the fix names no field but its own code: {}", r.id, r.fix);
        }
    }
    assert!(setting_rows > 100, "{setting_rows}");
}

#[test]
fn no_fix_names_its_own_code_as_a_field() {
    for r in RULES {
        if r.id.contains(' ') || id_words(r.id).len() < 2 {
            continue;
        }
        for n in backticked(r.fix) {
            if is_own_id(n, r.id) {
                // A code may be named when the fix also names a real field beside it.
                assert!(backticked(r.fix).iter().any(|m| !is_own_id(m, r.id)), "{}: {}", r.id, r.fix);
            }
        }
    }
}

/// No fix is a template: after removing the row's own id words, at most this many rows share one fix. The
/// largest groups left are aliases of one check (`unknown_field` and `E:parse-unknown-field`) and published
/// sentences of the starter pack's own table (`Delete the slicedAdd line.`).
const MAX_SHARED_FIX: usize = 5;

#[test]
fn no_template_fix_is_shared() {
    let mut count: std::collections::BTreeMap<String, Vec<&str>> = std::collections::BTreeMap::new();
    for r in RULES {
        if !exempt_fix(r) {
            count.entry(fix_without_id_words(r)).or_default().push(r.id);
        }
    }
    let worst: Vec<_> = count.iter().filter(|(_, ids)| ids.len() > MAX_SHARED_FIX).collect();
    assert!(worst.is_empty(), "shared fixes: {worst:#?}");
}

#[test]
fn template_check_catches_a_code_inserting_template() {
    // Negative control: twenty rows whose fixes differ only by their own code collapse to one fix.
    let ids: Vec<String> = (0..20).map(|i| format!("thing_{i}_broken")).collect();
    let fixes: Vec<String> = ids.iter().map(|id| format!("Fix `{id}` and run it again.")).collect();
    let rows: Vec<Rule> = ids
        .iter()
        .zip(&fixes)
        .map(|(id, fix)| Rule {
            id: Box::leak(id.clone().into_boxed_str()),
            class: VerdictClass::Rule,
            applies_to: &[Layer::Binary],
            message: "m",
            fix: Box::leak(fix.clone().into_boxed_str()),
            value: None,
            rankable: false,
            lean: None,
            s4_build_sha256: None,
        })
        .collect();
    let distinct: std::collections::BTreeSet<String> = rows.iter().map(fix_without_id_words).collect();
    assert_eq!(distinct.len(), 1);
    assert!(rows.iter().all(|r| backticked(r.fix).iter().all(|n| is_own_id(n, r.id))));
}

fn row(id: &str) -> &'static Rule {
    find_rule(id).unwrap_or_else(|| panic!("{id} is not registered"))
}

#[test]
fn phase_product_entry_rows_have_their_class_message_and_fix() {
    use Layer::*;
    let r = row("R:pp-input-unknown");
    assert_eq!(r.class, VerdictClass::Wait);
    assert!(!r.applies_to.contains(&Binary));
    assert_eq!(r.applies_to, &[Starter, CheckBuild, Archive, Exporter, Publisher]);
    assert_eq!(r.message, "No published submission has the named id yet.");
    assert_eq!(
        r.fix,
        "If that PhaseProduct policy is still being published, this run waits for it; otherwise correct the id."
    );

    let r = row("R:pp-input-repeat");
    assert_eq!(r.class, VerdictClass::Rule);
    assert_eq!(
        r.message,
        "This order-finding design is identical to the published design {design} on entry {entry}."
    );
    assert_eq!(r.fix, "Change the design, or submit nothing.");

    let r = row("R:pp-derived-id");
    assert_eq!(r.class, VerdictClass::Rule);
    assert_eq!(r.applies_to, &[Intake, Archive, Publisher]);
    assert_eq!(r.message, "The PhaseProduct entry's id is not the one its source commit and policy give.");
    assert_eq!(
        r.fix,
        "Let the platform enter the PhaseProduct policy; do not set `derivedFrom` or the entry id by hand."
    );

    let r = row("R:pp-chain-input-refused");
    assert_eq!(r.class, VerdictClass::Rule);
    assert_eq!(r.applies_to, &[Intake, Publisher]);
    assert_eq!(r.message, "The PhaseProduct policy your design runs is refused, so the design was not checked.");
    assert_eq!(r.fix, "Fix the PhaseProduct policy first; the refusal above names the rule.");

    let r = row("R:contract-rule");
    assert_eq!(r.class, VerdictClass::Rule);
    assert_eq!(r.applies_to, &[Publisher]);
    assert_eq!(r.message, "The policy breaks a results-contract rule: {reason}");
    assert_eq!(r.fix, "Change the policy so that the rule holds; the reason names it.");

    let r = row("F:publisher");
    assert_eq!(r.class, VerdictClass::Fault);
    assert_eq!(r.applies_to, &[Publisher]);
    assert_eq!(r.message, "The publisher hit an internal error.");
    assert_eq!(r.fix, "Nothing for you to change; the run is retried by the platform.");
}

/// A `{name}` in a message or fix (braces around one lower-case word) is a slot the consumer fills; only these
/// names are filled. Braces around anything else are literal JSON examples.
const PLACEHOLDERS: &[&str] = &["design", "entry", "reason"];

fn slots(text: &str) -> Vec<&str> {
    let b = text.as_bytes();
    let mut out = Vec::new();
    for i in 0..b.len() {
        if b[i] == b'{' {
            if let Some(j) = text[i + 1..].find('}') {
                let name = &text[i + 1..i + 1 + j];
                if !name.is_empty() && name.bytes().all(|c| c.is_ascii_lowercase() || c == b'_') {
                    out.push(name);
                }
            }
        }
    }
    out
}

#[test]
fn every_placeholder_is_an_allowed_slot() {
    let mut with_slot = 0;
    for r in RULES {
        for text in [r.message, r.fix] {
            for name in slots(text) {
                assert!(PLACEHOLDERS.contains(&name), "{}: placeholder {{{name}}} is not allowed", r.id);
                with_slot += 1;
            }
        }
    }
    assert_eq!(with_slot, 3, "only the repeat and contract-rule rows carry slots");
}

#[test]
fn design_tree_pebble_wait_row() {
    let r = rule("design_tree_pebble_wait");
    assert_eq!(r.class, VerdictClass::Wait);
    assert_eq!(r.applies_to, &[Layer::Binary]);
    assert!(!r.rankable && r.value.is_none());
    assert!(r.message.contains("arrives in v1.2.0"), "{}", r.message);
    assert_eq!(r.fix, "Remove the `pebble` parameter from the design tree.");
    let listed = rules_json("test");
    let doc: Value = serde_json::from_str(&listed).unwrap();
    let row = doc["rules"].as_array().unwrap().iter().find(|x| x["id"] == "design_tree_pebble_wait").unwrap();
    assert_eq!(row["class"], "wait");
    assert_eq!(row["applies_to"], serde_json::json!(["binary"]));
}

#[test]
fn refusal_aliases_resolve_to_one_rule() {
    let canonical = find_rule("measure_under_control").expect("measure_under_control is registered");
    for alias in ["E:effect-meas-under-ctrl", "E:measure-under-control"] {
        let r = find_rule(alias).unwrap_or_else(|| panic!("{alias} does not resolve"));
        assert!(std::ptr::eq(r, canonical), "{alias} resolves to {}", r.id);
        assert_eq!(rule_detail(r), rule_detail(canonical));
    }
    // An alias is not a row of its own, so the printed table lists the rule once.
    assert!(RULES.iter().all(|r| !r.id.starts_with("E:effect-meas") && r.id != "E:measure-under-control"));
}

#[test]
fn non_hwp_emitter_code_gets_the_generic_message() {
    // `E:measure-under-control` is emitted by the circuit, window, subroutine, modmul and lookup validators.
    let r = find_rule("E:measure-under-control").unwrap();
    assert_eq!(r.message, "A measurement sits under a control, which a coherent circuit cannot do.");
    assert!(r.fix.starts_with("Move the measurement outside the controlled part"), "{}", r.fix);
    assert!(std::ptr::eq(r, find_rule("E:effect-meas-under-ctrl").unwrap()));
}
