//! Every code the sources emit, and every code a fixture run produces, is registered.
#![allow(dead_code)]

#[path = "../src/rules_table.rs"]
mod rules_table;

use rules_table::*;
use serde_json::Value;
use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn manifest_dir() -> String {
    std::env::var("FORSHOR_CLI_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_owned())
}

fn workspace_root() -> PathBuf {
    Path::new(&manifest_dir()).join("../..")
}

/// The binary under test: `FORSHOR_BIN` when set (the verified build), else the one cargo built.
fn bin() -> String {
    std::env::var("FORSHOR_BIN")
        .ok()
        .or_else(|| option_env!("CARGO_BIN_EXE_forshor").map(str::to_owned))
        .expect("set FORSHOR_BIN to the forshor binary")
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        let name = e.file_name();
        if p.is_dir() {
            if name != "target" && name != "tests" && name != ".git" {
                rs_files(&p, out);
            }
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// The text of the string literal that starts at `text[at]` (just after its opening quote).
fn literal_at(text: &str, at: usize) -> Option<&str> {
    let rest = &text[at..];
    let end = rest.find('"')?;
    let lit = &rest[..end];
    if lit.is_empty() || lit.contains('\\') || lit.contains('\n') {
        return None;
    }
    Some(lit)
}

/// Codes a source file can emit: `Err("x")`, `.ok_or("x")`, `map_err(|_| "x")`, `Refusal::new("x", ..)`,
/// `Refused("x")`, `Limit("x")`, `Unsupported("x")`, `limited("x")`, `"reason": "x"` and every `"E:..."` literal.
fn scan(text: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for prefix in ["Err(\"", ".ok_or(\"", "map_err(|_| \"", "Refused(\"", "Limit(\"", "Unsupported(\"", "limited(\""] {
        for (i, _) in text.match_indices(prefix) {
            found.extend(literal_at(text, i + prefix.len()).map(str::to_owned));
        }
    }
    for (i, _) in text.match_indices("Refusal::new(") {
        let rest = &text[i + "Refusal::new(".len()..];
        let skipped = rest.len() - rest.trim_start().len();
        if rest.trim_start().starts_with('"') {
            found.extend(literal_at(text, i + "Refusal::new(".len() + skipped + 1).map(str::to_owned));
        }
    }
    for (i, _) in text.match_indices("\"reason\"") {
        let rest = &text[i + 8..];
        let rest_trim = rest.trim_start();
        if let Some(r) = rest_trim.strip_prefix(':') {
            let r2 = r.trim_start();
            if r2.starts_with('"') {
                let at = text.len() - r2.len() + 1;
                found.extend(literal_at(text, at).map(str::to_owned));
            }
        }
    }
    for (i, _) in text.match_indices("\"E:") {
        if let Some(lit) = literal_at(text, i + 1) {
            if lit.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b':' || b == b'-' || b == b'_') {
                found.insert(lit.to_owned());
            }
        }
    }
    found
}

fn registered(code: &str) -> bool {
    RULES.binary_search_by(|r| r.id.cmp(code)).is_ok()
}

#[test]
fn every_emitted_code_is_registered() {
    // (a) the sources
    let root = workspace_root();
    let mut files = Vec::new();
    for d in ["crates", "providers", "consumer", "component", "sdk", "layout"] {
        rs_files(&root.join(d), &mut files);
    }
    assert!(files.len() > 50, "found {} sources", files.len());
    let mut missing = BTreeSet::new();
    let mut seen = 0usize;
    for f in &files {
        let text = std::fs::read_to_string(f).unwrap();
        for code in scan(&text) {
            seen += 1;
            if !registered(&code) {
                missing.insert(format!("{} ({})", code, f.strip_prefix(&root).unwrap().display()));
            }
        }
    }
    assert!(seen > 500, "scan saw {seen} codes");
    assert!(missing.is_empty(), "unregistered codes:\n{}", missing.into_iter().collect::<Vec<_>>().join("\n"));
}

fn run(args: &[&str], stdin: &[u8]) -> String {
    let mut child = Command::new(bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(stdin).unwrap();
    String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap()
}

fn fixture_dirs() -> Vec<PathBuf> {
    let root = workspace_root();
    vec![
        root.join("oracle/fixtures"),
        root.join("crates/forshor-cli/tests/data/probes"),
        root.join("crates/forshor-cli/tests/data/compose_probes"),
    ]
}

fn request_files(dir: &Path) -> Vec<PathBuf> {
    let Ok(rd) = std::fs::read_dir(dir) else { return Vec::new() };
    let mut out: Vec<PathBuf> = rd
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            let n = p.file_name().unwrap().to_string_lossy().into_owned();
            n.ends_with(".json") && !n.contains(".v110.")
        })
        .collect();
    out.sort();
    out
}

/// The refusal class the envelope gives a reply, as the refusal object spells it.
fn mapped_class(v: &Value) -> &'static str {
    // An envelope carries `c_post` and `assurance_grade` beside its refusal; a raw reply's class follows its state.
    let is_envelope = v.get("c_post").is_some() && v.get("assurance_grade").is_some();
    let envelope = v["refusal"]["class"].as_str().filter(|_| is_envelope);
    let class = match envelope {
        Some(c) => c.to_owned(),
        None => match v["state"].as_str().unwrap_or("refused") {
            "resource_limit" => "LIMIT".into(),
            "execution_error" => "STOP".into(),
            "unsupported" => "UNSUPPORTED".into(),
            _ => "REJECTION".into(),
        },
    };
    match class.as_str() {
        "REJECTION" | "UNSUPPORTED" => "rule",
        "LIMIT" => "limit",
        "STOP" => "fault",
        other => panic!("unknown envelope class {other}"),
    }
}

/// Run every request file through the binary (plain and enveloped); return the number of refusals. Each refusal
/// must carry a registered code and a refusal object whose class is the envelope's.
fn check_refusals(inputs: &[PathBuf]) -> usize {
    let mut refusals = 0;
    for p in inputs {
        let body = std::fs::read(p).unwrap();
        let mut body1 = body.clone();
        body1.retain(|b| *b != b'\n');
        body1.push(b'\n');
        for mode in [&["--clean"][..], &["--clean", "--envelope-v2"][..]] {
            let out = run(mode, &body1);
            for line in out.lines() {
                let Ok(v) = serde_json::from_str::<Value>(line) else { continue };
                if v["ok"] != false {
                    continue;
                }
                refusals += 1;
                let reason = v["reason"].as_str().or_else(|| v["refusal"]["reason"].as_str());
                let code = v["refusal_object"]["code"].as_str().or(reason).unwrap_or_else(|| panic!("{}: no code in {line}", p.display()));
                assert!(registered(code), "{}: {code} is not registered", p.display());
                assert!(v.get("refusal_object").is_some(), "{}: refusal without refusal_object: {line}", p.display());
                assert_ne!(v["refusal_object"]["class"], "wait");
                assert_eq!(v["refusal_object"]["class"], mapped_class(&v), "{}: {line}", p.display());
            }
        }
    }
    refusals
}

#[test]
fn every_fixture_refusal_code_is_registered() {
    let inputs: Vec<PathBuf> = fixture_dirs().iter().flat_map(|d| request_files(d)).collect();
    assert!(inputs.len() >= 14, "{} fixtures", inputs.len());
    assert!(
        request_files(&workspace_root().join("crates/forshor-cli/tests/data/compose_probes")).len() >= 5,
        "the compose probes are missing"
    );
    let refusals = check_refusals(&inputs);
    assert!(refusals >= 22, "only {refusals} refusals seen");
}

/// The starter templates of the submission tools, read from a checkout named by `FORSHOR_SUBS_DIR`. Skipped with
/// a note when the variable is unset; under `CI=1` an unset variable fails the test.
#[test]
fn every_subs_template_refusal_is_registered() {
    let Some(subs) = std::env::var_os("FORSHOR_SUBS_DIR") else {
        assert!(std::env::var("CI").as_deref() != Ok("1"), "FORSHOR_SUBS_DIR must name the submission tools checkout under CI");
        eprintln!("note: FORSHOR_SUBS_DIR is unset; the starter templates were not run");
        return;
    };
    let dir = Path::new(&subs).join("evaluation/starter/pack/templates");
    let inputs = request_files(&dir);
    assert!(inputs.len() >= 5, "{}: {} templates", dir.display(), inputs.len());
    let refusals = check_refusals(&inputs);
    eprintln!("starter templates: {} files, {refusals} refusals", inputs.len());
}
