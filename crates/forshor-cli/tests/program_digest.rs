//! `forshor program-digest`: the one PhaseProduct program identity.
//!
//! The tests drive the built binary. `FORSHOR_BIN` names the binary to test;
//! without it the cargo-built one is used.

use serde_json::{json, Value};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn bin() -> PathBuf {
    match std::env::var_os("FORSHOR_BIN") {
        Some(p) => PathBuf::from(p),
        None => PathBuf::from(option_env!("CARGO_BIN_EXE_forshor").expect("set FORSHOR_BIN")),
    }
}

fn data(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data/program_digest").join(name)
}

fn load(name: &str) -> Value {
    serde_json::from_slice(&std::fs::read(data(name)).expect("fixture")).expect("fixture json")
}

fn run_raw(stdin: &[u8]) -> Value {
    let mut child = Command::new(bin())
        .arg("program-digest")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn forshor");
    child.stdin.take().unwrap().write_all(stdin).unwrap();
    let out = child.wait_with_output().expect("forshor output");
    let text = String::from_utf8(out.stdout).expect("utf8");
    assert_eq!(text.lines().count(), 1, "one line of output: {text:?}");
    serde_json::from_str(text.trim_end()).expect("reply json")
}

fn run(doc: &Value) -> Value {
    run_raw(&serde_json::to_vec(doc).unwrap())
}

fn digest(doc: &Value) -> String {
    let r = run(doc);
    assert_eq!(r["schema"], "forshor.program_digest/v1", "{r}");
    let d = r["digest"].as_str().expect("digest").to_owned();
    assert_eq!(d.len(), 64, "{r}");
    d
}

fn set(doc: &Value, path: &str, v: Value) -> Value {
    let mut out = doc.clone();
    let mut cur = &mut out;
    let parts: Vec<&str> = path.split('.').collect();
    for p in &parts[..parts.len() - 1] {
        cur = cur.as_object_mut().unwrap().entry(*p).or_insert_with(|| json!({}));
    }
    cur[parts[parts.len() - 1]] = v;
    out
}

fn remove(doc: &Value, path: &str) -> Value {
    let mut out = doc.clone();
    let mut cur = &mut out;
    let parts: Vec<&str> = path.split('.').collect();
    for p in &parts[..parts.len() - 1] {
        cur = &mut cur[*p];
    }
    cur.as_object_mut().unwrap().remove(parts[parts.len() - 1]);
    out
}

fn reverse_keys(v: &Value) -> Value {
    match v {
        Value::Object(m) => {
            let mut keys: Vec<_> = m.keys().cloned().collect();
            keys.reverse();
            Value::Object(keys.into_iter().map(|k| (k.clone(), reverse_keys(&m[&k]))).collect())
        }
        Value::Array(a) => Value::Array(a.iter().map(reverse_keys).collect()),
        other => other.clone(),
    }
}

const LEAF: &str = r#"{"schema":"forshor.phase-leaf/v1","form":"signed_product"}"#;
const PRIMITIVE: &str =
    r#"{"schema":"forshor.primitive-selection/v1","backend":"catalytic-b2","scope":"pp"}"#;

#[test]
fn program_digest_cosmetic_invariance_and_kind_sensitivity() {
    let base = load("pp_submission.json");
    let d = digest(&base);
    // Cosmetic: key order and whitespace, in the bytes as well as the value.
    assert_eq!(digest(&reverse_keys(&base)), d);
    let spaced = serde_json::to_string_pretty(&base).unwrap().replace('\n', "\n\t\n  ");
    assert_eq!(run_raw(spaced.as_bytes())["digest"], json!(d));
    // The same request as a full-board submission is the same program.
    let full = load("full_design_submission.json");
    assert_eq!(digest(&remove(&full, "request.adder")), d);
    // Kind-sensitive: each axis of the identity changes it.
    let tree = load("tree_submission.json");
    let variants = [
        ("sliced_add", set(&base, "request.sliced_add", json!(true))),
        ("leaf", set(&base, "submitted.submitted_phase_leaf", serde_json::from_str(LEAF).unwrap())),
        ("tree", tree.clone()),
        ("primitive", set(&base, "submitted.submitted_primitive", serde_json::from_str(PRIMITIVE).unwrap())),
        ("threshold", set(&base, "request.bands", {
            let mut b = base["request"]["bands"].clone();
            b[0]["threshold"] = json!(80);
            b
        })),
    ];
    let mut seen = vec![d.clone()];
    for (name, v) in &variants {
        let x = digest(v);
        assert!(!seen.contains(&x), "{name} must change the digest");
        seen.push(x);
    }
    assert_ne!(digest(&remove(&tree, "request.tree")), digest(&tree));
}

#[test]
fn design_digest_equals_its_pp_input_digest() {
    for name in ["pr569_policy.json", "pr570_policy.json"] {
        let design = load(name);
        let reply = run(&design);
        assert_eq!(reply["schema"], "forshor.program_digest/v1", "{name}: {reply}");
        let input = reply["pp_input"].clone();
        // The default module minus the compose-only leaf keys.
        let module = &design["modules"][design["use"]["default"].as_str().unwrap()];
        let mut want = module.clone();
        for k in ["leaf_method", "max_error", "max_leaf_bits", "rest"] {
            want.as_object_mut().unwrap().remove(k);
        }
        assert_eq!(input, want, "{name}");
        // The design's identity is its pp_input's identity: a bare request
        // is digested as a pp submission of that request.
        let as_pp = json!({"board": "pp", "request": input, "submitted": {}});
        assert_eq!(digest(&as_pp), reply["digest"].as_str().unwrap(), "{name}");
        // A display title is not part of the program.
        assert_eq!(digest(&set(&design, "title", json!("another name"))), reply["digest"].as_str().unwrap());
    }
}

#[test]
fn refuses_without_a_phase_product_input() {
    let want = |doc: Value| {
        let r = run(&doc);
        assert_eq!(r["ok"], false, "{r}");
        assert_eq!(r["state"], "refused", "{r}");
        assert_eq!(r["reason"], "phase_product_input_absent", "{r}");
    };
    want(json!({"board": "full", "phaseProductEntry": "abc", "submitted": {}}));
    want(json!({"board": "compose", "modules": {}, "use": {"default": "m"}}));
    want(json!({"board": "qft"}));
    // A request the product validator refuses is refused with its own code.
    let mut bad = load("pp_submission.json");
    bad["request"]["bands"][0]["k"] = json!(1);
    let r = run(&bad);
    assert_eq!(r["ok"], false, "{r}");
    assert_eq!(r["reason"], "radix", "{r}");
}

fn apply(spec: &Value) -> Value {
    let mut doc = load(spec["file"].as_str().unwrap());
    for (path, v) in spec["set"].as_object().into_iter().flatten() {
        doc = set(&doc, path, v.clone());
    }
    for path in spec["remove"].as_array().into_iter().flatten() {
        doc = remove(&doc, path.as_str().unwrap());
    }
    if spec["reverse_keys"] == true {
        doc = reverse_keys(&doc);
    }
    doc
}

/// Each pair's `publisher_same` is the verdict of the publisher's
/// `sameProgram(a, b) && rowConditionsOf(a) == rowConditionsOf(b)` on the
/// PhaseProduct board, derived by reading `core-v2.ts`. The digest covers the
/// program, the tree, sliced addition, the leaf and the primitive; a pair that
/// differs only on an axis outside the digest says so in `outside_digest`.
#[test]
fn digest_agrees_with_publisher_identity_on_corpus() {
    let corpus = load("publisher_pairs.json");
    let pairs = corpus["pairs"].as_array().unwrap();
    assert!(pairs.len() >= 8);
    for p in pairs {
        let (a, b) = (digest(&apply(&p["a"])), digest(&apply(&p["b"])));
        let same = a == b;
        let name = p["name"].as_str().unwrap();
        if p["outside_digest"].is_string() {
            assert!(same && p["publisher_same"] == false, "{name}: {}", p["outside_digest"]);
        } else {
            assert_eq!(same, p["publisher_same"].as_bool().unwrap(), "{name}: {}", p["reason"]);
        }
    }
}
