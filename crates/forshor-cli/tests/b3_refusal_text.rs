//! Integration tests for Task 11 (`b3_refusal_text.rs`):
//! - `kick_b3_atlas_names_scopes`: whole run with `atlas:"standalone"` -> `fix` contains `"qft.scratch.backend = catalytic"` (6,446,807,640 sites) and `"atlas 2^-41"`.
//! - `leaf_no_site_wording`: everything-catalytic design -> `R:leaf-no-site` with `"adaptive-b3 owns no rotation in this design"`.
//! - `refusal_text_has_no_internal_ids`: regex scan over emitted `forshor rules --json` returns 0 hits.
//! - `kick_b3_atlas_under_one_second`: fixture whole-run request completes in under 1 s.

use serde_json::{json, Value};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

fn bin() -> String {
    std::env::var("FORSHOR_BIN")
        .ok()
        .or_else(|| option_env!("CARGO_BIN_EXE_forshor").map(str::to_owned))
        .expect("set FORSHOR_BIN to the forshor binary")
}

fn ws_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn run_json(req: &Value) -> Value {
    let mut child = Command::new(bin())
        .args(["--clean"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn forshor");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(serde_json::to_string(req).unwrap().as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "forshor exited nonzero: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    let last = stdout.trim().lines().last().expect("stdout line");
    serde_json::from_str(last).expect("parse json reply")
}

fn grow_module() -> Value {
    let path = ws_dir().join("oracle/fixtures/af_n2048.json");
    let raw = std::fs::read(&path).expect("read af_n2048.json");
    let af: Value = serde_json::from_slice(&raw).expect("parse af_n2048.json");
    let default_name = af["use"]["default"].as_str().unwrap();
    let mut m = af["modules"][default_name].clone();
    m["overflow"] = json!("grow");
    m
}

#[test]
fn kick_b3_atlas_names_scopes() {
    let req = json!({
        "board": "full",
        "experiment": true,
        "request": grow_module(),
        "submitted": {
            "submitted_primitive": {
                "schema": "forshor.primitive-selection/v1",
                "scope": "pp",
                "backend": "adaptive-b3",
                "atlas": "standalone"
            }
        }
    });
    let reply = run_json(&req);
    assert_eq!(reply["ok"], false);
    assert_eq!(reply["reason"], "kick_b3_atlas");
    assert_eq!(reply["kick_sites"], 12_158_719_300u64);
    assert_eq!(reply["atlas_max_sites"], 2_249_999_999u64);

    let ref_obj = &reply["refusal_object"];
    let fix = ref_obj["fix"].as_str().expect("refusal_object.fix");
    assert!(
        fix.contains("qft.scratch.backend = catalytic"),
        "fix should name qft.scratch.backend = catalytic: {fix}"
    );
    assert!(
        fix.contains("6446807640"),
        "fix should state scratch's 6,446,807,640 sites: {fix}"
    );
    assert!(
        fix.contains("atlas 2^-41"),
        "fix should name atlas 2^-41: {fix}"
    );

    let scopes = ref_obj["facts"]["scopes"]
        .as_array()
        .expect("refusal_object.facts.scopes");
    assert!(!scopes.is_empty());
    assert_eq!(scopes[0]["scope"], "scratch");
    assert_eq!(scopes[0]["sites"], 6_446_807_640u64);
    assert_eq!(scopes[0]["removable_by"], "qft_family_backend");
    assert_eq!(ref_obj["facts"]["fits_with_atlas"], "2^-41");
}

#[test]
fn leaf_no_site_wording() {
    let cat_qft = json!({"backend": "catalytic", "target": "approximate", "max_error": "1e-4"});
    let cat_step = json!({"backend": "catalytic", "max_error": "1e-4"});
    let req = json!({
        "board": "full",
        "experiment": true,
        "request": grow_module(),
        "submitted": {
            "submitted_readout": "semiclassical",
            "submitted_primitive": {
                "schema": "forshor.primitive-selection/v1",
                "scope": "pp",
                "backend": "adaptive-b3"
            },
            "submitted_full_run": {
                "schema": "forshor.full-run-selection/v1",
                "design": {
                    "schema": "forshor.design-local/v1",
                    "qft": {
                        "data": cat_qft,
                        "work": cat_qft,
                        "scratch": cat_qft
                    },
                    "phase_product": {
                        "step1": cat_step,
                        "step2": cat_step,
                        "step4": cat_step,
                        "step5": cat_step
                    }
                }
            }
        }
    });
    let reply = run_json(&req);
    assert_eq!(reply["ok"], false);
    assert_eq!(reply["reason"], "R:leaf-no-site");
    let msg = reply["refusal_object"]["message"]
        .as_str()
        .expect("refusal_object.message");
    assert!(
        msg.contains("adaptive-b3 owns no rotation in this design"),
        "unexpected R:leaf-no-site message: {msg}"
    );
}

#[test]
fn refusal_text_has_no_internal_ids() {
    let out = Command::new(bin())
        .args(["rules", "--json"])
        .output()
        .expect("run forshor rules --json");
    assert!(out.status.success());
    let text = String::from_utf8(out.stdout).unwrap();
    let doc: Value = serde_json::from_str(text.trim()).unwrap();
    let forbidden = [
        ["L", "0"].concat(),
        ["L", "1"].concat(),
        ["L", "2"].concat(),
        ["L", "3"].concat(),
        ["L", "4"].concat(),
        ["L", "5"].concat(),
        ["L", "6"].concat(),
        ["L", "7"].concat(),
        ["L", "8"].concat(),
        ["L", "9"].concat(),
        ["B3", "C"].concat(),
        ["DS", "-"].concat(),
        ["U", "17"].concat(),
        "ruling".to_string(),
    ];
    for r in doc["rules"].as_array().unwrap() {
        for field in ["message", "fix"] {
            let s = r[field].as_str().unwrap_or("");
            for tok in &forbidden {
                assert!(
                    !s.contains(tok),
                    "rule {} field {} contains forbidden token {:?}: {}",
                    r["id"],
                    field,
                    tok,
                    s
                );
            }
        }
    }
}

#[test]
fn kick_b3_atlas_under_one_second() {
    let req = json!({
        "board": "full",
        "experiment": true,
        "request": grow_module(),
        "submitted": {
            "submitted_primitive": {
                "schema": "forshor.primitive-selection/v1",
                "scope": "pp",
                "backend": "adaptive-b3",
                "atlas": "standalone"
            }
        }
    });
    // Warm up once, then measure.
    let _ = run_json(&req);
    let t0 = Instant::now();
    let reply = run_json(&req);
    let elapsed = t0.elapsed();
    assert_eq!(reply["ok"], false);
    assert_eq!(reply["reason"], "kick_b3_atlas");
    assert!(
        elapsed.as_secs_f64() < 1.0,
        "kick_b3_atlas took {:?} (>= 1.0 s)",
        elapsed
    );
}
