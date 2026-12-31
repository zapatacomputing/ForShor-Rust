//! Variable-width test battery (`128..=16384`), n-only modulus invariance,
//! inclusive geometry bounds (`127`, `128`, `16384`, `16385`), and 16384-bit runner limits.

#[path = "width.rs"]
mod width;

use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Stdio};

fn bin() -> String {
    std::env::var("FORSHOR_BIN")
        .ok()
        .or_else(|| option_env!("CARGO_BIN_EXE_forshor").map(str::to_owned))
        .expect("set FORSHOR_BIN to the forshor binary")
}

fn run_cli(args: &[&str], input: &Value) -> Value {
    let mut child = Command::new(bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn forshor");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(format!("{input}\n").as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let line = String::from_utf8(out.stdout).unwrap();
    serde_json::from_str(line.lines().last().unwrap()).unwrap()
}

#[test]
fn mb_linear_a_and_b_price_on_full_and_compose() {
    for backend in ["mb_linear_a", "mb_linear_b"] {
        let full_req = json!({
            "board": "full",
            "experiment": true,
            "request": {
                "mode": "PhaseProduct",
                "exact_widths": true,
                "overflow": "grow",
                "scratch_negation": false,
                "bands": [{
                    "threshold": 18,
                    "k": 2,
                    "points": [[false, 0], [false, -1], [false, 1]],
                    "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]
                }]
            },
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_full_run": {
                    "schema": "forshor.full-run-selection/v1",
                    "design": {
                        "schema": "forshor.design-local/v1",
                        "qft": {
                            "data": {
                                "backend": backend,
                                "target": "approximate",
                                "max_error": "25e-5"
                            }
                        }
                    }
                }
            }
        });
        let r_full = run_cli(&["--clean"], &full_req);
        assert_eq!(r_full["ok"], true, "{backend} full: {r_full}");
        assert!(r_full["bill"]["Q"].as_u64().unwrap() > 0);
        assert!(r_full["bill"]["T"].as_f64().unwrap() > 0.0);

        let compose_req = json!({
            "board": "compose",
            "contract_version": 1,
            "readout": "semiclassical",
            "sizes": [{"n": 2048, "work": 2347, "rounds": 4096}],
            "modules": {
                "m": {
                    "mode": "PhaseProduct",
                    "exact_widths": true,
                    "overflow": "grow",
                    "scratch_negation": false,
                    "bands": [{
                        "threshold": 18,
                        "k": 2,
                        "points": [[false, 0], [false, -1], [false, 1]],
                        "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]
                    }]
                }
            },
            "use": {"default": "m"},
            "fourier": {
                "data": {
                    "backend": backend,
                    "target": "approximate",
                    "max_error": "25e-5"
                }
            }
        });
        let r_comp = run_cli(&["--clean"], &compose_req);
        assert_eq!(r_comp["ok"], true, "{backend} compose: {r_comp}");
        assert!(
            r_comp["evaluations"][0]["instances"][0]["Q_live"]
                .as_u64()
                .unwrap()
                > 0
        );
    }
}

#[test]
fn program_digest_folds_widths_n_and_sizes() {
    let base = json!({
        "board": "pp",
        "request": {
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "grow",
            "scratch_negation": false,
            "bands": [{
                "threshold": 18,
                "k": 2,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]
            }]
        },
        "submitted": {}
    });
    let mut with_w1 = base.clone();
    with_w1["widths_n"] = json!([4096, 16384]);
    let mut with_w2 = base.clone();
    with_w2["widths_n"] = json!([128, 4096, 16384]);
    let d0 = run_cli(&["program-digest"], &base)["digest"]
        .as_str()
        .unwrap()
        .to_string();
    let d1 = run_cli(&["program-digest"], &with_w1)["digest"]
        .as_str()
        .unwrap()
        .to_string();
    let d2 = run_cli(&["program-digest"], &with_w2)["digest"]
        .as_str()
        .unwrap()
        .to_string();
    assert_ne!(d0, d1);
    assert_ne!(d1, d2);
}
