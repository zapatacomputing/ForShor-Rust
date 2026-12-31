//! Integration tests for user PP/PTP window sites (`ProductSessionSite` / `forshor.windowed/v1`),
//! merged-window lookup (`TrimAdapter`), and N-independent ANF lookup (`AnfUncomputeWrap`).

use num_bigint::BigUint;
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

fn data_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data/design_pp_parity/requests")
}

fn pp_template() -> Value {
    let raw = std::fs::read(data_dir().join("template_pp.json")).expect("template_pp.json");
    let v: Value = serde_json::from_slice(&raw).expect("json");
    v["request"].clone()
}

fn ptp_template() -> Value {
    let raw = std::fs::read(data_dir().join("template_ptp.json")).expect("template_ptp.json");
    let v: Value = serde_json::from_slice(&raw).expect("json");
    v["request"].clone()
}

fn run_args(args: &[&str], doc: &Value) -> Value {
    let stdin = serde_json::to_vec(doc).expect("serialize");
    let mut child = Command::new(bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn forshor");
    child.stdin.take().unwrap().write_all(&stdin).unwrap();
    let out = child.wait_with_output().expect("forshor output");
    let line = String::from_utf8(out.stdout)
        .expect("utf8")
        .trim()
        .lines()
        .last()
        .expect("output line")
        .to_owned();
    serde_json::from_str(&line).expect("reply json")
}

fn run_clean(doc: &Value) -> Value {
    run_args(&["--clean"], doc)
}

fn run_digest(doc: &Value) -> Value {
    run_args(&["program-digest"], doc)
}

fn native_runs() -> Value {
    json!([{"count": 14, "width": 27}, {"count": 143, "width": 26}])
}

fn parse_rat(s: &str) -> (BigUint, BigUint) {
    let (n, d) = s.split_once('/').expect("rational p/q");
    assert!(!s.contains('.') && !s.contains('e') && !s.contains('E'));
    let num: BigUint = n.parse().expect("num");
    let den: BigUint = d.parse().expect("den");
    assert!(den > BigUint::from(0u32));
    (num, den)
}

fn add_rat(a: &(BigUint, BigUint), b: &(BigUint, BigUint)) -> (BigUint, BigUint) {
    (&a.0 * &b.1 + &b.0 * &a.1, &a.1 * &b.1)
}

fn mul_rat_int(a: &(BigUint, BigUint), k: u64) -> (BigUint, BigUint) {
    (&a.0 * BigUint::from(k), a.1.clone())
}

fn ceil_rat(a: &(BigUint, BigUint)) -> BigUint {
    (&a.0 + &a.1 - BigUint::from(1u32)) / &a.1
}

#[test]
fn pp_template_at_u2_dims() {
    let req = json!({
        "board": "full",
        "submitted": {
            "submitted_modexp": {
                "schema": "forshor.windowed/v1",
                "n": 2048,
                "runs": native_runs(),
                "lookup": {"select_swap": {"swap_bits": 7}},
                "sites": {
                    "u1": {"pinned": {"id": "native-u1u5-2049x2048x2106"}},
                    "u2": {"policy": {"board": "pp", "policy": pp_template()}},
                    "u5": {"pinned": {"id": "native-u1u5-2049x2048x2106"}}
                },
                "site_eps": [
                    {"num": "0", "den": "1"},
                    {"num": "1", "den": "100"},
                    {"num": "0", "den": "1"}
                ],
                "shifted_add": false,
                "readout": "semiclassical",
                "synthesis": "ross_selinger"
            }
        }
    });
    // Note: site_eps sum here is 157 * 1/100 > 1/200, so test both a fitting site_eps and inspect U2:
    let mut fitting = req.clone();
    fitting["submitted"]["submitted_modexp"]["site_eps"] = json!([
        {"num": "0", "den": "1"},
        {"num": "1", "den": "1000000"},
        {"num": "0", "den": "1"}
    ]);
    let reply = run_clean(&fitting);
    assert_eq!(reply["ok"], true, "{reply}");
    let u2 = &reply["receipt"]["windowed"]["sites"]["U2"];
    assert_eq!(u2["source"], "policy");
    assert_eq!(u2["peak"], 5_066);
    assert_eq!(u2["rotations"], 265_625);
    let t_exact_str = u2["t_exact"].as_str().expect("t_exact string");
    let (num, den) = parse_rat(t_exact_str);
    assert!(den > BigUint::from(1u32), "t_exact is a fraction, never an f64: {t_exact_str}");
    assert!(num > BigUint::from(0u32));
}

#[test]
fn ptp_template_at_u1_u5_dims() {
    let req = json!({
        "board": "full",
        "submitted": {
            "submitted_modexp": {
                "schema": "forshor.windowed/v1",
                "n": 2048,
                "runs": native_runs(),
                "lookup": {"select_swap": {"swap_bits": 7}},
                "sites": {
                    "u1": {"policy": {"board": "ptp", "policy": ptp_template()}},
                    "u2": {"pinned": {"id": "native-u2-2106x2049"}},
                    "u5": {"policy": {"board": "ptp", "policy": ptp_template()}}
                },
                "site_eps": [
                    {"num": "1", "den": "1000000"},
                    {"num": "0", "den": "1"},
                    {"num": "1", "den": "1000000"}
                ],
                "shifted_add": false,
                "readout": "semiclassical",
                "synthesis": "ross_selinger"
            }
        }
    });
    let reply = run_clean(&req);
    assert_eq!(reply["ok"], true, "{reply}");
    let sites = &reply["receipt"]["windowed"]["sites"];
    assert_eq!(sites["U1"]["peak"], 8_042);
    assert_eq!(sites["U5"]["peak"], 8_053);
    let _ = parse_rat(sites["U1"]["t_exact"].as_str().unwrap());
    let _ = parse_rat(sites["U5"]["t_exact"].as_str().unwrap());
}

#[test]
fn site_policy_digest_matches_pp_board_digest() {
    let pp_pol = pp_template();
    let ptp_pol = ptp_template();
    let pp_board_digest = run_digest(&json!({"board": "pp", "request": pp_pol, "submitted": {}}))
        ["digest"]
        .as_str()
        .expect("pp digest")
        .to_owned();
    let ptp_board_digest = run_digest(&json!({"board": "ptp", "request": ptp_pol, "submitted": {}}))
        ["digest"]
        .as_str()
        .expect("ptp digest")
        .to_owned();

    let req = json!({
        "board": "full",
        "submitted": {
            "submitted_modexp": {
                "schema": "forshor.windowed/v1",
                "n": 2048,
                "runs": native_runs(),
                "lookup": {"select_swap": {"swap_bits": 7}},
                "sites": {
                    "u1": {"policy": {"board": "ptp", "policy": ptp_template()}},
                    "u2": {"policy": {"board": "pp", "policy": pp_template()}},
                    "u5": {"policy": {"board": "ptp", "policy": ptp_template()}}
                },
                "site_eps": [
                    {"num": "1", "den": "1000000"},
                    {"num": "1", "den": "1000000"},
                    {"num": "1", "den": "1000000"}
                ],
                "shifted_add": false,
                "readout": "semiclassical",
                "synthesis": "ross_selinger"
            }
        }
    });
    let reply = run_clean(&req);
    assert_eq!(reply["ok"], true, "{reply}");
    let sites = &reply["receipt"]["windowed"]["sites"];
    assert_eq!(sites["U2"]["programDigest"], pp_board_digest);
    assert_eq!(sites["U1"]["programDigest"], ptp_board_digest);
    assert_eq!(sites["U5"]["programDigest"], ptp_board_digest);
}

#[test]
fn site_errors_in_one_ledger() {
    // 157 windows (m = 157) with mixed_fallback readout and three user policy sites:
    // error_items.len() == 3*m + 2 (readout.synthesis + prep.words).
    let req = json!({
        "board": "full",
        "submitted": {
            "submitted_modexp": {
                "schema": "forshor.windowed/v1",
                "n": 2048,
                "runs": native_runs(),
                "lookup": {"select_swap": {"swap_bits": 7}},
                "sites": {
                    "u1": {"policy": {"board": "ptp", "policy": ptp_template()}},
                    "u2": {"policy": {"board": "pp", "policy": pp_template()}},
                    "u5": {"policy": {"board": "ptp", "policy": ptp_template()}}
                },
                "site_eps": [
                    {"num": "1", "den": "1000000"},
                    {"num": "1", "den": "1000000"},
                    {"num": "1", "den": "1000000"}
                ],
                "readout_eps": {"num": "1", "den": "1020750000"},
                "shifted_add": false,
                "readout": "semiclassical",
                "synthesis": "mixed_fallback"
            }
        }
    });
    let reply = run_clean(&req);
    assert_eq!(reply["ok"], true, "{reply}");
    let block = &reply["receipt"]["windowed"];
    let items = block["error_items"].as_array().expect("error_items array");
    // 3 * 157 = 471 site items + 2 readout/prep items = 473 items
    assert_eq!(items.len(), 3 * 157 + 2);

    // Now set site_eps so the total reaches or exceeds the pool (1/200 at delta = 1/100):
    let mut at_pool = req.clone();
    at_pool["submitted"]["submitted_modexp"]["site_eps"] = json!([
        {"num": "1", "den": "94200"},
        {"num": "1", "den": "94200"},
        {"num": "1", "den": "94200"}
    ]);
    let refused = run_clean(&at_pool);
    assert_eq!(refused["ok"], false, "{refused}");
    assert_eq!(refused["reason"], "ledger_not_strictly_below");
    assert_eq!(refused["refusal_object"]["class"], "rule");
    let detail = format!(
        "{} {}",
        refused["refusal"]["reason"].as_str().unwrap_or(""),
        refused["refusal_object"]["message"].as_str().unwrap_or("")
    );
    assert!(detail.contains("1/200"), "message must name the bound 1/200: {detail}");
}

#[test]
fn missing_site_eps_refused_with_fix() {
    let req = json!({
        "board": "full",
        "submitted": {
            "submitted_modexp": {
                "schema": "forshor.windowed/v1",
                "n": 2048,
                "runs": native_runs(),
                "lookup": {"select_swap": {"swap_bits": 7}},
                "sites": {
                    "u1": {"pinned": {"id": "native-u1u5-2049x2048x2106"}},
                    "u2": {"policy": {"board": "pp", "policy": pp_template()}},
                    "u5": {"pinned": {"id": "native-u1u5-2049x2048x2106"}}
                },
                "shifted_add": false,
                "readout": "semiclassical",
                "synthesis": "ross_selinger"
            }
        }
    });
    let reply = run_clean(&req);
    assert_eq!(reply["ok"], false, "{reply}");
    assert_eq!(reply["reason"], "window_site_eps_required");
    assert_eq!(reply["refusal_object"]["class"], "rule");

    // Extract the suggested triple from the fix and verify it prices strictly below the pool:
    let reason = reply["refusal"]["reason"].as_str().expect("reason");
    let start = reason.find("[{\"num\"").expect("suggested triple in reason");
    let suggested: Value = serde_json::from_str(&reason[start..]).expect("valid JSON triple");
    let mut fixed = req.clone();
    fixed["submitted"]["submitted_modexp"]["site_eps"] = suggested;
    let priced = run_clean(&fixed);
    assert_eq!(priced["ok"], true, "suggested triple must price strictly below pool: {priced}");
}

#[test]
fn run_t_rounded_once() {
    // Three policy sites with fractional t_exact (different site_eps denominators so fractional parts add):
    // the run t_exact equals the exact rational sum, and the published T_ceil is ceil(sum), not sum of ceils.
    let req = json!({
        "board": "full",
        "submitted": {
            "submitted_modexp": {
                "schema": "forshor.windowed/v1",
                "n": 2048,
                "runs": native_runs(),
                "lookup": {"select_swap": {"swap_bits": 7}},
                "sites": {
                    "u1": {"policy": {"board": "ptp", "policy": ptp_template()}},
                    "u2": {"policy": {"board": "pp", "policy": pp_template()}},
                    "u5": {"policy": {"board": "ptp", "policy": ptp_template()}}
                },
                "site_eps": [
                    {"num": "1", "den": "700000"},
                    {"num": "1", "den": "900000"},
                    {"num": "1", "den": "1100000"}
                ],
                "shifted_add": false,
                "readout": "semiclassical",
                "synthesis": "ross_selinger"
            }
        }
    });
    let reply = run_clean(&req);
    assert_eq!(reply["ok"], true, "{reply}");
    let block = &reply["receipt"]["windowed"];
    let u1_t = parse_rat(block["sites"]["U1"]["t_exact"].as_str().unwrap());
    let u2_t = parse_rat(block["sites"]["U2"]["t_exact"].as_str().unwrap());
    let u5_t = parse_rat(block["sites"]["U5"]["t_exact"].as_str().unwrap());
    assert!(u1_t.1 > BigUint::from(1u32));
    assert!(u2_t.1 > BigUint::from(1u32));
    assert!(u5_t.1 > BigUint::from(1u32));

    let run_t = parse_rat(block["t_exact"].as_str().unwrap());
    // Non-site base for native_runs [(14, 27), (143, 26)] is 7949344108 - 157 * 39399260 = 1763660288
    let non_site_base = (BigUint::from(1_763_660_288u64), BigUint::from(1u32));
    let site_sum_per_win = add_rat(&add_rat(&u1_t, &u2_t), &u5_t);
    let site_sum_all = mul_rat_int(&site_sum_per_win, 157);
    let expected = add_rat(&non_site_base, &site_sum_all);
    // Cross-multiply to check exact equality of rationals:
    assert_eq!(&run_t.0 * &expected.1, &expected.0 * &run_t.1);
    let want_ceil = ceil_rat(&run_t).to_string();
    assert_eq!(block["t_ceil"].as_str().unwrap(), want_ceil);
    assert_eq!(reply["bill"]["T_ceil"].as_str().unwrap(), want_ceil);

    // Sum of per-window rounded ceilings is strictly larger than rounding once at the root:
    let sum_of_ceils = BigUint::from(1_763_660_288u64)
        + BigUint::from(157u32) * (ceil_rat(&u1_t) + ceil_rat(&u2_t) + ceil_rat(&u5_t));
    assert!(
        ceil_rat(&run_t) < sum_of_ceils,
        "rounding once at root ({}) must be strictly less than rounding per site ({})",
        ceil_rat(&run_t),
        sum_of_ceils
    );
}

#[test]
fn merged_and_anf_lookups_in_windowed_schedule() {
    // 1. merged_window lookup in a windowed schedule:
    let merged_req = json!({
        "board": "full",
        "submitted": {
            "submitted_modexp": {
                "schema": "forshor.windowed/v1",
                "n": 2048,
                "runs": native_runs(),
                "lookup": {"merged": {}},
                "sites": {
                    "u1": {"pinned": {"id": "native-u1u5-2049x2048x2106"}},
                    "u2": {"pinned": {"id": "native-u2-2106x2049"}},
                    "u5": {"pinned": {"id": "native-u1u5-2049x2048x2106"}}
                },
                "shifted_add": false,
                "readout": "semiclassical",
                "synthesis": "ross_selinger"
            }
        }
    });
    let merged_reply = run_clean(&merged_req);
    assert_eq!(merged_reply["ok"], true, "{merged_reply}");
    let l27 = &merged_reply["receipt"]["windowed"]["lookup"]["27"];
    assert_eq!(l27["kind"], "merged_window");
    assert_eq!(l27["adapter"], "window_trim");

    // 2. N-independent anf_monomial lookups (rolling_anf, bilinear_anf, packed_zero_tail):
    for fam in ["rolling_anf", "bilinear_anf", "packed_zero_tail"] {
        let mut anf_req = merged_req.clone();
        anf_req["submitted"]["submitted_modexp"]["lookup"] = json!({"anf": {"family": fam}});
        let anf_reply = run_clean(&anf_req);
        assert_eq!(anf_reply["ok"], true, "family {fam}: {anf_reply}");
        let entry = &anf_reply["receipt"]["windowed"]["lookup"]["27"];
        assert_eq!(entry["kind"], "anf_monomial");
        assert_eq!(entry["family"], fam);
        assert_eq!(entry["adapter"], "anf_uncompute");
    }

    // 3. N-dependent ANF families refused with anf_n_dependent:
    let mut bad_req = merged_req;
    bad_req["submitted"]["submitted_modexp"]["lookup"] = json!({"anf": {"family": "selective_skip"}});
    let bad_reply = run_clean(&bad_req);
    assert_eq!(bad_reply["ok"], false);
    assert_eq!(bad_reply["reason"], "anf_n_dependent");
}
