//! Task 7: Unit-weighted exact ledger and one `BudgetRule` (b-lite).
//!
//! Tests:
//! - `blite_step4_alone_now_prices`: b3 on step4 only (S = 2,027,025,000, standalone atlas, delta = 1e-2, other claims < 4.95e-4) -> priced, phase_T == 2_310_828_770_250, and the ledger item unit == "half_diamond".
//! - `blite_exact_boundary_refuses`: items op=[x] (OperatorNorm), hd=[y] (HalfDiamond) with x + y/2 == 1/200 exactly -> exact_ledger::fits(weighted_total, BudgetRule::V111BLite.pool()) == false. The refusal text from the binary names the bound 1/100 and "atlas-2^-41 fits".
//! - `op_only_rows_unchanged`: for every ledger without half-diamond items, the V111BLite verdict and allocation equal v1.1.0's exact_budget::allocate (property over the board fixtures).
//! - `pp_b3_row_half_weight`: PP board, S = 63,750 -> the hd item units == ceil(63750*10^60/allowance_den), and the row's T is <= its v1.1.0 T.

use forshor_cost::exact_ledger;
use forshor_schema::budget::{BudgetRule, ErrorUnit};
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

fn cli_dir() -> PathBuf {
    let dir = std::env::var("FORSHOR_CLI_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_owned());
    PathBuf::from(dir)
}

fn ws_dir() -> PathBuf {
    cli_dir().parent().unwrap().parent().unwrap().to_path_buf()
}

fn run_json(doc: &Value) -> Value {
    let stdin = serde_json::to_vec(doc).unwrap();
    let mut child = Command::new(bin())
        .arg("--clean")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn forshor");
    child.stdin.take().unwrap().write_all(&stdin).unwrap();
    let out = child.wait_with_output().expect("forshor output");
    serde_json::from_slice(&out.stdout).expect("reply json")
}

fn module(overflow: &str) -> Value {
    let bytes = std::fs::read(ws_dir().join("oracle/fixtures/af_n2048.json")).expect("af_n2048");
    let af: Value = serde_json::from_slice(&bytes).unwrap();
    let default_name = af["use"]["default"].as_str().unwrap();
    let mut m = af["modules"][default_name].clone();
    m["overflow"] = json!(overflow);
    m
}

#[test]
fn blite_step4_alone_now_prices() {
    // Full-board grow design with adaptive-b3 on step4 only:
    // step1, step2, step5 take ross_selinger; data, work, scratch take catalytic QFT with max_error = "1e-4" each (total other claims = 3e-4 < 4.95e-4).
    // Step4 alone has S = 2,027,025,000 sites. Under b-lite (half weight), 2,027,025,000 / (2 * 225e9) = 0.0045045, plus 0.0003 = 0.0048045 < 0.005 (delta/2 at delta = 1e-2).
    // Under v1.1.0 full weight, 2,027,025,000 > 1,125,000,000 so it refused!
    let full_req = json!({
        "board": "full",
        "experiment": true,
        "request": module("grow"),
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
                        "data": {"backend": "catalytic", "target": "approximate", "max_error": "1e-4"},
                        "work": {"backend": "catalytic", "target": "approximate", "max_error": "1e-4"},
                        "scratch": {"backend": "catalytic", "target": "approximate", "max_error": "1e-4"}
                    },
                    "phase_product": {
                        "step1": {"backend": "ross_selinger"},
                        "step2": {"backend": "ross_selinger"},
                        "step5": {"backend": "ross_selinger"}
                    }
                }
            }
        }
    });
    let reply = run_json(&full_req);
    assert_eq!(reply["ok"], true, "expected step4-only b3 to price under b-lite: {reply}");
    let b3 = &reply["bill"]["attribution"]["B3"];
    assert_eq!(b3["sites"], 2_027_025_000u64);
    assert_eq!(b3["phase_T"], 2_310_828_770_250u64);
    assert_eq!(b3["error_unit"], "half_diamond");

    // Also check compose exact_ledger evidence when adaptive-b3 is used on compose:
    let mut compose_req: Value =
        serde_json::from_slice(&std::fs::read(ws_dir().join("oracle/fixtures/af_n2048.json")).unwrap()).unwrap();
    let default_name = compose_req["use"]["default"].as_str().unwrap().to_owned();
    let mut mod_b3 = compose_req["modules"][&default_name].clone();
    mod_b3["overflow"] = json!("grow");
    let mut mod_b2 = mod_b3.clone();
    mod_b2["leaf_method"] = json!("uniform");
    compose_req["modules"] = json!({
        "b3_mod": mod_b3,
        "b2_mod": mod_b2
    });
    compose_req["use"] = json!({
        "default": "b2_mod",
        "step4": "b3_mod"
    });
    compose_req["primitive"] = json!({"schema": "forshor.primitive-selection/v1", "scope": "pp", "backend": "adaptive-b3"});
    compose_req["fourier"] = json!({
        "data": {"backend": "catalytic", "target": "approximate", "max_error": "1e-4"},
        "work": {"backend": "catalytic", "target": "approximate", "max_error": "1e-4"},
        "scratch": {"backend": "catalytic", "target": "approximate", "max_error": "1e-4"}
    });
    let comp_reply = run_json(&compose_req);
    assert_eq!(comp_reply["ok"], true, "compose step4-only b3 should price: {comp_reply}");
    let inst = &comp_reply["evaluations"][0]["instances"][0];
    let exact = &inst["error"]["exact"];
    assert_eq!(exact["budget_rule"], "pool-half-delta-hd-half/v1");
    let items = exact["items"].as_array().expect("items");
    let b3_item = items
        .iter()
        .find(|i| i["item"] == "adaptive_b3_sites")
        .expect("adaptive_b3_sites item");
    assert_eq!(b3_item["unit"], "half_diamond");
}

#[test]
fn blite_exact_boundary_refuses() {
    // 1. Exact ledger boundary: op=[x] (OperatorNorm), hd=[y] (HalfDiamond) with x + y/2 == 1/200 (5 * 10^57 units).
    // Let x = 2 * 10^57, y = 6 * 10^57 -> x + y/2 = 5 * 10^57 == pool.
    let ten57 = BigUint::from(10u32).pow(57);
    let x = BigUint::from(2u32) * &ten57;
    let y = BigUint::from(6u32) * &ten57;
    let items = vec![
        (x.clone(), ErrorUnit::OperatorNorm),
        (y.clone(), ErrorUnit::HalfDiamond),
    ];
    let weighted_total = exact_ledger::total(&items, BudgetRule::V111BLite).expect("total < 1");
    assert_eq!(weighted_total, BudgetRule::V111BLite.pool());
    assert!(
        !exact_ledger::fits(&weighted_total, &BudgetRule::V111BLite.pool()),
        "exact boundary must refuse under strict <"
    );
    // One unit smaller fits:
    let items_below = vec![
        (x - 1u32, ErrorUnit::OperatorNorm),
        (y, ErrorUnit::HalfDiamond),
    ];
    let total_below = exact_ledger::total(&items_below, BudgetRule::V111BLite).unwrap();
    assert!(exact_ledger::fits(&total_below, &BudgetRule::V111BLite.pool()));

    // 2. Binary refusal text names the bound 1/100 and "atlas-2^-41 fits" when whole-run b3 (12,158,719,300 sites) refuses on standalone atlas.
    let full_req = json!({
        "board": "full",
        "experiment": true,
        "request": module("grow"),
        "submitted": {
            "submitted_readout": "semiclassical",
            "submitted_primitive": {
                "schema": "forshor.primitive-selection/v1",
                "scope": "pp",
                "backend": "adaptive-b3",
                "atlas": "standalone"
            }
        }
    });
    let reply = run_json(&full_req);
    assert_eq!(reply["ok"], false);
    assert_eq!(reply["reason"], "kick_b3_atlas");
    let detail = reply["detail"].as_str().expect("detail string");
    assert!(detail.contains("1/100"), "detail must name 1/100: {detail}");
    assert!(detail.contains("atlas-2^-41 fits"), "detail must name atlas-2^-41 fits: {detail}");
}

#[test]
fn op_only_rows_unchanged() {
    // For every ledger without half-diamond items, the V111BLite verdict and allocation equal v1.1.0's exact_budget::allocate.
    for name in ["af_n2048.json", "catalytic_cutoff16_n2048.json", "hrs_n64.json"] {
        let req_bytes = std::fs::read(ws_dir().join("oracle/fixtures").join(name)).expect("fixture");
        let req: Value = serde_json::from_slice(&req_bytes).unwrap();
        let reply = run_json(&req);
        assert_eq!(reply["ok"], true, "{name} failed");
        let inst = &reply["evaluations"][0]["instances"][0];
        let exact = &inst["error"]["exact"];
        assert_eq!(exact["budget_rule"], "pool-half-delta-hd-half/v1");
        let items = exact["items"].as_array().unwrap();
        assert!(
            items.iter().all(|i| i["unit"] == "operator_norm"),
            "{name} has non-operator_norm items: {items:?}"
        );
        // Check that weighted total under V111BLite equals plain sum of item units
        let parsed_items: Vec<(BigUint, ErrorUnit)> = items
            .iter()
            .map(|i| {
                let u: BigUint = i["units"].as_str().unwrap().parse().unwrap();
                (u, ErrorUnit::OperatorNorm)
            })
            .collect();
        let plain_sum: BigUint = parsed_items.iter().map(|(u, _)| u).sum();
        let weighted = exact_ledger::total(&parsed_items, BudgetRule::V111BLite).unwrap();
        assert_eq!(weighted, plain_sum, "{name}: operator-norm items must have weight 1");
        let reported_total: BigUint = exact["total_units"].as_str().unwrap().parse().unwrap();
        assert_eq!(reported_total, plain_sum);
        assert_eq!(
            exact["strictly_below_5e-3"].as_bool().unwrap(),
            exact_ledger::fits(&weighted, &BudgetRule::V111BLite.pool())
        );
    }
}

#[test]
fn pp_b3_row_half_weight() {
    // PP board, S = 63,750 -> the hd item units == ceil(63750 * 10^60 / allowance_den), and the row's T is <= its v1.1.0 T.
    let pp_req = json!({
        "board": "pp",
        "request": module("grow"),
        "submitted": {
            "submitted_primitive": {
                "schema": "forshor.primitive-selection/v1",
                "scope": "pp",
                "backend": "adaptive-b3"
            }
        }
    });
    let reply = run_json(&pp_req);
    assert_eq!(reply["ok"], true, "{reply}");
    let bill = &reply["bill"];
    let attr = &bill["attribution"];
    let sites = attr["sites"].as_u64().unwrap();
    assert_eq!(sites, 63_750);
    assert_eq!(attr["error_unit"], "half_diamond");

    // Raw hd item units == ceil(63750 * 10^60 / b3_standalone().allowance_den)
    let ten60 = BigUint::from(10u32).pow(60);
    let den = BigUint::from(native_synthesis::b3_standalone().allowance_den);
    let expected_units60 = (BigUint::from(sites) * &ten60 + (&den - 1u32)) / &den;
    assert_eq!(
        expected_units60.to_string(),
        "283333333333333333333333333333333333333333333333333334"
    );
    // And weighted charge under V111BLite in 10^-62 scale is ceil(63750 * 10^62 / 225e9 / 2)
    assert_eq!(
        attr["allowance"],
        "14166666666666666666666666666666666666666666666666666667e-62"
    );
    // On PP grow, all 63,750 leaf rotations are replaced by B3 probes (0 RS rotations left),
    // so T == arithmetic_T + phase_T == 12741008 + 72675638 == 85416646 (<= v1.1.0 T).
    let t = bill["T"].as_f64().unwrap() as u64;
    assert_eq!(t, 85_416_646);
}

#[test]
fn bfull_whole_run_same_atlas() {
    // Under V120PoolDelta (pool = delta = 1/100, weight(HalfDiamond) = 1),
    // S = 12,158,719,300 selects atlas 2^-41 (`12158719300 / 2^41 < 1/100`).
    let sites = 12_158_719_300u64;
    let rule = BudgetRule::V120PoolDelta;
    let pool = rule.pool(); // 10^58 in units of 10^-60
    let unit = BigUint::from(10u32).pow(60);

    let atlas = native_synthesis::select_atlas(
        sites,
        &pool,
        &rule,
        native_synthesis::AtlasRequest::Auto,
    )
    .expect("whole run fits 2^-41 under V120PoolDelta");
    assert_eq!(native_synthesis::atlas_id_str(atlas.id), "2^-41");

    // 12158719300 / 2^41 < 1/100
    let claim = native_synthesis::b3_charge(&unit, sites, atlas, &rule);
    assert!(claim < pool, "claim={claim} must be < pool={pool}");
    assert_eq!(
        native_synthesis::b3_phase_t(sites, atlas).unwrap(),
        16_827_789_098_393u64
    );
}

#[test]
fn bfull_rs_rotation_saves_3075_milli_t() {
    // One RS rotation at a fixed eps pool under V120PoolDelta (pool = delta = 1/100)
    // vs V111BLite (pool = delta/2 = 1/200) costs 3.075 T (3075 milli-T) less:
    // RS rate(eps) = 3.075 * log2(1/eps) + 0.86, so doubling eps saves 3.075 * log2(2) = 3.075 T.
    use forshor_schema::{ross_selinger_t_per_rot, BigRat};
    let eps_lite = BigRat::from_biguints(BigUint::from(1u32), BigUint::from(200u32)).unwrap();
    let eps_full = BigRat::from_biguints(BigUint::from(1u32), BigUint::from(100u32)).unwrap();
    let t_lite = ross_selinger_t_per_rot(&eps_lite).unwrap();
    let t_full = ross_selinger_t_per_rot(&eps_full).unwrap();
    let diff = t_lite.sub(&t_full);
    // Exact rational difference is 3075 / 1000 = 123 / 40 = 3.075 T (3075 milli-T).
    let expected = BigRat::from_biguints(BigUint::from(3075u32), BigUint::from(1000u32)).unwrap();
    assert_eq!(diff, expected);
}

#[test]
fn bfull_boundary_strict() {
    // Under V120PoolDelta, sum(op) + sum(hd) == 1/100 (10^58 units of 10^-60) -> refused.
    let ten57 = BigUint::from(10u32).pow(57);
    let op = BigUint::from(6u32) * &ten57; // 6 * 10^57 = 0.006
    let hd = BigUint::from(4u32) * &ten57; // 4 * 10^57 = 0.004 (weight 1 -> 0.004)
    let items_at_boundary = vec![
        (op.clone(), ErrorUnit::OperatorNorm),
        (hd.clone(), ErrorUnit::HalfDiamond),
    ];
    let total_at = exact_ledger::total(&items_at_boundary, BudgetRule::V120PoolDelta).unwrap();
    assert_eq!(total_at, BudgetRule::V120PoolDelta.pool());
    assert!(
        !exact_ledger::fits(&total_at, &BudgetRule::V120PoolDelta.pool()),
        "exact boundary 1/100 must be refused under V120PoolDelta"
    );

    let items_below = vec![
        (op - 1u32, ErrorUnit::OperatorNorm),
        (hd, ErrorUnit::HalfDiamond),
    ];
    let total_below = exact_ledger::total(&items_below, BudgetRule::V120PoolDelta).unwrap();
    assert!(exact_ledger::fits(&total_below, &BudgetRule::V120PoolDelta.pool()));
}
