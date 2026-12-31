//! ForShor-Rust offline verified CLI (`https://github.com/zapatacomputing/ForShor-Rust`).
//! Zero Lean, zero shell, `#![forbid(unsafe_code)]`, 17 Verus `--no-cheating` crates,
//! 6 S5 Aeneas-extracted Lean kernels, 15 retained boards.
#![forbid(unsafe_code)]
#![recursion_limit = "512"]
mod accounting;
mod allocation;
mod b3_atlases;
mod certify;
mod component;
mod compose;
mod design;
mod envelope_v2;
mod geometry_cli;
mod hosted_rules;
mod json;
mod methods;
mod modular_boards;
mod pebbling;
mod program_digest;
mod reference;
mod refine;
mod refusal_object;
mod rules_table;
mod size;
mod subroutine_cli;
mod transforms;
mod windowed_board;
mod windowed_site;

use crate::json::{object, tag, Result};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Read, Write};
use std::sync::OnceLock;

static DYNAMIC_CATALOG: OnceLock<BTreeMap<String, Value>> = OnceLock::new();

const FORSHOR_REPO: &str = "https://github.com/zapatacomputing/ForShor-Rust";
const FORSHOR_VERSION: &str = match option_env!("CARGO_PKG_VERSION") {
    Some(v) => v,
    None => "1.2.1",
};
const PROFILE: &str = "ForShor-Rust/v1.1.0@2ed81b01:183ae1ce:1e-2";
const LIMIT: usize = 17 * 1024 * 1024;
const MAX_CATALOG_OVERLAY_BYTES: u64 = 64 * 1024 * 1024;
const CATALOG: &[u8] = include_bytes!("../catalog.json");
include!("index.rs");

fn digest(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn bytes(v: &Value) -> Vec<u8> {
    serde_json::to_vec(v).expect("JSON value")
}

fn schedule_order<'a>(msg: &'a json::Object, readout: &str) -> Result<&'a str> {
    let default = match readout {
        "coherent" => "ascending",
        "semiclassical" => "descending",
        _ => return Err("readout_route"),
    };
    let order = tag(msg, "power_order", default)?;
    if !matches!(order, "ascending" | "descending") {
        return Err("power_order");
    }
    if readout == "semiclassical" && order != "descending" {
        return Err("noncausal_feedback_order");
    }
    Ok(order)
}

fn schedule(rounds: u32, readout: &str, order: &str) -> Result<Value> {
    let measured = readout == "semiclassical";
    let indices = (0..rounds)
        .map(|i| {
            method_rules::power_index(rounds, i, order == "descending", measured)
                .ok_or("noncausal_feedback_order")
        })
        .collect::<Result<Vec<_>>>()?;
    let first = indices.first().ok_or("no_rounds")?;
    let last = indices.last().unwrap();
    let exp_spec =
        forshor_schema::ExponentSpec::single(rounds as u64, measured).map_err(|_| "no_rounds")?;
    let ctrl_wires = exp_spec.control_wires();
    let (_, fb_rots) =
        method_rules::feedback_rotations_multi(&[rounds as u64], measured).ok_or("no_rounds")?;
    Ok(
        json!({"rounds":rounds,"control_wires":ctrl_wires,
        "power_order":order,"power_index":format!("{first}..{last}"),
        "index_sha256":digest(&bytes(&json!(indices))),"power_rule":"a^(2^e) mod N; unchanged exponent-bit labels",
        "feedback_rotations":fb_rots,
        "after_last_control_use":if measured {"feedback, H, measure, store, reset"}else{"retain until exponent IQFT"},
        "equivalence_scope":"readout substitution at matched power order; no finite-work commutation assumed"}),
    )
}

struct Session {
    product: forshor_product::Session,
    census: accounting::Census,
    receipt_cache: forshor_receipt::memory_dag::InMemoryDagCache,
    fs_cache: Option<forshor_receipt::Fs5DagCache>,
    catalog_overlay: BTreeMap<String, Value>,
    edition: String,
    /// `--hosted-rules`: also apply the rows hosted intake applies and the raw binary does not.
    hosted_rules: bool,
}

fn compute_edition() -> String {
    let src_env = option_env!("D1_SOURCES").unwrap_or("dev-cargo-build");
    digest(
        &[
            PROFILE.as_bytes(),
            src_env.as_bytes(),
            &Sha256::digest(CATALOG),
        ]
        .concat(),
    )
}

fn provenance_json(edition: &str) -> Value {
    json!({
        "boards": modular_boards::RETAINED_BOARDS.len(),
        "edition": edition,
        "repo": FORSHOR_REPO,
        "s5_kernels": 6,
        "version": FORSHOR_VERSION,
        "verus_crates": 34,
    })
}

fn parse_catalog_overlay_bytes(raw: &[u8]) -> std::result::Result<(BTreeMap<String, Value>, String), String> {
    // Pre-scan --catalog JSON bytes for duplicate keys and `$serde_json::private::*`
    // tokens before parsing (while allowing display floats inside `prices`).
    json::precheck_catalog_json(raw).map_err(|e| format!("invalid --catalog JSON: {e}"))?;
    let v: Value = serde_json::from_slice(raw)
        .map_err(|e| format!("invalid --catalog JSON: {e}"))?;
    let mut map = BTreeMap::new();
    match v {
        Value::Array(items) => {
            for item in items {
                let obj = item
                    .as_object()
                    .ok_or_else(|| "catalog array item must be a JSON object".to_string())?;
                let id = obj
                    .get("id")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "catalog array item missing string `id`".to_string())?
                    .to_string();
                if !order_finding_s5::codec_head_id_len_ok(id.len() as u64)
                    || !id.bytes().all(order_finding_s5::codec_is_lower_hex)
                {
                    return Err(format!("invalid 40-hex catalog entry id `{id}`"));
                }
                if head(&id).is_some() {
                    return Err(format!("catalog_shadows_builtin_head: `{id}`"));
                }
                if !obj.get("request").is_some_and(Value::is_object) {
                    return Err(format!("catalog entry `{id}` missing object `request`"));
                }
                if map.insert(id.clone(), item).is_some() {
                    return Err(format!("duplicate catalog entry id `{id}`"));
                }
            }
        }
        Value::Object(obj) => {
            for (id, item) in obj {
                if !order_finding_s5::codec_head_id_len_ok(id.len() as u64)
                    || !id.bytes().all(order_finding_s5::codec_is_lower_hex)
                {
                    return Err(format!("invalid 40-hex catalog entry id `{id}`"));
                }
                if head(&id).is_some() {
                    return Err(format!("catalog_shadows_builtin_head: `{id}`"));
                }
                if !item.get("request").is_some_and(Value::is_object) {
                    return Err(format!("catalog entry `{id}` must be a JSON object with `request`"));
                }
                map.insert(id, item);
            }
        }
        _ => return Err("--catalog JSON must be an array of entries or an id->entry object".to_string()),
    }
    Ok((map, digest(raw)))
}

fn load_catalog_overlay(
    path: &std::path::Path,
) -> std::result::Result<(BTreeMap<String, Value>, String), String> {
    let meta = std::fs::symlink_metadata(path)
        .map_err(|e| format!("cannot stat --catalog {}: {e}", path.display()))?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(format!(
            "--catalog {} must be a regular non-symlink file",
            path.display()
        ));
    }
    if meta.len() > MAX_CATALOG_OVERLAY_BYTES {
        return Err(format!(
            "--catalog {} exceeds {MAX_CATALOG_OVERLAY_BYTES} byte limit",
            path.display()
        ));
    }
    let mut raw = Vec::with_capacity(meta.len() as usize);
    std::fs::File::open(path)
        .map_err(|e| format!("cannot open --catalog {}: {e}", path.display()))?
        .take(MAX_CATALOG_OVERLAY_BYTES + 1)
        .read_to_end(&mut raw)
        .map_err(|e| format!("cannot read --catalog {}: {e}", path.display()))?;
    if raw.len() as u64 > MAX_CATALOG_OVERLAY_BYTES {
        return Err(format!(
            "--catalog {} exceeds {MAX_CATALOG_OVERLAY_BYTES} byte limit",
            path.display()
        ));
    }
    parse_catalog_overlay_bytes(&raw)
}

fn product_options(submitted: &Value) -> Value {
    let mut product = json!({});
    for field in ["submitted_phase_leaf", "submitted_primitive"] {
        if let Some(v) = submitted.get(field) {
            product[field] = v.clone();
        }
    }
    product
}

fn normalized_request_fields_only(mut input: Value) -> Result<Value> {
    let o = input.as_object_mut().ok_or("request_object")?;
    if o.get("adder") == Some(&Value::String("takahashi_dirty".into())) {
        let var = o
            .get("dirty_target_toffoli")
            .or_else(|| o.get("variant"))
            .and_then(Value::as_str);
        if !matches!(var, Some("clean_helper_4t" | "ancilla_free_7t")) {
            return Err("toffoli_variant_required");
        }
    }
    let triple = o.get("mode").and_then(Value::as_str) == Some("PhaseTripleProduct");
    if let Some(bands) = o.get_mut("bands").and_then(Value::as_array_mut) {
        for b in bands {
            if let Some(bo) = b.as_object_mut() {
                let k = bo.get("k").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
                let kx = bo.get("kx").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
                let ky = bo.get("ky").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
                let kz = bo.get("kz").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
                if let Ok((rx, ry, rz)) = forshor_schema::resolve_band_radices(triple, k, kx, ky, kz) {
                    if !forshor_schema::band_is_asymmetric(triple, rx, ry, rz) {
                        bo.insert("k".into(), json!(rx));
                        bo.remove("kx");
                        bo.remove("ky");
                        bo.remove("kz");
                    } else {
                        bo.remove("k");
                        bo.insert("kx".into(), json!(rx));
                        if triple {
                            bo.insert("ky".into(), json!(ry));
                        } else {
                            bo.remove("ky");
                        }
                        bo.insert("kz".into(), json!(rz));
                    }
                }
            }
        }
    }
    o.entry("exact_widths").or_insert(json!(true));
    o.entry("scratch_negation").or_insert(json!(false));
    o.entry("overflow").or_insert(json!("grow"));
    canonical_shave_fields(o);
    if o.get("sliced_add") == Some(&Value::Bool(false)) {
        o.remove("sliced_add");
    }
    Ok(input)
}

fn normalized_request(mut input: Value) -> Result<Value> {
    input = normalized_request_fields_only(input)?;
    forshor_product::normalize_tree_in_value(&mut input);
    Ok(input)
}

/// One spelling per circuit: a walk that shaves every node drops
/// `sliced_add` and `scratch_negation` (`method_rules::canonical_shave_fields`)
/// and a tree that spells the band walk (`method_rules::canonical_shave_tree`).
/// Returns the fields it dropped, in a fixed order.
fn canonical_shave_fields(o: &mut serde_json::Map<String, Value>) -> Vec<&'static str> {
    let all_shave = match o.get("overflow") {
        Some(Value::String(mode)) => mode == "shave",
        Some(Value::Array(modes)) => !modes.is_empty() && modes.iter().all(|m| m == "shave"),
        _ => false,
    };
    let scratch = o.get("scratch_negation") == Some(&Value::Bool(true));
    let sliced = o.get("sliced_add") == Some(&Value::Bool(true));
    let (keep_scratch, keep_sliced) = method_rules::canonical_shave_fields(all_shave, scratch, sliced);
    let mut dropped = Vec::new();
    if sliced && !keep_sliced {
        o.remove("sliced_add");
        dropped.push("sliced_add");
    }
    if scratch && !keep_scratch {
        o.insert("scratch_negation".into(), json!(false));
        dropped.push("scratch_negation");
    }
    if all_shave && o.contains_key("tree") {
        let spells = serde_json::to_vec(&Value::Object(o.clone()))
            .is_ok_and(|raw| forshor_product::tree_spells_band_walk(&raw));
        if !method_rules::canonical_shave_tree(all_shave, spells) {
            o.remove("tree");
            dropped.push("tree");
        }
    }
    dropped
}

/// The fields `normalized_request` drops from a submitted request.
fn canonicalised_fields(raw: Option<&Value>) -> Vec<&'static str> {
    match raw.and_then(Value::as_object) {
        Some(o) => canonical_shave_fields(&mut o.clone()),
        None => Vec::new(),
    }
}

fn row_request(row: &Value) -> Value {
    let mut product = row["request"].clone();
    if row["methods"]["adder"] == "sliced" {
        product["sliced_add"] = json!(true);
    }
    product
}

fn set_identity(row: &Value) -> Result<Value> {
    normalized_request(row_request(row))
}

fn lookup_by_id(overlay: &BTreeMap<String, Value>, id: &str) -> Result<Value> {
    if !order_finding_s5::codec_head_id_len_ok(id.len() as u64)
        || !id.bytes().all(|b| order_finding_s5::codec_is_lower_hex(b))
    {
        return Err("invalid_head_id");
    }
    // Compiled-in catalog entries always take precedence over runtime overlays.
    if let Some(builtin) = head(id) {
        return Ok(builtin);
    }
    if let Some(row) = overlay.get(id) {
        return Ok(row.clone());
    }
    if let Some(global) = DYNAMIC_CATALOG.get() {
        if let Some(row) = global.get(id) {
            return Ok(row.clone());
        }
    }
    Err("unknown_head")
}

fn by_id(id: &str) -> Result<Value> {
    if !order_finding_s5::codec_head_id_len_ok(id.len() as u64)
        || !id.bytes().all(|b| order_finding_s5::codec_is_lower_hex(b))
    {
        return Err("invalid_head_id");
    }
    // Compiled-in catalog entries always take precedence over runtime overlays.
    if let Some(builtin) = head(id) {
        return Ok(builtin);
    }
    if let Some(global) = DYNAMIC_CATALOG.get() {
        if let Some(row) = global.get(id) {
            return Ok(row.clone());
        }
    }
    Err("unknown_head")
}

fn bound_parent(parent: &Value, request: &Value, choices: &Value) -> Result<()> {
    let mut pp = set_identity(parent)?;
    // The adder circuit is a pricing choice of this evaluation (like delta),
    // not part of the parent's policy: bind the policy without it.
    let mut request = request.clone();
    forshor_product::normalize_tree_in_value(&mut request);
    for r in [&mut pp, &mut request] {
        if let Some(o) = r.as_object_mut() {
            o.remove("adder");
        }
    }
    let request = &request;
    let inherited = product_options(&parent["submitted"]);
    let selected = product_options(choices);
    if !method_rules::parent_ok(
        parent["prices"].get("pp").is_some(),
        pp["mode"] == "PhaseProduct",
        &bytes(request),
        &bytes(&pp),
        &bytes(&selected),
        &bytes(&inherited),
    ) {
        return Err("pp_input_policy");
    }
    Ok(())
}

const PRODUCT_REQUEST_KEYS: &[&str] = &[
    "mode",
    "bands",
    "tree",
    "forest",
    "trees",
    "exact_widths",
    "scratch_negation",
    "sliced_add",
    "adder",
    "overflow",
    "slice_policy",
    "phase_product",
    "child",
    "controlled",
    "control",
    "masked",
    "widths",
    "operand_widths",
    "tap_merge",
    "u4_merge",
    "cnot_taps",
    "cnot_mode",
    "external_borrow",
    "kick_form",
];

fn parse_opt_grade(v: Option<&Value>) -> Result<Option<forshor_schema::AssuranceGrade>> {
    match v {
        None => Ok(None),
        Some(val) => match val.as_str() {
            Some("S0") => Ok(Some(forshor_schema::AssuranceGrade::S0)),
            Some("S1") => Ok(Some(forshor_schema::AssuranceGrade::S1)),
            Some("S2") => Ok(Some(forshor_schema::AssuranceGrade::S2)),
            Some("S3") => Ok(Some(forshor_schema::AssuranceGrade::S3)),
            Some("S4") => Ok(Some(forshor_schema::AssuranceGrade::S4)),
            Some("S5") => Ok(Some(forshor_schema::AssuranceGrade::S5)),
            _ => Err("invalid_claimed_assurance"),
        },
    }
}

fn check_grade_ceiling(
    claimed: Option<forshor_schema::AssuranceGrade>,
    max_grade: forshor_schema::AssuranceGrade,
    basis: &str,
) -> std::result::Result<(forshor_schema::AssuranceGrade, forshor_schema::AssuranceGrade), Value> {
    let eff_max = if matches!(basis, "MODEL" | "EMPIRICAL")
        && max_grade.rank() > forshor_schema::AssuranceGrade::S2.rank()
    {
        forshor_schema::AssuranceGrade::S2
    } else {
        max_grade
    };
    match claimed {
        Some(c) if c.rank() > eff_max.rank() => Err(subroutine_cli::refusal_json(
            "assurance",
            "E:assurance-promotion",
            format!(
                "claimed assurance {} exceeds honest ceiling {} (cost_basis={})",
                c.as_str(),
                eff_max.as_str(),
                basis
            ),
        )),
        Some(c) => Ok((c, eff_max)),
        None => Ok((eff_max, eff_max)),
    }
}

fn parse_u64_field(v: &Value) -> Option<u64> {
    v.as_u64()
        .or_else(|| v.as_str().and_then(|s| s.parse::<u64>().ok()))
}

fn qft_band_cost(width: u64, k: u64) -> (u64, u64) {
    let pairs = k.saturating_mul(2 * width - k - 1) / 2;
    let t = if k >= 2 { width.saturating_sub(2) } else { 0 };
    let r = if k >= 1 {
        pairs.saturating_sub(width.saturating_sub(1)).saturating_sub(t)
    } else {
        0
    };
    (4u64.saturating_mul(pairs).saturating_add(t), r)
}

/// arithmeticCT as one circuit: the Cooley-Tukey recursion whose twiddle at
/// each split n -> (l, r) is a phase product of the high min(t, .) bits plus
/// sign of each half (#397 hybrid_census._twiddles), every twiddle the
/// default product leaf. Returns (base_T, rotations, workspace), workspace =
/// the two split bits plus the widest twiddle leaf's own ancillas.
fn arithmetic_ct_cost(width: u64, t: u64) -> Result<(u64, u64, u64)> {
    use native_param::product::{product_need, Summary};
    let mut nodes = BTreeMap::from([(width, 1u64)]);
    let (mut base, mut rot, mut ws) = (0u64, 0u64, 0u64);
    while let Some((n, copies)) = nodes.pop_last() {
        if n < 2 {
            continue;
        }
        let (l, r) = (n / 2, n - n / 2);
        for size in [l, r] {
            *nodes.entry(size).or_default() += copies;
        }
        let (x, z) = (t.min(l) + 1, t.min(r) + 1);
        let leaf = Summary::leaf(x, z);
        base = leaf
            .cost
            .base
            .checked_mul(copies)
            .and_then(|v| v.checked_add(base))
            .ok_or("ct_range")?;
        rot = leaf
            .cost
            .rotations
            .checked_mul(copies)
            .and_then(|v| v.checked_add(rot))
            .ok_or("ct_range")?;
        ws = ws.max(2 + product_need(x, z));
    }
    Ok((base, rot, ws))
}

fn qft_ct_cost_and_tail(
    width: u64,
    p: u64,
) -> (u64, u64, num_bigint::BigUint, num_bigint::BigUint) {
    use num_bigint::BigUint;
    use num_traits::{One, Zero};
    let mut nodes = std::collections::BTreeMap::from([(width, 1u64)]);
    let (mut base, mut rots) = (0u64, 0u64);
    let mut tail_num = BigUint::zero();
    let max_w = width as usize;
    while let Some((n, copies)) = nodes.pop_last() {
        if n < 2 {
            continue;
        }
        let left = n / 2;
        let right = n - left;
        *nodes.entry(left).or_default() += copies;
        *nodes.entry(right).or_default() += copies;
        let u = left.min(p);
        let v = right.min(p);
        let pairs = u.saturating_mul(v);
        let second = u64::from(u >= 2) + u64::from(v >= 2);
        base = base.saturating_add(copies.saturating_mul(4 * pairs + second));
        rots = rots.saturating_add(
            copies.saturating_mul(pairs.saturating_sub(1).saturating_sub(second)),
        );
        let ones = |bits: usize| (BigUint::one() << bits) - 1u32;
        let omitted = ones(left as usize) * ones(right as usize)
            - ((ones(u as usize) * ones(v as usize)) << ((n - u - v) as usize));
        tail_num += (omitted << (max_w - n as usize)) * copies;
    }
    let tail_den = BigUint::from(7u32) << max_w;
    (base, rots, tail_num * 44u32, tail_den)
}

/// The exact omitted AQFT band tail
/// `44 * calls * ((dropped - 1) * 2^dropped + 1) / (7 * 2^w)`, unreduced, as
/// `(numerator, denominator)`. One branch for every width.
fn aqft_tail_exact(
    calls: &num_bigint::BigUint,
    dropped: u64,
    w: u64,
) -> (num_bigint::BigUint, num_bigint::BigUint) {
    use num_bigint::BigUint;
    let num = (((BigUint::from(dropped - 1) << dropped) + 1u32) * 44u32) * calls;
    let den = BigUint::from(7u32) << (w as usize);
    (num, den)
}

fn gcd_big_cli(mut a: num_bigint::BigUint, mut b: num_bigint::BigUint) -> num_bigint::BigUint {
    use num_traits::Zero;
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

fn add_frac_acc(
    acc_n: &mut num_bigint::BigUint,
    acc_d: &mut num_bigint::BigUint,
    n: &num_bigint::BigUint,
    d: &num_bigint::BigUint,
) {
    use num_traits::{One, Zero};
    if n.is_zero() {
        return;
    }
    let num = &*acc_n * d + n * &*acc_d;
    let den = &*acc_d * d;
    if num.is_zero() {
        *acc_n = num_bigint::BigUint::zero();
        *acc_d = num_bigint::BigUint::one();
    } else {
        let g = gcd_big_cli(num.clone(), den.clone());
        *acc_n = num / &g;
        *acc_d = den / g;
    }
}

/// Standalone QFT / AQFT / Cooley-Tukey / Catalytic Fourier board.
fn evaluate_qft_board(data: &Value) -> Result<Value> {
    use forshor_schema::BigRat;
    use num_bigint::BigUint;
    use num_traits::{One, Zero};
    let msg = object(
        data,
        &[
            "board",
            "width",
            "widths",
            "rounds",
            "driver",
            "choice",
            "m",
            "t",
            "cutoff",
            "aqft_cut",
            "backend",
            "target",
            "readout",
            "control_wires",
            "synthesis",
            "delta",
            "max_error",
            "calls",
            "provider",
            "claimed_assurance",
        ],
    )?;
    if tag(msg, "board", "")? != "qft" {
        return Err("board");
    }
    let has_w = msg.contains_key("width");
    let has_r = msg.contains_key("rounds");
    let has_ws = msg.contains_key("widths");
    if usize::from(has_w) + usize::from(has_r) + usize::from(has_ws) != 1 {
        return Err("qft_width_required");
    }
    let widths: Vec<u64> = if has_ws {
        let arr = msg["widths"].as_array().ok_or("qft_widths_array")?;
        if arr.is_empty() || arr.len() > 64 {
            return Err("qft_widths_range");
        }
        let mut out = Vec::with_capacity(arr.len());
        for item in arr {
            let w = json::strict_u64_value(item)?;
            if !(2..=1_048_576).contains(&w) {
                return Err("qft_width_range");
            }
            out.push(w);
        }
        out
    } else {
        let key = if has_w { "width" } else { "rounds" };
        let w = json::opt_u64(msg, key)?.ok_or("qft_width_required")?;
        if !(2..=1_048_576).contains(&w) {
            return Err("qft_width_range");
        }
        vec![w]
    };

    let readout = tag(msg, "readout", "coherent")?;
    if !matches!(readout, "coherent" | "semiclassical") {
        return Err("readout_route");
    }
    let measured = readout == "semiclassical";
    let control_wires = json::opt_u64(msg, "control_wires")?.unwrap_or(1);
    if control_wires == 0 || control_wires > 64 {
        return Err("control_wires_range");
    }
    // Strictly validate optional `target`, `backend`, and `max_error` fail-closed.
    let target_opt = json::opt_str(msg, "target")?;
    if let Some(t) = target_opt {
        if !matches!(t, "exact" | "approximate") {
            return Err("invalid_qft_target");
        }
    }
    let backend_opt = json::opt_str(msg, "backend")?;
    if let Some(b) = backend_opt {
        if !matches!(b, "ross_selinger" | "catalytic") {
            return Err("invalid_qft_backend");
        }
    }
    let max_error_opt = match msg.get("max_error") {
        None => None,
        Some(v) => Some(accounting::DeltaSpec::parse_opt(Some(v)).map_err(|_| "invalid_max_error")?),
    };

    let explicit_driver = match (msg.get("driver"), msg.get("choice")) {
        (Some(_), Some(_)) => return Err("conflicting_driver_selector"),
        (Some(v), None) | (None, Some(v)) => Some(v.as_str().ok_or("string_required")?),
        (None, None) => None,
    };
    let driver = match (explicit_driver, backend_opt) {
        (Some(d), Some("catalytic")) if d != "catalytic" => return Err("conflicting_driver_selector"),
        (Some(d), _) => d,
        (None, Some("catalytic")) => "catalytic",
        (None, _) => "exact",
    };
    if !matches!(
        driver,
        "exact" | "classic" | "directCT" | "arithmeticCT" | "catalytic"
    ) {
        return Err("driver_choice");
    }
    if measured
        && (driver != "exact"
            || msg.contains_key("m")
            || msg.contains_key("t")
            || msg.contains_key("cutoff")
            || msg.contains_key("aqft_cut")
            || max_error_opt.is_some()
            || target_opt == Some("approximate")
            || backend_opt == Some("catalytic"))
    {
        return Err("semiclassical_disallows_aqft_params");
    }
    if !measured {
        match driver {
            "exact" => {
                if msg.contains_key("m") || msg.contains_key("t") {
                    return Err("driver_parameter");
                }
            }
            "classic" | "catalytic" => {
                if msg.contains_key("t") {
                    return Err("driver_parameter");
                }
            }
            "directCT" | "arithmeticCT" => {
                if msg.contains_key("m")
                    || msg.contains_key("cutoff")
                    || msg.contains_key("aqft_cut")
                {
                    return Err("driver_parameter");
                }
            }
            _ => {}
        }
    }

    let synth = tag(msg, "synthesis", "ross_selinger")?;
    if !matches!(
        synth,
        "ross_selinger" | "fallback" | "mixed_fallback" | "direct"
    ) {
        return Err("synthesis_method");
    }
    let delta = accounting::DeltaSpec::parse_opt(msg.get("delta"))?;
    let calls = json::opt_u64(msg, "calls")?.unwrap_or(1);
    if calls == 0 || calls > 1_000_000 {
        return Err("calls_range");
    }
    let claimed = parse_opt_grade(msg.get("claimed_assurance"))?;
    let provider_opt = json::opt_str(msg, "provider")?;

    let mut total_base = BigUint::zero();
    let mut total_rots = BigUint::zero();
    let mut max_workspace = 0u64;
    let mut max_catalyst = 0u64;
    let mut tail_num_acc = BigUint::zero();
    let mut tail_den_acc = BigUint::one();
    let mut tail_upper_num = BigUint::zero();
    let mut tail_upper_den = BigUint::one();
    let mut truncated = false;

    for &w in &widths {
        if measured {
            let exact_sites = w.saturating_sub(1).min(2);
            let fb_rots = w.saturating_sub(3);
            total_base += BigUint::from(exact_sites) * calls;
            total_rots += BigUint::from(fb_rots) * calls;
            continue;
        }
        match driver {
            "exact" => {
                let cut_opt = match (json::opt_u64(msg, "cutoff")?, json::opt_u64(msg, "aqft_cut")?) {
                    (Some(_), Some(_)) => return Err("conflicting_cutoff"),
                    (Some(c), None) | (None, Some(c)) => {
                        if c == 0 || c > w {
                            return Err("classic_depth_exceeds_width");
                        }
                        Some(c)
                    }
                    (None, None) => None,
                };
                if target_opt == Some("approximate") && cut_opt.is_none() {
                    return Err("driver_parameter");
                }
                let depth = cut_opt.unwrap_or(w);
                if depth < w {
                    truncated = true;
                    let dropped = w - depth;
                    let (num, den) = aqft_tail_exact(&BigUint::from(calls), dropped, w);
                    add_frac_acc(&mut tail_num_acc, &mut tail_den_acc, &num, &den);
                    add_frac_acc(&mut tail_upper_num, &mut tail_upper_den, &num, &den);
                }
                let (b, r) = qft_band_cost(w, depth.saturating_sub(1));
                total_base += BigUint::from(b) * calls;
                total_rots += BigUint::from(r) * calls;
                max_workspace = max_workspace.max(1);
            }
            "classic" => {
                let m_depth = match (
                    json::opt_u64(msg, "m")?,
                    json::opt_u64(msg, "cutoff")?,
                    json::opt_u64(msg, "aqft_cut")?,
                ) {
                    (Some(a), None, None) | (None, Some(a), None) | (None, None, Some(a)) => a,
                    (None, None, None) => return Err("driver_parameter"),
                    _ => return Err("conflicting_cutoff"),
                };
                if m_depth == 0 || m_depth > w {
                    return Err("classic_depth_exceeds_width");
                }
                if m_depth < w {
                    truncated = true;
                    let dropped = w - m_depth;
                    let (num, den) = aqft_tail_exact(&BigUint::from(calls), dropped, w);
                    add_frac_acc(&mut tail_num_acc, &mut tail_den_acc, &num, &den);
                    add_frac_acc(&mut tail_upper_num, &mut tail_upper_den, &num, &den);
                }
                let (b, r) = qft_band_cost(w, m_depth.saturating_sub(1));
                total_base += BigUint::from(b) * calls;
                total_rots += BigUint::from(r) * calls;
                max_workspace = max_workspace.max(1);
            }
            "directCT" | "arithmeticCT" => {
                let t_param = json::opt_u64(msg, "t")?.ok_or("driver_parameter")?;
                if t_param == 0 || t_param > w {
                    return Err("driver_parameter");
                }
                let (b, r, tn, td) = qft_ct_cost_and_tail(w, t_param);
                if t_param < w.div_ceil(2) {
                    truncated = true;
                    let scaled_tn = tn * calls;
                    add_frac_acc(&mut tail_num_acc, &mut tail_den_acc, &scaled_tn, &td);
                    add_frac_acc(&mut tail_upper_num, &mut tail_upper_den, &scaled_tn, &td);
                }
                let (b, r, ws) = if driver == "arithmeticCT" {
                    arithmetic_ct_cost(w, t_param)?
                } else {
                    (b, r, 1)
                };
                total_base += BigUint::from(b) * calls;
                total_rots += BigUint::from(r) * calls;
                max_workspace = max_workspace.max(ws);
            }
            "catalytic" => {
                let m_depth = match (
                    json::opt_u64(msg, "m")?,
                    json::opt_u64(msg, "cutoff")?,
                    json::opt_u64(msg, "aqft_cut")?,
                ) {
                    (Some(a), None, None) | (None, Some(a), None) | (None, None, Some(a)) => a,
                    (None, None, None) => w.min(64),
                    _ => return Err("conflicting_cutoff"),
                };
                if m_depth < 2 || m_depth > w {
                    return Err("classic_depth_exceeds_width");
                }
                let k = m_depth - 1;
                let b = 4u64.saturating_mul(k.saturating_mul(2 * w - k - 1));
                if m_depth < w {
                    truncated = true;
                    let dropped = w - m_depth;
                    let (num, den) = aqft_tail_exact(&BigUint::from(calls), dropped, w);
                    add_frac_acc(&mut tail_num_acc, &mut tail_den_acc, &num, &den);
                    add_frac_acc(&mut tail_upper_num, &mut tail_upper_den, &num, &den);
                }
                total_base += BigUint::from(b) * calls;
                max_catalyst = max_catalyst.max(m_depth);
                max_workspace = max_workspace.max(2 * k);
            }
            _ => return Err("driver_choice"),
        }
    }

    // A catalytic driver consumes a prepared W-bit phase gradient: charge its
    // preparation once, as compose's `fourier_prep` does (one T and W-3
    // rotations; the low bits are Clifford+T).
    if max_catalyst > 0 {
        total_base += 1u32;
        total_rots += max_catalyst.saturating_sub(3);
    }
    if target_opt == Some("exact") && truncated {
        return Err("qft_target_conflict");
    }
    // max_error is enforced against the exact tail at every width.
    if let Some(ref me) = max_error_opt {
        if &tail_upper_num * &me.den > &me.num * &tail_upper_den {
            return Err("transform_ceiling");
        }
    }
    let tail_err_str = if tail_num_acc.is_zero() {
        "0".to_string()
    } else {
        format!("{tail_num_acc}/{tail_den_acc}")
    };

    let synth_ancilla = u64::from(matches!(synth, "fallback" | "mixed_fallback") && !total_rots.is_zero());
    let reg_wires: u64 = if measured {
        control_wires
    } else {
        widths.iter().copied().sum()
    };
    let live_q = reg_wires
        .checked_add(max_workspace)
        .and_then(|v| v.checked_add(max_catalyst))
        .and_then(|v| v.checked_add(synth_ancilla))
        .ok_or("workspace_range")?;

    let (half_n, half_d) = delta.half_delta();
    let (rate_f, total_t_f, rate_num, rate_den, t_num, t_den, cost_basis, raw_max) =
        if total_rots.is_zero() {
            let b_str = total_base.to_string();
            let b_f = b_str.parse::<f64>().unwrap_or(0.0);
            let basis = if truncated { "BOUND" } else { "EXACT" };
            (
                0.0,
                b_f,
                "0".to_string(),
                "1".to_string(),
                b_str,
                "1".to_string(),
                basis,
                forshor_schema::AssuranceGrade::S5,
            )
        } else if synth == "ross_selinger" {
            let (per_rot, tot) =
                accounting::DeltaSpec::rs_price_with_pool(&total_base, &total_rots, &half_n, &half_d)?;
            let r_f = per_rot.to_decimal_string(12).parse::<f64>().unwrap_or(0.0);
            let t_f = tot.to_decimal_string(12).parse::<f64>().unwrap_or(0.0);
            (
                r_f,
                t_f,
                per_rot.num.to_string(),
                per_rot.den.to_string(),
                tot.num.to_string(),
                tot.den.to_string(),
                "FIT",
                forshor_schema::AssuranceGrade::S5,
            )
        } else {
            let eps_den = &half_d * &total_rots;
            let eps_down = transforms::lower(&half_n, &eps_den)?;
            let rate = native_synthesis::preparation_rate(half_n.clone(), eps_den, eps_down, synth)
                .map_err(|e| {
                    if e == native_synthesis::DIRECT_BELOW_FLOOR {
                        "direct_below_floor"
                    } else {
                        "synthesis_method"
                    }
                })?;
            // Emit exact reduced integer rationals (zero decimal points in rate_num / T_num).
            let rate_rat = accounting::f64_to_exact_bigrat(rate).ok_or("synthesis_method")?;
            let base_rat = BigRat::from_biguints(total_base.clone(), BigUint::one())
                .map_err(|_| "synthesis_method")?;
            let rots_rat = BigRat::from_biguints(total_rots.clone(), BigUint::one())
                .map_err(|_| "synthesis_method")?;
            let tot_rat = base_rat.add(&rate_rat.mul(&rots_rat));
            let tot_f = tot_rat.to_decimal_string(12).parse::<f64>().unwrap_or(0.0);
            let (basis, max_g) = if synth == "direct" {
                ("BOUND", forshor_schema::AssuranceGrade::S4)
            } else {
                ("MODEL", forshor_schema::AssuranceGrade::S2)
            };
            (
                rate,
                tot_f,
                rate_rat.num.to_string(),
                rate_rat.den.to_string(),
                tot_rat.num.to_string(),
                tot_rat.den.to_string(),
                basis,
                max_g,
            )
        };

    let (eff_grade, max_grade) = match check_grade_ceiling(claimed, raw_max, cost_basis) {
        Ok(pair) => pair,
        Err(refusal) => return Ok(refusal),
    };

    let readout_report = if let Some(rp) = provider_opt.filter(|s| *s != "default") {
        let cut_opt = json::opt_u64(msg, "aqft_cut")?.or(json::opt_u64(msg, "cutoff")?);
        let eps_den = (&half_d * &total_rots.clone().max(BigUint::one())).to_string();
        match modular_boards::evaluate_host_qft_readout(
            rp,
            widths.clone(),
            measured,
            cut_opt,
            half_n.to_string(),
            eps_den,
            eff_grade,
        ) {
            Ok(v) => v,
            Err(r) => return Ok(subroutine_cli::refusal_json("qft", &r.code, r.reason)),
        }
    } else {
        Value::Null
    };

    // The receipt records `rotation_price` for every direct rotation finer than 2^-56 (both LIVE_TABLE and BOUND),
    // and for every rotation below the live table or the measured panel (marked BOUND and unranked, class `wait`).
    // Rows inside the <= 56-bit table or the panel carry no such record (byte-identical replies).
    let (rot_price_info, eps_den_for_rot) =
        if matches!(synth, "direct" | "fallback" | "mixed_fallback") && !total_rots.is_zero() {
            let eps_den = &half_d * &total_rots;
            let priced = match synth {
                "direct" => native_synthesis::direct_rotation_price(
                    &half_n,
                    &eps_den,
                    native_synthesis::RotationBasis::V111Live,
                ),
                "fallback" => native_synthesis::sampled_rotation_price(
                    forshor_schema::rotation_pricing::RotationMode::Fallback,
                    &half_n,
                    &eps_den,
                ),
                _ => native_synthesis::sampled_rotation_price(
                    forshor_schema::rotation_pricing::RotationMode::Mixed,
                    &half_n,
                    &eps_den,
                ),
            };
            let info = match priced {
                Ok(p) if !p.rankable => Some((Some(p), true)),
                Ok(p) if synth == "direct" && native_synthesis::is_finer_than_56_bits(&half_n, &eps_den) => {
                    Some((Some(p), false))
                }
                // Past the 1e-60 floor a fallback or mixed site is still below the panel: unranked, no direct bound to name.
                Err(native_synthesis::DirectRefusal::BelowFloor) if synth != "direct" => Some((None, true)),
                _ => None,
            };
            (info, eps_den)
        } else {
            (None, BigUint::one())
        };
    let mut reply = json!({
        "ok": true,
        "board": "qft",
        "stage": "qft",
        "state": "qft_priced",
        "binding": data,
        "binding_sha256": digest(&bytes(data)),
        "widths": widths,
        "driver": driver,
        "readout": readout,
        "synthesis": synth,
        "calls": calls,
        "delta": delta.label,
        "rotation_pool": delta.half_delta_str(),
        "Q": live_q,
        "live_q": live_q,
        "disjoint_q": live_q,
        "workspace_q": max_workspace,
        "catalyst_q": max_catalyst,
        "synthesis_ancilla": synth_ancilla,
        "base_T": total_base.to_string(),
        "rotations": total_rots.to_string(),
        "rate": rate_f,
        "rate_num": rate_num,
        "rate_den": rate_den,
        "T": total_t_f,
        "T_num": t_num,
        "T_den": t_den,
        "truncated": truncated,
        "tail_error_bound": tail_err_str,
        "readout_provider_report": readout_report,
        "cost_basis": cost_basis,
        "assurance_grade": eff_grade.as_str(),
        "max_assurance": max_grade.as_str(),
        "used_fallback": matches!(synth, "fallback" | "mixed_fallback") && !total_rots.is_zero(),
        "c_post": "UNPRICED",
        "qualified": false,
        "hosted_verdict": false,
    });
    if let Some((price, unranked_wait)) = rot_price_info {
        let sampled_sha = digest(forshor_schema::rotation_pricing::SAMPLED_MEAN_TABLE_JSON.as_bytes());
        reply["rotation_price"] = match price {
            Some(price) => native_synthesis::rotation_price_receipt_json(
                &price,
                &half_n,
                &eps_den_for_rot,
                &sampled_sha,
            ),
            None => {
                let eps = forshor_schema::Rational::new(half_n.clone(), eps_den_for_rot.clone())
                    .map(|r| r.to_string())
                    .unwrap_or_else(|_| format!("{half_n}/{eps_den_for_rot}"));
                json!({
                    "basis": "BOUND",
                    "t_per_rotation": Value::Null,
                    "k": Value::Null,
                    "eps": eps,
                })
            }
        };
        if unranked_wait {
            reply["rankable"] = json!(false);
            reply["ranking"] = json!({
                "class": forshor_schema::rotation_pricing::BELOW_PANEL_WAIT_CLASS,
                "message": forshor_schema::rotation_pricing::BELOW_PANEL_WAIT_MESSAGE,
            });
        }
    }
    Ok(reply)
}

/// Standalone comparator pricing board (`scratch` vs `hrs` / `HRS-PP-hybrid`).
fn evaluate_comparator_board(
    data: &Value,
    validator: &mut forshor_product::Session,
) -> Result<Value> {
    use num_bigint::BigUint;
    use num_traits::Zero;
    let msg = object(
        data,
        &[
            "board",
            "kind",
            "comparator",
            "n",
            "width",
            "work",
            "rounds",
            "step3",
            "cuts",
            "kernel",
            "request",
            "synthesis",
            "delta",
            "readout",
            "claimed_assurance",
        ],
    )?;
    if tag(msg, "board", "")? != "comparator" {
        return Err("board");
    }
    let kind_raw = match (msg.get("kind"), msg.get("comparator")) {
        (Some(_), Some(_)) => return Err("conflicting_comparator"),
        (Some(v), None) | (None, Some(v)) => v.as_str().ok_or("string_required")?,
        (None, None) => "scratch",
    };
    let is_hrs = match kind_raw {
        "scratch" => false,
        "hrs" | "HRS" | "HRS-PP-hybrid" => true,
        _ => return Err("unknown_comparator"),
    };
    if !is_hrs && (msg.contains_key("step3") || msg.contains_key("cuts")) {
        return Err("hrs_required");
    }
    let n = match (json::opt_u64(msg, "n")?, json::opt_u64(msg, "width")?) {
        (Some(_), Some(_)) => return Err("conflicting_width"),
        (Some(v), None) | (None, Some(v)) => v,
        (None, None) => return Err("comparator_width_required"),
    };
    let work = json::opt_u64(msg, "work")?.unwrap_or(n + 1);
    let rounds = json::opt_u64(msg, "rounds")?.unwrap_or(1);
    if n < 2 || work <= n || rounds == 0 || rounds > (1 << 20) || n + work + 4 > (1 << 20) {
        return Err("comparator_width_range");
    }
    let readout = tag(msg, "readout", "semiclassical")?;
    if !matches!(readout, "coherent" | "semiclassical") {
        return Err("readout_route");
    }
    let tail = if readout == "semiclassical" {
        native_assembly::Tail::Feedback
    } else {
        native_assembly::Tail::Split
    };
    let synth = tag(msg, "synthesis", "ross_selinger")?;
    if !matches!(
        synth,
        "ross_selinger" | "fallback" | "mixed_fallback" | "direct"
    ) {
        return Err("synthesis_method");
    }
    let delta = accounting::DeltaSpec::parse_opt(msg.get("delta"))?;
    let claimed = parse_opt_grade(msg.get("claimed_assurance"))?;

    let mut is_shave = false;
    let kernel_val = if let Some(req_v) = msg.get("request") {
        if msg.contains_key("kernel") {
            return Err("conflicting_kernel");
        }
        let req = normalized_request(req_v.clone())?;
        if req["mode"] != "PhaseProduct" {
            return Err("board_product_mismatch");
        }
        is_shave = req["overflow"] == "shave";
        let checked = validator.check(&bytes(&req));
        if checked["ok"] != true {
            return Ok(json!({
                "ok": false,
                "board": "comparator",
                "stage": "product",
                "state": checked["state"],
                "reason": checked["reason"],
            }));
        }
        req
    } else {
        match tag(msg, "kernel", "leaf")? {
            "leaf" | "ordinary" => json!("leaf"),
            "signed" => json!({"terminal": true, "leaf_method": "signed"}),
            _ => return Err("unknown_kernel"),
        }
    };

    let mut roles = json!({
        "step1": kernel_val,
        "step5": kernel_val,
        "step2": kernel_val,
        "step4": kernel_val,
        "data": kernel_val,
        "work": kernel_val,
        "scratch": kernel_val,
    });
    if readout == "coherent" {
        roles["exponent"] = kernel_val.clone();
    }

    let ledger = if is_hrs {
        let mut hrs_choices = json!({"kind": "hrs"});
        if let Some(s3) = msg.get("step3") {
            hrs_choices["step3"] = s3.clone();
        }
        if let Some(cuts) = msg.get("cuts") {
            hrs_choices["cuts"] = cuts.clone();
        }
        native_compare12::validate(&hrs_choices).map_err(|_| "invalid_hrs_choices")?;
        native_compare12::assemble(&roles, &hrs_choices, n, work, rounds, tail)
            .map_err(|_| "hrs_geometry_or_limit")?
    } else {
        native_assembly::assemble(&roles, n, work, rounds, tail)
            .map_err(|_| "assembly_geometry_or_count_limit")?
    };

    let parts = ledger["parts"].as_array().ok_or("missing_parts")?;
    let in_comp = |p: &Value| matches!(p["role"].as_str().unwrap_or(""), "scratch" | "step4" | "own");
    let comp_parts: Vec<Value> = parts.iter().filter(|p| in_comp(p)).cloned().collect();
    // The run's and the comparator's own base T and rotations are one design
    // pass each; a figure past the pass's limits keeps the ledger sums.
    let all_parts: Vec<&Value> = parts.iter().collect();
    let comp_refs: Vec<&Value> = comp_parts.iter().collect();
    let (comp_base, comp_rots, total_base, total_rots) = match (
        design::price_full::part_totals(&comp_refs),
        design::price_full::part_totals(&all_parts),
    ) {
        (Ok((cb, cr)), Ok((tb, tr))) => (cb, cr, tb, tr),
        (Err(e), _) | (_, Err(e)) if !design::price_full::ledger_may_answer(&e) => {
            return Err(design::price_full::price_refusal(&e));
        }
        _ => legacy_part_sums(parts),
    };
    let (half_n, half_d) = delta.half_delta();
    // Deduct exact HRS omission ceiling (`error_ppb_ceil / 10^9`) from `delta / 2`,
    // refusing fail-closed if cuts exhaust the rotation error pool!
    let omission_ppb = ledger["evidence"]["error_ppb_ceil"].as_u64().unwrap_or(0);
    let (avail_n, avail_d) = if omission_ppb > 0 {
        let billion = BigUint::from(1_000_000_000u64);
        let lhs = &half_n * &billion;
        let rhs = BigUint::from(omission_ppb) * &half_d;
        if lhs <= rhs {
            return Err("transform_pool_exhausted");
        }
        let num = lhs - rhs;
        let den = &half_d * &billion;
        let g = gcd_big_cli(num.clone(), den.clone());
        (num / &g, den / g)
    } else {
        (half_n, half_d)
    };
    let (rate_f, comp_t_f, total_t_f, cost_basis, raw_max) = if total_rots.is_zero() {
        let cf = comp_base.to_string().parse::<f64>().unwrap_or(0.0);
        let tf = total_base.to_string().parse::<f64>().unwrap_or(0.0);
        (
            0.0,
            cf,
            tf,
            if is_shave { "MODEL" } else { "EXACT" },
            if is_shave {
                forshor_schema::AssuranceGrade::S2
            } else {
                forshor_schema::AssuranceGrade::S5
            },
        )
    } else if synth == "ross_selinger" {
        use forshor_schema::BigRat;
        use num_traits::One;
        // Price all round rotations at the shared tolerance `avail / total_rots` and
        // handle `comp_rots == 0` honestly with ZERO fake `.max(1)` rotation charge!
        let (per_rot, full_tot) =
            accounting::DeltaSpec::rs_price_with_pool(&total_base, &total_rots, &avail_n, &avail_d)?;
        let comp_base_rat = BigRat::from_biguints(comp_base.clone(), BigUint::one())
            .map_err(|_| "invalid_delta")?;
        let comp_tot = if comp_rots.is_zero() {
            comp_base_rat
        } else {
            let comp_rots_rat = BigRat::from_biguints(comp_rots.clone(), BigUint::one())
                .map_err(|_| "invalid_delta")?;
            comp_base_rat.add(&per_rot.mul(&comp_rots_rat))
        };
        let rf = per_rot.to_decimal_string(12).parse::<f64>().unwrap_or(0.0);
        let cf = comp_tot.to_decimal_string(12).parse::<f64>().unwrap_or(0.0);
        let tf = full_tot.to_decimal_string(12).parse::<f64>().unwrap_or(0.0);
        (
            rf,
            cf,
            tf,
            if is_shave { "MODEL" } else { "FIT" },
            if is_shave {
                forshor_schema::AssuranceGrade::S2
            } else {
                forshor_schema::AssuranceGrade::S5
            },
        )
    } else {
        let eps_den = &avail_d * &total_rots;
        let eps_down = transforms::lower(&avail_n, &eps_den)?;
        let rate = native_synthesis::preparation_rate(
            avail_n.clone(),
            eps_den.clone(),
            eps_down,
            synth,
        )
        .map_err(|e| {
            if e == native_synthesis::DIRECT_BELOW_FLOOR {
                "direct_below_floor"
            } else {
                "synthesis_method"
            }
        })?;
        let cf = comp_base.to_string().parse::<f64>().unwrap_or(0.0)
            + comp_rots.to_string().parse::<f64>().unwrap_or(0.0) * rate;
        let tf = total_base.to_string().parse::<f64>().unwrap_or(0.0)
            + total_rots.to_string().parse::<f64>().unwrap_or(0.0) * rate;
        let (b, mg) = if synth == "direct" && !is_shave {
            ("BOUND", forshor_schema::AssuranceGrade::S4)
        } else {
            ("MODEL", forshor_schema::AssuranceGrade::S2)
        };
        (rate, cf, tf, b, mg)
    };

    let (eff_grade, max_grade) = match check_grade_ceiling(claimed, raw_max, cost_basis) {
        Ok(pair) => pair,
        Err(refusal) => return Ok(refusal),
    };
    let synth_anc = u64::from(matches!(synth, "fallback" | "mixed_fallback") && !total_rots.is_zero());
    let live_q = ledger["Q_live"].as_u64().unwrap_or(0) + synth_anc;
    let disj_q = ledger["Q_disjoint"].as_u64().unwrap_or(live_q) + synth_anc;

    let mut reply = json!({
        "ok": true,
        "board": "comparator",
        "stage": "comparator",
        "state": "comparator_priced",
        "binding": data,
        "binding_sha256": digest(&bytes(data)),
        "comparator": if is_hrs { "hrs" } else { "scratch" },
        "n": n,
        "work": work,
        "rounds": rounds,
        "readout": readout,
        "synthesis": synth,
        "delta": delta.label,
        "rotation_pool": delta.half_delta_str(),
        "Q_live": live_q,
        "Q_disjoint": disj_q,
        "comparator_base_T": comp_base.to_string(),
        "comparator_rotations": comp_rots.to_string(),
        "comparator_T": comp_t_f,
        "full_round_base_T": total_base.to_string(),
        "full_round_rotations": total_rots.to_string(),
        "full_round_T": total_t_f,
        "rate": rate_f,
        "omission_ppb": ledger["evidence"]["error_ppb_ceil"],
        "comparator_parts": comp_parts,
        "ledger": ledger,
        "cost_basis": cost_basis,
        "assurance_grade": eff_grade.as_str(),
        "max_assurance": max_grade.as_str(),
        "used_fallback": is_shave || (matches!(synth, "fallback" | "mixed_fallback") && !total_rots.is_zero()),
        "c_post": "UNPRICED",
        "qualified": false,
        "hosted_verdict": false,
    });
    if synth == "direct" && !total_rots.is_zero() {
        let eps_den = &avail_d * &total_rots;
        if native_synthesis::is_finer_than_56_bits(&avail_n, &eps_den) {
            if let Ok(price) = native_synthesis::direct_rotation_price(
                &avail_n,
                &eps_den,
                native_synthesis::RotationBasis::V111Live,
            ) {
                let sampled_sha =
                    digest(forshor_schema::rotation_pricing::SAMPLED_MEAN_TABLE_JSON.as_bytes());
                reply["rotation_price"] = native_synthesis::rotation_price_receipt_json(
                    &price,
                    &avail_n,
                    &eps_den,
                    &sampled_sha,
                );
                if !price.rankable {
                    reply["rankable"] = json!(false);
                    reply["ranking"] = json!({
                        "class": forshor_schema::rotation_pricing::BELOW_PANEL_WAIT_CLASS,
                        "message": forshor_schema::rotation_pricing::BELOW_PANEL_WAIT_MESSAGE,
                    });
                }
            }
        }
    }
    Ok(reply)
}

fn parse_u128_field(v: &Value) -> Option<u128> {
    v.as_u64()
        .map(u128::from)
        .or_else(|| v.as_str().and_then(|s| s.parse::<u128>().ok()))
}

/// Pure float-free integer `(rate_num, rate_den)` extraction for `CircuitIr` emission.
/// Uses exact rational `rate_num`/`rate_den` when present; otherwise computes float-free
/// Ross-Selinger `BigRat` at exact `delta / (2 * rotations)` (default `1 / (200 * rotations)`).
fn integer_rate_pair_for_circuit_ir(bill: &Value, rotations: u128) -> (u128, u128) {
    if rotations == 0 {
        return (0, 1);
    }
    if let (Some(rn), Some(rd)) = (
        bill.get("rate_num").and_then(parse_u128_field),
        bill.get("rate_den").and_then(parse_u128_field),
    ) {
        if rn > 0 && rd > 0 {
            return (rn, rd);
        }
    }
    let (d_num, d_den) = match (
        bill.get("delta_num").and_then(parse_u128_field),
        bill.get("delta_den").and_then(parse_u128_field),
    ) {
        (Some(n), Some(d)) if n > 0 && d > 0 => (n, d),
        _ => (1u128, 100u128),
    };
    let eps_den = d_den
        .saturating_mul(2)
        .saturating_mul(rotations)
        .max(1);
    if let Ok(eps) = forshor_schema::BigRat::parse_str_pair(&d_num.to_string(), &eps_den.to_string()) {
        if let Ok(rate_rat) = forshor_cost::rotation_pricing::ross_selinger_t_per_rot(&eps) {
            if let Ok(ceil_t) = rate_rat.ceil_u128() {
                return (ceil_t.max(1), 1);
            }
        }
    }
    (64, 1)
}

/// Emit a Verus-checked `forshor.circuit_ir/v1` payload for `pp`, `ptp`, or `full` bills
/// via `forshor-cost::circuit_ir` (invoking all 11/11 `forshor-kernel-op-ir` `pub fn`s live!).
fn build_bill_circuit_ir(
    board: &str,
    bill: &Value,
    request: &Value,
    semiclassical: bool,
) -> Option<(Value, Value)> {
    if !matches!(board, "pp" | "ptp" | "full") || !bill.is_object() {
        return None;
    }
    let live_q = bill
        .get("Q")
        .or_else(|| bill.get("Q_live"))
        .or_else(|| bill.get("live_q"))
        .and_then(parse_u64_field)
        .filter(|&q| q > 0)?;
    // The pp/ptp bill keeps its integer charges under `attribution` and
    // `error_budget`; a bill without them has no circuit to emit.
    let rotations = bill
        .get("rotations")
        .or_else(|| bill.get("attribution").and_then(|a| a.get("rotations")))
        .or_else(|| bill.get("error_budget").and_then(|e| e.get("rotation_count")))
        .or_else(|| bill.get("counts").and_then(|c| c.get("rotation")))
        .and_then(parse_u128_field)?;
    let attribution = &bill["attribution"];
    // The record's Toffoli+AND field is the circuit's: a leaf's row adds
    // (`row_T`) are added and the shell's removed Toffolis (`shell_saving_T`)
    // are taken out, exactly as the bill's own T formula does.
    let net = |gross: u128| -> Option<u128> {
        let row = attribution.get("row_T").and_then(parse_u128_field).unwrap_or(0);
        let saving = attribution.get("shell_saving_T").and_then(parse_u128_field).unwrap_or(0);
        gross.checked_add(row)?.checked_sub(saving)
    };
    let gross = bill
        .get("base_T")
        .or_else(|| bill.get("base"))
        .or_else(|| attribution.get("base_T"))
        .and_then(parse_u128_field);
    let base_t = match gross {
        Some(gross) => Some(net(gross)?),
        None => None,
    }
        .or_else(|| {
            // Catalytic leaves itemize a deterministic integer T.
            let parts: Option<Vec<u128>> = ["arithmetic_T", "phase_T", "prep_T"]
                .iter()
                .map(|k| attribution.get(*k).and_then(parse_u128_field))
                .collect();
            parts.map(|p| p.iter().sum())
        })
        .or_else(|| {
            let t = bill.get("T").and_then(Value::as_f64)?;
            (rotations == 0 && t >= 0.0 && t.fract() == 0.0 && t < 1e30).then_some(t as u128)
        })?;
    let readout_rots = if board == "full" && semiclassical {
        bill.get("readout_ledger")
            .and_then(|r| r.get("feedback"))
            .and_then(parse_u64_field)
            .unwrap_or(0)
    } else {
        0
    };
    let width_bits = request
        .get("widths")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
        .and_then(parse_u64_field)
        .or_else(|| {
            bill.get("widths")
                .and_then(|w| w.get("xW").or_else(|| w.get("n")))
                .and_then(parse_u64_field)
        })
        .unwrap_or(u64::from(forshor_schema::geometry::PRIMARY_N));
    let (rate_num, rate_den) = bill_rate_pair(bill, base_t, rotations)
        .unwrap_or_else(|| integer_rate_pair_for_circuit_ir(bill, rotations));
    let ir_base = ir_base_t(bill, base_t, rotations);
    let engine_id = format!("forshor_rust_{board}");
    let cir = forshor_cost::emit_circuit_ir_from_bill(
        board,
        engine_id,
        width_bits,
        live_q,
        ir_base,
        rotations,
        readout_rots,
        rate_num,
        rate_den,
        board == "full" && semiclassical,
        false,
    )
    .ok()?;
    let cir = serde_json::to_value(cir).ok()?;
    let check = circuit_ir_check(&cir, base_t, rotations, bill.get("T").and_then(Value::as_f64));
    Some((cir, check))
}

/// The bill's own per-rotation rate, `(T - base_T) / rotations`, as an exact
/// dyadic rational of the f64 the bill printed. The IR rounds it up to whole T
/// per rotation, so IR T >= bill T and IR T - bill T <= rotations.
fn bill_rate_pair(bill: &Value, base_t: u128, rotations: u128) -> Option<(u128, u128)> {
    if rotations == 0 {
        return Some((0, 1));
    }
    let t = bill
        .get("T")
        .or_else(|| bill.get("price").and_then(|p| p.get("T_model")))
        .and_then(Value::as_f64)?;
    // Everything the Toffoli+AND field does not hold is charged per rotation,
    // so the IR total is never below the bill.
    let rate = (t - (4 * (base_t / 4)) as f64) / rotations as f64;
    if !rate.is_finite() || rate < 0.0 {
        return None;
    }
    let den: u128 = 1 << 40;
    Some(((rate * den as f64).ceil() as u128, den))
}

/// With no rotations, any non-Toffoli T of the bill (single-T preparations,
/// fractional prep fits) is carried by rounding the Toffoli+AND field up.
fn ir_base_t(bill: &Value, base_t: u128, rotations: u128) -> u128 {
    if rotations != 0 {
        return base_t;
    }
    let t = bill
        .get("T")
        .or_else(|| bill.get("price").and_then(|p| p.get("T_model")))
        .and_then(Value::as_f64)
        .filter(|t| t.is_finite() && *t >= 0.0 && *t < 1e30)
        .map_or(0, |t| t.ceil() as u128);
    let top = base_t.max(t);
    top.div_ceil(4) * 4
}

/// Attach the exact cross-check between a bill and the circuit_ir built from it.
fn circuit_ir_check(cir: &Value, base_t: u128, rotations: u128, bill_t: Option<f64>) -> Value {
    let ir_tof = cir["total_toffoli_and"].as_u64().map(u128::from);
    let ir_rot = cir["total_rotations"].as_u64().map(u128::from);
    let ir_t = cir["total_t_per_shot"].as_u64();
    let exact = ir_tof.is_some_and(|t| 4 * t + 3 >= base_t) && ir_rot == Some(rotations);
    let t_ok = match (ir_t, bill_t) {
        // base_T may carry up to 3 single T gates (preparations) that the
        // Toffoli+AND field cannot hold.
        (Some(ir), Some(bt)) => {
            (ir as f64) + 1e-9 * bt + 4.0 >= bt && (ir as f64) - bt <= rotations as f64 + 4.0
        }
        (_, None) => true,
        _ => false,
    };
    json!({"toffoli_and_equal": ir_tof == Some(base_t / 4), "rotations_equal": ir_rot == Some(rotations),
        "bill_T": bill_t, "ir_T": ir_t, "t_rule": "bill_T <= ir_T <= bill_T + rotations (whole T per rotation; base_T below a multiple of 4 is carried per rotation)",
        "ok": exact && t_ok})
}

fn attach_compose_circuit_ir(reply: &mut Value, data: &Value) {
    match build_compose_circuit_ir(reply, data) {
        Some((cir, check)) if check["ok"] == true => {
            reply["circuit_ir"] = cir;
            reply["circuit_ir_check"] = check;
        }
        Some((_, check)) => reply["circuit_ir_check"] = check,
        None if reply["ok"] == true => {
            reply["circuit_ir_check"] = json!({"ok": false, "reason": "bill_without_integer_charges"})
        }
        None => (),
    }
}

/// Emit a Verus-checked `forshor.circuit_ir/v1` payload for `compose` evaluations.
fn build_compose_circuit_ir(reply: &Value, req: &Value) -> Option<(Value, Value)> {
    if reply.get("ok") != Some(&Value::Bool(true)) {
        return None;
    }
    let inst = reply
        .get("evaluations")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
        .and_then(|e| e.get("instances"))
        .and_then(Value::as_array)
        .and_then(|a| a.first())?;
    let live_q = inst
        .get("Q_live")
        .or_else(|| inst.get("Q"))
        .and_then(parse_u64_field)
        .filter(|&q| q > 0)?;
    let charges = inst.get("charges")?;
    let base_t = charges.get("base_T").and_then(parse_u128_field)?;
    let rotations = charges.get("rotations").and_then(parse_u128_field)?;
    let width_bits = inst
        .get("n")
        .and_then(parse_u64_field)
        .or_else(|| {
            req.get("sizes")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(|s| s.get("n"))
                .and_then(parse_u64_field)
        })
        .unwrap_or(64);
    let semiclassical = req.get("readout").and_then(Value::as_str) == Some("semiclassical");
    let readout_rots = if semiclassical {
        inst.get("rounds")
            .and_then(parse_u64_field)
            .map(|r| r.saturating_sub(1))
            .unwrap_or(0)
    } else {
        0
    };
    let (rate_num, rate_den) = bill_rate_pair(inst, base_t, rotations)
        .unwrap_or_else(|| integer_rate_pair_for_circuit_ir(inst, rotations));
    let ir_base = ir_base_t(inst, base_t, rotations);
    let cir = forshor_cost::emit_circuit_ir_from_bill(
        "compose",
        "forshor_rust_compose",
        width_bits,
        live_q,
        ir_base,
        rotations,
        readout_rots,
        rate_num,
        rate_den,
        semiclassical,
        false,
    )
    .ok()?;
    let cir = serde_json::to_value(cir).ok()?;
    let bill_t = inst.get("price").and_then(|p| p.get("T_model")).and_then(Value::as_f64);
    let check = circuit_ir_check(&cir, base_t, rotations, bill_t);
    Some((cir, check))
}

fn is_extended_refine_provider(name: &str) -> bool {
    matches!(
        name,
        "baseline_phase_arith" | "ext_phase_arith" | "interleaved_pairs"
    )
}

fn refine_uses_extended_provider(data: &Value) -> bool {
    // Route `spec` calls with extended providers only; let `reference` stay on native `refine::evaluate`.
    if data.get("reference").is_some() {
        return false;
    }
    if let Some(calls) = data
        .get("spec")
        .and_then(|s| s.get("calls"))
        .and_then(Value::as_array)
    {
        if calls.iter().any(|c| {
            c.get("provider")
                .and_then(Value::as_str)
                .is_some_and(is_extended_refine_provider)
        }) {
            return true;
        }
    }
    false
}

/// Extended `refine` board supporting live Layer-2 providers (`baseline_phase_arith`,
/// `ext_phase_arith`) and `interleaved_pairs` alongside the legacy `literal`/`reverse_pairs` path.
fn evaluate_refine_extended(data: &Value) -> Result<Value> {
    use forshor_components::{
        ControlMode, SubroutineDirection, SubroutineKind, SubroutineRequest,
    };
    use forshor_consumer_ctrl_modmul::build_modmul_step;
    use std::collections::BTreeSet;

    object(
        data,
        &[
            "board",
            "version",
            "spec",
            "reference",
            "trace",
            "implementation_sha256",
        ],
    )?;
    if data["version"] != 1 {
        return Err("refinement_version");
    }
    let spec = data.get("spec").ok_or("choose_refinement_source")?;
    if data.get("reference").is_some() {
        return Err("choose_refinement_source");
    }
    object(spec, &["x", "z", "x_reserve", "z_reserve", "calls"])?;

    let mut owned = BTreeSet::new();
    let parse_wires = |v: &Value, active: bool, own: &mut BTreeSet<u32>| -> Result<Vec<u32>> {
        let items = v.as_array().ok_or("register_list")?;
        if (active && items.is_empty()) || items.len() > 32 {
            return Err("register_size");
        }
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            let q = item
                .as_u64()
                .filter(|&x| x < (1 << 20))
                .map(|x| x as u32)
                .ok_or("wire_range")?;
            if !own.insert(q) {
                return Err("overlapping_owners");
            }
            out.push(q);
        }
        Ok(out)
    };
    let x_wires = parse_wires(&spec["x"], true, &mut owned)?;
    let z_wires = parse_wires(&spec["z"], true, &mut owned)?;
    let _x_res = parse_wires(&spec["x_reserve"], false, &mut owned)?;
    let _z_res = parse_wires(&spec["z_reserve"], false, &mut owned)?;
    let calls = spec["calls"]
        .as_array()
        .filter(|a| !a.is_empty() && a.len() <= 64)
        .ok_or("call_count")?;

    let reg = subroutine_cli::build_registry(&[]);
    let mut binding = data.clone();
    let msg_mut = binding.as_object_mut().ok_or("refinement_request")?;
    let supplied_trace = msg_mut.remove("trace");
    let expected_sha = msg_mut.remove("implementation_sha256");
    let identity = digest(&bytes(&binding));

    let mut blocks_trace = Vec::with_capacity(calls.len());
    let mut checks = Vec::with_capacity(calls.len());
    let mut total_ops = 0u64;
    let mut total_toffoli = 0u64;
    let mut total_phase_or_rot = 0u64;
    let mut total_clifford = 0u64;

    for (idx, call) in calls.iter().enumerate() {
        object(call, &["provider", "direction", "control", "angle"])?;
        let prov_name = call["provider"].as_str().ok_or("phase_provider")?;
        let dir = match call["direction"].as_str() {
            Some("forward") => SubroutineDirection::Forward,
            Some("adjoint") => SubroutineDirection::Adjoint,
            _ => return Err("phase_direction"),
        };
        let ctrl_opt = match call.get("control").ok_or("missing_control")? {
            Value::Null => None,
            q => {
                let c = q
                    .as_u64()
                    .filter(|&x| x < (1 << 20))
                    .map(|x| x as u32)
                    .ok_or("wire_range")?;
                if owned.contains(&c) {
                    return Err("control_inside_owner");
                }
                Some(c)
            }
        };
        let angle = call["angle"]
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or("angle_pair")?;
        let a_num = angle[0].as_i64().ok_or("angle_numerator")?;
        let a_den = angle[1]
            .as_u64()
            .filter(|&d| (1..=(1 << 30)).contains(&d))
            .ok_or("angle_denominator")?;

        if matches!(prov_name, "baseline_phase_arith" | "ext_phase_arith") {
            let prov = subroutine_cli::resolve_provider(&reg, prov_name)
                .map_err(|_| "phase_provider")?;
            let max_wire = owned
                .iter()
                .copied()
                .chain(ctrl_opt)
                .max()
                .unwrap_or(0);
            let anc_wire = max_wire.checked_add(1).ok_or("wire_range")?;
            let den_exp = if a_den.is_power_of_two() {
                a_den.trailing_zeros().clamp(1, 16)
            } else {
                (64 - a_den.leading_zeros()).clamp(1, 16)
            };
            let sreq = SubroutineRequest {
                kind: SubroutineKind::ControlledModMulStep,
                direction: dir,
                control: match ctrl_opt {
                    Some(c) => ControlMode::CoherentControl { ctrl_wire: c },
                    None => ControlMode::Uncontrolled,
                },
                target_wires: x_wires.clone(),
                work_wires: z_wires.clone(),
                ancilla_wires: vec![anc_wire],
                angle_num: a_num,
                angle_den_exp: den_exp,
                modulus: 0,
                multiplier: 0,
            };
            let rep = match build_modmul_step(prov, &format!("refine_call_{idx}"), &sreq) {
                Ok(r) => r,
                Err(e) => return Ok(subroutine_cli::subroutine_refusal_json("refine", &e)),
            };
            let ops_len = rep.gates.len() as u64;
            total_ops += ops_len;
            total_toffoli += rep.toffoli_count;
            total_phase_or_rot += rep.rotation_count;
            total_clifford += rep.clifford_count;
            let ops_json = json!(rep.gates);
            let ops_sha = digest(&bytes(&ops_json));
            blocks_trace.push(json!({
                "provider": prov_name,
                "operations": ops_json,
                "spans": [[0, ops_len]],
            }));
            checks.push(json!({
                "call_index": idx,
                "provider": prov_name,
                "provider_id": rep.provider_id,
                "implementation_rev": rep.implementation_rev,
                "program_sha256": rep.binding.resolved_program_sha256,
                "binding_sha256": rep.binding.binding_sha256,
                "operations_sha256": ops_sha,
                "live_q": rep.live_q,
                "t_exact": rep.t_exact,
                "toffoli_count": rep.toffoli_count,
                "rotation_count": rep.rotation_count,
                "clifford_count": rep.clifford_count,
                "full_unitary_verified": rep.full_unitary_verified,
                "small_witness_verified": rep.small_witness_verified,
                "ancilla_clean_verified": rep.ancilla_clean_verified,
                "coherent_phase_probe_ok": rep.coherent_phase_probe_ok,
            }));
        } else if prov_name == "interleaved_pairs" {
            let nx = x_wires.len() as u32;
            let nz = z_wires.len() as u32;
            let inverse = dir == SubroutineDirection::Adjoint;
            let controlled = ctrl_opt.is_some();
            let step_len = if controlled { 9u32 } else { 5u32 };
            let mut ops = Vec::with_capacity((nx * nz * step_len) as usize);
            let mut p_cnt = 0u64;
            let mut cx_cnt = 0u64;
            let mut ccx_cnt = 0u64;
            for ord in 0..(nx * nz) {
                let eff = if inverse { nx * nz - 1 - ord } else { ord };
                // Interleaved (column-major) pair traversal (j, i) instead of row-major (i, j)
                let i = eff % nx;
                let j = eff / nx;
                let wx = native_guards::signed_weight(nx, i).ok_or("x_weight")? as i128;
                let wz = native_guards::signed_weight(nz, j).ok_or("z_weight")? as i128;
                let num = (a_num as i128) * wx * wz * if inverse { -1 } else { 1 };
                let den = a_den as i128;
                let (left, right, div) = match ctrl_opt {
                    Some(c) => (c, x_wires[i as usize], den * 4),
                    None => (x_wires[i as usize], z_wires[j as usize], den * 2),
                };
                for off in 0..step_len {
                    let k = native_guards::primitive_at(controlled, inverse, off)
                        .ok_or("primitive_ordinal")?;
                    let op = match k {
                        0 => { p_cnt += 1; json!(["P", left, num.to_string(), div]) }
                        1 => { p_cnt += 1; json!(["P", right, num.to_string(), div]) }
                        2 | 4 => { cx_cnt += 1; json!(["CX", left, right]) }
                        3 => { p_cnt += 1; json!(["P", right, (-num).to_string(), div]) }
                        5 => { p_cnt += 1; json!(["P", z_wires[j as usize], num.to_string(), den * 2]) }
                        6 | 8 => { ccx_cnt += 1; json!(["CCX", left, x_wires[i as usize], z_wires[j as usize]]) }
                        7 => { p_cnt += 1; json!(["P", z_wires[j as usize], (-num).to_string(), den * 2]) }
                        _ => return Err("primitive_ordinal"),
                    };
                    ops.push(op);
                }
            }
            let ops_len = ops.len() as u64;
            total_ops += ops_len;
            total_toffoli += ccx_cnt;
            total_phase_or_rot += p_cnt;
            total_clifford += cx_cnt;
            let ops_sha = digest(&bytes(&json!(ops)));
            blocks_trace.push(json!({
                "provider": "interleaved_pairs",
                "operations": ops,
                "spans": [[0, ops_len]],
            }));
            checks.push(json!({
                "call_index": idx,
                "provider": "interleaved_pairs",
                "traversal": "column_major_interleaved",
                "pairs": nx * nz,
                "operations_sha256": ops_sha,
                "counts": {"Phase": p_cnt, "CNOT": cx_cnt, "Toffoli": ccx_cnt, "operations": ops_len},
            }));
        } else {
            return Err("phase_provider");
        }
    }

    let expected_trace = json!({"source_sha256": identity, "blocks": blocks_trace});
    let verified_supplied = if let Some(t) = supplied_trace {
        // Strictly validate caller-supplied `trace` — never silently drop tampered traces.
        object(&t, &["source_sha256", "blocks"])?;
        if t["source_sha256"] != identity {
            return Err("stale_trace_source");
        }
        let s_blocks = t["blocks"]
            .as_array()
            .filter(|a| a.len() == blocks_trace.len())
            .ok_or("trace_block_count")?;
        for (idx, (sup_b, exp_b)) in s_blocks.iter().zip(&blocks_trace).enumerate() {
            object(sup_b, &["provider", "operations", "spans"])?;
            if sup_b != exp_b {
                return Ok(json!({
                    "ok": false,
                    "board": "refine",
                    "state": "refused",
                    "stage": "trace",
                    "block": idx,
                    "reason": "primitive_mismatch",
                }));
            }
        }
        true
    } else {
        false
    };
    let implementation = digest(&bytes(&expected_trace));
    if expected_sha.is_some_and(|v| v != implementation) {
        return Err("implementation_mismatch");
    }
    Ok(json!({
        "ok": true,
        "board": "refine",
        "state": "checked_phase_trace_extended",
        "qualified": false,
        "hosted_verdict": false,
        "binding": binding,
        "binding_sha256": identity,
        "implementation_sha256": implementation,
        "verified_supplied_trace": verified_supplied,
        "trace": expected_trace,
        "checks": checks,
        "counts": {
            "Phase": total_phase_or_rot,
            "CNOT": total_clifford,
            "Toffoli": total_toffoli,
            "operations": total_ops,
        },
        "cost_basis": "EXACT",
        "assurance_grade": "S4",
        "max_assurance": "S4",
        "c_post": "UNPRICED",
        "scope": "extended Layer-2 subroutine and interleaved signed-pair refinement trace",
    }))
}

impl Session {
    fn new_with_cache(
        cache_enabled: bool,
        fs_cache: Option<forshor_receipt::Fs5DagCache>,
        catalog_overlay: BTreeMap<String, Value>,
        overlay_sha: Option<&str>,
    ) -> Self {
        let base_edition = compute_edition();
        let edition = match overlay_sha {
            Some(sha) => digest(
                &[base_edition.as_bytes(), b":catalog:", sha.as_bytes()].concat(),
            ),
            None => base_edition,
        };
        let active_fs = if cache_enabled { fs_cache } else { None };
        let mut receipt_cache =
            forshor_receipt::memory_dag::InMemoryDagCache::new(edition.clone(), cache_enabled);
        receipt_cache.set_cache_dir_enabled(active_fs.is_some());
        Self {
            product: Default::default(),
            census: Default::default(),
            receipt_cache,
            fs_cache: active_fs,
            catalog_overlay,
            edition,
            hosted_rules: false,
        }
    }

    fn plan(&mut self, data: &Value) -> Result<Value> {
        if requests_a2z_squarer(data) {
            return Err(forshor_product::A2Z_REFUSAL);
        }
        geometry_cli::check_range(data)?;
        if data["board"] == "capabilities_v2" {
            object(data, &["board"])?;
            return Ok(modular_boards::capabilities_v2_inventory());
        }
        if let Some(reply) = modular_boards::try_evaluate(data) {
            return Ok(reply);
        }
        match data["board"].as_str() {
            Some("qft") => return evaluate_qft_board(data),
            Some("component") => return component::evaluate(data),
            Some("comparator") => return evaluate_comparator_board(data, &mut self.product),
            Some("refine") => {
                if refine_uses_extended_provider(data) {
                    return evaluate_refine_extended(data);
                }
                return refine::evaluate(data);
            }
            Some("word") => return compose::fourier::word(data),
            Some("reference") => return reference::evaluate(data),
            Some("geometry") => return geometry_cli::evaluate_request(data),
            Some("iqft") => return compose::fourier::standalone(data),
            Some("compose") if data.get("contract_version").is_none() => {
                let mut reply = compose::evaluate(data, &mut self.product)?;
                attach_compose_circuit_ir(&mut reply, data);
                return Ok(reply);
            }
            Some(board @ ("compose" | "capabilities" | "substitute")) => {
                let result = match board {
                    "compose" => compose::evaluate(data, &mut self.product),
                    "capabilities" => compose::contract::catalogue(data),
                    _ => compose::substitute::evaluate(data, &mut self.product),
                };
                let mut reply = result.unwrap_or_else(compose::contract::decision);
                if board == "compose" {
                    attach_compose_circuit_ir(&mut reply, data);
                }
                json::attach_unknown_field_diagnostic(&mut reply);
                return Ok(reply);
            }
            _ => (),
        }
        if !matches!(data["board"].as_str(), Some("pp" | "ptp" | "full")) {
            return Err("board");
        }
        // The run's size is priced on the full board only; the product boards score the 2048-bit
        // operands of their own requests, so a `sizes` there is an unknown field.
        let mut accepted = vec![
            "board",
            "head",
            "request",
            "submitted",
            "phaseProductEntry",
            "experiment",
            "power_order",
            "delta",
        ];
        if data["board"] == "full" {
            accepted.push("sizes");
        }
        let msg = object(data, &accepted)?;
        let board = tag(msg, "board", "")?;
        let kind = match board {
            "pp" => 0,
            "ptp" => 1,
            "full" => 2,
            _ => return Err("board"),
        };
        let delta = accounting::DeltaSpec::parse_opt(msg.get("delta"))?;
        let historical = msg.contains_key("head");
        // The full board's windowed modular exponentiation is an option on this board,
        // not a board of its own: the design carries its own schedule, lookup, sites and
        // readout, so it is decoded into the typed design tree and priced by the one
        // design pricer, and never reaches the composition below.
        if kind == 2 {
            if let Some(modexp) = msg
                .get("submitted")
                .and_then(|s| windowed_board::submitted_modexp(s))
            {
                if historical {
                    return Ok(windowed_board::historical_refusal());
                }
                return Ok(windowed_board::evaluate(modexp, &delta, msg));
            }
        }
        if kind != 2 && msg.contains_key("power_order") {
            return Err("full_only_fields");
        }
        let experiment = match msg.get("experiment") {
            Some(Value::Bool(true))
                if kind == 2 && !historical && !msg.contains_key("phaseProductEntry") =>
            {
                true
            }
            None => false,
            _ => return Err("experiment_scope"),
        };
        if historical && msg.len() != 2 {
            return Err("archive_override");
        }
        let row = if historical {
            Some(lookup_by_id(&self.catalog_overlay, tag(msg, "head", "")?)?)
        } else {
            None
        };
        let record = row.as_ref();
        let parent_id = match record {
            Some(r) => r["parent"].as_str(),
            None if msg.contains_key("phaseProductEntry") => {
                Some(tag(msg, "phaseProductEntry", "")?)
            }
            None => None,
        };
        if kind != 2 && parent_id.is_some() {
            return Err("parent_only_on_full");
        }
        let parent_row = parent_id
            .map(|pid| lookup_by_id(&self.catalog_overlay, pid))
            .transpose()?;
        let parent = parent_row.as_ref();
        let submitted_request = match (record, msg.get("request"), parent) {
            (Some(r), _, _) => row_request(r),
            (_, Some(v), _) => v.clone(),
            (_, _, Some(p)) => row_request(p),
            _ => return Err("missing_product"),
        };
        let canonicalised = canonicalised_fields(Some(&submitted_request));
        let request = if kind == 2 {
            normalized_request_fields_only(submitted_request)?
        } else {
            normalized_request(submitted_request)?
        };
        let mut choices = match record {
            Some(r) if kind == 2 => r["submitted"].clone(),
            Some(r) => product_options(&r["submitted"]),
            None => msg.get("submitted").cloned().unwrap_or_else(|| json!({})),
        };
        if !choices.is_object() {
            return Err("submission_fields");
        }
        if !historical {
            // E1 does not require an empty transform declaration to change
            // synthesis at a disjoint arithmetic step. Bind both spellings
            // to the same canonical design; do not supply a missing design.
            if let Some(design) = choices
                .get_mut("submitted_full_run")
                .and_then(|v| v.get_mut("design"))
                .and_then(Value::as_object_mut)
            {
                if design.contains_key("phase_product") || design.contains_key("synthesis") {
                    design.entry("qft").or_insert_with(|| json!({}));
                }
            }
            if let Some(cuts) = choices
                .get_mut("submitted_hybrid_approx_ct")
                .and_then(Value::as_object_mut)
            {
                for cut in cuts.values_mut() {
                    if cut["cut"] == "classic" && cut.get("t").is_none() {
                        if let Some(fields) = cut.as_object_mut() {
                            if let Some(m) = fields.remove("m") {
                                fields.insert("t".into(), m);
                            }
                        }
                    }
                }
            }
        }
        if let Some(p) = parent {
            if !historical
                && choices.get("submitted_phase_leaf").is_none()
                && choices.get("submitted_primitive").is_none()
            {
                for (key, value) in product_options(&p["submitted"]).as_object().unwrap() {
                    choices[key] = value.clone();
                }
            }
            bound_parent(p, &request, &choices)?;
        }
        let price = record
            .and_then(|x| x["prices"].get(board))
            .filter(|v| v.is_object());
        if historical && price.is_none() {
            return Err("no_archived_board");
        }
        // A primitive on an ancilla-free (shave) walk is a kick form over the
        // walk's scopes (`native_borrow::kscopes_of_decl`, mirroring ForShor
        // `AF.KickLower.KScopes.ofDecl`): adaptive B3 kicks every unowned tap
        // site in B3 on every board; catalytic B2 (and the `uniform` leaf) kicks
        // in B2u.
        let mut request = request;
        let b3_board = native_borrow::Board::from_kind(kind);
        let b3_scope = b3_board.expected_scope();
        let prim_backend = if !historical
            && request["overflow"] == "shave"
            && choices.get("submitted_phase_leaf").is_none()
            && choices["submitted_primitive"]["schema"] == "forshor.primitive-selection/v1"
            && choices["submitted_primitive"]["scope"] == b3_scope
            && choices["submitted_primitive"].as_object().is_some_and(|o| {
                o.keys().all(|k| {
                    matches!(k.as_str(), "schema" | "scope" | "backend")
                        || (k == "atlas" && choices["submitted_primitive"]["backend"] == "adaptive-b3")
                })
            })
            && choices["submitted_primitive"].get("atlas").is_none_or(|a| {
                matches!(a.as_str(), Some("auto" | "standalone" | "2^-40" | "2^-41" | "2^-45"))
            })
        {
            choices["submitted_primitive"]["backend"].as_str().unwrap_or("")
        } else {
            ""
        };
        let shave_kick = if !historical && request["overflow"] == "shave" {
            native_borrow::kscopes_of_decl(
                b3_board,
                prim_backend,
                choices.get("submitted_phase_leaf"),
                choices["submitted_comparator"].as_str(),
            )
        } else {
            native_borrow::ShaveKick::None
        };
        if matches!(
            shave_kick,
            native_borrow::ShaveKick::B3
                | native_borrow::ShaveKick::B2uProduct
                | native_borrow::ShaveKick::B2uHybrid
        ) {
            if request.get("kick_form").is_some() {
                return Err("phase_leaf_beside_kick_form");
            }
            request["kick_form"] = json!(if shave_kick == native_borrow::ShaveKick::B3 { "b3" } else { "b2u" });
        }
        let declared_primitive = choices["submitted_primitive"].clone();
        if shave_kick != native_borrow::ShaveKick::None {
            if let Some(map) = choices.as_object_mut() {
                map.remove("submitted_primitive");
                if shave_kick == native_borrow::ShaveKick::B2uProduct {
                    map.remove("submitted_phase_leaf");
                }
                if shave_kick == native_borrow::ShaveKick::B2uJ5 {
                    map.insert(
                        "submitted_phase_leaf".into(),
                        json!({"schema": "forshor.phase-leaf/v1", "form": "uniform"}),
                    );
                }
            }
        }
        let request_data = bytes(&request);
        let full_sized_n = if kind == 2 {
            accounting::sizes_geometry(msg.get("sizes"))
                .ok()
                .map(|g| g.n)
                .filter(|&n| n != forshor_schema::geometry::PRIMARY_N)
        } else {
            None
        };
        let product_data = if let Some(n) = full_sized_n.filter(|_| {
            request.get("widths").is_none() && request.get("operand_widths").is_none()
        }) {
            let mut sized_req = request.clone();
            sized_req["widths"] = json!([n, n]);
            bytes(&sized_req)
        } else {
            request_data.clone()
        };
        // Kick forms size their catalyst and B3 sites against the run's delta.
        let mut product = if kind == 0 || kind == 1 {
            // The PhaseProduct and PhaseTripleProduct boards price through the one design pricer.
            let budget = forshor_schema::rational::Rational::new(delta.num.clone(), delta.den.clone())
                .map_err(|_| "rational_zero_denominator")?;
            let (reply, _) = design::price_pp::product_reply(
                &mut self.product,
                &request,
                &request_data,
                &budget,
                delta.is_default_one_percent(),
            )?;
            reply
        } else if delta.is_default_one_percent() {
            self.product.check(&product_data)
        } else {
            self.product.check_at(&product_data, &delta.num, &delta.den)
        };
        if product["reason"] == "kick_b3_atlas" {
            if let Some(facts) = forshor_product::take_refusal_facts() {
                json::record_refusal_facts("kick_b3_atlas", facts);
            }
        }
        // On the full board the B3 sites that must fit the atlas are the whole
        // run's, not the product's: the product is then checked as a part,
        // its B3 probe census sized against the widest budget (delta = 1; the
        // census does not depend on delta), and the run's walk refuses at the
        // run's delta with its own figures. Should it not, the product's
        // refusal stands.
        let mut product_b3_refusal = None;
        if kind == 2 && product["reason"] == "kick_b3_atlas" && request.get("kick_form").is_some() {
            let facts = json::take_refusal_facts("kick_b3_atlas");
            let one = num_bigint::BigUint::from(1u8);
            let part = self.product.check_at(&product_data, &one, &one);
            forshor_product::take_refusal_facts();
            if part["ok"] == true || part["reason"] == "uncovered_shave" {
                product_b3_refusal = Some((product, facts));
                product = part;
            } else if let Some(facts) = facts {
                json::record_refusal_facts("kick_b3_atlas", facts);
            }
        }
        // B1.5 requires a non-leaf standalone shave at width 2048. A full
        // order-finding template also contains other widths. Check every
        // unchanged table with the ordinary validator in this specific case;
        // never use its product price or call that a shave certificate.
        let structural_only = kind == 2
            && experiment
            && request["overflow"] == "shave"
            && request.get("tree").is_none()
            && request["mode"] == "PhaseProduct"
            && product["reason"] == "uncovered_shave";
        if structural_only {
            let mut projection = request.clone();
            projection["overflow"] = json!("grow");
            if let Some(n) = full_sized_n.filter(|_| {
                projection.get("widths").is_none() && projection.get("operand_widths").is_none()
            }) {
                projection["widths"] = json!([n, n]);
            }
            product = self.product.check(&bytes(&projection));
        }
        if product["ok"] != true {
            if product["reason"] == "schema" {
                json::record_unknown_key_from_object(&request, PRODUCT_REQUEST_KEYS);
            }
            let mut reply = json!({
                "ok": false,
                "stage": "product",
                "state": product["state"],
                "reason": product["reason"],
            });
            json::attach_unknown_field_diagnostic(&mut reply);
            return Ok(reply);
        }
        let mut plan = match methods::resolve(&choices, kind, &product, request["overflow"] == "shave")
        {
            Ok(p) => p,
            Err("unknown_method_field") => {
                json::record_unknown_key_from_object(&choices, &methods::KEYS);
                return Err("unknown_method_field");
            }
            Err(e) => return Err(e),
        };
        if kind == 2 {
            let readout = choices["submitted_readout"].as_str().unwrap_or("coherent");
            let order = schedule_order(msg, readout)?;
            plan["order_finding"]["schedule"] = schedule(accounting::sizes_geometry(msg.get("sizes"))?.x_w as u32, readout, order)?;
            if readout == "coherent" && order == "descending" {
                plan["admission_limits"]
                    .as_array_mut()
                    .ok_or("limits")?
                    .push(json!("G1:coherent_descending_experiment"));
            }
        }
        if !canonicalised.is_empty() {
            plan["canonicalised"] = json!(canonicalised);
        }
        if structural_only {
            plan["admission_limits"]
                .as_array_mut()
                .ok_or("limits")?
                .push(json!("B1.5:uncovered_shave_at_2048"));
        }
        if kind == 2 && !historical {
            transforms::check_driver(&choices, &plan, &accounting::sizes_geometry(msg.get("sizes"))?)?;
        }
        let full_selected = kind == 2
            && (choices["submitted_readout"] == "semiclassical"
                || msg.get("power_order").is_some_and(|v| v == "descending")
                || choices["submitted_comparator"] == "HRS-PP-hybrid"
                || choices.get("submitted_full_run").is_some()
                || choices.get("submitted_aqft_driver").is_some());
        if !historical && !experiment && full_selected && parent.is_none() {
            return Err("missing_phase_product_entry");
        }

        let mut binding = json!({"board":board,"request":request,"submitted":choices,"phaseProductEntry":parent_id,"experiment":experiment});
        if let Some(sizes) = msg.get("sizes") {
            binding["sizes"] = sizes.clone();
        }
        let product_evidence = json!({"design":product["design_sha256"],"plan":product["plan_sha256"],
            "validation":if structural_only {"tables_only_grow_projection"}else{"bound_request"},
            "validated_sha256":product["raw_sha256"],"requested_sha256":digest(&request_data),
            "matrix_proofs":product["matrix_proofs"],"table_evidence":product["table_evidence"],
            "route_scope":product["route_scope"],"calls":product["calls"],"tree":product["tree"]});
        // Never substitute the cost of one product for full order finding.
        let limitation: Option<&str> = None;
        let (state, mut bill) = if let Some(archived) = price {
            ("archived_reference", archived.clone())
        } else {
            let mut calc_binding = binding.clone();
            if kind == 2 && shave_kick == native_borrow::ShaveKick::B3 {
                calc_binding["request"]["b3_atlas"] = declared_primitive
                    .get("atlas")
                    .cloned()
                    .unwrap_or_else(|| json!("auto"));
            }
            let priced = accounting::calculate_with_delta(
                &calc_binding,
                &product,
                &plan,
                &mut self.census,
                &delta,
            );
            if let Some((refused, facts)) = product_b3_refusal.take() {
                if priced.is_err() && priced != Err("kick_b3_atlas") {
                    json::take_refusal_facts("kick_b3_atlas");
                    if let Some(facts) = facts {
                        json::record_refusal_facts("kick_b3_atlas", facts);
                    }
                    return Ok(json!({"ok": false, "stage": "product", "state": refused["state"],
                                     "reason": refused["reason"]}));
                }
            }
            match priced {
                Ok(native) => native,
                Err("transform_pool_exhausted") => return Err("transform_pool_exhausted"),
                Err("error_pool_exhausted") => return Err("error_pool_exhausted"),
                Err("stacked_driver") => return Err("stacked_driver"),
                Err("readout_contract") => return Err("readout_contract"),
                Err("invalid_delta") => return Err("invalid_delta"),
                Err("direct_precision_unavailable") => return Err("direct_precision_unavailable"),
                Err("direct_below_floor") => return Err("direct_below_floor"),
                // Two engines disagreeing on one circuit is a fault, not an unpriced choice.
                Err(UNPRICED_RESULT) => return Err(UNPRICED_RESULT),
                Err(reason @ ("kick_b3_atlas" | "R:leaf-no-site" | "phase_leaf_beside_kick_form"
                    | "j5_hybrid_kick_form" | "measure_under_control" | "seed_not_fresh"
                    | "a2z_not_phase_triple_product")) => return Err(reason),
                Err(reason @ ("component_timeout" | "census_budget_exceeded" | "component_worker_error")) => {
                    return Err(reason)
                }
                Err(reason @ ("width_pending" | "width_compute_pending")) => return Err(reason),
                Err(cause) if std::env::var_os("FORSHOR_TRACE_REFUSAL").is_some() && {
                    eprintln!("forshor: pricing refused: {cause}");
                    false
                } =>
                {
                    unreachable!()
                }
                // A result without a complete bill is never accepted.
                Err(_) if choices.get("submitted_phase_leaf").is_some()
                    || choices.get("submitted_primitive").is_some() =>
                {
                    return Err(UNPRICED_LEAF)
                }
                Err(_) => return Err(UNPRICED_RESULT),
            }
        };
        if bill.is_object() {
            let realized = match shave_kick {
                native_borrow::ShaveKick::B3 if kind == 2 => {
                    Some("adaptive B3 kick at every tap site of the ancilla-free run")
                }
                native_borrow::ShaveKick::B3 => {
                    Some("adaptive B3 kick at every tap site of the ancilla-free walk (kick_form b3)")
                }
                native_borrow::ShaveKick::B2uProduct if !declared_primitive.is_null() => {
                    Some("B2u kick at every tap site of the ancilla-free walk (the uniform leaf's form)")
                }
                native_borrow::ShaveKick::B2uHybrid => {
                    Some("B2u kick at every tap site of the ancilla-free HRS-PP-hybrid (kick_form b2u)")
                }
                native_borrow::ShaveKick::B2uJ5 => {
                    Some("B2u kick at every tap site of the ancilla-free walk (the uniform leaf's form)")
                }
                _ => None,
            };
            if let Some(text) = realized {
                let mut record = json!({"backend": declared_primitive["backend"],
                    "scope": b3_scope, "realized_as": text});
                if shave_kick == native_borrow::ShaveKick::B3 {
                    let ks = bill["kick"]
                        .get("kick_sites")
                        .or_else(|| bill["kick"].get("sites"))
                        .cloned()
                        .unwrap_or(Value::Null);
                    let pt = bill["kick"].get("phase_T").cloned().unwrap_or(Value::Null);
                    let at = bill["kick"]
                        .get("atlas")
                        .cloned()
                        .unwrap_or_else(|| native_synthesis::atlas_descriptor_json(native_synthesis::b3_standalone()));
                    record["kick_sites"] = ks.clone();
                    record["sites"] = ks.clone();
                    record["phase_T"] = pt.clone();
                    record["atlas"] = at.clone();
                    record["error_unit"] = json!("half_diamond");
                    record["budget_rule"] = json!(forshor_schema::BudgetRule::ACTIVE.id());
                    if kind == 2 {
                        bill["kick_sites"] = ks;
                        bill["phase_T"] = pt;
                        bill["atlas"] = at;
                        bill["error_unit"] = json!("half_diamond");
                        bill["budget_rule"] = json!(forshor_schema::BudgetRule::ACTIVE.id());
                    }
                }
                bill["primitive"] = record;
            }
        }
        if matches!(
            state,
            "native_shave" | "native_product" | "native_order_finding" | "native_sliced"
        ) && bill.get("budget").is_none()
        {
            let count = bill["rotations"]
                .as_u64()
                .or_else(|| bill["rotations"].as_str()?.parse::<u64>().ok());
            if let Some(count) = count.filter(|n| *n > 0) {
                if !delta.is_explicit {
                    let den = num_bigint::BigUint::from(count) * 200u32;
                    let per_use = transforms::lower(&1u32.into(), &den)?;
                    bill["precision"] = json!({"share":"1/200","count":count,"per_use_down":per_use,
                        "model_input":0.005/count as f64});
                } else {
                    let (hn, hd) = delta.half_delta();
                    let den = hd * num_bigint::BigUint::from(count);
                    let per_use = transforms::lower(&hn, &den)?;
                    bill["precision"] = json!({
                        "delta": delta.label,
                        "share": delta.half_delta_str(),
                        "count": count,
                        "per_use_down": per_use,
                        "model_input": per_use,
                    });
                }
            }
        }
        if kind == 2 && state.starts_with("native_") {
            let settled = if !delta.is_explicit || delta.is_default_one_percent() {
                allocation::settle(&bill)
            } else {
                accounting::settle_for_delta(&bill, &delta)
            };
            match settled {
                Ok(checked) => bill["allocation"] = checked,
                Err(reason) => return Ok(allocation_refusal(reason)),
            }
        }
        // Both schedules visit exactly the same set of labelled powers. The
        // ledger sums all of them once. Order remains part of the receipt.
        if let Some(order) = msg.get("power_order") {
            binding["power_order"] = order.clone();
        }
        if let Some(d_val) = msg.get("delta") {
            binding["delta"] = d_val.clone();
        }
        let method_digest = digest(&bytes(&binding));
        let rot_receipt = if !historical {
            accounting::direct_rotation_receipt_for_bill(&bill, &binding, &delta)
        } else {
            None
        };
        let mut out = json!({"ok":true,"stage":"resolved","state":state,"board":board,
            "binding_sha256":method_digest,"product":product_evidence,"resolved":plan,"bill":bill,
            "parent":parent_id,"experiment":experiment,"hosted_verdict":false,"qualified":false});
        if let Some((rp, unranked_wait)) = rot_receipt {
            out["rotation_price"] = rp;
            if unranked_wait {
                out["rankable"] = json!(false);
                out["ranking"] = json!({
                    "class": forshor_schema::rotation_pricing::BELOW_PANEL_WAIT_CLASS,
                    "message": forshor_schema::rotation_pricing::BELOW_PANEL_WAIT_MESSAGE,
                });
            }
        }
        // The binary prices any operand width; the product boards score only
        // 2048-bit operands (A8). A publisher ranks a result only when true.
        if matches!(board, "pp" | "ptp") {
            let widths = request.get("widths").or_else(|| request.get("operand_widths"));
            out["board_operands"] = json!(widths.is_none_or(|w| {
                w.as_array().is_some_and(|a| {
                    a.len() == if board == "ptp" { 3 } else { 2 } && a.iter().all(|v| v == 2048)
                })
            }));
            out["geometry_instance"] = json!(geometry_cli::widths_are_instance(widths));
            if product["guard_reconciled"] == true || widths.is_none() {
                out["guard_reconciled"] = json!(true);
            }
        }
        if board == "full" {
            if let Some(sizes) = msg.get("sizes") {
                out["order_finding_board"] = json!(sizes
                    .as_array()
                    .and_then(|a| a.first())
                    .is_some_and(|s| s["n"] == 2048));
                out["geometry_instance"] = json!(true);
            }
        }
        if let Some(r) = record {
            out["archive"] = json!({"id":r["id"],"route":r["route"],"digest":r["digest"],
                "methods":r["methods"],"qualification":r["qualification"]});
        }
        let semiclassical = kind == 2
            && choices.get("submitted_readout").and_then(Value::as_str) == Some("semiclassical");
        match build_bill_circuit_ir(board, &bill, &request, semiclassical) {
            Some((cir, check)) if check["ok"] == true => {
                out["circuit_ir"] = cir;
                out["circuit_ir_check"] = check;
            }
            Some((_, check)) => out["circuit_ir_check"] = check,
            None if bill.is_object() => out["circuit_ir_check"] = json!({"ok": false, "reason": "bill_without_integer_charges"}),
            None => (),
        }
        out["binding"] = binding;
        if state.starts_with("native_") {
            let words = bill["attribution"].get("words_sha256").is_some();
            out["estimate_basis"] = json!({"scope":"one logical run","T":if words {"integer_with_pinned_preparation"}else{"model_fit"},
                "aggregation":if bill["T_kind"]=="expected" {"expected"}else{"deterministic"},
                "certified_rotation_words":false});
        }
        // A standalone compose-overlay leaf that is only a model (load-free mixed rounding
        // without a committed RNG stream) says so in the envelope.
        if state == "native_synthesis" && bill["attribution"]["leaf"]["cost_basis"] == "MODEL" {
            out["cost_basis"] = json!("MODEL");
        }
        out["native_limit"] = json!(limitation);
        out["composition"] = json!({
            "structural":"resolved",
            "lowering":if historical {"archive_only"}else if limitation.is_some(){"unresolved"}else{"logical_ledger"},
            "pricing":if historical {"historical"}else if limitation.is_some(){"not_priced"}else{"native"},
            "qualification":"not_a_circuit_certificate",
            "legacy_admission":"not_inferred_from_price"
        });
        Ok(out)
    }

    fn check(&mut self, raw: &[u8]) -> Value {
        json::clear_last_unknown_field();
        let mut out = match json::decode(raw) {
            Err(reason) => json!({"ok":false,"stage":"methods","state":"refused","reason":reason}),
            Ok(mut v) => {
                if let Err(refusal) = json::validate_and_strip_schema_version(&mut v) {
                    refusal
                } else if let Some(code) = self.hosted_rules.then(|| hosted_rules::refusal(&v)).flatten() {
                    json!({"ok":false,"stage":"methods","state":"refused","reason":code})
                } else if v["board"] == "cache_stats" {
                    match object(&v, &["board"]) {
                        Ok(_) => self.receipt_cache.stats_json(),
                        Err(reason) => {
                            let mut r = json!({"ok":false,"stage":"methods","state":"refused","reason":reason});
                            json::attach_unknown_field_diagnostic(&mut r);
                            r
                        }
                    }
                } else if let Some(cached) = self.receipt_cache.lookup(&v) {
                    cached
                } else {
                    let canon_req = forshor_receipt::memory_dag::canonical_bytes(&v);
                    let (slot, _) = forshor_receipt::memory_dag::derive_slot_and_deps(&v);
                    let fs_lookup = if self.receipt_cache.is_enabled() {
                        self.fs_cache
                            .as_ref()
                            .map(|fc| fc.lookup_v1_checked(&self.edition, &slot, &canon_req))
                    } else {
                        None
                    };
                    match fs_lookup {
                        Some(Ok(Some(hit))) => {
                            self.receipt_cache.record_persistent_hit(&v, &hit);
                            hit
                        }
                        Some(Err(r)) => {
                            self.receipt_cache.record_forged_rejection();
                            subroutine_cli::cache_refusal_json(&r)
                        }
                        _ => {
                            let mut reply = match self.plan(&v) {
                                Ok(reply) => reply,
                                Err(reason @ ("census_budget_exceeded" | "component_timeout")) => {
                                    json!({"ok":false,"state":"resource_limit","stage":"pricing","reason":reason})
                                }
                                Err("component_worker_error") => {
                                    json!({"ok":false,"state":"execution_error","stage":"pricing","reason":"component_worker_error"})
                                }
                                Err(reason) => {
                                    json!({"ok":false,"stage":"methods","state":"refused","reason":reason})
                                }
                            };
                            enforce_complete_bill(&v, &mut reply);
                            json::attach_unknown_field_diagnostic(&mut reply);
                            if reply["state"] != "resource_limit"
                                && reply["state"] != "execution_error"
                            {
                                self.receipt_cache.store(&v, &reply);
                                if self.receipt_cache.is_enabled()
                                    && forshor_receipt::memory_dag::InMemoryDagCache::is_approved_response(&reply)
                                {
                                    if let Some(fc) = self.fs_cache.as_ref() {
                                        let fp = forshor_receipt::memory_dag::extract_footprint_q(&reply);
                                        let _ = fc.store_v1(&self.edition, &slot, fp, &canon_req, &reply);
                                    }
                                }
                            }
                            reply
                        }
                    }
                }
            }
        };
        attach_refusal_detail(&mut out);
        out["profile"] = json!(PROFILE);
        out["edition"] = json!(self.edition);
        out["input_sha256"] = json!(digest(raw));
        out
    }
}

/// The reply of a bill that fails its allocation settle. The settle checks the binary's own bill, so this is an
/// execution error (envelope class STOP), whatever the code's default class in the rule table.
fn allocation_refusal(reason: &str) -> Value {
    json!({"ok":false,"stage":"allocation","state":"execution_error","reason":reason})
}

/// Refusal code: the selected phase leaf or primitive has no price on this board.
const UNPRICED_LEAF: &str = "unpriced_leaf";
/// Refusal code: the design produced no complete bill (Q, T and a circuit record).
const UNPRICED_RESULT: &str = "unpriced_result";

/// The pinned atlases, other than the standalone one, that certify a loss small
/// enough for `sites` sites when the standalone atlas allows `max_sites`.
/// Each fits only if it surely does: the standalone bound scaled to its
/// allowance, rounded down.
fn b3_atlases_that_fit(sites: u64, max_sites: u64) -> Vec<String> {
    let den0 = b3_atlas::ATLASES[0].allowance_den;
    b3_atlas::ATLASES[1..]
        .iter()
        .filter(|a| u128::from(max_sites) * a.allowance_den / den0 >= u128::from(sites))
        .map(|a| format!("atlas-{} fits", b3_atlases::atlas_id_str(a.id)))
        .collect()
}

/// Format the actionable scope-move and atlas-selection guidance for `kick_b3_atlas`.
fn format_b3_scope_fix(reply: &Value, sites: u64, max_sites: u64) -> Option<String> {
    let scopes = reply.get("scopes")?.as_array()?;
    if scopes.is_empty() {
        return None;
    }
    let mut parts: Vec<String> = Vec::with_capacity(scopes.len());
    for entry in scopes {
        let scope = entry["scope"].as_str()?;
        let cnt = entry["sites"].as_u64()?;
        let rem = entry["removable_by"].as_str().unwrap_or("");
        let how = match rem {
            "qft_family_backend" => format!("qft.{scope}.backend = catalytic"),
            "catalytic_step" => format!("phase_product.{scope}.backend = catalytic"),
            "step_method" => format!("phase_product.{scope}.backend = ross_selinger"),
            "semiclassical_readout" => "submitted_readout = semiclassical".to_string(),
            _ => rem.to_string(),
        };
        parts.push(format!("{scope} ({cnt} sites, {how})"));
    }
    let atlas_part = if let Some(id) = reply.get("fits_with_atlas").and_then(Value::as_str) {
        format!("select atlas {id}")
    } else {
        let fits = b3_atlases_that_fit(sites, max_sites);
        if let Some(first) = fits.first() {
            let id = first.strip_prefix("atlas-").and_then(|s| s.strip_suffix(" fits")).unwrap_or(first);
            format!("select atlas {id}")
        } else {
            "no pinned atlas fits this site count at this delta".to_string()
        }
    };
    Some(format!(
        "Move the largest B3 scopes ({}) or {atlas_part}.",
        parts.join("; ")
    ))
}

/// Attach what a refusal reply carries beyond its reason: the typed facts behind it, the participant sentence
/// (`detail`, when the check gave none) and the machine-readable `refusal_object`. Both texts come from the one
/// rule table.
fn attach_refusal_detail(reply: &mut Value) {
    if reply["ok"] != false {
        return;
    }
    let Some(reason) = reply["reason"].as_str().map(str::to_owned) else {
        return;
    };
    let reason = reason.as_str();
    let mut taken_facts: Option<Value> = None;
    if reply.get("detail").is_none() {
        if let Some(facts) = json::take_refusal_facts(reason).and_then(|f| f.as_object().cloned()) {
            taken_facts = Some(Value::Object(facts.clone()));
            for (key, value) in facts {
                reply[key] = value;
            }
        }
        if let Some(rule) = rules_table::find_rule(reason) {
            reply["detail"] = json!(rules_table::rule_detail(rule));
        }
        // The envelope keeps only the sentence, so the atlas refusal states its own figures in it, machine-readably: a
        // caller reading the envelope can tell this design's sites and the atlas's bound apart without the bare reply.
        if reason == "kick_b3_atlas" {
            let figure = |key: &str| reply[key].as_u64();
            if let (Some(sites), Some(max_sites), Some(required)) = (
                figure("kick_sites"),
                figure("atlas_max_sites"),
                figure("required_ppb"),
            ) {
                let text = reply["detail"].as_str().unwrap_or_default();
                let fits = b3_atlases_that_fit(sites, max_sites);
                let fits = if fits.is_empty() {
                    String::new()
                } else {
                    format!(" A pinned atlas with a smaller per-site loss can carry it: {}.", fits.join(", "))
                };
                let scope_fix = format_b3_scope_fix(reply, sites, max_sites)
                    .map(|s| format!(" {s}"))
                    .unwrap_or_default();
                reply["detail"] = json!(format!(
                    "{text} Under half-diamond weighting the bound on the B3 sum is 1/100 at delta = 1e-2. This design: kick_sites={sites}, atlas_max_sites={max_sites}, required_ppb={required}.{fits}{scope_fix}"
                ));
            }
        }
    }
    // The class is the one the envelope gives this reply (from its `state` and reason), not the table's default.
    let class = forshor_schema::VerdictClass::of_refusal(envelope_v2::refusal_class_of(
        reply["state"].as_str().unwrap_or("refused"),
        reason,
    ));
    if let Some(mut object) = refusal_object::try_refusal_object_in(reason, class) {
        if reason == "kick_b3_atlas" {
            if let (Some(sites), Some(max_sites)) = (reply["kick_sites"].as_u64(), reply["atlas_max_sites"].as_u64()) {
                object.message = format!(
                    "{} (kick_sites={sites}, atlas_max_sites={max_sites})",
                    object.message
                );
                if let Some(scope_fix) = format_b3_scope_fix(reply, sites, max_sites) {
                    object.fix = format!("{} {scope_fix}", object.fix);
                }
            }
        }
        // Facts a check already attached to the object (for example the atlas scopes) are kept.
        object.facts = reply["refusal_object"]
            .get("facts")
            .cloned()
            .or(taken_facts)
            .or(object.facts);
        reply["refusal_object"] = serde_json::to_value(object).expect("refusal object serialize");
    }
}

/// True when any object anywhere in the request sets `ptp_squarer_a2z: true`
/// (standalone requests, full designs, compose modules, substitutions, ...).
fn requests_a2z_squarer(v: &Value) -> bool {
    match v {
        Value::Object(map) => map
            .iter()
            .any(|(k, val)| (k == "ptp_squarer_a2z" && *val == Value::Bool(true)) || requests_a2z_squarer(val)),
        Value::Array(items) => items.iter().any(requests_a2z_squarer),
        _ => false,
    }
}

fn positive_integer(v: &Value) -> bool {
    v.as_u64().is_some_and(|n| n > 0)
        || v.as_str().is_some_and(|s| {
            !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && s.bytes().any(|b| b != b'0')
        })
}

/// A positive JSON number, decided on its decimal text (no floating point).
fn positive_number(v: &Value) -> bool {
    let Value::Number(n) = v else {
        return positive_integer(v);
    };
    let text = n.to_string();
    let mantissa = text.split(['e', 'E']).next().unwrap_or("");
    !text.starts_with('-') && mantissa.bytes().any(|b| (b'1'..=b'9').contains(&b))
}

/// Q and T of one standalone or full-board bill.
fn bill_is_complete(bill: &Value) -> bool {
    let t = positive_number(&bill["T"])
        || (positive_integer(&bill["T_num"]) && positive_integer(&bill["T_den"]))
        || positive_integer(&bill["T_ceil"]);
    bill.is_object() && positive_integer(&bill["Q"]) && t
}

/// Q and T of every instance of a compose evaluation.
fn compose_is_complete(reply: &Value) -> bool {
    let Some(evals) = reply["evaluations"].as_array().filter(|e| !e.is_empty()) else {
        return false;
    };
    evals.iter().all(|e| {
        e["instances"].as_array().filter(|i| !i.is_empty()).is_some_and(|insts| {
            insts.iter().all(|inst| {
                let q = if inst.get("Q_live").is_some() { &inst["Q_live"] } else { &inst["Q"] };
                positive_integer(q) && positive_number(&inst["price"]["T_model"])
            })
        })
    })
}

/// Single point where every scored result is finalized: an accepted result on a
/// challenge board must carry a complete bill (Q and T) and, unless it replays an
/// archived price, the circuit record the Qualtran cross-check consumes.
/// Anything else becomes a rejection, in every output mode.
fn enforce_complete_bill(request: &Value, reply: &mut Value) {
    if reply["ok"] != true {
        return;
    }
    let board = request["board"].as_str().unwrap_or("");
    let complete = match board {
        "pp" | "ptp" | "full" => {
            bill_is_complete(&reply["bill"])
                && (reply["state"] == "archived_reference" || reply["circuit_ir"].is_object())
        }
        "compose" => {
            // A plan-only request (no `sizes`) asks for the plan digest and claims no price.
            if reply["state"] == "composition_plan"
                && reply["evaluations"].as_array().is_some_and(Vec::is_empty)
            {
                return;
            }
            compose_is_complete(reply) && reply["circuit_ir"].is_object()
        }
        _ => return,
    };
    if !complete {
        let check = reply.get("circuit_ir_check").cloned();
        *reply = json!({"ok":false,"stage":"pricing","state":"refused","reason":UNPRICED_RESULT});
        if let Some(check) = check {
            reply["circuit_ir_check"] = check;
        }
    }
}

fn run_legacy_compat_cli() -> io::Result<()> {
    const LEGACY_LIMIT: usize = 65_536;
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut line = Vec::new();
    loop {
        line.clear();
        let n = input
            .by_ref()
            .take(LEGACY_LIMIT as u64 + 2)
            .read_until(b'\n', &mut line)?;
        if n == 0 {
            break;
        }
        let ended_with_nl = line.last() == Some(&b'\n');
        if ended_with_nl {
            line.pop();
        }
        if line.last() == Some(&b'\r') {
            line.pop();
        }
        let truncated = line.len() > LEGACY_LIMIT || (n == LEGACY_LIMIT + 2 && !ended_with_nl);
        if truncated && !ended_with_nl {
            input.skip_until(b'\n')?;
        }
        let verdict = forshor_legacy_compat::classify_json_bytes(&line);
        serde_json::to_writer(&mut output, &verdict)?;
        output.write_all(b"\n")?;
        output.flush()?;
    }
    Ok(())
}

fn run_legacy_compat_oneshot() -> io::Result<()> {
    const LEGACY_LIMIT: usize = 65_536;
    let mut buf = Vec::new();
    io::stdin()
        .lock()
        .take(LEGACY_LIMIT as u64 + 1)
        .read_to_end(&mut buf)?;
    let verdict = forshor_legacy_compat::classify_json_bytes(&buf);
    let mut output = io::stdout().lock();
    serde_json::to_writer(&mut output, &verdict)?;
    output.write_all(b"\n")?;
    output.flush()?;
    if !verdict.ok {
        std::process::exit(1);
    }
    Ok(())
}

/// Track JSON string/escape state and top-level `{` / `}` brace balance across raw bytes.
fn scan_brace_state(
    bytes: &[u8],
    mut depth: usize,
    mut in_string: bool,
    mut escaped: bool,
    mut saw_open: bool,
) -> (usize, bool, bool, bool) {
    for &b in bytes {
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
        } else {
            match b {
                b'"' => in_string = true,
                b'{' => {
                    saw_open = true;
                    depth = depth.saturating_add(1);
                }
                b'}' => {
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
        }
    }
    (depth, in_string, escaped, saw_open)
}

/// Read one JSONL line OR one pretty-printed multi-line JSON object (e.g. `Submission/policy.json`)
/// without altering single-line or batched JSONL framing.
fn read_next_json_record<R: BufRead>(
    input: &mut R,
    limit: usize,
) -> io::Result<Option<(Vec<u8>, bool)>> {
    let mut buf = Vec::new();
    let n = input
        .by_ref()
        .take(limit as u64 + 1)
        .read_until(b'\n', &mut buf)?;
    if n == 0 {
        return Ok(None);
    }
    let ended_with_nl = buf.last() == Some(&b'\n');
    if ended_with_nl {
        buf.pop();
    }
    let mut truncated = buf.len() > limit || (n == limit + 1 && !ended_with_nl);
    if truncated {
        if !ended_with_nl {
            input.skip_until(b'\n')?;
        }
        return Ok(Some((buf, true)));
    }
    let first_non_ws = buf
        .iter()
        .copied()
        .find(|&b| !order_finding_s5::codec_rfc_ws(b));
    if first_non_ws == Some(b'{') {
        let (mut depth, mut in_string, mut escaped, mut saw_open) =
            scan_brace_state(&buf, 0, false, false, false);
        if saw_open && depth > 0 && !in_string {
            let mut next_line = Vec::new();
            while depth > 0 && !in_string {
                next_line.clear();
                let rem = (limit + 1).saturating_sub(buf.len());
                if rem == 0 {
                    truncated = true;
                    break;
                }
                let m = input
                    .by_ref()
                    .take(rem as u64)
                    .read_until(b'\n', &mut next_line)?;
                if m == 0 {
                    break;
                }
                let line_ended_nl = next_line.last() == Some(&b'\n');
                if line_ended_nl {
                    next_line.pop();
                }
                if buf.len() + 1 + next_line.len() > limit || (m == rem && !line_ended_nl) {
                    truncated = true;
                    if !line_ended_nl {
                        input.skip_until(b'\n')?;
                    }
                    break;
                }
                buf.push(b'\n');
                (depth, in_string, escaped, saw_open) =
                    scan_brace_state(&next_line, depth, in_string, escaped, saw_open);
                buf.extend_from_slice(&next_line);
            }
        }
    }
    Ok(Some((buf, truncated)))
}

fn main() -> io::Result<()> {
    let raw_args: Vec<String> = std::env::args().skip(1).collect();
    if raw_args.len() == 1 && matches!(raw_args[0].as_str(), "--version" | "--provenance") {
        let ed = compute_edition();
        let prov = provenance_json(&ed);
        let mut output = io::stdout().lock();
        serde_json::to_writer(&mut output, &prov)?;
        output.write_all(b"\n")?;
        return output.flush();
    }
    if raw_args.first().map(String::as_str) == Some(b3_atlases::SUBCOMMAND) {
        std::process::exit(b3_atlases::run(&raw_args[1..]));
    }
    if raw_args.first().map(String::as_str) == Some("design-tree") {
        let mut dt_flags = Vec::new();
        let mut dt_cat: Option<std::path::PathBuf> = None;
        let mut i = 1usize;
        while i < raw_args.len() {
            if raw_args[i] == "--catalog" {
                if dt_cat.is_some() || i + 1 >= raw_args.len() {
                    eprintln!("usage: forshor design-tree [--json | --tokens | --route] [--catalog <path>] < request");
                    std::process::exit(2);
                }
                dt_cat = Some(std::path::PathBuf::from(&raw_args[i + 1]));
                i += 2;
            } else {
                dt_flags.push(raw_args[i].clone());
                i += 1;
            }
        }
        let Some(out) = design::parse_flags(&dt_flags) else {
            eprintln!("usage: forshor design-tree [--json | --tokens | --route] [--catalog <path>] < request");
            std::process::exit(2);
        };
        if let Some(ref cp) = dt_cat {
            match load_catalog_overlay(cp) {
                Ok((map, _)) => {
                    let _ = DYNAMIC_CATALOG.set(map);
                }
                Err(msg) => {
                    eprintln!("{msg}");
                    std::process::exit(2);
                }
            }
        }
        let mut raw = Vec::new();
        io::stdin().lock().take(LIMIT as u64 + 1).read_to_end(&mut raw)?;
        let (doc, ok) = if raw.len() > LIMIT {
            (design::oversize_doc(out), false)
        } else {
            design::run(out, &raw)
        };
        let mut output = io::stdout().lock();
        serde_json::to_writer(&mut output, &doc)?;
        output.write_all(b"\n")?;
        output.flush()?;
        std::process::exit(if ok { 0 } else { 1 });
    }
    if raw_args.len() == 1 && raw_args[0] == "program-digest" {
        let mut raw = Vec::new();
        io::stdin().lock().take(LIMIT as u64 + 1).read_to_end(&mut raw)?;
        let reply = if raw.len() > LIMIT {
            json!({"ok":false,"stage":"methods","state":"resource_limit","reason":"record_bytes"})
        } else {
            program_digest::run(&raw)
        };
        let mut output = io::stdout().lock();
        serde_json::to_writer(&mut output, &reply)?;
        output.write_all(b"\n")?;
        return output.flush();
    }
    if raw_args.len() == 2 && raw_args[0] == "rules" && raw_args[1] == "--json" {
        let mut output = io::stdout().lock();
        output.write_all(rules_table::rules_json(&compute_edition()).as_bytes())?;
        output.write_all(b"\n")?;
        return output.flush();
    }
    if raw_args.iter().any(|a| a == "--legacy-compat") {
        if raw_args.len() == 1 {
            return run_legacy_compat_cli();
        }
        if raw_args.len() == 2 && raw_args.iter().any(|a| a == "--oneshot") {
            return run_legacy_compat_oneshot();
        }
        eprintln!("--legacy-compat accepts at most --oneshot");
        std::process::exit(2);
    }
    if raw_args.iter().any(|a| a == "--seal") && raw_args.iter().any(|a| a == "--verify") {
        eprintln!("--seal and --verify cannot be used together");
        std::process::exit(2);
    }
    // Parse `--clean`, `--cache`, `--cache-dir <dir>`, `--catalog <path>`, `--envelope-v2`, `--compat-v1`.
    // `--clean` always disables cache reads and writes even when `--cache` or `--cache-dir` is also passed.
    // Reject duplicate `--catalog` and duplicate `--cache-dir` flags (`rc = 2`).
    let mut cache_enabled = true;
    let mut clean_forced = false;
    let mut envelope_v2_mode = false;
    let mut hosted_rules_mode = false;
    let mut cache_dir_path: Option<std::path::PathBuf> = None;
    let mut catalog_path: Option<std::path::PathBuf> = None;
    let mut remaining_args: Vec<std::ffi::OsString> = Vec::new();
    let raw_os: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    let mut arg_i = 0usize;
    while arg_i < raw_os.len() {
        let a_os = &raw_os[arg_i];
        if a_os == "--clean" {
            clean_forced = true;
            cache_enabled = false;
            arg_i += 1;
        } else if a_os == "--cache" {
            if !clean_forced {
                cache_enabled = true;
            }
            arg_i += 1;
        } else if a_os == "--hosted-rules" {
            hosted_rules_mode = true;
            arg_i += 1;
        } else if a_os == "--envelope-v2" {
            envelope_v2_mode = true;
            arg_i += 1;
        } else if a_os == "--compat-v1" {
            envelope_v2_mode = false;
            arg_i += 1;
        } else if a_os == "--cache-dir" {
            if cache_dir_path.is_some() {
                eprintln!("duplicate --cache-dir flag");
                std::process::exit(2);
            }
            if arg_i + 1 >= raw_os.len() {
                eprintln!("--cache-dir requires a path");
                std::process::exit(2);
            }
            cache_dir_path = Some(std::path::PathBuf::from(&raw_os[arg_i + 1]));
            arg_i += 2;
        } else if a_os == "--catalog" {
            if catalog_path.is_some() {
                eprintln!("duplicate --catalog flag");
                std::process::exit(2);
            }
            if arg_i + 1 >= raw_os.len() {
                eprintln!("--catalog requires a path");
                std::process::exit(2);
            }
            catalog_path = Some(std::path::PathBuf::from(&raw_os[arg_i + 1]));
            arg_i += 2;
        } else if a_os == "--version" || a_os == "--provenance" {
            eprintln!("--version/--provenance must be passed as the sole argument");
            std::process::exit(2);
        } else {
            remaining_args.push(a_os.clone());
            arg_i += 1;
        }
    }
    if clean_forced {
        cache_enabled = false;
    }
    let (catalog_overlay, overlay_sha) = match catalog_path {
        Some(ref cp) => match load_catalog_overlay(cp) {
            Ok((map, sha)) => {
                let _ = DYNAMIC_CATALOG.set(map.clone());
                (map, Some(sha))
            }
            Err(msg) => {
                eprintln!("{msg}");
                std::process::exit(2);
            }
        },
        None => (BTreeMap::new(), None),
    };
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let unified_cache: Option<forshor_receipt::Fs5DagCache> = if cache_enabled {
        match cache_dir_path {
            Some(dir) => match forshor_receipt::Fs5DagCache::open(&dir) {
                Ok(c) => Some(c),
                Err(r) => {
                    let mut reply = subroutine_cli::cache_refusal_json(&r);
                    attach_refusal_detail(&mut reply);
                    let _ = writeln!(output, "{}", serde_json::to_string(&reply).unwrap());
                    let _ = output.flush();
                    std::process::exit(2);
                }
            },
            None => None,
        }
    } else {
        None
    };
    let mut session = Session::new_with_cache(
        cache_enabled,
        unified_cache,
        catalog_overlay.clone(),
        overlay_sha.as_deref(),
    );
    session.hosted_rules = hosted_rules_mode;
    if !remaining_args.is_empty() {
        let mut raw = Vec::new();
        input.take(LIMIT as u64 + 1).read_to_end(&mut raw)?;
        let flag = remaining_args[0].clone();
        let raw_is_blank = raw.iter().all(|&b| order_finding_s5::codec_rfc_ws(b));
        if flag == "--seal" && remaining_args.len() == 1 && raw_is_blank {
            eprintln!("no request read from stdin in --seal mode");
            std::process::exit(2);
        }
        if !order_finding_s5::codec_frame_bounds_ok(raw.len() as u64, LIMIT as u64, 0, 64)
            && ((flag == "--seal" && remaining_args.len() == 1)
                || (flag == "--verify" && remaining_args.len() == 2))
        {
            let msg = if flag == "--verify" {
                "request exceeds MAX_FRAME_BYTES"
            } else {
                "input exceeds MAX_FRAME_BYTES"
            };
            let refusal = forshor_schema::Refusal::new(
                "E:parse-oversized",
                forshor_schema::RefusalClass::Limit,
                msg,
            );
            let _ = writeln!(
                output,
                "{}",
                serde_json::to_string(&json!({
                    "ok": false,
                    "state": "resource_limit",
                    "reason": "E:parse-oversized",
                    "refusal": refusal,
                    "refusal_object": refusal_object::refusal_object_in("E:parse-oversized", forshor_schema::VerdictClass::Limit),
                }))
                .unwrap()
            );
            let _ = output.flush();
            std::process::exit(1);
        }
        let mut args = remaining_args.into_iter().skip(1);
        if raw.len() > LIMIT {
            return Err(io::ErrorKind::InvalidData.into());
        }
        // `--verify` forces cold recomputation (`cache_enabled = false`, `fs_cache = None`).
        let response = if flag == "--verify" {
            let mut cold_session = Session::new_with_cache(
                false,
                None,
                catalog_overlay,
                overlay_sha.as_deref(),
            );
            cold_session.check(&raw)
        } else {
            session.check(&raw)
        };
        if response["state"] == "resource_limit" || response["state"] == "execution_error" {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let reply = bytes(&response);
        if flag == "--seal" && args.next().is_none() {
            output.write_all(&guard::seal(&raw, &reply).ok_or(io::ErrorKind::InvalidData)?)?;
        } else if flag == "--verify" {
            let path = args.next().ok_or(io::ErrorKind::InvalidInput)?;
            if args.next().is_some() {
                return Err(io::ErrorKind::InvalidInput.into());
            }
            let meta = std::fs::symlink_metadata(&path)?;
            if meta.file_type().is_symlink()
                || !meta.file_type().is_file()
                || meta.len() > 134_217_728
            {
                return Err(io::ErrorKind::InvalidData.into());
            }
            let mut candidate = Vec::new();
            std::fs::File::open(&path)?
                .take(134217729)
                .read_to_end(&mut candidate)?;
            if !guard::matches(&raw, &reply, &candidate) {
                return Err(io::ErrorKind::InvalidData.into());
            }
            output.write_all(b"MATCH\n")?;
        } else {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        return output.flush();
    }
    while let Some((line, truncated)) = read_next_json_record(&mut input, LIMIT)? {
        let reply = if truncated {
            json!({"ok":false,"state":"resource_limit","reason":"record_bytes","profile":PROFILE,
                   "refusal_object":refusal_object::refusal_object_in("record_bytes", forshor_schema::VerdictClass::Limit)})
        } else {
            session.check(&line)
        };
        if envelope_v2_mode {
            let b = envelope_v2::sniff_board(&line);
            let in_sha = digest(&line);
            let wrapped = if truncated {
                envelope_v2::limit_refusal_v2(&b, &session.edition, &in_sha, "record_bytes")
            } else {
                envelope_v2::wrap_value_v2(&reply, &b, &session.edition, &in_sha)
            };
            serde_json::to_writer(&mut output, &wrapped)?;
        } else {
            serde_json::to_writer(&mut output, &reply)?;
        }
        output.write_all(b"\n")?;
        output.flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod review_regressions {
    use super::*;

    #[test]
    fn provenance_and_catalog_overlay_and_stripped_boards_refused() {
        let ed = compute_edition();
        let prov = provenance_json(&ed);
        assert_eq!(prov["repo"], "https://github.com/zapatacomputing/ForShor-Rust");
        assert_eq!(prov["version"], FORSHOR_VERSION);
        assert_eq!(prov["edition"], ed);
        assert_eq!(prov["verus_crates"], 34);
        assert_eq!(prov["s5_kernels"], 6);
        assert_eq!(prov["boards"], 15);

        // Dynamic catalog overlay resolves new 40-hex phaseProductEntry without recompiling!
        let fake_id = "0123456789abcdef0123456789abcdef01234567";
        let overlay_raw = serde_json::to_vec(&json!([{
            "id": fake_id,
            "route": "band",
            "digest": "overlay-test",
            "methods": {"adder": "plain"},
            "qualification": "test",
            "request": {
                "mode": "PhaseProduct",
                "bands": [[1, 3, [[1, 1], [1, 2], [2, 1]]]],
                "exact_widths": true,
                "overflow": "grow"
            },
            "submitted": {},
            "prices": {"pp": {"Q": 4096, "base_T": 1000, "rotations": 0, "T": 1000}}
        }]))
        .unwrap();
        let (overlay_map, overlay_sha) = parse_catalog_overlay_bytes(&overlay_raw).unwrap();
        let mut sess = Session::new_with_cache(false, None, overlay_map, Some(&overlay_sha));
        assert_ne!(sess.edition, ed);
        let row = lookup_by_id(&sess.catalog_overlay, fake_id).unwrap();
        assert_eq!(row["id"], fake_id);

        // Unsupported / unknown board names MUST refuse with reason == "board"!
        for unknown in [
            "unknown_board",
            "unsupported_route",
            "legacy_removed_board",
            "unregistered_v0",
            "bogus_board",
        ] {
            let resp = sess.check(format!(r#"{{"board":"{unknown}"}}"#).as_bytes());
            assert_eq!(resp["ok"], false, "unsupported board `{unknown}` was not refused");
            assert_eq!(resp["reason"], "board", "unsupported board `{unknown}` wrong reason: {resp}");
        }

        // Compose emits Verus-checked circuit_ir!
        let comp_resp = sess.check(
            br#"{"board":"compose","contract_version":1,"modules":{"base":"leaf"},"use":{"default":"base"},"readout":"semiclassical","power_order":"descending","sizes":[{"n":128,"work":129,"rounds":31}]}"#,
        );
        assert_eq!(comp_resp["ok"], true, "{comp_resp}");
        assert_eq!(comp_resp["circuit_ir"]["schema_version"], "forshor.circuit_ir/v1");
        assert_eq!(comp_resp["circuit_ir"]["engine_id"], "forshor_rust_compose");
        assert_eq!(comp_resp["circuit_ir"]["ops"][0]["op_kind"], "ordered_two_ctrl_mod_step");
        assert_eq!(comp_resp["circuit_ir"]["ops"][1]["op_kind"], "semiclassical_qft");
    }

    #[test]
    fn refine_rejects_tampered_trace_and_verifies_valid_replay() {
        let base = json!({
            "board": "refine", "version": 1,
            "spec": {
                "x": [0, 1], "z": [2, 3], "x_reserve": [], "z_reserve": [],
                "calls": [{"provider": "ext_phase_arith", "direction": "forward", "control": null, "angle": [1, 4]}]
            }
        });
        let emitted = evaluate_refine_extended(&base).unwrap();
        assert_eq!(emitted["ok"], true);
        assert_eq!(emitted["verified_supplied_trace"], false);

        // Replay valid emitted trace -> ok=true, verified_supplied_trace=true
        let mut good_replay = base.clone();
        good_replay["trace"] = emitted["trace"].clone();
        let rep = evaluate_refine_extended(&good_replay).unwrap();
        assert_eq!(rep["ok"], true);
        assert_eq!(rep["verified_supplied_trace"], true);

        // Tampered bogus trace object -> refused Err("unknown_field")!
        let mut bad_obj = base.clone();
        bad_obj["trace"] = json!({"bogus": "TAMPERED_TRACE"});
        assert_eq!(evaluate_refine_extended(&bad_obj), Err("unknown_field"));

        // Tampered operations in otherwise valid envelope -> refused primitive_mismatch!
        let mut bad_ops = base.clone();
        let mut tr = emitted["trace"].clone();
        tr["blocks"][0]["operations"] = json!([]);
        bad_ops["trace"] = tr;
        let rep_bad = evaluate_refine_extended(&bad_ops).unwrap();
        assert_eq!(rep_bad["ok"], false);
        assert_eq!(rep_bad["reason"], "primitive_mismatch");

        // reference requests never route to evaluate_refine_extended
        assert!(!refine_uses_extended_provider(&json!({
            "board": "refine", "version": 1,
            "reference": {"modulus": 15, "base": 2, "h": 2, "providers": {"step1": "ext_phase_arith"}}
        })));
    }

    #[test]
    fn qft_and_comparator_strict_parsing_exact_rationals_and_pool_deduction() {
        // qft: reject bogus target, backend, max_error, and semiclassical cutoff/m
        assert_eq!(
            evaluate_qft_board(&json!({"board": "qft", "width": 32, "target": "bogus"})),
            Err("invalid_qft_target")
        );
        assert_eq!(
            evaluate_qft_board(&json!({"board": "qft", "width": 32, "backend": "bogus"})),
            Err("invalid_qft_backend")
        );
        assert_eq!(
            evaluate_qft_board(&json!({"board": "qft", "width": 32, "max_error": "bogus"})),
            Err("invalid_max_error")
        );
        assert_eq!(
            evaluate_qft_board(&json!({"board": "qft", "width": 32, "readout": "semiclassical", "cutoff": 16})),
            Err("semiclassical_disallows_aqft_params")
        );

        // qft: fallback emits pure ASCII integer rate_num / T_num (ZERO decimal points!)
        let fb = evaluate_qft_board(&json!({
            "board": "qft", "width": 32, "driver": "classic", "m": 16, "synthesis": "fallback"
        }))
        .unwrap();
        assert_eq!(fb["ok"], true);
        assert!(fb["rate_num"].as_str().unwrap().bytes().all(|b| b.is_ascii_digit()));
        assert!(fb["T_num"].as_str().unwrap().bytes().all(|b| b.is_ascii_digit()));

        // qft: multi-element widths SUM tail_error_bound instead of overwriting!
        let one = evaluate_qft_board(&json!({"board": "qft", "widths": [16], "driver": "classic", "m": 8})).unwrap();
        let two = evaluate_qft_board(&json!({"board": "qft", "widths": [16, 16], "driver": "classic", "m": 8})).unwrap();
        let parse_r = |s: &str| {
            let (n, d) = s.split_once('/').unwrap();
            forshor_schema::BigRat::parse_str_pair(n, d).unwrap()
        };
        let r1 = parse_r(one["tail_error_bound"].as_str().unwrap());
        let r2 = parse_r(two["tail_error_bound"].as_str().unwrap());
        assert_eq!(r2, r1.add(&r1));

        // comparator: HRS omission_ppb > delta/2 refuses transform_pool_exhausted!
        let mut prod = forshor_product::Session::default();
        let exh = evaluate_comparator_board(
            &json!({
                "board": "comparator", "kind": "hrs", "n": 2048, "work": 2347, "rounds": 1,
                "cuts": {"wide": {"cut": "truncated", "t": 32}}, "delta": "1e-7"
            }),
            &mut prod,
        );
        assert_eq!(exh, Err("transform_pool_exhausted"));
    }

    #[test]
    fn catalog_207_entries_and_runtime_catalog_overlay() {
        // Every historical submission in the catalogue resolves natively via by_id.
        for id in [
            "519c77bc09f4edb32001ca626f83ced8c895c09e",
            "1f80eac340abf0a93049949223e449157a4923f0",
            "8bf4ee8f1c4463116a56015c75f657f551664c9f",
            "67ce04c6c1f78e299902904a8f2642865d9b3c22",
            "a8d83fa7c5d6443ce18b4aad1aceb89bea8da111",
            "8e96e12ee88b3f46d440af4b3a6a05bab4fee4c1",
            "5f7edd5bafc3360b081c3287adff78557bd5a716",
        ] {
            let row = by_id(id).unwrap_or_else(|e| panic!("missing catalog id {id}: {e}"));
            assert_eq!(row["id"], id);
        }

        // Ancilla-free (shave) Cuccaro row charges +1 clean helper qubit at its dirty-target
        // Toffoli sites where no idle clean qubit exists (pp Q 4096 -> 4097; full coherent Q
        // 12891 registers + 3 peak_extra = 12894 at 2n = 4096 rounds, as the 3-qubit template
        // phase covers the 2+1 Fourier/adder peak), while grow-route Cuccaro rows with idle clean
        // qubits keep ΔQ = 0.
        {
            let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);
            let shave_req = json!({
                "mode": "PhaseProduct",
                "bands": [{
                    "threshold": 81,
                    "k": 3,
                    "points": [[false, 0], [false, 1], [true, 0], [false, -1], [false, -2]],
                    "ops": [
                        [4, 0], [3, 0, 1, 0, 0], [3, 0, 2, 0, 0], [4, 0],
                        [3, 0, 2, 1, 0], [3, 0, 1, 1, 0], [4, 2], [3, 0, 1, 1, 0],
                        [3, 0, 2, 0, 0], [4, 0], [3, 0, 2, 1, 0], [3, 0, 1, 0, 0],
                        [3, 0, 1, 1, 1], [3, 0, 2, 0, 2], [4, 0], [3, 0, 2, 1, 2],
                        [3, 0, 1, 0, 1]
                    ]
                }],
                "exact_widths": true,
                "overflow": "shave",
                "scratch_negation": false
            });
            let pp_out = sess.check(&bytes(&json!({
                "board": "pp",
                "request": shave_req,
                "submitted": {},
            })));
            assert_eq!(pp_out["ok"], true, "shave pp: {pp_out}");
            assert_eq!(pp_out["bill"]["Q"], 4097);
            assert_eq!(pp_out["bill"]["base"], 697728u64);
            let pp_t = pp_out["bill"]["T"].as_f64().unwrap();
            let exp_pp_t = 284352171.1491191f64;
            assert!((pp_t - exp_pp_t).abs() / exp_pp_t <= 1e-12, "pp T changed: {pp_t} vs {exp_pp_t}");

            let full_out = sess.check(&bytes(&json!({
                "board": "full",
                "request": shave_req,
                "submitted": {"submitted_readout": "coherent"},
                "experiment": true,
            })));
            assert_eq!(full_out["ok"], true, "shave full: {full_out}");
            assert_eq!(full_out["bill"]["registers"], 12891);
            assert_eq!(full_out["bill"]["peak_extra"], 3);
            assert_eq!(full_out["bill"]["Q"], 12894);
            assert_eq!(full_out["bill"]["base_T"], 186372483584u64);
            assert_eq!(full_out["bill"]["rotations"], 358270388612u64);
            assert_eq!(full_out["bill"]["T"].as_f64().unwrap().to_bits(), 51200600842367.98f64.to_bits());

            // Grow-route Cuccaro row with idle clean workspace keeps ΔQ = 0 (4454).
            let grow_row = by_id("1f05d77cfbd3406be8d3547e9b6b1a7bb8faa360").unwrap();
            let grow_req = set_identity(&grow_row).unwrap();
            let grow_pp = sess.check(&bytes(&json!({
                "board": "pp",
                "request": grow_req,
                "submitted": {},
            })));
            assert_eq!(grow_pp["ok"], true, "grow pp: {grow_pp}");
            assert_eq!(grow_pp["bill"]["Q"], 4454);
        }

        // Archived full-board entries with literal phaseProductEntry succeed with exact Q, T.
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);
        for (id, exp_q, exp_t) in [
            ("a8d83fa7c5d6443ce18b4aad1aceb89bea8da111", 9346u64, 640336263763.5514f64),
            ("5f7edd5bafc3360b081c3287adff78557bd5a716", 9346u64, 635866247402.1423f64),
        ] {
            let row = by_id(id).unwrap();
            let mut req = set_identity(&row).unwrap();
            // v1.0.2 prices; T is the Gidney-adder T, Q may only grow (v1.1.0
            // charges each leaf and adder its circuit's qubits).
            req["adder"] = json!("gidney");
            let msg = json!({
                "board": "full",
                "request": req,
                "submitted": row["submitted"],
                "phaseProductEntry": row["parent"],
            });
            let out = sess.check(&bytes(&msg));
            assert_eq!(out["ok"], true, "{id}: {out}");
            assert!(out["bill"]["Q"].as_u64().unwrap() >= exp_q);
            let t = out["bill"]["T"].as_f64().unwrap();
            assert!((t - exp_t).abs() / exp_t <= 1e-12, "{id}: got T={t} != {exp_t}");

            // Explicit "delta": "1e-2" produces 100% bit-identical (Q, T)!
            let mut msg_exp = msg.clone();
            msg_exp["delta"] = json!("1e-2");
            let out_exp = sess.check(&bytes(&msg_exp));
            assert_eq!(out_exp["ok"], true, "{id} explicit 1e-2: {out_exp}");
            assert_eq!(out_exp["bill"]["Q"], out["bill"]["Q"]);
            assert_eq!(out_exp["bill"]["T"].as_f64().unwrap().to_bits(), t.to_bits());
        }

        // Runtime `--catalog` overlay resolves future PRs without recompiling & rejects malformed overlays!
        let future_id = "ffffffffffffffffffffffffffffffffffffffff";
        let sample = by_id("67ce04c6c1f78e299902904a8f2642865d9b3c22").unwrap();
        let mut future_row = sample.clone();
        future_row["id"] = json!(future_id);
        let (overlay_map, _sha) = parse_catalog_overlay_bytes(&bytes(&json!([future_row]))).unwrap();
        assert_eq!(lookup_by_id(&BTreeMap::new(), future_id), Err("unknown_head"));
        let resolved = lookup_by_id(&overlay_map, future_id).unwrap();
        assert_eq!(resolved["id"], future_id);
        // Compiled-in entries still resolve alongside overlay!
        assert!(lookup_by_id(&overlay_map, "67ce04c6c1f78e299902904a8f2642865d9b3c22").is_ok());
        // Negative controls on overlay parser
        assert!(parse_catalog_overlay_bytes(b"123").is_err());
        assert!(parse_catalog_overlay_bytes(b"[{\"id\":\"BAD\",\"request\":{}}]").is_err());
        assert!(parse_catalog_overlay_bytes(&bytes(&json!([future_row, future_row]))).is_err());
    }

    #[test]
    fn live_session_explicit_1e2_and_catalytic_b2_all_4_deltas() {
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);

        // Explicit "delta": "1e-2" == omitted across archived submissions.
        for (id, board) in [
            ("bcea0edb57ae79a78dbdb5715641fe84a6bf6c07", "full"),
            ("a6c11c7e3091b1460646f4387327692e5f56453c", "full"),
            ("9331f8d3f47485fb3bcc0115f69e8a979e8d5586", "pp"),
            ("9331f8d3f47485fb3bcc0115f69e8a979e8d5586", "full"),
            ("e90b15ac514107f15e7463a464c61355f1b0f334", "full"),
            ("a96da107b1fc4375906777b511faa76f997545fc", "pp"),
            ("a96da107b1fc4375906777b511faa76f997545fc", "full"),
            ("b889b62a29e56f981aa6e4c879b1bc7c82dfd180", "full"),
            ("0370117e0109e17b5926fe5476c3f5556f1fd235", "full"),
        ] {
            let row = by_id(id).unwrap();
            let req = set_identity(&row).unwrap();
            let sub = if board == "full" {
                row["submitted"].clone()
            } else {
                product_options(&row["submitted"])
            };
            let mut msg = json!({"board": board, "request": req, "submitted": sub});
            if board == "full" {
                if let Some(p) = row["parent"].as_str() {
                    msg["phaseProductEntry"] = json!(p);
                } else {
                    msg["experiment"] = json!(true);
                }
            }
            let r_def = sess.check(&bytes(&msg));
            assert_eq!(r_def["ok"], true, "{id} {board} default: {r_def}");
            let mut msg_1e2 = msg.clone();
            msg_1e2["delta"] = json!("1e-2");
            let r_exp = sess.check(&bytes(&msg_1e2));
            assert_eq!(r_exp["ok"], true, "{id} {board} explicit 1e-2: {r_exp}");
            assert_eq!(r_exp["bill"]["Q"], r_def["bill"]["Q"], "{id} {board} Q mismatch");
            assert_eq!(
                r_exp["bill"]["T"].as_f64().unwrap().to_bits(),
                r_def["bill"]["T"].as_f64().unwrap().to_bits(),
                "{id} {board} T not bit-identical"
            );
        }

        // Archived catalytic-b2 entries (9331f8d3 pp & full, e90b15ac full) match across all 4 deltas.
        let b2_cases: &[(&str, &str, &[(&str, u64, f64)])] = &[
            (
                "9331f8d3f47485fb3bcc0115f69e8a979e8d5586",
                "pp",
                &[
                    ("1e-2", 4833, 26478500.0),
                    ("3e-4", 4838, 28729080.0),
                    ("1e-4", 4839, 29179226.0),
                    ("1e-6", 4846, 32330277.0),
                ],
            ),
            (
                "9331f8d3f47485fb3bcc0115f69e8a979e8d5586",
                "full",
                &[
                    ("1e-2", 13384, 4131963069966.2246),
                    ("3e-4", 13394, 4399664790320.559),
                    ("1e-4", 13396, 4453205134493.23),
                    ("1e-6", 13410, 4827987543238.332),
                ],
            ),
            (
                "e90b15ac514107f15e7463a464c61355f1b0f334",
                "full",
                &[
                    ("1e-2", 9292, 4185377633547.093),
                    ("3e-4", 9302, 4453071122899.709),
                    ("1e-4", 9304, 4506609828091.3955),
                    ("1e-6", 9318, 4881380707909.805),
                ],
            ),
        ];
        // v1.1.0: these are the v1.0.2 prices. Under the Gidney adder (the
        // adder v1.0.2 priced T with) T must be unchanged to 1e-12; Q may only
        // grow, because v1.1.0 charges each leaf and adder the qubits its own
        // circuit holds.
        for &(id, board, panels) in b2_cases {
            let row = by_id(id).unwrap();
            let mut req = set_identity(&row).unwrap();
            req["adder"] = json!("gidney");
            let sub = if board == "full" {
                row["submitted"].clone()
            } else {
                product_options(&row["submitted"])
            };
            for &(dk, exp_q, exp_t) in panels {
                let mut msg = json!({"board": board, "request": req, "submitted": sub, "delta": dk});
                if board == "full" {
                    if let Some(p) = row["parent"].as_str() {
                        msg["phaseProductEntry"] = json!(p);
                    } else {
                        msg["experiment"] = json!(true);
                    }
                }
                let out = sess.check(&bytes(&msg));
                assert_eq!(out["ok"], true, "{id} {board} {dk}: {out}");
                assert!(out["bill"]["Q"].as_u64().unwrap() >= exp_q, "{id} {board} {dk} Q");
                let t = out["bill"]["T"].as_f64().unwrap();
                assert!(
                    (t - exp_t).abs() / exp_t <= 1e-12,
                    "{id} {board} {dk}: got T={t} != {exp_t}"
                );
            }
        }
    }

    #[test]
    fn comp_plan_rotation_pricing_bypasses_refused() {
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);
        let cases: &[(&str, Value)] = &[
            (
                "E:rot-pricing-turn-coverage",
                json!({
                    "board": "comp_plan", "action": "evaluate_qft_readout",
                    "widths": [16], "measured": true,
                    "rotation_pricing": {"mode": "per_turn_exact_angle", "turn_denominators": [1, 2, 4]},
                    "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S5"
                }),
            ),
            (
                "E:rot-pricing-zero-t",
                json!({
                    "board": "comp_plan", "action": "evaluate_qft_readout",
                    "widths": [6], "measured": true,
                    "rotation_pricing": {"mode": "per_turn_exact_angle", "turn_denominators": [1, 2, 4]},
                    "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S5"
                }),
            ),
            (
                "E:mixed-rounding-precision",
                json!({
                    "board": "comp_plan", "action": "evaluate_qft_readout",
                    "widths": [16], "measured": true,
                    "rotation_pricing": {"mode": "mixed_rounding_b1", "precision_bits": 1, "catalyst_bits": 64, "fresh_rng": true},
                    "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S5"
                }),
            ),
            (
                "E:mixed-rounding-eps",
                json!({
                    "board": "comp_plan", "action": "evaluate_qft_readout",
                    "widths": [16], "measured": true,
                    "rotation_pricing": {"mode": "mixed_rounding_b1", "precision_bits": 10, "catalyst_bits": 64, "fresh_rng": true},
                    "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S5"
                }),
            ),
            (
                "E:seed-not-fresh",
                json!({
                    "board": "comp_plan", "action": "evaluate_qft_readout",
                    "widths": [16], "measured": true,
                    "rotation_pricing": {"mode": "mixed_rounding_b1", "precision_bits": 23, "catalyst_bits": 23, "fresh_rng": false},
                    "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S4"
                }),
            ),
            (
                "E:unpinned-rotation-bundle",
                json!({
                    "board": "comp_plan", "action": "evaluate_qft_readout",
                    "widths": [16], "measured": true,
                    "rotation_pricing": {
                        "mode": "pp_class_bundle_v1",
                        "bundle_sha256": "0000000000000000000000000000000000000000000000000000000000000000",
                        "angle_classes": 1,
                        "mean_t_per_rot_milli": 1000
                    },
                    "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S5"
                }),
            ),
            (
                "E:pp-bundle-domain",
                json!({
                    "board": "comp_plan", "action": "evaluate_qft_readout",
                    "widths": [16], "measured": true,
                    "rotation_pricing": {
                        "mode": "pp_class_bundle_v1",
                        "bundle_sha256": "a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4",
                        "angle_classes": 22,
                        "mean_t_per_rot_milli": 24332
                    },
                    "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S5"
                }),
            ),
            (
                "E:assurance-promotion",
                json!({
                    "board": "comp_plan", "action": "evaluate_qft_readout",
                    "widths": [16], "measured": true,
                    "rotation_pricing": {
                        "mode": "pp_class_bundle_v1",
                        "bundle_sha256": "a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4",
                        "angle_classes": 22,
                        "mean_t_per_rot_milli": 24332
                    },
                    "eps_num": "1", "eps_den": "1000000000000", "claimed_assurance": "S5"
                }),
            ),
        ];
        for (exp_code, req) in cases {
            let out = sess.check(&bytes(req));
            assert_eq!(out["ok"], false, "expected refusal {exp_code}, got {out}");
            assert_eq!(out["reason"], *exp_code, "wrong refusal code for {req}: {out}");
        }
    }

    #[test]
    fn rotation_pricing_catalog_qft_and_envelope_assurance_regressions() {
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);

        // exact_certified_words exact_t_per_rot=1 at eps=2^-42 -> E:rot-pricing-rate-floor.
        let h1 = sess.check(&bytes(&json!({
            "board": "comp_plan", "action": "evaluate_qft_readout",
            "widths": [16], "measured": true,
            "rotation_pricing": {"mode": "exact_certified_words", "exact_t_per_rot": 1},
            "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S5"
        })));
        assert_eq!(h1["ok"], false, "rate-floor: {h1}");
        assert_eq!(h1["reason"], "E:rot-pricing-rate-floor", "rate-floor: {h1}");

        // unpinned exact_certified_words with realistic rate claiming S5 -> E:assurance-promotion (capped at S4).
        let h1_s5 = sess.check(&bytes(&json!({
            "board": "comp_plan", "action": "evaluate_qft_readout",
            "widths": [16], "measured": true,
            "rotation_pricing": {"mode": "exact_certified_words", "exact_t_per_rot": 130},
            "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S5"
        })));
        assert_eq!(h1_s5["ok"], false, "unpinned S5: {h1_s5}");
        assert_eq!(h1_s5["reason"], "E:assurance-promotion", "unpinned S5: {h1_s5}");
        let h1_s4 = sess.check(&bytes(&json!({
            "board": "comp_plan", "action": "evaluate_qft_readout",
            "widths": [16], "measured": true,
            "rotation_pricing": {"mode": "exact_certified_words", "exact_t_per_rot": 130},
            "eps_num": "1", "eps_den": "4398046511104", "claimed_assurance": "S4"
        })));
        assert_eq!(h1_s4["ok"], true, "unpinned S4: {h1_s4}");
        assert_eq!(h1_s4["assurance_grade"], "S4");

        // comp_plan deferred_unpriced with rotations > 0 refuses S5/S4/S3, accepts S2 with cost_basis=MODEL.
        let h2_qft = sess.check(&bytes(&json!({
            "board": "comp_plan", "action": "evaluate_qft_readout",
            "widths": [16], "measured": true,
            "rotation_pricing": {"mode": "deferred_unpriced"},
            "eps_num": "1", "eps_den": "1000000", "claimed_assurance": "S5"
        })));
        assert_eq!(h2_qft["ok"], false, "deferred qft: {h2_qft}");
        assert_eq!(h2_qft["reason"], "E:assurance-promotion", "deferred qft: {h2_qft}");

        // Full CompPlanIR with DeferredUnpriced / MixedRoundingB1 and rotations > 0
        fn strip_nulls(v: &mut Value) {
            match v {
                Value::Object(m) => {
                    m.retain(|_, val| !val.is_null());
                    for val in m.values_mut() {
                        strip_nulls(val);
                    }
                }
                Value::Array(a) => {
                    for val in a.iter_mut() {
                        strip_nulls(val);
                    }
                }
                _ => {}
            }
        }
        let make_cp = |pricing: forshor_schema::RotationPricingMode,
                       claimed: forshor_schema::AssuranceGrade,
                       eps_den: &str| {
            use forshor_schema::*;
            let pin = RegisterPin {
                name: "x".into(),
                encoding: RegisterEncoding::Unsigned { width: 16 },
                width: 16,
                polarity: WirePolarity::InPlace,
            };
            let ty = SubroutineTy {
                domain: RegisterSig { pins: vec![pin.clone()] },
                codomain: RegisterSig { pins: vec![pin] },
                context: ContextAlgebra {
                    supports_coherent_control: true,
                    global_phase_exact: true,
                    supports_adjoint: true,
                    uses_midcircuit_mx: false,
                    phase_verifier: PhaseVerifierKind::None,
                },
                ancilla: AncillaDiscipline {
                    clean_peak: 0,
                    clean_disjoint: 0,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: 0,
                    restoration_verified: true,
                },
                error: ErrorChannel {
                    rot_count: 100,
                    ..ErrorChannel::exact_zero()
                },
                cost: CostAlgebra {
                    and_pairs: 10,
                    toffoli_ccx: 0,
                    t_single: 0,
                    rotations: 100,
                    t_rot_num: "0".into(),
                    t_rot_den: "1".into(),
                    clifford_1q: 0,
                    clifford_2q: 0,
                    meas_mx: 0,
                    live_q: 16,
                    disjoint_q: 16,
                    forward_extent_q: 16,
                    c_post: "UNPRICED".into(),
                    bases: MetricBasisVec::exact_all_cpost_unpriced(),
                },
                cert: AssuranceCert {
                    grade: AssuranceGrade::S5,
                    ceiling: AssuranceGrade::S5,
                    used_fallback: false,
                    kernel_crate: "rns_arith_s5_core".into(),
                    binding_sha256: "a".repeat(64),
                },
            };
            let ir = CompPlanIR {
                schema: COMP_PLAN_SCHEMA.into(),
                plan_id: "comp_plan_regression".into(),
                algorithm: "shor".into(),
                allow_torus_encoding: true,
                toffoli_to_t: 4,
                rotation_pricing: pricing,
                rot_eps_num: "1".into(),
                rot_eps_den: eps_den.into(),
                env: BTreeMap::new(),
                claimed_assurance: claimed,
                root: CompNode::Leaf {
                    id: "rot_leaf".into(),
                    provider_id: "test/rot_leaf@1.0".into(),
                    variant: "default".into(),
                    params: BTreeMap::new(),
                    wires: vec![WireBinding {
                        wire: "x".into(),
                        encoding: RegisterEncoding::Unsigned { width: 16 },
                        width: 16,
                        polarity: WirePolarity::InPlace,
                    }],
                    ty,
                    sym_cost: SymCostSpec {
                        ands: SymExpr::c(10),
                        toffoli: SymExpr::c(0),
                        rotations: SymExpr::c(100),
                        live_q: SymExpr::c(16),
                        disjoint_q: SymExpr::c(16),
                        clifford_1q: None,
                        clifford_2q: None,
                        meas_mx: None,
                    },
                    has_normalizer: false,
                    fixed_torus_unit: false,
                    controlled_t_delta: None,
                    pre_controlled: false,
                    rotation_gate: Default::default(),
                },
            };
            let mut v = serde_json::to_value(&ir).unwrap();
            strip_nulls(&mut v);
            v.as_object_mut().unwrap().insert("board".into(), json!("comp_plan"));
            v
        };
        let h2_cp_s5 = sess.check(&bytes(&make_cp(
            forshor_schema::RotationPricingMode::DeferredUnpriced,
            forshor_schema::AssuranceGrade::S5,
            "1000000",
        )));
        assert_eq!(h2_cp_s5["ok"], false, "deferred comp_plan S5: {h2_cp_s5}");
        assert_eq!(h2_cp_s5["reason"], "E:assurance-promotion");
        let h2_cp_s2 = sess.check(&bytes(&make_cp(
            forshor_schema::RotationPricingMode::DeferredUnpriced,
            forshor_schema::AssuranceGrade::S2,
            "1000000",
        )));
        assert_eq!(h2_cp_s2["ok"], true, "deferred comp_plan S2: {h2_cp_s2}");
        assert_eq!(h2_cp_s2["cost_basis"], "MODEL");
        assert_eq!(h2_cp_s2["assurance_grade"], "S2");
        assert_eq!(h2_cp_s2["max_assurance"], "S2");

        // mixed_rounding_b1 turns every rotation into one site kick: the site law's resident
        // catalyst wires and its transient carries go into live_q, disjoint_q and the ancilla census.
        let h3_mr = sess.check(&bytes(&make_cp(
            forshor_schema::RotationPricingMode::MixedRoundingB1 {
                precision_bits: 24,
                catalyst_bits: 24,
                fresh_rng: true,
            },
            forshor_schema::AssuranceGrade::S4,
            "1000000000000",
        )));
        assert_eq!(h3_mr["ok"], true, "mixed_rounding catalyst: {h3_mr}");
        let (site_ands, site_t, resident, transient) = tariffs::load_free_site(24, true).unwrap();
        let cp = &h3_mr["report"]["compiled_ty"];
        assert_eq!(cp["ancilla"]["catalytic_resident"], resident);
        assert_eq!(cp["ancilla"]["clean_peak"], transient);
        assert_eq!(cp["cost"]["live_q"], 16 + resident + transient);
        assert_eq!(cp["cost"]["disjoint_q"], 16 + resident + transient);
        assert_eq!(h3_mr["report"]["rotation_price"]["per_rot_t_num"], site_t.to_string());
        assert_eq!(h3_mr["report"]["rotation_price"]["per_rot_t_den"], "1");

        // The same site on the compose path (`load_free_leaf_p`, same 24-bit catalyst): the same
        // T and ANDs per site, and the same resident + transient qubits on top of the product.
        let lf_row = by_id("67ce04c6c1f78e299902904a8f2642865d9b3c22").unwrap();
        let lf = sess.check(&bytes(&json!({
            "board": "pp",
            "request": set_identity(&lf_row).unwrap(),
            "submitted": {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "load_free_leaf_p",
                          "catalyst_bits": 24, "mixed_rounding": true, "fresh_rng": true}}
        })));
        assert_eq!(lf["ok"], true, "load_free compose: {lf}");
        let lf_ev = &lf["bill"]["attribution"]["leaf"];
        assert_eq!(lf_ev["t_per_site"], site_t);
        assert_eq!(lf_ev["kick_ands_per_site"], site_ands);
        let lf_extra = lf["bill"]["Q"].as_u64().unwrap() - lf["bill"]["attribution"]["product"]["Q"].as_u64().unwrap();
        assert_eq!(lf_extra, cp["cost"]["live_q"].as_u64().unwrap() - 16);

        // --catalog rejects builtin head shadowing, duplicate keys, and $serde_json::private::*.
        let builtin_id = "67ce04c6c1f78e299902904a8f2642865d9b3c22";
        let builtin_row = by_id(builtin_id).unwrap();
        let shadow_err = parse_catalog_overlay_bytes(&bytes(&json!([builtin_row]))).unwrap_err();
        assert!(shadow_err.contains("catalog_shadows_builtin_head"), "catalog shadow: {shadow_err}");
        // Even if an overlay map manually contains a builtin id, lookup_by_id MUST return builtin!
        let mut forged_overlay = BTreeMap::new();
        forged_overlay.insert(builtin_id.to_string(), json!({"id": builtin_id, "forged": true}));
        let resolved = lookup_by_id(&forged_overlay, builtin_id).unwrap();
        assert!(resolved.get("forged").is_none(), "catalog precedence failed");
        // Duplicate keys and $serde_json::private::* rejected in --catalog!
        assert!(parse_catalog_overlay_bytes(
            br#"[{"id":"ffffffffffffffffffffffffffffffffffffffff","id":"ffffffffffffffffffffffffffffffffffffffff","request":{}}]"#
        ).is_err());
        assert!(parse_catalog_overlay_bytes(
            br#"[{"id":"ffffffffffffffffffffffffffffffffffffffff","request":{"$serde_json::private::Number":"1"}}]"#
        ).is_err());

        // qft board enforces max_error when width > 4096.
        assert_eq!(
            evaluate_qft_board(&json!({
                "board": "qft", "width": 8192, "driver": "classic", "m": 4, "max_error": "1e-12"
            })),
            Err("transform_ceiling")
        );
        assert_eq!(
            evaluate_qft_board(&json!({
                "board": "qft", "width": 8192, "driver": "directCT", "t": 4, "max_error": "1e-12"
            })),
            Err("transform_ceiling")
        );
        assert!(evaluate_qft_board(&json!({
            "board": "qft", "width": 8192, "driver": "classic", "m": 64, "max_error": "1e-12"
        }))
        .is_ok());

        // envelope_v2 caps fallback/expected and shave bills at S2 / MODEL / used_fallback=true.
        let pp_row = by_id("67ce04c6c1f78e299902904a8f2642865d9b3c22").unwrap();
        let pp_req = set_identity(&pp_row).unwrap();
        let fb_raw = sess.check(&bytes(&json!({
            "board": "pp",
            "request": pp_req,
            "submitted": {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "rotations", "method": "mixed_fallback"}}
        })));
        assert_eq!(fb_raw["ok"], true, "fallback raw: {fb_raw}");
        let fb_env = envelope_v2::wrap_value_v2(&fb_raw, "pp", &sess.edition, &"0".repeat(64));
        assert_eq!(fb_env["used_fallback"], true, "fallback env: {fb_env}");
        assert_eq!(fb_env["assurance_grade"], "S2", "fallback env: {fb_env}");
        assert_eq!(fb_env["cost_basis"], "MODEL", "fallback env: {fb_env}");

        let mut shave_req = pp_req.clone();
        shave_req.as_object_mut().unwrap().remove("sliced_add");
        shave_req["overflow"] = json!("shave");
        let sh_raw = sess.check(&bytes(&json!({"board": "pp", "request": shave_req, "submitted": {}})));
        assert_eq!(sh_raw["ok"], true, "shave raw: {sh_raw}");
        let sh_env = envelope_v2::wrap_value_v2(&sh_raw, "pp", &sess.edition, &"0".repeat(64));
        assert_eq!(sh_env["used_fallback"], true, "shave env: {sh_env}");
        assert_eq!(sh_env["assurance_grade"], "S2", "shave env: {sh_env}");
        assert_eq!(sh_env["cost_basis"], "MODEL", "shave env: {sh_env}");

        // Normal certified pp remains S5 / FIT / used_fallback=false!
        let ok_raw = sess.check(&bytes(&json!({"board": "pp", "request": pp_req, "submitted": {}})));
        assert_eq!(ok_raw["ok"], true);
        let ok_env = envelope_v2::wrap_value_v2(&ok_raw, "pp", &sess.edition, &"0".repeat(64));
        assert_eq!(ok_env["used_fallback"], false);
        assert_eq!(ok_env["assurance_grade"], "S5");
        assert_eq!(ok_env["cost_basis"], "FIT");
    }

    #[test]
    fn submission_schema_v1_piped_and_fail_closed() {
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);
        let pp_row = by_id("67ce04c6c1f78e299902904a8f2642865d9b3c22").unwrap();
        let pp_req = set_identity(&pp_row).unwrap();
        let ptp_row = by_id("da980ba765b9d0d680e49a10240df426cc31de4e").unwrap();
        let ptp_req = set_identity(&ptp_row).unwrap();

        // Positive controls: `"schema": "forshor-rust.submission/v1"` on pp, ptp, full
        // matches omitted-schema bills identically!
        for (board, base_msg) in [
            ("pp", json!({"board": "pp", "request": pp_req, "submitted": {}})),
            ("ptp", json!({"board": "ptp", "request": ptp_req, "submitted": {}})),
            (
                "full",
                json!({"board": "full", "request": pp_req, "submitted": {}, "experiment": true}),
            ),
        ] {
            let plain = sess.check(&bytes(&base_msg));
            assert_eq!(plain["ok"], true, "{board} plain: {plain}");
            let mut with_schema = base_msg.clone();
            with_schema["schema"] = json!("forshor-rust.submission/v1");
            let wrapped = sess.check(&bytes(&with_schema));
            assert_eq!(wrapped["ok"], true, "{board} wrapped: {wrapped}");
            assert_eq!(wrapped["bill"]["Q"], plain["bill"]["Q"], "{board} Q");
            assert_eq!(
                wrapped["bill"]["T"].as_f64().unwrap().to_bits(),
                plain["bill"]["T"].as_f64().unwrap().to_bits(),
                "{board} T"
            );
            assert_eq!(wrapped["binding_sha256"], plain["binding_sha256"], "{board} binding");

            // Pretty-printed multi-line Submission/policy.json parses cleanly as one record!
            let pretty = format!("{}\n", serde_json::to_string_pretty(&with_schema).unwrap());
            let mut cursor = io::Cursor::new(pretty.as_bytes());
            let (rec, trunc) = read_next_json_record(&mut cursor, LIMIT).unwrap().unwrap();
            assert!(!trunc);
            assert!(read_next_json_record(&mut cursor, LIMIT).unwrap().is_none());
            let from_pretty = sess.check(&rec);
            assert_eq!(from_pretty["ok"], true, "{board} pretty: {from_pretty}");
            assert_eq!(from_pretty["binding_sha256"], plain["binding_sha256"]);
        }

        // Batched single-line JSONL still emits one record per line!
        let batch = b"{\"board\":\"cache_stats\"}\n{\"board\":\"capabilities_v2\"}\n";
        let mut bcur = io::Cursor::new(batch.as_slice());
        let r1 = read_next_json_record(&mut bcur, LIMIT).unwrap().unwrap();
        let r2 = read_next_json_record(&mut bcur, LIMIT).unwrap().unwrap();
        assert!(!r1.1 && !r2.1);
        assert!(read_next_json_record(&mut bcur, LIMIT).unwrap().is_none());
        assert_eq!(sess.check(&r1.0)["board"], "cache_stats");
        assert_eq!(sess.check(&r2.0)["board"], "capabilities_v2");

        // Negative controls: wrong schema string, empty string, non-string, and wrong boards!
        for bad_val in [json!("forshor-rust.submission/v2"), json!(""), json!(1), json!(true), json!({}), json!([])] {
            let resp = sess.check(&bytes(&json!({
                "schema": bad_val,
                "board": "pp",
                "request": pp_req,
                "submitted": {}
            })));
            assert_eq!(resp["ok"], false, "bad schema {bad_val} accepted: {resp}");
            assert_eq!(resp["reason"], "unsupported_submission_schema");
            assert_eq!(resp["refusal"]["code"], "E:unsupported-submission-schema");
        }
        for wrong_board_msg in [
            json!({"schema": "forshor-rust.submission/v1", "board": "qft", "width": 16}),
            json!({"schema": "forshor-rust.submission/v1", "board": "cache_stats"}),
            json!({"schema": "forshor-rust.submission/v1", "board": "capabilities_v2"}),
            json!({"schema": "forshor-rust.submission/v1", "board": "comp_plan", "action": "evaluate_qft_readout", "widths": [16], "measured": true}),
        ] {
            let resp = sess.check(&bytes(&wrong_board_msg));
            assert_eq!(resp["ok"], false, "wrong board accepted schema: {wrong_board_msg} -> {resp}");
        }
    }

    #[test]
    fn native_toom_cook_arity_k24_and_k64_without_inv_cert() {
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);
        let build_dyadic_band = |k: usize, threshold: u64| -> Value {
            let needed = 2 * k - 1;
            let mut pts: Vec<(bool, i64)> = Vec::with_capacity(needed);
            pts.push((false, 0));
            pts.push((true, 0));
            pts.push((false, 1));
            pts.push((false, -1));
            let mut e = 1u32;
            while pts.len() < needed {
                let p = 1i64 << e;
                for cand in [(false, p), (false, -p), (true, p), (true, -p)] {
                    if pts.len() < needed {
                        pts.push(cand);
                    }
                }
                e += 1;
            }
            let mut ops: Vec<Vec<u32>> = Vec::new();
            for &(recip, z) in &pts {
                let dest = if recip { k - 1 } else { 0 };
                let mut undo: Vec<Vec<u32>> = Vec::new();
                if z != 0 {
                    let sh_step = z.unsigned_abs().trailing_zeros();
                    let neg_base = z < 0;
                    for i in 0..k {
                        let col = if recip { k - 1 - i } else { i };
                        if col == dest {
                            continue;
                        }
                        let sh = (i as u32) * sh_step;
                        let is_sub = neg_base && (i % 2 == 1);
                        ops.push(vec![3, dest as u32, col as u32, u32::from(is_sub), sh]);
                        undo.push(vec![3, dest as u32, col as u32, u32::from(!is_sub), sh]);
                    }
                }
                ops.push(vec![4, dest as u32]);
                while let Some(rev) = undo.pop() {
                    ops.push(rev);
                }
            }
            let pts_json: Vec<Value> = pts.iter().map(|&(r, v)| json!([r, v])).collect();
            json!({
                "threshold": threshold,
                "k": k,
                "points": pts_json,
                "ops": ops,
            })
        };

        // Native k = 12 (23-point non-dyadic PP, |z| <= 6 so z^11 fits i64 column_check)
        // WITHOUT inv_cert passes on BOTH pp and full with verified_matrix_and_columns!
        let pts12: [(bool, i64); 23] = [
            (false, 0), (true, 0), (false, 1), (false, -1),
            (false, 2), (false, -2), (true, 2), (true, -2),
            (false, 3), (false, -3), (true, 3), (true, -3),
            (false, 4), (false, -4), (true, 4), (true, -4),
            (false, 5), (false, -5), (true, 5), (true, -5),
            (false, 6), (false, -6), (true, 6),
        ];
        let mut ops12: Vec<Vec<u32>> = Vec::new();
        for &(recip, z) in &pts12 {
            let mut row = Vec::with_capacity(12);
            let mut pow = 1i128;
            for _ in 0..12 {
                row.push(pow);
                pow *= i128::from(z);
            }
            if recip {
                row.reverse();
            }
            let dest = if recip { 11 } else { 0 };
            let mut undo: Vec<Vec<u32>> = Vec::new();
            for (j, &c) in row.iter().enumerate() {
                if j == dest || c == 0 {
                    continue;
                }
                let mut mag = c.unsigned_abs();
                let mut sh = 0u32;
                while mag > 0 {
                    if mag & 1 == 1 {
                        let naf_neg = (mag & 2) != 0;
                        if naf_neg { mag += 1; } else { mag -= 1; }
                        let is_sub = naf_neg ^ (c < 0);
                        ops12.push(vec![3, dest as u32, j as u32, u32::from(is_sub), sh]);
                        undo.push(vec![3, dest as u32, j as u32, u32::from(!is_sub), sh]);
                    }
                    mag >>= 1;
                    sh += 1;
                }
            }
            ops12.push(vec![4, dest as u32]);
            while let Some(rev) = undo.pop() {
                ops12.push(rev);
            }
        }
        let req12 = json!({
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "grow",
            "scratch_negation": false,
            "bands": [{
                "threshold": 128,
                "k": 12,
                "points": pts12.iter().map(|&(r, v)| json!([r, v])).collect::<Vec<_>>(),
                "ops": ops12,
            }],
        });
        let r12_pp = sess.check(&bytes(&json!({"board": "pp", "request": req12, "submitted": {}})));
        assert_eq!(r12_pp["ok"], true, "k=12 pp failed: {r12_pp}");
        assert_eq!(r12_pp["state"], "native_product");
        let r12_full = sess.check(&bytes(&json!({
            "board": "full", "request": req12, "submitted": {}, "experiment": true
        })));
        assert_eq!(r12_full["ok"], true, "k=12 full failed: {r12_full}");
        assert_eq!(r12_full["state"], "native_order_finding");

        // Native k = 24 (47-point PP) WITHOUT inv_cert passes cleanly via exact BigInt replay!
        let band24 = build_dyadic_band(24, 512);
        let req24 = json!({
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "grow",
            "scratch_negation": false,
            "bands": [band24],
        });
        let r24_pp = sess.check(&bytes(&json!({"board": "pp", "request": req24, "submitted": {}})));
        assert_eq!(r24_pp["ok"], true, "k=24 pp failed: {r24_pp}");
        assert_eq!(r24_pp["state"], "native_product");

        // Native k = 64 (127-point PP) WITHOUT inv_cert passes cleanly with exact BigInt replay!
        let band64 = build_dyadic_band(64, 2048);
        let req64 = json!({
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "grow",
            "scratch_negation": false,
            "bands": [band64],
        });
        let r64_pp = sess.check(&bytes(&json!({"board": "pp", "request": req64, "submitted": {}})));
        assert_eq!(r64_pp["ok"], true, "k=64 pp failed: {r64_pp}");
        assert_eq!(r64_pp["state"], "native_product");

        // Negative control: k = 65 MUST still fail closed!
        let req65 = json!({
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "grow",
            "scratch_negation": false,
            "bands": [{"threshold": 2048, "k": 65, "points": [[false, 0]], "ops": [[4, 0]]}],
        });
        let r65 = sess.check(&bytes(&json!({"board": "pp", "request": req65, "submitted": {}})));
        assert_eq!(r65["ok"], false, "k=65 unexpectedly accepted: {r65}");
    }

    #[test]
    fn aqft_tail_exact_matches_closed_form_at_every_width() {
        use num_bigint::BigUint;
        // dropped = 1: 44 * calls / (7 * 2^w); dropped = 3: 44 * calls * 17 / (7 * 2^w).
        for w in [8u64, 4096, 4097, 16384] {
            let (n, d) = aqft_tail_exact(&BigUint::from(3u32), 1, w);
            assert_eq!(n, BigUint::from(132u32));
            assert_eq!(d, BigUint::from(7u32) << (w as usize));
            let (n, _) = aqft_tail_exact(&BigUint::from(2u32), 3, w);
            assert_eq!(n, BigUint::from(44u32 * 2 * 17));
        }
    }

    #[test]
    fn max_bands_lifted_to_4096_accepts_300_refuses_4097() {
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);
        // Valid k = 2 Karatsuba band template replicated across 300 strictly descending thresholds!
        let k2_pts = json!([[false, 0], [true, 0], [false, 1]]);
        let k2_ops = json!([[4, 0], [4, 1], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]);
        let bands_300: Vec<Value> = (0..300u64)
            .rev()
            .map(|i| {
                json!({
                    "threshold": 100 + i * 5,
                    "k": 2,
                    "points": k2_pts,
                    "ops": k2_ops,
                })
            })
            .collect();
        let req_300 = json!({
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "grow",
            "scratch_negation": false,
            "bands": bands_300,
        });
        let r300_pp = sess.check(&bytes(&json!({"board": "pp", "request": req_300, "submitted": {}})));
        assert_eq!(r300_pp["ok"], true, "300 bands pp failed: {r300_pp}");
        assert_eq!(r300_pp["state"], "native_product");
        let r300_full = sess.check(&bytes(&json!({
            "board": "full", "request": req_300, "submitted": {}, "experiment": true
        })));
        assert_eq!(r300_full["ok"], true, "300 bands full failed: {r300_full}");
        assert_eq!(r300_full["state"], "native_order_finding");

        // Negative control: 4097 bands MUST fail closed at deserialization!
        let bands_4097: Vec<Value> = (0..4097u64)
            .rev()
            .map(|i| {
                json!({
                    "threshold": 10 + i,
                    "k": 2,
                    "points": k2_pts,
                    "ops": k2_ops,
                })
            })
            .collect();
        let req_4097 = json!({
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "grow",
            "scratch_negation": false,
            "bands": bands_4097,
        });
        let r4097 = sess.check(&bytes(&json!({"board": "pp", "request": req_4097, "submitted": {}})));
        assert_eq!(r4097["ok"], false, "4097 bands unexpectedly accepted: {r4097}");
    }

    #[test]
    fn k64_tree_full_w_gt_64_cma_and_depth_200_mlowgate() {
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);

        // 1. Explicit k=64 tree (arity=127) on `full` with `submitted_phase_leaf: rotations`
        // exercises `native_synthesis::walk` (`arity <= 127`, iterative `parse`, `sum(ops) <= 262_144`).
        let k = 64usize;
        let needed = 2 * k - 1;
        let mut pts: Vec<(bool, i64)> = Vec::with_capacity(needed);
        pts.push((false, 0));
        pts.push((true, 0));
        pts.push((false, 1));
        pts.push((false, -1));
        let mut e = 1u32;
        while pts.len() < needed {
            let p = 1i64 << e;
            for cand in [(false, p), (false, -p), (true, p), (true, -p)] {
                if pts.len() < needed {
                    pts.push(cand);
                }
            }
            e += 1;
        }
        let mut ops: Vec<Vec<u32>> = Vec::new();
        for &(recip, z) in &pts {
            let dest = if recip { k - 1 } else { 0 };
            let mut undo: Vec<Vec<u32>> = Vec::new();
            if z != 0 {
                let sh_step = z.unsigned_abs().trailing_zeros();
                let neg_base = z < 0;
                for i in 0..k {
                    let col = if recip { k - 1 - i } else { i };
                    if col == dest {
                        continue;
                    }
                    let sh = (i as u32) * sh_step;
                    let is_sub = neg_base && (i % 2 == 1);
                    ops.push(vec![3, dest as u32, col as u32, u32::from(is_sub), sh]);
                    undo.push(vec![3, dest as u32, col as u32, u32::from(!is_sub), sh]);
                }
            }
            ops.push(vec![4, dest as u32]);
            while let Some(rev) = undo.pop() {
                ops.push(rev);
            }
        }
        let mut tree64: Vec<u64> = Vec::with_capacity(3 + needed);
        tree64.extend([2, 0, needed as u64]);
        tree64.extend(std::iter::repeat_n(0u64, needed));
        let req64_tree = json!({
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "grow",
            "scratch_negation": false,
            "bands": [{
                "threshold": 2048,
                "k": 64,
                "points": pts.iter().map(|&(r, v)| json!([r, v])).collect::<Vec<_>>(),
                "ops": ops,
            }],
            "tree": tree64,
        });
        let r64_full = sess.check(&bytes(&json!({
            "board": "full",
            "request": req64_tree,
            "submitted": {
                "submitted_phase_leaf": {
                    "schema": "forshor.phase-leaf/v1",
                    "form": "rotations",
                    "method": "direct"
                }
            },
            "experiment": true
        })));
        assert_eq!(r64_full["ok"], true, "k=64 tree on full failed: {r64_full}");

        // 2. Depth-200 `forshor.mlowgate/v1` circuit through full `Session::check` (`json::decode` + `mlowgate`).
        let mut nested_node = json!({"op": "X", "q": 1});
        for _ in 0..195 {
            nested_node = json!({"op": "adj", "body": nested_node});
        }
        let mlg_200 = json!({
            "board": "compose",
            "contract_version": 1,
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "mlowgate": {
                "schema": "forshor.mlowgate/v1",
                "bit_order": "lsb_first",
                "angle_unit": "pi",
                "record": "rec[i] = outcome (0 or 1) of the i-th measureReset node executed (absolute slot, oldest first, 0-based); each measureReset appends one slot",
                "ff_angle_rule": "ffPhase(q, j) applies Phase(q, theta) with theta = -(sum_{i=0}^{j-1} rec[i] / 2^(j-i)) in units of pi (a dyadic rational; a missing slot counts as 0)",
                "num_measurements": 1,
                "meta": {"control": 0, "rounds": 1},
                "circuit": {
                    "op": "seq",
                    "body": [
                        nested_node,
                        {"op": "H", "q": 0},
                        {"op": "ffPhase", "q": 0, "j": 0},
                        {"op": "H", "q": 0},
                        {"op": "measureReset", "q": 0}
                    ]
                }
            }
        });
        let r_mlg = sess.check(&bytes(&mlg_200));
        assert_eq!(r_mlg["ok"], true, "depth-200 mlowgate failed: {r_mlg}");
        assert_eq!(r_mlg["plan"]["mlowgate_import"]["resources"]["x"], "1");

        // 3. Verify W > 64 catalytic CMA / B2 widths work cleanly with zero u64 shift overflow.
        // Ultra-tight CMA max_error = "1e-30" forces W > 64 (~115+ bits) in compose!
        let cma_w_gt_64 = json!({
            "board": "compose",
            "contract_version": 1,
            "leaf": {"form": "cma", "max_error": "1e-30"},
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "readout": "semiclassical",
            "sizes": [{"n": 128, "work": 152, "rounds": 8}]
        });
        let r_cma = sess.check(&bytes(&cma_w_gt_64));
        assert_eq!(r_cma["ok"], true, "CMA W > 64 failed: {r_cma}");
        let cma_w = r_cma["evaluations"][0]["instances"][0]["contracts"]["transform_evidence"]
            ["primitive_leaf"]["W"]
            .as_u64()
            .expect("cma W");
        assert!(cma_w > 64 && cma_w <= 256, "expected 64 < W <= 256, got W={cma_w}");
    }
}

#[cfg(test)]
mod scoring_rules {
    use super::*;

    fn session() -> Session {
        Session::new_with_cache(false, None, BTreeMap::new(), None)
    }

    fn run(req: &Value) -> Value {
        session().check(&serde_json::to_vec(req).unwrap())
    }

    fn envelope(req: &Value) -> Value {
        let raw = serde_json::to_vec(req).unwrap();
        let mut s = session();
        let reply = s.check(&raw);
        envelope_v2::wrap_value_v2(&reply, &envelope_v2::sniff_board(&raw), &s.edition, &digest(&raw))
    }

    fn pp_band(cert: bool) -> Value {
        let mut b = json!({
            "threshold": 14, "k": 2,
            "points": [[false, 0], [false, -1], [false, 1]],
            "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0],
                    [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]
        });
        if cert {
            b["inv_cert"] = json!({"inv_t_flat": [2, 0, -2, 0, -1, 1, 0, 1, 1], "scale_d": 2});
        }
        b
    }

    fn ptp_band(cert: bool) -> Value {
        let mut b = json!({
            "threshold": 14, "k": 2,
            "points": [[false, 0], [true, 0], [false, 1], [false, -1]],
            "ops": [[4, 0], [4, 1], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0],
                    [3, 0, 1, 1, 0], [4, 0], [3, 0, 1, 0, 0]]
        });
        if cert {
            b["inv_cert"] = json!({"inv_t_flat": [2, 0, -2, 0, 0, -2, 0, 2, 0, 1, 1, 0, 0, -1, 1, 0],
                                   "scale_d": 2});
        }
        b
    }

    fn ptp_request(extra: Value) -> Value {
        let mut r = json!({"mode": "PhaseTripleProduct", "bands": [ptp_band(false)],
                           "exact_widths": true, "overflow": "grow", "scratch_negation": false});
        for (k, v) in extra.as_object().unwrap() {
            r[k] = v.clone();
        }
        r
    }

    fn compose(module: Value, contract: bool) -> Value {
        let mut c = json!({"board": "compose", "modules": {"m": module}, "use": {"default": "m"},
                           "readout": "coherent", "sizes": [{"n": 128, "work": 152, "rounds": 8}]});
        if contract {
            c["contract_version"] = json!(1);
        }
        c
    }

    fn pp_module(cert: bool) -> Value {
        json!({"mode": "PhaseProduct", "overflow": "grow", "bands": [pp_band(cert)]})
    }

    /// A bill that fails its allocation settle is refused as an execution error, and its refusal object carries
    /// the class the envelope gives it (fault), not the rule table's default.
    #[test]
    fn allocation_stop_refusal_object_follows_the_envelope_class() {
        let mut sess = Session::new_with_cache(false, None, BTreeMap::new(), None);
        let request: Value = serde_json::from_str(r#"{"bands":[{"k":3,"ops":[[3,1,2,0,0],[3,1,0,0,0],[4,0],[4,1],[4,2],[2,1],[3,1,0,0,0],[3,1,2,0,1],[3,0,1,0,0],[3,1,0,0,0],[3,1,2,0,1],[4,0],[4,1],[2,1],[3,1,2,0,1],[0,0,1],[3,0,1,0,0],[3,1,0,0,0],[3,1,2,0,1],[1,1,1]],"points":[[false,0],[false,1],[true,0],[false,-1],[false,-2]],"threshold":81}],"exact_widths":true,"mode":"PhaseProduct","overflow":"grow","scratch_negation":false}"#).unwrap();
        let priced = sess.check(&bytes(&json!({"board": "full", "request": request, "submitted": {}})));
        assert_eq!(priced["ok"], true, "{priced}");
        let mut bill = priced["bill"].clone();
        allocation::settle(&bill).expect("the priced bill settles");
        bill["Q"] = json!(bill["Q"].as_u64().unwrap() + 1);
        let reason = allocation::settle(&bill).unwrap_err();
        assert_eq!(reason, "workspace_mismatch");
        let mut reply = allocation_refusal(reason);
        attach_refusal_detail(&mut reply);
        let env = envelope_v2::wrap_value_v2(&reply, "full", "edition", "sha");
        assert_eq!(env["refusal"]["class"], "STOP", "{env}");
        assert_eq!(reply["refusal_object"]["class"], "fault", "{reply}");
        assert_eq!(env["refusal_object"], reply["refusal_object"]);
        // The same code on a reply in another state carries that state's class.
        let mut refused = json!({"ok": false, "state": "refused", "reason": reason});
        attach_refusal_detail(&mut refused);
        assert_eq!(refused["refusal_object"]["class"], "rule");
        let mut limited = json!({"ok": false, "state": "resource_limit", "reason": reason});
        attach_refusal_detail(&mut limited);
        assert_eq!(limited["refusal_object"]["class"], "limit");
    }

    /// Rebuilding the refusal object keeps the facts a check attached to it, and sets the reply's class.
    #[test]
    fn attach_refusal_detail_keeps_existing_facts() {
        let facts = json!({"scopes": [{"step": "step1", "sites": 3}]});
        let mut reply = json!({"ok": false, "state": "refused", "reason": "kick_b3_atlas",
            "refusal_object": refusal_object::refusal_object_with("kick_b3_atlas", facts.clone())});
        reply["refusal_object"]["class"] = json!("fault");
        attach_refusal_detail(&mut reply);
        assert_eq!(reply["refusal_object"]["facts"], facts, "{reply}");
        assert_eq!(reply["refusal_object"]["class"], "rule", "{reply}");
        assert_eq!(reply["refusal_object"]["code"], "kick_b3_atlas");
        // Without facts the object carries none.
        let mut bare = json!({"ok": false, "state": "refused", "reason": "kick_b3_atlas"});
        attach_refusal_detail(&mut bare);
        assert!(bare["refusal_object"].get("facts").is_none(), "{bare}");
    }

    fn assert_rejected(reply: &Value, code: &str) {
        assert_eq!(reply["ok"], false, "{reply}");
        assert_eq!(reply["state"], "refused", "{reply}");
        assert_eq!(reply["reason"], code, "{reply}");
    }

    fn assert_complete(reply: &Value) {
        assert_eq!(reply["ok"], true, "{reply}");
        assert!(bill_is_complete(&reply["bill"]), "{reply}");
        assert!(reply["circuit_ir"].is_object(), "{reply}");
    }

    #[test]
    fn a2z_refused_on_every_board_with_stable_code_and_reason() {
        let a2z = json!({"ptp_squarer_a2z": true});
        let cases = [
            json!({"board": "ptp", "request": ptp_request(a2z.clone()), "submitted": {}}),
            json!({"board": "ptp", "request": ptp_request(json!({"ptp_squarer_a2z": true, "sliced_add": true})),
                   "submitted": {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "uniform"}}}),
            json!({"board": "ptp", "request": ptp_request(json!({"ptp_squarer_a2z": true, "overflow": "shave",
                   "widths": [128, 128, 128]})), "submitted": {}}),
            json!({"board": "pp", "request": {"mode": "PhaseProduct", "bands": [pp_band(false)],
                   "ptp_squarer_a2z": true}, "submitted": {}}),
            json!({"board": "full", "experiment": true, "submitted": {},
                   "request": {"mode": "PhaseProduct", "bands": [pp_band(false)], "ptp_squarer_a2z": true}}),
            compose(ptp_request(a2z.clone()), true),
            compose(json!({"mode": "PhaseProduct", "overflow": "grow", "bands": [pp_band(false)],
                           "ptp_squarer_a2z": true}), false),
            json!({"board": "substitute", "contract_version": 1, "before": compose(pp_module(false), true),
                   "site": "step1", "name": "m2", "replacement": ptp_request(a2z.clone())}),
        ];
        for case in cases {
            let reply = run(&case);
            assert_rejected(&reply, forshor_product::A2Z_REFUSAL);
            assert!(reply["detail"].as_str().is_some_and(|d| d.contains("A^2 Z")), "{reply}");
            let env = envelope(&case);
            assert_eq!(env["status"], "refused");
            assert_eq!(env["refusal"]["class"], "REJECTION");
            assert_eq!(env["refusal"]["code"], "E:a2z_not_phase_triple_product");
        }
        // Positive controls: the PhaseTripleProduct itself (flag absent or false) is priced.
        for flag in [json!({}), json!({"ptp_squarer_a2z": false})] {
            let reply = run(&json!({"board": "ptp", "request": ptp_request(flag), "submitted": {}}));
            assert_complete(&reply);
            assert_ne!(reply["bill"]["basis"], "ptp_squarer_a2z");
        }
    }

    #[test]
    fn inv_cert_accepted_and_checked_inside_compose_modules() {
        for contract in [true, false] {
            let plain = run(&compose(pp_module(false), contract));
            let certified = run(&compose(pp_module(true), contract));
            assert_eq!(plain["ok"], true, "{plain}");
            assert_eq!(certified["ok"], true, "{certified}");
            let (a, b) = (&plain["evaluations"][0]["instances"][0], &certified["evaluations"][0]["instances"][0]);
            assert_eq!(a["Q"], b["Q"]);
            assert_eq!(a["Q_live"], b["Q_live"]);
            assert_eq!(a["price"], b["price"]);
            assert_eq!(a["charges"], b["charges"]);
            assert_eq!(certified["plan"]["modules"]["m"]["inv_cert_proofs"], json!([true]),
                       "{}", certified["plan"]);

            let mut bad = pp_module(true);
            bad["bands"][0]["inv_cert"]["inv_t_flat"][0] = json!(3);
            let req = compose(bad, contract);
            assert_rejected(&run(&req), "inv_cert");
            assert_eq!(envelope(&req)["refusal"]["code"], "E:inv_cert");

            let mut bad_scale = pp_module(true);
            bad_scale["bands"][0]["inv_cert"]["scale_d"] = json!(0);
            assert_rejected(&run(&compose(bad_scale, contract)), "inv_cert");
        }
        // PhaseTripleProduct module with a certificate.
        let mut ptp = ptp_request(json!({}));
        ptp["bands"] = json!([ptp_band(true)]);
        assert_eq!(run(&compose(ptp.clone(), true))["ok"], true);
        ptp["bands"][0]["inv_cert"]["inv_t_flat"][5] = json!(-1);
        assert_rejected(&run(&compose(ptp, true)), "inv_cert");
        // The standalone boards keep the identical semantics.
        let mut req = ptp_request(json!({}));
        req["bands"] = json!([ptp_band(true)]);
        assert_complete(&run(&json!({"board": "ptp", "request": req.clone(), "submitted": {}})));
        req["bands"][0]["inv_cert"]["inv_t_flat"][5] = json!(-1);
        assert_rejected(&run(&json!({"board": "ptp", "request": req, "submitted": {}})), "inv_cert");
    }

    #[test]
    fn unpriced_leaf_is_rejected_never_accepted() {
        // Leaves the PhaseTripleProduct menu does not offer are refused before pricing.
        for form in ["adaptive_b3", "signed", "cma", "no_such_leaf"] {
            let req = json!({"board": "ptp", "request": ptp_request(json!({})),
                             "submitted": {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": form}}});
            let reply = run(&req);
            assert_eq!(reply["ok"], false, "{reply}");
            assert_eq!(reply["state"], "refused", "{reply}");
        }
        // The adaptive B3 primitive is priced on both product boards: one
        // probe per leaf rotation, its T an expectation.
        for board in ["ptp", "pp"] {
            let request = if board == "ptp" {
                ptp_request(json!({}))
            } else {
                json!({"mode": "PhaseProduct", "bands": [pp_band(false)]})
            };
            let req = json!({"board": board, "request": request,
                             "submitted": {"submitted_primitive": {"schema": "forshor.primitive-selection/v1",
                                                                   "scope": board, "backend": "adaptive-b3"}}});
            let reply = run(&req);
            assert_complete(&reply);
            assert_eq!(reply["bill"]["T_kind"], "expected", "{reply}");
            assert_eq!(reply["bill"]["attribution"]["method"], "adaptive-b3", "{reply}");
        }
        // Positive control: the priced `uniform` leaf on PhaseTripleProduct.
        let ok = run(&json!({"board": "ptp", "request": ptp_request(json!({})),
                             "submitted": {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "uniform"}}}));
        assert_complete(&ok);
    }

    #[test]
    fn positive_number_is_decided_without_floats() {
        for good in [json!(1), json!(81740729.17383651), json!(0.5), json!(2.5e3), json!("12")] {
            assert!(positive_number(&good), "{good}");
        }
        for bad in [json!(0), json!(0.0), json!(-3), json!(-0.5), json!(null), json!("x"), json!("0"), json!(true)] {
            assert!(!positive_number(&bad), "{bad}");
        }
    }

    #[test]
    fn verified_implies_complete_bill_at_finalization() {
        let complete = json!({"ok": true, "state": "native_product",
                              "bill": {"Q": 10, "T_num": "7", "T_den": "2"}, "circuit_ir": {}});
        for board in ["pp", "ptp", "full"] {
            let req = json!({"board": board});
            let mut r = complete.clone();
            enforce_complete_bill(&req, &mut r);
            assert_eq!(r["ok"], true, "{board}");
            for broken in [
                json!({"ok": true, "state": "needs_derivation", "bill": null}),
                json!({"ok": true, "state": "native_product", "bill": {"T": 5.0}, "circuit_ir": {}}),
                json!({"ok": true, "state": "native_product", "bill": {"Q": 10}, "circuit_ir": {}}),
                json!({"ok": true, "state": "native_product", "bill": {"Q": 0, "T": 5}, "circuit_ir": {}}),
                json!({"ok": true, "state": "native_product", "bill": {"Q": 10, "T": 5}}),
            ] {
                let mut r = broken.clone();
                enforce_complete_bill(&req, &mut r);
                assert_rejected(&r, UNPRICED_RESULT);
            }
            // An archived price needs no new circuit record, but still a complete bill.
            let mut r = json!({"ok": true, "state": "archived_reference", "bill": {"Q": 4, "T": 9}});
            enforce_complete_bill(&req, &mut r);
            assert_eq!(r["ok"], true);
            let mut r = json!({"ok": true, "state": "archived_reference", "bill": {"Q": 4}});
            enforce_complete_bill(&req, &mut r);
            assert_rejected(&r, UNPRICED_RESULT);
        }
        let req = json!({"board": "compose"});
        let inst = json!({"Q": 12, "Q_live": 8, "price": {"T_model": 3.5}});
        let mut r = json!({"ok": true, "state": "composition_evaluation",
                           "evaluations": [{"instances": [inst]}], "circuit_ir": {}});
        enforce_complete_bill(&req, &mut r);
        assert_eq!(r["ok"], true);
        for broken in [
            json!({"ok": true, "state": "composition_evaluation", "evaluations": [], "circuit_ir": {}}),
            json!({"ok": true, "state": "composition_evaluation",
                   "evaluations": [{"instances": [{"Q_live": 8, "price": {}}]}], "circuit_ir": {}}),
            json!({"ok": true, "state": "composition_evaluation",
                   "evaluations": [{"instances": [{"Q_live": 8, "price": {"T_model": 1.0}}]}]}),
        ] {
            let mut r = broken.clone();
            enforce_complete_bill(&req, &mut r);
            assert_rejected(&r, UNPRICED_RESULT);
        }
        let mut plan_only = json!({"ok": true, "state": "composition_plan", "evaluations": []});
        enforce_complete_bill(&req, &mut plan_only);
        assert_eq!(plan_only["ok"], true);
        // Sub-boards that are not ranked keep their own replies.
        let mut q = json!({"ok": true, "state": "qft"});
        enforce_complete_bill(&json!({"board": "qft"}), &mut q);
        assert_eq!(q["ok"], true);
    }

    #[test]
    fn compose_overlay_leaves_priced_on_the_fixed_product_boards() {
        let leaf = |extra: Value| {
            let mut l = json!({"schema": "forshor.phase-leaf/v1"});
            for (k, v) in extra.as_object().unwrap() {
                l[k] = v.clone();
            }
            json!({"submitted_phase_leaf": l})
        };
        let pp = json!({"mode": "PhaseProduct", "bands": [pp_band(false)], "exact_widths": true,
                        "overflow": "grow", "scratch_negation": false});
        let req = |board: &str, request: &Value, submitted: Value, delta: &str| {
            json!({"board": board, "request": request, "submitted": submitted, "delta": delta})
        };
        let plain = run(&req("pp", &pp, json!({}), "1e-2"));
        assert_complete(&plain);
        let (q0, rot0) = (
            plain["bill"]["Q"].as_u64().unwrap(),
            plain["bill"]["rotations"].as_str().unwrap().parse::<u128>().unwrap(),
        );
        let n = |v: &Value| v.as_str().unwrap().parse::<u128>().unwrap();

        // hwp: the product's own bill through the compose overlay, no reserved loss.
        for delta in ["1e-2", "3e-4", "1e-4", "1e-6"] {
            let coherent = run(&req("pp", &pp, leaf(json!({"form": "hwp", "r_cap": 8})), delta));
            assert_complete(&coherent);
            assert_eq!(coherent["state"], "native_synthesis");
            assert_eq!(coherent["resolved"]["phase_leaf"], "hwp");
            let b = &coherent["bill"];
            let ev = &b["attribution"]["leaf"];
            assert_eq!(ev["kind"], "hwp_leaf");
            assert_eq!(b["attribution"]["product"]["Q"], json!(q0));
            assert_eq!(b["Q"].as_u64().unwrap(), q0 + ev["peak_scratch"].as_u64().unwrap());
            assert_eq!(n(&b["rotations"]), rot0 - n(&ev["replaced_rotations"]) + n(&ev["hwp_rotations"]));
            assert_eq!(n(&ev["replaced_rotations"]), rot0);
            assert_eq!(b["error_budget"]["reserved_before_rotations"], "0");
            assert!(b["T_num"].is_string() && b["T_den"].is_string());
            // Measured uncompute is allowed on the uncontrolled product: 4 T, not 8, per AND
            // (cells and weight tree); the coherent site pays the uncompute Toffoli too.
            let measured = run(&req("pp", &pp,
                leaf(json!({"form": "hwp", "r_cap": 8, "measured_uncompute": true})), delta));
            assert_complete(&measured);
            let saved = n(&b["base_T"]) - n(&measured["bill"]["base_T"]);
            assert_eq!(saved, 4 * (n(&ev["hw_toffolis"]) + n(&ev["cell_ands"])));
            assert_eq!(ev["t_per_cell_and"], 8);
            assert_eq!(measured["bill"]["Q"], b["Q"]);
        }

        // load_free_leaf_p: every leaf rotation becomes a kickback, the rounding loss is
        // reserved from delta / 2, and the b-bit catalyst is held once.
        let b = 32u64;
        let lf = run(&req("pp", &pp, leaf(json!({"form": "load_free_leaf_p", "catalyst_bits": b,
                                                   "mixed_rounding": false, "fresh_rng": true})), "1e-2"));
        assert_complete(&lf);
        let bill = &lf["bill"];
        let ev = &bill["attribution"]["leaf"];
        assert_eq!(ev["kind"], "load_free_leaf_p");
        // The standalone product is uncontrolled: no controlled site, so no global-phase key.
        assert!(ev.get("global_phase").is_none(), "{ev}");
        assert_eq!(n(&bill["rotations"]), u128::from(b - 3));
        let (_, site_t, resident, transient) = tariffs::load_free_site(b as u32, false).unwrap();
        assert_eq!(bill["Q"].as_u64().unwrap(), q0 + resident + transient);
        assert_eq!(ev["t_per_site"], site_t);
        assert_eq!(n(&ev["sites"]), rot0);
        assert_eq!(bill["error_budget"]["reserved_before_rotations"],
                   json!(format!("{}/1000000000", ev["rounding_ppb_ceil"].as_u64().unwrap())));
        assert_eq!(envelope(&req("pp", &pp, leaf(json!({"form": "load_free_leaf_p", "catalyst_bits": b,
                   "mixed_rounding": false, "fresh_rng": true})), "1e-2"))["cost_basis"], "FIT");
        // Mixed rounding without a committed stream is a model, and says so.
        let mixed = leaf(json!({"form": "load_free_leaf_p", "catalyst_bits": 16, "mixed_rounding": true,
                                 "fresh_rng": true}));
        let mixed_reply = run(&req("pp", &pp, mixed.clone(), "1e-2"));
        assert_complete(&mixed_reply);
        assert_eq!(mixed_reply["bill"]["T_kind"], "expected");
        assert_eq!(lf["bill"]["T_kind"], "deterministic");
        assert_eq!(envelope(&req("pp", &pp, mixed, "1e-2"))["cost_basis"], "MODEL");
        // A rounding loss larger than the share is the share running out.
        assert_rejected(&run(&req("pp", &pp, leaf(json!({"form": "load_free_leaf_p", "catalyst_bits": 4,
                        "mixed_rounding": false, "fresh_rng": true})), "1e-2")), "error_pool_exhausted");
        assert_rejected(&run(&req("pp", &pp, leaf(json!({"form": "load_free_leaf_p", "catalyst_bits": 32,
                        "mixed_rounding": true, "fresh_rng": false})), "1e-2")), "seed_not_fresh");

        // PhaseTripleProduct takes both leaves.
        let ptp = ptp_request(json!({}));
        for l in [json!({"form": "hwp"}),
                  json!({"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": false, "fresh_rng": true})] {
            let reply = run(&req("ptp", &ptp, leaf(l), "1e-2"));
            assert_complete(&reply);
            assert_eq!(reply["state"], "native_synthesis");
        }
        // The standalone PhaseTripleProduct is uncontrolled too: measured uncompute saves 4 T per
        // AND, and mixed rounding prices an expected T under a MODEL basis.
        let coherent = run(&req("ptp", &ptp, leaf(json!({"form": "hwp", "r_cap": 8})), "1e-2"));
        let measured = run(&req("ptp", &ptp,
            leaf(json!({"form": "hwp", "r_cap": 8, "measured_uncompute": true})), "1e-2"));
        assert_complete(&measured);
        assert_eq!(n(&coherent["bill"]["base_T"]) - n(&measured["bill"]["base_T"]),
                   4 * (n(&coherent["bill"]["attribution"]["leaf"]["hw_toffolis"])
                        + n(&coherent["bill"]["attribution"]["leaf"]["cell_ands"])));
        let ptp_mixed = leaf(json!({"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true,
                                    "fresh_rng": true}));
        let reply = run(&req("ptp", &ptp, ptp_mixed.clone(), "1e-2"));
        assert_complete(&reply);
        assert_eq!(reply["bill"]["T_kind"], "expected");
        assert_eq!(envelope(&req("ptp", &ptp, ptp_mixed, "1e-2"))["cost_basis"], "MODEL");
        // Malformed selectors are refused by the compose parser; the full board still offers
        // these leaves only inside compose designs.
        assert_rejected(&run(&req("pp", &pp, leaf(json!({"form": "hwp", "r_cap": 0})), "1e-2")), "leaf_selector");
        let full = run(&json!({"board": "full", "experiment": true, "request": pp,
                               "submitted": leaf(json!({"form": "hwp"}))}));
        assert_eq!(full["ok"], false, "{full}");
        assert_eq!(full["reason"], "leaf_not_offered", "{full}");
    }

    #[test]
    fn order_finding_readout_rounds_are_2n_matching_top_range_modulus() {
        let pp = json!({"mode": "PhaseProduct", "bands": [pp_band(false)], "exact_widths": true,
                        "overflow": "grow", "scratch_negation": false});
        let top_n = (num_bigint::BigUint::from(1u32) << 2048usize) - 1u32;
        assert_eq!(top_n.bits(), 2048);
        assert_eq!((2u32 * &top_n * &top_n).bits() - 1, 4096);
        let semi = run(&json!({
            "board": "full", "experiment": true, "request": pp,
            "submitted": {"submitted_readout": "semiclassical"}
        }));
        assert_complete(&semi);
        assert_eq!(semi["resolved"]["order_finding"]["schedule"]["rounds"], 4096);
        assert_eq!(semi["resolved"]["order_finding"]["schedule"]["feedback_rotations"], 4095);
        assert_eq!(semi["bill"]["registers"], 8796);
        let coh = run(&json!({
            "board": "full", "experiment": true, "request": pp,
            "submitted": {"submitted_readout": "coherent"}
        }));
        assert_complete(&coh);
        assert_eq!(coh["resolved"]["order_finding"]["schedule"]["rounds"], 4096);
        assert_eq!(coh["bill"]["registers"], 12891);
        let comp = run(&json!({
            "board": "compose", "contract_version": 1,
            "modules": {"m": "leaf"}, "use": {"default": "m"},
            "readout": "semiclassical",
            "sizes": [{"n": 2048, "work": 2347, "rounds": 4096}],
            "transforms": {"modulus": top_n.to_string(), "base": "2",
                           "selective_kick": {"step1": {"max_gradient_bits": 24}}}
        }));
        assert_eq!(comp["ok"], true, "{comp}");
        assert_eq!(comp["evaluations"][0]["order_finding_board"], true);
    }

    #[test]
    fn nonshrinking_tree_nodes_collapse_to_leaf_on_pp_and_compose() {
        // Band 0 (k=2) shrinks down to width 14; at width <= 14 it has common_width >= width (non-shrinking).
        // Band 1 (k=2) has a temporary 32-bit shift so it is non-shrinking at width <= 32,
        // while shrinking on an unbalanced rectangle whose top limb exceeds 32.
        let b0 = pp_band(false);
        let b1 = json!({
            "threshold": 12, "k": 2,
            "points": [[false, 0], [false, -1], [false, 1]],
            "ops": [
                [0, 0, 26], [1, 0, 26],
                [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                [3, 0, 1, 1, 0]
            ]
        });

        // Build a 7-level k=2 tree reaching width <= 23 at its deepest leaf, then compare:
        //   (0) collapsed leaf `0`
        //   (1) 1-level non-shrinking node `[2, 1, 3, 0, 0, 0]`
        //   (2) 2-level non-shrinking node `[2, 1, 3, 0, 0, 2, 1, 3, 0, 0, 0]`
        //   (3) non-shrinking node followed by 4-level k=2 cascade
        fn chain_with_tail(depth: usize, tail: &[u32]) -> Vec<u32> {
            if depth == 0 {
                return tail.to_vec();
            }
            let mut v = vec![2, 0, 3, 0, 0];
            v.extend(chain_with_tail(depth - 1, tail));
            v
        }
        fn k2_cascade(depth: usize, band: u32) -> Vec<u32> {
            if depth == 0 {
                return vec![0];
            }
            let mut v = vec![2, band, 3];
            for _ in 0..3 {
                v.extend(k2_cascade(depth - 1, band));
            }
            v
        }

        let tree_leaf = chain_with_tail(7, &[0]);
        let tree_row1 = chain_with_tail(7, &[2, 1, 3, 0, 0, 0]);
        let tree_row2 = chain_with_tail(7, &[2, 1, 3, 0, 0, 2, 1, 3, 0, 0, 0]);
        let mut tail_row3 = vec![2, 1, 3, 0, 0];
        tail_row3.extend(k2_cascade(4, 0));
        let tree_row3 = chain_with_tail(7, &tail_row3);

        let mod_for = |tr: &[u32]| {
            json!({
                "mode": "PhaseProduct",
                "exact_widths": true,
                "overflow": "grow",
                "scratch_negation": false,
                "sliced_add": true,
                "bands": [b0, b1],
                "tree": tr
            })
        };

        // 1. Standalone `pp` board parity across all 4 trees.
        let pp_base = run(&json!({"board": "pp", "request": mod_for(&tree_leaf), "submitted": {}}));
        assert_complete(&pp_base);
        for tr in [&tree_row1, &tree_row2, &tree_row3] {
            let pp_ns = run(&json!({"board": "pp", "request": mod_for(tr), "submitted": {}}));
            assert_complete(&pp_ns);
            assert_eq!(pp_ns["bill"]["T"], pp_base["bill"]["T"]);
            assert_eq!(pp_ns["bill"]["base_T"], pp_base["bill"]["base_T"]);
            assert_eq!(pp_ns["bill"]["Q"], pp_base["bill"]["Q"]);
            assert_eq!(pp_ns["bill"]["rotations"], pp_base["bill"]["rotations"]);
            assert_eq!(pp_ns["product"]["plan"], pp_base["product"]["plan"]);
            assert_eq!(pp_ns["product"]["design"], pp_base["product"]["design"]);
        }

        // 2. `compose` board parity (bothHRS and Scratch, with `leaf: {"form": "signed_product"}`)
        // at the Order Finding board size (n=2048, work=2347, rounds=4096).
        for hrs in [false, true] {
            let make_compose = |tr: &[u32]| {
                let mut c = json!({
                    "board": "compose",
                    "contract_version": 1,
                    "leaf": {"schema": "forshor.phase-leaf/v1", "form": "signed_product"},
                    "modules": {"s": mod_for(tr), "l": "leaf"},
                    "use": {"default": "l", "step1": "s", "step2": "s", "step4": "s", "step5": "s"},
                    "readout": "semiclassical",
                    "power_order": "descending",
                    "sizes": [{"n": 2048, "work": 2347, "rounds": 4096}]
                });
                if hrs {
                    c["comparator"] = json!({"kind": "hrs", "step3": "flag_carry"});
                }
                c
            };
            let base = run(&make_compose(&tree_leaf));
            assert_eq!(base["ok"], true, "{base}");
            assert!(base["circuit_ir"].is_object(), "{base}");
            let b_inst = &base["evaluations"][0]["instances"][0];
            for tr in [&tree_row1, &tree_row2, &tree_row3] {
                let ns = run(&make_compose(tr));
                assert_eq!(ns["ok"], true, "{ns}");
                assert!(ns["circuit_ir"].is_object(), "{ns}");
                let n_inst = &ns["evaluations"][0]["instances"][0];
                assert_eq!(n_inst["charges"]["base_T"], b_inst["charges"]["base_T"], "hrs={hrs}");
                assert_eq!(n_inst["charges"]["rotations"], b_inst["charges"]["rotations"], "hrs={hrs}");
                assert_eq!(n_inst["price"]["T_model"], b_inst["price"]["T_model"], "hrs={hrs}");
                assert_eq!(n_inst["Q_live"], b_inst["Q_live"], "hrs={hrs}");
                assert_eq!(n_inst["Q"], b_inst["Q"], "hrs={hrs}");
                assert_eq!(n_inst["error"], b_inst["error"], "hrs={hrs}");
                assert_eq!(ns["plan_sha256"], base["plan_sha256"], "hrs={hrs}");
                assert_eq!(
                    ns["plan"]["modules"]["s"]["program_sha256"],
                    base["plan"]["modules"]["s"]["program_sha256"],
                    "hrs={hrs}"
                );
            }
        }
    }

    #[test]
    fn rules_table_invariants_and_rankable_rows() {
        rules_table::rules_table_invariants().unwrap();
        for id in ["band.asym_toom", "leaf.hwp.measured_uncompute", "tap_merge"] {
            let r = rules_table::find_rule(id).unwrap_or_else(|| panic!("missing rule {id}"));
            assert!(r.rankable, "{id} should be rankable");
            assert!(r.lean.is_some(), "{id} should have lean");
            assert_eq!(
                r.s4_build_sha256,
                Some("01daedc37e6a588240cd65c6905c55ed9de2889df2d29acb17b8bb451cae95df"),
                "{id}"
            );
        }
    }
}

/// The comparator board's ledger sums, for a figure the design pass does not
/// take. Panics under `trap-legacy-fold`.
fn legacy_part_sums(
    parts: &[Value],
) -> (num_bigint::BigUint, num_bigint::BigUint, num_bigint::BigUint, num_bigint::BigUint) {
    #[cfg(feature = "trap-legacy-fold")]
    {
        let _ = parts;
        panic!("LEGACY_FOLD_REACHED(forshor_cli): comparator part sums");
    }
    #[cfg(not(feature = "trap-legacy-fold"))]
    {
        use num_bigint::BigUint;
        use num_traits::Zero;
        let figure = |v: &Value| {
            v.as_str()
                .and_then(|s| s.parse::<BigUint>().ok())
                .or_else(|| v.as_u64().map(BigUint::from))
                .unwrap_or_else(BigUint::zero)
        };
        let (mut comp_base, mut comp_rots) = (BigUint::zero(), BigUint::zero());
        let (mut total_base, mut total_rots) = (BigUint::zero(), BigUint::zero());
        for p in parts {
            let (b, r) = (figure(&p["base_T"]), figure(&p["rotations"]));
            total_base += &b;
            total_rots += &r;
            if matches!(p["role"].as_str().unwrap_or(""), "scratch" | "step4" | "own") {
                comp_base += &b;
                comp_rots += &r;
            }
        }
        (comp_base, comp_rots, total_base, total_rots)
    }
}
