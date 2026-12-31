//! `forshor program-digest`: the one identity of a PhaseProduct program.
//!
//! The digest is a SHA-256 over a canonical, integer-only preimage built from
//! the product request the binary itself validates: the table program (mode,
//! overflow rule, bands with their thresholds, radices, operations and
//! evaluation points), the call tree, sliced addition, and the declared leaf
//! and primitive. Key order, whitespace, display names and the spelling of a
//! point never reach the preimage (the request form has one spelling of a point: a
//! pair `[reciprocal, integer]`; any other spelling is refused by the validator); an absent option is written as `null`.

use crate::json::{self, Result};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};

pub const DIGEST_SCHEMA: &str = "forshor.program_digest/v1";
const PREIMAGE_SCHEMA: &str = "forshor.program/v1";
const ABSENT: &str = "phase_product_input_absent";

/// Product-request keys that only a compose module's own leaf pricing reads.
const COMPOSE_LEAF_KEYS: [&str; 4] = ["leaf_method", "max_error", "max_leaf_bits", "rest"];
/// The keys a `pp`/`full` submission may carry (as the binary's planner accepts).
const SUBMISSION_KEYS: [&str; 10] = [
    "board",
    "head",
    "request",
    "submitted",
    "phaseProductEntry",
    "experiment",
    "power_order",
    "delta",
    "sizes",
    "widths_n",
];

/// A refusal in the binary's own shape: stage, state and reason.
pub struct Refusal {
    pub stage: &'static str,
    pub state: String,
    pub reason: String,
}

impl Refusal {
    fn methods(reason: &str) -> Self {
        Self {
            stage: "methods",
            state: "refused".into(),
            reason: reason.into(),
        }
    }

    pub fn to_json(&self) -> Value {
        json!({"ok": false, "stage": self.stage, "state": self.state, "reason": self.reason})
    }
}

impl From<&str> for Refusal {
    fn from(reason: &str) -> Self {
        Self::methods(reason)
    }
}

/// The PhaseProduct request (with its leaf/primitive/adder axes) a submission
/// stands on, or `phase_product_input_absent`.
pub fn pp_input_of(req: &Value) -> Result<Value> {
    let doc = req.as_object().ok_or(ABSENT)?;
    match doc.get("board").and_then(Value::as_str) {
        Some("compose") => compose_product_module(doc).ok_or(ABSENT),
        Some("pp" | "ptp" | "full") => {
            json::object(req, &SUBMISSION_KEYS)?;
            if doc.contains_key("head") {
                return Err(ABSENT);
            }
            let mut input = doc
                .get("request")
                .filter(|r| r.is_object())
                .cloned()
                .ok_or(ABSENT)?;
            if let Some(submitted) = doc.get("submitted") {
                let submitted = submitted.as_object().ok_or("submission_fields")?;
                for (from, to) in [
                    ("submitted_phase_leaf", "leaf"),
                    ("submitted_primitive", "primitive"),
                ] {
                    if let Some(v) = submitted.get(from) {
                        input[to] = v.clone();
                    }
                }
            }
            Ok(input)
        }
        _ => Err(ABSENT),
    }
}

/// The inline product module a compose design uses by default: the named
/// default module first, then the others by name; the compose-only leaf keys
/// are priced inside the order-finding run and are not part of the product.
fn compose_product_module(doc: &Map<String, Value>) -> Option<Value> {
    let modules = doc.get("modules")?.as_object()?;
    let used = doc.get("use").and_then(Value::as_object);
    let mut names: Vec<&str> = Vec::new();
    if let Some(d) = used.and_then(|u| u.get("default")).and_then(Value::as_str) {
        names.push(d);
    }
    let mut rest: Vec<&str> = used
        .into_iter()
        .flat_map(|u| u.values())
        .filter_map(Value::as_str)
        .collect();
    rest.sort_unstable();
    for n in rest {
        if !names.contains(&n) {
            names.push(n);
        }
    }
    for name in names {
        if let Some(m) = modules.get(name).and_then(Value::as_object) {
            let product = m.get("bands").is_some_and(Value::is_array)
                && matches!(
                    m.get("mode").and_then(Value::as_str),
                    Some("PhaseProduct" | "PhaseTripleProduct")
                );
            if product {
                let kept: Map<String, Value> = m
                    .iter()
                    .filter(|(k, _)| !COMPOSE_LEAF_KEYS.contains(&k.as_str()))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                return Some(Value::Object(kept));
            }
        }
    }
    None
}

fn int_value(n: &num_bigint::BigInt) -> Value {
    serde_json::from_str(&n.to_string()).expect("decimal integer")
}

fn big(v: &Value) -> Option<num_bigint::BigInt> {
    match v {
        Value::Number(n) => n.to_string().parse().ok(),
        _ => None,
    }
}

fn site_op(op: &Value) -> Result<Value> {
    let f: Vec<i64> = op
        .as_array()
        .ok_or("schema")?
        .iter()
        .map(|x| x.as_i64().ok_or("schema"))
        .collect::<std::result::Result<_, _>>()?;
    Ok(match f.as_slice() {
        [0, a, b] => json!(["shiftL", a, b]),
        [1, a, b] => json!(["shiftR", a, b]),
        [2, a] => json!(["negate", a]),
        [3, a, b, neg, s] => json!(["addScaled", a, b, if *neg == 1 { -1 } else { 1 }, s]),
        [4, a] => json!(["phaseProduct", a]),
        _ => return Err("schema"),
    })
}

fn band_program(mode: &Value, band: &Value) -> Result<Value> {
    let points = band["points"]
        .as_array()
        .ok_or("schema")?
        .iter()
        .map(|p| {
            let pair = p.as_array().filter(|a| a.len() == 2).ok_or("schema")?;
            let v = int_value(&big(&pair[1]).ok_or("schema")?);
            Ok(json!([if pair[0] == true { "frac" } else { "int" }, v]))
        })
        .collect::<Result<Vec<_>>>()?;
    let ops = match band.get("ops") {
        Some(v) => v
            .as_array()
            .ok_or("schema")?
            .iter()
            .map(site_op)
            .collect::<Result<Vec<_>>>()?,
        None => Vec::new(),
    };
    let mut out = json!({
        "threshold": int_value(&big(&band["threshold"]).ok_or("schema")?),
        "mode": mode,
        "k": band["k"],
        "operations": ops,
        "point_order": points,
    });
    if band.get("kx").is_some() || band.get("ky").is_some() || band.get("kz").is_some() {
        out["kx"] = band.get("kx").cloned().unwrap_or(Value::Null);
        out["ky"] = band.get("ky").cloned().unwrap_or(Value::Null);
        out["kz"] = band.get("kz").cloned().unwrap_or(Value::Null);
    }
    Ok(out)
}

/// The canonical, integer-only JSON text of a value: sorted keys, no spaces.
fn canonical(v: &Value, out: &mut String) -> Result<()> {
    match v {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => {
            let s = n.to_string();
            if s.bytes().any(|b| matches!(b, b'.' | b'e' | b'E')) {
                return Err("schema");
            }
            out.push_str(&s);
        }
        Value::String(s) => out.push_str(&serde_json::to_string(s).map_err(|_| "schema")?),
        Value::Array(a) => {
            out.push('[');
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                canonical(x, out)?;
            }
            out.push(']');
        }
        Value::Object(m) => {
            let mut keys: Vec<&String> = m.keys().collect();
            keys.sort();
            out.push('{');
            for (i, k) in keys.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&serde_json::to_string(k).map_err(|_| "schema")?);
                out.push(':');
                canonical(&m[k], out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

/// The program digest of a PhaseProduct request (hex, 64 characters), or the binary's refusal.
pub fn program_digest(pp_req: &Value) -> std::result::Result<String, Refusal> {
    let mut product = pp_req.as_object().ok_or("request_object")?.clone();
    let leaf = product.remove("leaf").unwrap_or(Value::Null);
    let primitive = product.remove("primitive").unwrap_or(Value::Null);
    let product = crate::normalized_request(Value::Object(product))?;

    // The binary's own product validation, then its own leaf/primitive rules.
    let reply = forshor_product::Session::default().check(&crate::bytes(&product));
    if reply["ok"] != true {
        return Err(Refusal {
            stage: "product",
            state: reply["state"].as_str().unwrap_or("refused").to_owned(),
            reason: reply["reason"].as_str().unwrap_or("schema").to_owned(),
        });
    }
    let mut choices = Map::new();
    if !primitive.is_null() {
        choices.insert("submitted_primitive".into(), primitive.clone());
    }
    if !leaf.is_null() {
        choices.insert("submitted_phase_leaf".into(), leaf.clone());
    }
    let triple = product["mode"] == "PhaseTripleProduct";
    crate::methods::resolve(
        &Value::Object(choices),
        u8::from(triple),
        &reply,
        product["overflow"] == "shave",
    )?;

    let mode = &product["mode"];
    let bands = product["bands"]
        .as_array()
        .ok_or("schema")?
        .iter()
        .map(|b| band_program(mode, b))
        .collect::<Result<Vec<_>>>()?;
    let preimage = json!({
        "schema": PREIMAGE_SCHEMA,
        "mode": mode,
        "overflow": product["overflow"],
        "bands": bands,
        "tree": product.get("tree").cloned().unwrap_or(Value::Null),
        "sliced_add": product["sliced_add"] == true,
        "leaf": leaf,
        "primitive": primitive,
    });
    let mut text = String::new();
    canonical(&preimage, &mut text)?;
    Ok(format!("{:x}", Sha256::digest(text.as_bytes())))
}

fn fold_width_scope(base_digest: String, doc: &Value) -> std::result::Result<String, Refusal> {
    let widths_n = match doc.get("widths_n") {
        None | Some(Value::Null) => Value::Null,
        Some(Value::Array(arr)) => {
            if arr.is_empty() || arr.len() > 16 {
                return Err("schema".into());
            }
            let mut prev = 0u64;
            let mut out = Vec::with_capacity(arr.len());
            for v in arr {
                let n = v.as_u64().ok_or("width_out_of_range")?;
                if !(u64::from(forshor_schema::geometry::MIN_N)
                    ..=u64::from(forshor_schema::geometry::MAX_N))
                    .contains(&n)
                {
                    return Err("width_out_of_range".into());
                }
                if n == u64::from(forshor_schema::geometry::PRIMARY_N) || n <= prev {
                    return Err("schema".into());
                }
                prev = n;
                out.push(json!(n));
            }
            Value::Array(out)
        }
        Some(_) => return Err("schema".into()),
    };
    let sizes_n = match doc.get("sizes") {
        Some(Value::Array(arr)) if arr.len() == 1 => {
            if let Some(n) = arr[0].get("n").and_then(Value::as_u64) {
                if !(u64::from(forshor_schema::geometry::MIN_N)
                    ..=u64::from(forshor_schema::geometry::MAX_N))
                    .contains(&n)
                {
                    return Err("width_out_of_range".into());
                }
                if n != u64::from(forshor_schema::geometry::PRIMARY_N) {
                    json!(n)
                } else {
                    Value::Null
                }
            } else {
                Value::Null
            }
        }
        _ => Value::Null,
    };
    if widths_n.is_null() && sizes_n.is_null() {
        return Ok(base_digest);
    }
    let scoped = json!({
        "base_digest": base_digest,
        "n": sizes_n,
        "widths_n": widths_n,
    });
    let mut text = String::new();
    canonical(&scoped, &mut text)?;
    Ok(format!("{:x}", Sha256::digest(text.as_bytes())))
}

/// Sole-argument mode: a submission or compose design on stdin, one line of
/// canonical JSON on stdout (the digest, or a refusal in the binary's shape).
pub fn run(raw: &[u8]) -> Value {
    let attempt = || -> std::result::Result<Value, Refusal> {
        let mut doc = json::decode(raw)?;
        json::validate_and_strip_schema_version(&mut doc).map_err(|v| Refusal {
            stage: "schema",
            state: "refused".into(),
            reason: v["reason"].as_str().unwrap_or("schema").to_owned(),
        })?;
        let pp_input = pp_input_of(&doc)?;
        let base_digest = program_digest(&pp_input)?;
        let digest = fold_width_scope(base_digest, &doc)?;
        Ok(json!({"schema": DIGEST_SCHEMA, "digest": digest, "pp_input": pp_input}))
    };
    attempt().unwrap_or_else(|r| r.to_json())
}
