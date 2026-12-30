//! Reference-only path. Its signed-pair Phase occurrences are not the
//! ProductPhaseLeaf rotation counts and cannot inherit their synthesized T.
use crate::json::{object, Result};
use crate::size::yield_bound::{order_terms, ratio};
use crate::{bytes, digest};
use num_bigint::BigUint as Nat;
use num_traits::Zero;
use serde_json::{json, Value};

fn natural(v: &Value) -> Result<Nat> {
    let raw = match v {
        Value::Number(n) => n.as_str(),
        Value::String(s) => s.as_str(),
        _ => return Err("reference_integer"),
    };
    if raw.is_empty()
        || raw.len() > forshor_schema::geometry::limits::decimal_digits as usize
        || raw.starts_with('0')
        || !raw.bytes().all(|b| b.is_ascii_digit())
    {
        return Err("reference_integer");
    }
    raw.parse().map_err(|_| "reference_integer")
}

pub fn evaluate(data: &Value) -> Result<Value> {
    let msg = object(
        data,
        &["board", "modulus", "base", "bases", "h", "rows", "rows_sha256"],
    )?;
    if msg.contains_key("base") && msg.contains_key("bases") {
        return Err("conflicting_bases");
    }
    let modulus = natural(&data["modulus"])?;
    let h = data["h"]
        .as_u64()
        .filter(|h| (2..=512).contains(h))
        .ok_or("precision_exponent")? as u32;
    if msg.contains_key("bases") {
        let sched = forshor_schema::parse_bases(modulus.clone(), &data["bases"])
            .map_err(|_| "invalid_reference_instance")?;
        let program = native_literal::derive_multi(&sched, h)
            .map_err(|_| "invalid_reference_instance")?;
        if let Some(rows) = msg.get("rows") {
            if !rows.is_array() || rows != &program["rows"] {
                return Err("reference_row_mismatch");
            }
        }
        if let Some(id) = msg.get("rows_sha256") {
            if id != &program["rows_sha256"] {
                return Err("ordered_row_digest");
            }
        }
        let n = modulus.bits() as u32;
        let work = native_guards::dyadic_work(n, h).ok_or("reference_precision")?;
        if program["work"] != work
            || program["rounds"] != sched.total_rounds()
            || program["n"] != n
            || program["scratch"] != n + work + 3
        {
            return Err("reference_binding");
        }
        return Ok(json!({
            "ok": true,
            "board": "reference",
            "state": "reference_schedule_multi",
            "binding": data,
            "binding_sha256": digest(&bytes(data)),
            "qualified": false,
            "hosted_verdict": false,
            "program": program,
            "order_bound": null,
            "T": null,
            "scope": "Multi-generator Standard literal signed-pair primitives (order-finding modular exponentiation schedule); named allocation, not live Q"
        }));
    }
    let a = natural(&data["base"])?;
    let program =
        native_literal::derive(&a, &modulus, h).map_err(|_| "invalid_reference_instance")?;
    if let Some(rows) = msg.get("rows") {
        if !rows.is_array() || rows != &program["rows"] {
            return Err("reference_row_mismatch");
        }
    }
    if let Some(id) = msg.get("rows_sha256") {
        if id != &program["rows_sha256"] {
            return Err("ordered_row_digest");
        }
    }
    let n = modulus.bits() as u32;
    let m = (&modulus * &modulus).bits();
    let work = native_guards::dyadic_work(n, h).ok_or("reference_precision")?;
    if program["work"] != work
        || program["rounds"] != m
        || program["n"] != n
        || program["scratch"] != n + work + 3
    {
        return Err("reference_binding");
    }
    let (b, error, scale) = order_terms(&n.into(), &m.into(), h);
    let debit = &b * &error;
    let numerator = if debit < scale {
        &scale - debit
    } else {
        Nat::zero()
    };
    let order = json!({"quantity":"exact order for fixed base, before synthesis",
        "status":if numerator.is_zero(){"vacuous"}else{"conditional_lower_bound"},
        "precision_level":((Nat::from(1u32)<<h)-3u32).to_string(),
        "lower":ratio(numerator,&b*&scale),"B":format!("1/{b}"),"loss_upper":ratio(error,scale),
        "theorem":"Shor.Reference.referenceProgramAt_success",
        "requires":["#102 standard semantics, empty exact policy, clean zero input and standard layout",
            "continued-fraction search completeness and exact verification",
            "native serialization and recurrence implement the stated Lean constructors"],
        "factor_probability":null,"compiled_success":null});
    Ok(
        json!({"ok":true,"board":"reference","state":"reference_schedule","binding":data,
        "binding_sha256":digest(&bytes(data)),"qualified":false,"hosted_verdict":false,
        "program":program,"order_bound":order,"T":null,
        "scope":"Standard literal signed-pair primitives; named allocation, not live Q; no transfer to other leaves or mixed templates"}),
    )
}
