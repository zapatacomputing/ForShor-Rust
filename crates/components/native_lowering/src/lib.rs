//! Bounded #102 Naive_SignedPhaseProd and Naive_CSignedPhaseProd traces.
#![forbid(unsafe_code)]
use serde_json::{json, Value};
use std::collections::BTreeSet;

const MAX_WIDTH: usize = 32;
const MAX_COMPONENT: i64 = 1 << 30;
const MAX_OPERATIONS: usize = 100_000;

fn fields(value: &Value, names: &[&str]) -> Result<(), String> {
    let obj = value.as_object().ok_or("expected object")?;
    if obj.len() != names.len() || !names.iter().all(|name| obj.contains_key(*name)) {
        return Err(format!("expected exactly these fields: {}", names.join(", ")));
    }
    Ok(())
}

fn wire(value: &Value) -> Result<u32, String> {
    match value.as_u64() {
        Some(q @ 0..=1_048_575) => Ok(q as u32),
        _ => Err("expected integer wire in 0..=1048575".into()),
    }
}

fn register(value: &Value, min: usize, used: &mut BTreeSet<u32>) -> Result<Vec<u32>, String> {
    let ids = value.as_array().ok_or("expected wire array")?;
    if !(min..=MAX_WIDTH).contains(&ids.len()) {
        return Err(format!("expected {min}..={MAX_WIDTH} wires"));
    }
    let mut result = Vec::with_capacity(ids.len());
    for id in ids {
        let q = wire(id)?;
        if !used.insert(q) {
            return Err(format!("duplicate register wire {q}"));
        }
        result.push(q);
    }
    Ok(result)
}

// Each constructor returns just a map from output ordinal to x-major ordinal.
type PairOrder = fn(usize, usize) -> usize;

fn literal() -> PairOrder {
    #[cfg(test)]
    tests::check_selected("literal");
    |k, _| k
}

fn reverse_pairs() -> PairOrder {
    #[cfg(test)]
    tests::check_selected("reverse_pairs");
    |k, count| count - 1 - k
}

struct Call {
    order: PairOrder,
    adjoint: bool,
    control: Option<u32>,
    numerator: i128,
    denominator: i128,
}

fn parse_call(value: &Value, used: &BTreeSet<u32>) -> Result<Call, String> {
    fields(value, &["provider", "direction", "control", "angle"])?;
    let order = match value["provider"].as_str() {
        Some("literal") => literal(),
        Some("reverse_pairs") => reverse_pairs(),
        _ => return Err("unknown provider".into()),
    };
    let adjoint = match value["direction"].as_str() {
        Some("forward") => false,
        Some("adjoint") => true,
        _ => return Err("unknown direction".into()),
    };
    let control = match &value["control"] {
        Value::Null => None,
        id => {
            let q = wire(id)?;
            if used.contains(&q) {
                return Err(format!("control aliases register wire {q}"));
            }
            Some(q)
        }
    };
    let angle = value["angle"].as_array().ok_or("expected angle array")?;
    let [num, den] = angle.as_slice() else {
        return Err("expected [numerator, denominator]".into());
    };
    let numerator = num
        .as_i64()
        .filter(|n| (-MAX_COMPONENT..=MAX_COMPONENT).contains(n))
        .ok_or("expected integer numerator of magnitude <= 2^30")?;
    let denominator = den
        .as_i64()
        .filter(|d| (1..=MAX_COMPONENT).contains(d))
        .ok_or("expected integer denominator in 1..=2^30")?;
    Ok(Call {
        order,
        adjoint,
        control,
        numerator: numerator.into(),
        denominator: denominator.into(),
    })
}

fn signed_weight(i: usize, width: usize) -> i128 {
    let weight = 1_i128 << i;
    if i + 1 == width {
        -weight
    } else {
        weight
    }
}

// |num| <= 2^(30+31+31), den <= 2^(30+2). Cancel common factors only.
fn phase(q: u32, num: i128, den: i128) -> Value {
    let (mut a, mut b) = (num.abs(), den);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    json!(["P", q, num / a, den / a])
}

fn cphase(ops: &mut Vec<Value>, a: u32, b: u32, num: i128, den: i128) {
    ops.extend([
        phase(a, num, 2 * den),
        phase(b, num, 2 * den),
        json!(["CX", a, b]),
        phase(b, -num, 2 * den),
        json!(["CX", a, b]),
    ]);
}

fn emit_call(ops: &mut Vec<Value>, x: &[u32], z: &[u32], call: Call) {
    let start = ops.len();
    let count = x.len() * z.len();
    let num = if call.adjoint {
        -call.numerator
    } else {
        call.numerator
    };
    let den = call.denominator;
    for k in 0..count {
        let pair = (call.order)(k, count);
        let (i, j) = (pair / z.len(), pair % z.len());
        let (a, b) = (x[i], z[j]);
        let theta = num * signed_weight(i, x.len()) * signed_weight(j, z.len());
        if let Some(c) = call.control {
            cphase(ops, c, a, theta, 2 * den);
            ops.extend([
                phase(b, theta, 2 * den),
                json!(["CCX", c, a, b]),
                phase(b, -theta, 2 * den),
                json!(["CCX", c, a, b]),
            ]);
        } else {
            cphase(ops, a, b, theta, den);
        }
    }
    if call.adjoint {
        // Phase signs were inverted above. Reverse *all* primitives of this call.
        ops[start..].reverse();
    }
}

/// Validate the entire schedule before allocating or emitting the primitive trace.
pub fn emit(spec: &Value) -> Result<Value, String> {
    fields(spec, &["x", "z", "x_reserve", "z_reserve", "calls"])?;
    let mut used = BTreeSet::new();
    let x = register(&spec["x"], 1, &mut used)?;
    let z = register(&spec["z"], 1, &mut used)?;
    register(&spec["x_reserve"], 0, &mut used)?;
    register(&spec["z_reserve"], 0, &mut used)?;
    let input = spec["calls"].as_array().ok_or("expected calls array")?;
    if input.len() > 64 {
        return Err("more than 64 calls".into());
    }
    let mut calls = Vec::with_capacity(input.len());
    let mut total = 0;
    for (index, value) in input.iter().enumerate() {
        let call = parse_call(value, &used).map_err(|e| format!("calls[{index}]: {e}"))?;
        let pair_size = if call.control.is_some() { 9 } else { 5 };
        total += x.len() * z.len() * pair_size;
        if total > MAX_OPERATIONS {
            return Err("more than 100000 primitives".into());
        }
        calls.push(call);
    }

    let mut ops = Vec::with_capacity(total);
    let mut spans = Vec::with_capacity(calls.len());
    for call in calls {
        let start = ops.len();
        emit_call(&mut ops, &x, &z, call);
        spans.push([start, ops.len()]);
    }
    let (mut p, mut cx, mut ccx) = (0, 0, 0);
    for op in &ops {
        match op[0].as_str() {
            Some("P") => p += 1,
            Some("CX") => cx += 1,
            Some("CCX") => ccx += 1,
            _ => return Err("invalid emitted primitive".into()),
        }
    }
    let mut output = json!({"spans": spans, "counts": {"P": p, "CX": cx, "CCX": ccx}});
    output["operations"] = Value::Array(ops);
    Ok(output)
}

#[cfg(test)]
mod tests;
