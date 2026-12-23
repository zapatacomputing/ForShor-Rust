//! Independent recognizer for the chronological signed-pair language.
//! Consume actual instructions, never an operator class inferred from price.
use crate::json::{object, Result};
use native_guards::{pair_at, primitive_at, signed_weight};
use serde_json::{json, Value};
use std::collections::BTreeSet;

fn wire(v: &Value) -> Result<u32> {
    v.as_u64()
        .filter(|&x| x < 1 << 20)
        .map(|x| x as u32)
        .ok_or("wire_range")
}

fn wires(input: &Value, active: bool, owned: &mut BTreeSet<u32>) -> Result<Vec<u32>> {
    let items = input.as_array().ok_or("register_list")?;
    if (active && items.is_empty()) || items.len() > 32 {
        return Err("register_size");
    }
    let mut result = Vec::with_capacity(items.len());
    for item in items {
        let q = wire(item)?;
        if !owned.insert(q) {
            return Err("overlapping_owners");
        }
        result.push(q);
    }
    Ok(result)
}

pub struct Call {
    reverse: bool,
    inverse: bool,
    control: Option<u32>,
    numerator: i128,
    denominator: i128,
}

impl Call {
    fn parse(input: &Value, owned: &BTreeSet<u32>) -> Result<Self> {
        object(input, &["provider", "direction", "control", "angle"])?;
        let reverse = match input["provider"].as_str() {
            Some("literal") => false,
            Some("reverse_pairs") => true,
            _ => return Err("phase_provider"),
        };
        let inverse = match input["direction"].as_str() {
            Some("forward") => false,
            Some("adjoint") => true,
            _ => return Err("phase_direction"),
        };
        let control = match input.get("control").ok_or("missing_control")? {
            Value::Null => None,
            q => {
                let c = wire(q)?;
                if owned.contains(&c) {
                    return Err("control_inside_owner");
                }
                Some(c)
            }
        };
        let angle = input["angle"]
            .as_array()
            .filter(|row| row.len() == 2)
            .ok_or("angle_pair")?;
        let numerator = angle[0]
            .as_i64()
            .filter(|n| n.unsigned_abs() <= 1 << 30)
            .ok_or("angle_numerator")? as i128;
        let denominator = angle[1]
            .as_u64()
            .filter(|n| (1..=1 << 30).contains(n))
            .ok_or("angle_denominator")? as i128;
        Ok(Self {
            reverse,
            inverse,
            control,
            numerator,
            denominator,
        })
    }
}

pub struct Contract {
    x: Vec<u32>,
    z: Vec<u32>,
    calls: Vec<Call>,
    owned: usize,
    pub size: usize,
}

/// At most 30 numerator bits, 31 per weight and two denominator halvings.
/// Never reduce the phase modulo a full turn before a controlled half-angle.
fn phase(op: &Value, q: u32, n: i128, d: i128) -> bool {
    let (mut a, mut b) = (n.abs(), d);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    op.as_array().is_some_and(|v| {
        v.len() == 4
            && v[0] == "P"
            && v[1] == q
            && v[2]
                .as_number()
                .is_some_and(|x| x.as_str() == (n / a).to_string())
            && v[3] == (d / a) as u64
    })
}

fn primitive(op: &Value, index: u32, x: u32, z: u32, c: Option<u32>, n: i128, d: i128) -> bool {
    // The first five gates are the parity decomposition of CPhase. A
    // controlled pair uses it on (control,x) at half the pair angle.
    let (left, right, divisor) = match c {
        Some(q) => (q, x, d * 4),
        None => (x, z, d * 2),
    };
    match index {
        0 => phase(op, left, n, divisor),
        1 => phase(op, right, n, divisor),
        2 | 4 => op == &json!(["CX", left, right]),
        3 => phase(op, right, -n, divisor),
        5 => phase(op, z, n, d * 2),
        6 | 8 => op == &json!(["CCX", left, x, z]),
        7 => phase(op, z, -n, d * 2),
        _ => false,
    }
}

impl Contract {
    pub fn parse(spec: &Value) -> Result<Self> {
        object(spec, &["x", "z", "x_reserve", "z_reserve", "calls"])?;
        let mut owned = BTreeSet::new();
        let x = wires(&spec["x"], true, &mut owned)?;
        let z = wires(&spec["z"], true, &mut owned)?;
        wires(&spec["x_reserve"], false, &mut owned)?;
        wires(&spec["z_reserve"], false, &mut owned)?;
        let inputs = spec["calls"]
            .as_array()
            .filter(|v| v.len() <= 64)
            .ok_or("call_count")?;
        let mut calls = Vec::new();
        let mut size = 0;
        let mut controls = BTreeSet::new();
        for input in inputs {
            let call = Call::parse(input, &owned)?;
            if let Some(c) = call.control {
                controls.insert(c);
            }
            size += x.len() * z.len() * if call.control.is_some() { 9 } else { 5 };
            if size > 100_000 {
                return Err("operation_limit");
            }
            calls.push(call);
        }
        Ok(Self {
            x,
            z,
            calls,
            owned: owned.len() + controls.len(),
            size,
        })
    }

    pub fn inspect(&self, trace: &Value) -> Result<Value> {
        let ops = trace["operations"]
            .as_array()
            .filter(|a| a.len() == self.size)
            .ok_or("trace_length")?;
        let spans = trace["spans"]
            .as_array()
            .filter(|a| a.len() == self.calls.len())
            .ok_or("span_count")?;
        let (nx, nz) = (self.x.len() as u32, self.z.len() as u32);
        let mut cursor = 0;
        let mut observed = Vec::new();
        let (mut p, mut cx, mut ccx) = (0, 0, 0);
        for (call, span) in self.calls.iter().zip(spans) {
            let start = cursor;
            let length = if call.control.is_some() { 9 } else { 5 };
            // Distinct operands ensure a forward pair begins with P, an
            // inverse with CX or CCX. These facts come from the trace itself.
            let inverse = match ops[start][0].as_str() {
                Some("P") => false,
                Some("CX" | "CCX") => true,
                _ => return Err("first_primitive"),
            };
            let controlled = ops[start..start + length].iter().any(|op| op[0] == "CCX");
            if inverse != call.inverse || controlled != call.control.is_some() {
                return Err("direction_or_control");
            }
            for ordinal in 0..nx * nz {
                let (i, j) =
                    pair_at(nx, nz, ordinal, call.reverse, inverse).ok_or("pair_ordinal")?;
                let wx = signed_weight(nx, i).ok_or("x_weight")? as i128;
                let wz = signed_weight(nz, j).ok_or("z_weight")? as i128;
                let n = call.numerator * wx * wz * if inverse { -1 } else { 1 };
                for offset in 0..length {
                    let k = primitive_at(controlled, inverse, offset as u32)
                        .ok_or("primitive_ordinal")?;
                    let op = &ops[cursor];
                    if !primitive(
                        op,
                        k,
                        self.x[i as usize],
                        self.z[j as usize],
                        call.control,
                        n,
                        call.denominator,
                    ) {
                        return Err("primitive_mismatch");
                    }
                    match op[0].as_str() {
                        Some("P") => p += 1,
                        Some("CX") => cx += 1,
                        Some("CCX") => ccx += 1,
                        _ => return Err("primitive_tag"),
                    }
                    cursor += 1;
                }
            }
            if span != &json!([start, cursor]) {
                return Err("span_binding");
            }
            observed.push(json!({"adjoint":inverse,"controlled":controlled,"control":call.control,"span":span,"pairs":nx*nz}));
        }
        Ok(
            json!({"observed":observed,"counts":{"Phase":p,"CNOT":cx,"Toffoli":ccx,"operations":cursor},
            "named_wires":self.owned,"ownership":"disjoint operands, reserves untouched, controls outside both owners"}),
        )
    }
}
