//! Strict 100% float-free `forshor.mlowgate/v1` circuit-document validator,
//! causal semiclassical readout checker, and resource/live-qubit recount.
//!
//! Mirrors `ForShor/Emit/Json/MLowGateJson.lean` and `evaluation/export_v2/mlowgate/{schema,recount}.py`
//! using strictly exact integer / arbitrary-precision rational arithmetic (ZERO `f32`/`f64`).
use crate::json::Result;
use forshor_schema::{price_rotations, RotationPricingMode};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const MLOWGATE_SCHEMA: &str = "forshor.mlowgate/v1";
pub const BIT_ORDER: &str = "lsb_first";
pub const ANGLE_UNIT: &str = "pi";
pub const MAX_SAFE_INT: u64 = (1u64 << 63) - 1;
pub const MAX_NESTING_DEPTH: usize = 256;
pub const MAX_ANGLE_BITS: u64 = 65_536;

pub const RECORD_TEXT: &str =
    "rec[i] = outcome (0 or 1) of the i-th measureReset node executed (absolute slot, \
oldest first, 0-based); each measureReset appends one slot";

pub const FF_ANGLE_RULE_TEXT: &str =
    "ffPhase(q, j) applies Phase(q, theta) with theta = -(sum_{i=0}^{j-1} rec[i] / 2^(j-i)) \
in units of pi (a dyadic rational; a missing slot counts as 0)";

const ENVELOPE_KEYS: &[&str] = &[
    "schema",
    "bit_order",
    "angle_unit",
    "record",
    "ff_angle_rule",
    "num_measurements",
    "circuit",
    "meta",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NegationMethod {
    OneQubit,
    Scratch,
}

impl NegationMethod {
    pub fn parse(s: &str) -> Result<Self> {
        match s {
            "oneQubit" => Ok(Self::OneQubit),
            "scratch" => Ok(Self::Scratch),
            _ => Err("mlowgate_negation"),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::OneQubit => "oneQubit",
            Self::Scratch => "scratch",
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ElementaryResources {
    pub h: u128,
    pub x: u128,
    pub cnot: u128,
    pub toffoli: u128,
    pub rz: u128,
    pub clean_anc: u64,
    pub measurements: u128,
    pub ff_phases: u128,
    pub ff_nontrivial: u128,
}

impl ElementaryResources {
    pub fn seq(&mut self, other: &Self) {
        self.h += other.h;
        self.x += other.x;
        self.cnot += other.cnot;
        self.toffoli += other.toffoli;
        self.rz += other.rz;
        self.clean_anc = self.clean_anc.max(other.clean_anc);
        self.measurements += other.measurements;
        self.ff_phases += other.ff_phases;
        self.ff_nontrivial += other.ff_nontrivial;
    }

    pub fn total_unitary_gates(&self) -> u128 {
        self.h + self.x + self.cnot + self.toffoli + self.rz
    }

    pub fn t_base(&self) -> u128 {
        4 * self.toffoli
    }

    pub fn rotations(&self) -> u128 {
        self.rz + self.ff_nontrivial
    }

    pub fn lean_rz_all(&self) -> u128 {
        self.rz + self.ff_phases
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadoutStructure {
    pub control: u64,
    pub rounds: u64,
    pub measure_resets: u64,
    pub ff_phases: u64,
    pub ff_nontrivial: u64,
    pub ff_js: Vec<u64>,
    pub h_on_control: u64,
    pub measured_qubits: Vec<u64>,
}

/// Exact dyadic rational feed-forward angle `ffAngle(j, record)` in units of `pi` (ZERO floats!).
/// Returns `(numerator, denominator)` where `denominator = 2^j` (or `1` when `j == 0`).
/// Fails closed with `"mlowgate_noncausal_ffphase"` whenever `record.len() < j as usize`.
pub fn ff_angle_exact(j: u32, record: &[u8]) -> Result<(BigInt, BigUint)> {
    if j == 0 {
        return Ok((BigInt::zero(), BigUint::one()));
    }
    if u64::from(j) > forshor_schema::geometry::limits::MAX_FF_J {
        return Err("mlowgate_ff_j_limit");
    }
    if record.len() < j as usize {
        return Err("mlowgate_noncausal_ffphase");
    }
    let den = BigUint::one() << (j as usize);
    let mut num = BigUint::zero();
    for (i, &bit) in record.iter().take(j as usize).enumerate() {
        match bit {
            0 => {}
            1 => {
                num += BigUint::one() << i;
            }
            _ => return Err("mlowgate_record_bit"),
        }
    }
    Ok((-BigInt::from(num), den))
}

fn bounded_nat(v: &Value) -> Result<u64> {
    let n = v.as_u64().ok_or("mlowgate_nat")?;
    if n > MAX_SAFE_INT {
        return Err("mlowgate_nat");
    }
    Ok(n)
}

fn parse_exact_int(v: &Value) -> Result<BigInt> {
    let s = match v {
        Value::Number(num) => num.as_str(),
        _ => return Err("mlowgate_angle"),
    };
    let digits = s.strip_prefix('-').unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err("mlowgate_angle");
    }
    let val = s.parse::<BigInt>().map_err(|_| "mlowgate_angle")?;
    if val.bits() > MAX_ANGLE_BITS {
        return Err("mlowgate_angle");
    }
    Ok(val)
}

fn check_exact_keys(obj: &Map<String, Value>, expected: &[&str]) -> Result<()> {
    if obj.len() != expected.len() || !expected.iter().all(|k| obj.contains_key(*k)) {
        return Err("mlowgate_fields");
    }
    Ok(())
}

fn parse_reg(v: &Value) -> Result<Vec<u64>> {
    let arr = v.as_array().ok_or("mlowgate_reg")?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        out.push(bounded_nat(item)?);
    }
    Ok(out)
}

fn parse_ext_reg(v: &Value) -> Result<(Vec<u64>, Vec<u64>)> {
    let obj = v.as_object().ok_or("mlowgate_ext_reg")?;
    check_exact_keys(obj, &["active", "reserve"])?;
    let active = parse_reg(&obj["active"])?;
    let reserve = parse_reg(&obj["reserve"])?;
    // Enforce strict qubit uniqueness within and disjointness between `active` and `reserve`.
    let mut seen = BTreeSet::new();
    for &q in active.iter().chain(reserve.iter()) {
        if !seen.insert(q) {
            return Err("mlowgate_duplicate_qubit");
        }
    }
    Ok((active, reserve))
}

fn validate_angle(v: &Value) -> Result<()> {
    let obj = v.as_object().ok_or("mlowgate_angle")?;
    check_exact_keys(obj, &["num", "den", "unit"])?;
    if obj["unit"].as_str() != Some(ANGLE_UNIT) {
        return Err("mlowgate_angle");
    }
    let _ = parse_exact_int(&obj["num"])?;
    let den = parse_exact_int(&obj["den"])?;
    if den <= BigInt::zero() {
        return Err("mlowgate_angle");
    }
    Ok(())
}

fn check_unitary_node(node: &Value, depth: usize) -> Result<()> {
    if depth > MAX_NESTING_DEPTH {
        return Err("mlowgate_nesting_depth");
    }
    let obj = node.as_object().ok_or("mlowgate_node")?;
    let op = obj.get("op").and_then(Value::as_str).ok_or("mlowgate_op")?;
    match op {
        "seq" => {
            check_exact_keys(obj, &["op", "body"])?;
            let body = obj["body"].as_array().ok_or("mlowgate_seq")?;
            for child in body {
                check_unitary_node(child, depth + 1)?;
            }
        }
        "adj" => {
            check_exact_keys(obj, &["op", "body"])?;
            check_unitary_node(&obj["body"], depth + 1)?;
        }
        "measureReset" | "ffPhase" => {
            return Err("mlowgate_nested_measurement");
        }
        "id" => {
            check_exact_keys(obj, &["op"])?;
        }
        "H" | "X" => {
            check_exact_keys(obj, &["op", "q"])?;
            bounded_nat(&obj["q"])?;
        }
        "Phase" => {
            check_exact_keys(obj, &["op", "q", "angle"])?;
            bounded_nat(&obj["q"])?;
            validate_angle(&obj["angle"])?;
        }
        "CNOT" => {
            check_exact_keys(obj, &["op", "ctrl", "target"])?;
            let c = bounded_nat(&obj["ctrl"])?;
            let t = bounded_nat(&obj["target"])?;
            if c == t {
                return Err("mlowgate_duplicate_qubit");
            }
        }
        "Toffoli" => {
            check_exact_keys(obj, &["op", "c1", "c2", "target"])?;
            let c1 = bounded_nat(&obj["c1"])?;
            let c2 = bounded_nat(&obj["c2"])?;
            let tgt = bounded_nat(&obj["target"])?;
            if c1 == c2 || c1 == tgt || c2 == tgt {
                return Err("mlowgate_duplicate_qubit");
            }
        }
        "ShiftL" | "ShiftR" | "zeroExtend" | "signExtend" | "zeroDealloc" | "signDealloc" => {
            check_exact_keys(obj, &["op", "r", "n"])?;
            parse_ext_reg(&obj["r"])?;
            bounded_nat(&obj["n"])?;
        }
        "Negate" => {
            check_exact_keys(obj, &["op", "r"])?;
            parse_ext_reg(&obj["r"])?;
        }
        "AddScaled" => {
            check_exact_keys(obj, &["op", "dst", "src", "negSrc", "shift"])?;
            let (dst_a, dst_r) = parse_ext_reg(&obj["dst"])?;
            let (src_a, src_r) = parse_ext_reg(&obj["src"])?;
            let mut seen = BTreeSet::new();
            for &q in dst_a
                .iter()
                .chain(dst_r.iter())
                .chain(src_a.iter())
                .chain(src_r.iter())
            {
                if !seen.insert(q) {
                    return Err("mlowgate_duplicate_qubit");
                }
            }
            if !obj["negSrc"].is_boolean() {
                return Err("mlowgate_fields");
            }
            bounded_nat(&obj["shift"])?;
        }
        "RadixReverse" => {
            check_exact_keys(obj, &["op", "r", "m"])?;
            let reg = parse_reg(&obj["r"])?;
            let mut seen = BTreeSet::new();
            for &q in &reg {
                if !seen.insert(q) {
                    return Err("mlowgate_duplicate_qubit");
                }
            }
            bounded_nat(&obj["m"])?;
        }
        _ => return Err("mlowgate_unknown_op"),
    }
    Ok(())
}

pub fn cuccaro_mod_add_resources(w: u64) -> ElementaryResources {
    let wu = u128::from(w);
    ElementaryResources {
        x: (2 * wu).saturating_sub(6),
        cnot: (5 * wu).saturating_sub(7),
        toffoli: (2 * wu).saturating_sub(3),
        clean_anc: 1,
        ..ElementaryResources::default()
    }
}

pub fn negate_resources(w: u64, negation: NegationMethod) -> ElementaryResources {
    let wu = u128::from(w);
    match negation {
        NegationMethod::OneQubit => {
            // Complement, then Gidney's 2015 increment on one borrowed bit:
            // the generated gate list's own counts (tariffs::negation).
            let (x, cnot) = match w {
                0 => (0, 0),
                1 => (2, 0),
                2 => (3, 1),
                3 => (4, 1),
                4 => (11, 7),
                5 => (14, 11),
                6 => (15, 11),
                _ if w % 2 == 0 => (5 * wu - 3, 17 * wu - 22),
                _ => (5 * wu + 1, 17 * wu - 5),
            };
            let wn = u32::try_from(w).unwrap_or(u32::MAX);
            ElementaryResources {
                x,
                cnot,
                toffoli: u128::from(tariffs::negation(wn, false)),
                clean_anc: tariffs::negation_ancilla(wn, false),
                ..ElementaryResources::default()
            }
        }
        NegationMethod::Scratch => {
            let a = cuccaro_mod_add_resources(w);
            ElementaryResources {
                x: wu + a.x + 2,
                cnot: a.cnot,
                toffoli: a.toffoli,
                clean_anc: w.saturating_add(a.clean_anc),
                ..ElementaryResources::default()
            }
        }
    }
}

fn node_resources(
    node: &Value,
    negation: NegationMethod,
    sliced_add: bool,
    op_counts: &mut BTreeMap<String, u64>,
) -> ElementaryResources {
    let op = node["op"].as_str().unwrap_or("");
    match op {
        "seq" => {
            let mut acc = ElementaryResources::default();
            if let Some(body) = node["body"].as_array() {
                for child in body {
                    acc.seq(&node_resources(child, negation, sliced_add, op_counts));
                }
            }
            acc
        }
        "adj" => {
            *op_counts.entry("adj".to_owned()).or_insert(0) += 1;
            node_resources(&node["body"], negation, sliced_add, op_counts)
        }
        _ => {
            *op_counts.entry(op.to_owned()).or_insert(0) += 1;
            match op {
                "id" | "ShiftL" | "ShiftR" | "zeroExtend" | "zeroDealloc" => {
                    ElementaryResources::default()
                }
                "H" => ElementaryResources {
                    h: 1,
                    ..ElementaryResources::default()
                },
                "X" => ElementaryResources {
                    x: 1,
                    ..ElementaryResources::default()
                },
                "Phase" => ElementaryResources {
                    rz: 1,
                    ..ElementaryResources::default()
                },
                "CNOT" => ElementaryResources {
                    cnot: 1,
                    ..ElementaryResources::default()
                },
                "Toffoli" => ElementaryResources {
                    toffoli: 1,
                    ..ElementaryResources::default()
                },
                "AddScaled" => {
                    let w = node["dst"]["active"]
                        .as_array()
                        .map_or(0, Vec::len) as u64;
                    let shift = node["shift"].as_u64().unwrap_or(0);
                    let eff_w = if sliced_add { w.saturating_sub(shift) } else { w };
                    cuccaro_mod_add_resources(eff_w)
                }
                "Negate" => {
                    let w = node["r"]["active"].as_array().map_or(0, Vec::len) as u64;
                    negate_resources(w, negation)
                }
                "RadixReverse" => {
                    let m = node["m"].as_u64().unwrap_or(0);
                    ElementaryResources {
                        cnot: u128::from(3 * (m / 2)),
                        ..ElementaryResources::default()
                    }
                }
                "signExtend" | "signDealloc" => {
                    let n = node["n"].as_u64().unwrap_or(0);
                    ElementaryResources {
                        cnot: u128::from(n),
                        ..ElementaryResources::default()
                    }
                }
                "measureReset" => ElementaryResources {
                    measurements: 1,
                    ..ElementaryResources::default()
                },
                "ffPhase" => {
                    let j = node["j"].as_u64().unwrap_or(0);
                    ElementaryResources {
                        ff_phases: 1,
                        ff_nontrivial: u128::from(j >= 1),
                        ..ElementaryResources::default()
                    }
                }
                _ => ElementaryResources::default(),
            }
        }
    }
}

fn collect_used_qubits(node: &Value, out: &mut BTreeSet<u64>) {
    let op = node["op"].as_str().unwrap_or("");
    match op {
        "id" | "zeroDealloc" => {}
        "H" | "X" | "Phase" | "measureReset" | "ffPhase" => {
            if let Some(q) = node["q"].as_u64() {
                out.insert(q);
            }
        }
        "CNOT" => {
            if let Some(c) = node["ctrl"].as_u64() {
                out.insert(c);
            }
            if let Some(t) = node["target"].as_u64() {
                out.insert(t);
            }
        }
        "Toffoli" => {
            for k in ["c1", "c2", "target"] {
                if let Some(q) = node[k].as_u64() {
                    out.insert(q);
                }
            }
        }
        "ShiftL" | "ShiftR" | "Negate" | "signDealloc" => {
            if let Some(arr) = node["r"]["active"].as_array() {
                for q in arr.iter().filter_map(Value::as_u64) {
                    out.insert(q);
                }
            }
        }
        "AddScaled" => {
            for side in ["dst", "src"] {
                if let Some(arr) = node[side]["active"].as_array() {
                    for q in arr.iter().filter_map(Value::as_u64) {
                        out.insert(q);
                    }
                }
            }
        }
        "zeroExtend" | "signExtend" => {
            let n = node["n"].as_u64().unwrap_or(0) as usize;
            if let Some(arr) = node["r"]["active"].as_array() {
                for q in arr.iter().filter_map(Value::as_u64) {
                    out.insert(q);
                }
            }
            if let Some(res) = node["r"]["reserve"].as_array() {
                for q in res.iter().take(n).filter_map(Value::as_u64) {
                    out.insert(q);
                }
            }
        }
        "RadixReverse" => {
            if let Some(arr) = node["r"].as_array() {
                for q in arr.iter().filter_map(Value::as_u64) {
                    out.insert(q);
                }
            }
        }
        "adj" => collect_used_qubits(&node["body"], out),
        "seq" => {
            if let Some(body) = node["body"].as_array() {
                for child in body {
                    collect_used_qubits(child, out);
                }
            }
        }
        _ => {}
    }
}

fn layout_base_set(doc: &Value) -> (Option<BTreeSet<u64>>, Option<u64>) {
    let Some(meta) = doc.get("meta").and_then(Value::as_object) else {
        return (None, None);
    };
    let Some(layout) = meta.get("layout").and_then(Value::as_object) else {
        return (None, None);
    };
    let x_width = layout
        .get("x")
        .and_then(|v| v.get("active"))
        .and_then(Value::as_array)
        .map(|a| a.len() as u64);
    if !["data", "work", "scratch", "flag"]
        .iter()
        .all(|k| layout.contains_key(*k))
    {
        return (None, x_width);
    }
    let mut base = BTreeSet::new();
    if let Some(act) = layout["data"]["active"].as_array() {
        for q in act.iter().filter_map(Value::as_u64) {
            base.insert(q);
        }
    }
    if let Some(r0) = layout["data"]["reserve"]
        .as_array()
        .and_then(|a| a.first())
        .and_then(Value::as_u64)
    {
        base.insert(r0);
    }
    for k in ["work", "scratch"] {
        if let Some(act) = layout[k]["active"].as_array() {
            for q in act.iter().filter_map(Value::as_u64) {
                base.insert(q);
            }
        }
    }
    if let Some(f) = layout["flag"].as_u64() {
        base.insert(f);
    }
    if let Some(c) = meta.get("control").and_then(Value::as_u64) {
        base.insert(c);
    }
    (Some(base), x_width)
}

fn scratch_for_node(node: &Value, negation: NegationMethod) -> u64 {
    match node["op"].as_str().unwrap_or("") {
        "AddScaled" => 1,
        "Negate" => match negation {
            NegationMethod::OneQubit => 1,
            NegationMethod::Scratch => {
                node["r"]["active"].as_array().map_or(0, Vec::len) as u64 + 1
            }
        },
        _ => 0,
    }
}

fn walk_peak_live(
    node: &Value,
    forward: bool,
    negation: NegationMethod,
    live: &mut BTreeSet<u64>,
    peak_total: &mut u64,
    peak_no_scratch: &mut u64,
    peak_scratch: &mut u64,
) {
    let op = node["op"].as_str().unwrap_or("");
    match op {
        "id" => {}
        "seq" => {
            if let Some(body) = node["body"].as_array() {
                if forward {
                    for child in body {
                        walk_peak_live(
                            child,
                            true,
                            negation,
                            live,
                            peak_total,
                            peak_no_scratch,
                            peak_scratch,
                        );
                    }
                } else {
                    for child in body.iter().rev() {
                        walk_peak_live(
                            child,
                            false,
                            negation,
                            live,
                            peak_total,
                            peak_no_scratch,
                            peak_scratch,
                        );
                    }
                }
            }
        }
        "adj" => {
            walk_peak_live(
                &node["body"],
                !forward,
                negation,
                live,
                peak_total,
                peak_no_scratch,
                peak_scratch,
            );
        }
        "zeroExtend" | "signExtend" => {
            let n = node["n"].as_u64().unwrap_or(0) as usize;
            if let Some(res) = node["r"]["reserve"].as_array() {
                for q in res.iter().take(n).filter_map(Value::as_u64) {
                    if forward {
                        live.insert(q);
                    } else {
                        live.remove(&q);
                    }
                }
            }
            let cur = live.len() as u64;
            *peak_no_scratch = (*peak_no_scratch).max(cur);
            *peak_total = (*peak_total).max(cur);
        }
        "zeroDealloc" | "signDealloc" => {
            let n = node["n"].as_u64().unwrap_or(0) as usize;
            if let Some(res) = node["r"]["reserve"].as_array() {
                for q in res.iter().take(n).filter_map(Value::as_u64) {
                    if forward {
                        live.remove(&q);
                    } else {
                        live.insert(q);
                    }
                }
            }
            let cur = live.len() as u64;
            *peak_no_scratch = (*peak_no_scratch).max(cur);
            *peak_total = (*peak_total).max(cur);
        }
        "measureReset" | "ffPhase" => {
            if let Some(q) = node["q"].as_u64() {
                live.insert(q);
            }
            let cur = live.len() as u64;
            *peak_no_scratch = (*peak_no_scratch).max(cur);
            *peak_total = (*peak_total).max(cur);
        }
        _ => {
            let mut touched = BTreeSet::new();
            collect_used_qubits(node, &mut touched);
            live.extend(touched);
            let sc = scratch_for_node(node, negation);
            *peak_scratch = (*peak_scratch).max(sc);
            let cur = live.len() as u64;
            *peak_no_scratch = (*peak_no_scratch).max(cur);
            *peak_total = (*peak_total).max(cur + sc);
        }
    }
}

/// Strictly validate a `forshor.mlowgate/v1` JSON document and extract its causal `ReadoutStructure`.
pub fn validate_mlowgate(doc: &Value) -> Result<ReadoutStructure> {
    let obj = doc.as_object().ok_or("mlowgate_object")?;
    check_exact_keys(obj, ENVELOPE_KEYS)?;
    if obj["schema"].as_str() != Some(MLOWGATE_SCHEMA) {
        return Err("mlowgate_schema");
    }
    if obj["bit_order"].as_str() != Some(BIT_ORDER) {
        return Err("mlowgate_bit_order");
    }
    if obj["angle_unit"].as_str() != Some(ANGLE_UNIT) {
        return Err("mlowgate_angle_unit");
    }
    if obj["record"].as_str() != Some(RECORD_TEXT) {
        return Err("mlowgate_record_text");
    }
    if obj["ff_angle_rule"].as_str() != Some(FF_ANGLE_RULE_TEXT) {
        return Err("mlowgate_ff_rule_text");
    }
    let num_meas = bounded_nat(&obj["num_measurements"])?;

    let circuit = obj["circuit"].as_object().ok_or("mlowgate_circuit")?;
    check_exact_keys(circuit, &["op", "body"])?;
    if circuit["op"].as_str() != Some("seq") {
        return Err("mlowgate_circuit");
    }
    let body = circuit["body"].as_array().ok_or("mlowgate_circuit")?;

    let meta = obj["meta"].as_object().ok_or("mlowgate_meta")?;
    let control = bounded_nat(meta.get("control").ok_or("mlowgate_control")?)?;
    if let Some(r_val) = meta.get("rounds") {
        let rounds = bounded_nat(r_val)?;
        if rounds != num_meas {
            return Err("mlowgate_rounds_mismatch");
        }
    }
    if let Some(fr_val) = meta.get("full_rounds") {
        bounded_nat(fr_val)?;
    }
    if let Some(layout_val) = meta.get("layout") {
        let layout = layout_val.as_object().ok_or("mlowgate_layout")?;
        for reg_name in ["x", "data", "work", "scratch"] {
            if let Some(rv) = layout.get(reg_name) {
                parse_ext_reg(rv)?;
            }
        }
        if let Some(fv) = layout.get("flag") {
            bounded_nat(fv)?;
        }
    }

    let mut measured: Vec<u64> = Vec::new();
    let mut ff_js: Vec<u64> = Vec::new();
    let mut h_on_control = 0u64;

    for node in body {
        let nobj = node.as_object().ok_or("mlowgate_node")?;
        let op = nobj.get("op").and_then(Value::as_str).ok_or("mlowgate_op")?;
        match op {
            "measureReset" => {
                check_exact_keys(nobj, &["op", "q"])?;
                let q = bounded_nat(&nobj["q"])?;
                if q != control {
                    return Err("mlowgate_control_mismatch");
                }
                measured.push(q);
            }
            "ffPhase" => {
                check_exact_keys(nobj, &["op", "q", "j"])?;
                let q = bounded_nat(&nobj["q"])?;
                if q != control {
                    return Err("mlowgate_control_mismatch");
                }
                let j = bounded_nat(&nobj["j"])?;
                let j_u32 = u32::try_from(j).map_err(|_| "mlowgate_ff_j_limit")?;
                if u64::from(j_u32) > forshor_schema::geometry::limits::MAX_FF_J {
                    return Err("mlowgate_ff_j_limit");
                }
                if j > measured.len() as u64 {
                    return Err("mlowgate_noncausal_ffphase");
                }
                let sample_rec = vec![0u8; j_u32 as usize];
                let _ = ff_angle_exact(j_u32, &sample_rec)?;
                ff_js.push(j);
            }
            _ => {
                check_unitary_node(node, 1)?;
                if op == "H" && nobj["q"].as_u64() == Some(control) {
                    h_on_control += 1;
                }
            }
        }
    }

    if num_meas != measured.len() as u64 {
        return Err("mlowgate_measurement_count_mismatch");
    }

    let measured_unique: Vec<u64> = measured
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let ff_nontrivial = ff_js.iter().filter(|&&j| j >= 1).count() as u64;
    Ok(ReadoutStructure {
        control,
        rounds: measured.len() as u64,
        measure_resets: measured.len() as u64,
        ff_phases: ff_js.len() as u64,
        ff_nontrivial,
        ff_js,
        h_on_control,
        measured_qubits: measured_unique,
    })
}

/// Strictly validate and recount a `forshor.mlowgate/v1` document into a 100% float-free JSON report.
pub fn validate_and_recount_mlowgate(
    doc: &Value,
    negation: NegationMethod,
    sliced_add: bool,
) -> Result<Value> {
    let readout = validate_mlowgate(doc)?;
    let mut op_counts: BTreeMap<String, u64> = BTreeMap::new();
    let resources = node_resources(&doc["circuit"], negation, sliced_add, &mut op_counts);
    let mut used = BTreeSet::new();
    collect_used_qubits(&doc["circuit"], &mut used);
    let (base_set, x_width) = layout_base_set(doc);
    let mut live: BTreeSet<u64> = base_set.clone().unwrap_or_default();
    let mut peak_total = live.len() as u64;
    let mut peak_no_scratch = peak_total;
    let mut peak_scratch = 0u64;
    walk_peak_live(
        &doc["circuit"],
        true,
        negation,
        &mut live,
        &mut peak_total,
        &mut peak_no_scratch,
        &mut peak_scratch,
    );
    let used_q = used.len() as u64;
    let max_q_idx = used.iter().next_back().copied().unwrap_or(0);
    let static_q = used_q + resources.clean_anc;

    // 100% float-free Ross-Selinger T-count pricing at board pool delta/2 = 1/200!
    let rots = resources.rotations();
    let t_base = resources.t_base();
    let pricing_json = if rots == 0 {
        json!({
            "t_base": t_base.to_string(),
            "rotations": "0",
            "t_rot_ceil": "0",
            "t_total_num": t_base.to_string(),
            "t_total_den": "1",
            "t_total_ceil": t_base.to_string(),
            "cost_basis": "EXACT"
        })
    } else {
        let eps_num = BigUint::one();
        let eps_den = BigUint::from(rots) * 200u32;
        let rot_price = price_rotations(
            RotationPricingMode::RossSelingerFit,
            rots,
            &eps_num,
            &eps_den,
        )
        .map_err(|_| "mlowgate_pricing")?;
        let t_tot_ceil = t_base
            .checked_add(rot_price.total_t_ceil)
            .ok_or("mlowgate_pricing")?;
        json!({
            "t_base": t_base.to_string(),
            "rotations": rots.to_string(),
            "per_rot_t_num": rot_price.per_rot_t_num,
            "per_rot_t_den": rot_price.per_rot_t_den,
            "t_rot_num": rot_price.total_t_num,
            "t_rot_den": rot_price.total_t_den,
            "t_rot_ceil": rot_price.total_t_ceil.to_string(),
            "t_total_ceil": t_tot_ceil.to_string(),
            "cost_basis": "FIT"
        })
    };

    Ok(json!({
        "schema": MLOWGATE_SCHEMA,
        "negation": negation.as_str(),
        "sliced_add": sliced_add,
        "readout": {
            "control": readout.control,
            "rounds": readout.rounds,
            "measure_resets": readout.measure_resets,
            "ff_phases": readout.ff_phases,
            "ff_nontrivial": readout.ff_nontrivial,
            "ff_js": readout.ff_js,
            "h_on_control": readout.h_on_control,
            "measured_qubits": readout.measured_qubits
        },
        "resources": {
            "h": resources.h.to_string(),
            "x": resources.x.to_string(),
            "cnot": resources.cnot.to_string(),
            "toffoli": resources.toffoli.to_string(),
            "rz": resources.rz.to_string(),
            "clean_anc": resources.clean_anc,
            "measurements": resources.measurements.to_string(),
            "ff_phases": resources.ff_phases.to_string(),
            "ff_nontrivial": resources.ff_nontrivial.to_string(),
            "total_unitary_gates": resources.total_unitary_gates().to_string(),
            "t_base": t_base.to_string(),
            "rotations": rots.to_string(),
            "lean_rz_all": resources.lean_rz_all().to_string()
        },
        "qubits": {
            "used_qubits": used_q,
            "max_qubit_index": max_q_idx,
            "peak_live_qubits": peak_total,
            "peak_live_without_scratch": peak_no_scratch,
            "peak_scratch": peak_scratch,
            "static_qubit_count": static_q,
            "layout_base_qubits": base_set.map(|s| s.len() as u64),
            "exponent_width": x_width
        },
        "op_counts": op_counts,
        "pricing": pricing_json
    }))
}

/// Parse an optional `mlowgate` overlay payload on `board: "compose"`.
/// Accepts either a raw `forshor.mlowgate/v1` document OR `{"document": <doc>, "negation": ..., "sliced_add": ...}`.
pub fn parse_and_import_overlay(spec: &Value) -> Result<Value> {
    let obj = spec.as_object().ok_or("mlowgate_object")?;
    if obj.contains_key("document") {
        for k in obj.keys() {
            if !matches!(k.as_str(), "document" | "negation" | "sliced_add") {
                return Err("mlowgate_fields");
            }
        }
        let neg = match obj.get("negation") {
            None => NegationMethod::OneQubit,
            Some(v) => NegationMethod::parse(v.as_str().ok_or("mlowgate_negation")?)?,
        };
        let sliced = match obj.get("sliced_add") {
            None => false,
            Some(Value::Bool(b)) => *b,
            _ => return Err("mlowgate_fields"),
        };
        validate_and_recount_mlowgate(&obj["document"], neg, sliced)
    } else {
        validate_and_recount_mlowgate(spec, NegationMethod::OneQubit, false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_mlowgate_doc() -> Value {
        json!({
            "schema": MLOWGATE_SCHEMA,
            "bit_order": BIT_ORDER,
            "angle_unit": ANGLE_UNIT,
            "record": RECORD_TEXT,
            "ff_angle_rule": FF_ANGLE_RULE_TEXT,
            "num_measurements": 2,
            "meta": {
                "control": 0,
                "rounds": 2,
                "layout": {
                    "data": {"active": [1, 2], "reserve": [3]},
                    "work": {"active": [4, 5], "reserve": []},
                    "scratch": {"active": [6, 7], "reserve": []},
                    "flag": 8
                }
            },
            "circuit": {
                "op": "seq",
                "body": [
                    {"op": "X", "q": 1},
                    {"op": "H", "q": 0},
                    {"op": "Toffoli", "c1": 0, "c2": 1, "target": 4},
                    {"op": "Phase", "q": 4, "angle": {"num": 1, "den": 8, "unit": "pi"}},
                    {"op": "ffPhase", "q": 0, "j": 0},
                    {"op": "H", "q": 0},
                    {"op": "measureReset", "q": 0},
                    {"op": "H", "q": 0},
                    {"op": "AddScaled", "dst": {"active": [4, 5], "reserve": []}, "src": {"active": [1, 2], "reserve": []}, "negSrc": false, "shift": 0},
                    {"op": "ffPhase", "q": 0, "j": 1},
                    {"op": "H", "q": 0},
                    {"op": "measureReset", "q": 0}
                ]
            }
        })
    }

    #[test]
    fn mlowgate_v1_valid_recount_and_ff_angle() {
        let doc = sample_mlowgate_doc();
        let rep = validate_and_recount_mlowgate(&doc, NegationMethod::OneQubit, false)
            .expect("valid mlowgate/v1");
        assert_eq!(rep["schema"], MLOWGATE_SCHEMA);
        assert_eq!(rep["readout"]["rounds"], 2);
        assert_eq!(rep["readout"]["h_on_control"], 4);
        assert_eq!(rep["readout"]["ff_phases"], 2);
        assert_eq!(rep["readout"]["ff_nontrivial"], 1);
        // 1 explicit Toffoli + Cuccaro(w=2) = 2*2 - 3 = 1 Toffoli => 2 Toffolis => t_base = 8
        assert_eq!(rep["resources"]["toffoli"], "2");
        assert_eq!(rep["resources"]["t_base"], "8");
        // 1 unitary Phase + 1 nontrivial ffPhase (j=1) => 2 rotations
        assert_eq!(rep["resources"]["rotations"], "2");
        assert_eq!(rep["resources"]["measurements"], "2");
        assert_eq!(rep["qubits"]["layout_base_qubits"], 9);
        assert_eq!(rep["qubits"]["peak_scratch"], 1);
        assert_eq!(rep["qubits"]["peak_live_qubits"], 10);

        // Exact dyadic rational feed-forward angle: rec=[1, 0], j=2 => -(1/4 + 0/2) = -1/4
        let (num, den) = ff_angle_exact(2, &[1, 0]).unwrap();
        assert_eq!(num, BigInt::from(-1));
        assert_eq!(den, BigUint::from(4u32));
        let (num0, den0) = ff_angle_exact(0, &[1]).unwrap();
        assert_eq!(num0, BigInt::zero());
        assert_eq!(den0, BigUint::one());
    }

    #[test]
    fn mlowgate_v1_negative_controls_fail_closed() {
        // 1. Extra envelope field refused
        let mut extra = sample_mlowgate_doc();
        extra["evil"] = json!(1);
        assert_eq!(validate_mlowgate(&extra).unwrap_err(), "mlowgate_fields");

        // 2. Non-causal ffPhase (j=1 before any measureReset) refused
        let mut noncausal = sample_mlowgate_doc();
        noncausal["circuit"]["body"][4]["j"] = json!(1);
        assert_eq!(
            validate_mlowgate(&noncausal).unwrap_err(),
            "mlowgate_noncausal_ffphase"
        );

        // 3. Nested measureReset inside unitary seq refused
        let mut nested = sample_mlowgate_doc();
        nested["circuit"]["body"][0] = json!({"op": "seq", "body": [{"op": "measureReset", "q": 0}]});
        assert_eq!(
            validate_mlowgate(&nested).unwrap_err(),
            "mlowgate_nested_measurement"
        );

        // 4. Duplicate qubits in CNOT / Toffoli refused
        let mut bad_tof = sample_mlowgate_doc();
        bad_tof["circuit"]["body"][2]["c2"] = json!(0);
        assert_eq!(
            validate_mlowgate(&bad_tof).unwrap_err(),
            "mlowgate_duplicate_qubit"
        );

        // 5. Wrong control wire on measureReset refused
        let mut bad_ctrl = sample_mlowgate_doc();
        bad_ctrl["circuit"]["body"][6]["q"] = json!(1);
        assert_eq!(
            validate_mlowgate(&bad_ctrl).unwrap_err(),
            "mlowgate_control_mismatch"
        );

        // 6. num_measurements mismatch refused
        let mut bad_cnt = sample_mlowgate_doc();
        bad_cnt["num_measurements"] = json!(3);
        bad_cnt["meta"]["rounds"] = json!(3);
        assert_eq!(
            validate_mlowgate(&bad_cnt).unwrap_err(),
            "mlowgate_measurement_count_mismatch"
        );

        // 7. Zero denominator in Phase angle refused
        let mut bad_ang = sample_mlowgate_doc();
        bad_ang["circuit"]["body"][3]["angle"]["den"] = json!(0);
        assert_eq!(validate_mlowgate(&bad_ang).unwrap_err(), "mlowgate_angle");

        // 8. ff_angle_exact refuses short record (< j) as mlowgate_noncausal_ffphase.
        assert_eq!(
            ff_angle_exact(2, &[1]).unwrap_err(),
            "mlowgate_noncausal_ffphase"
        );
        assert_eq!(
            ff_angle_exact(1, &[]).unwrap_err(),
            "mlowgate_noncausal_ffphase"
        );

        // 9. ExtReg active/reserve overlap inside check_unitary_node refused.
        let mut bad_ext = sample_mlowgate_doc();
        bad_ext["circuit"]["body"][8] = json!({
            "op": "Negate",
            "r": {"active": [4, 5], "reserve": [5, 6]}
        });
        assert_eq!(
            validate_mlowgate(&bad_ext).unwrap_err(),
            "mlowgate_duplicate_qubit"
        );

        // 10. AddScaled aliasing dst and src refused.
        let mut bad_add = sample_mlowgate_doc();
        bad_add["circuit"]["body"][8]["src"] = json!({"active": [1, 4], "reserve": []});
        assert_eq!(
            validate_mlowgate(&bad_add).unwrap_err(),
            "mlowgate_duplicate_qubit"
        );
    }

    #[test]
    fn ff_j_bounds() {
        let rec = vec![0u8; 32_769];
        assert!(ff_angle_exact(32_768, &rec).is_ok());
        assert_eq!(ff_angle_exact(32_769, &rec).unwrap_err(), "mlowgate_ff_j_limit");
    }
}
