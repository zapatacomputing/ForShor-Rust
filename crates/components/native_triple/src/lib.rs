//! One grow PhaseTripleProduct, on the #397 logical (pre-synthesis) basis.
//! The caller supplies a B1.5-checked program: in particular point order,
//! distinctness, exact shifts and restoration are already established.
#![forbid(unsafe_code)]

use native_param::table;

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};

type Result<T> = std::result::Result<T, String>;

// Together these bounds keep every local tariff and the sum of all path
// growth in u64. DAG multiplicities and accumulated totals use BigUint.
const MAX_WIDTH: u64 = 65_536;
const MAX_OPS: usize = 65_536;

struct Band {
    table: table::Table,
    add_shifts: Vec<u64>,
}

pub fn validate(request: &Value) -> Result<()> {
    if request.get("tree").is_some() {
        return Err("PTP tree unavailable".into());
    }
    compile(request).map(drop)
}

fn compile(request: &Value) -> Result<Vec<Band>> {
    let bands = request["bands"].as_array().ok_or("missing PTP bands")?;
    if !(1..=4096).contains(&bands.len()) {
        return Err("expected 1..4096 PTP bands".into());
    }
    let mut remaining = MAX_OPS;
    let mut programs = Vec::new();
    let mut shifts = Vec::new();
    for band in bands {
        let k = band["k"]
            .as_u64()
            .filter(|k| (2..=64).contains(k))
            .ok_or("PTP k outside 2..8")? as usize;
        let ops = band["ops"].as_array().ok_or("missing PTP operations")?;
        remaining = remaining.checked_sub(ops.len()).ok_or("PTP operation limit")?;
        let points = band["points"].as_array().ok_or("missing PTP points")?;
        if points.len() != 3 * k - 2 {
            return Err("PTP point count".into());
        }

        // The shared interpreter expects 2k-1 read-only markers. Project
        // only those markers, preserving EVERY mutation in program order.
        // We use only its common width, never its per-point child widths.
        let mut markers = 0;
        let mut program = band.clone();
        program["points"] = json!(&points[..2 * k - 1]);
        let projected = program["ops"].as_array_mut().ok_or("PTP operations")?;
        projected.retain(|op| {
            if op[0] == 4 {
                markers += 1;
                return markers <= 2 * k - 1;
            }
            true
        });
        if markers != points.len() {
            return Err("PTP checkpoint count".into());
        }
        let add_shifts = projected.iter()
            .filter(|op| op[0] == 3)
            .map(|op| op[4].as_u64().ok_or("PTP adder shift"))
            .collect::<std::result::Result<_, _>>()?;
        shifts.push(add_shifts);
        programs.push(serde_json::from_value(program).map_err(|e| format!("PTP band: {e}"))?);
    }
    Ok(table::compile(programs)?
        .into_iter()
        .zip(shifts)
        .map(|(table, add_shifts)| Band { table, add_shifts })
        .collect())
}

// 11B.5 tariffs/src/lib.rs and guard/src/units.rs, extended to MAX_WIDTH.
fn local(band: &Band, w: u64, scratch: bool, sliced: bool) -> (u64, u64, u64) {
    let t = &band.table;
    let negate = if scratch {
        (2 * w).saturating_sub(3)
    } else if w % 2 == 0 {
        (12 * w).saturating_sub(28)
    } else {
        (10 * w).saturating_sub(18)
    };
    let ands = if sliced {
        band.add_shifts.iter().map(|s| (w - 1).saturating_sub(*s)).sum()
    } else {
        t.adds * (w - 1)
    };
    let extra = if scratch && t.negates != 0 {
        w + 1
    } else {
        u64::from(t.adds + t.negates != 0)
    };
    (3 * t.negates * negate, 3 * ands, extra)
}

fn count(n: &BigUint) -> Value {
    n.to_u64().map_or_else(|| Value::String(n.to_string()), Value::from)
}

/// `levels` is a compressed DAG: each internal row has `children` parallel
/// edges to the next row. Local gate terms are per call; workspace follows
/// one path, independent of the multiplicity of an edge.
pub fn derive(request: &Value, n: u64) -> Result<Value> {
    if !(2..=MAX_WIDTH).contains(&n) {
        return Err(format!("PTP width outside 2..={MAX_WIDTH}"));
    }
    if request["mode"] != "PhaseTripleProduct"
        || request.get("overflow").is_some_and(|v| v != "grow")
        || request.get("exact_widths").is_some_and(|v| v != true)
        || request.get("tree").is_some()
    {
        return Err("expected exact grow PhaseTripleProduct bands".into());
    }
    let flag = |key: &str| match request.get(key) {
        None => Ok(false),
        Some(v) => v.as_bool().ok_or("expected boolean PTP selector"),
    };
    let scratch = flag("scratch_negation")?;
    let sliced = flag("sliced_add")?;
    if scratch && sliced {
        return Err("PTP sliced add conflicts with scratch negation".into());
    }
    let bands = compile(request)?;
    let mut levels = Vec::new();
    let mut w = n;
    let mut nodes = BigUint::one();
    let mut toffoli = BigUint::zero();
    let mut ands = BigUint::zero();
    let mut growth = 0;
    let mut clean = 0;
    while let Some((i, band)) = bands.iter().enumerate().find(|(_, b)| b.table.threshold <= w) {
        let k = band.table.k;
        if k > w {
            return Err(format!("PTP band {i} radix exceeds width {w}"));
        }
        // For a checked PTP at least one point mixes the top and a lower
        // limb. Its integer range spans more than the signed top box since
        // w/k >= 1. Thus the PP interpreter's top+1 floor is redundant.
        let child = band.table.widths(w, w).0;
        if child >= w {
            return Err(format!("nonshrinking PTP band {i}: {w} -> {child}"));
        }
        let (tof, add, extra) = local(band, child, scratch, sliced);
        let children = 3 * k - 2;
        let grow = 3 * (k * child).saturating_sub(w);
        levels.push(json!({"width":w, "band":i, "k":k, "child_width":child,
            "children":children, "nodes":count(&nodes), "growth":grow, "scratch":extra,
            "local":{"toffoli":tof, "and":add, "rotations":0}}));
        growth += grow;
        clean = clean.max(extra);
        toffoli += &nodes * tof;
        ands += &nodes * add;
        nodes *= children;
        w = child;
    }

    // Digital triple leaf: two untruncated products, four signed folds,
    // their inverses, and one rotation per nonredundant signed bit.
    let tof = 12 * w * w - 6 * w;
    let add = 20 * w - 8;
    let rot = 3 * w - 2;
    levels.push(json!({"width":w, "band":null, "children":0, "nodes":count(&nodes),
        "local":{"toffoli":tof, "and":add, "rotations":rot}}));
    toffoli += &nodes * tof;
    ands += &nodes * add;
    let rotations = &nodes * rot;
    let base = (&toffoli + &ands) * 4u32;
    Ok(json!({"width":n, "base_T":count(&base), "rotations":count(&rotations),
        "Q":3*n + growth + 2 + clean, "Q_label":"live_formula",
        "toffoli":count(&toffoli), "and":count(&ands), "leaves":count(&nodes),
        "leaf_width":w, "growth":growth, "scratch":clean, "levels":levels}))
}
