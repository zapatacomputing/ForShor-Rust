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

/// The 3-operand `signed_product` shell at `(wx, wy, wz)`:
/// `p1 = x*y` (signed shell, `4*wx*wy` Toffoli-class units) held while
/// `p2 = p1*z` (signed shell, `4*(wx+wy)*wz` Toffoli-class units) runs,
/// `max(wx+wy+wz-2, 1)` rotations, and `tariffs::triple_leaf_need(wx, wy, wz, true)`
/// clean qubits while it runs.
pub fn signed_shell(wx: u32, wy: u32, wz: u32) -> Option<(u64, u64, u64)> {
    let wxy = wx.checked_add(wy)?;
    let (tof1, _, _) = forshor_product::signed_shell(wx, wy)?;
    let (tof2, _, _) = forshor_product::signed_shell(wxy, wz)?;
    let tof = tof1.checked_add(tof2)?;
    let rot = (u64::from(wxy) + u64::from(wz)).saturating_sub(2).max(1);
    let need = forshor_product::triple_leaf_need(wx, wy, wz, true);
    Some((tof, rot, need))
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
    } else {
        native_param::product::negate(w)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sliced_add_and_scratch_negation_price_together() {
        // A node's side operations run one after another: the scratch
        // register (width + 1) and the add's carries are never live together,
        // and the two options' Toffoli/AND counts add.
        let band: Value = serde_json::from_str(r#"{"k": 4, "ops": [[3, 2, 0, 0, 0], [3, 1, 3, 0, 0], [3, 1, 2, 0, 0], [2, 2], [0, 2, 1], [3, 2, 1, 0, 0], [2, 2], [4, 0], [4, 1], [4, 2], [4, 3], [2, 2], [3, 2, 1, 0, 0], [3, 2, 3, 1, 2], [3, 2, 3, 0, 0], [3, 1, 0, 0, 1], [3, 1, 0, 0, 0], [0, 1, 1], [3, 1, 2, 0, 0], [0, 2, 1], [3, 2, 3, 0, 1], [3, 2, 3, 0, 0], [0, 2, 1], [3, 2, 1, 1, 0], [4, 1], [4, 2], [2, 2], [3, 2, 1, 0, 0], [1, 2, 2], [3, 1, 2, 0, 2], [3, 1, 2, 0, 1], [0, 2, 2], [3, 2, 0, 1, 4], [3, 2, 0, 0, 0], [3, 1, 3, 0, 4], [3, 1, 3, 1, 0], [1, 1, 1], [3, 1, 0, 1, 4], [3, 1, 0, 0, 0], [0, 2, 1], [3, 2, 1, 1, 0], [4, 1], [4, 2], [0, 2, 1], [3, 2, 1, 0, 2], [3, 2, 1, 0, 1], [1, 2, 3], [0, 1, 1], [3, 1, 2, 1, 2], [3, 1, 2, 0, 0], [0, 1, 2], [3, 1, 0, 0, 1], [3, 1, 0, 0, 0], [3, 2, 3, 0, 3], [3, 2, 3, 0, 2], [0, 2, 2], [3, 2, 0, 1, 2], [3, 2, 0, 0, 0], [3, 1, 3, 0, 5], [3, 1, 3, 0, 4], [2, 1], [4, 1], [4, 2], [2, 1], [3, 1, 2, 0, 0], [1, 1, 3], [3, 2, 1, 1, 2], [3, 2, 0, 1, 0], [1, 2, 4], [3, 1, 3, 1, 4]], "points": [[false, 0], [false, 1], [false, -1], [true, 0], [true, 2], [true, -2], [false, 2], [false, -2], [false, -4], [false, 4]], "threshold": 520}"#).unwrap();
        let req = |scratch: bool, sliced: bool| {
            json!({"mode": "PhaseTripleProduct", "bands": [band.clone()],
                   "scratch_negation": scratch, "sliced_add": sliced})
        };
        let r = |scratch, sliced| derive(&req(scratch, sliced), 2048).unwrap();
        let (plain, sl, sc, both) = (r(false, false), r(false, true), r(true, false), r(true, true));
        for field in ["toffoli", "and", "base_T"] {
            let f = |v: &Value| v[field].as_u64().unwrap();
            assert_eq!(f(&both) + f(&plain), f(&sl) + f(&sc), "{field}");
        }
        assert_eq!(both["Q"], sc["Q"]);
        assert_eq!(both["rotations"], sc["rotations"]);
    }

    #[test]
    fn signed_triple_shell_law() {
        for (w, need) in [(1u32, 8u64), (2, 15), (3, 22), (4, 29)] {
            let (tof, rot, n) = signed_shell(w, w, w).unwrap();
            assert_eq!(tof, 12 * u64::from(w) * u64::from(w));
            assert_eq!(rot, (3 * u64::from(w) - 2).max(1));
            assert_eq!(n, need);
        }
        assert_eq!(signed_shell(0, 2, 2), None);
    }
}
