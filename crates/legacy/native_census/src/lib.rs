//! Integer component census for the #397 reference order-finding template at width `n`.
#![forbid(unsafe_code)]

use legacy_shared::dims::Dims;
use legacy_shared::census_product::{add_circuit, negate, Cost, Engine, Route};
use legacy_shared::census_table as table;
use forshor_schema::geometry::OrderFindingGeometry;
use serde::Deserialize;
use serde_json::{json, Value};

type Result<T> = std::result::Result<T, String>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    mode: String,
    bands: Vec<table::Band>,
    tree: Option<Vec<usize>>,
    #[serde(default = "exact_default")]
    exact_widths: bool,
    #[serde(default)]
    scratch_negation: bool,
    #[serde(default = "overflow_default")]
    overflow: String,
    #[serde(default)]
    sliced_add: bool,
    #[serde(default)]
    adder: Option<String>,
}

// B1.5 native/src/wire.rs permits omitted selectors.
fn exact_default() -> bool {
    true
}

fn overflow_default() -> String {
    "grow".into()
}

/// The adder circuit the request names (default Cuccaro).
pub fn gidney(request: &Value) -> Result<bool> {
    match request.get("adder").map(|v| v.as_str()) {
        None | Some(Some("cuccaro")) => Ok(false),
        Some(Some("gidney")) => Ok(true),
        _ => Err("adder".into()),
    }
}

fn policy(request: &Value) -> Result<(Vec<table::Table>, Route)> {
    let req: Request =
        serde_json::from_value(request.clone()).map_err(|e| format!("census request: {e}"))?;
    if req.mode != "PhaseProduct"
        || !req.exact_widths
        || req.scratch_negation
        || req.sliced_add
        || !matches!(req.adder.as_deref(), None | Some("cuccaro") | Some("gidney"))
        || req.overflow != "grow"
    {
        return Err(
            "census requires exact PhaseProduct, grow, one-qubit negation, unsliced add".into(),
        );
    }
    let tables = table::compile(req.bands)?;
    let root = match &req.tree {
        None if request.get("tree").is_none() => Route::Bands,
        Some(tree) if tree.len() <= 1_000_000 => {
            let mut input = tree.as_slice();
            let root = Route::parse(&mut input, &tables, 0)?;
            if !input.is_empty() {
                return Err("trailing tree data".into());
            }
            root
        }
        _ => return Err("invalid tree or census tree length limit".into()),
    };
    Ok((tables, root))
}

/// #397 hybrid_census._twiddles: at every split take the high t bits
/// of each child, then add its sign bit. The original recursion stays intact.
pub fn arithmetic_ct(
    request: &Value,
    geo: &OrderFindingGeometry,
    width: u64,
    t: u64,
) -> Result<(u64, u64, u64, u64, u64)> {
    if !(2..=geo.scratch_w).contains(&width) || t == 0 {
        return Err("CT dimensions".into());
    }
    let (tables, root) = policy(request)?;
    let mut engine = Engine::with_adder(gidney(request)?);
    let mut nodes = std::collections::BTreeMap::from([(width, 1u64)]);
    let mut total = Cost::default();
    let mut workspace = 0;
    let mut signed = Cost::default();
    let mut signed_workspace = 0;
    while let Some((n, copies)) = nodes.pop_last() {
        if n < 2 {
            continue;
        }
        let (l, r) = (n / 2, n - n / 2);
        for size in [l, r] {
            *nodes.entry(size).or_default() += copies;
        }
        let part = engine.product(&tables, &root, t.min(l) + 1, t.min(r) + 1)?;
        total.add(part.cost, copies)?;
        signed.add(
            Cost {
                base: part.signed_saving,
                rotations: 0,
            },
            copies,
        )?;
        signed_workspace = signed_workspace.max(part.signed_workspace);
        workspace = workspace.max(2 + part.peak);
    }
    Ok((
        total.base,
        total.rotations,
        workspace,
        signed.base,
        signed_workspace,
    ))
}

/// Rebuild the odd-modulus HRS template from the selected arithmetic. Its
/// two operand pools are distinct from the scratch model's register pools.
/// The exact core sets their capacities even when some QFTs are later cut.
pub fn hybrid(request: &Value, geo: &OrderFindingGeometry) -> Result<Value> {
    let d = Dims::new(geo);
    let (tables, root) = policy(request)?;
    let mut engine = Engine::with_adder(gidney(request)?);
    let data = engine.qft(&tables, &root, d.data + 1)?;
    let wide = engine.qft(&tables, &root, d.data + 2)?;
    let work = engine.qft(&tables, &root, d.work)?;
    let exponent = engine.qft(&tables, &root, d.x)?;
    let square = engine.product(&tables, &root, d.side, d.side)?;
    let load = engine.product(&tables, &root, d.data + 1, d.side)?;
    let unload = engine.product(&tables, &root, d.data + 2, d.side)?;
    let subtract = engine.product(&tables, &root, d.side, d.data + 2)?;
    let site3 = engine.product(&tables, &root, 2, d.data + 2)?;
    let mut x_cap = 0;
    let mut z_cap = 0;
    for summary in [data, wide, work] {
        x_cap = x_cap.max(summary.rx - 1);
        z_cap = z_cap.max(summary.rz - 1);
    }
    for summary in [load, unload, subtract, site3] {
        x_cap = x_cap.max(summary.rx);
        z_cap = z_cap.max(summary.rz);
    }
    let mut extra = json!({});
    let mut signed = json!({});
    for (name, summary) in [
        ("qft1", work),
        ("qft2", data),
        ("qft5", work),
        ("cmpCarry", data),
        ("cmpAccum", data),
        ("cmpLow", work),
        ("cmpLowM", work),
        ("cmpWide", wide),
        ("site3", site3),
    ] {
        signed[name] = json!([summary.signed_saving, summary.signed_workspace]);
    }
    let mut peak = json!({"cmpWide":wide.peak,"site3":2+site3.peak,"exponent":exponent.peak,
        "qft1":work.peak,"qft5":work.peak,"qft2":data.peak,"cmpLow":work.peak,
        "cmpLowM":work.peak,"cmpAccum":data.peak,"cmpCarry":data.peak,"site4High":0});
    for (name, x, z, plain, controlled) in [
        ("load", d.data + 1, d.side, load, true),
        ("unload", d.data + 2, d.side, unload, true),
        ("subtract", d.side, d.data + 2, subtract, false),
        ("site4Low", d.side, d.data + 2, subtract, false),
    ] {
        let (dx, dz) = (d.side - x, d.side - z);
        let fits = dx <= x_cap && square.rx <= x_cap - dx && dz <= z_cap && square.rz <= z_cap - dz;
        let member = if fits { square } else { plain };
        signed[name] = json!([member.signed_saving, member.signed_workspace]);
        let mut cost = member.cost;
        if controlled {
            cost = cost.controlled()?;
        }
        extra[name] = json!([cost.base, cost.rotations]);
        let nominal = 2 + dx + dz + square.peak;
        let active = if fits { nominal } else { 2 + plain.peak };
        peak[name] = json!(nominal.max(active));
    }
    for (name, summary) in [("site3", site3), ("cmpWide", wide)] {
        extra[name] = json!([summary.cost.base, summary.cost.rotations]);
    }
    Ok(json!({"extra":extra,"peak":peak,"pool_caps":[x_cap,z_cap],"signed":signed}))
}

/// Input must already have passed B1.5, including table and point validation.
/// Returns the six component fields of a reference ledger.
/// The template's own adders per round, one (DATA+1)-bit and four
/// SCRATCH-bit adds, by the adder law (`census_product::add_circuit`).
/// Returns (Toffoli-class units, ancillas of the widest add).
fn template_adders(gidney: bool, d: &Dims) -> (u64, u64) {
    let (data, data_anc) = add_circuit(d.data + 1, gidney);
    let (scratch, scratch_anc) = add_circuit(d.scratch, gidney);
    (data + 4 * scratch, data_anc.max(scratch_anc))
}

pub fn derive(request: &Value, geo: &OrderFindingGeometry) -> std::result::Result<Value, String> {
    let d = Dims::new(geo);
    let (tables, root) = policy(request)?;
    let mut engine = Engine::with_adder(gidney(request)?);
    let data = engine.qft(&tables, &root, d.data + 1)?;
    let work = engine.qft(&tables, &root, d.work)?;
    let iqft = engine.qft(&tables, &root, d.x)?;
    let scratch = engine.qft(&tables, &root, d.scratch)?;
    let square = engine.product(&tables, &root, d.side, d.side)?;
    let step1 = engine.product(&tables, &root, d.data + 1, d.side)?;
    let step5 = engine.product(&tables, &root, d.data + 2, d.side)?;
    let step2 = engine.product(&tables, &root, d.side, d.data + 2)?;
    let step4 = engine.product(&tables, &root, d.side, d.scratch + 1)?;

    // policy_shor_ir.workspace_need, less the two data and one work/scratch
    // bits already allocated by raw_sites. Reserve fit guards affect cost only.
    let y_cap = (data.workspace()? - 1)
        .max(step1.rx)
        .max(step5.rx)
        .max(step2.rz);
    let w_cap = (work.workspace()? - 1)
        .max(step1.rz)
        .max(step5.rz)
        .max(step2.rx)
        .max(step4.rx);
    let s_cap = (scratch.workspace()? - 1).max(step4.rz);
    let calls = [
        (
            "Step 1: controlled phase product (data+1 x work+1), balanced",
            d.data + 1,
            d.side,
            step1,
            y_cap,
            w_cap,
            true,
        ),
        (
            "Step 5: controlled phase product (data+2 x work+1), balanced",
            d.data + 2,
            d.side,
            step5,
            y_cap,
            w_cap,
            true,
        ),
        (
            "Step 2: phase product (work+1 x data+2), balanced",
            d.side,
            d.data + 2,
            step2,
            w_cap,
            y_cap,
            false,
        ),
        (
            "Step 4 cmpLtNW: phase product (work+1 x scratch+1), balanced",
            d.side,
            d.scratch + 1,
            step4,
            w_cap,
            s_cap,
            false,
        ),
    ];
    let mut parts = Vec::with_capacity(9);
    // Check the aggregate fits too, even though this interface emits only parts.
    let mut total = Cost::default();
    // The template step holds its widest adder's ancillas (Gidney: e - 1).
    let (template_units, template_anc) = template_adders(engine.gidney, &d);
    let mut measured_extra = 3u64
        .max(template_anc)
        .max(data.peak)
        .max(work.peak)
        .max(scratch.peak);
    for (description, x, z, plain, xc, zc, controlled) in calls {
        // Specialize Balanced.defaultPlan to these four calls. The first three
        // pad one side. Step 4 splits off 2347 bits; the 2052-bit top block
        // needs more padding than the low block. Both calls use 2348².
        let split = z == d.scratch + 1;
        let count = if split { 2 * d.x } else { d.x };
        let pad_x = d.side - x;
        let pad_z = if split {
            d.side - (z - (d.side - 1))
        } else {
            d.side - z
        };
        let fits = square.rx <= xc
            && pad_x <= xc - square.rx
            && square.rz <= zc
            && pad_z <= zc - square.rz;
        let (a, b, copies, mut cost) = if fits {
            (d.side, d.side, if split { 2 } else { 1 }, square.cost)
        } else {
            (x, z, 1, plain.cost)
        };
        // Preserve the historical high-water floor. On a failed fit the
        // selected rectangle can require *more* live space than that floor.
        let nominal = 2 + pad_x + pad_z + square.peak;
        let selected = if fits { nominal } else { 2 + plain.peak };
        let phase_extra = nominal.max(selected);
        measured_extra = measured_extra.max(phase_extra);
        if controlled {
            cost = cost.controlled()?;
        }
        let mut part = Cost::default();
        part.add(cost, copies * count)?;
        total.add(part, 1)?;
        let site = if controlled {
            "cphase_product"
        } else {
            "phase_product"
        };
        parts.push(
            json!({"site":format!("balanced_{site}"), "description":description,
            "xw":x, "zw":z, "count":count, "base":part.base, "rotations":part.rotations,
            "phase_extra":phase_extra,"nominal_extra":nominal,"selected_extra":selected,
            "placement":if fits {"balanced"}else{"rectangle"},
            "expansion":[{"site":site, "xw":a, "zw":b, "count":copies}]}),
        );
    }
    for (description, width, count, summary) in [
        ("QFT on data+1", d.data + 1, 2 * d.x, data),
        ("QFT on work", d.work, 2 * d.x, work),
        ("final QFT on the exponent register", d.x, 1, iqft),
        ("Step 4 cmpLtNW: QFT on scratch", d.scratch, 4 * d.x, scratch),
    ] {
        let mut part = Cost::default();
        part.add(summary.cost, count)?;
        total.add(part, 1)?;
        parts.push(
            json!({"site":"qft", "description":description, "xw":width, "zw":0,
            "count":count, "base":part.base, "rotations":part.rotations, "expansion":null}),
        );
    }
    // core.add_scaled = [(2049,X),(4398,4X)]; core.negate = [(4398,6X)].
    // Each add is priced by the request's adder law, like every other add.
    let own = 4 * d.x * (template_units + 6 * negate(d.scratch));
    total.add(
        Cost {
            base: own,
            rotations: 0,
        },
        1,
    )?;
    parts.push(json!({"site":"own", "description":"the template's own arithmetic (Step 3 and Step 4 adders, negates; Clifford gates)",
        "xw":null, "zw":null, "count":1, "base":own, "rotations":0, "expansion":null}));
    Ok(
        json!({"parts":parts, "iqft":6, "widths":{"xW":d.x, "yW":d.data, "workW":d.work, "scratchW":d.scratch},
        "base_registers": d.x + d.data + 1 + d.work + d.scratch + 1,
        "coherent_extra":measured_extra.max(iqft.peak), "measured_extra":measured_extra,"iqft_extra":iqft.peak}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request() -> Value {
        json!({
            "mode": "PhaseProduct",
            "overflow": "grow",
            "exact_widths": true,
            "scratch_negation": false,
            "bands": [{
                "k": 2,
                "threshold": 14,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [[4,0],[2,1],[3,0,1,0,0],[4,0],[2,1],[3,0,1,0,0],[3,0,1,0,0],[4,0],[3,0,1,1,0]]
            }]
        })
    }

    #[test]
    fn legacy_census_2048_identical() {
        let row = derive(&request(), &OrderFindingGeometry::for_n(2048).unwrap()).unwrap();
        assert_eq!(row["widths"], json!({"xW": 4096, "yW": 2048, "workW": 2347, "scratchW": 4398}));
        assert_eq!(row["base_registers"], 12891);
    }

    #[test]
    fn legacy_census_follows_the_geometry() {
        let mut last = 0;
        for n in [128u32, 2048, 4096, 16384] {
            let geo = OrderFindingGeometry::for_n(n).unwrap();
            let row = derive(&request(), &geo).unwrap();
            assert_eq!(row["widths"]["yW"], n);
            assert_eq!(row["widths"]["xW"], geo.x_w);
            let registers = row["base_registers"].as_u64().unwrap();
            assert!(registers > last);
            last = registers;
        }
    }
}
