//! #397 full-board sliced grow. No source qualification or registration lookup.
#![forbid(unsafe_code)]
mod table;

use forshor_schema::geometry::OrderFindingGeometry;
use legacy_shared::dims::Dims;
use num_bigint::BigUint;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use table::Table;

type Result<T> = std::result::Result<T, String>;
const OVERFLOW: &str = "sliced count overflow";
const IQFT: usize = 6;
const SITES: [&str; 9] = [
    "step1", "step5", "step2", "step4", "data", "work", "exponent", "scratch", "own",
];

fn number(value: &Value) -> Result<u64> {
    value
        .as_u64()
        .ok_or_else(|| "missing sliced integer".into())
}

fn add(total: &mut u64, unit: u64, count: u64) -> Result<()> {
    *total = total
        .checked_add(unit.checked_mul(count).ok_or(OVERFLOW)?)
        .ok_or(OVERFLOW)?;
    Ok(())
}

enum Route {
    Leaf,
    Bands,
    Node(usize, Vec<Route>),
}

fn parse(input: &mut &[usize], tables: &[Table], depth: usize) -> Result<Route> {
    if depth > 64 {
        return Err("sliced tree depth".into());
    }
    match *input {
        [0, tail @ ..] => {
            *input = tail;
            Ok(Route::Leaf)
        }
        [1, tail @ ..] => {
            *input = tail;
            Ok(Route::Bands)
        }
        [2, index, count, tail @ ..] => {
            let table = tables.get(*index).ok_or("sliced tree index")?;
            if *count as u64 != 2 * table.k - 1 {
                return Err("sliced arity".into());
            }
            *input = tail;
            let children = (0..*count)
                .map(|_| parse(input, tables, depth + 1))
                .collect::<Result<_>>()?;
            Ok(Route::Node(*index, children))
        }
        _ => Err("invalid sliced tree".into()),
    }
}

// Full-path Qualtran Add / Subtract. One-bit replacement is CNOT, zero
// surviving bits remove the gate (sliced_add_overlay._leaf). The columns
// are rotation-free T, Clifford, and the separate CNOTCount metric.
// The T column is the selected adder circuit (Cuccaro 2w-3 Toffoli by
// default, Gidney w-1 ANDs), the same law as `tariffs::add_circuit`.
fn tariff(width: u64, negative: bool, gidney: bool) -> [u64; 3] {
    match width {
        0 => [0, 0, 0],
        1 => [0, 1, 1],
        w => [
            4 * if gidney { w - 1 } else { 2 * w - 3 },
            (if negative { 10 } else { 7 }) * w - 10,
            12 * w - 15,
        ],
    }
}

#[derive(Default)]
struct Counts {
    // (depth, working width, shift, negative) -> (nodes, shifted adders, saved T)
    levels: BTreeMap<(usize, u64, u64, bool), [u64; 3]>,
    saved: [u64; 3],
    widths: HashMap<(usize, u64, u64), (u64, Vec<u64>)>,
    gidney: bool,
}

impl Counts {
    fn for_request(request: &Value) -> Self {
        Self {
            gidney: request["adder"] == "gidney",
            ..Self::default()
        }
    }

    fn visit(
        &mut self,
        tables: &[Table],
        route: &Route,
        x: u64,
        z: u64,
        depth: usize,
        nodes: u64,
    ) -> Result<()> {
        if depth > 64 {
            return Err("sliced recursion depth".into());
        }
        let (index, children) = match route {
            Route::Leaf => return Ok(()),
            Route::Bands => {
                let Some(i) = tables.iter().position(|t| t.threshold <= x.max(z)) else {
                    return Ok(());
                };
                (i, None)
            }
            Route::Node(i, children) => (*i, Some(children)),
        };
        let table = &tables[index];
        let (width, narrow) = self
            .widths
            .entry((index, x, z))
            .or_insert_with(|| table.widths(x, z))
            .clone();
        if width >= x.max(z) {
            return Ok(());
        }
        for (&(shift, negative), &ops) in &table.shifts {
            let count = nodes.checked_mul(2 * ops).ok_or(OVERFLOW)?;
            let old = tariff(width, negative, self.gidney);
            let new = tariff(width.saturating_sub(shift), negative, self.gidney);
            let row = self
                .levels
                .entry((depth, width, shift, negative))
                .or_default();
            add(&mut row[0], nodes, 1)?;
            add(&mut row[1], count, 1)?;
            add(&mut row[2], old[0] - new[0], count)?;
            for i in 0..3 {
                add(&mut self.saved[i], old[i] - new[i], count)?;
            }
        }
        if let Some(children) = children {
            // Only explicit nodes narrow at checkpoints. The parent adder
            // still acts at the common width, on both sides of the product.
            for (child, w) in children.iter().zip(narrow) {
                self.visit(tables, child, w, w, depth + 1, nodes)?;
            }
        } else {
            let next = nodes.checked_mul(2 * table.k - 1).ok_or(OVERFLOW)?;
            self.visit(tables, route, width, width, depth + 1, next)?;
        }
        Ok(())
    }

    fn qft(
        &mut self,
        tables: &[Table],
        root: &Route,
        width: u64,
        count: u64,
        cutoff: u64,
    ) -> Result<()> {
        let mut todo = BTreeMap::from([(width, count)]);
        while let Some((n, mult)) = todo.pop_last() {
            if n < 2 {
                break;
            }
            let left = n / 2;
            let right = n - left;
            // Arithmetic CT clips the two high-bit views, not the split tree.
            self.visit(
                tables,
                root,
                left.min(cutoff) + 1,
                right.min(cutoff) + 1,
                0,
                mult,
            )?;
            add(todo.entry(left).or_default(), mult, 1)?;
            add(todo.entry(right).or_default(), mult, 1)?;
        }
        Ok(())
    }

    fn annotation(&self, tree: bool) -> Value {
        let levels: Vec<_> = self
            .levels
            .iter()
            .map(|(&(level, width, shift, neg), counts)| {
                json!({"level":level,"width":width,"sh":shift,"neg":neg,
                "nodes":counts[0],"count":counts[1],"savedT":counts[2]})
            })
            .collect();
        let (rule, sha) = if tree {
            (
                "sliced-shifted-add-v2",
                "86fab11eb4252bf59e85d9a53dad35aca1a77db0f4a120830ee58590567ef32e",
            )
        } else {
            (
                "sliced-shifted-add-v1",
                "b3871d78e5fbc86c486430d270a507c1c177c9b154834ef0ea100ebd211d06a5",
            )
        };
        json!({"rule":rule, "ruleSha256":sha, "declaration":"slicedAdd", "perLevel":levels,
            "savedT":self.saved[0], "savedClifford":self.saved[1], "savedCnot":self.saved[2]})
    }
}

fn policy(binding: &Value) -> Result<(Vec<Table>, Route, bool, bool)> {
    let request = &binding["request"];
    let submitted = binding["submitted"].as_object().ok_or("sliced selectors")?;
    let allowed = [
        "mode",
        "bands",
        "tree",
        "exact_widths",
        "overflow",
        "scratch_negation",
        "sliced_add",
        "adder",
    ];
    if request
        .as_object()
        .ok_or("sliced request")?
        .keys()
        .any(|k| !allowed.contains(&k.as_str()))
    {
        return Err("unknown sliced request field".into());
    }
    let hybrid = match submitted.get("submitted_comparator") {
        None => false,
        Some(v) if v == "scratch" => false,
        Some(v) if v == "HRS-PP-hybrid" => true,
        _ => return Err("unsupported sliced comparator".into()),
    };
    if binding["board"] != "full"
        || request["mode"] != "PhaseProduct"
        || request["sliced_add"] != true
        || request["exact_widths"] != true
        || request["overflow"] != "grow"
        || request["scratch_negation"] != false
    {
        return Err("requires full sliced grow policy".into());
    }
    let measured = match submitted.get("submitted_readout") {
        None => false,
        Some(value) if value == "coherent" => false,
        Some(value) if value == "semiclassical" => true,
        _ => return Err("sliced readout".into()),
    };
    let bands = serde_json::from_value(request["bands"].clone()).map_err(|e| e.to_string())?;
    let tables = table::compile(bands)?;
    let root = if let Some(raw) = request.get("tree") {
        let tree: Vec<usize> = serde_json::from_value(raw.clone()).map_err(|e| e.to_string())?;
        let mut input = tree.as_slice();
        let root = parse(&mut input, &tables, 0)?;
        if !input.is_empty() {
            return Err("sliced trailing tree".into());
        }
        root
    } else {
        Route::Bands
    };
    Ok((tables, root, measured, hybrid))
}

/// Requires B1.5 acceptance and the matching plain unsliced `accounting::reference`.
/// The pinned annotation always describes the coherent run. Only the savings
/// on retained parts apply to the semiclassical bill.
pub fn derive(binding: &Value, geo: &OrderFindingGeometry, reference: &Value) -> std::result::Result<Value, String> {
    let choices = binding["submitted"].as_object().ok_or("sliced selectors")?;
    if choices
        .keys()
        .any(|key| !matches!(key.as_str(), "submitted_readout" | "submitted_comparator"))
    {
        return Err("additional sliced selectors require compose".into());
    }
    let (tables, root, measured, hybrid) = policy(binding)?;
    if hybrid {
        return Err("hybrid sliced selectors require compose".into());
    }
    let original = unsliced(binding)?;
    let row = native_census::derive(&original["request"], geo)?;
    check_reference(geo, reference, &row, measured)?;
    sliced_reference(binding, geo, reference, &tables, &root, measured)
}

fn unsliced(binding: &Value) -> Result<Value> {
    let mut original = binding.clone();
    original["request"]
        .as_object_mut()
        .ok_or("sliced request")?
        .remove("sliced_add");
    Ok(original)
}

fn sliced_reference(
    binding: &Value, geo: &OrderFindingGeometry,
    reference: &Value,
    tables: &[Table],
    root: &Route,
    measured: bool) -> Result<Value> {
    let d = &Dims::new(geo);
    let mut bill = reference.clone();
    let parts = bill
        .get_mut("parts")
        .and_then(Value::as_array_mut)
        .ok_or("missing reference parts")?;
    let rounds = if measured { d.x } else { 1 };
    if parts.len() != 9
        || reference["readout_rounds"] != rounds
        || reference["T_kind"] != "FIT"
        || reference["delta"] != "1e-2"
        || reference.get("slicedAdd").is_some()
        || reference.get("sliced_reconciliation").is_some()
        || reference["widths"] != json!({"xW":d.x,"yW":d.data,"workW":d.work,"scratchW":d.scratch})
    {
        return Err(format!("requires plain {} reference with matching readout", d.data));
    }
    let mut counts = Counts::for_request(&binding["request"]);
    let mut base = 0;
    let mut rotations = 0;
    let mut per_part = Vec::new();
    let readout_count = if measured { d.x - 1 } else { 1 };
    let expected = [d.x, d.x, d.x, (2 * d.x), (2 * d.x), (2 * d.x), readout_count, (4 * d.x), 1];
    for (index, part) in parts.iter_mut().enumerate() {
        let before = counts.saved[0];
        let count = number(&part["count"])?;
        if count != expected[index] {
            return Err("sliced reference multiplicity".into());
        }
        if index < 4 {
            let expansion = part["expansion"].as_array().ok_or("sliced expansion")?;
            let site = if index < 2 {
                "cphase_product"
            } else {
                "phase_product"
            };
            if part["site"] != format!("balanced_{site}")
                || expansion.len() != 1
                || expansion[0]["site"] != site
            {
                return Err("sliced balanced site".into());
            }
            let sub = &expansion[0];
            let x = number(&sub["xw"])?;
            let z = number(&sub["zw"])?;
            let (a, b) = [(d.carry, d.side), ((d.carry + 1), d.side), (d.side, (d.carry + 1)), (d.side, (d.scratch + 1))][index];
            let mult = number(&sub["count"])?;
            let square = (d.side, d.side, if index == 3 { 2 } else { 1 });
            if part["xw"] != a
                || part["zw"] != b
                || ((x, z, mult) != square && (x, z, mult) != (a, b, 1))
            {
                return Err("sliced root expansion".into());
            }
            let copies = count.checked_mul(mult).ok_or(OVERFLOW)?;
            counts.visit(tables, root, x, z, 0, copies)?;
        } else if index == IQFT && measured {
            let coords = match (part.get("xw"), part.get("zw")) {
                (None, None) => true,
                (Some(x), Some(z)) => x == 1 && z == 0,
                _ => false,
            };
            if !coords
                || part["site"] != "feedback"
                || part["count"] != (d.x - 1)
                || part["base"] != 0
                || part["rotations"] != (d.x - 1)
            {
                return Err("sliced feedback".into());
            }
            counts.qft(tables, root, d.x, 1, d.x)?;
        } else if index < 8 {
            let width = [d.carry, d.work, d.x, d.scratch][index - 4];
            if part["site"] != "qft" || part["xw"] != width {
                return Err("sliced QFT".into());
            }
            counts.qft(tables, root, width, count, width)?;
        } else if part["site"] != "own" {
            return Err("sliced own arithmetic".into());
        }
        let saving = counts.saved[0] - before;
        per_part.push(saving);
        let original = number(&part["base"])?;
        add(&mut base, original, 1)?;
        add(&mut rotations, number(&part["rotations"])?, 1)?;
        if index != IQFT || !measured {
            part["base"] = json!(original
                .checked_sub(saving)
                .ok_or("sliced part underflow")?);
        }
    }
    if base != number(&reference["base_T"])?
        || rotations != number(&reference["rotations"])?
        || rotations == 0
        || number(&reference["Q"])? == 0
    {
        return Err("sliced totals mismatch".into());
    }
    let excluded = if measured { per_part[IQFT] } else { 0 };
    let saving = counts.saved[0] - excluded;
    let revised = base.checked_sub(saving).ok_or("sliced underflow")?;
    let rate = 3.075 * (1.0 / (0.005 / rotations as f64)).log2() + 0.86;
    bill["base_T"] = json!(revised);
    bill["rate"] = json!(rate);
    bill["T"] = json!(revised as f64 + rotations as f64 * rate);
    bill["slicedAdd"] = counts.annotation(binding["request"].get("tree").is_some());
    bill["sliced_reconciliation"] = json!({"unsliced_base_T":base,"applied_saved_T":saving,
        "coherent_saved_T_by_part":per_part,"excluded_iqft_saved_T":excluded});
    bill["scope"] = json!("one sliced grow order-finding run; formula only, sliced source unbound");
    Ok(bill)
}

// Bind the caller's readout-specific reference back to the coherent census.
// In particular the feedback row is not an IQFT with cheaper adders.
fn check_reference(geo: &OrderFindingGeometry, reference: &Value, row: &Value, measured: bool) -> Result<()> {
    let extra = if measured {
        "measured_extra"
    } else {
        "coherent_extra"
    };
    let registers = if measured { geo.base_registers_measured } else { geo.base_registers_coherent };
    if reference["registers"] != registers || reference["Q"] != registers + number(&row[extra])? {
        return Err("sliced reference peak mismatch".into());
    }
    for (i, name) in SITES.iter().enumerate() {
        if !(measured && i == IQFT) && row["parts"][i] != reference["parts"][i] {
            return Err(format!("sliced reference mismatch at {name}"));
        }
    }
    Ok(())
}

// The pinned arbitrary-precision JSON build preserves exponent spelling.
// Compare model floats numerically after a JSON round trip, but never coerce
// counts or selectors to floats (large integer equality must remain exact).
fn same(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Object(x), Value::Object(y)) => {
            x.len() == y.len() && x.iter().all(|(k, v)| y.get(k).is_some_and(|w| same(v, w)))
        }
        (Value::Array(x), Value::Array(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(v, w)| same(v, w))
        }
        _ if a.is_f64() && b.is_f64() => a.as_f64() == b.as_f64(),
        _ => a == b,
    }
}

// A frozen 11D bill predates the live-peak labels. Its coherent, unscoped
// exponent belonged to the rotations leaf. Use synthesis's own projection,
// and rebuild the old ownership terms from the independently priced rates.
fn legacy_synthesis(mut value: Value) -> Result<Value> {
    let projection = value
        .as_object_mut()
        .ok_or("synthesis result")?
        .remove("legacy_projection");
    let attr = value["attribution"]
        .as_object_mut()
        .ok_or("synthesis attribution")?;
    attr.remove("static_with_channel_Q");
    attr.remove("Q_basis");
    let Some(old) = projection else {
        return Ok(value);
    };
    value["Q"] = old["Q"].clone();
    value["T"] = old["T"].clone();
    let attr = &mut value["attribution"];
    if attr["sites"]["exponent"]["native"] != true {
        return Ok(value);
    }
    let fit = attr["RS_rate"].as_f64().ok_or("synthesis rate")?;
    let sites = attr["sites"].as_object_mut().ok_or("synthesis sites")?;
    let leaf = sites
        .values()
        .find(|s| s["source"] == "leaf")
        .ok_or("missing legacy leaf")?;
    let method = leaf["method"].clone();
    let rate = leaf["rate"].clone();
    let exponent = sites.get_mut("exponent").ok_or("missing legacy exponent")?;
    exponent["source"] = json!("leaf");
    exponent["method"] = method;
    exponent["rate"] = rate;
    let mut leaf_delta = 0.0;
    let mut global = 0;
    let mut global_rate = 0.0;
    // D1 sums sorted qft:* terms before step*:leaf terms.
    for name in [
        "data", "exponent", "scratch", "work", "step1", "step2", "step4", "step5",
    ] {
        let site = sites.get(name).ok_or("missing legacy site")?;
        let rotations = number(&site["rotations"])?;
        let rate = site["rate"].as_f64().ok_or("missing legacy rate")?;
        if site["source"] == "leaf" {
            leaf_delta += rotations as f64 * (rate - fit);
        } else if site["source"] == "global" {
            add(&mut global, rotations, 1)?;
            global_rate = rate;
        }
    }
    let terms = attr["delta_terms"]
        .as_object_mut()
        .ok_or("synthesis terms")?;
    terms.remove("exponent");
    terms.remove("global");
    terms.insert("leaf".into(), json!(leaf_delta));
    if global > 0 {
        terms.insert("global".into(), json!(global as f64 * (global_rate - fit)));
    }
    let peak = attr["static_Q"].as_u64().unwrap_or(
        number(&attr["registers"])? + number(&attr["peak_extra"])? + number(&attr["resident"])?,
    );
    attr["measured_ancilla"] = json!(number(&old["Q"])? > peak);
    Ok(value)
}

// The unsliced census has no truncated products. Build their per-call costs
// and the separate per-call savings for the roles that actually use them.
fn arithmetic_ct(geo: &OrderFindingGeometry,
    drivers: &Value,
    request: &Value,
    row: &mut Value,
    tables: &[Table],
    root: &Route) -> Result<BTreeMap<&'static str, u64>> {
    let d = &Dims::new(geo);
    let mut savings = BTreeMap::new();
    for (role, name, width) in [
        ("dataCarry", "data", d.carry),
        ("work", "work", d.work),
        ("scratch", "scratch", d.scratch),
    ] {
        if drivers[role]["choice"] != "arithmeticCT" {
            continue;
        }
        let t = number(&drivers[role]["t"])?;
        let (base, rotations, workspace, _, _) = native_census::arithmetic_ct(request, geo, width, t)?;
        row["arithmetic_ct"][name] =
            json!({"t":t,"width":width,"base":base,"rotations":rotations,"workspace":workspace});
        let mut counts = Counts::for_request(&request);
        counts.qft(tables, root, width, 1, t)?;
        savings.insert(name, counts.saved[0]);
    }
    Ok(savings)
}

// Compare the exact 11D transform ledger with synthesis's independently
// allocated shares. Drivers can leave a rational rather than a decimal.
fn units(value: &Value, denominator: &BigUint) -> Result<BigUint> {
    let text = value.as_str().ok_or("missing transform amount")?;
    let parse = |s: &str| s.parse::<BigUint>().map_err(|_| "invalid transform amount");
    if text == "0" {
        return Ok(BigUint::default());
    }
    let (num, den) = if let Some((num, den)) = text.split_once('/') {
        (parse(num)?, parse(den)?)
    } else {
        let (digits, scale) = text.split_once("e-").ok_or("missing decimal scale")?;
        let power = scale.parse::<u32>().map_err(|_| "invalid decimal scale")?;
        if power > 62 {
            return Err("transform decimal range".into());
        }
        (parse(digits)?, BigUint::from(10u32).pow(power))
    };
    let scaled = num * denominator;
    if den == BigUint::default() || &scaled % &den != BigUint::default() {
        return Err("inexact transform amount".into());
    }
    Ok(scaled / den)
}

fn check_budget(geo: &OrderFindingGeometry, bill: &Value, before: &Value) -> Result<()> {
    let attr = &before["attribution"];
    let denominator = (BigUint::from(7u32) << (geo.scratch_w as usize)) * BigUint::from(10u32).pow(60);
    let expected = json!({
        "denominator":denominator.to_string(), "pool":(&denominator / 200u32).to_string(),
        "reserved":units(&attr["claimed"], &denominator)?.to_string(),
        "preparation":units(&attr["prep_budget"], &denominator)?.to_string(),
        "synthesis":units(&before["remaining_error_budget"], &denominator)?.to_string()
    });
    if bill["budget"] != expected {
        return Err("sliced transform budget mismatch".into());
    }
    Ok(())
}

// native_transform carries per-call replacements rather than a sites ledger.
// Only accept the common, independently repriced QFT subset. `replaced` is
// the *old* reference component, so it must also use the sliced currency.
fn transform(
    geo: &OrderFindingGeometry,
    bill: &Value,
    reference: &Value,
    sliced: &Value,
    before: &Value,
    after: &Value,
) -> Result<Value> {
    let attr = &before["attribution"];
    let changes = bill["changes"]
        .as_object()
        .ok_or("missing transform changes")?;
    check_budget(geo, bill, before)?;
    if changes.is_empty()
        || bill.get("attribution").is_some()
        || bill["T_kind"] != "FIT"
        || before["T_kind"] != "deterministic"
        || bill["reference_Q"] != reference["Q"]
        || bill["registers"] != reference["registers"]
        || bill["Q"] != before["Q"]
        || bill["base_T"] != attr["base_T"]
        || bill["rotations"] != attr["rotations"]
        || bill["rate"] != attr["RS_rate"]
        || !same(&bill["eps"], &attr["per_rotation_epsilon"])
        || bill["catalyst"] != attr["resident"]
        || bill["T"] != before["T"]
        || bill["prep_T"] != attr["prep_T"]
    {
        return Err("sliced transform does not match native synthesis".into());
    }
    let mut out = bill.clone();
    let mut replacements = 0;
    for i in 4..8 {
        let name = SITES[i];
        let site = &attr["sites"][name];
        let role = if name == "data" { "dataCarry" } else { name };
        let driver = &attr["driver"][role];
        if site["native"] != false && driver.is_null() {
            continue;
        }
        let change = changes.get(name).ok_or("missing QFT replacement")?;
        let part = &reference["parts"][i];
        let count = number(&part["count"])?;
        let kind = match driver["choice"].as_str() {
            Some("classic") if driver["m"] == change["parameter"] => "classic",
            Some(ct @ ("directCT" | "arithmeticCT")) if driver["t"] == change["parameter"] => ct,
            None if site["method"] == "catalytic" => "merged",
            None => "banded",
            _ => return Err("unsupported sliced driver or parameter".into()),
        };
        if change["kind"] != kind
            || change["replaced"] != *part
            || change["width"] != part["xw"]
            || change["calls"] != count
            || change["workspace"] != site["workspace"]
            || number(&change["per_call_base"])?.checked_mul(count) != site["base_T"].as_u64()
            || number(&change["per_call_rotations"])?.checked_mul(count)
                != site["rotations"].as_u64()
        {
            return Err(format!("sliced transform mismatch at {name}"));
        }
        if driver.is_null() {
            let k = number(&change["parameter"])?;
            let width = number(&part["xw"])?;
            if !(1..width).contains(&k) {
                return Err("sliced transform depth".into());
            }
            let pairs = k * (2 * width - k - 1) / 2;
            let base = if kind == "merged" {
                8 * pairs
            } else {
                4 * pairs + width - 2
            };
            if change["per_call_base"] != base {
                return Err("sliced transform band mismatch".into());
            }
        }
        out["changes"][name]["replaced"] = sliced["parts"][i].clone();
        let revised = number(&after["attribution"]["sites"][name]["base_T"])?;
        if revised % count != 0 {
            return Err("nonintegral sliced transform cost".into());
        }
        out["changes"][name]["per_call_base"] = json!(revised / count);
        replacements += 1;
    }
    if replacements != changes.len() {
        return Err("unsupported sliced transform site".into());
    }
    out["base_T"] = after["attribution"]["base_T"].clone();
    out["T"] = after["T"].clone();
    Ok(out)
}

#[derive(Default)]
struct Reserves {
    bands: HashMap<(u64, u64), (u64, u64)>,
    qfts: HashMap<u64, (u64, u64)>,
    widths: HashMap<(usize, u64, u64), (u64, Vec<u64>)>,
}

impl Reserves {
    fn product(
        &mut self,
        tables: &[Table],
        route: &Route,
        x: u64,
        z: u64,
        depth: usize,
    ) -> Result<(u64, u64)> {
        if depth > 64 {
            return Err("sliced reserve depth".into());
        }
        let n = x.max(z);
        let (index, children) = match route {
            Route::Leaf => return Ok((0, 0)),
            Route::Bands => {
                if let Some(&hit) = self.bands.get(&(x, z)) {
                    return Ok(hit);
                }
                let Some(i) = tables.iter().position(|t| t.threshold <= n) else {
                    return Ok((0, 0));
                };
                (i, None)
            }
            Route::Node(i, ch) => (*i, Some(ch)),
        };
        let (w, narrow) = self
            .widths
            .entry((index, x, z))
            .or_insert_with(|| tables[index].widths(x, z))
            .clone();
        if w >= n {
            return Ok((0, 0));
        }
        let k = tables[index].k;
        let (mut crx, mut crz) = (0u64, 0u64);
        if let Some(ch) = children {
            for (child, side) in ch.iter().zip(narrow) {
                let (rx, rz) = self.product(tables, child, side, side, depth + 1)?;
                crx = crx.max(rx);
                crz = crz.max(rz);
            }
        } else {
            let (rx, rz) = self.product(tables, route, w, w, depth + 1)?;
            crx = rx;
            crz = rz;
        }
        let dx = k.checked_mul(w).and_then(|v| v.checked_sub(x)).ok_or(OVERFLOW)?;
        let dz = k.checked_mul(w).and_then(|v| v.checked_sub(z)).ok_or(OVERFLOW)?;
        let rx = dx
            .checked_add(crx.checked_mul(k).ok_or(OVERFLOW)?)
            .ok_or(OVERFLOW)?;
        let rz = dz
            .checked_add(crz.checked_mul(k).ok_or(OVERFLOW)?)
            .ok_or(OVERFLOW)?;
        if children.is_none() {
            self.bands.insert((x, z), (rx, rz));
        }
        Ok((rx, rz))
    }

    fn qft(&mut self, tables: &[Table], root: &Route, n: u64) -> Result<(u64, u64)> {
        if n < 2 {
            return Ok((0, 0));
        }
        if let Some(&hit) = self.qfts.get(&n) {
            return Ok(hit);
        }
        let (l, r) = (n / 2, n - n / 2);
        let (prx, prz) = self.product(tables, root, l + 1, r + 1, 0)?;
        let (lrx, lrz) = self.qft(tables, root, l)?;
        let (rrx, rrz) = self.qft(tables, root, r)?;
        let res = (
            (prx + 1).max(lrx).max(rrx),
            (prz + 1).max(lrz).max(rrz),
        );
        self.qfts.insert(n, res);
        Ok(res)
    }
}

fn compose_hybrid(
    binding: &Value, geo: &OrderFindingGeometry,
    request: &Value,
    bill: &Value,
    tables: &[Table],
    root: &Route) -> Result<Value> {
    let d = &Dims::new(geo);
    let hybrid_census = native_census::hybrid(request, geo)?;
    let mut res = Reserves::default();
    let data = res.qft(tables, root, d.data + 1)?;
    let wide = res.qft(tables, root, d.data + 2)?;
    let work = res.qft(tables, root, d.work)?;
    let square = res.product(tables, root, d.side, d.side, 0)?;
    let load = res.product(tables, root, d.data + 1, d.side, 0)?;
    let unload = res.product(tables, root, d.data + 2, d.side, 0)?;
    let sub = res.product(tables, root, d.side, d.data + 2, 0)?;
    let site3 = res.product(tables, root, 2, d.data + 2, 0)?;
    let mut x_cap = 0u64;
    let mut z_cap = 0u64;
    for (rx, rz) in [data, wide, work] {
        x_cap = x_cap.max(rx - 1);
        z_cap = z_cap.max(rz - 1);
    }
    for (rx, rz) in [load, unload, sub, site3] {
        x_cap = x_cap.max(rx);
        z_cap = z_cap.max(rz);
    }
    if hybrid_census["pool_caps"] != json!([x_cap, z_cap]) {
        return Err("sliced hybrid pool_caps mismatch".into());
    }
    let fits = |x: u64, z: u64| {
        let (dx, dz) = (d.side - x, d.side - z);
        dx <= x_cap && square.0 <= x_cap - dx && dz <= z_cap && square.1 <= z_cap - dz
    };
    let fits_load = fits(d.data + 1, d.side);
    let fits_unload = fits(d.data + 2, d.side);
    let fits_sub = fits(d.side, d.data + 2);

    let mut out = bill.clone();
    let attr = out
        .get_mut("attribution")
        .and_then(Value::as_array_mut)
        .ok_or("missing hybrid attribution array")?;
    let mut counts = Counts::for_request(&request);
    let mut by_slot = json!({});
    let mut total_saving = 0u64;
    for entry in attr.iter_mut() {
        let slot = entry["slot"]
            .as_str()
            .ok_or("missing hybrid slot")?
            .to_owned();
        let calls = number(&entry["calls"])?;
        let source = entry["source"].clone();
        let before = counts.saved[0];
        match slot.as_str() {
            "load" => {
                let (x, z) = if fits_load { (d.side, d.side) } else { (d.data + 1, d.side) };
                counts.visit(tables, root, x, z, 0, calls)?;
            }
            "unload" => {
                let (x, z) = if fits_unload { (d.side, d.side) } else { (d.data + 2, d.side) };
                counts.visit(tables, root, x, z, 0, calls)?;
            }
            "subtract" | "site4Low" => {
                let (x, z) = if fits_sub { (d.side, d.side) } else { (d.side, d.data + 2) };
                counts.visit(tables, root, x, z, 0, calls)?;
            }
            "site3" => {
                counts.visit(tables, root, 2, d.data + 2, 0, calls)?;
            }
            "toffoli" | "gradient" | "feedback" => {}
            _ => {
                if let Some(w) = source.get("qft").and_then(Value::as_u64) {
                    counts.qft(tables, root, w, calls, w)?;
                } else if source == "scaled_qft" {
                    counts.qft(tables, root, d.work, calls, d.work)?;
                } else if let Some(t) = source.get("arithmeticCT").and_then(Value::as_u64) {
                    let w = match slot.as_str() {
                        "cmpWide" => d.data + 2,
                        "qft2" | "cmpCarry" | "cmpAccum" => d.data + 1,
                        "exponent" => d.x,
                        _ => d.work,
                    };
                    counts.qft(tables, root, w, calls, t)?;
                }
            }
        }
        let saving = counts.saved[0] - before;
        if saving > 0 {
            if let Some(tb) = entry.get("total_base").and_then(Value::as_u64) {
                entry["total_base"] =
                    json!(tb.checked_sub(saving).ok_or("sliced hybrid slot underflow")?);
            }
            if let Some(pcb) = entry.get("per_call_base").and_then(Value::as_u64) {
                if calls > 0 && saving % calls == 0 {
                    entry["per_call_base"] = json!(pcb
                        .checked_sub(saving / calls)
                        .ok_or("sliced hybrid slot underflow")?);
                }
            }
            entry["sliced_saved_T"] = json!(saving);
        }
        add(&mut total_saving, saving, 1)?;
        by_slot[slot] = json!(saving);
    }
    let old_base = number(&bill["base_T"])?;
    let new_base = old_base
        .checked_sub(total_saving)
        .ok_or("sliced hybrid base underflow")?;
    let old_t = bill["T"].as_f64().ok_or("missing hybrid T")?;
    let new_t = old_t - total_saving as f64;
    if !new_t.is_finite() || new_t <= 0.0 {
        return Err("sliced hybrid T range".into());
    }
    out["base_T"] = json!(new_base);
    out["T"] = json!(new_t);
    out["slicedAdd"] = counts.annotation(binding["request"].get("tree").is_some());
    out["sliced_reconciliation"] = json!({
        "unsliced_base_T": old_base,
        "applied_saved_T": total_saving,
        "applied_saved_T_by_slot": by_slot,
        "qubit_peak_invariant": "sliced shifted adders act on subsets of existing operand wires; live qubit peak unchanged"
    });
    out["sliced_scope"] =
        json!("one sliced grow HRS-PP-hybrid run; formula only, sliced source unbound");
    if let Some(source) = bill.get("component_source") {
        out["component_source"] = source.clone();
    }
    Ok(out)
}

fn compose_kick(
    binding: &Value,
    reference: &Value,
    bill: &Value,
    sliced: &Value,
    ct: &BTreeMap<&'static str, u64>,
    measured: bool,
) -> Result<Value> {
    let coherent = &sliced["sliced_reconciliation"]["coherent_saved_T_by_part"];
    let changes = bill["changes"].as_object();
    let mut savings = json!({});
    let mut total_saving = 0u64;
    for (i, &site) in SITES.iter().enumerate() {
        let name = if measured && i == IQFT {
            "feedback"
        } else {
            site
        };
        let saving = if i < 4 {
            // Selective kicks and catalytic steps replace leaves only; Toom-Cook
            // shifted adders above the leaves remain intact.
            number(&coherent[i])?
        } else if i == IQFT && measured {
            0
        } else if i < 8 {
            if let Some(ch) = changes.and_then(|m| m.get(site)) {
                if ch["kind"] == "arithmeticCT" {
                    let unit = ct.get(site).copied().ok_or("missing sliced CT saving")?;
                    let calls = number(&reference["parts"][i]["count"])?;
                    unit.checked_mul(calls).ok_or(OVERFLOW)?
                } else if ch["kind"] == "channel" {
                    number(&coherent[i])?
                } else {
                    0
                }
            } else {
                number(&coherent[i])?
            }
        } else {
            0
        };
        add(&mut total_saving, saving, 1)?;
        savings[name] = json!(saving);
    }
    let old_base = number(&bill["base_T"])?;
    let new_base = old_base
        .checked_sub(total_saving)
        .ok_or("sliced kick base underflow")?;
    let old_t = bill["T"].as_f64().ok_or("missing kick T")?;
    let new_t = old_t - total_saving as f64;
    if !new_t.is_finite() || new_t <= 0.0 {
        return Err("sliced kick T range".into());
    }
    let mut out = bill.clone();
    out["base_T"] = json!(new_base);
    out["T"] = json!(new_t);
    let iqft = number(&coherent[IQFT])?;
    let retained = savings["exponent"].as_u64().unwrap_or(0);
    let mut reconciliation = sliced["sliced_reconciliation"].clone();
    reconciliation["excluded_iqft_saved_T"] =
        json!(iqft.checked_sub(retained).ok_or("IQFT saving mismatch")?);
    reconciliation["unsliced_base_T"] = json!(old_base);
    reconciliation["applied_saved_T"] = json!(total_saving);
    reconciliation["applied_saved_T_by_site"] = savings;
    reconciliation["qubit_peak_invariant"] =
        json!("sliced shifted adders act on subsets of existing operand wires; live qubit peak unchanged");
    out["sliced_reconciliation"] = reconciliation;
    out["slicedAdd"] = sliced["slicedAdd"].clone();
    out["sliced_scope"] = sliced["scope"].clone();
    if let Some(source) = bill.get("component_source") {
        out["component_source"] = source.clone();
    }
    let _ = binding;
    Ok(out)
}

fn compose_catalytic_transform(
    reference: &Value,
    bill: &Value,
    sliced: &Value,
    ct: &BTreeMap<&'static str, u64>,
    measured: bool,
) -> Result<Value> {
    let coherent = &sliced["sliced_reconciliation"]["coherent_saved_T_by_part"];
    let changes = bill["changes"]
        .as_object()
        .ok_or("missing transform changes")?;
    let mut out = bill.clone();
    let mut savings = json!({});
    let mut total_saving = 0u64;
    for (i, &site) in SITES.iter().enumerate() {
        let name = if measured && i == IQFT {
            "feedback"
        } else {
            site
        };
        let saving = if i < 4 {
            let s = number(&coherent[i])?;
            if let Some(ch) = changes.get(site) {
                if ch["kind"] != "catalytic_step" {
                    return Err("unsupported sliced phase change".into());
                }
                let old_b = number(&ch["old_base"])?;
                let new_b = number(&ch["new_base"])?;
                if old_b != number(&reference["parts"][i]["base"])? {
                    return Err("sliced catalytic step base mismatch".into());
                }
                out["changes"][site]["old_base"] =
                    json!(old_b.checked_sub(s).ok_or("sliced step underflow")?);
                out["changes"][site]["new_base"] =
                    json!(new_b.checked_sub(s).ok_or("sliced step underflow")?);
            }
            s
        } else if i == IQFT && measured {
            0
        } else if i < 8 {
            if let Some(ch) = changes.get(site) {
                out["changes"][site]["replaced"] = sliced["parts"][i].clone();
                if ch["kind"] == "arithmeticCT" {
                    let unit = ct.get(site).copied().ok_or("missing sliced CT saving")?;
                    let calls = number(&reference["parts"][i]["count"])?;
                    let old_pcb = number(&ch["per_call_base"])?;
                    out["changes"][site]["per_call_base"] =
                        json!(old_pcb.checked_sub(unit).ok_or("sliced CT underflow")?);
                    unit.checked_mul(calls).ok_or(OVERFLOW)?
                } else {
                    0
                }
            } else {
                number(&coherent[i])?
            }
        } else {
            0
        };
        add(&mut total_saving, saving, 1)?;
        savings[name] = json!(saving);
    }
    let old_base = number(&bill["base_T"])?;
    let new_base = old_base
        .checked_sub(total_saving)
        .ok_or("sliced transform base underflow")?;
    let old_t = bill["T"].as_f64().ok_or("missing transform T")?;
    let new_t = old_t - total_saving as f64;
    if !new_t.is_finite() || new_t <= 0.0 {
        return Err("sliced transform T range".into());
    }
    out["base_T"] = json!(new_base);
    out["T"] = json!(new_t);
    let iqft = number(&coherent[IQFT])?;
    let retained = savings["exponent"].as_u64().unwrap_or(0);
    let mut reconciliation = sliced["sliced_reconciliation"].clone();
    reconciliation["excluded_iqft_saved_T"] =
        json!(iqft.checked_sub(retained).ok_or("IQFT saving mismatch")?);
    reconciliation["unsliced_base_T"] = json!(old_base);
    reconciliation["applied_saved_T"] = json!(total_saving);
    reconciliation["applied_saved_T_by_site"] = savings;
    reconciliation["qubit_peak_invariant"] =
        json!("sliced shifted adders act on subsets of existing operand wires; live qubit peak unchanged");
    out["sliced_reconciliation"] = reconciliation;
    out["slicedAdd"] = sliced["slicedAdd"].clone();
    out["sliced_scope"] = sliced["scope"].clone();
    if let Some(source) = bill.get("component_source") {
        out["component_source"] = source.clone();
    }
    Ok(out)
}

/// The caller supplies the original accepted sliced binding, its plain unsliced
/// reference with matching readout, and the actual unsliced native bill for the
/// same selectors. Reprice the components, never subtract from a submitted T.
pub fn compose(
    binding: &Value, geo: &OrderFindingGeometry,
    reference: &Value,
    bill: &Value) -> std::result::Result<Value, String> {
    compose_at(binding, geo, reference, bill, None)
}

/// `compose` at a run's delta `(num, den, label)`: the unsliced `bill` and the
/// sliced price are both priced at that delta, so a leaf or primitive sized
/// against the pool (a B2 width, the B3 atlas) is sized for the run, not for
/// 1e-2. `reference` stays the structural 1e-2 snapshot of the census.
pub fn compose_at(
    binding: &Value, geo: &OrderFindingGeometry,
    reference: &Value,
    bill: &Value,
    delta: Option<(&BigUint, &BigUint, &str)>) -> std::result::Result<Value, String> {
    let sub = &binding["submitted"];
    let design = &sub["submitted_full_run"]["design"];
    if bill.get("slicedAdd").is_some() || bill.get("sliced_reconciliation").is_some() {
        return Err("duplicate sliced overlay".into());
    }
    if bill.get("component_source").is_some_and(|v| {
        v != "computed" && v != "computed_with_calibrated_phase_grid"
    }) {
        return Err("requires computed unsliced components".into());
    }
    let (tables, root, measured, hybrid) = policy(binding)?;
    let original = unsliced(binding)?;
    let request = &original["request"];

    // (1) Sliced adder beside HRS-PP-hybrid (including hybrid + kick / catalytic / leaf).
    if hybrid {
        return compose_hybrid(binding, geo, request, bill, &tables, &root);
    }

    if sub
        .get("submitted_phase_leaf")
        .is_some_and(|v| !matches!(v["form"].as_str(), Some("rotations" | "signed_product" | "uniform" | "cma")))
    {
        return Err("unsupported sliced product leaf".into());
    }
    let product = forshor_product::Session::default()
        .check(&serde_json::to_vec(request).map_err(|e| e.to_string())?);
    if product["ok"] != true {
        return Err("unsliced product rejected".into());
    }
    let mut row = native_census::derive(request, geo)?;
    check_reference(geo, reference, &row, measured)?;
    let sliced = sliced_reference(binding, geo, reference, &tables, &root, measured)?;
    let ct = arithmetic_ct(geo,
        &sub["submitted_aqft_driver"],
        request,
        &mut row,
        &tables,
        &root)?;

    // (2) Sliced adder beside selective kick on scratch comparator.
    if bill["attribution"].get("chargedPeak").is_some()
        || design["phase_product"]
            .as_object()
            .is_some_and(|steps| steps.values().any(|s| s["backend"] == "selective_kick"))
    {
        return compose_kick(binding, reference, bill, &sliced, &ct, measured);
    }

    // (3a) Sliced adder beside catalytic step on native_transform.
    if bill.get("changes").is_some()
        && bill["changes"]
            .as_object()
            .is_some_and(|m| m.values().any(|v| v["kind"] == "catalytic_step"))
    {
        return compose_catalytic_transform(reference, bill, &sliced, &ct, measured);
    }

    // (3b) Sliced adder beside catalytic step on native_synthesis.
    let has_phase_changes = bill["attribution"]
        .get("phase_changes")
        .is_some_and(Value::is_object);
    if has_phase_changes {
        row["phase_changes"] = bill["attribution"]["phase_changes"].clone();
    }

    let price = |ledger: &Value| match delta {
        Some((num, den, label)) => {
            native_synthesis::derive_with_delta(&original, &product, Some(ledger), num, den, label)
        }
        None => native_synthesis::derive(&original, &product, Some(ledger)),
    };
    let before = price(&row)?;
    let mut reconciliation = sliced["sliced_reconciliation"].clone();
    let coherent = &reconciliation["coherent_saved_T_by_part"];
    // Apply to coherent components first. Re-lowering now drops a replaced
    // family exactly once, retaining method ownership and the allocated pool.
    for i in 0..SITES.len() {
        let base = number(&row["parts"][i]["base"])?;
        row["parts"][i]["base"] = json!(base
            .checked_sub(number(&coherent[i])?)
            .ok_or("sliced component underflow")?);
    }
    if has_phase_changes {
        for i in 0..4 {
            let step = SITES[i];
            if let Some(ch) = row["phase_changes"].get_mut(step).filter(|v| v.is_object()) {
                let s = number(&coherent[i])?;
                let old_b = number(&ch["old_base"])?;
                let new_b = number(&ch["new_base"])?;
                ch["old_base"] = json!(old_b.checked_sub(s).ok_or("sliced step underflow")?);
                ch["new_base"] = json!(new_b.checked_sub(s).ok_or("sliced step underflow")?);
            }
        }
    }
    for (&name, &saving) in &ct {
        let base = &mut row["arithmetic_ct"][name]["base"];
        *base = json!(number(base)?
            .checked_sub(saving)
            .ok_or("sliced CT underflow")?);
    }
    let after = price(&row)?;
    let mut out = if bill.get("changes").is_some() {
        if sub.get("submitted_primitive").is_some()
            || sub.get("submitted_phase_leaf").is_some()
            || design.get("synthesis").is_some()
            || design["phase_product"]
                .as_object()
                .is_some_and(|p| !p.is_empty())
            || design["qft"]
                .as_object()
                .is_some_and(|q| q.values().any(|f| f.get("rotation_backend").is_some()))
        {
            return Err("sliced transform cannot own synthesis selectors".into());
        }
        transform(geo, bill, reference, &sliced, &before, &after)?
    } else {
        let legacy = bill["attribution"].get("Q_basis").is_none()
            && before["attribution"]["Q_basis"] == "live_peak";
        let mut expected = if legacy {
            legacy_synthesis(before.clone())?
        } else {
            before.clone()
        };
        // The legacy projection adds the IQFT delta last, whereas 11D folded
        // it into the leaf sum. Accept only rounding noise in this comparison.
        if legacy && before.get("legacy_projection").is_some() {
            let projected = expected["T"].as_f64().ok_or("legacy total")?;
            let supplied = bill["T"].as_f64().ok_or("missing legacy total")?;
            if projected.to_bits().abs_diff(supplied.to_bits()) > 4 {
                return Err("legacy sliced price mismatch".into());
            }
            expected["T"] = bill["T"].clone();
        }
        if let Some(source) = bill.get("component_source") {
            expected["component_source"] = source.clone();
        }
        if !same(bill, &expected) {
            return Err("sliced synthesis bill mismatch".into());
        }
        if legacy {
            legacy_synthesis(after.clone())?
        } else {
            after.clone()
        }
    };
    let mut savings = json!({});
    let mut total = 0;
    for (i, &part) in SITES.iter().enumerate() {
        let name = if measured && i == IQFT {
            "feedback"
        } else {
            part
        };
        let site = &before["attribution"]["sites"][name];
        let is_cat_step = i < 4 && has_phase_changes && row["phase_changes"].get(part).is_some();
        let saving = if let Some(unit) = ct.get(name) {
            unit.checked_mul(number(&site["count"])?).ok_or(OVERFLOW)?
        } else if site["native"] == true || is_cat_step {
            number(&coherent[i])?
        } else {
            0
        };
        let revised = &after["attribution"]["sites"][name];
        if number(&site["base_T"])?.checked_sub(saving) != revised["base_T"].as_u64() {
            return Err(format!("unexpected sliced replacement at {name}"));
        }
        add(&mut total, saving, 1)?;
        savings[name] = json!(saving);
    }
    let base = number(&before["attribution"]["base_T"])?;
    if base.checked_sub(total) != after["attribution"]["base_T"].as_u64() {
        return Err("sliced aggregate mismatch".into());
    }
    let iqft = number(&coherent[IQFT])?;
    let retained = savings["exponent"].as_u64().unwrap_or(0);
    reconciliation["excluded_iqft_saved_T"] =
        json!(iqft.checked_sub(retained).ok_or("IQFT saving mismatch")?);
    reconciliation["unsliced_base_T"] = json!(base);
    reconciliation["applied_saved_T"] = json!(total);
    reconciliation["applied_saved_T_by_site"] = savings;
    out["sliced_reconciliation"] = reconciliation;
    out["slicedAdd"] = sliced["slicedAdd"].clone();
    out["sliced_scope"] = sliced["scope"].clone();
    if let Some(source) = bill.get("component_source") {
        out["component_source"] = source.clone();
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn geo2048() -> OrderFindingGeometry {
        OrderFindingGeometry::for_n(2048).unwrap()
    }

    // Shifted-adder Toom-5/Toom-3 policy (has nonzero shifted adders so sliced savings > 0).
    fn shifted_grow_request(sliced: bool) -> Value {
        let mut req: Value = serde_json::from_str(
            r#"{"mode":"PhaseProduct","overflow":"grow","exact_widths":true,"scratch_negation":false,"bands":[{"k":5,"threshold":400,"points":[[false,0],[false,-2],[false,2],[false,1],[false,-1],[true,0],[true,-4],[true,-2],[true,2]],"ops":[[4,0],[3,0,1,1,1],[3,0,2,0,2],[3,0,3,1,3],[3,0,4,0,4],[4,0],[3,0,1,0,2],[3,0,3,0,4],[4,0],[3,0,1,1,0],[3,0,2,1,2],[3,0,2,0,0],[3,0,3,1,3],[3,0,3,0,0],[3,0,4,1,4],[3,0,4,0,0],[4,0],[3,0,1,1,1],[3,0,3,1,1],[4,0],[3,0,1,0,0],[3,0,2,1,0],[3,0,3,0,0],[3,0,4,1,0],[4,4],[3,4,0,0,8],[3,4,1,1,6],[3,4,2,0,4],[3,4,3,1,2],[4,4],[3,4,0,1,8],[3,4,0,0,4],[3,4,1,0,6],[3,4,1,1,3],[3,4,2,1,4],[3,4,2,0,2],[3,4,3,0,1],[4,4],[3,4,1,0,4],[3,4,3,0,2],[4,4],[3,4,0,1,4],[3,4,1,1,3],[3,4,2,1,2],[3,4,3,1,1]]},{"k":3,"threshold":64,"points":[[false,0],[false,-2],[false,-1],[false,1],[true,0]],"ops":[[4,0],[3,0,1,1,1],[3,0,2,0,2],[4,0],[3,0,1,0,0],[3,0,2,1,2],[3,0,2,0,0],[4,0],[3,0,1,0,1],[4,0],[3,0,1,1,0],[3,0,2,1,0],[4,2]]}]}"#,
        )
        .unwrap();
        if sliced {
            req["sliced_add"] = json!(true);
        }
        req
    }

    fn plain_reference(req: &Value, measured: bool) -> Value {
        plain_reference_at(req, measured, &geo2048())
    }

    fn plain_reference_at(req: &Value, measured: bool, geo: &OrderFindingGeometry) -> Value {
        let row = native_census::derive(req, geo).unwrap();
        let mut parts = row["parts"].as_array().unwrap().clone();
        if measured {
            parts[6] = json!({"site": "feedback", "xw": 1, "zw": 0, "count": geo.x_w - 1, "base": 0, "rotations": geo.x_w - 1});
        }
        let base: u64 = parts.iter().map(|p| p["base"].as_u64().unwrap()).sum();
        let rots: u64 = parts.iter().map(|p| p["rotations"].as_u64().unwrap()).sum();
        let extra = row[if measured { "measured_extra" } else { "coherent_extra" }].as_u64().unwrap();
        let regs = if measured { geo.base_registers_measured } else { geo.base_registers_coherent };
        let rate = 3.075 * (rots as f64 / 0.005).log2() + 0.86;
        json!({
            "Q": regs + extra,
            "T": base as f64 + rots as f64 * rate,
            "base_T": base,
            "rotations": rots,
            "rate": rate,
            "delta": "1e-2",
            "widths": row["widths"],
            "parts": parts,
            "registers": regs,
            "peak_extra": extra,
            "readout": if measured { "semiclassical" } else { "coherent" },
            "readout_rounds": if measured { geo.x_w } else { 1 },
            "T_kind": "FIT"
        })
    }

    #[test]
    fn legacy_sliced_derives_at_other_widths() {
        let req_plain = shifted_grow_request(false);
        let req_sliced = shifted_grow_request(true);
        let mut saved = Vec::new();
        for n in [128u32, 2048, 4096] {
            let geo = OrderFindingGeometry::for_n(n).unwrap();
            let reference = plain_reference_at(&req_plain, true, &geo);
            let binding = json!({
                "board": "full",
                "request": req_sliced,
                "submitted": {"submitted_readout": "semiclassical"}
            });
            let out = derive(&binding, &geo, &reference).unwrap_or_else(|e| panic!("n = {n}: {e}"));
            saved.push(out["sliced_reconciliation"]["applied_saved_T"].as_u64().unwrap());
        }
        assert!(saved[0] > 0 && saved.windows(2).all(|w| w[0] < w[1]), "{saved:?}");
    }

    #[test]
    fn sliced_hybrid_kick_and_catalytic_step() {
        let req_plain = shifted_grow_request(false);
        let req_sliced = shifted_grow_request(true);
        let reference = plain_reference(&req_plain, true);

        // 1. Sliced + HRS-PP-hybrid (synthetic unsliced hybrid bill matching real schema)
        let h_census = native_census::hybrid(&req_plain, &geo2048()).unwrap();
        let load_b = h_census["extra"]["load"][0].as_u64().unwrap();
        let sub_b = h_census["extra"]["subtract"][0].as_u64().unwrap();
        let s3_b = h_census["extra"]["site3"][0].as_u64().unwrap();
        let q_base = load_b * 4095 + sub_b * 4095 + sub_b * 4 * 4095 + s3_b * 4095;
        let hybrid_bill = json!({
            "Q": 5500,
            "T": q_base as f64 + 1e11,
            "base_T": q_base,
            "rotations": 100000,
            "registers": 4399,
            "peak_extra": 1101,
            "catalyst": 0,
            "measured_ancilla": 0,
            "component_source": "computed",
            "attribution": [
                {"slot": "load", "calls": 4095, "per_call_base": load_b, "source": {"hybrid_pool_caps": h_census["pool_caps"]}},
                {"slot": "subtract", "calls": 4095, "per_call_base": sub_b, "source": {"hybrid_pool_caps": h_census["pool_caps"]}},
                {"slot": "site4Low", "calls": 16380, "per_call_base": sub_b, "source": {"hybrid_pool_caps": h_census["pool_caps"]}},
                {"slot": "site3", "calls": 4095, "per_call_base": s3_b, "source": "PP(2,2050)"},
                {"slot": "toffoli", "calls": 8190, "per_call_base": 4, "source": "skeleton"}
            ]
        });
        let b_hyb = json!({
            "board": "full",
            "request": req_sliced,
            "submitted": {"submitted_readout": "semiclassical", "submitted_comparator": "HRS-PP-hybrid"}
        });
        let out_hyb = compose(&b_hyb, &geo2048(), &reference, &hybrid_bill).expect("sliced hybrid");
        assert!(out_hyb["sliced_reconciliation"]["applied_saved_T"].as_u64().unwrap() > 0);
        assert_eq!(out_hyb["Q"], hybrid_bill["Q"]);
        assert_eq!(
            out_hyb["base_T"].as_u64().unwrap(),
            q_base - out_hyb["sliced_reconciliation"]["applied_saved_T"].as_u64().unwrap()
        );

        // 2. Sliced + selective_kick on scratch comparator
        let orig_base = reference["base_T"].as_u64().unwrap();
        let kick_bill = json!({
            "Q": reference["Q"].as_u64().unwrap() + 100,
            "T": reference["T"].as_f64().unwrap(),
            "base_T": orig_base,
            "rotations": reference["rotations"],
            "registers": reference["registers"],
            "catalyst": 32,
            "channel_ancilla": 0,
            "changes": {"step2": {"kind": "selective_kick", "workspace": 80}},
            "attribution": {"chargedPeak": reference["peak_extra"], "nativePeak": reference["peak_extra"]},
            "component_source": "computed"
        });
        let b_kick = json!({
            "board": "full",
            "request": req_sliced,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_full_run": {
                    "schema": "forshor.full-run-selection/v1",
                    "design": {
                        "schema": "forshor.design-local/v1",
                        "qft": {},
                        "phase_product": {"step2": {"backend": "selective_kick", "max_gradient_bits": 32}}
                    }
                }
            }
        });
        let out_kick = compose(&b_kick, &geo2048(), &reference, &kick_bill).expect("sliced kick");
        let saved_kick = out_kick["sliced_reconciliation"]["applied_saved_T"].as_u64().unwrap();
        assert!(saved_kick > 0);
        assert_eq!(out_kick["Q"], kick_bill["Q"]);
        assert_eq!(out_kick["base_T"].as_u64().unwrap(), orig_base - saved_kick);

        // 3. Sliced + catalytic step on native_transform
        let step2_base = reference["parts"][2]["base"].as_u64().unwrap();
        let cat_bill = json!({
            "Q": reference["Q"].as_u64().unwrap() + 48,
            "reference_Q": reference["Q"],
            "T": reference["T"].as_f64().unwrap(),
            "base_T": orig_base,
            "rotations": reference["rotations"].as_u64().unwrap() - reference["parts"][2]["rotations"].as_u64().unwrap(),
            "registers": reference["registers"],
            "catalyst": 48,
            "changes": {
                "step2": {
                    "kind": "catalytic_step",
                    "old_base": step2_base,
                    "new_base": step2_base,
                    "workspace": 100
                }
            },
            "component_source": "computed"
        });
        let b_cat = json!({
            "board": "full",
            "request": req_sliced,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_full_run": {
                    "schema": "forshor.full-run-selection/v1",
                    "design": {
                        "schema": "forshor.design-local/v1",
                        "qft": {},
                        "phase_product": {"step2": {"backend": "catalytic", "max_error": "25e-5"}}
                    }
                }
            }
        });
        let out_cat = compose(&b_cat, &geo2048(), &reference, &cat_bill).expect("sliced catalytic step");
        let saved_cat = out_cat["sliced_reconciliation"]["applied_saved_T"].as_u64().unwrap();
        assert!(saved_cat > 0);
        assert_eq!(out_cat["Q"], cat_bill["Q"]);
        assert_eq!(out_cat["base_T"].as_u64().unwrap(), orig_base - saved_cat);
    }
}
