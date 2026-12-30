//! Dynamic #397 HRS-PP-hybrid. Recompute member costs and workspace, even for
//! a policy that has never been registered. Reuse the validated price rules.
//! Source: forshor-submissions 2ed81b01373a31d4f99a0c651d68d4dfb4b669f2,
//! evaluation/export_v2/{hybrid_census.expected_sites,hybrid_compose._apply_design,
//! full_leaf_overlay._hybrid_leaf_scopes,fallback_overlay.method_rates}.
#![forbid(unsafe_code)]
mod leaf;
mod parse;
mod phase;

use forshor_schema::geometry::OrderFindingGeometry;
use forshor_schema::PricedAdder;
use legacy_shared::dims::Dims;
use legacy_shared::precision::{self, Scale};
use legacy_shared::selection::{self, Cut, Selection};
use legacy_shared::HybridCost as Cost;
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

type Result<T, E = &'static str> = std::result::Result<T, E>;

fn int(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("missing component")
}

fn digest(v: &Value) -> Result<String> {
    let data = serde_json::to_vec(v).map_err(|_| "component encoding")?;
    Ok(format!("{:x}", Sha256::digest(data)))
}

fn check_components(request: &Value, ledger: &Value, d: &Dims) -> Result<()> {
    if ledger.get("request").is_some_and(|r| r != request)
        || ledger["iqft"] != 6
        || ledger["widths"]["xW"] != d.x
        || ledger["widths"]["workW"] != d.work
        || ledger["widths"]["yW"] != d.data
        || ledger["widths"]["scratchW"] != d.scratch
    {
        return Err("coherent reference mismatch");
    }
    let p = &ledger["parts"];
    if p.as_array().map(Vec::len) != Some(9)
        || p[0]["zw"] != d.work + 1
        || p[1]["zw"] != d.work + 1
        || p[2]["zw"] != d.data + 2
        || [4, 5, 6, 7].iter().any(|&i| p[i]["zw"] != 0)
        || p[8]["site"] != "own"
    {
        return Err("coherent reference site widths");
    }
    for (i, width, count) in [
        (4, d.data + 1, 2 * d.x),
        (5, d.work, 2 * d.x),
        (6, d.x, 1),
        (7, d.scratch, 4 * d.x),
    ] {
        if p[i]["site"] != "qft" || p[i]["xw"] != width || p[i]["count"] != count {
            return Err("reference QFT site mismatch");
        }
    }
    Ok(())
}

fn per_call(part: &Value) -> Result<Cost> {
    let calls = int(&part["count"])?;
    let base = int(&part["base"])?;
    let rot = int(&part["rotations"])?;
    if calls == 0 || base % calls != 0 || rot % calls != 0 {
        return Err("nonintegral split");
    }
    Ok(Cost {
        base: base / calls,
        rot: rot / calls,
    })
}

fn split(pair: &Value) -> Result<Cost> {
    Ok(Cost {
        base: int(&pair[0])?,
        rot: int(&pair[1])?,
    })
}

#[derive(Default)]
struct Run {
    overflow: bool,
    cost: Cost,
    attribution: Vec<Value>,
    peak: u64,
    catalyst: usize,
    cuts: BigUint,
}

impl Run {
    fn accumulate(&mut self, calls: u64, cost: Cost, workspace: u64) {
        let add = |total, n| method_rules::replace(total, 0, n, calls);
        let (Some(base), Some(rot)) =
            (add(self.cost.base, cost.base), add(self.cost.rot, cost.rot))
        else {
            self.overflow = true;
            return;
        };
        self.cost = Cost { base, rot };
        self.peak = self.peak.max(workspace);
    }

    fn charge(&mut self, slot: &str, calls: u64, cost: Cost, workspace: u64, source: Value) {
        self.accumulate(calls, cost, workspace);
        self.attribution.push(
            json!({"slot":slot, "calls":calls, "per_call_base":cost.base,
            "per_call_rotations":cost.rot, "workspace":workspace, "source":source}),
        );
    }

    fn scaled(
        &mut self,
        d: &Dims,
        options: &Selection,
        sites: &Value,
        parts: &Value,
        adder: PricedAdder,
    ) -> Result<()> {
        let native = int(&sites["peak"]["cmpLowM"])?;
        if options.route == "A"
            && !options
                .families
                .get("comparator")
                .is_some_and(|f| f.catalytic)
        {
            self.charge(
                "cmpLowM",
                2 * d.x,
                per_call(&parts[5])?,
                native,
                json!("scaled_qft"),
            );
        } else {
            // scaled_route_cost(2347) at the declared adder, independent of the PP.
            let (ands, workspace) = legacy_shared::scaled_member::cost(options.route, d.work, adder)
                .ok_or("unknown scaled member")?;
            let cost = Cost {
                base: 4 * ands,
                rot: 0,
            };
            self.catalyst = self.catalyst.max(d.work as usize);
            self.peak = self.peak.max(native);
            self.charge(
                "cmpLowM",
                2 * d.x,
                cost,
                workspace,
                json!({"scaled":options.route, "adder": adder.id()}),
            );
        }
        Ok(())
    }
}

struct Transform<'a> {
    slot: &'a str,
    family: &'a str,
    cut_slot: &'a str,
    width: usize,
    calls: u64,
    native: Cost,
}

impl Transform<'_> {
    fn charge(
        &self,
        run: &mut Run,
        options: &Selection,
        sites: &Value,
        scale: &Scale,
        family_calls: u64,
    ) -> Result<()> {
        let n = self.width;
        let family = options.families.get(self.family);
        let workspace = int(&sites["peak"][self.slot])?;
        if let Some(&cut) = options.cuts.get(self.cut_slot) {
            if family.is_some_and(|f| !f.allowance.is_zero()) {
                return Err("stacked approximate family");
            }
            let (cost, tail, peak, mut source) = match cut {
                Cut::Classic(m) => {
                    let (cost, tail) = scale.classic(n, m);
                    (cost, tail, u64::from(m >= 2), json!({"classic":m}))
                }
                Cut::Direct(t) => {
                    let (cost, tail) = scale.direct(n, t);
                    (cost, tail, 1, json!({"directCT":t}))
                }
                Cut::Arithmetic(t) => {
                    let row = &sites["cuts"][t.to_string()][n.to_string()];
                    let cost =
                        split(row).map_err(|_| "arithmeticCT parameter outside template set")?;
                    (
                        cost,
                        scale.direct(n, t).1,
                        int(&row[2])?,
                        json!({"arithmeticCT":t}),
                    )
                }
            };
            let bound = tail * self.calls;
            source["cut_units"] = json!(bound.to_string());
            run.cuts += bound;
            run.charge(self.slot, self.calls, cost, peak, source);
        } else if let Some(family) = family {
            let (depth, error) = scale.band_depth(n, family_calls, &family.allowance);
            if depth < 2 || &error * family_calls > family.allowance {
                return Err("family error ceiling");
            }
            let bound = (error * self.calls).to_string();
            let k = depth - 1;
            // site_excess never refunds any of the native timeline maximum.
            run.peak = run.peak.max(workspace);
            if family.catalytic {
                let ands = k * (2 * n - k - 1);
                let cost = Cost {
                    base: 4 * ands as u64,
                    rot: 0,
                };
                run.catalyst = run.catalyst.max(depth);
                run.charge(
                    self.slot,
                    self.calls,
                    cost,
                    2 * k as u64,
                    json!({"merged_depth":depth, "error_units":bound}),
                );
            } else {
                run.charge(
                    self.slot,
                    self.calls,
                    precision::ladder(n, k),
                    workspace.max(1),
                    json!({"band_depth":depth, "error_units":bound}),
                );
            }
        } else {
            run.charge(
                self.slot,
                self.calls,
                self.native,
                workspace,
                json!({"qft":n}),
            );
        }
        Ok(())
    }
}

fn substitute_shells(run: &mut Run, sites: &Value) -> Result<u64> {
    let before = run.cost.base;
    for charge in &mut run.attribution {
        let slot = charge["slot"].as_str().ok_or("missing slot")?;
        let source = &charge["source"];
        if source.get("catalytic_step").is_some() || !is_product(slot, source) {
            continue;
        }
        let profile = &sites["signed"][slot];
        let saving = int(&profile[0])?;
        let extra = int(&profile[1])?;
        let cost = int(&charge["per_call_base"])?;
        let calls = int(&charge["calls"])?;
        let adjusted = cost.checked_sub(saving).ok_or("shell underflow")?;
        let peak = int(&charge["workspace"])? + extra;
        run.peak = run.peak.max(peak);
        run.cost.base = method_rules::replace(run.cost.base, cost * calls, adjusted, calls)
            .ok_or("shell replacement")?;
        charge["per_call_base"] = json!(adjusted);
        charge["workspace"] = json!(peak);
        charge["signed_shell"] = json!({"per_call_saving":saving,"extra":extra});
    }
    Ok(before - run.cost.base)
}

fn compose(
    binding: &Value,
    geo: &OrderFindingGeometry,
    ledger: &Value,
    plan: &Value,
    delta: Option<(u128, u128)>,
) -> Result<Value> {
    let d = &Dims::new(geo);
    if binding["board"] != "full" {
        return Err("full board required");
    }
    let request = &binding["request"];
    let key = digest(request)?;
    check_components(request, ledger, d)?;
    let submitted = &binding["submitted"];
    let scale = Scale::for_design(&submitted["submitted_full_run"]["design"], geo);
    let hybrid_opts = parse::parse_hybrid(submitted, &scale)?;
    let options = &hybrid_opts.sel;
    options.check_plan(plan)?;
    let mut computed = native_census::hybrid(request, geo).map_err(|_| "hybrid census")?;
    if options.signed && !options.measured && !options.families.contains_key("exponent") {
        // A full-width CT is the uncut IQFT; the hybrid census omits its shell profile.
        let full =
            native_census::arithmetic_ct(request, geo, d.x, d.x).map_err(|_| "IQFT shell")?;
        let iqft = per_call(&ledger["parts"][6])?;
        if (full.0, full.1) != (iqft.base, iqft.rot) || computed["peak"]["exponent"] != full.2 {
            return Err("IQFT shell census mismatch");
        }
        computed["signed"]["exponent"] = json!([full.3, full.4]);
    }
    computed["cuts"] = json!({});
    for (slot, cut) in &options.cuts {
        if let Cut::Arithmetic(t) = cut {
            let width = match *slot {
                "wide" => d.data + 2,
                "t2" | "carry" | "accum" => d.data + 1,
                _ => d.work,
            };
            let charge = native_census::arithmetic_ct(request, geo, width as u64, *t as u64)
                .map_err(|_| "truncated census")?;
            computed["cuts"][t.to_string()][width.to_string()] = json!(charge);
            let member = match *slot {
                "t1" => "qft1",
                "t2" => "qft2",
                "t5" => "qft5",
                "wide" => "cmpWide",
                "carry" => "cmpCarry",
                "accum" => "cmpAccum",
                "low" => "cmpLow",
                _ => return Err("unknown cut"),
            };
            computed["signed"][member] = json!([charge.3, charge.4]);
        }
    }
    let sites = &computed;
    let parts = &ledger["parts"];
    let mut run = Run::default();
    let (changes, wide_signed_saving) = phase::products(&mut run, geo, options, request, parts, sites)?;
    run.charge(
        "site3",
        d.x,
        split(&sites["extra"]["site3"])?,
        int(&sites["peak"]["site3"])?,
        json!("PP(2,2050)"),
    );
    let gradients = if options.flag { 1 } else { 2 };
    run.charge(
        "toffoli",
        2 * d.x,
        Cost { base: 4, rot: 0 },
        0,
        json!("skeleton"),
    );
    run.charge(
        "gradient",
        gradients * d.x,
        Cost {
            base: 1,
            rot: d.data - 1,
        },
        0,
        json!("odd modulus"),
    );
    let adder = legacy_shared::scaled_member::declared_adder(request)?;
    run.scaled(d, options, sites, parts, adder)?;

    // #397 hybrid_census.expected_sites, grouped. The coherent exponent IQFT
    // occurs once, while measured feedback has one rotation per later round.
    let data = per_call(&parts[4])?;
    let work = per_call(&parts[5])?;
    let wide = split(&sites["extra"]["cmpWide"])?;
    let mut transforms = Vec::new();
    for (slot, family, cut_slot, width, repeats, native) in [
        ("qft1", "work", "t1", d.work, 1, work),
        ("qft2", "data", "t2", d.data + 1, 2, data),
        (
            "cmpWide",
            "comparator",
            "wide",
            d.data + 2,
            gradients * 2,
            wide,
        ),
        ("cmpCarry", "comparator", "carry", d.data + 1, 2, data),
        ("cmpAccum", "comparator", "accum", d.data + 1, 4, data),
        ("cmpLow", "comparator", "low", d.work, 2, work),
        ("qft5", "work", "t5", d.work, 1, work),
    ] {
        transforms.push(Transform {
            slot,
            family,
            cut_slot,
            width: width as usize,
            calls: repeats * d.x,
            native,
        });
    }
    if options.measured {
        run.charge(
            "feedback",
            d.x - 1,
            Cost { base: 0, rot: 1 },
            0,
            json!("semiclassical"),
        );
    } else {
        transforms.push(Transform {
            slot: "exponent",
            family: "exponent",
            cut_slot: "",
            width: d.x as usize,
            calls: 1,
            native: per_call(&parts[6])?,
        });
    }
    for member in &transforms {
        let calls = transforms
            .iter()
            .filter(|m| m.family == member.family && !options.cuts.contains_key(m.cut_slot))
            .map(|m| m.calls)
            .sum();
        member.charge(&mut run, options, sites, &scale, calls)?;
    }
    if run.overflow {
        return Err("hybrid count overflow");
    }

    // Hybrid beside catalytic-b2 primitive or CMA phase leaf (including
    // joint catalytic steps and arithmeticCT drivers).
    if hybrid_opts.b2 || hybrid_opts.b3 || hybrid_opts.cma.is_some() {
        let settled = if hybrid_opts.b2 {
            leaf::settle_b2(&mut run, options, &scale, delta)?
        } else if hybrid_opts.b3 {
            leaf::settle_b3(&mut run, options, &scale, delta, hybrid_opts.b3_atlas)?
        } else {
            leaf::settle_cma(request, geo, &mut run, options, hybrid_opts.cma.as_ref().unwrap(), &scale, delta)?
        };
        let measured_ancilla = u64::from(settled.channel);
        let kind = if settled.channel || settled.direct || hybrid_opts.b3 {
            "expected"
        } else {
            "deterministic"
        };
        let registers = (d.data + d.work + 3) as u64 + if options.measured { 1 } else { d.x };
        let q = registers + run.peak + settled.resident as u64 + measured_ancilla;
        let mut assumptions = vec![
            format!("#397 exact grow PP, odd {}-bit modulus, delta 1e-2, one-qubit negation", d.data),
            format!("recomputed HRS components, fixed {}-wire scaled primitive; shared catalyst prepared once", d.work),
            "Logical T fit for one order-finding run; synthesis certificates assumed".to_string(),
        ];
        if settled.channel {
            assumptions
                .push("Expected channel T, one clean measured ancilla, protocol-local feed-forward".to_string());
        }
        if settled.mixed {
            assumptions
                .push("Independent classical random mixture choice for each rotation and shot".to_string());
        }
        if settled.direct {
            assumptions
                .push("Direct upper 95% next finer grid at twice the allocated rational tolerance".to_string());
        }
        let mut result = json!({
            "Q": q,
            "T": settled.total_t,
            "T_kind": kind,
            "base_T": run.cost.base,
            "rotations": run.cost.rot,
            "rate": settled.single_rate,
            "eps": settled.eps_down,
            "RS_model_epsilon": settled.rs_input,
            "prep_T": settled.prep_t,
            "rounds": d.x,
            "registers": registers,
            "peak_extra": run.peak,
            "catalyst": settled.resident,
            "budget": settled.budget,
            "synthesis": settled.synthesis,
            "method_counts": settled.counts,
            "measured_ancilla": measured_ancilla,
            "leaf": if hybrid_opts.b2 || hybrid_opts.b3 { submitted["submitted_primitive"].clone() } else { submitted["submitted_phase_leaf"].clone() },
            "leaf_overlay": settled.detail,
            "signed_shell_saving": 0,
            "attribution": run.attribution,
            "request_sha256": key,
            "assumptions": assumptions,
            "remaining_charges": ["repetitions and classical recovery", "fault-tolerant physical implementation"]
        });
        if !changes.is_empty() {
            result["changes"] = Value::Object(changes);
        }
        return Ok(result);
    }

    let saving = if options.signed {
        substitute_shells(&mut run, sites)? + wide_signed_saving
    } else {
        0
    };
    let bill = scale.settle(&run.cuts, run.catalyst, run.cost, options)?;
    let counts = attribute(&mut run, options, plan, &bill)?;
    let mut total = run.cost.base as f64;
    for (&method, &rotations) in &counts {
        total += rotations as f64 * bill.rate(method)?.0;
    }
    total += bill.prep_t;
    if !total.is_finite() || total <= 0.0 {
        return Err("hybrid price outside range");
    }
    // Preparation uses the global method, also used on every odd-modulus gradient.
    let prep_method = options.global.unwrap_or("ross_selinger");
    let mixed = counts.contains_key("mixed_fallback")
        || (run.catalyst > 0 && prep_method == "mixed_fallback");
    let channel =
        mixed || counts.contains_key("fallback") || (run.catalyst > 0 && prep_method == "fallback");
    let measured_ancilla = u64::from(channel);
    let direct = counts.contains_key("direct") || (run.catalyst > 0 && prep_method == "direct");
    let kind = if channel || direct {
        "expected"
    } else {
        "deterministic"
    };
    let synthesis = if counts.len() == 1 {
        *counts.keys().next().unwrap()
    } else {
        "per_site"
    };
    let rate = if synthesis == "per_site" {
        None
    } else {
        Some(bill.rate(synthesis)?.0)
    };
    let registers = (d.data + d.work + 3) as u64 + if options.measured { 1 } else { d.x };
    let q = registers + run.peak + run.catalyst as u64 + measured_ancilla;
    let mut assumptions = vec![format!("#397 exact grow PP, odd {}-bit modulus, delta 1e-2, one-qubit negation", d.data),
        format!("recomputed HRS components, fixed {}-wire scaled primitive; shared catalyst prepared once", d.work),
        "Logical T fit for one order-finding run; synthesis certificates assumed".to_string()];
    if channel {
        assumptions
            .push("Expected channel T, one clean measured ancilla, protocol-local feed-forward".to_string());
    }
    if mixed {
        assumptions.push("Independent classical random mixture choice for each rotation and shot".to_string());
    }
    if direct {
        assumptions
            .push("Direct upper 95% next finer grid at twice the allocated rational tolerance".to_string());
    }
    let mut result = json!({"Q":q,"T":total,"T_kind":kind,"base_T":run.cost.base,
        "rotations":run.cost.rot,"rate":rate,"eps":bill.budget["per_use_down"],
        "RS_model_epsilon":bill.eps,"prep_T":bill.prep_t,"rounds":d.x,
        "registers":registers,"peak_extra":run.peak,"catalyst":run.catalyst,"budget":bill.budget,
        "synthesis":synthesis,"method_counts":counts,"measured_ancilla":measured_ancilla,
        "leaf":submitted["submitted_phase_leaf"],"signed_shell_saving":saving,
        "attribution":run.attribution,"request_sha256":key,
        "assumptions":assumptions,
        "remaining_charges":["repetitions and classical recovery", "fault-tolerant physical implementation"]});
    if !changes.is_empty() {
        result["changes"] = Value::Object(changes);
    }
    if options.signed {
        result["leaf_items"] = Value::Array(leaf::signed_leaf_items(request, d, &run.attribution)?);
    }
    Ok(result)
}

// #397 full_leaf_overlay._hybrid_leaf_scopes: the arithmetic cut still
// contains twiddle products. Ladders and leading-bit pairs do not.
pub(crate) fn is_product(slot: &str, source: &Value) -> bool {
    matches!(slot, "load" | "subtract" | "site3" | "site4Low" | "unload")
        || source == "scaled_qft"
        || source.get("qft").is_some()
        || source.get("arithmeticCT").is_some()
}

fn attribute<'a>(
    run: &mut Run,
    options: &'a Selection,
    plan: &'a Value,
    bill: &precision::Settlement,
) -> Result<BTreeMap<&'a str, u64>> {
    let mut counts = BTreeMap::new();
    let mut pending = options.methods.clone();
    for entry in &mut run.attribution {
        let slot = entry["slot"].as_str().ok_or("slot")?;
        let site = match slot {
            "load" => "step1",
            "subtract" => "step2",
            "site4Low" => "step4",
            "unload" => "step5",
            "qft1" | "qft5" => "work",
            "qft2" => "data",
            "exponent" => "exponent",
            "cmpLow" | "cmpLowM" | "cmpWide" | "cmpCarry" | "cmpAccum" => "comparator",
            "site3" => "site3",
            "toffoli" | "gradient" | "feedback" => "rest",
            _ => return Err("unknown hybrid slot"),
        };
        let product = is_product(slot, &entry["source"]);
        let rotations = int(&entry["calls"])? * int(&entry["per_call_rotations"])?;
        entry["role"] = json!(site);
        entry["rotations"] = json!(rotations);
        if rotations == 0 {
            if options
                .methods
                .get(site)
                .is_some_and(|&m| m == "ross_selinger")
            {
                pending.remove(site);
            }
            continue;
        }
        let (method, owner) = if options.phases.contains_key(site) {
            match options.global {
                Some(g) => (g, "global"),
                None => ("ross_selinger", "reference"),
            }
        } else {
            options.rotation(plan, site, product)?
        };
        let (rate, input) = bill.rate(method)?;
        pending.remove(site);
        *counts.entry(method).or_insert(0u64) += rotations;
        entry["owner"] = json!(owner);
        entry["method"] = json!(method);
        entry["rate"] = json!(rate);
        entry["model_input"] = json!(input);
    }
    if !pending.is_empty() {
        return Err("hybrid rotation override has no surviving site");
    }
    if counts.values().sum::<u64>() != run.cost.rot {
        return Err("unattributed rotations");
    }
    Ok(counts)
}

pub use leaf::last_b3_refusal;

pub fn derive(
    binding: &Value,
    geo: &OrderFindingGeometry,
    ledger: &Value,
    plan: &Value,
) -> Result<Value, String> {
    compose(binding, geo, ledger, plan, None).map_err(str::to_owned)
}

/// `derive` at the run's failure budget (`None`: 1e-2). Only a settlement
/// whose bound is a statement about the run's own pool (adaptive B3's atlas)
/// reads it; every other settlement is the 1e-2 one, rescaled by the caller.
pub fn derive_at(
    binding: &Value,
    geo: &OrderFindingGeometry,
    ledger: &Value,
    plan: &Value,
    delta: Option<(u128, u128)>,
) -> Result<Value, String> {
    compose(binding, geo, ledger, plan, delta).map_err(str::to_owned)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn geo2048() -> OrderFindingGeometry {
        OrderFindingGeometry::for_n(2048).unwrap()
    }
    use num_bigint::BigUint;

    fn k14_grow_request() -> Value {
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

    fn hybrid_plan(
        readout: &str,
        step3: &str,
        route: &str,
        step2_sel: &str,
        step2_src: &str,
        leaf_sel: &str,
        cuts: Value,
    ) -> Value {
        let mut qft = json!({
            "data": {"family_backend": "ross_selinger", "family_target": "exact", "effective": "native", "native_twiddles_if_present": leaf_sel, "non_leaf_rotations_if_present": "ross_selinger"},
            "work": {"family_backend": "ross_selinger", "family_target": "exact", "effective": "native", "native_twiddles_if_present": leaf_sel, "non_leaf_rotations_if_present": "ross_selinger"},
            "comparator": {"family_backend": "ross_selinger", "family_target": "exact", "effective": if route == "A" { "native" } else { "per_member" }, "native_twiddles_if_present": leaf_sel, "non_leaf_rotations_if_present": "ross_selinger"}
        });
        if readout == "coherent" {
            qft["exponent"] = json!({"family_backend": "ross_selinger", "family_target": "exact", "effective": "native", "native_twiddles_if_present": if leaf_sel == "signed_product" || leaf_sel == "catalytic-b2" || leaf_sel == "cma" { leaf_sel } else { "ross_selinger" }, "non_leaf_rotations_if_present": "ross_selinger"});
        }
        json!({
            "comparator": "HRS-PP-hybrid",
            "readout": readout,
            "step3": step3,
            "scaled_route": route,
            "residual_rotations": "ross_selinger",
            "phase_product": {
                "step1": {"selection": leaf_sel, "source": if leaf_sel == "ross_selinger" { "reference" } else { "leaf" }},
                "step2": {"selection": step2_sel, "source": step2_src},
                "step4": {"selection": leaf_sel, "source": if leaf_sel == "ross_selinger" { "reference" } else { "leaf" }},
                "step5": {"selection": leaf_sel, "source": if leaf_sel == "ross_selinger" { "reference" } else { "leaf" }}
            },
            "qft": qft,
            "hybrid_cuts": cuts
        })
    }

    fn assert_hrs_budget_and_q(bill: &Value) {
        let b = &bill["budget"];
        let den: BigUint = b["denominator"].as_str().unwrap().parse().unwrap();
        let keys: &[&str] = if b.get("phase_units").is_some() {
            &["cut_units", "family_units", "phase_units", "prep_units", "synthesis_units"]
        } else {
            &["cut_units", "family_units", "prep_units", "synthesis_units"]
        };
        let sum: BigUint = keys
            .iter()
            .map(|k| b[k].as_str().unwrap().parse::<BigUint>().unwrap())
            .sum();
        assert_eq!(sum * 200u32, den);
        assert_eq!(
            bill["Q"].as_u64().unwrap(),
            bill["registers"].as_u64().unwrap()
                + bill["peak_extra"].as_u64().unwrap()
                + bill["catalyst"].as_u64().unwrap()
                + bill["measured_ancilla"].as_u64().unwrap()
        );
    }

    #[test]
    fn hybrid_catalytic_step_coherent_readout() {
        let req = k14_grow_request();
        let ledger = native_census::derive(&req, &geo2048()).unwrap();
        let plan = hybrid_plan("coherent", "flag_carry", "B-Y", "catalytic", "step", "ross_selinger", json!({}));
        let binding = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "coherent",
                "submitted_comparator": "HRS-PP-hybrid",
                "submitted_hybrid_step3": "flag_carry",
                "submitted_scaled_catalytic_route": "B-Y",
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
        let bill = derive(&binding, &geo2048(), &ledger, &plan).expect("coherent catalytic step");
        assert_hrs_budget_and_q(&bill);
        assert_eq!(bill["registers"], 8494);
        assert!(bill["changes"].get("step2").is_some());
    }

    #[test]
    fn legacy_hrs_catalytic_step_prices_at_other_widths() {
        let req = k14_grow_request();
        let mut registers = Vec::new();
        for n in [128u32, 2048, 4096] {
            let geo = OrderFindingGeometry::for_n(n).unwrap();
            let ledger = native_census::derive(&req, &geo).unwrap();
            let plan = hybrid_plan("coherent", "flag_carry", "B-Y", "catalytic", "step", "ross_selinger", json!({}));
            let binding = json!({
                "board": "full",
                "request": req,
                "submitted": {
                    "submitted_readout": "coherent",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_hybrid_step3": "flag_carry",
                    "submitted_scaled_catalytic_route": "B-Y",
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
            let bill = derive(&binding, &geo, &ledger, &plan).unwrap_or_else(|e| panic!("n = {n}: {e}"));
            assert_hrs_budget_and_q(&bill);
            assert!(bill["changes"].get("step2").is_some());
            if n == 2048 {
                assert_eq!(bill["registers"], 8494);
            }
            registers.push(bill["registers"].as_u64().unwrap());
        }
        assert!(registers.windows(2).all(|w| w[0] < w[1]), "{registers:?}");
    }

    #[test]
    fn hybrid_catalytic_step_with_rotations_and_signed_leaf() {
        let req = k14_grow_request();
        let ledger = native_census::derive(&req, &geo2048()).unwrap();

        // 1. rotations.fallback + step2=catalytic
        let plan_fb = hybrid_plan("semiclassical", "borrowed_helper", "A", "catalytic", "step", "fallback", json!({}));
        let b_fb = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_comparator": "HRS-PP-hybrid",
                "submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "rotations", "method": "fallback"},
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
        let bill_fb = derive(&b_fb, &geo2048(), &ledger, &plan_fb).expect("rotations.fallback");
        assert_hrs_budget_and_q(&bill_fb);
        assert_eq!(bill_fb["T_kind"], "expected");
        assert_eq!(bill_fb["measured_ancilla"], 1);

        // 2. signed_product + step2=catalytic
        let plan_sg = hybrid_plan("semiclassical", "borrowed_helper", "A", "catalytic", "step", "signed_product", json!({}));
        let b_sg = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_comparator": "HRS-PP-hybrid",
                "submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "signed_product"},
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
        let bill_sg = derive(&b_sg, &geo2048(), &ledger, &plan_sg).expect("signed_product");
        assert_hrs_budget_and_q(&bill_sg);
        assert!(bill_sg["signed_shell_saving"].as_u64().unwrap() > 0);
    }

    #[test]
    fn hybrid_b2_and_cma_with_catalytic_step_and_driver() {
        let req = k14_grow_request();
        let ledger = native_census::derive(&req, &geo2048()).unwrap();

        // 1. Hybrid + catalyticB2 + step2=catalytic
        let plan_b2 = hybrid_plan("semiclassical", "borrowed_helper", "A", "catalytic", "step", "catalytic-b2", json!({}));
        let b_b2 = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_comparator": "HRS-PP-hybrid",
                "submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "pp", "backend": "catalytic-b2"},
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
        let bill_b2 = derive(&b_b2, &geo2048(), &ledger, &plan_b2).expect("B2 + step2=catalytic");
        assert_hrs_budget_and_q(&bill_b2);
        assert!(bill_b2["leaf_overlay"]["sites"].as_u64().unwrap() > 0);

        // 2. Hybrid + catalyticB2 + driver.work=arithmeticCT
        let plan_b2_drv = hybrid_plan(
            "coherent",
            "borrowed_helper",
            "A",
            "catalytic-b2",
            "leaf",
            "catalytic-b2",
            json!({"t1": {"cut": "truncated", "t": 85}, "t5": {"cut": "truncated", "t": 85}}),
        );
        let b_b2_drv = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "coherent",
                "submitted_comparator": "HRS-PP-hybrid",
                "submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "pp", "backend": "catalytic-b2"},
                "submitted_aqft_driver": {"schema": "forshor.aqft-driver/v1", "work": {"choice": "arithmeticCT", "t": 85}}
            }
        });
        let bill_b2_drv = derive(&b_b2_drv, &geo2048(), &ledger, &plan_b2_drv).expect("B2 + arithmeticCT");
        assert_hrs_budget_and_q(&bill_b2_drv);

        // 3. Hybrid + CMA leaf (plain & with max_leaf_bits + step2=catalytic)
        let plan_cma = hybrid_plan("semiclassical", "borrowed_helper", "A", "catalytic", "step", "cma", json!({}));
        let b_cma = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_comparator": "HRS-PP-hybrid",
                "submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "cma", "max_error": "25e-5", "max_leaf_bits": 24},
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
        let bill_cma = derive(&b_cma, &geo2048(), &ledger, &plan_cma).expect("CMA + step2=catalytic");
        assert_hrs_budget_and_q(&bill_cma);
        assert!(bill_cma["leaf_overlay"]["rotations_removed"].as_u64().unwrap() > 0);
    }
}
