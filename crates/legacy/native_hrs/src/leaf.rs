//! Hybrid `catalytic-b2` primitive and `cma` phase-leaf pricing,
//! including joint composition with catalytic steps and arithmeticCT drivers.

use crate::parse::CmaSpec;
use crate::{int, is_product, Result, Run};
use legacy_shared::dims::Dims;
use legacy_shared::census_product::{Engine, Route};
use legacy_shared::census_table as table;
use legacy_shared::precision::Scale;
use legacy_shared::selection::Selection;
use legacy_shared::synthesis_data as synth_data;
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};


fn binary64(a: &BigUint, b: &BigUint, nearest: bool) -> Result<f64> {
    if a.is_zero() || a >= b {
        return Err("invalid tolerance");
    }
    let mut shift = b.bits() - a.bits();
    if (a << shift) < *b {
        shift += 1;
    }
    if shift > 1022 {
        return Err("subnormal tolerance");
    }
    let scaled = a << (shift + 52);
    let mut sig = (&scaled / b).to_u64().ok_or("tolerance significand")?;
    if nearest {
        let twice = (scaled % b) << 1usize;
        if twice > *b || (twice == *b && sig % 2 == 1) {
            sig += 1;
        }
    }
    Ok(f64::from_bits(((1022 - shift) << 52) + sig))
}

fn direct_rate(share: &BigUint, denominator: &BigUint) -> Option<f64> {
    let twice = share * 2u32;
    synth_data::DIRECT
        .iter()
        .find(|(d, _)| &twice * *d >= *denominator)
        .map(|(_, rate)| *rate)
}

fn price_rate(method: &str, eps: f64, nearest: f64, direct: Option<f64>) -> Result<(f64, f64)> {
    let input = if method == "ross_selinger" {
        eps
    } else {
        nearest
    };
    let rate = match method {
        "ross_selinger" => (3.075 * (1.0 / input).log2() + 0.86).max(1.0),
        "fallback" => 1.03 * (1.0 / (2.0 * input)).log2() + 5.75,
        "mixed_fallback" => 0.53 * (1.0 / (2.0 * input)).log2() + 4.86,
        "direct" => direct.ok_or("hybrid direct precision outside grid")?,
        _ => return Err("unsupported hybrid rate"),
    };
    Ok((rate, input))
}

fn prep_charge(
    b_res: usize,
    prep: &BigUint,
    unit: &BigUint,
    global: &str,
) -> Result<(f64, Value)> {
    if b_res < 4 {
        return Err("undersized catalyst");
    }
    let count = b_res - 3;
    let prep_den = unit * count;
    let per_use = binary64(prep, &prep_den, false)?;
    let fit = if global == "ross_selinger" {
        binary64(prep, unit, true)? / count as f64
    } else {
        binary64(prep, &prep_den, true)?
    };
    let (rate, _) = price_rate(global, fit, fit, direct_rate(prep, &prep_den))?;
    let prep_t = count as f64 * rate + 1.0;
    Ok((
        prep_t,
        json!({
            "count": count,
            "model_input": fit,
            "per_use_down": per_use,
            "method": global,
            "rate": rate
        }),
    ))
}

fn site_of_slot(slot: &str) -> Result<&'static str> {
    match slot {
        "load" => Ok("step1"),
        "subtract" => Ok("step2"),
        "site4Low" => Ok("step4"),
        "unload" => Ok("step5"),
        "qft1" | "qft5" => Ok("work"),
        "qft2" => Ok("data"),
        "exponent" => Ok("exponent"),
        "cmpLow" | "cmpLowM" | "cmpWide" | "cmpCarry" | "cmpAccum" => Ok("comparator"),
        "site3" => Ok("site3"),
        "toffoli" | "gradient" | "feedback" => Ok("rest"),
        _ => Err("unknown hybrid slot"),
    }
}

pub(crate) struct LeafSettlement<'a> {
    pub total_t: f64,
    pub prep_t: f64,
    pub resident: usize,
    pub counts: BTreeMap<&'a str, u64>,
    pub eps_down: Option<f64>,
    pub rs_input: f64,
    pub single_rate: Option<f64>,
    pub synthesis: &'a str,
    pub channel: bool,
    pub mixed: bool,
    pub direct: bool,
    pub budget: Value,
    pub detail: Value,
}

thread_local! {
    static LAST_B3: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// The rotation pool delta/2 at the run's failure budget (`None`: 1e-2), in `scale`'s units, and its label.
fn delta_label(dn: u128, dd: u128) -> String {
    if (dn, dd) == (1, 100) {
        "1e-2".to_owned()
    } else {
        format!("{dn}/{dd}")
    }
}

fn run_pool(scale: &Scale, delta: Option<(u128, u128)>) -> (BigUint, u128, u128) {
    let (dn, dd) = delta.unwrap_or((1, 100));
    (&scale.unit * BigUint::from(dn) / (BigUint::from(dd) * 2u32), dn, dd)
}

/// The figures behind this thread's last `kick_b3_atlas` refusal on the hybrid.
pub fn last_b3_refusal() -> Option<String> {
    LAST_B3.with(|c| c.borrow_mut().take())
}

/// Settle `submitted_primitive = adaptive-b3` on a grow HRS-PP-hybrid run.
///
/// The probe replaces every rotation catalytic B2 would kick (the same
/// sites, `settle_b2`'s rule): the atlas's expected T per site, rounded up once
/// over the census; one probe qubit measured and reset, live only while its
/// site runs; and the atlas's certified loss per site, claimed
/// from the pool after the declared losses. No gradient of its own: a scaled
/// route's catalyst is prepared from the pool as without the primitive.
///
/// The atlas bound is a statement about the run's own pool, so B3 is settled
/// at `delta` (`None`: 1e-2) directly rather than at 1e-2 and rescaled.
pub(crate) fn settle_b3<'a>(
    run: &mut Run,
    options: &'a Selection<'a>,
    scale: &Scale,
    delta: Option<(u128, u128)>,
    requested_atlas: native_synthesis::AtlasRequest,
) -> Result<LeafSettlement<'a>> {
    let family_units: BigUint = options.families.values().map(|f| &f.allowance).sum();
    let step_units: BigUint = options.phases.values().map(|p| &p.allowance).sum();
    let (pool, dn, dd) = run_pool(scale, delta);
    let claimed = &run.cuts + &family_units + &step_units;
    if claimed >= pool {
        return Err("hybrid synthesis pool exhausted");
    }
    let mut b3_indices = Vec::new();
    let mut sites = 0u64;
    for (idx, entry) in run.attribution.iter().enumerate() {
        let slot = entry["slot"].as_str().ok_or("slot")?;
        let site = site_of_slot(slot)?;
        let rots = int(&entry["calls"])? * int(&entry["per_call_rotations"])?;
        if rots == 0 {
            continue;
        }
        let src = &entry["source"];
        if src.get("catalytic_step").is_some() || !is_product(slot, src) {
            continue;
        }
        let overridden = if let Some(&m) = options.methods.get(site) {
            site.starts_with("step") || m != "ross_selinger"
        } else {
            false
        };
        if !overridden {
            b3_indices.push(idx);
            sites = sites.checked_add(rots).ok_or("hybrid count overflow")?;
        }
    }
    if sites == 0 {
        return Err("hybrid B3 has no active product site");
    }
    let rs_rotations = run.cost.rot.checked_sub(sites).ok_or("hybrid count overflow")?;
    let rule = forshor_schema::budget::BudgetRule::ACTIVE;
    let left = &pool - &claimed;
    let atlas = match native_synthesis::select_atlas_in(sites, &left, &scale.unit, &rule, requested_atlas) {
        Ok(a) => a,
        Err(refusal) => {
            let text = refusal.refusal_text();
            LAST_B3.with(|c| *c.borrow_mut() = Some(text));
            return Err("kick_b3_atlas");
        }
    };
    let allowance = native_synthesis::b3_charge(&scale.unit, sites, atlas, &rule);
    let avail = &left - &allowance;
    let b_res = run.catalyst;
    let global = options.global.unwrap_or("ross_selinger");
    let (prep, prep_t, prep_precision) = if b_res > 0 {
        let prep = (&pool / 10u32).min(&avail / 2u32);
        let (t, p) = prep_charge(b_res, &prep, &scale.unit, global)?;
        (prep, t, p)
    } else {
        (BigUint::zero(), 0.0, Value::Null)
    };
    let synth_units = &avail - &prep;
    if rs_rotations > 0 && synth_units.is_zero() {
        return Err("hybrid synthesis pool exhausted");
    }
    let phase_t = native_synthesis::b3_phase_t(sites, atlas).map_err(|_| "hybrid count overflow")?;
    run.cost.base = run.cost.base.checked_add(phase_t).ok_or("hybrid count overflow")?;
    run.cost.rot = rs_rotations;

    let (eps_down, nearest, direct_opt) = if rs_rotations > 0 {
        let d = &scale.unit * rs_rotations;
        (Some(binary64(&synth_units, &d, false)?), binary64(&synth_units, &d, true)?, direct_rate(&synth_units, &d))
    } else {
        (None, 0.0, None)
    };
    let mut counts: BTreeMap<&'a str, u64> = BTreeMap::new();
    let mut rot_t = 0.0f64;
    for (idx, entry) in run.attribution.iter_mut().enumerate() {
        let slot = entry["slot"].as_str().ok_or("slot")?;
        let site = site_of_slot(slot)?;
        let rots = int(&entry["calls"])? * int(&entry["per_call_rotations"])?;
        entry["role"] = json!(site);
        entry["rotations"] = json!(rots);
        if b3_indices.contains(&idx) {
            // The probe beside the product register while its site runs.
            let ws = int(&entry["workspace"])? + 1;
            entry["workspace"] = json!(ws);
            run.peak = run.peak.max(ws);
            entry["owner"] = json!("B3");
            entry["method"] = json!("adaptive-b3");
            entry["b3_sites"] = json!(rots);
            continue;
        }
        if rots == 0 {
            continue;
        }
        let (m, owner) = if let Some(&site_m) = options.methods.get(site) {
            (site_m, if site.starts_with("step") { "step" } else { "site" })
        } else if let Some(g) = options.global {
            (g, "global")
        } else {
            ("ross_selinger", "reference")
        };
        let (rate, input) = price_rate(m, eps_down.ok_or("hybrid tolerance")?, nearest, direct_opt)?;
        *counts.entry(m).or_default() += rots;
        rot_t += rots as f64 * rate;
        entry["owner"] = json!(owner);
        entry["method"] = json!(m);
        entry["rate"] = json!(rate);
        entry["model_input"] = json!(input);
    }
    if counts.values().sum::<u64>() != rs_rotations {
        return Err("unattributed rotations");
    }
    let total_t = run.cost.base as f64 + rot_t + prep_t;
    if !total_t.is_finite() || total_t <= 0.0 {
        return Err("hybrid price outside range");
    }
    let mixed = counts.contains_key("mixed_fallback") || global == "mixed_fallback";
    let channel = mixed || counts.contains_key("fallback") || global == "fallback";
    let direct = counts.contains_key("direct") || global == "direct";
    let (synthesis, single_rate) = if counts.len() == 1 {
        let (&m, _) = counts.iter().next().ok_or("hybrid counts")?;
        (m, Some(price_rate(m, eps_down.ok_or("hybrid tolerance")?, nearest, direct_opt)?.0))
    } else if counts.is_empty() {
        ("adaptive-b3", None)
    } else {
        ("per_site", None)
    };
    let budget = json!({
        "delta": delta_label(dn, dd),
        "reserved": format!("{dn}/{}", dd * 2),
        "pool": format!("{dn}/{}", dd * 2),
        "direct_file_sha256": synth_data::TABLE,
        "denominator": scale.unit.to_string(),
        "cut_units": run.cuts.to_string(),
        "family_units": family_units.to_string(),
        "phase_units": (&step_units + &allowance).to_string(),
        "catalytic_step_units": step_units.to_string(),
        "b3_allowance": format!("{allowance}/{}", scale.unit),
        "b3_error_unit": "half_diamond",
        "prep_units": prep.to_string(),
        "synthesis_units": synth_units.to_string(),
        "per_use_down": eps_down,
        "prep_precision": prep_precision
    });
    let detail = json!({
        "method": "adaptive-b3",
        "atlas": native_synthesis::atlas_descriptor_json(atlas),
        "sites": sites,
        "per_site_expected_T": native_synthesis::b3_per_site_t(atlas),
        "phase_T": phase_t,
        "probe_qubits": 1,
        "site_allowance": native_synthesis::b3_site_allowance(atlas),
        "error_unit": "half_diamond",
        "resident": b_res,
        "t_kind": "expected_adaptive"
    });
    Ok(LeafSettlement {
        total_t,
        prep_t,
        resident: b_res,
        counts,
        eps_down,
        rs_input: eps_down.unwrap_or(0.0),
        single_rate,
        synthesis,
        channel,
        mixed,
        direct,
        budget,
        detail,
    })
}

/// Settle `submitted_primitive = catalytic-b2` on a grow HRS-PP-hybrid run.
///
/// The gradient's preparation and B2's rounding share are sized from the run's own pool
/// (`delta`; `None`: 1e-2), not from 1e-2's and rescaled.
pub(crate) fn settle_b2<'a>(
    run: &mut Run,
    options: &'a Selection<'a>,
    scale: &Scale,
    delta: Option<(u128, u128)>,
) -> Result<LeafSettlement<'a>> {
    let family_units: BigUint = options.families.values().map(|f| &f.allowance).sum();
    let step_units: BigUint = options.phases.values().map(|p| &p.allowance).sum();
    let (pool, dn, dd) = run_pool(scale, delta);
    let claimed = &run.cuts + &family_units + &step_units;
    if claimed >= pool {
        return Err("hybrid synthesis pool exhausted");
    }

    // Identify B2-bearing slots (every non-catalytic-step product/QFT/arithmeticCT slot
    // not explicitly overridden by a synthesis method).
    let mut b2_indices = Vec::new();
    let mut b2_sites = 0u64;
    for (idx, entry) in run.attribution.iter().enumerate() {
        let slot = entry["slot"].as_str().ok_or("slot")?;
        let site = site_of_slot(slot)?;
        let rots = int(&entry["calls"])? * int(&entry["per_call_rotations"])?;
        if rots == 0 {
            continue;
        }
        let src = &entry["source"];
        if src.get("catalytic_step").is_some() || !is_product(slot, src) {
            continue;
        }
        let overridden = if let Some(&m) = options.methods.get(site) {
            site.starts_with("step") || m != "ross_selinger"
        } else {
            false
        };
        if !overridden {
            b2_indices.push(idx);
            b2_sites = b2_sites.checked_add(rots).ok_or("hybrid count overflow")?;
        }
    }
    if b2_sites == 0 {
        return Err("hybrid B2 has no active product site");
    }
    let rs_rotations = run
        .cost
        .rot
        .checked_sub(b2_sites)
        .ok_or("hybrid count overflow")?;

    let avail = &pool - &claimed;
    let prep = (&pool / 10u32).min(&avail / 2u32);
    let after_prep = &avail - &prep;
    let b2_share = if rs_rotations > 0 {
        &after_prep / 2u32
    } else {
        after_prep.clone()
    };
    let synth_units = &after_prep - &b2_share;
    if rs_rotations > 0 && synth_units.is_zero() {
        return Err("hybrid synthesis pool exhausted");
    }

    let pi_up =
        (&scale.unit / BigUint::from(10u32).pow(29)) * 314159265358979323846264338328u128;
    let need = &pi_up * b2_sites;
    let b2 = (4u64..=256)
        .find(|b| need <= (&b2_share << (*b as usize)))
        .ok_or("hybrid synthesis pool exhausted")?;
    let (b2_phase_t_128, carries) = b2u_kick::b2u_kick(b2_sites, b2 as u32, true);
    let per_site_t = b2u_kick::b2r_site_t(b2 as u32);
    let b2_phase_t = u64::try_from(b2_phase_t_128).map_err(|_| "hybrid count overflow")?;
    run.cost.base = run
        .cost
        .base
        .checked_add(b2_phase_t)
        .ok_or("hybrid count overflow")?;
    run.cost.rot = rs_rotations;

    let b_other = run.catalyst;
    let b_res = b_other.max(b2 as usize);
    let resident = if b_other == 0 {
        carries as usize
    } else {
        b_res
    };
    let global = options.global.unwrap_or("ross_selinger");
    let (prep_t, prep_precision) = prep_charge(b_res, &prep, &scale.unit, global)?;

    let (eps_down, nearest, direct_opt) = if rs_rotations > 0 {
        let den = &scale.unit * rs_rotations;
        (
            Some(binary64(&synth_units, &den, false)?),
            binary64(&synth_units, &den, true)?,
            direct_rate(&synth_units, &den),
        )
    } else {
        (None, 0.0, None)
    };

    let mut counts: BTreeMap<&'a str, u64> = BTreeMap::new();
    let mut rot_t = 0.0f64;
    for (idx, entry) in run.attribution.iter_mut().enumerate() {
        let slot = entry["slot"].as_str().ok_or("slot")?;
        let site = site_of_slot(slot)?;
        let rots = int(&entry["calls"])? * int(&entry["per_call_rotations"])?;
        entry["role"] = json!(site);
        entry["rotations"] = json!(rots);
        if b2_indices.contains(&idx) {
            let ws = int(&entry["workspace"])? + carries;
            entry["workspace"] = json!(ws);
            run.peak = run.peak.max(ws);
            entry["owner"] = json!("B2");
            entry["method"] = json!("catalytic-b2");
            entry["b2_sites"] = json!(rots);
            entry["b2_phase_T"] = json!(rots * per_site_t);
            continue;
        }
        if rots == 0 {
            continue;
        }
        let (m, owner) = if let Some(&site_m) = options.methods.get(site) {
            (
                site_m,
                if site.starts_with("step") {
                    "step"
                } else {
                    "site"
                },
            )
        } else if let Some(g) = options.global {
            (g, "global")
        } else {
            ("ross_selinger", "reference")
        };
        let (rate, input) = price_rate(m, eps_down.unwrap(), nearest, direct_opt)?;
        *counts.entry(m).or_default() += rots;
        rot_t += rots as f64 * rate;
        entry["owner"] = json!(owner);
        entry["method"] = json!(m);
        entry["rate"] = json!(rate);
        entry["model_input"] = json!(input);
    }
    if counts.values().sum::<u64>() != rs_rotations {
        return Err("unattributed rotations");
    }

    let total_t = run.cost.base as f64 + rot_t + prep_t;
    if !total_t.is_finite() || total_t <= 0.0 {
        return Err("hybrid price outside range");
    }
    let mixed = counts.contains_key("mixed_fallback") || global == "mixed_fallback";
    let channel = mixed || counts.contains_key("fallback") || global == "fallback";
    let direct = counts.contains_key("direct") || global == "direct";
    let (synthesis, single_rate) = if counts.len() == 1 {
        let (&m, _) = counts.iter().next().unwrap();
        (m, Some(price_rate(m, eps_down.unwrap(), nearest, direct_opt)?.0))
    } else if counts.is_empty() {
        ("catalytic-b2", None)
    } else {
        ("per_site", None)
    };
    let phase_units = &step_units + &b2_share;
    let budget = json!({
        "delta": delta_label(dn, dd),
        "reserved": format!("{dn}/{}", dd * 2),
        "pool": format!("{dn}/{}", dd * 2),
        "direct_file_sha256": synth_data::TABLE,
        "denominator": scale.unit.to_string(),
        "cut_units": run.cuts.to_string(),
        "family_units": family_units.to_string(),
        "phase_units": phase_units.to_string(),
        "catalytic_step_units": step_units.to_string(),
        "b2_share_units": b2_share.to_string(),
        "prep_units": prep.to_string(),
        "synthesis_units": synth_units.to_string(),
        "per_use_down": eps_down,
        "prep_precision": prep_precision
    });
    let detail = json!({
        "method": "catalytic-b2",
        "b2": b2,
        "b_resolution": b_res,
        "resident": resident,
        "carries": carries,
        "sites": b2_sites,
        "per_site_T": per_site_t,
        "phase_T": b2_phase_t
    });
    Ok(LeafSettlement {
        total_t,
        prep_t,
        resident,
        counts,
        eps_down,
        rs_input: eps_down.unwrap_or(0.0),
        single_rate,
        synthesis,
        channel,
        mixed,
        direct,
        budget,
        detail,
    })
}

type Shapes = BTreeMap<(u64, u64), u64>;

struct ShapeWalker {
    d: Dims,
    tables: Vec<table::Table>,
    root: Route,
    cache: HashMap<(u64, u64), Shapes>,
    widths: HashMap<(usize, u64, u64), (u64, Vec<u64>)>,
    fits_load: bool,
    fits_unload: bool,
    fits_sub: bool,
}

impl ShapeWalker {
    fn new(request: &Value, d: &Dims) -> Result<Self> {
        let bands: Vec<table::Band> =
            serde_json::from_value(request["bands"].clone()).map_err(|_| "cma bands")?;
        let tables = table::compile(bands).map_err(|_| "cma bands")?;
        let root = if let Some(tree) = request.get("tree") {
            let words: Vec<usize> = serde_json::from_value(tree.clone()).map_err(|_| "cma tree")?;
            let mut rest = words.as_slice();
            let r = Route::parse(&mut rest, &tables, 0).map_err(|_| "cma tree")?;
            if !rest.is_empty() {
                return Err("cma tree");
            }
            r
        } else {
            Route::Bands
        };
        let mut engine = Engine::for_request(request).map_err(|_| "cma census")?;
        let data = engine
            .qft(&tables, &root, d.data + 1)
            .map_err(|_| "cma census")?;
        let wide = engine
            .qft(&tables, &root, d.data + 2)
            .map_err(|_| "cma census")?;
        let work = engine
            .qft(&tables, &root, d.work)
            .map_err(|_| "cma census")?;
        let square = engine
            .product(&tables, &root, d.side, d.side)
            .map_err(|_| "cma census")?;
        let load = engine
            .product(&tables, &root, d.data + 1, d.side)
            .map_err(|_| "cma census")?;
        let unload = engine
            .product(&tables, &root, d.data + 2, d.side)
            .map_err(|_| "cma census")?;
        let sub = engine
            .product(&tables, &root, d.side, d.data + 2)
            .map_err(|_| "cma census")?;
        let site3 = engine
            .product(&tables, &root, 2, d.data + 2)
            .map_err(|_| "cma census")?;
        let mut x_cap = 0u64;
        let mut z_cap = 0u64;
        for s in [data, wide, work] {
            x_cap = x_cap.max(s.rx - 1);
            z_cap = z_cap.max(s.rz - 1);
        }
        for s in [load, unload, sub, site3] {
            x_cap = x_cap.max(s.rx);
            z_cap = z_cap.max(s.rz);
        }
        let check_fit = |x: u64, z: u64| {
            let (dx, dz) = (d.side - x, d.side - z);
            dx <= x_cap && square.rx <= x_cap - dx && dz <= z_cap && square.rz <= z_cap - dz
        };
        Ok(Self {
            d: *d,
            tables,
            root,
            cache: HashMap::new(),
            widths: HashMap::new(),
            fits_load: check_fit(d.data + 1, d.side),
            fits_unload: check_fit(d.data + 2, d.side),
            fits_sub: check_fit(d.side, d.data + 2),
        })
    }

    fn product(&mut self, x: u64, z: u64) -> Result<Shapes> {
        let root = std::mem::replace(&mut self.root, Route::Leaf);
        let res = self.visit(&root, x, z, 0);
        self.root = root;
        res
    }

    fn visit(&mut self, route: &Route, x: u64, z: u64, depth: usize) -> Result<Shapes> {
        if depth > 64 {
            return Err("cma depth");
        }
        let n = x.max(z);
        let (index, children) = match route {
            Route::Leaf => return Ok(BTreeMap::from([((x, z), 1)])),
            Route::Bands => {
                if let Some(hit) = self.cache.get(&(x, z)) {
                    return Ok(hit.clone());
                }
                let Some(i) = self.tables.iter().position(|t| t.threshold <= n) else {
                    return Ok(BTreeMap::from([((x, z), 1)]));
                };
                (i, None)
            }
            Route::Node(i, ch) => (*i, Some(ch)),
        };
        let (w, narrow) = self
            .widths
            .entry((index, x, z))
            .or_insert_with(|| self.tables[index].widths(x, z))
            .clone();
        if w >= n {
            return Ok(BTreeMap::from([((x, z), 1)]));
        }
        let mut out = Shapes::new();
        if let Some(ch) = children {
            for (child, side) in ch.iter().zip(narrow) {
                for (shape, mult) in self.visit(child, side, side, depth + 1)? {
                    *out.entry(shape).or_default() += mult;
                }
            }
        } else {
            let k = self.tables[index].k;
            let count = 2 * k - 1;
            for (shape, mult) in self.visit(route, w, w, depth + 1)? {
                *out.entry(shape).or_default() += mult * count;
            }
            self.cache.insert((x, z), out.clone());
        }
        Ok(out)
    }

    fn qft(&mut self, width: u64, cutoff: u64) -> Result<Shapes> {
        let mut todo = BTreeMap::from([(width, 1u64)]);
        let mut out = Shapes::new();
        while let Some((n, mult)) = todo.pop_last() {
            if n < 2 {
                continue;
            }
            let (l, r) = (n / 2, n - n / 2);
            *todo.entry(l).or_default() += mult;
            *todo.entry(r).or_default() += mult;
            for (shape, c) in self.product(l.min(cutoff) + 1, r.min(cutoff) + 1)? {
                *out.entry(shape).or_default() += c * mult;
            }
        }
        Ok(out)
    }

    fn slot_shapes(&mut self, slot: &str, source: &Value) -> Result<(Shapes, bool)> {
        if let Some(t) = source.get("arithmeticCT").and_then(Value::as_u64) {
            let width = match slot {
                "cmpWide" => self.d.data + 2,
                "qft2" | "cmpCarry" | "cmpAccum" => self.d.data + 1,
                "exponent" => self.d.x,
                _ => self.d.work,
            };
            return Ok((self.qft(width, t)?, false));
        }
        if let Some(w) = source.get("qft").and_then(Value::as_u64) {
            return Ok((self.qft(w, w)?, false));
        }
        if source == "scaled_qft" {
            return Ok((self.qft(self.d.work, self.d.work)?, false));
        }
        match slot {
            "load" => {
                let (x, z) = if self.fits_load {
                    (self.d.side, self.d.side)
                } else {
                    (self.d.data + 1, self.d.side)
                };
                Ok((self.product(x, z)?, true))
            }
            "unload" => {
                let (x, z) = if self.fits_unload {
                    (self.d.side, self.d.side)
                } else {
                    (self.d.data + 2, self.d.side)
                };
                Ok((self.product(x, z)?, true))
            }
            "subtract" | "site4Low" => {
                let (x, z) = if self.fits_sub {
                    (self.d.side, self.d.side)
                } else {
                    (self.d.side, self.d.data + 2)
                };
                Ok((self.product(x, z)?, false))
            }
            "site3" => Ok((self.product(2, self.d.data + 2)?, false)),
            _ => Err("unknown CMA slot"),
        }
    }
}

fn cma_rows(w: u64, g: u64) -> u64 {
    hrs_signed_leaf::cma_rows(w as u32, g as u32)
}

pub(crate) fn signed_leaf_items(request: &Value, attribution: &[Value]) -> Result<Vec<Value>> {
    let mut walker = ShapeWalker::new(request)?;
    let mut total_shapes: Shapes = BTreeMap::new();
    for charge in attribution {
        if charge.get("signed_shell").is_none() {
            continue;
        }
        let slot = charge["slot"].as_str().ok_or("slot")?;
        let calls = int(&charge["calls"])?;
        let source = &charge["source"];
        let (shapes, _) = walker.slot_shapes(slot, source)?;
        for (shape, cnt) in shapes {
            *total_shapes.entry(shape).or_default() += cnt * calls;
        }
    }
    Ok(total_shapes
        .into_iter()
        .map(|((lx, lz), count)| {
            let shell_t = 16 * lx * lz;
            let saving_t = 16 * (lx + lz) - 8 * lx.max(lz) - 16;
            let pk = tariffs::leaf_need(lx as u32, lz as u32, true);
            let plain_pk = tariffs::leaf_need(lx as u32, lz as u32, false);
            json!({
                "shape": [lx, lz],
                "form": "signed_product",
                "count": count,
                "t_exact": format!("{shell_t}/1"),
                "board_t": shell_t + saving_t,
                "peak": pk,
                "charge": pk.saturating_sub(plain_pk),
            })
        })
        .collect())
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct CmaPlan {
    ands: u64,
    width: u64,
    guards: Vec<u64>,
    units: BigUint,
}

fn pareto(mut plans: Vec<CmaPlan>) -> Vec<CmaPlan> {
    plans.sort_unstable_by(|a, b| a.units.cmp(&b.units).then_with(|| a.cmp(b)));
    let mut front: Vec<CmaPlan> = Vec::new();
    for plan in plans {
        if front.last().is_none_or(|old| plan < *old) {
            front.push(plan);
        }
    }
    front
}

fn choose_cma(
    shapes: &Shapes,
    calls: u64,
    per_shape: bool,
    share: &BigUint,
    unit: &BigUint,
) -> Result<CmaPlan> {
    // Group by n = lx + lz.
    let mut by_n = BTreeMap::<u64, u64>::new();
    for (&(lx, lz), &m) in shapes {
        *by_n.entry(lx + lz).or_default() += m * calls;
    }
    let (&n_max, _) = by_n.last_key_value().ok_or("no_catalytic_shape")?;
    let shift = n_max + 66;
    let mut groups: Vec<(u64, u64, BigUint)> = Vec::new();
    if per_shape {
        for (&n, &cnt) in &by_n {
            groups.push((n, cnt, BigUint::from(cnt) << ((shift + n - 2) as usize)));
        }
    } else {
        let weighted: BigUint = by_n
            .iter()
            .map(|(&n, &cnt)| BigUint::from(cnt) << ((shift + n - 2) as usize))
            .sum();
        groups.push((n_max, by_n.values().sum(), weighted));
    }
    let pi_twice =
        (unit / BigUint::from(10u32).pow(29)) * 628318530717958647692528676656u128;
    let total_cnt: u64 = groups
        .iter()
        .fold(0u64, |acc, (_, cnt, _)| acc.saturating_add(*cnt));
    let mut best: Option<CmaPlan> = None;
    let mut effort = 0usize;
    for width in 4..=256u64 {
        if best
            .as_ref()
            .is_some_and(|old| total_cnt.saturating_mul(tariffs::cma_rows(width, 0)) >= old.ands)
        {
            break;
        }
        let cap = (share << ((shift + width) as usize)) / &pi_twice;
        // Pre-filter per-shape non-dominated g options (ands non-decreasing => keep strictly falling units).
        let mut opts: Vec<Vec<(u64, BigUint, u64)>> = Vec::with_capacity(groups.len());
        let mut feasible = true;
        for (n, cnt, weighted) in &groups {
            let mut shape_opts = Vec::new();
            let mut min_u: Option<BigUint> = None;
            for g in n.saturating_sub(2 + width)..=*n + 64 {
                let units = (weighted >> (g as usize))
                    + (BigUint::from(g.div_ceil(2) * *cnt) << (shift as usize));
                if units > cap {
                    continue;
                }
                if min_u.as_ref().is_some_and(|m| units >= *m) {
                    continue;
                }
                let ands = tariffs::cma_rows(width, g)
                    .checked_mul(*cnt)
                    .ok_or("hybrid count overflow")?;
                min_u = Some(units.clone());
                shape_opts.push((ands, units, g));
            }
            if shape_opts.is_empty() {
                feasible = false;
                break;
            }
            opts.push(shape_opts);
        }
        if !feasible {
            continue;
        }
        // Suffix lower bounds on remaining units and ANDs for exact branch pruning.
        let m = opts.len();
        let mut suf_min_u = vec![BigUint::zero(); m + 1];
        let mut suf_min_a = vec![0u64; m + 1];
        for i in (0..m).rev() {
            suf_min_u[i] = &suf_min_u[i + 1] + &opts[i].last().unwrap().1;
            suf_min_a[i] = suf_min_a[i + 1].saturating_add(opts[i][0].0);
        }
        if suf_min_u[0] > cap {
            continue;
        }
        if best.as_ref().is_some_and(|old| suf_min_a[0] >= old.ands) {
            continue;
        }
        // Fast path: if every shape's minimum-ANDs choice fits inside cap, it is optimal for this W.
        let first_u: BigUint = opts.iter().map(|o| &o[0].1).sum();
        if first_u <= cap {
            let plan = CmaPlan {
                ands: suf_min_a[0],
                width,
                guards: opts.iter().map(|o| o[0].2).collect(),
                units: first_u,
            };
            if best.as_ref().is_none_or(|old| plan < *old) {
                best = Some(plan);
            }
            continue;
        }

        let best_cap_ands = best.as_ref().map_or(u64::MAX, |old| old.ands);
        let mut front = vec![CmaPlan {
            ands: 0,
            width,
            guards: Vec::new(),
            units: BigUint::zero(),
        }];
        for (i, shape_opts) in opts.iter().enumerate() {
            let mut next = Vec::new();
            let rem_u = &suf_min_u[i + 1];
            let rem_a = suf_min_a[i + 1];
            for (ands, units, g) in shape_opts {
                for prev in &front {
                    let cand_a = prev.ands + *ands;
                    if cand_a.saturating_add(rem_a) >= best_cap_ands {
                        continue;
                    }
                    let total = &prev.units + units;
                    if &total + rem_u > cap {
                        continue;
                    }
                    effort += 1;
                    if effort > 5_000_000 || next.len() + front.len() > 200_000 {
                        return Err("phase_grid_limit");
                    }
                    let mut guards = prev.guards.clone();
                    guards.push(*g);
                    next.push(CmaPlan {
                        ands: cand_a,
                        width,
                        guards,
                        units: total,
                    });
                }
            }
            front = pareto(next);
            if front.is_empty() {
                break;
            }
        }
        if let Some(plan) = front.pop() {
            if best.as_ref().is_none_or(|old| plan < *old) {
                best = Some(plan);
            }
        }
    }
    let plan = best.ok_or("phase_grid_unavailable")?;
    if plan.width == 64
        || groups
            .iter()
            .zip(&plan.guards)
            .any(|((n, _, _), g)| *g == n + 64)
    {
        return Err("phase_grid_boundary");
    }
    Ok(plan)
}

/// Settle `submitted_phase_leaf = cma` on a grow HRS-PP-hybrid run.
///
/// The leaf's preparation and the rest of the pool are sized from the run's own pool
/// (`delta`; `None`: 1e-2), not from 1e-2's and rescaled.
pub(crate) fn settle_cma<'a>(
    request: &Value,
    geo: &forshor_schema::geometry::OrderFindingGeometry,
    run: &mut Run,
    options: &'a Selection<'a>,
    cma: &CmaSpec<'a>,
    scale: &Scale,
    delta: Option<(u128, u128)>,
) -> Result<LeafSettlement<'a>> {
    let family_units: BigUint = options.families.values().map(|f| &f.allowance).sum();
    let step_units: BigUint = options.phases.values().map(|p| &p.allowance).sum();
    let (pool, dn, dd) = run_pool(scale, delta);
    let claimed = &run.cuts + &family_units + &step_units + &cma.allowance;
    if claimed >= pool {
        return Err("hybrid synthesis pool exhausted");
    }

    let mut walker = ShapeWalker::new(request, &Dims::new(geo))?;
    struct GroupInfo {
        idx: usize,
        slot: &'static str,
        calls: u64,
        controlled: bool,
        cat: Shapes,
        wide_rot: u64,
        occ: u64,
    }
    let mut groups: Vec<GroupInfo> = Vec::new();
    let mut wide_only_indices = Vec::new();

    for (idx, entry) in run.attribution.iter().enumerate() {
        let slot = entry["slot"].as_str().ok_or("slot")?;
        let site = site_of_slot(slot)?;
        let calls = int(&entry["calls"])?;
        let per_rot = int(&entry["per_call_rotations"])?;
        let rots = calls * per_rot;
        if rots == 0 {
            continue;
        }
        let src = &entry["source"];
        if src.get("catalytic_step").is_some()
            || !is_product(slot, src)
            || options.methods.contains_key(site)
        {
            continue;
        }
        let (shapes, controlled) = walker.slot_shapes(slot, src)?;
        let shape_rots: u64 = shapes.iter().map(|(&(lx, lz), &m)| (lx + lz) * m).sum();
        if shape_rots != per_rot {
            return Err("cma leaf shape census mismatch");
        }
        let (cat, wide): (Shapes, Shapes) = shapes
            .into_iter()
            .partition(|&((lx, lz), _)| lx + lz <= cma.cutoff.unwrap_or(u64::MAX));
        let wide_rot: u64 = wide
            .iter()
            .map(|(&(lx, lz), &m)| (lx + lz) * m * calls)
            .sum();
        let occ: u64 = cat.values().map(|&m| m * calls).sum();
        if occ == 0 {
            wide_only_indices.push(idx);
        } else {
            groups.push(GroupInfo {
                idx,
                slot: match slot {
                    "load" => "load",
                    "subtract" => "subtract",
                    "site3" => "site3",
                    "site4Low" => "site4Low",
                    "unload" => "unload",
                    "qft1" => "qft1",
                    "qft2" => "qft2",
                    "qft5" => "qft5",
                    "cmpWide" => "cmpWide",
                    "cmpCarry" => "cmpCarry",
                    "cmpAccum" => "cmpAccum",
                    "cmpLow" => "cmpLow",
                    "cmpLowM" => "cmpLowM",
                    "exponent" => "exponent",
                    _ => return Err("unknown hybrid slot"),
                },
                calls,
                controlled,
                cat,
                wide_rot,
                occ,
            });
        }
    }

    if groups.is_empty() {
        return Err("no_catalytic_shape");
    }
    let total_occ: u64 = groups.iter().map(|g| g.occ).sum();
    let mut cma_group_records = Vec::with_capacity(groups.len());
    let mut cma_wide_indices = wide_only_indices;
    let mut total_shell_saving = 0u64;
    let mut total_row_t = 0u64;
    let mut total_removed = 0u64;

    for g in &groups {
        let share = (&cma.allowance * g.occ) / total_occ;
        if share.is_zero() {
            return Err("phase_grid_unavailable");
        }
        let plan = choose_cma(
            &g.cat,
            g.calls,
            cma.cutoff.is_some(),
            &share,
            &scale.unit,
        )?;
        let shell_saving: u64 = g
            .cat
            .iter()
            .map(|(&(lx, lz), &m)| {
                let (_, _, sav) = hrs_signed_leaf::hrs_signed_leaf_rect(lx as u32, lz as u32);
                sav * m * g.calls
            })
            .sum();
        let row_t = plan.ands.checked_mul(4).ok_or("hybrid count overflow")?;
        let removed: u64 = g
            .cat
            .iter()
            .map(|(&(lx, lz), &m)| (lx + lz) * m * g.calls)
            .sum();
        let leaf_q = g
            .cat
            .keys()
            .map(|&(lx, lz)| {
                hrs_signed_leaf::cma_leaf_qubits(lx as u32, lz as u32, plan.width as u32, g.controlled)
            })
            .max()
            .unwrap_or(0);

        run.cost.base = run
            .cost
            .base
            .checked_sub(shell_saving)
            .and_then(|v| v.checked_add(row_t))
            .ok_or("hybrid count overflow")?;
        run.cost.rot = run
            .cost
            .rot
            .checked_sub(removed)
            .ok_or("hybrid count overflow")?;
        run.catalyst = run.catalyst.max(plan.width as usize);

        let entry = &mut run.attribution[g.idx];
        let old_base = int(&entry["per_call_base"])? * g.calls;
        let new_base = old_base
            .checked_sub(shell_saving)
            .and_then(|v| v.checked_add(row_t))
            .ok_or("hybrid count overflow")?;
        let new_ws = int(&entry["workspace"])? + leaf_q;
        run.peak = run.peak.max(new_ws);
        entry["total_base"] = json!(new_base);
        entry["per_call_base"] = json!(new_base / g.calls);
        entry["per_call_rotations"] = json!(g.wide_rot / g.calls);
        entry["workspace"] = json!(new_ws);
        entry["cma"] = json!({
            "W": plan.width,
            "guards": plan.guards,
            "ands": plan.ands,
            "shell_saving_T": shell_saving,
            "rotations_removed": removed,
            "wide_rotations": g.wide_rot,
            "leaf_qubits": leaf_q
        });
        if g.wide_rot > 0 {
            cma_wide_indices.push(g.idx);
        }
        total_shell_saving += shell_saving;
        total_row_t += row_t;
        total_removed += removed;
        cma_group_records.push(json!({
            "slot": g.slot,
            "W": plan.width,
            "guards": plan.guards,
            "ands": plan.ands,
            "shell_saving_T": shell_saving,
            "rotations_removed": removed,
            "wide_rotations": g.wide_rot,
            "leaf_qubits": leaf_q
        }));
    }

    let avail = &pool - &claimed;
    let prep = (&pool / 10u32).min(&avail / 2u32);
    let synth_units = &avail - &prep;
    let kept = run.cost.rot;
    if kept > 0 && synth_units.is_zero() {
        return Err("hybrid synthesis pool exhausted");
    }

    let global = options.global.unwrap_or("ross_selinger");
    let (prep_t, prep_precision) = prep_charge(run.catalyst, &prep, &scale.unit, global)?;
    let (eps_down, nearest, direct_opt) = if kept > 0 {
        let den = &scale.unit * kept;
        (
            Some(binary64(&synth_units, &den, false)?),
            binary64(&synth_units, &den, true)?,
            direct_rate(&synth_units, &den),
        )
    } else {
        (None, 0.0, None)
    };

    let mut counts: BTreeMap<&'a str, u64> = BTreeMap::new();
    let mut rot_t = 0.0f64;
    for (idx, entry) in run.attribution.iter_mut().enumerate() {
        let slot = entry["slot"].as_str().ok_or("slot")?;
        let site = site_of_slot(slot)?;
        let rots = int(&entry["calls"])? * int(&entry["per_call_rotations"])?;
        entry["role"] = json!(site);
        entry["rotations"] = json!(rots);
        if rots == 0 {
            continue;
        }
        let (m, owner) = if cma_wide_indices.contains(&idx) {
            (cma.rest, "leaf_wide")
        } else if let Some(&site_m) = options.methods.get(site) {
            (
                site_m,
                if site.starts_with("step") {
                    "step"
                } else {
                    "site"
                },
            )
        } else if let Some(g) = options.global {
            (g, "global")
        } else {
            ("ross_selinger", "reference")
        };
        let (rate, input) = price_rate(m, eps_down.unwrap(), nearest, direct_opt)?;
        *counts.entry(m).or_default() += rots;
        rot_t += rots as f64 * rate;
        entry["owner"] = json!(owner);
        entry["method"] = json!(m);
        entry["rate"] = json!(rate);
        entry["model_input"] = json!(input);
    }
    if counts.values().sum::<u64>() != kept {
        return Err("unattributed rotations");
    }

    let total_t = run.cost.base as f64 + rot_t + prep_t;
    if !total_t.is_finite() || total_t <= 0.0 {
        return Err("hybrid price outside range");
    }
    let mixed = counts.contains_key("mixed_fallback")
        || global == "mixed_fallback"
        || (cma.cutoff.is_some() && cma.rest == "mixed_fallback");
    let channel = mixed
        || counts.contains_key("fallback")
        || global == "fallback";
    let direct = counts.contains_key("direct")
        || global == "direct"
        || (cma.cutoff.is_some() && cma.rest == "direct");
    let (synthesis, single_rate) = if counts.len() == 1 {
        let (&m, _) = counts.iter().next().unwrap();
        (m, Some(price_rate(m, eps_down.unwrap(), nearest, direct_opt)?.0))
    } else if counts.is_empty() {
        ("cma", None)
    } else {
        ("per_site", None)
    };
    let phase_units = &step_units + &cma.allowance;
    let budget = json!({
        "delta": delta_label(dn, dd),
        "reserved": format!("{dn}/{}", dd * 2),
        "pool": format!("{dn}/{}", dd * 2),
        "direct_file_sha256": synth_data::TABLE,
        "denominator": scale.unit.to_string(),
        "cut_units": run.cuts.to_string(),
        "family_units": family_units.to_string(),
        "phase_units": phase_units.to_string(),
        "catalytic_step_units": step_units.to_string(),
        "cma_units": cma.allowance.to_string(),
        "prep_units": prep.to_string(),
        "synthesis_units": synth_units.to_string(),
        "per_use_down": eps_down,
        "prep_precision": prep_precision
    });
    let detail = json!({
        "method": "cma",
        "max_error": cma.max_error,
        "max_leaf_bits": cma.cutoff,
        "rest": cma.rest,
        "gradient": run.catalyst,
        "shell_saving_T": total_shell_saving,
        "row_T": total_row_t,
        "rotations_removed": total_removed,
        "groups": cma_group_records
    });
    Ok(LeafSettlement {
        total_t,
        prep_t,
        resident: run.catalyst,
        counts,
        eps_down,
        rs_input: eps_down.unwrap_or(0.0),
        single_rate,
        synthesis,
        channel,
        mixed,
        direct,
        budget,
        detail,
    })
}
