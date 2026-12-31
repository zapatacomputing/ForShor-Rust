use super::*;
use std::collections::{BTreeMap, BTreeSet};

const STEPS: [&str; 4] = ["step1", "step2", "step4", "step5"];
const FAMILIES: [&str; 4] = ["data", "work", "scratch", "exponent"];

#[derive(Clone, Copy, PartialEq, Eq)]
enum QftKind {
    RossSelinger,
    Catalytic,
    MbLinearA,
    MbLinearB,
}

struct Design<'a> {
    measured: bool,
    global: Option<&'a str>,
    methods: BTreeMap<&'static str, &'a str>,
    replacements: BTreeMap<&'static str, (QftKind, N)>,
    step_cutoffs: BTreeMap<&'static str, u64>,
}
impl<'a> Design<'a> {
    fn parse(sub: &'a V, cfg: &PoolCfg) -> Result<Self> {
        fields(
            sub,
            &[
                "submitted_readout",
                "submitted_phase_leaf",
                "submitted_primitive",
                "submitted_full_run",
                "submitted_comparator",
                "submitted_aqft_driver",
            ],
        )?;
        if sub
            .get("submitted_comparator")
            .is_some_and(|v| v != "scratch")
        {
            return Err("unsupported comparator".into());
        }
        let measured = match sub.get("submitted_readout").map(V::as_str) {
            None | Some(Some("coherent")) => false,
            Some(Some("semiclassical")) => true,
            _ => return Err("readout".into()),
        };
        let mut plan = Self {
            measured,
            global: None,
            methods: BTreeMap::new(),
            replacements: BTreeMap::new(),
            step_cutoffs: BTreeMap::new(),
        };
        let Some(wrapper) = sub.get("submitted_full_run") else {
            return Ok(plan);
        };
        if wrapper["schema"] != "forshor.full-run-selection/v1" {
            return Err("full-run schema".into());
        }
        if wrapper["profile"] == "reference" {
            fields(wrapper, &["profile", "schema"])?;
            return Ok(plan);
        }
        fields(wrapper, &["design", "schema"])?;
        let d = &wrapper["design"];
        fields(d, &["qft", "phase_product", "synthesis", "schema"])?;
        if d["schema"] != "forshor.design-local/v1" {
            return Err("design schema".into());
        }
        if let Some(syn) = d.get("synthesis") {
            fields(syn, &["global"])?;
            plan.global = Some(method(&syn["global"])?);
        }
        if let Some(steps) = d.get("phase_product") {
            fields(steps, &STEPS)?;
            for step in STEPS {
                if let Some(entry) = steps.get(step) {
                    if entry["backend"] == "catalytic" {
                        fields(entry, &["backend", "max_error", "max_leaf_bits"])?;
                        plan.replacements
                            .insert(step, (QftKind::Catalytic, cfg.ceiling(&entry["max_error"])?));
                        if let Some(cutoff) = entry.get("max_leaf_bits") {
                            plan.step_cutoffs.insert(step, nat(cutoff)?);
                        }
                        continue;
                    }
                    if let Some(backend @ ("catalytic" | "selective_kick")) =
                        entry["backend"].as_str()
                    {
                        return Err(format!("unsupported {backend} phase step: {step}"));
                    }
                    fields(entry, &["backend"])?;
                    plan.methods.insert(step, method(&entry["backend"])?);
                }
            }
        }
        let qft = &d["qft"];
        fields(qft, &FAMILIES)?;
        for family in FAMILIES {
            let Some(f) = qft.get(family) else { continue };
            fields(f, &["backend", "target", "rotation_backend", "max_error", "expander_cert"])?;
            if family == "exponent" && measured {
                return Err("inactive exponent IQFT".into());
            }
            if let Some(value) = f.get("rotation_backend") {
                plan.methods.insert(family, method(value)?);
                if f.as_object().is_some_and(|o| o.len() == 1) {
                    continue;
                }
            }
            let kind = match f["backend"].as_str() {
                Some("catalytic") => QftKind::Catalytic,
                Some("mb_linear_a") => QftKind::MbLinearA,
                Some("mb_linear_b") => QftKind::MbLinearB,
                Some(RS) => QftKind::RossSelinger,
                _ => return Err("unsupported QFT backend".into()),
            };
            if kind == QftKind::Catalytic && plan.methods.get(family).is_some_and(|m| *m != RS) {
                return Err("R:fallback-catalytic".into());
            }
            let allowance = match f["target"].as_str() {
                Some("approximate") => cfg.ceiling(&f["max_error"])?,
                Some("exact") if f.get("max_error").is_none() => N::zero(),
                _ => return Err("QFT target/ceiling".into()),
            };
            if kind != QftKind::RossSelinger || !allowance.is_zero() {
                plan.replacements.insert(family, (kind, allowance));
            }
        }
        Ok(plan)
    }
    fn expected(&self) -> bool {
        self.global.is_some_and(|g| g != RS) || self.methods.values().any(|m| *m != RS)
    }
}

// Exact comparison of the discarded QFT tail against the family ceiling.
fn depth(cfg: &PoolCfg, w: u64, count: u64, allowance: &N) -> u64 {
    let right = allowance << w;
    let factor = &cfg.pi * 2u32 * count;
    let (mut lo, mut hi) = (1, w);
    while lo < hi {
        let mid = (lo + hi) / 2;
        let n = w - mid;
        let omitted = (N::from(n - 1) << n) + 1u32;
        if &factor * omitted <= right {
            hi = mid
        } else {
            lo = mid + 1
        }
    }
    lo
}

struct Site {
    name: &'static str,
    base: u64,
    rotations: u64,
    count: u64,
    width: u64,
    native: bool,
    gradient: u64,
    workspace: u64,
}
/// The reference ledger's register widths, read from the row and checked against the template's relations.
struct RowGeometry {
    y_w: u64,
    x_w: u64,
    work_w: u64,
    scratch_w: u64,
    base_registers: u64,
    measured_registers: u64,
}

impl RowGeometry {
    fn from_row(row: &V) -> Result<Self> {
        let w = &row["widths"];
        let (y_w, x_w) = (nat(&w["yW"])?, nat(&w["xW"])?);
        let (work_w, scratch_w) = (nat(&w["workW"])?, nat(&w["scratchW"])?);
        let n_range = u64::from(forshor_schema::geometry::MIN_N)..=u64::from(forshor_schema::geometry::MAX_N);
        if !n_range.contains(&y_w)
            || work_w < y_w + 3
            || !(2..=forshor_schema::geometry::MAX_EXPONENT_BITS).contains(&x_w)
            || scratch_w != y_w + work_w + 3
        {
            return Err("unsupported reference register widths".into());
        }
        let body = (y_w + 1) + work_w + scratch_w + 1;
        let (base_registers, measured_registers) = (x_w + body, 1 + body);
        if row["base_registers"] != base_registers {
            return Err("unsupported reference register widths".into());
        }
        Ok(Self { y_w, x_w, work_w, scratch_w, base_registers, measured_registers })
    }
}

fn census(row: &V, plan: &Design, cfg: &PoolCfg, geom: &RowGeometry) -> Result<Vec<Site>> {
    let (yw, xw, ww, sw) = (geom.y_w, geom.x_w, geom.work_w, geom.scratch_w);
    let side = ww + 1;
    let parts = row["parts"].as_array().ok_or("reference parts")?;
    let iqft = nat(&row["iqft"])?;
    let mut seen = BTreeSet::new();
    let mut sites = Vec::new();
    let kicked_row = row.get("kick").is_some_and(V::is_object);
    let mut extra_own_base = 0u64;
    for (i, p) in parts.iter().enumerate() {
        if kicked_row && p["site"].as_str() == Some("kick_prep") {
            extra_own_base = extra_own_base
                .checked_add(nat(&p["base"])?)
                .ok_or("component range")?;
            continue;
        }
        let (name, count) = match (p["site"].as_str(), p["xw"].as_u64(), p["zw"].as_u64()) {
            (Some("balanced_cphase_product"), Some(a), Some(b)) if a == yw + 1 && b == side => ("step1", xw),
            (Some("balanced_cphase_product"), Some(a), Some(b)) if a == yw + 2 && b == side => ("step5", xw),
            (Some("balanced_phase_product"), Some(a), Some(b)) if a == side && b == yw + 2 => ("step2", xw),
            (Some("balanced_phase_product"), Some(a), Some(b)) if a == side && b == sw + 1 => ("step4", 2 * xw),
            (Some("qft"), Some(a), Some(0)) if a == yw + 1 => ("data", 2 * xw),
            (Some("qft"), Some(a), Some(0)) if a == ww => ("work", 2 * xw),
            (Some("qft"), Some(a), Some(0)) if a == sw => ("scratch", 4 * xw),
            (Some("qft"), Some(a), Some(0)) if a == xw => ("exponent", 1),
            (Some("own"), None, None) => ("own", 1),
            _ => return Err("unknown reference component".into()),
        };
        if !seen.insert(name)
            || nat(&p["count"])? != count
            || (i as u64 == iqft) != (name == "exponent")
        {
            return Err("component multiplicity or IQFT identity".into());
        }
        let mut site = Site {
            name,
            base: nat(&p["base"])? + if name == "own" { extra_own_base } else { 0 },
            rotations: nat(&p["rotations"])?,
            count,
            width: p["xw"].as_u64().unwrap_or(0),
            native: name != "own" && (!kicked_row || nat(&p["rotations"])? > 0),
            gradient: 0,
            workspace: 0,
        };
        if site.base > 1 << 53
            || site.rotations > 1 << 53
            || (!kicked_row && (site.rotations == 0) != (name == "own"))
        {
            return Err("component range".into());
        }
        if name == "exponent" && plan.measured {
            site = Site {
                name: "feedback",
                base: 0,
                rotations: xw - 1,
                count: xw - 1,
                width: 1,
                native: false,
                gradient: 0,
                workspace: 0,
            };
        } else if STEPS.contains(&name) && plan.replacements.contains_key(name) {
            let change = &row["phase_changes"][name];
            if change["old_base"] != site.base
                || nat(&change["rotations_removed"])? > site.rotations
                || cfg.ceiling(&change["allowance"])? != plan.replacements[name].1
            {
                return Err("phase component binding".into());
            }
            site.native = false;
            site.base = nat(&change["new_base"])?;
            site.rotations -= nat(&change["rotations_removed"])?;
            site.native = site.rotations != 0;
            site.gradient = nat(&change["W"])?;
            site.workspace = nat(&change["workspace"])?;
        } else if let Some((kind, allowance)) = plan.replacements.get(name) {
            let w = site.width;
            site.native = false;
            match kind {
                QftKind::Catalytic | QftKind::RossSelinger => {
                    let d = depth(cfg, w, count, allowance);
                    if d < 4 {
                        return Err("insufficient QFT depth".into());
                    }
                    let k = d - 1;
                    let controlled = k * (2 * w - k - 1) / 2;
                    if *kind == QftKind::Catalytic {
                        site.gradient = d;
                        site.workspace = 2 * k;
                        site.base = 8 * controlled * count;
                        site.rotations = 0;
                    } else {
                        site.workspace = 1;
                        site.base = (4 * controlled + w - 2) * count;
                        site.rotations = (controlled - (w - 1) - (w - 2)) * count;
                    }
                }
                QftKind::MbLinearA | QftKind::MbLinearB => {
                    let mode_b = *kind == QftKind::MbLinearB;
                    let exact_b = w.div_ceil(2).max(2);
                    let mut chosen = exact_b;
                    let factor = &cfg.pi * 2u32 * count;
                    for cand in 2..=w.min(256).max(2) {
                        let l_blk = w.div_ceil(cand);
                        let lm2 = l_blk.saturating_sub(2);
                        let trunc = (&factor * lm2) >> cand;
                        let fact = if mode_b { N::from(1u32) } else { N::zero() };
                        if trunc + fact <= *allowance {
                            chosen = cand;
                            break;
                        }
                    }
                    let p = 2 * chosen;
                    let l_blk = w.div_ceil(chosen);
                    let q_cop = 2 * l_blk - 1;
                    let a_last = w - (l_blk - 1) * chosen;
                    let tele_tof = 2 * q_cop * (p - 1) + (l_blk - 1) * (chosen - 1) + a_last.saturating_sub(1);
                    let (m, w0, d_exp) = (128u64, 8u64.min(p), 12u64);
                    let b_rnd = if mode_b { (2 * q_cop).div_ceil(m) } else { 0 };
                    let breed_tof = if mode_b { b_rnd * (3 * m + 4 * m * d_exp) * (p - 1) } else { 0 };
                    let n_tof_and = tele_tof + breed_tof;
                    let n_ideal = if mode_b { m / 2 } else { q_cop };
                    let ideal_t = n_ideal * 3 * (p - 1);
                    let ideal_r = n_ideal * 3 * ((p - 1) * p.saturating_sub(2) / 2);
                    let (breed_t, breed_r) = if mode_b {
                        let bm = b_rnd * m;
                        let bm_half = b_rnd * (m / 2);
                        let n_cp = w0 * (2 * p - w0 + 1) / 2;
                        let raw_t = (if w0 >= 2 { 3 * (p - 1) } else { 0 }) + 2;
                        let raw_r = 3 * n_cp.saturating_sub(2 * p - 1) + 2 * p.saturating_sub(2);
                        let p_m3 = p.saturating_sub(3);
                        (bm * raw_t + bm_half + bm, bm * raw_r + (bm_half + bm) * p_m3)
                    } else {
                        (0, 0)
                    };
                    let tele_r = 4 * (l_blk - 1) * chosen.saturating_sub(2)
                        + 4 * a_last.saturating_sub(2)
                        + (l_blk - 1) * chosen.saturating_sub(3)
                        + a_last.saturating_sub(3);
                    let tele_t = 4 * (l_blk - 1) * u64::from(chosen >= 2)
                        + 4 * u64::from(a_last >= 2)
                        + (l_blk - 1) * u64::from(chosen >= 3)
                        + u64::from(a_last >= 3);
                    let per_base = 4 * n_tof_and + ideal_t + breed_t + tele_t;
                    let per_rot = ideal_r + breed_r + tele_r;
                    site.workspace = if mode_b { 6 * m * chosen + 3 * chosen + (p - 1) } else { 7 * chosen + (p - 1) };
                    site.base = per_base * count;
                    site.rotations = per_rot * count;
                }
            }
        }
        sites.push(site);
    }
    if seen.len() != 9 {
        return Err("incomplete reference ledger".into());
    }
    Ok(sites)
}

fn owner<'a>(site: &Site, plan: &Design<'a>, leaf: Option<&'a str>) -> (&'static str, &'a str) {
    if site.name == "own" || site.gradient > 0 && site.rotations == 0 {
        return ("arithmetic", RS);
    }
    if let Some(&method) = plan.methods.get(site.name) {
        // #397 request.full_primitive_of carries explicit RS steps, even
        // when the synthesis split drops all-defaults. Native RS QFT
        // twiddles, unlike a banded ladder, remain B2 kicks.
        if !(site.native
            && site.name != "exponent"
            && matches!(leaf, Some(B2 | B3))
            && method == RS
            && FAMILIES.contains(&site.name))
        {
            return (
                if STEPS.contains(&site.name) {
                    "step"
                } else {
                    "family"
                },
                method,
            );
        }
    }
    if let Some(m) = leaf.filter(|m| {
        *m != SIGNED && site.native && (site.name != "exponent" || matches!(*m, B2 | B3 | "cma"))
    }) {
        return ("leaf", m);
    }
    if let Some(global) = plan.global {
        return ("global", global);
    }
    ("reference", RS)
}

// The pinned expected-T block sums signed replacement terms with math.fsum.
fn accurate_sum(terms: impl Iterator<Item = f64>) -> f64 {
    let mut parts = Vec::<f64>::new();
    for mut x in terms {
        parts.retain_mut(|part| {
            let y = *part;
            let (large, small) = if x.abs() > y.abs() { (x, y) } else { (y, x) };
            x = large + small;
            *part = small - (x - large);
            *part != 0.0
        });
        parts.push(x);
    }
    // Add back residuals from largest to smallest. Correct a halfway tie
    // if a still smaller residual lies on the same side as the lost bits.
    let mut sum = parts.pop().unwrap_or_default();
    while let Some(small) = parts.pop() {
        let prev = sum;
        sum += small;
        let lost = small - (sum - prev);
        if lost != 0.0 {
            if parts
                .last()
                .is_some_and(|next| next.signum() == lost.signum())
            {
                let adjusted = sum + 2.0 * lost;
                if adjusted - sum == 2.0 * lost {
                    sum = adjusted
                }
            }
            break;
        }
    }
    sum
}

fn record_full_b3_refusal(
    sites: &[Site],
    plan: &Design,
    leaf: Option<&str>,
    req: &V,
    refusal: &AtlasRefusal,
) {
    let mut b3_scopes: Vec<(u64, &'static str, &'static str)> = sites
        .iter()
        .filter(|s| s.rotations > 0 && owner(s, plan, leaf).0 == "leaf")
        .map(|s| {
            let removable_by = if STEPS.contains(&s.name) {
                if plan.step_cutoffs.contains_key(s.name) || req["overflow"] == "shave" {
                    "step_method"
                } else {
                    "catalytic_step"
                }
            } else if s.name == "exponent" {
                "semiclassical_readout"
            } else {
                "qft_family_backend"
            };
            (s.rotations, s.name, removable_by)
        })
        .collect();
    b3_scopes.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(b.1)));
    let scopes_json: Vec<V> = b3_scopes
        .into_iter()
        .map(|(cnt, name, rem)| json!({"scope": name, "sites": cnt, "removable_by": rem}))
        .collect();
    let max_sites_u64 = u64::try_from(&refusal.max_sites).unwrap_or(u64::MAX);
    record_b3_refusal_facts(json!({
        "kick_sites": refusal.sites,
        "atlas_max_sites": max_sites_u64,
        "required_ppb": refusal.required_ppb,
        "scopes": scopes_json,
        "fits_with_atlas": refusal.fits_with_atlas,
    }));
}

pub(super) fn precheck(req: &V, sub: &V, row: &V, leaf: Option<&str>, cfg: &PoolCfg) -> Result<()> {
    let Ok(plan) = Design::parse(sub, cfg) else {
        return Ok(());
    };
    let Ok(geom) = RowGeometry::from_row(row) else {
        return Ok(());
    };
    if !plan.step_cutoffs.is_empty() {
        return Ok(());
    }
    let (yw, ww, sw) = (geom.y_w, geom.work_w, geom.scratch_w);
    let side = ww + 1;
    let mut row_patched = row.clone();
    if let Some(parts) = row["parts"].as_array() {
        let mut phase_changes = serde_json::Map::new();
        for p in parts {
            let name = match (p["site"].as_str(), p["xw"].as_u64(), p["zw"].as_u64()) {
                (Some("balanced_cphase_product"), Some(a), Some(b)) if a == yw + 1 && b == side => "step1",
                (Some("balanced_cphase_product"), Some(a), Some(b)) if a == yw + 2 && b == side => "step5",
                (Some("balanced_phase_product"), Some(a), Some(b)) if a == side && b == yw + 2 => "step2",
                (Some("balanced_phase_product"), Some(a), Some(b)) if a == side && b == sw + 1 => "step4",
                _ => continue,
            };
            if plan.replacements.contains_key(name) {
                let allow_val = &sub["submitted_full_run"]["design"]["phase_product"][name]["max_error"];
                phase_changes.insert(
                    name.to_owned(),
                    json!({
                        "old_base": p["base"],
                        "new_base": p["base"],
                        "rotations_removed": p["rotations"],
                        "allowance": allow_val,
                        "W": 4,
                        "workspace": 0
                    }),
                );
            }
        }
        row_patched["phase_changes"] = V::Object(phase_changes);
    }
    let Ok(mut sites) = census(&row_patched, &plan, cfg, &geom) else {
        return Ok(());
    };
    let driver_claim = if let Some(driver) = sub.get("submitted_aqft_driver") {
        let Ok(dc) = apply_driver(driver, &plan, &mut sites, &row_patched, cfg) else {
            return Ok(());
        };
        dc
    } else {
        N::zero()
    };
    let mut leaf_count = 0u64;
    for site in &sites {
        if owner(site, &plan, leaf).0 == "leaf" {
            leaf_count += site.rotations;
        }
    }
    if leaf.is_some() && leaf != Some(SIGNED) && leaf_count == 0 {
        return Err("R:leaf-no-site".into());
    }
    if leaf == Some(B3) {
        let claimed: N = plan
            .replacements
            .values()
            .map(|(_, claim)| claim)
            .sum::<N>()
            + &driver_claim;
        if claimed >= cfg.pool {
            return Err("error_pool_exhausted".into());
        }
        let requested_atlas = AtlasRequest::parse_opt(sub["submitted_primitive"].get("atlas"))?;
        if let Err(refusal) = b3_allowance_select(
            cfg,
            leaf_count,
            &(&cfg.pool - &claimed),
            &BudgetRule::ACTIVE,
            requested_atlas,
        ) {
            record_full_b3_refusal(&sites, &plan, leaf, req, &refusal);
            return Err(refusal.refusal_text());
        }
    }
    Ok(())
}

pub(super) fn price(req: &V, sub: &V, row: &V, leaf: Option<&str>, cfg: &PoolCfg) -> Result<V> {
    let plan = Design::parse(sub, cfg)?;
    if plan.expected()
        && plan.methods.contains_key("exponent")
        && plan
            .replacements
            .get("exponent")
            .is_some_and(|(kind, _)| *kind == QftKind::Catalytic)
    {
        return Err("R:fallback-catalytic: no exponent rotations".into());
    }
    let is_cma = leaf == Some("cma");
    let (cma_claim, cma_cutoff, cma_rest) = if is_cma {
        let leaf_obj = &sub["submitted_phase_leaf"];
        let cutoff = leaf_obj.get("max_leaf_bits").map(nat).transpose()?;
        let rest = leaf_obj.get("rest").map(method).transpose()?.unwrap_or(RS);
        if cutoff == Some(0)
            || (leaf_obj.get("rest").is_some() && (cutoff.is_none() || rest == RS))
        {
            return Err("invalid CMA cutoff/rest".into());
        }
        (cfg.ceiling(&leaf_obj["max_error"])?, cutoff, rest)
    } else {
        (N::zero(), None, RS)
    };
    let geom = RowGeometry::from_row(row)?;
    let mut sites = census(row, &plan, cfg, &geom)?;
    let driver = sub.get("submitted_aqft_driver");
    let driver_claim = if let Some(driver) = driver {
        apply_driver(driver, &plan, &mut sites, row, cfg)?
    } else {
        N::zero()
    };
    let mut peak = nat(&row[if plan.measured {
        "measured_extra"
    } else {
        "coherent_extra"
    }])?;
    if peak > 1 << 32 {
        return Err("peak range".into());
    }
    let registers = if plan.measured { geom.measured_registers } else { geom.base_registers };
    let mut gradient = 0;
    let mut leaf_count = 0;
    let mut base = 0;
    let mut rotations = 0;
    for site in &sites {
        base += site.base;
        gradient = gradient.max(site.gradient);
        peak = peak.max(site.workspace);
        rotations += site.rotations;
        if owner(site, &plan, leaf).0 == "leaf" {
            leaf_count += site.rotations
        }
    }
    if leaf.is_some() && leaf != Some(SIGNED) && leaf_count == 0 {
        return Err("R:leaf-no-site".into());
    }
    let mut claimed: N = plan
        .replacements
        .values()
        .map(|(_, claim)| claim)
        .sum::<N>()
        + &driver_claim
        + &cma_claim;
    if claimed >= cfg.pool {
        return Err("error_pool_exhausted".into());
    }
    // Adaptive B3: one probe at every leaf-owned rotation, each certified by
    // the selected atlas; their union bound is reserved before the remaining
    // rotations and checked from the census before walking the layout.
    let b3 = leaf == Some(B3);
    let mut b3_block = V::Null;
    if b3 {
        let requested_atlas = AtlasRequest::parse_opt(sub["submitted_primitive"].get("atlas"))?;
        let (atlas, allowance) = match b3_allowance_select(
            cfg,
            leaf_count,
            &(&cfg.pool - &claimed),
            &BudgetRule::ACTIVE,
            requested_atlas,
        ) {
            Ok(v) => v,
            Err(refusal) => {
                record_full_b3_refusal(&sites, &plan, leaf, req, &refusal);
                return Err(refusal.refusal_text());
            }
        };
        let phase = b3_phase_t(leaf_count, atlas)?;
        claimed += &allowance;
        if claimed >= cfg.pool {
            return Err("error_pool_exhausted".into());
        }
        rotations -= leaf_count;
        base = base.checked_add(phase).ok_or("B3 range")?;
        b3_block = json!({
            "atlas": atlas_descriptor_json(atlas),
            "sites": leaf_count, "phase_T": phase, "per_site_expected_T": b3_per_site_t(atlas),
            "probe_qubits": 1, "site_allowance": b3_site_allowance(atlas),
            "allowance": cfg.amount(&allowance), "error_unit": "half_diamond",
            "budget_rule": forshor_schema::BudgetRule::ACTIVE.id(), "t_kind": "expected_adaptive"
        });
    }
    let mut shell_saving = 0u64;
    let mut static_q = None;
    let mut shell_sites = BTreeMap::new();
    let mut cma_removed_by_site: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut cma_block = V::Null;
    let mut cma_width = 0u64;
    let layout_opt = if leaf.is_some() && req["overflow"] != "shave" {
        let layout = walk::layout(req, row)?;
        // The template step: unit + max(2, negation), or its widest Gidney add
        // (one (n + 1)-bit and four scratch-wide adds hold e - 1 carries each).
        let mut native_peak = if req["adder"] == "gidney" { 3u64.max(geom.y_w).max(geom.scratch_w - 1) } else { 3 };
        for site in &sites {
            if let Some(p) = layout.sites.get(site.name) {
                native_peak = native_peak.max(p.peak);
            }
        }
        if native_peak
            != nat(&row[if plan.measured {
                "measured_extra"
            } else {
                "coherent_extra"
            }])?
        {
            return Err("layout peak mismatch".into());
        }
        Some(layout)
    } else {
        None
    };

    // Full-run CMA angle census: compute worst-case CMA plan across all
    // leaf-owned sites (including arithmeticCT middles and post-cutoff catalytic steps)
    // BEFORE dividing preparation vs residual synthesis budget.
    if is_cma {
        let layout = layout_opt.as_ref().ok_or("missing layout for full CMA")?;
        let mut shapes_by_n: BTreeMap<u64, u64> = BTreeMap::new();
        let mut wide_by_n: BTreeMap<u64, u64> = BTreeMap::new();
        let mut cat_leaf_peaks: Vec<(u64, u64, bool, u64)> = Vec::new();
        let mut total_removed = 0u64;
        let mut total_wide = 0u64;
        let mut cma_saving = 0u64;
        let limit = cma_cutoff.unwrap_or(u64::MAX);
        for site in &sites {
            if owner(site, &plan, leaf).0 != "leaf" {
                continue;
            }
            let p = layout
                .ct_sites
                .get(site.name)
                .or_else(|| layout.sites.get(site.name))
                .ok_or("missing CMA site layout")?;
            let step_cut = if site.gradient > 0 {
                plan.step_cutoffs.get(site.name).copied()
            } else {
                None
            };
            let controlled = matches!(site.name, "step1" | "step5");
            let mut site_rot_check = 0u64;
            let mut site_removed = 0u64;
            for (&(x, z), entry) in &p.leaves {
                let n = x + z;
                if step_cut.is_some_and(|cut| n <= cut) {
                    continue;
                }
                let occ = entry
                    .count
                    .checked_mul(site.count)
                    .ok_or("full CMA census overflow")?;
                let rots = n.checked_mul(occ).ok_or("full CMA rotation overflow")?;
                site_rot_check = site_rot_check
                    .checked_add(rots)
                    .ok_or("full CMA rotation overflow")?;
                if n <= limit {
                    let dst = shapes_by_n.entry(n).or_insert(0);
                    *dst = dst.checked_add(occ).ok_or("full CMA census overflow")?;
                    site_removed = site_removed
                        .checked_add(rots)
                        .ok_or("full CMA rotation overflow")?;
                    let leaf_save = 16 * n - 8 * x.max(z) - 16;
                    cma_saving = leaf_save
                        .checked_mul(occ)
                        .and_then(|v| cma_saving.checked_add(v))
                        .ok_or("full CMA saving overflow")?;
                    cat_leaf_peaks.push((x, z, controlled, entry.max_offset));
                } else {
                    let dst = wide_by_n.entry(n).or_insert(0);
                    *dst = dst.checked_add(occ).ok_or("full CMA census overflow")?;
                    total_wide = total_wide
                        .checked_add(rots)
                        .ok_or("full CMA rotation overflow")?;
                }
            }
            if site_rot_check != site.rotations {
                return Err(format!("{} full CMA layout census mismatch", site.name));
            }
            cma_removed_by_site.insert(site.name, site_removed);
            total_removed = total_removed
                .checked_add(site_removed)
                .ok_or("full CMA rotation overflow")?;
        }
        if shapes_by_n.is_empty() {
            cma_block = json!({
                "method": "cma",
                "catalytic": shapes_by_n,
                "wide": wide_by_n,
                "gradient": 0,
                "guards": [],
                "row_T": 0,
                "cma_shell_saving_T": 0,
                "removed_rotations": 0,
                "wide_rotations": total_wide,
                "rest": cma_rest,
                "claim": sub["submitted_phase_leaf"]["max_error"],
                "worst_turns_numerator": "0",
                "worst_turns_denominator_bits": 0
            });
        } else {
            let base_cma_claim = &cma_claim / &cfg.s_factor;
            let (cma_plan, shift) =
                cma::choose_by_total_bits(&shapes_by_n, cma_cutoff.is_some(), &base_cma_claim, 0)?;
            let row_t = cma_plan
                .ands
                .checked_mul(4)
                .ok_or("full CMA row T overflow")?;
            cma_width = cma_plan.width;
            gradient = gradient.max(cma_width);
            base = base.checked_add(row_t).ok_or("full CMA base T overflow")?;
            shell_saving = shell_saving
                .checked_add(cma_saving)
                .ok_or("full CMA saving overflow")?;
            rotations = rotations
                .checked_sub(total_removed)
                .ok_or("full CMA rotation underflow")?;
            for (x, z, controlled, offset) in cat_leaf_peaks {
                let n = x + z;
                let q_ctrl = if controlled { n } else { 0 };
                let transient = n + (2 * z + 1).max(q_ctrl + cma_width.saturating_sub(2));
                peak = peak.max(offset + transient);
            }
            cma_block = json!({
                "method": "cma",
                "catalytic": shapes_by_n,
                "wide": wide_by_n,
                "gradient": cma_width,
                "guards": cma_plan.guards,
                "row_T": row_t,
                "cma_shell_saving_T": cma_saving,
                "removed_rotations": total_removed,
                "wide_rotations": total_wide,
                "rest": cma_rest,
                "claim": sub["submitted_phase_leaf"]["max_error"],
                "worst_turns_numerator": cma_plan.units.to_string(),
                "worst_turns_denominator_bits": shift + cma_width
            });
        }
    }

    let mut share = &cfg.pool - &claimed;
    let b2 = leaf == Some(B2);
    let prep = if gradient > 0 || b2 {
        cfg.preparation(&share)
    } else {
        N::zero()
    };
    share -= &prep;
    let mut resident = gradient;
    let mut kicks = V::Null;
    let mut carries = 0;
    if b2 {
        rotations -= leaf_count;
        let rounding = if rotations > 0 {
            &share / 2u32
        } else {
            share.clone()
        };
        share -= &rounding;
        let b = cfg.b2_width(leaf_count, &rounding)?;
        carries = b - 3;
        resident = if gradient == 0 {
            b - 3
        } else {
            gradient.max(b)
        };
        gradient = gradient.max(b);
        let charge = leaf_count * (4 * (b - 3) + 1);
        base += charge;
        kicks =
            json!({"b":b,"sites":leaf_count,"phase_T":charge,"rounding_share":cfg.amount(&rounding)});
    }
    if let Some(layout) = &layout_opt {
        for site in &sites {
            let active_profile = layout
                .ct_sites
                .get(site.name)
                .or_else(|| layout.sites.get(site.name));
            if let Some(p) = active_profile {
                if site.gradient > 0 && site.rotations > 0 {
                    if matches!(leaf, Some(B2 | SIGNED)) {
                        return Err("mixed catalytic shell".into());
                    }
                    continue;
                }
                if b3 && site.native && owner(site, &plan, leaf).0 == "leaf" {
                    // The probe beside the leaf's product register.
                    peak = peak.max(p.peak + 1);
                }
                if !site.native || is_cma {
                    continue;
                }
                if p.rotations.checked_mul(site.count) != Some(site.rotations) {
                    return Err(format!("{} layout census mismatch", site.name));
                }
                if leaf == Some(SIGNED) {
                    let saving = p
                        .saving
                        .checked_mul(site.count)
                        .filter(|s| *s <= site.base)
                        .ok_or("signed shell cost")?;
                    shell_saving += saving;
                    shell_sites.insert(
                        site.name,
                        json!({
                           "saving_T":saving, "native_peak":p.peak, "transient_extra":p.charge
                        }),
                    );
                    peak = peak.max(p.peak + p.charge);
                }
                if b2 {
                    peak = peak.max(p.peak + carries)
                }
            }
        }
        // The legacy rotation leaf reads the engine view *before* panel mapping.
        // Only the plain coherent view carries the static layout as `qubits`.
        if !plan.measured
            && !b2
            && !b3
            && !is_cma
            && leaf != Some(SIGNED)
            && plan.replacements.is_empty()
            && driver.is_none()
        {
            static_q = Some(layout.static_q)
        }
    }
    let rates = if rotations > 0 {
        Some(Rates::new_in(
            cfg,
            &share,
            rotations,
            if !plan.replacements.is_empty() || b2 || b3 || is_cma || driver.is_some() {
                Precision::Allocated
            } else {
                Precision::Reference
            },
        )?)
    } else {
        None
    };
    let rs_rate = rates.as_ref().map_or(0.0, |r| r.fit);
    let mut terms = BTreeMap::new();
    let internal = row["borrow"] == "internal";
    let mut channel_used = false;
    let mut active_peak = peak;
    let mut priced = false;
    let mut attribution = BTreeMap::new();
    let mut global_count = 0;
    let mut leaf_terms = BTreeMap::new();
    for site in &sites {
        let (source, m) = owner(site, &plan, leaf);
        // Internal-borrow channels share a clean temporary across disjoint
        // windows. The comparator's +3 window has no synthesized rotation.
        // A replacement supplies its own transient requirement instead.
        let transient =
            if internal && site.native && site.workspace == 0 && FAMILIES.contains(&site.name) {
                2
            } else if internal && site.name == "own" {
                3
            } else {
                site.workspace
            };
        let (site_rotations, eff_method) = if is_cma && source == "leaf" {
            let removed = cma_removed_by_site.get(site.name).copied().unwrap_or(0);
            (site.rotations.saturating_sub(removed), cma_rest)
        } else {
            (site.rotations, m)
        };
        let channel_here =
            site_rotations > 0 && !matches!(eff_method, B2 | B3) && channel(eff_method);
        if internal {
            active_peak = active_peak.max(transient + u64::from(channel_here));
        }
        let mut rate = 0.0;
        if site_rotations > 0 && !matches!(eff_method, B2 | B3) {
            rate = rates
                .as_ref()
                .ok_or("rotation partition")?
                .rate(eff_method)?;
            channel_used |= channel(eff_method);
            priced |= eff_method != RS;
            let delta = site_rotations as f64 * (rate - rs_rate);
            match source {
                "global" => global_count += site_rotations,
                "leaf" => {
                    leaf_terms.insert(
                        if STEPS.contains(&site.name) {
                            format!("{}:leaf", site.name)
                        } else {
                            format!("qft:{}", site.name)
                        },
                        delta,
                    );
                }
                _ => {
                    terms.insert(site.name, delta);
                }
            }
        }
        let display_method = if site.gradient > 0 && site.rotations == 0 {
            "catalytic"
        } else if site.name == "own" {
            "arithmetic"
        } else if is_cma && source == "leaf" {
            if site_rotations == 0 {
                "cma"
            } else {
                cma_rest
            }
        } else {
            m
        };
        attribution.insert(
            site.name,
            json!({
                "source": source,
                "method": display_method,
                "base_T": site.base, "count": site.count,
                "native": site.native, "rotations": site_rotations, "rate": rate,
                "gradient": if is_cma && source == "leaf" { site.gradient.max(cma_width) } else { site.gradient },
                "workspace": transient, "channel_here": channel_here
            }),
        );
    }
    terms.insert("leaf", leaf_terms.values().sum());
    let mut prep_base = 0.0;
    let mut prep_charge = 0.0;
    let global = plan.global.unwrap_or(RS);
    if global_count > 0 {
        let rate = rates
            .as_ref()
            .ok_or("global synthesis census")?
            .rate(global)?;
        terms.insert("global", global_count as f64 * (rate - rs_rate));
    }
    if gradient > 0 {
        prep_base = prep_t_in(cfg, gradient, &prep, RS)?;
        prep_charge = prep_t_in(cfg, gradient, &prep, global)?;
        channel_used |= channel(global);
        priced |= global != RS;
        terms.insert("preparation", prep_charge - prep_base);
    }
    // A fully shadowed global method has no sites and incurs no channel.
    let total = base as f64
        + rotations as f64 * rs_rate
        + prep_base
        + accurate_sum(terms.values().copied())
        - shell_saving as f64;
    let charged_peak = if internal {
        active_peak
    } else {
        peak + u64::from(channel_used)
    };
    let q = registers + charged_peak + resident;
    // Preserve the old coherent ranking convention independently. #397's
    // unmodified rotations-leaf view used static reserves and assigned its
    // unscoped exponent twiddles to the leaf as well. Neither affects E1.
    let mut old_projection = V::Null;
    if !plan.measured
        && !plan.methods.contains_key("exponent")
        && driver.is_none()
        && req["overflow"] == "grow"
    {
        if let Some(method) = leaf.filter(|m| !matches!(*m, B2 | B3 | SIGNED | "cma")) {
            let exponent = sites
                .iter()
                .find(|s| s.name == "exponent")
                .ok_or("missing exponent")?;
            let mut historic_t = total;
            let mut historic_channel = channel_used;
            if exponent.native {
                let r = rates.as_ref().ok_or("missing IQFT rates")?;
                historic_t += exponent.rotations as f64 * (r.rate(method)? - r.rate(global)?);
                historic_channel = channel(method)
                    || (gradient > 0 && channel(global))
                    || sites.iter().any(|s| {
                        s.name != "exponent" && s.rotations > 0 && channel(owner(s, &plan, leaf).1)
                    });
            }
            let historic_q =
                static_q.unwrap_or(registers + peak + resident) + u64::from(historic_channel);
            old_projection =
                json!({"Q":historic_q,"T":historic_t,"basis":"D1 coherent rotations-leaf view"});
        }
    }
    let expected = priced || b3 || row["kick"]["form"] == "b3";
    let mut attr_doc = json!({
        "sites": attribution, "base_T": base, "rotations": rotations, "RS_rate": rs_rate,
        "delta_terms": terms, "claimed": cfg.amount(&claimed), "driver_claim": cfg.amount(&driver_claim),
        "driver": driver, "prep_budget": cfg.amount(&prep), "prep_method": global,
        "phase_changes":row["phase_changes"],
        "prep_base_T": prep_base, "prep_T": prep_charge,
        "readout": if plan.measured {"semiclassical"} else {"coherent"},
        "registers": registers, "peak_extra": peak, "resident": resident,
        "peak_including_channel":charged_peak,"channel_increment":charged_peak-peak,
        "measured_ancilla": channel_used, "B2": kicks, "B3": b3_block, "shell_saving_T": shell_saving,
        "static_Q": static_q, "static_with_channel_Q":static_q.map(|n|n+u64::from(channel_used)),
        "Q_basis":if internal {"J5_window_peak"}else{"grow_reference_peak_floor_plus_channel"}, "shell_sites":shell_sites, "leaf":leaf,
        "per_rotation_epsilon":rates.as_ref().map(|r|r.downward),
        "channel_model_epsilon":rates.as_ref().map(|r|r.eps),
        "RS_model_epsilon":rates.as_ref().map(|r|r.rs_input),
        "prep_precision":prep_precision_in(cfg, gradient,&prep,global)?,
        "formula":"base_T + rotations * RS_rate + prep_base_T + sum(delta_terms) - shell_saving_T"
    });
    if !cma_block.is_null() {
        attr_doc["CMA"] = cma_block;
    }
    let mut result = answer_in(cfg, q, total, expected, attr_doc, &share, rotations)?;
    if b3 {
        result["primitive"] = json!({
            "backend": B3,
            "scope": "pp",
            "atlas": result["attribution"]["B3"]["atlas"],
            "sites": result["attribution"]["B3"]["sites"],
            "phase_T": result["attribution"]["B3"]["phase_T"],
            "error_unit": "half_diamond",
            "budget_rule": forshor_schema::BudgetRule::ACTIVE.id()
        });
    }
    if !old_projection.is_null() {
        result["legacy_projection"] = old_projection;
    }
    Ok(result)
}

// `aqft_overlay`: a role replaces a complete QFT family. Kept phases are
// ladder rotations, not product leaves, even beside a leaf declaration.
fn apply_driver(
    driver: &V,
    plan: &Design,
    sites: &mut [Site],
    row: &V,
    cfg: &PoolCfg,
) -> Result<N> {
    fields(driver, &["schema", "dataCarry", "work", "scratch"])?;
    if driver["schema"] != "forshor.aqft-driver/v1"
        || driver.as_object().is_none_or(|obj| obj.len() < 2)
    {
        return Err("invalid driver".into());
    }
    let mut claim = N::zero();
    let coefficient = (&cfg.scale / 7u32) * 44u32;
    for (role, family) in [
        ("dataCarry", "data"),
        ("work", "work"),
        ("scratch", "scratch"),
    ] {
        let Some(d) = driver.get(role) else { continue };
        if plan.replacements.contains_key(family) {
            return Err("R:aqft-synthesis".into());
        }
        let site = sites
            .iter_mut()
            .find(|s| s.name == family)
            .ok_or("missing driver site")?;
        let n = site.width;
        let (base, rotations, tail) = match d["choice"].as_str() {
            Some("classic") => {
                fields(d, &["choice", "m"])?;
                let m = nat(&d["m"])?;
                if m > n {
                    return Err("classic_depth_exceeds_width".into());
                }
                let depth = m;
                if depth < 4 {
                    return Err("error_pool_exhausted".into());
                }
                let k = depth - 1;
                let pairs = k * (2 * n - k - 1) / 2;
                let lost = n - depth;
                let tail = if lost == 0 {
                    N::zero()
                } else {
                    (&coefficient >> n) * ((N::from(lost - 1) << lost) + 1u32)
                };
                (4 * pairs + n - 2, pairs - (n - 1) - (n - 2), tail)
            }
            Some("directCT" | "arithmeticCT") => {
                fields(d, &["choice", "t"])?;
                let t = nat(&d["t"])?;
                if t == 0 {
                    return Err("zero driver parameter".into());
                }
                let mut pending = BTreeMap::from([(n, 1u64)]);
                let mut base = 0;
                let mut rotations = 0;
                let mut tail = N::zero();
                while let Some((width, mult)) = pending.pop_last() {
                    if width < 2 {
                        continue;
                    }
                    let left = width / 2;
                    let right = width - left;
                    for half in [left, right] {
                        *pending.entry(half).or_default() += mult;
                    }
                    let a = left.min(t);
                    let b = right.min(t);
                    let d2 = u64::from(a >= 2) + u64::from(b >= 2);
                    base += mult * (4 * a * b + d2);
                    rotations += mult * (a * b - 1 - d2);
                    let mask = |k: u64| (N::from(1u8) << k) - 1u32;
                    let omitted =
                        mask(left) * mask(right) - ((mask(a) * mask(b)) << (width - a - b));
                    tail += (&coefficient >> width) * omitted * mult;
                }
                (base, rotations, tail)
            }
            _ => return Err("unsupported synthesis driver".into()),
        };
        // The legacy bound is capped at 2. Anything near that cap already
        // exhausts the smaller 1/200 pool, so the decision is identical.
        claim += tail * site.count;
        let (base, rotations, workspace) = if d["choice"] == "arithmeticCT" {
            let component = &row["arithmetic_ct"][family];
            if component["t"] != d["t"] || component["width"] != n {
                return Err("arithmetic CT binding".into());
            }
            (
                nat(&component["base"])?,
                nat(&component["rotations"])?,
                nat(&component["workspace"])?,
            )
        } else {
            (base, rotations, 1)
        };
        site.native = d["choice"] == "arithmeticCT";
        site.workspace = workspace;
        site.base = base
            .checked_mul(site.count)
            .filter(|&x| x <= 1 << 53)
            .ok_or("CT base range")?;
        site.rotations = rotations
            .checked_mul(site.count)
            .filter(|&x| x <= 1 << 53)
            .ok_or("CT rotation range")?;
    }
    Ok(claim)
}

#[cfg(test)]
mod width_tests {
    use super::*;
    use forshor_schema::geometry::OrderFindingGeometry;

    fn row(n: u32) -> V {
        let g = OrderFindingGeometry::for_n(n).unwrap();
        json!({"widths": g.widths_json(), "base_registers": g.base_registers_coherent})
    }

    #[test]
    fn row_geometry_at_2048_is_the_board_template() {
        let g = RowGeometry::from_row(&row(2048)).unwrap();
        assert_eq!((g.y_w, g.x_w, g.work_w, g.scratch_w), (2048, 4096, 2347, 4398));
        assert_eq!((g.base_registers, g.measured_registers), (12891, 8796));
    }

    #[test]
    fn row_geometry_follows_the_run_width() {
        for n in [128u32, 4096, 16384] {
            let g = OrderFindingGeometry::for_n(n).unwrap();
            let r = RowGeometry::from_row(&row(n)).unwrap();
            assert_eq!((r.y_w, r.x_w, r.work_w, r.scratch_w), (u64::from(g.n), g.x_w, g.work_w, g.scratch_w));
            assert_eq!(r.base_registers, g.base_registers_coherent);
            assert_eq!(r.measured_registers, g.base_registers_measured);
        }
    }

    #[test]
    fn row_geometry_refuses_inconsistent_registers() {
        let mut r = row(4096);
        r["base_registers"] = json!(1);
        assert!(RowGeometry::from_row(&r).is_err());
        let mut r = row(4096);
        r["widths"]["scratchW"] = json!(4398);
        assert!(RowGeometry::from_row(&r).is_err());
    }
}
