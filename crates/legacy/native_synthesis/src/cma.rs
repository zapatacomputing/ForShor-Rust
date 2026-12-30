//! Worst-case PP and full-run CMA pricing, exact choice before floating fit.
use super::*;
use single::{Layout, Shapes};
use std::collections::BTreeMap;

const STOCK_MAX_W: u64 = 64;
const EXTENDED_MAX_W: u64 = 256;

#[derive(Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Plan {
    pub ands: u64,
    pub width: u64,
    pub guards: Vec<u64>,
    pub units: N,
}

// Keep only prefixes that improve the lexicographic objective at some capacity.
// All remaining suffixes have the same options regardless of this prefix.
fn pareto(mut plans: Vec<Plan>) -> Vec<Plan> {
    plans.sort_unstable_by(|a, b| a.units.cmp(&b.units).then_with(|| a.cmp(b)));
    let mut front: Vec<Plan> = Vec::new();
    for plan in plans {
        if front.last().is_none_or(|old| plan < *old) {
            front.push(plan)
        }
    }
    front
}

#[allow(clippy::too_many_arguments)]
fn choose_window(
    groups: &[(u64, u64, N)],
    shift: u64,
    claim: &N,
    w_min: u64,
    w_max: u64,
    reject_upper_edge: bool,
    drop: u64,
) -> Result<Plan> {
    let mut best: Option<Plan> = None;
    let mut effort = 0usize;
    let pi2 = pi() * 2u32;
    for width in w_min..=w_max {
        let cap = (claim << (shift + width)) / &pi2;
        if cap.is_zero() {
            continue;
        }
        let mut front = vec![Plan {
            ands: 0,
            width,
            guards: vec![],
            units: N::zero(),
        }];
        for (n, count, weighted) in groups {
            let mut next = Vec::new();
            // At g < bound-W the rounding term alone exceeds one turn.
            for g in n.saturating_sub(2 + drop + width)..=*n + 64 - drop {
                let units = (weighted >> g) + (N::from(g.div_ceil(2) * *count) << shift);
                if units > cap {
                    continue;
                }
                let ands = tariffs::cma_rows(width, g).checked_mul(*count).ok_or("CMA And count")?;
                effort += front.len();
                if effort > 2_000_000 || next.len() + front.len() > 100_000 {
                    return Err("CMA frontier limit".into());
                }
                for prev in &front {
                    let total = &prev.units + &units;
                    if total > cap {
                        continue;
                    }
                    let mut guards = prev.guards.clone();
                    guards.push(g);
                    next.push(Plan {
                        ands: prev.ands + ands,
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
                best = Some(plan)
            }
        }
    }
    let plan = best.ok_or("R:cma-allowance")?;
    let hit_guard = groups
        .iter()
        .zip(&plan.guards)
        .any(|((n, _, _), g)| *g == n + 64 - drop);
    if (reject_upper_edge && plan.width == w_max) || plan.width == EXTENDED_MAX_W || hit_guard {
        return Err("R:cma-grid-edge".into());
    }
    Ok(plan)
}

/// Separable exact-BigUint greedy convex solver for high-cardinality full-run CMA censuses
/// where exact multi-group Pareto DP would exceed the frontier cap.
#[allow(clippy::too_many_arguments)]
fn choose_window_convex(
    groups: &[(u64, u64, N)],
    shift: u64,
    claim: &N,
    w_min: u64,
    w_max: u64,
    reject_upper_edge: bool,
    drop: u64,
) -> Result<Plan> {
    let mut best: Option<Plan> = None;
    let pi2 = pi() * 2u32;
    for width in w_min..=w_max {
        let cap = (claim << (shift + width)) / &pi2;
        if cap.is_zero() {
            continue;
        }
        // Build per-group Pareto curve sorted by ascending ANDs (strictly descending units).
        let mut curves: Vec<Vec<(u64, N, u64)>> = Vec::with_capacity(groups.len());
        let mut min_units_sum = N::zero();
        let mut feasible = true;
        for (n, count, weighted) in groups {
            let mut pts: Vec<(u64, N, u64)> = Vec::new();
            for g in n.saturating_sub(2 + drop + width)..=*n + 64 - drop {
                let units = (weighted >> g) + (N::from(g.div_ceil(2) * *count) << shift);
                let ands = tariffs::cma_rows(width, g).checked_mul(*count).ok_or("CMA And count")?;
                pts.push((ands, units, g));
            }
            pts.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
            let mut curve: Vec<(u64, N, u64)> = Vec::new();
            for pt in pts {
                if curve.last().is_none_or(|old| pt.1 < old.1) {
                    curve.push(pt);
                }
            }
            let Some(last) = curve.last() else {
                feasible = false;
                break;
            };
            min_units_sum += &last.1;
            if min_units_sum > cap {
                feasible = false;
                break;
            }
            curves.push(curve);
        }
        if !feasible {
            continue;
        }
        let mut idx = vec![0usize; curves.len()];
        let mut total_ands: u64 = curves.iter().map(|c| c[0].0).sum();
        let mut total_units: N = curves.iter().map(|c| c[0].1.clone()).sum();
        while total_units > cap {
            let mut best_i: Option<usize> = None;
            let mut best_du = N::zero();
            let mut best_da = 1u64;
            for (i, curve) in curves.iter().enumerate() {
                let k = idx[i];
                if k + 1 >= curve.len() {
                    continue;
                }
                let du = &curve[k].1 - &curve[k + 1].1;
                let da = curve[k + 1].0.saturating_sub(curve[k].0).max(1);
                let better = match best_i {
                    None => true,
                    Some(_) => &du * best_da > &best_du * da,
                };
                if better {
                    best_i = Some(i);
                    best_du = du;
                    best_da = da;
                }
            }
            let Some(i) = best_i else {
                break;
            };
            let k = idx[i];
            total_ands = total_ands
                .checked_add(curves[i][k + 1].0 - curves[i][k].0)
                .ok_or("CMA And count")?;
            total_units -= &curves[i][k].1 - &curves[i][k + 1].1;
            idx[i] = k + 1;
        }
        if total_units > cap {
            continue;
        }
        // Step back any overshot group while preserving soundness (`total_units <= cap`).
        for (i, curve) in curves.iter().enumerate() {
            while idx[i] > 0 {
                let k = idx[i];
                let du = &curve[k - 1].1 - &curve[k].1;
                if &total_units + &du <= cap {
                    total_units += du;
                    total_ands -= curve[k].0 - curve[k - 1].0;
                    idx[i] = k - 1;
                } else {
                    break;
                }
            }
        }
        let guards: Vec<u64> = curves
            .iter()
            .zip(&idx)
            .map(|(curve, &k)| curve[k].2)
            .collect();
        let plan = Plan {
            ands: total_ands,
            width,
            guards,
            units: total_units,
        };
        if best.as_ref().is_none_or(|old| plan < *old) {
            best = Some(plan);
        }
    }
    let plan = best.ok_or("R:cma-allowance")?;
    let hit_guard = groups
        .iter()
        .zip(&plan.guards)
        .any(|((n, _, _), g)| *g == n + 64 - drop);
    if (reject_upper_edge && plan.width == w_max) || plan.width == EXTENDED_MAX_W || hit_guard {
        return Err("R:cma-grid-edge".into());
    }
    Ok(plan)
}

#[allow(clippy::too_many_arguments)]
fn choose_window_dispatch(
    groups: &[(u64, u64, N)],
    shift: u64,
    claim: &N,
    w_min: u64,
    w_max: u64,
    reject_upper_edge: bool,
    drop: u64,
) -> Result<Plan> {
    if groups.len() <= 8 {
        match choose_window(groups, shift, claim, w_min, w_max, reject_upper_edge, drop) {
            Err(ref e) if e == "CMA frontier limit" => {
                choose_window_convex(groups, shift, claim, w_min, w_max, reject_upper_edge, drop)
            }
            other => other,
        }
    } else {
        choose_window_convex(groups, shift, claim, w_min, w_max, reject_upper_edge, drop)
    }
}

/// Optimize worst-case CMA `(W, G)` over arbitrary leaf bit-widths
/// `n = sum of the operand widths -> count`.  Each operand spends one bit on
/// its sign, so a leaf's product satisfies `|P| <= 2^(n - operands)`: the
/// exact shift bound, with `drop = operands - 2` (0 on a pair, 1 on a triple).
/// Runs stock `4..=64` first, extending up to `W = 256` for tight `max_error < 1e-8`.
pub(super) fn choose_by_total_bits(
    shapes_by_n: &BTreeMap<u64, u64>,
    per_shape: bool,
    claim: &N,
    drop: u64,
) -> Result<(Plan, u64)> {
    let n_max = *shapes_by_n
        .last_key_value()
        .ok_or("R:cma-no-catalytic-shape")?
        .0;
    if n_max < 2 + drop {
        return Err("invalid CMA leaf width".into());
    }
    let shift = n_max + 66;
    let mut groups = Vec::new();
    if per_shape {
        for (&n, &count) in shapes_by_n {
            groups.push((n, count, N::from(count) << (shift + n - 2 - drop)))
        }
    } else {
        let weighted = shapes_by_n
            .iter()
            .map(|(&n, &count)| N::from(count) << (shift + n - 2 - drop))
            .sum::<N>();
        groups.push((n_max, shapes_by_n.values().sum(), weighted));
    }
    match choose_window_dispatch(&groups, shift, claim, 4, STOCK_MAX_W, true, drop) {
        Ok(plan) => Ok((plan, shift)),
        Err(ref e) if e == "R:cma-allowance" || e == "R:cma-grid-edge" => {
            let total_count: u64 = shapes_by_n.values().copied().sum();
            let est_w = ((pi() * 2u32 * total_count.max(1)).bits())
                .saturating_sub(claim.bits())
                .clamp(60, EXTENDED_MAX_W - 16);
            let hi = (est_w + 48).min(EXTENDED_MAX_W);
            match choose_window_dispatch(
                &groups,
                shift,
                claim,
                est_w.saturating_sub(4).max(60),
                hi,
                false,
                drop,
            ) {
                Ok(plan) => Ok((plan, shift)),
                Err(_) if hi < EXTENDED_MAX_W => {
                    let plan = choose_window_dispatch(
                        &groups,
                        shift,
                        claim,
                        hi.saturating_sub(4),
                        EXTENDED_MAX_W,
                        false,
                        drop,
                    )?;
                    Ok((plan, shift))
                }
                Err(err) => Err(err),
            }
        }
        Err(e) => Err(e),
    }
}

fn choose(shapes: &Shapes, per_shape: bool, claim: &N, triple: bool) -> Result<(Plan, u64)> {
    let sides = if triple { 3 } else { 2 };
    let by_n: BTreeMap<u64, u64> = shapes
        .iter()
        .map(|(&bits, &count)| (sides * bits, count))
        .collect();
    choose_by_total_bits(&by_n, per_shape, claim, sides - 2)
}

/// A leaf above the cutoff keeps paying rotations: it is the board's own
/// leaf circuit, so it holds that leaf's need (`single::triple_need` on a
/// triple leaf; the pair keeps its historical `4w + 1`).
fn wide_hold(w: u64, triple: bool) -> u64 {
    if triple {
        single::triple_need(w)
    } else {
        tariffs::leaf_need(w as u32, w as u32, true)
    }
}

/// A catalytic leaf: `tariffs::cma_leaf_need` (the shell's product registers
/// live while the rows hold the gradient add's carries; the gradient itself is
/// disjoint and charged once beside the leaf).
fn cma_hold(w: u64, triple: bool, gradient: u64) -> Result<u64> {
    let w = u32::try_from(w).map_err(|_| "CMA leaf width")?;
    if gradient > 4096 {
        return Err("CMA gradient width".into());
    }
    Ok(tariffs::cma_leaf_need(w, w, w, triple, gradient))
}

/// `cfg` is the run's rotation pool (delta / 2): the claim is an absolute
/// error, so the window `(W, G)` it fixes does not depend on delta, but the
/// catalyst's preparation and the remaining rotations share what the claim
/// leaves of this run's pool, not of the 1e-2 pool.
pub(super) fn price(
    base: u64,
    shapes: Shapes,
    layout: Layout,
    leaf: &V,
    triple: bool,
    cfg: &PoolCfg,
) -> Result<V> {
    // A leaf's product spans `sides * w` bits and owes one rotation per bit
    // the walk phases (`3w - 2` on a triple leaf, `2w` on a pair).
    let sides: u64 = if triple { 3 } else { 2 };
    let sites = |bits: u64| if triple { 3 * bits - 2 } else { 2 * bits };
    let cutoff = leaf.get("max_leaf_bits").map(nat).transpose()?;
    let rest = leaf.get("rest").map(method).transpose()?.unwrap_or(RS);
    if cutoff == Some(0) || leaf.get("rest").is_some() && (cutoff.is_none() || rest == RS) {
        return Err("invalid CMA cutoff/rest".into());
    }
    // The window is chosen in the 1e-2 units its search compares against;
    // the pool division below is in the run's own units.
    let run_claim = cfg.ceiling(&leaf["max_error"])?;
    let claim = &run_claim / &cfg.s_factor;
    let (cat, wide): (Shapes, Shapes) = shapes
        .into_iter()
        .partition(|(bits, _)| sides * bits <= cutoff.unwrap_or(u64::MAX));
    if cat.is_empty() {
        if cutoff.is_none() {
            return Err("no_catalytic_shape".into());
        }
        // Cutoff below smallest leaf width: 0 catalytic leaves, all leaves priced via `rest`.
        let share = &cfg.pool - &run_claim;
        let r = wide.iter().map(|(&bits, &count)| sites(bits) * count).sum::<u64>();
        let rate = if r == 0 {
            0.0
        } else {
            Rates::new_in(cfg, &share, r, Precision::Cma)?.rate(rest)?
        };
        let t = base as f64 + r as f64 * rate;
        let peak = layout.peak(|w| wide_hold(w, triple));
        let q = layout.registers + peak + u64::from(r > 0 && channel(rest));
        return answer_in(
            cfg,
            q,
            t,
            rest != RS,
            json!({
                "method": "cma", "catalytic": cat, "wide": wide, "gradient": 0,
                "guards": [], "base_T": base, "shell_saving_T": 0,
                "row_T": 0, "prep_T": 0.0, "rest": rest, "rate": rate,
                "rest_rotations": r, "claim": leaf["max_error"], "prep_budget": "0",
                "prep_precision": V::Null,
                "worst_turns_numerator": "0",
                "worst_turns_denominator_bits": 0
            }),
            &share,
            r,
        );
    }
    if cat.values().sum::<u64>() > 1 << 32 {
        return Err("CMA census limit".into());
    }
    let (plan, shift) = choose(&cat, cutoff.is_some(), &claim, triple)?;
    let available = &cfg.pool - &run_claim;
    let prep = cfg.preparation(&available);
    let share = available - &prep;
    let r = wide.iter().map(|(&bits, &count)| sites(bits) * count).sum::<u64>();
    let rate = if r == 0 {
        0.0
    } else {
        Rates::new_in(cfg, &share, r, Precision::Cma)?.rate(rest)?
    };
    let prep_cost = prep_t_in(cfg, plan.width, &prep, RS)?;
    let saved = single::saving(&cat, triple);
    let cost = base.checked_sub(saved).ok_or("CMA shell savings")? + 4 * plan.ands;
    let t = cost as f64 + r as f64 * rate + prep_cost;
    let holds = cat
        .keys()
        .map(|&w| Ok((w, cma_hold(w, triple, plan.width)?)))
        .collect::<Result<BTreeMap<u64, u64>>>()?;
    let peak = layout.peak(|w| holds.get(&w).copied().unwrap_or_else(|| wide_hold(w, triple)));
    let q = layout.registers + plan.width + peak + u64::from(r > 0 && channel(rest));
    answer_in(
        cfg,
        q,
        t,
        rest != RS,
        json!({
            "method": "cma", "catalytic": cat, "wide": wide, "gradient": plan.width,
            "guards": plan.guards, "base_T": base, "shell_saving_T": saved,
            "row_T": 4*plan.ands, "prep_T": prep_cost, "rest": rest, "rate": rate,
            "rest_rotations": r, "claim": leaf["max_error"], "prep_budget": cfg.amount(&prep),
            "prep_precision":prep_precision_in(cfg,plan.width,&prep,RS)?,
            "worst_turns_numerator": plan.units.to_string(),
            "worst_turns_denominator_bits": shift+plan.width
        }),
        &share,
        r,
    )
}

/// Internal-borrow (`shave`) standalone PP CMA pricing via exact AF-B2r kick form
/// (exact AF-B2r pricing with `mstar=cutoff` and `ceiling=claim`).
/// The operand width is the product's (`widths`), and the pool is the run's
/// (`cfg`): the claim fixes the gradient, the preparation shares what the claim
/// leaves of delta / 2.
pub(super) fn price_shave(req: &V, product: &V, leaf: &V, triple: bool, cfg: &PoolCfg) -> Result<V> {
    let cutoff = leaf.get("max_leaf_bits").map(nat).transpose()?;
    let rest = leaf.get("rest").map(method).transpose()?.unwrap_or(RS);
    if cutoff == Some(0) || leaf.get("rest").is_some() && (cutoff.is_none() || rest == RS) {
        return Err("invalid CMA cutoff/rest".into());
    }
    let width = product["width"]
        .as_u64()
        .and_then(|w| u32::try_from(w).ok())
        .filter(|w| (1..=forshor_schema::geometry::MAX_N).contains(w))
        .ok_or("shave CMA width")?;
    // The window search compares in 1e-2 units; the budget is the run's.
    let run_claim = cfg.ceiling(&leaf["max_error"])?;
    let claim = &run_claim / &cfg.s_factor;
    let available = &cfg.pool - &run_claim;
    let prep = cfg.preparation(&available);
    let share = available - &prep;

    let external_borrow = match req.get("external_borrow") {
        Some(V::Bool(b)) => *b,
        Some(V::String(s)) if s == "external" => true,
        _ => false,
    };

    // Parse AF bands & optional preorder tree directly from `req`.
    #[derive(Clone)]
    struct AfBand {
        threshold: u64,
        k: u32,
        points: Vec<(bool, N)>,
    }
    let raw_bands = req["bands"].as_array().ok_or("missing bands")?;
    let mut bands = Vec::with_capacity(raw_bands.len());
    for b in raw_bands {
        let th = b["threshold"].as_u64().unwrap_or(u64::MAX);
        let k = nat(&b["k"])? as u32;
        if !(2..=64).contains(&k) {
            return Err("invalid shave CMA band k".into());
        }
        let raw_pts = b["points"].as_array().ok_or("missing points")?;
        let expected_pts = if triple { 3 * k - 2 } else { 2 * k - 1 } as usize;
        if raw_pts.len() != expected_pts {
            return Err("invalid shave CMA point arity".into());
        }
        let mut pts = Vec::with_capacity(raw_pts.len());
        for pt in raw_pts {
            let recip = pt[0].as_bool().ok_or("point kind")?;
            let text = pt[1].to_string();
            let mag_str = text.strip_prefix('-').unwrap_or(&text);
            let mag = mag_str.parse::<N>().map_err(|_| "invalid point")?;
            pts.push((recip, mag));
        }
        bands.push(AfBand {
            threshold: th,
            k,
            points: pts,
        });
    }
    let mk_slice_band = |threshold: u64, k: u32, pts: &[(bool, u32)]| AfBand {
        threshold,
        k,
        points: pts.iter().map(|&(r, m)| (r, N::from(m))).collect(),
    };
    let slice_bands = [
        mk_slice_band(
            1025,
            4,
            &[(false, 0), (true, 0), (false, 1), (false, 1), (false, 2), (true, 2), (true, 2)],
        ),
        mk_slice_band(74, 3, &[(false, 0), (true, 0), (false, 1), (false, 1), (true, 2)]),
        mk_slice_band(44, 2, &[(false, 0), (true, 0), (false, 1)]),
    ];

    let tree_toks: Vec<u32> = match req.get("tree") {
        Some(v) => v
            .as_array()
            .ok_or("invalid tree")?
            .iter()
            .map(|x| nat(x).and_then(|n| u32::try_from(n).map_err(|_| "tree token".into())))
            .collect::<Result<Vec<_>>>()?,
        None => Vec::new(),
    };
    let mut tree_children = vec![Vec::new(); tree_toks.len()];
    if !tree_toks.is_empty() {
        let mut pending: Vec<(usize, usize)> = Vec::new();
        let mut pos = 0usize;
        while pos < tree_toks.len() {
            if let Some((parent, left)) = pending.last_mut() {
                tree_children[*parent].push(pos);
                *left -= 1;
                if *left == 0 {
                    pending.pop();
                }
            }
            if tree_toks[pos] == 2 {
                if tree_toks.len() - pos < 3 {
                    return Err("truncated shave CMA tree".into());
                }
                pending.push((pos, tree_toks[pos + 2] as usize));
                pos += 3;
            } else {
                pos += 1;
            }
        }
        if !pending.is_empty() {
            return Err("truncated shave CMA tree".into());
        }
    }

    #[derive(Clone, Default)]
    struct KickCensus {
        tof: u128,
        cnot: u128,
        sites: u128,
        kick_ands: u128,
        regs: BTreeMap<(u32, bool), u128>,
    }
    impl KickCensus {
        fn add_scaled(&mut self, other: &Self, scale: u128) {
            if scale == 0 {
                return;
            }
            self.tof += other.tof * scale;
            self.cnot += other.cnot * scale;
            self.sites += other.sites * scale;
            self.kick_ands += other.kick_ands * scale;
            for (&k, &v) in &other.regs {
                *self.regs.entry(k).or_insert(0) += v * scale;
            }
        }
        fn add(&mut self, other: &Self) {
            self.add_scaled(other, 1);
        }
    }

    fn site_t(w: u64) -> u64 {
        4 * w.saturating_sub(3) + 1
    }
    fn g_of(m: u32, signed: bool, g: u64) -> u64 {
        u64::from(m)
            .saturating_sub(if signed { 2 } else { 1 })
            .saturating_sub(g)
    }
    fn reg_t(m: u32, signed: bool, w: u64, g: u64) -> u64 {
        4 * tariffs::cma_rows(w, g_of(m, signed, g))
    }
    fn mstar_for(w: u64, g: u64) -> u32 {
        for m in 1..forshor_schema::geometry::limits::MAX_SHIFT as u32 {
            let st = u64::from(m) * site_t(w);
            if reg_t(m, false, w, g) < st && reg_t(m, true, w, g) < st {
                return m;
            }
        }
        u32::MAX
    }
    fn kick_reg(c: &mut KickCensus, m: u32, s: bool, mstar: u32, mult: u128) {
        if m == 0 || mult == 0 {
            return;
        }
        if m >= mstar {
            *c.regs.entry((m, s)).or_insert(0) += mult;
        } else {
            c.sites += u128::from(m) * mult;
        }
    }
    fn kick_inst(
        c: &mut KickCensus,
        blocks: &[(u128, Vec<(u32, bool)>)],
        union: &[(u32, bool)],
        ctrl: bool,
        mstar: u32,
    ) {
        let mut any = false;
        for (n, regs) in blocks {
            if *n == 0 {
                continue;
            }
            let active: Vec<(u32, bool)> = regs.iter().copied().filter(|&(m, _)| m > 0).collect();
            if active.is_empty() {
                continue;
            }
            any = true;
            c.sites += *n;
            for &(m, s) in &active {
                c.cnot += 2 * u128::from(m) * *n;
                kick_reg(c, m, s, mstar, *n);
            }
            if ctrl {
                c.kick_ands += *n;
            }
        }
        if !any {
            return;
        }
        for &(m, s) in union {
            if m > 0 {
                kick_reg(c, m, s, mstar, 1);
            }
        }
    }
    fn naf_shifts(v: &N) -> Vec<u32> {
        let mut out = Vec::new();
        let mut m = v.clone();
        let mut h = 0u32;
        while !m.is_zero() {
            if m.bit(0) {
                out.push(h);
                if m.bit(1) {
                    m += 1u32;
                } else {
                    m -= 1u32;
                }
            }
            m >>= 1usize;
            h += 1;
        }
        out
    }
    fn side_eval(
        wl: &[u32],
        fl: &[bool],
        row: &[N],
        external_borrow: bool,
    ) -> (u32, u32, u128, u128) {
        let mut uns = None;
        let mut any = None;
        for (j, v) in row.iter().enumerate() {
            if *v == N::from(1u8) {
                if any.is_none() {
                    any = Some(j);
                }
                if !fl[j] && uns.is_none() {
                    uns = Some(j);
                }
            }
        }
        let d = uns.or(any).unwrap_or(0);
        let wd = wl[d];
        let md = if external_borrow {
            wd
        } else {
            wd.saturating_sub(1)
        };
        let mut stat = std::collections::BTreeSet::<(usize, u32)>::new();
        if external_borrow {
            stat.insert((usize::MAX, 0));
            if fl[d] && wd > 0 {
                stat.insert((d, wd - 1));
            }
        } else if wd > 0 {
            stat.insert((d, wd - 1));
        }
        let mut nadd = 0u32;
        let mut tof = 0u128;
        let mut cnot = 0u128;
        for (j, v) in row.iter().enumerate() {
            if j == d || v.is_zero() {
                continue;
            }
            for h in naf_shifts(v) {
                let a = md.saturating_sub(h).min(wl[j]);
                for bit in a..wl[j] {
                    stat.insert((j, bit));
                }
                if a >= 1 {
                    if fl[j] && a == wl[j] {
                        stat.insert((j, wl[j] - 1));
                    }
                    nadd += 1;
                    let a128 = u128::from(a);
                    tof += 4 * a128 - 2;
                    cnot += 8 * a128 - 2;
                }
            }
        }
        (md, stat.len() as u32 + nadd, tof, cnot)
    }

    #[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
    enum Route {
        Bands,
        Node(usize),
    }
    struct Eval<'a> {
        bands: &'a [AfBand],
        toks: &'a [u32],
        children: &'a [Vec<usize>],
        mstar: u32,
        ext: bool,
        pp: BTreeMap<(u32, u32, bool, bool, Route, bool), KickCensus>,
        ch: BTreeMap<(u32, u32, bool, bool, Route, bool, Option<u32>), KickCensus>,
    }
    impl<'a> Eval<'a> {
        fn route_at(&self, pos: usize) -> Route {
            if self.toks[pos] == 1 {
                Route::Bands
            } else {
                Route::Node(pos)
            }
        }
        fn leaf(&self, wx: u32, wz: u32, sz: bool, ctrl: bool) -> KickCensus {
            let mut c = KickCensus::default();
            if wx == 0 || wz == 0 {
                return c;
            }
            kick_inst(
                &mut c,
                &[(u128::from(wx), vec![(wz, sz)])],
                &[(wz, sz)],
                ctrl,
                self.mstar,
            );
            c
        }
        fn call_child(
            &mut self,
            wx: u32,
            wz: u32,
            sx: bool,
            sz: bool,
            route: Route,
            ctrl: bool,
            bound: Option<u32>,
        ) -> KickCensus {
            if wx == 0 || wz == 0 {
                return KickCensus::default();
            }
            let key = (wx, wz, sx, sz, route, ctrl, bound);
            if let Some(hit) = self.ch.get(&key) {
                return hit.clone();
            }
            let mut c = KickCensus::default();
            if !sx && !sz {
                let mut blocks = Vec::new();
                let mut union = Vec::new();
                if wz > 1 {
                    blocks.push((1, vec![(wz - 1, false)]));
                    union.push((wz - 1, false));
                }
                if wx > 1 {
                    blocks.push((1, vec![(wx - 1, false)]));
                    union.push((wx - 1, false));
                }
                kick_inst(&mut c, &blocks, &union, ctrl, self.mstar);
            } else if !sx {
                kick_inst(&mut c, &[(1, vec![(wz, true)])], &[(wz, true)], ctrl, self.mstar);
            } else if !sz {
                kick_inst(&mut c, &[(1, vec![(wx, true)])], &[(wx, true)], ctrl, self.mstar);
            }
            let body = if bound.is_some_and(|b| wx.max(wz) >= b) {
                self.leaf(wx, wz, true, ctrl)
            } else {
                self.pp(wx, wz, true, true, route, ctrl)
            };
            c.add(&body);
            self.ch.insert(key, c.clone());
            c
        }
        #[allow(clippy::too_many_arguments)]
        fn eval_pp_rows(
            &mut self,
            row: &[N],
            xl: &[u32],
            fx: &[bool],
            zl: &[u32],
            fz: &[bool],
            route: Route,
            ctrl: bool,
            bound: Option<u32>,
        ) -> KickCensus {
            let supp: Vec<usize> = row
                .iter()
                .enumerate()
                .filter(|(_, v)| !v.is_zero())
                .map(|(j, _)| j)
                .collect();
            if supp.len() == 1 {
                let j = supp[0];
                return self.call_child(xl[j], zl[j], fx[j], fz[j], route, ctrl, bound);
            }
            let mut c = KickCensus::default();
            let (mdx, nbx, tofx, cnotx) = side_eval(xl, fx, row, self.ext);
            c.tof += tofx;
            c.cnot += cnotx;
            let zregs: Vec<(u32, bool)> = supp.iter().map(|&j| (zl[j], fz[j])).collect();
            kick_inst(&mut c, &[(u128::from(nbx), zregs.clone())], &zregs, ctrl, self.mstar);
            let (mdz, nbz, tofz, cnotz) = side_eval(zl, fz, row, self.ext);
            c.tof += tofz;
            c.cnot += cnotz;
            kick_inst(
                &mut c,
                &[(u128::from(nbz), vec![(mdx, false)])],
                &[(mdx, false)],
                ctrl,
                self.mstar,
            );
            let sub = self.call_child(mdx, mdz, false, false, route, ctrl, bound);
            c.add(&sub);
            c
        }
        fn eval_slice_reg_row(
            &mut self,
            mdx: u32,
            row: &[N],
            zl: &[u32],
            fz: &[bool],
            ctrl: bool,
        ) -> KickCensus {
            let supp: Vec<usize> = row
                .iter()
                .enumerate()
                .filter(|(_, v)| !v.is_zero())
                .map(|(j, _)| j)
                .collect();
            if supp.len() == 1 {
                let j = supp[0];
                return self.call_child(mdx, zl[j], false, fz[j], Route::Bands, ctrl, None);
            }
            let mut c = KickCensus::default();
            let (mdz, nbz, tofz, cnotz) = side_eval(zl, fz, row, self.ext);
            c.tof += tofz;
            c.cnot += cnotz;
            kick_inst(
                &mut c,
                &[(u128::from(nbz), vec![(mdx, false)])],
                &[(mdx, false)],
                ctrl,
                self.mstar,
            );
            let sub = self.call_child(mdx, mdz, false, false, Route::Bands, ctrl, None);
            c.add(&sub);
            c
        }
        fn pp(
            &mut self,
            wx: u32,
            wz: u32,
            sx: bool,
            sz: bool,
            route: Route,
            ctrl: bool,
        ) -> KickCensus {
            if wx == 0 || wz == 0 {
                return KickCensus::default();
            }
            let key = (wx, wz, sx, sz, route, ctrl);
            if let Some(hit) = self.pp.get(&key) {
                return hit.clone();
            }
            let (bi_opt, exp_pos) = match route {
                Route::Bands => (
                    self.bands
                        .iter()
                        .position(|b| b.threshold <= u64::from(wx.max(wz))),
                    None,
                ),
                Route::Node(pos) => match self.toks[pos] {
                    0 => (None, Some(pos)),
                    2 => (Some(self.toks[pos + 1] as usize), Some(pos)),
                    _ => (None, None),
                },
            };
            let Some(bi) = bi_opt.filter(|&i| i < self.bands.len()) else {
                let r = self.leaf(wx, wz, sz, ctrl);
                self.pp.insert(key, r.clone());
                return r;
            };
            let k = self.bands[bi].k;
            let w_low = (wx / k).min(wz / k);
            if w_low == 0 {
                let r = self.leaf(wx, wz, sz, ctrl);
                self.pp.insert(key, r.clone());
                return r;
            }
            let ku = k as usize;
            let mut xl = vec![w_low; ku];
            xl[ku - 1] = wx - (k - 1) * w_low;
            let mut fx = vec![false; ku];
            fx[ku - 1] = sx;
            let mut zl = vec![w_low; ku];
            zl[ku - 1] = wz - (k - 1) * w_low;
            let mut fz = vec![false; ku];
            fz[ku - 1] = sz;
            let mut c = KickCensus::default();
            let bound = Some(wx.max(wz));
            for (p_idx, (recip, mag)) in self.bands[bi].points.iter().enumerate() {
                let mut row = Vec::with_capacity(ku);
                let mut pow = N::from(1u8);
                for j in 0..ku {
                    row.push(pow.clone());
                    if j + 1 < ku {
                        pow *= mag;
                    }
                }
                if *recip {
                    row.reverse();
                }
                let next_route = match exp_pos {
                    None => Route::Bands,
                    Some(pos) => self.route_at(self.children[pos][p_idx]),
                };
                let sub = self.eval_pp_rows(&row, &xl, &fx, &zl, &fz, next_route, ctrl, bound);
                c.add(&sub);
            }
            self.pp.insert(key, c.clone());
            c
        }
    }

    let root_route = if tree_toks.is_empty() || tree_toks[0] == 1 {
        Route::Bands
    } else {
        Route::Node(0)
    };
    let declared_mstar = cutoff
        .map(|c| u32::try_from(c).unwrap_or(u32::MAX))
        .unwrap_or(0);
    let mut census_cache: BTreeMap<u32, KickCensus> = BTreeMap::new();
    let pi_s = pi();

    let eval_ptp_census = |ms: u32| -> KickCensus {
        let mut slice_ev = Eval {
            bands: &slice_bands,
            toks: &[],
            children: &[],
            mstar: ms,
            ext: external_borrow,
            pp: BTreeMap::new(),
            ch: BTreeMap::new(),
        };
        type PtpKey = (u32, u32, u32, bool, bool, bool, Route);
        let mut pending: BTreeMap<(u32, PtpKey), u128> = BTreeMap::new();
        pending.insert((width, (width, width, width, true, true, true, root_route)), 1);
        let mut out = KickCensus::default();
        while let Some((max_w, (wx, wy, wz, fx, fy, fz, route))) =
            pending.keys().next_back().cloned()
        {
            let calls = pending.remove(&(max_w, (wx, wy, wz, fx, fy, fz, route))).unwrap();
            if wx == 0 || wy == 0 || wz == 0 {
                continue;
            }
            let (selected, exp_pos) = match route {
                Route::Bands => (
                    bands.iter().position(|b| b.threshold <= u64::from(max_w)),
                    None,
                ),
                Route::Node(pos) => match tree_toks[pos] {
                    0 => (None, Some(pos)),
                    2 => (Some(tree_toks[pos + 1] as usize), Some(pos)),
                    _ => (None, None),
                },
            };
            let min_w = wx.min(wy).min(wz);
            let Some(bi) = selected.filter(|&i| i < bands.len() && min_w >= bands[i].k) else {
                let (x128, y128) = (u128::from(wx), u128::from(wy));
                let mut one_leaf = KickCensus::default();
                kick_inst(&mut one_leaf, &[(1, vec![(wz, fz)])], &[(wz, fz)], false, ms);
                let mut leaf3 = KickCensus::default();
                leaf3.add_scaled(&one_leaf, x128 * y128);
                leaf3.cnot += 2 * x128 * y128;
                kick_inst(&mut leaf3, &[(x128, vec![(wz, fz)])], &[(wz, fz)], false, ms);
                kick_inst(&mut leaf3, &[(y128, vec![(wz, fz)])], &[(wz, fz)], false, ms);
                out.add_scaled(&leaf3, calls);
                continue;
            };
            let k = bands[bi].k;
            let ku = k as usize;
            let w_low = min_w / k;
            let mut xl = vec![w_low; ku];
            xl[ku - 1] = wx - (k - 1) * w_low;
            let mut gx = vec![false; ku];
            gx[ku - 1] = fx;
            let mut yl = vec![w_low; ku];
            yl[ku - 1] = wy - (k - 1) * w_low;
            let mut gy = vec![false; ku];
            gy[ku - 1] = fy;
            let mut zl = vec![w_low; ku];
            zl[ku - 1] = wz - (k - 1) * w_low;
            let mut gz = vec![false; ku];
            gz[ku - 1] = fz;
            for (p_idx, (recip, mag)) in bands[bi].points.iter().enumerate() {
                let mut row = Vec::with_capacity(ku);
                let mut pow = N::from(1u8);
                for j in 0..ku {
                    row.push(pow.clone());
                    if j + 1 < ku {
                        pow *= mag;
                    }
                }
                if *recip {
                    row.reverse();
                }
                let next_route = match exp_pos {
                    None => Route::Bands,
                    Some(pos) => {
                        let cpos = tree_children[pos][p_idx];
                        if tree_toks[cpos] == 1 {
                            Route::Bands
                        } else {
                            Route::Node(cpos)
                        }
                    }
                };
                let supp: Vec<usize> = row
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| !v.is_zero())
                    .map(|(j, _)| j)
                    .collect();
                if supp.len() == 1 {
                    let j = supp[0];
                    let (cx, cy, cz) = (xl[j], yl[j], zl[j]);
                    if cx > 0 && cy > 0 && cz > 0 {
                        let cm = cx.max(cy).max(cz);
                        *pending
                            .entry((cm, (cx, cy, cz, gx[j], gy[j], gz[j], next_route)))
                            .or_insert(0) += calls;
                    }
                    continue;
                }
                let sx = side_eval(&xl, &gx, &row, external_borrow);
                let sy = side_eval(&yl, &gy, &row, external_borrow);
                let sz = side_eval(&zl, &gz, &row, external_borrow);
                out.tof += calls * (sx.2 + sy.2 + sz.2);
                out.cnot += calls * (sx.3 + sy.3 + sz.3);
                let part_x =
                    slice_ev.eval_pp_rows(&row, &yl, &gy, &zl, &gz, Route::Bands, true, None);
                let part_y = slice_ev.eval_slice_reg_row(sx.0, &row, &zl, &gz, true);
                let part_z =
                    slice_ev.call_child(sx.0, sy.0, false, false, Route::Bands, true, None);
                out.add_scaled(&part_x, calls * u128::from(sx.1));
                out.add_scaled(&part_y, calls * u128::from(sy.1));
                out.add_scaled(&part_z, calls * u128::from(sz.1));
                if sx.0 > 0 && sy.0 > 0 && sz.0 > 0 {
                    let cm = sx.0.max(sy.0).max(sz.0);
                    *pending
                        .entry((cm, (sx.0, sy.0, sz.0, false, false, false, next_route)))
                        .or_insert(0) += calls;
                }
            }
        }
        out
    };

    let mut search_b2r = |w_lo: u64, w_hi: u64| -> Option<(u128, u64, u64, u32)> {
        let mut best: Option<(u128, u64, u64, u32)> = None;
        for g in 0..=4u64 {
            for w in w_lo..=w_hi {
                let ms = if declared_mstar > 0 {
                    declared_mstar
                } else {
                    mstar_for(w, g)
                };
                let cen = census_cache.entry(ms).or_insert_with(|| {
                    if triple {
                        eval_ptp_census(ms)
                    } else {
                        let mut ev = Eval {
                            bands: &bands,
                            toks: &tree_toks,
                            children: &tree_children,
                            mstar: ms,
                            ext: external_borrow,
                            pp: BTreeMap::new(),
                            ch: BTreeMap::new(),
                        };
                        ev.pp(width, width, true, true, root_route, false)
                    }
                });
                let mut twice_units = N::from(cen.sites);
                for (&(m, signed), &cnt) in &cen.regs {
                    if cnt == 0 {
                        continue;
                    }
                    let g_big = g_of(m, signed, g);
                    let e_plus_1 =
                        (i64::from(m) - if signed { 2 } else { 1 } - g_big as i64 + 1) as usize;
                    let term = (N::from(1u8) << e_plus_1) + N::from(2 * ((g_big + 1) / 2));
                    twice_units += N::from(cnt) * term;
                }
                if &pi_s * &twice_units <= (&claim << (w as usize)) {
                    let mut phase_t = cen.sites * u128::from(site_t(w));
                    for (&(m, signed), &cnt) in &cen.regs {
                        phase_t += cnt * u128::from(reg_t(m, signed, w, g));
                    }
                    let obj = phase_t + 4 * (cen.tof + 2 * cen.kick_ands);
                    if best.as_ref().is_none_or(|(old, ..)| obj < *old) {
                        best = Some((obj, w, g, ms));
                    }
                    break;
                }
            }
        }
        best
    };

    let (_, w, g, ms) = search_b2r(4, STOCK_MAX_W)
        .or_else(|| search_b2r(STOCK_MAX_W + 1, EXTENDED_MAX_W))
        .ok_or("R:cma-allowance")?;
    let cen = census_cache.get(&ms).ok_or("missing AF-B2r census")?;
    let mut phase_t = cen.sites * u128::from(site_t(w));
    let mut reg_t_total = 0u128;
    let mut reg_kicks = 0u128;
    for (&(m, signed), &cnt) in &cen.regs {
        let rt = cnt * u128::from(reg_t(m, signed, w, g));
        phase_t += rt;
        reg_t_total += rt;
        reg_kicks += cnt;
    }
    let arith_t = 4 * (cen.tof + 2 * cen.kick_ands);
    let prep_cost = prep_t_in(cfg, w, &prep, RS)?;
    let t = (arith_t + phase_t) as f64 + prep_cost;
    let carries = if cen.regs.is_empty() { w - 3 } else { w - 2 };
    // Operand registers of the product's width (two for PP, three for PTP),
    // the borrowed outside qubit if any, the transient clean wire when a
    // slice kick is controlled, the gradient and its add's carries.
    let sides: u64 = if triple { 3 } else { 2 };
    let transient = u64::from(cen.kick_ands > 0);
    let q = sides * u64::from(width) + u64::from(external_borrow) + transient + w + carries;
    answer_in(
        cfg,
        q,
        t,
        false,
        json!({
            "method": "cma",
            "overflow": "shave",
            "kick_form": "b2r",
            "mstar": ms,
            "gradient": w,
            "g": g,
            "catalyst": w,
            "carries": carries,
            "sites": cen.sites.to_string(),
            "reg_kicks": reg_kicks.to_string(),
            // The circuit's Toffoli/AND T (arithmetic plus kicks); the gradient
            // preparation's synthesised rotations are `prep_T`.
            "base_T": (arith_t + phase_t).to_string(),
            "arithmetic_T": arith_t.to_string(),
            "phase_T": phase_t.to_string(),
            "reg_T": reg_t_total.to_string(),
            "prep_T": prep_cost,
            "rest": rest,
            "rest_rotations": 0,
            "claim": leaf["max_error"],
            "prep_budget": cfg.amount(&prep),
            "prep_precision": prep_precision_in(cfg, w, &prep, RS)?
        }),
        &share,
        0,
    )
}
