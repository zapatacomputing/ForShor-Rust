use super::*;
use std::collections::BTreeMap;

pub(super) type Shapes = BTreeMap<u64, u64>;

// The B1.5 DAG may merge delegated subtrees. A width-ordered maximum over the DAG
// gives the same peak as enumerating all paths without expanding occurrences.
pub(super) struct Layout {
    table_peak: u64,
    offsets: BTreeMap<u64, u64>,
    /// The product's operand registers: one root-width register per side
    /// (x and y for PP, three for PTP).
    pub(super) registers: u64,
}
impl Layout {
    pub(super) fn peak(&self, hold: impl Fn(u64) -> u64) -> u64 {
        self.offsets
            .iter()
            .map(|(&width, &offset)| offset + hold(width))
            .fold(self.table_peak, u64::max)
    }
    fn read(req: &V, p: &V, triple: bool, shapes: &Shapes) -> Result<Self> {
        let sides: u64 = if triple { 3 } else { 2 };
        let sliced = req["sliced_add"] == true;
        let scratch_neg = req["scratch_negation"] == true;
        let graph = p["graph"].as_array().ok_or("graph")?;
        let bands = req["bands"].as_array().ok_or("bands")?;
        let mut order = (0..graph.len()).collect::<Vec<_>>();
        order.sort_unstable_by_key(|&i| std::cmp::Reverse(graph[i]["width"].as_u64()));
        if order.first() != Some(&0) {
            return Err("root".into());
        }
        let registers = sides
            .checked_mul(nat(&graph[0]["width"])?)
            .ok_or("root width")?;
        let mut live = vec![None; graph.len()];
        live[0] = Some(0u64);
        let mut offsets = BTreeMap::new();
        let mut table_peak = 0;
        for i in order {
            let node = &graph[i];
            let width = nat(&node["width"])?;
            let parent = live[i].ok_or("disconnected graph")?;
            if node["band"].is_null() {
                let offset = offsets.entry(width).or_insert(0);
                *offset = parent.max(*offset);
                continue;
            }
            let band = bands
                .get(nat(&node["band"])? as usize)
                .ok_or("band index")?;
            let child = nat(&node["common"])?;
            let k = nat(&band["k"])?;
            if child == 0 || child >= width || k > 64 || k * child < width {
                return Err("layout width".into());
            }
            let extra = parent + sides * (k * child - width);
            let ops = band["ops"].as_array().ok_or("table operations")?;
            // Each add is one adder circuit (`tariffs::add_circuit`), and side
            // operations run sequentially (`tariffs::sliced_scratch_peak`).
            let gidney = req["adder"] == "gidney";
            let add_scratch = ops
                .iter()
                .filter(|op| op[0] == 3)
                .map(|op| {
                    let sh = op[4].as_u64().unwrap_or(0) as u32;
                    tariffs::add_circuit(child as u32, sh, sliced, gidney).1
                })
                .max()
                .unwrap_or(0);
            let negate = ops.iter().any(|op| op[0] == 2);
            let node_scratch = if negate && scratch_neg {
                tariffs::sliced_scratch_peak(child as u32, add_scratch, false)
            } else if negate {
                add_scratch.max(1)
            } else {
                add_scratch
            };
            table_peak = table_peak.max(extra + node_scratch);
            for edge in node["children"].as_array().ok_or("child list")? {
                let target = live.get_mut(nat(edge)? as usize).ok_or("edge")?;
                *target = Some(extra.max(target.unwrap_or(0)));
            }
        }
        if !offsets.keys().eq(shapes.keys()) {
            return Err("leaf width mismatch".into());
        }
        Ok(Self {
            table_peak,
            offsets,
            registers,
        })
    }
}

fn product_need(x: u64, z: u64) -> u64 {
    tariffs::leaf_need(x as u32, z as u32, false)
}

pub(super) fn leaf_need(w: u64, triple: bool, signed: bool) -> u64 {
    let w = w as u32;
    if triple {
        tariffs::triple_leaf_need(w, w, w, signed)
    } else {
        tariffs::leaf_need(w, w, signed)
    }
}

// PTP leaf on equal widths w: p1 = x*y (2w) held while p2 = p1*z is formed.
pub(super) fn triple_need(w: u64) -> u64 {
    leaf_need(w, true, false)
}

fn nat_or_str(v: &V) -> Result<u64> {
    if let Some(n) = v.as_u64() {
        if n <= 1 << 53 {
            return Ok(n);
        }
        return Err("unsupported single-product count".into());
    }
    integer(v)
}

fn census(p: &V, triple: bool, r: u64) -> Result<Shapes> {
    let mut shapes = Shapes::new();
    let mut total = 0u128;
    for node in p["nodes"].as_array().ok_or("nodes")? {
        if node[1] != -1 {
            continue;
        }
        let width = nat(&node[0])?;
        let count = nat_or_str(&node[3])?;
        if !(1..=2048).contains(&width) || count == 0 || shapes.insert(width, count).is_some() {
            return Err("leaf shape".into());
        }
        let sites = if triple { 3 * width - 2 } else { 2 * width };
        total += sites as u128 * count as u128;
    }
    if total != r as u128 {
        return Err("leaf count mismatch".into());
    }
    Ok(shapes)
}

pub(super) fn saving(shapes: &Shapes, triple: bool) -> u64 {
    shapes
        .iter()
        .map(|(&w, &count)| count * if triple { 56 * w - 32 } else { 24 * w - 16 })
        .sum()
}
fn integer(v: &V) -> Result<u64> {
    v.as_str()
        .and_then(|s| s.parse().ok())
        .filter(|n| *n <= 1 << 53)
        .ok_or_else(|| "unsupported single-product count".into())
}
pub(super) fn price(req: &V, p: &V, sub: &V, m: &str, triple: bool, cfg: &PoolCfg) -> Result<V> {
    let leaf = &sub["submitted_phase_leaf"];
    let resources = &p["resources"];
    let q = nat(&resources["Q"])?;
    let internal = req["overflow"] == "shave";
    let sliced = req["sliced_add"] == true;
    let scratch_neg = req["scratch_negation"] == true;
    let (base, r) = if internal {
        (
            nat_or_str(&resources["base"])?,
            nat_or_str(&resources["counts"]["rotation"])?,
        )
    } else {
        (
            integer(&resources["base_T"])?,
            integer(&resources["rotations"])?,
        )
    };
    if q > 1 << 53 || r == 0 || r > 1 << 53 || base > 1 << 53 {
        return Err("product range".into());
    }
    let rates = Rates::new_in(cfg, &cfg.pool, r, Precision::Reference)?;
    let t = base as f64 + r as f64 * rates.fit;
    if !matches!(m, SIGNED | B2 | B3 | "cma") {
        let rate = rates.rate(m)?;
        let delta = r as f64 * (rate - rates.fit);
        return answer_in(
            cfg,
            q + u64::from(channel(m)),
            t + delta,
            m != RS,
            json!({"base_T":base,"rotations":r,"method":m,"rate":rate,"delta_T":delta,"measured_ancilla":channel(m)}),
            &cfg.pool,
            r,
        );
    }
    // Combined internal-borrow (`shave`) product shells.
    if internal {
        if m == B3 {
            // One B3 probe replaces each synthesised rotation; the probe is
            // measured and reset, one qubit live while it runs.
            let requested_atlas = AtlasRequest::parse_opt(sub["submitted_primitive"].get("atlas"))?;
            let (atlas, allowance) = b3_allowance_select(
                cfg,
                r,
                &cfg.pool,
                &BudgetRule::ACTIVE,
                requested_atlas,
            )
            .map_err(|refusal| refusal.refusal_text())?;
            let phase = b3_phase_t(r, atlas)?;
            let total = base.checked_add(phase).ok_or("B3 range")?;
            let atlas_doc = atlas_descriptor_json(atlas);
            let base_operands = (if triple { 3 } else { 2 }) * nat(&p["width"])?;
            let mut res = answer_in(
                cfg,
                q.max(base_operands + 1),
                total as f64,
                true,
                json!({
                    "method": B3, "overflow": "shave", "arithmetic_T": base, "phase_T": phase,
                    "sites": r, "per_site_expected_T": b3_per_site_t(atlas), "probe_qubits": 1,
                    "site_allowance": b3_site_allowance(atlas), "allowance": cfg.amount(&allowance),
                    "atlas": atlas_doc, "error_unit": "half_diamond", "t_kind": "expected_adaptive"
                }),
                &(&cfg.pool - &allowance),
                0,
            )?;
            res["primitive"] = json!({
                "backend": B3,
                "scope": if triple { "ptp" } else { "pp" },
                "atlas": atlas_doc,
                "sites": r,
                "phase_T": phase,
                "error_unit": "half_diamond"
            });
            return Ok(res);
        }
        if m == B2 {
            let half = &cfg.pool / 2u32;
            let bits = cfg.b2_width(r, &half)?;
            let slots = bits - 3;
            let phase = r.checked_mul(4 * slots + 1).ok_or("B2 range")?;
            let prep_allow = prep_t_in(cfg, bits, &half, RS)?;
            let base_operands = (if triple { 3 } else { 2 }) * nat(&p["width"])?;
            let qubits = slots + q.max(base_operands + slots);
            if let Some(prep) = data::pinned_b2_prep(&cfg.delta_num, &cfg.delta_den, bits) {
                if prep as f64 > prep_allow {
                    return Err("B2 preparation above allowance".into());
                }
                let total = base
                    .checked_add(phase)
                    .and_then(|v| v.checked_add(prep))
                    .ok_or("B2 range")?;
                if total > 1 << 53 {
                    return Err("B2 total beyond exact integer range".into());
                }
                return answer_in(
                    cfg,
                    qubits,
                    total as f64,
                    false,
                    json!({
                        "method": B2, "overflow": "shave", "arithmetic_T": base, "phase_T": phase,
                        "sites": r, "prep_T": prep, "bits": bits, "resident": slots, "carries": slots,
                        "words_sha256": data::WORDS,
                        "preparation": "T recounted from pinned words, resolutions 4 through b",
                        "prep_budget": cfg.half_pool_str, "rounding_share": cfg.half_pool_str
                    }),
                    &N::zero(),
                    0,
                );
            }
            // No pinned words at this delta: the preparation is charged at its
            // Ross-Selinger allowance, rounded up once to a whole T count.
            let prep = whole_prep_t(prep_allow)?;
            let total = base
                .checked_add(phase)
                .and_then(|v| v.checked_add(prep))
                .filter(|v| *v <= 1 << 53)
                .ok_or("B2 total beyond exact integer range")?;
            return answer_in(
                cfg,
                qubits,
                total as f64,
                false,
                json!({
                    "method": B2, "overflow": "shave", "arithmetic_T": base, "phase_T": phase,
                    "sites": r, "prep_T": prep, "bits": bits, "resident": slots, "carries": slots,
                    "preparation": "Ross-Selinger preparation allowance rounded up, resolutions 4 through b",
                    "prep_budget": cfg.half_pool_str, "rounding_share": cfg.half_pool_str
                }),
                &N::zero(),
                0,
            );
        }
        if m == SIGNED {
            // No price lives here: the one shave walk has already built the
            // signed shell at every grid leaf and charged it, and `resources`
            // carries that circuit's base T, rotations and qubits. This reports
            // them; a `resources` without the walk's evidence is refused rather
            // than charged as if the selection changed nothing.
            let walk = &resources["signed_shell"];
            let extra = walk["extra_Q"].as_u64().ok_or("missing signed shell walk")?;
            return answer_in(
                cfg,
                q,
                t,
                false,
                json!({
                    "method": m, "overflow": "shave", "shell_saving_T": 0,
                    "base_T": base, "extra_Q": extra, "rotations": r, "rate": rates.fit,
                    "leaf_need": walk["leaf_need"], "adder_need": walk["adder_need"],
                    "leaf_calls": walk["leaf_calls"], "leaf_census": walk["leaf_census"],
                    "walk": walk["walk"], "surcharges": walk["surcharges"]
                }),
                &cfg.pool,
                r,
            );
        }
        return cma::price_shave(req, p, leaf, triple, cfg);
    }

    let shapes = census(p, triple, r)?;
    let layout = Layout::read(req, p, triple, &shapes)?;
    if m == "cma" {
        return cma::price(base, shapes, layout, leaf, triple, cfg);
    }
    let saved = saving(&shapes, triple);
    let arithmetic = base.checked_sub(saved).ok_or("shell savings exceed base")?;
    if m == SIGNED {
        // Q already holds the product leaf (`tariffs::leaf_need`); the shell
        // holds its own need instead, so charge only where it is larger, and
        // on a triple leaf where it is smaller (`signed_triple_need` vs
        // `triple_need`), credit the difference.
        let new_peak = layout.peak(|w| leaf_need(w, triple, true));
        let old_peak = layout.peak(|w| leaf_need(w, triple, false));
        let extra = new_peak.saturating_sub(old_peak);
        let saved_q = old_peak.saturating_sub(new_peak);
        let leaf_items: Vec<V> = shapes
            .iter()
            .map(|(&w, &count)| {
                let shape = if triple { vec![w, w, w] } else { vec![w, w] };
                let shell_t = if triple { 48 * w * w } else { 16 * w * w };
                let saving_t = if triple { 56 * w - 32 } else { 24 * w - 16 };
                let pk = leaf_need(w, triple, true);
                let plain_pk = leaf_need(w, triple, false);
                json!({
                    "shape": shape,
                    "form": "signed_product",
                    "count": count,
                    "t_exact": format!("{shell_t}/1"),
                    "board_t": shell_t + saving_t,
                    "peak": pk,
                    "charge": pk.saturating_sub(plain_pk),
                })
            })
            .collect();
        return answer_in(
            cfg,
            (q + extra).saturating_sub(saved_q),
            t - saved as f64,
            false,
            json!({
                "method": m, "shapes": shapes, "shell_saving_T": saved, "base_T": base,
                "extra_Q": extra, "rotations": r, "rate": rates.fit,
                "sliced_add": sliced, "scratch_negation": scratch_neg,
                "leaf_items": leaf_items
            }),
            &cfg.pool,
            r,
        );
    }
    if m == B3 {
        // Every signed-product leaf rotation (2w per PP leaf, 3w-2 per PTP
        // leaf) is one B3 probe. The probe holds one qubit beside the leaf's
        // product register while it runs and is reset after; nothing stays
        // resident.
        let requested_atlas = AtlasRequest::parse_opt(sub["submitted_primitive"].get("atlas"))?;
        let (atlas, allowance) = b3_allowance_select(
            cfg,
            r,
            &cfg.pool,
            &BudgetRule::ACTIVE,
            requested_atlas,
        )
        .map_err(|refusal| refusal.refusal_text())?;
        let phase = b3_phase_t(r, atlas)?;
        let peak = |s| {
            layout.peak(|w| {
                if triple {
                    triple_need(w).max(5 * w + s)
                } else {
                    product_need(w, w).max(2 * w + s)
                }
            })
        };
        let qubits = q + peak(1).saturating_sub(peak(0));
        let total = arithmetic.checked_add(phase).ok_or("B3 range")?;
        let atlas_doc = atlas_descriptor_json(atlas);
        let mut res = answer_in(
            cfg,
            qubits,
            total as f64,
            true,
            json!({
                "method": B3, "arithmetic_T": arithmetic, "phase_T": phase, "sites": r,
                "per_site_expected_T": b3_per_site_t(atlas), "probe_qubits": 1,
                "site_allowance": b3_site_allowance(atlas), "allowance": cfg.amount(&allowance),
                "atlas": atlas_doc, "leaf_saving_T": saved, "error_unit": "half_diamond",
                "t_kind": "expected_adaptive", "sliced_add": sliced, "scratch_negation": scratch_neg
            }),
            &(&cfg.pool - &allowance),
            0,
        )?;
        res["primitive"] = json!({
            "backend": B3,
            "scope": if triple { "ptp" } else { "pp" },
            "atlas": atlas_doc,
            "sites": r,
            "phase_T": phase,
            "error_unit": "half_diamond"
        });
        return Ok(res);
    }
    let half = &cfg.pool / 2u32;
    let bits = cfg.b2_width(r, &half)?;
    let slots = bits - 3;
    let phase = r.checked_mul(4 * slots + 1).ok_or("B2 range")?;
    let peak = |s| {
        layout.peak(|w| {
            // The product leaf circuit, then its product register (p1 and p2
            // for PTP) while the s-bit gradient add runs.
            if triple {
                triple_need(w).max(5 * w + s)
            } else {
                product_need(w, w).max(2 * w + s)
            }
        })
    };
    let qubits = if triple {
        // Q already holds the PTP leaf; charge the gradient slots and any
        // excess of the gradient add over the leaf.
        q + slots + peak(slots).saturating_sub(peak(0))
    } else {
        layout.registers + slots + peak(slots)
    };
    let prep_allow = prep_t_in(cfg, bits, &half, RS)?;
    if let Some(prep) = data::pinned_b2_prep(&cfg.delta_num, &cfg.delta_den, bits) {
        if prep as f64 > prep_allow {
            return Err("B2 preparation above allowance".into());
        }
        let total = arithmetic
            .checked_add(phase)
            .and_then(|v| v.checked_add(prep))
            .ok_or("B2 range")?;
        if total > 1 << 53 {
            return Err("B2 total beyond exact integer range".into());
        }
        return answer_in(
            cfg,
            qubits,
            total as f64,
            false,
            json!({
                "method": B2, "arithmetic_T": arithmetic, "phase_T": phase, "sites": r,
                "prep_T": prep, "bits": bits, "resident": slots, "words_sha256": data::WORDS,
                "preparation": "T recounted from pinned words, resolutions 4 through b",
                "prep_budget": cfg.half_pool_str, "rounding_share": cfg.half_pool_str,
                "sliced_add": sliced, "scratch_negation": scratch_neg
            }),
            &N::zero(),
            0,
        );
    }
    // No pinned words at this delta: the preparation is charged at its
    // Ross-Selinger allowance, rounded up once to a whole T count.
    let prep = whole_prep_t(prep_allow)?;
    let total = arithmetic
        .checked_add(phase)
        .and_then(|v| v.checked_add(prep))
        .filter(|v| *v <= 1 << 53)
        .ok_or("B2 total beyond exact integer range")?;
    answer_in(
        cfg,
        qubits,
        total as f64,
        false,
        json!({
            "method": B2, "arithmetic_T": arithmetic, "phase_T": phase, "sites": r,
            "prep_T": prep, "bits": bits, "resident": slots,
            "preparation": "Ross-Selinger preparation allowance rounded up, resolutions 4 through b",
            "prep_budget": cfg.half_pool_str, "rounding_share": cfg.half_pool_str,
            "sliced_add": sliced, "scratch_negation": scratch_neg
        }),
        &N::zero(),
        0,
    )
}

/// A preparation allowance (a Ross-Selinger fit, in T) as the whole T count a
/// circuit record carries: rounded up once, never down.
fn whole_prep_t(allowance: f64) -> Result<u64> {
    if !(allowance.is_finite() && allowance >= 0.0 && allowance < (1u64 << 53) as f64) {
        return Err("B2 preparation range".into());
    }
    Ok(allowance.ceil() as u64)
}
