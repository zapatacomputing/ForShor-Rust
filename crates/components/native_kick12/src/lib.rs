//! #397 selective grow kicks on an already validated I1 assembly. The original
//! Ross–Selinger fit screens replacements; the caller prices the new census.
#![forbid(unsafe_code)]

mod grow;
pub mod instance;
mod screen;
mod table;
mod weight;

use census_budget::Budget;
use grow::{charge, Call};
use num_bigint::BigUint;
use num_traits::One;
use screen::{Counts, Test};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

type Result<T> = std::result::Result<T, String>;

fn integer(v: &Value) -> Result<u64> {
    v.as_u64().ok_or_else(|| "expected integer".into())
}

fn decimal(v: &Value) -> Result<u64> {
    let text = v.as_str().ok_or("expected decimal string")?;
    let n = text.parse::<u64>().map_err(|_| "count range")?;
    if n.to_string() != text {
        return Err("noncanonical count".into());
    }
    Ok(n)
}

fn product(a: u64, b: u64) -> Result<u64> {
    a.checked_mul(b).ok_or_else(|| "count overflow".into())
}

fn index(parts: &[Value], role: &str) -> Result<usize> {
    let mut matches = parts.iter().enumerate().filter(|(_, p)| p["role"] == role);
    let (i, _) = matches.next().ok_or_else(|| format!("missing {role}"))?;
    if matches.next().is_some() {
        return Err(format!("duplicate {role}"));
    }
    Ok(i)
}

struct Geometry {
    n: u64,
    work: u64,
    rounds: u64,
}

impl Geometry {
    fn read(parts: &[Value]) -> Result<Self> {
        let p = &parts[index(parts, "step1")?];
        let n = integer(&p["reference"]["xw"])?
            .checked_sub(1).ok_or("data width")?;
        let work = integer(&p["reference"]["zw"])?
            .checked_sub(1).ok_or("work width")?;
        let rounds = integer(&p["count"])?;
        if !(2..=u64::from(forshor_schema::geometry::MAX_N)).contains(&n) || work <= n || work > forshor_schema::geometry::limits::MAX_SCRATCH_WIDTH || !(1..=1 << 20).contains(&rounds) {
            return Err("unsupported kick geometry".into());
        }
        Ok(Self { n, work, rounds })
    }

    /// The widest register of a step's product.
    fn width(&self, step: u8) -> u64 {
        let (n, w) = (self.n, self.work);
        if step == 4 { n + w + 4 } else { w + 1 }
    }

    // Replay the selected expansion, never the merely proposed square.
    fn expansion(&self, step: u8, request: &Value, part: &Value) -> Result<Call> {
        let r = &part["reference"];
        if r["kernel"] != "grow"
            || request["overflow"] != "grow"
            || request["exact_widths"] != true
            || request["scratch_negation"] != false
            || request.get("sliced_add").is_some()
        {
            return Err("kicks require a normalized exact grow PhaseProduct".into());
        }
        let bytes = serde_json::to_vec(request).map_err(|e| e.to_string())?;
        if bytes.len() > 2 * 1024 * 1024 || r["request_sha256"] != format!("{:x}", Sha256::digest(bytes)) {
            return Err("grow program binding".into());
        }
        let (n, w, m) = (self.n, self.work, self.rounds);
        let (x, z, calls, scale) = match step {
            1 => (n + 1, w + 1, m, None),
            5 => (n + 2, w + 1, m, None),
            2 => (w + 1, n + 2, m, Some(w + n + 1)),
            4 => (w + 1, n + w + 4, 2 * m, Some(n + w + 3)),
            _ => return Err("unknown step".into()),
        };
        if r["xw"] != x || r["zw"] != z || r["controlled"] != scale.is_none() || part["count"] != calls {
            return Err("product geometry mismatch".into());
        }
        let floor = integer(&r["nominal_extra"])?.max(integer(&r["selected_extra"])?);
        if part["phase_extra"] != floor {
            return Err("product workspace floor".into());
        }
        let [sub] = r["expansion"].as_array().ok_or("missing expansion")?.as_slice() else {
            return Err("expected one grouped expansion".into());
        };
        let narrow = x.min(z);
        let wide = x.max(z);
        let (sx, sz, copies) = match r["placement"].as_str() {
            Some("rectangle") => (x, z, 1),
            Some("balanced") if x != z => {
                let count = if 2 * wide <= 3 * narrow { 1 } else { wide.div_ceil(narrow) };
                let side = narrow.max(wide - (count - 1) * (narrow - 1));
                if r["candidate"]["side"] != side || r["candidate"]["copies"] != count {
                    return Err("balanced candidate mismatch".into());
                }
                (side, side, count)
            }
            _ => return Err("unsupported placement".into()),
        };
        if sx + sz > forshor_schema::geometry::limits::MAX_LEAF_WIDTH || sub["xw"] != sx || sub["zw"] != sz || sub["count"] != copies {
            return Err("selected expansion dimensions".into());
        }
        for key in ["base_T", "rotations"] {
            let unit = product(integer(&sub[key])?, copies)?;
            if decimal(&part["per_call"][key])? != unit || decimal(&part[key])? != product(unit, calls)? {
                return Err(format!("selected expansion {key} mismatch"));
            }
        }
        let sites = decimal(&part["per_call"]["rotations"])?;
        let shifts = (0..copies).map(|i| i * (narrow - 1)).collect();
        Ok(Call { x: sx, z: sz, shifts, sites, scale })
    }
}

fn adjusted(base: u64, sites: u64, terms: &Counts, controlled: bool) -> Result<(u64, u64)> {
    let after_shell = base.checked_sub(terms.saving).ok_or("shell credit")?;
    if controlled && after_shell < 4 * sites {
        return Err("lost control charge".into());
    }
    let base = after_shell.checked_add(terms.charge).ok_or("kick charge")?;
    let kept = sites.checked_sub(terms.identities + terms.kicks).ok_or("kick sites")?;
    Ok((base, kept))
}

fn charges((base, sites): (u64, u64)) -> Value {
    json!({"base_T": base.to_string(), "rotations": sites.to_string()})
}

// A controlled product can have a different cost at every exponent bit. An
// inhomogeneous part is a single batch, not a rounded average times m.
fn replace(part: &mut Value, rows: &[Counts], controlled: bool) -> Result<(Counts, Value)> {
    let calls = integer(&part["count"])?;
    let unit_base = decimal(&part["per_call"]["base_T"])?;
    let unit_sites = decimal(&part["per_call"]["rotations"])?;
    let repeat = if controlled { 1 } else { calls };
    if product(rows.len() as u64, repeat)? != calls {
        return Err("round multiplicity".into());
    }
    let mut sum = Counts::default();
    let mut costs = Vec::with_capacity(rows.len());
    for row in rows {
        costs.push(adjusted(unit_base, unit_sites, row, controlled)?);
        sum.add(row, repeat);
    }
    let (base, kept) = adjusted(decimal(&part["base_T"])?, decimal(&part["rotations"])?, &sum, controlled)?;
    part["base_T"] = json!(base.to_string());
    part["rotations"] = json!(kept.to_string());
    let mut evidence = json!({
        "calls": calls, "controlled": controlled, "bitsPerCall": unit_sites,
        "retainedControlT": if controlled { 4 * unit_sites * calls } else { 0 },
        "identityTurns": sum.identities, "exactShortTurns": sum.exact,
        "nearGridKicks": sum.kicks - sum.exact, "nonzeroUnderflow": sum.underflow,
        "kicks": sum.kicks, "keptRotations": kept, "kickingLeaves": sum.kicking_leaves,
        "widestKickBits": sum.gradient, "widestLeaf": sum.widest,
        "kickT": sum.charge, "shellDeltaT": -(sum.saving as i64), "deviation": sum.deviation
    });
    if costs.iter().all(|c| *c == costs[0]) {
        part["per_call"] = charges(costs[0]);
    } else {
        part["count"] = json!(1);
        part["per_call"] = charges((base, kept));
        part["reference"]["calls_per_batch"] = json!(calls);
        evidence["by_exponent_bit_base_T_rotations"] = json!(costs);
    }
    Ok((sum, evidence))
}

fn workspace(terms: &Counts, gradient: u64, controlled: bool) -> u64 {
    if terms.kicks == 0 {
        return 0;
    }
    let (bits, right) = terms.widest;
    let shift = if controlled { bits + gradient - 1 } else { gradient.saturating_sub(2) };
    bits + (2 * right + 1).max(shift)
}

fn baseline(parts: &[Value], total_rotations: u64) -> Result<(f64, f64)> {
    let mut count = 0u64;
    for part in parts {
        if part["role"] == "preparation" {
            return Err("existing preparation".into());
        }
        count = count.checked_add(decimal(&part["rotations"])?).ok_or("rotation overflow")?;
    }
    if count != total_rotations || count == 0 || count > (1u64 << 53) / 400 {
        return Err("original shot rotation census".into());
    }
    let eps = 0.005 / count as f64;
    let rate = (3.075 * (1.0 / eps).log2() + 0.86).max(1.0);
    Ok((eps, rate))
}

/// Transform selected grow products of one validated, unsynthesized shot.
/// `total_rotations` must sum the original parts (including any feedback).
/// See README.md for instance binding, workspace and error-pool obligations.
pub fn apply(
    roles: &Value,
    ledger: &Value,
    choices: &Value,
    total_rotations: u64,
) -> Result<Value> {
    let choices = choices.as_object().filter(|m| !m.is_empty()).ok_or("expected kick selections")?;
    if choices.keys().any(|k| !matches!(k.as_str(), "step1" | "step2" | "step4" | "step5")) {
        return Err("unsupported kick role".into());
    }
    let mut parts = ledger["parts"].as_array().ok_or("assembly parts")?.clone();
    let (eps, rate) = baseline(&parts, total_rotations)?;
    let geometry = Geometry::read(&parts)?;
    let needs_base = choices.contains_key("step1") || choices.contains_key("step5");
    let (modulus, base, multi_schedule) = if let Some(bs) = ledger.get("bases") {
        let (m, b) = instance::bind(ledger, geometry.n, true)?;
        let raw_n = ledger.get("modulus").and_then(Value::as_str).and_then(|s| s.parse::<BigUint>().ok()).unwrap_or_else(|| m.clone());
        let sched = forshor_schema::parse_bases(raw_n, bs)?;
        if sched.total_rounds() != geometry.rounds {
            return Err("kick multi-generator round mismatch".into());
        }
        (m, b, None)
    } else {
        let (m, b) = instance::bind(ledger, geometry.n, needs_base)?;
        (m, b, None)
    };
    if needs_base && geometry.rounds > forshor_schema::geometry::limits::MAX_SHIFT {
        return Err("controlled round limit".into());
    }
    let mut steps = json!({});
    let mut sum = Counts::default();
    let mut windows = Vec::new();
    for (step, role) in [(1, "step1"), (5, "step5"), (2, "step2"), (4, "step4")] {
        let Some(choice) = choices.get(role) else { continue };
        if choice.as_object().is_none_or(|m| m.len() != 1) {
            return Err(format!("{role}: expected only max_gradient_bits"));
        }
        let cap = u32::try_from(integer(&choice["max_gradient_bits"])?).map_err(|_| "kick cap")?;
        let test = Test::new(eps, rate, cap)?;
        let i = index(&parts, role)?;
        let part = &mut parts[i];
        let request = &roles[role];
        let call = geometry.expansion(step, request, part).map_err(|e| format!("{role}: {e}"))?;
        let controlled = call.scale.is_none();
        let scale = call.scale;
        let shifts = call.shifts.clone();
        // The census of this step: the sites of one call, screened at every
        // round multiplier (one for an uncontrolled product), at the step's
        // widest register.
        let rounds = if controlled { geometry.rounds } else { 1 };
        let cap = census_budget::census_cap(call.sites, rounds, geometry.width(step)).unwrap_or(u128::MAX);
        let (leaves, mut budget) = grow::enumerate(request, call, &modulus, Budget::new(cap))?;
        let rows = if controlled {
            // One round multiplier each, then one leaf screened at one round.
            charge(&mut budget, u128::from(rounds))?;
            let multipliers = if let Some(sched) = &multi_schedule {
                instance::multipliers_schedule(sched, step)?
            } else {
                instance::multipliers(
                    base.as_ref().ok_or("missing base")?, &modulus, step, geometry.rounds as usize,
                )?
            };
            charge(&mut budget, leaves.len() as u128 * multipliers.len() as u128)?;
            screen::accumulate(&leaves, &multipliers, &modulus, &test)?
        } else {
            charge(&mut budget, leaves.len() as u128)?;
            screen::accumulate(&leaves, &[BigUint::one()], &BigUint::one(), &test)?
        };
        let (terms, mut evidence) = replace(part, &rows, controlled)?;
        evidence["maxGradientBits"] = json!(cap);
        evidence["leavesPerCall"] = json!(leaves.iter().map(|p| p.4).sum::<u64>());
        evidence["block_shifts"] = json!(shifts);
        evidence["dyadic_exponent"] = json!(scale);
        evidence["placement"] = part["reference"]["placement"].clone();
        steps[role] = evidence;
        sum.add(&terms, 1);
        windows.push((i, role, controlled, terms));
    }

    let g = u64::from(sum.gradient);
    let original_live = integer(&ledger["live_extra"])?;
    let mut live = original_live;
    let disjoint = integer(&ledger["disjoint_extra"])?;
    let mut serial = 0;
    for (i, role, controlled, terms) in windows {
        let floor = integer(&parts[i]["phase_extra"])?;
        if floor > original_live || original_live > disjoint {
            return Err("invalid workspace floor".into());
        }
        let extra = workspace(&terms, g, controlled);
        let peak = floor.checked_add(extra).ok_or("workspace overflow")?;
        steps[role]["phase_floor"] = json!(floor);
        steps[role]["workspace"] = json!(extra);
        parts[i]["phase_extra"] = json!(peak);
        live = live.max(peak);
        serial = serial.max(extra);
    }
    // A disjoint scratch window after all static capacity, shared between
    // serial calls. The live model instead takes the peak over active calls.
    let extra_q = serial + g;
    disjoint.checked_add(extra_q).ok_or("disjoint overflow")?;
    let total_live_extra = live.checked_add(g).ok_or("live overflow")?;
    let prep = g.saturating_sub(3);
    let prep_t = u64::from(g >= 3);
    if prep_t != 0 {
        parts.push(json!({
            "role": "preparation", "count": 1, "base_T": "1", "rotations": prep.to_string(),
            "per_call": charges((prep_t, prep)), "phase_extra": 0,
            "reference": {"kernel": "fresh_gradient", "gradient_bits": g}
        }));
    }
    let removed = sum.identities + sum.kicks;
    let kept = total_rotations.checked_sub(removed).ok_or("removed rotation overflow")?;
    let historical = removed as f64 * eps - sum.deviation;
    if !historical.is_finite() || historical < 0.0 || (prep > 0 && historical == 0.0) {
        return Err("insufficient reference preparation allowance".into());
    }
    // 2 sin(pi d) <= (710/113) d. Sum rounded-up turn distances before
    // converting to ppb once; this also covers nonzero binary64 underflow.
    let ppb = sum.upper.checked_mul(710_000_000_000).ok_or("deviation overflow")?
        .div_ceil(113u128 << 96);
    let mut inst = json!({
        "modulus": modulus.to_string(), "base": base.map(|n| n.to_string()),
        "source": if ledger.get("modulus").is_none() { "#397" } else { "explicit" }
    });
    if let Some(bs) = ledger.get("bases") {
        inst["bases"] = bs.clone();
    }
    Ok(json!({
        "parts": parts, "extra_q": extra_q, "total_live_extra": total_live_extra,
        "evidence": {
            "rule": "#397 selective grow kicks; logical model only",
            "instance": inst,
            "steps": steps, "original_rotations": total_rotations, "residual_rotations": kept,
            "priced_rotations": kept + prep, "eligibility_method": "ross_selinger",
            "eligibility_rate": rate, "eligibility_epsilon": eps, "gradient_bits": g,
            "preparation_rotations": prep, "preparation_base_T": prep_t,
            "serial_extra": serial, "disjoint_floor": disjoint, "kicks": sum.kicks,
            "identities": sum.identities, "kick_T": sum.charge, "shell_credit_T": sum.saving,
            "deviation": sum.deviation, "deviation_ppb_ceil": ppb,
            "budget": {
                "reference_pool": 0.005, "reference_prep_budget": if prep > 0 { historical } else { 0.0 },
                "distance_upper_units_2neg96": sum.upper.to_string(),
                "obligation": "Reserve deviation_ppb_ceil once in addition to the priced residual and preparation synthesis error; reference allowances are comparison only."
            }
        }
    }))
}
