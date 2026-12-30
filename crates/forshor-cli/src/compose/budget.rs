//! One operator-error pool per run. A named share reserves part of the pool;
//! unreserved sites use a uniform tolerance across their remaining occurrences.
use crate::json::{Object, Result};
use crate::size::algebra::{nat, Charge};
use num_bigint::BigUint as Nat;
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value};
use std::collections::BTreeMap;

const BILLION: u64 = 1_000_000_000;

pub fn ppb(input: &Value) -> Result<u64> {
    input.as_u64().filter(|n| *n <= BILLION).ok_or("ppb_range")
}

fn selector(key: &str, sites: &[&str]) -> Result<()> {
    if sites.contains(&key) {
        Ok(())
    } else {
        Err("inactive_synthesis_role")
    }
}

/// The default rotation pool, delta / 2 at delta = 1e-2 (the board's budget).
pub(super) const DEFAULT_POOL_PPB: u64 = 5_000_000;

pub struct Budget {
    strict: bool,
    pool: u64,
    free: u64,
    pub limit: Option<u64>,
    methods: BTreeMap<String, String>,
    shares: BTreeMap<String, u64>,
}

pub struct Settlement {
    pub charge: Charge,
    pub allowance: u64,
    pub ancilla: bool,
    pub evidence: Value,
    pub rotation_price: Option<Value>,
}

fn ppb_to_digits60(ppb_val: u64) -> [u8; 60] {
    // Convert integer ppb in [1, 10^9 - 1] to exact 60-digit 10^-60 representation:
    // ppb * 10^-9 occupies digits[0..9] (10^-1 through 10^-9).
    let mut digits = [0u8; 60];
    let mut v = ppb_val;
    for pos in (0..9).rev() {
        digits[pos] = (v % 10) as u8;
        v /= 10;
    }
    digits
}

impl Budget {
    pub fn parse(msg: &Object, sites: &[&str], fixed_ppb: u64) -> Result<Self> {
        let pool = msg
            .get("pool_ppb")
            .map(ppb)
            .transpose()?
            .unwrap_or(DEFAULT_POOL_PPB);
        if pool == 0 || pool == BILLION {
            return Err("pool_range");
        }
        let pool_digits = ppb_to_digits60(pool);
        if !exact_budget::check_pool(&pool_digits) {
            return Err("pool_range");
        }
        let limit = msg.get("limit_ppb").map(ppb).transpose()?;
        let mut used = 0;
        let mut shares = BTreeMap::new();
        let mut share_terms: Vec<Vec<u8>> = Vec::new();
        if let Some(input) = msg.get("shares_ppb") {
            for (key, value) in input.as_object().ok_or("shares_object")? {
                selector(key, sites)?;
                let amount = ppb(value)?;
                if amount == 0 {
                    return Err("zero_share");
                }
                used =
                    native_guards::error_fits(used, amount, pool).ok_or("oversubscribed_pool")?;
                share_terms.push(ppb_to_digits60(amount).to_vec());
                shares.insert(key.clone(), amount);
            }
        }
        // Verus exact 60-digit pool check when strict residual remains (`used < pool`).
        if used < pool && !share_terms.is_empty() {
            if exact_budget::allocate_from(&pool_digits, &share_terms).is_none() {
                return Err("oversubscribed_pool");
            }
        }
        let mut methods = BTreeMap::new();
        if let Some(input) = msg.get("synthesis") {
            for (key, value) in input.as_object().ok_or("method_object")? {
                if key != "default" {
                    selector(key, sites)?;
                }
                let method = value.as_str().ok_or("synthesis_method")?;
                if !matches!(
                    method,
                    "ross_selinger" | "fallback" | "mixed_fallback" | "direct"
                ) {
                    return Err("synthesis_method");
                }
                methods.insert(key.clone(), method.to_owned());
            }
        }
        let is_hrs = msg.contains_key("comparator");
        let hrs_cuts = msg
            .get("comparator")
            .and_then(|c| c.get("cuts"))
            .and_then(Value::as_object);
        let role_has_hrs_cut = |site: &str| -> bool {
            let Some(cuts) = hrs_cuts else { return false };
            match site {
                "work" => cuts.contains_key("t1") || cuts.contains_key("t5"),
                "data" => cuts.contains_key("t2"),
                "scratch" => ["wide", "carry", "accum", "low"]
                    .iter()
                    .any(|k| cuts.contains_key(*k)),
                _ => false,
            }
        };
        let is_quotient = msg
            .get("multiplier")
            .and_then(|v| super::extended::MultiplierSpec::parse(v).ok())
            .is_some_and(|m| m.is_quotient_stream());
        let global_prim_elim = msg.contains_key("primitive")
            || msg.get("leaf").is_some_and(|l| {
                l["form"] == "uniform"
                    || l["form"] == "load_free_leaf_p"
                    || (l["form"] == "cma" && l.get("max_leaf_bits").is_none())
            });
        // Only untransformed body sites are guaranteed to retain rotations.
        // Final membership and unused reserves are checked on the priced ledger.
        let mut body_funded = true;
        let mut default_possible = false;
        for &site in sites {
            let phase = msg.get("transforms");
            let cat = phase.and_then(|p| p["catalytic"].get(site));
            let kick = phase.is_some_and(|p| p["selective_kick"].get(site).is_some());
            let driver = msg.get("fourier").and_then(|p| {
                p.get(site)
                    .or_else(|| (is_hrs && site == "scratch").then(|| p.get("comparator")).flatten())
            });
            let hrs_scratch = is_hrs && site == "scratch";
            let has_cut = is_hrs && role_has_hrs_cut(site);
            let eliminated = (is_quotient && site == "scratch")
                || cat.is_some_and(|c| c.get("max_leaf_bits").is_none())
                || (!hrs_scratch
                    && !has_cut
                    && driver.is_some_and(|d| {
                        d["backend"] == "catalytic"
                            || (d["choice"] == "classic"
                                && d["m"].as_u64().is_some_and(|n| n <= 3))
                            || (d["choice"] == "directCT" && d["t"] == 1)
                    }));
            if eliminated {
                if shares.contains_key(site) {
                    return Err("unused_share");
                }
                if methods.contains_key(site) {
                    return Err("inactive_synthesis_role");
                }
                continue;
            }
            default_possible |= !methods.contains_key(site);
            let retained = driver.is_none_or(|d| {
                d["choice"] == "exact"
                    || d["choice"] == "arithmeticCT"
                    || (d["backend"] == "ross_selinger" && d["target"] == "exact")
            });
            let mandatory = matches!(
                site,
                "own"
                    | "fourier_prep"
                    | "catalyst"
                    | "primitive_prep"
                    | "cma_prep"
                    | "load_free_prep"
            ) || (!global_prim_elim
                && super::BODY.contains(&site)
                && retained
                && cat.is_none()
                && !kick);
            if mandatory && !shares.contains_key(site) {
                body_funded = false;
            }
        }
        if msg.contains_key("contract_version")
            && methods.contains_key("default")
            && !default_possible
        {
            return Err("inactive_synthesis_default");
        }
        if used == pool && !body_funded {
            return Err("unfunded_rotations");
        }
        let least = if body_funded { used } else { pool };
        if limit.is_some_and(|v| native_guards::error_fits(least, fixed_ppb, v).is_none()) {
            return Err("error_limit");
        }
        Ok(Self {
            strict: msg.contains_key("contract_version"),
            pool,
            free: pool - used,
            limit,
            methods,
            shares,
        })
    }

    pub(super) fn pool(&self) -> u64 {
        self.pool
    }

    /// The most the transform reservations may total and keep the run's
    /// combined ceiling (rotation pool + reservations + IQFT + preparations)
    /// within `limit_ppb`, or strictly below the default delta / 2. Only an
    /// engine-chosen width (the B2 gradient) is sized against it.
    pub(super) fn reservable(&self, outside_ppb: u64) -> u64 {
        self.limit
            .unwrap_or(DEFAULT_POOL_PPB - 1)
            .saturating_sub(self.pool)
            .saturating_sub(outside_ppb)
    }

    pub(super) fn method(&self, role: &str) -> &str {
        self.methods
            .get(role)
            .or_else(|| self.methods.get("default"))
            .map(String::as_str)
            .unwrap_or("ross_selinger")
    }

    pub fn plan(&self, sites: &[&str]) -> Value {
        let mut resolved = json!({});
        for &site in sites {
            resolved[site] = json!({"method":self.method(site),"explicit_share_ppb":self.shares.get(site),
                "tolerance_pool":if self.shares.contains_key(site){site}else{"shared"}});
        }
        json!({"roles":resolved,"pool_ppb":self.pool,"shared_ppb":self.free,"limit_ppb":self.limit,
            "metric":"per-occurrence aligned operator norm on normalized joint states, or a separately justified event-loss transfer for channels",
            "checks_at_binding":"actual multiplicity, zero-use shares, direct grid, Fourier error and joint cap"})
    }

    pub fn settle(&self, parts: &[Value]) -> Result<Settlement> {
    let is_exp_role = |r: &str| {
        r == "exponent"
            || r.strip_prefix("exponent_")
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
    };
    fn resolve_share<'a>(shares: &BTreeMap<String, u64>, r: &'a str, is_exp: bool) -> Option<&'a str> {
        if shares.contains_key(r) {
            Some(r)
        } else if is_exp && shares.contains_key("exponent") {
            Some("exponent")
        } else {
            None
        }
    }
    let mut rotations = BTreeMap::new();
    let mut part_methods: BTreeMap<&str, &str> = BTreeMap::new();
    let mut unpooled_refs: Vec<&Value> = Vec::new();
    let mut pooled_refs: Vec<&Value> = Vec::new();
    for part in parts {
        let role = part["role"].as_str().ok_or("ledger_role")?;
        let _ = nat(&part["base_T"])?;
        let r = nat(&part["rotations"])?;
        let has_share = resolve_share(&self.shares, role, is_exp_role(role)).is_some();
        if has_share {
            unpooled_refs.push(part);
        } else {
            pooled_refs.push(part);
        }
        if r.is_zero() {
            if self.shares.contains_key(role) {
                return Err("unused_share");
            }
            continue;
        }
        if let Some(m) = part["reference"]
            .get("cma_rest_method")
            .or_else(|| part["reference"].get("leaf_rotation_method"))
            .and_then(Value::as_str)
        {
            part_methods.insert(role, m);
        }
        if rotations.insert(role, r).is_some() {
            return Err("duplicate_ledger_role");
        }
    }
    let all_refs: Vec<&Value> = parts.iter().collect();
    let (total_base, total_rot) = match crate::design::price_full::part_totals(&all_refs) {
        Ok(totals) => totals,
        Err(e) if crate::design::price_full::ledger_may_answer(&e) => {
            legacy_compose_part_sums(parts)?
        }
        Err(e) => return Err(crate::design::price_full::price_refusal(&e)),
    };
    let (_, pooled) = match crate::design::price_full::part_totals(&pooled_refs) {
        Ok(totals) => totals,
        Err(e) if crate::design::price_full::ledger_may_answer(&e) => {
            let mut s = Nat::zero();
            for p in &pooled_refs {
                s += nat(&p["rotations"])?;
            }
            (Nat::zero(), s)
        }
        Err(e) => return Err(crate::design::price_full::price_refusal(&e)),
    };
    let _ = unpooled_refs;
    let total = Charge {
        base: total_base,
        rotations: total_rot,
    };
    if self.shares.keys().any(|role| {
        !rotations.contains_key(role.as_str())
            && !(role == "exponent" && rotations.keys().any(|k| is_exp_role(k)))
    }) {
        return Err("unused_share");
    }
    if self.strict
        && self.methods.keys().any(|key| {
            key != "default"
                && !rotations.contains_key(key.as_str())
                && !(key == "exponent" && rotations.keys().any(|k| is_exp_role(k)))
        })
    {
        return Err("inactive_synthesis_role");
    }
    if self.strict
        && self.methods.contains_key("default")
        && rotations.keys().all(|role| {
            self.methods.contains_key(*role)
                || (is_exp_role(role) && self.methods.contains_key("exponent"))
        })
    {
        return Err("inactive_synthesis_default");
    }
        if self.free == 0 && !pooled.is_zero() {
            return Err("unfunded_rotations");
        }
        let allowance = if pooled.is_zero() {
            self.pool - self.free
        } else {
            self.pool
        };
        let mut ancilla = false;
        let mut fit = total.base.to_f64();
        let mut prices = json!({});
        let mut finest_direct: Option<(u32, Value)> = None;
        let sampled_sha =
            crate::digest(forshor_schema::rotation_pricing::SAMPLED_MEAN_TABLE_JSON.as_bytes());
        let exp_group_total: Nat = rotations
            .iter()
            .filter(|(r, _)| is_exp_role(r))
            .map(|(_, c)| c)
            .sum();
        for (role, n) in &rotations {
            let method = if self.methods.contains_key(*role) {
                self.method(role)
            } else if let Some(&pm) = part_methods.get(*role) {
                pm
            } else if is_exp_role(role) {
                self.method("exponent")
            } else {
                self.method(role)
            };
            let owner_key = resolve_share(&self.shares, role, is_exp_role(role));
            let (group, amount) = match owner_key {
                Some("exponent") if is_exp_role(role) => (&exp_group_total, self.shares["exponent"]),
                Some(k) => (n, self.shares[k]),
                None => (&pooled, self.free),
            };
            let den = group * BILLION;
            let eps = amount as f64 / den.to_f64().ok_or("pricing_range")?;
            let amount_nat: Nat = amount.into();
            let rate =
                native_synthesis::preparation_rate(amount_nat.clone(), den.clone(), eps, method).ok();
            let mut role_rot_price = None;
            if method == "direct" && native_synthesis::is_finer_than_56_bits(&amount_nat, &den) {
                if let Ok(rp) = native_synthesis::direct_rotation_price(
                    &amount_nat,
                    &den,
                    native_synthesis::RotationBasis::V111Live,
                ) {
                    let rj = native_synthesis::rotation_price_receipt_json(
                        &rp,
                        &amount_nat,
                        &den,
                        &sampled_sha,
                    );
                    if finest_direct.as_ref().is_none_or(|(k_old, _)| rp.k > *k_old) {
                        finest_direct = Some((rp.k, rj.clone()));
                    }
                    role_rot_price = Some(rj);
                }
            }
            ancilla |= matches!(method, "fallback" | "mixed_fallback");
            let cost = rate.zip(n.to_f64()).map(|(p, n)| p * n);
            fit = fit.zip(cost).map(|(x, y)| x + y);
            let mut role_obj = json!({"rotations":n.to_string(),"method":method,"owner":owner_key.unwrap_or("shared"),
                "per_occurrence":format!("{amount}/{den}"),"rate_model":rate,"T_model":cost,
                "pricing":if rate.is_some(){"model"}else{"unavailable"},
                "rate_kind":match method {"fallback"|"mixed_fallback"=>"expected_channel_model","direct"=>"direct_grid_model",_=>"deterministic_fit"},
                "implementation_error":"requires per-occurrence evidence"});
            if let Some(rj) = role_rot_price {
                role_obj["rotation_price"] = rj;
            }
            prices[*role] = role_obj;
        }
        let adaptive_b3 = parts
            .iter()
            .any(|p| p["reference"]["primitive"] == "adaptive-b3");
        let aggregation = if adaptive_b3 && ancilla {
            "expected_adaptive_and_channel_cost"
        } else if adaptive_b3 {
            "expected_adaptive_model"
        } else if ancilla {
            "expected_channel_cost"
        } else {
            "deterministic_model"
        };
        Ok(Settlement {
            charge: total,
            allowance,
            ancilla,
            evidence: json!({"role_prices":prices,"T_model":fit,
            "kind":if fit.is_some(){"model_only"}else{"unpriced"},"pool_ppb":self.pool,"used_ppb":allowance,
            "unassigned_ppb":self.pool-allowance,"shared_rotations":pooled.to_string(),
            "aggregation":aggregation,
            "assumption":"residual gates require aligned operator-norm bounds on normalized joint inputs, including workspaces. Stochastic channels need independent event-loss and ancilla restoration proofs. Expected rates are not cost ceilings."}),
            rotation_price: finest_direct.map(|(_, rj)| rj),
        })
    }
}

pub(crate) fn legacy_compose_part_sums(_parts: &[Value]) -> Result<(Nat, Nat)> {
    #[cfg(feature = "trap-legacy-fold")]
    panic!("LEGACY_FOLD_REACHED(forshor_cli): compose::budget::legacy_compose_part_sums");
    #[cfg(not(feature = "trap-legacy-fold"))]
    {
        let mut base = Nat::zero();
        let mut rotations = Nat::zero();
        for part in _parts {
            base += nat(&part["base_T"])?;
            rotations += nat(&part["rotations"])?;
        }
        Ok((base, rotations))
    }
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "trap-legacy-fold")]
    use super::*;

    #[cfg(feature = "trap-legacy-fold")]
    #[test]
    #[should_panic(expected = "LEGACY_FOLD_REACHED")]
    fn compose_part_sums_are_trapped() {
        let _ = legacy_compose_part_sums(&[json!({"base_T": 4, "rotations": 1, "role": "own"})]);
    }
}
