use crate::bytes;
use crate::json::{strict_u64_value, Result};
use forshor_schema::geometry::{OrderFindingGeometry, PRIMARY_N};
use forshor_schema::{ross_selinger_t_per_rot, BigRat};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};

fn number(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("missing_integer_component")
}

fn gcd_big(mut a: BigUint, mut b: BigUint) -> BigUint {
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

fn reduce_pair(num: BigUint, den: BigUint) -> (BigUint, BigUint) {
    if num.is_zero() {
        return (BigUint::zero(), BigUint::one());
    }
    let g = gcd_big(num.clone(), den.clone());
    (num / &g, den / g)
}

fn parse_biguint_value(v: &Value) -> Option<BigUint> {
    if let Some(n) = v.as_u64() {
        return Some(BigUint::from(n));
    }
    v.as_str()
        .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        .and_then(|s| s.parse::<BigUint>().ok())
}

fn parse_fraction_str_bounded(
    s: &str,
    max_digits: usize,
    max_scale: u32,
) -> Result<(BigUint, BigUint)> {
    if s == "0" {
        return Ok((BigUint::zero(), BigUint::one()));
    }
    let parse_u = |t: &str| -> Result<BigUint> {
        if t.is_empty() || t.len() > max_digits || !t.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid_delta");
        }
        t.parse::<BigUint>().map_err(|_| "invalid_delta")
    };
    if let Some((n_s, d_s)) = s.split_once('/') {
        let n = parse_u(n_s)?;
        let d = parse_u(d_s)?;
        if d.is_zero() {
            return Err("invalid_delta");
        }
        return Ok(reduce_pair(n, d));
    }
    if let Some((c_s, e_s)) = s.split_once("e-") {
        if e_s.is_empty() || !e_s.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid_delta");
        }
        let scale = e_s.parse::<u32>().map_err(|_| "invalid_delta")?;
        if scale == 0 || scale > max_scale {
            return Err("invalid_delta");
        }
        let n = parse_u(c_s)?;
        let d = BigUint::from(10u32).pow(scale);
        return Ok(reduce_pair(n, d));
    }
    if let Some(frac) = s.strip_prefix("0.") {
        if frac.is_empty()
            || frac.len() > max_scale as usize
            || !frac.bytes().all(|b| b.is_ascii_digit())
        {
            return Err("invalid_delta");
        }
        let n = parse_u(frac)?;
        let d = BigUint::from(10u32).pow(frac.len() as u32);
        return Ok(reduce_pair(n, d));
    }
    Err("invalid_delta")
}

fn parse_fraction_str(s: &str) -> Result<(BigUint, BigUint)> {
    parse_fraction_str_bounded(s, 128, 60)
}

/// Arbitrary-precision float-free parser for internal error-budget rational strings
/// (e.g., `native_synthesis` `2^4400` driver-tail denominators of ~1,400 digits and
/// `scale <= 62` scientific strings), bounded safely at `MAX_RATIONAL_CHARS` digits / scale 128.
fn parse_internal_fraction_str(s: &str) -> Result<(BigUint, BigUint)> {
    parse_fraction_str_bounded(s, forshor_schema::geometry::limits::MAX_RATIONAL_CHARS, 128)
}

/// Exact float-free rational precision target `0 < delta < 1` for fixed boards.
/// Defaults to `1e-2` (`1/100`, rotation pool `delta / 2 = 1/200`) for backwards compatibility.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaSpec {
    pub num: BigUint,
    pub den: BigUint,
    pub label: String,
    pub is_explicit: bool,
}

impl DeltaSpec {
    pub fn default_one_percent() -> Self {
        Self {
            num: BigUint::one(),
            den: BigUint::from(100u32),
            label: "1e-2".to_string(),
            is_explicit: false,
        }
    }

    pub fn is_default_one_percent(&self) -> bool {
        self.num == BigUint::one() && self.den == BigUint::from(100u32)
    }

    /// Strictly parse optional `delta` (`"3e-4"`, `"1e-4"`, `"1e-6"`, `"3/10000"`, `"0.0003"`,
    /// or `[num, den]`). Refuses `delta <= 0`, `delta >= 1`, malformed tokens, or `scale > 60`.
    pub fn parse_opt(val: Option<&Value>) -> Result<Self> {
        let Some(v) = val else {
            return Ok(Self::default_one_percent());
        };
        let (num, den, label) = match v {
            Value::String(s) => {
                if s.is_empty() || s.len() > 80 || s.bytes().any(|b| b.is_ascii_whitespace()) {
                    return Err("invalid_delta");
                }
                let (n, d) = parse_fraction_str(s)?;
                if n.is_zero() || n >= d {
                    return Err("invalid_delta");
                }
                (n, d, s.clone())
            }
            Value::Array(arr) => {
                if arr.len() != 2 {
                    return Err("invalid_delta");
                }
                let n_u = strict_u64_value(&arr[0]).map_err(|_| "invalid_delta")?;
                let d_u = strict_u64_value(&arr[1]).map_err(|_| "invalid_delta")?;
                if n_u == 0 || d_u <= n_u {
                    return Err("invalid_delta");
                }
                let (n, d) = reduce_pair(BigUint::from(n_u), BigUint::from(d_u));
                let lbl = format!("{n}/{d}");
                (n, d, lbl)
            }
            _ => return Err("invalid_delta"),
        };
        Ok(Self {
            num,
            den,
            label,
            is_explicit: true,
        })
    }

    /// Exact reduced error pool: `delta` times the active rule's pool share
    /// (one half under the published rule). The rule's pool is stated at
    /// delta = 1e-2, in units of 10^-60.
    pub fn half_delta(&self) -> (BigUint, BigUint) {
        let share_num = forshor_schema::budget::BudgetRule::ACTIVE.pool();
        let share_den = BigUint::from(10u32).pow(58);
        reduce_pair(&self.num * share_num, &self.den * share_den)
    }

    pub fn half_delta_str(&self) -> String {
        let (n, d) = self.half_delta();
        format!("{n}/{d}")
    }

    /// Exact float-free Ross-Selinger per-rotation and total T-count (`BigRat`) for
    /// `rotations` occurrences sharing an exact rational `pool = pool_num / pool_den`.
    pub fn rs_price_with_pool(
        base_t: &BigUint,
        rotations: &BigUint,
        pool_num: &BigUint,
        pool_den: &BigUint,
    ) -> Result<(BigRat, BigRat)> {
        let base_rat = BigRat::from_biguints(base_t.clone(), BigUint::one())
            .map_err(|_| "invalid_delta")?;
        if rotations.is_zero() {
            return Ok((BigRat::zero(), base_rat));
        }
        if pool_num.is_zero() || pool_den.is_zero() {
            return Err("error_pool_exhausted");
        }
        let (eps_n, eps_d) = reduce_pair(pool_num.clone(), pool_den * rotations);
        let eps = BigRat::from_biguints(eps_n, eps_d).map_err(|_| "invalid_delta")?;
        let per_rot = ross_selinger_t_per_rot(&eps).map_err(|_| "invalid_delta")?;
        let rot_rat = BigRat::from_biguints(rotations.clone(), BigUint::one())
            .map_err(|_| "invalid_delta")?;
        let total = base_rat.add(&per_rot.mul(&rot_rat));
        Ok((per_rot, total))
    }
}

fn rat_to_f64(r: &BigRat) -> f64 {
    r.to_decimal_string(12).parse::<f64>().unwrap_or(0.0)
}

/// Convert a finite non-negative binary64 value into its exact reduced dyadic `BigRat`
/// so integer rational fields (`rate_num`/`rate_den`, `T_num`/`T_den`) never emit
/// decimal points and stay bit-for-bit consistent with display `f64` totals.
pub fn f64_to_exact_bigrat(x: f64) -> Option<BigRat> {
    if !x.is_finite() || x < 0.0 {
        return None;
    }
    if x == 0.0 {
        return Some(BigRat::zero());
    }
    let bits = x.to_bits();
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let (sig, shift) = if exp_bits == 0 {
        (frac, -1074i32)
    } else {
        (frac | (1u64 << 52), exp_bits - 1023 - 52)
    };
    if shift >= 0 {
        let num = BigUint::from(sig) << (shift as usize);
        BigRat::from_biguints(num, BigUint::one()).ok()
    } else {
        let den = BigUint::one() << ((-shift) as usize);
        BigRat::from_biguints(BigUint::from(sig), den).ok()
    }
}

/// Exact float-free non-negative rational subtraction `a - b` returning `None` iff `a < b`.
/// Returns `Some((0, 1))` when `a == b` (valid when `rotation_count == 0`, e.g., `catalyticB2`).
fn sub_frac_nonneg(
    a_n: &BigUint,
    a_d: &BigUint,
    b_n: &BigUint,
    b_d: &BigUint,
) -> Option<(BigUint, BigUint)> {
    let lhs = a_n * b_d;
    let rhs = b_n * a_d;
    if lhs < rhs {
        return None;
    }
    Some(reduce_pair(lhs - rhs, a_d * b_d))
}

fn sub_frac(
    a_n: &BigUint,
    a_d: &BigUint,
    b_n: &BigUint,
    b_d: &BigUint,
) -> Option<(BigUint, BigUint)> {
    let (n, d) = sub_frac_nonneg(a_n, a_d, b_n, b_d)?;
    if n.is_zero() {
        return None;
    }
    Some((n, d))
}

fn collect_reserved_from_submitted(submitted: &Value) -> Result<(BigUint, BigUint)> {
    let mut sum_n = BigUint::zero();
    let mut sum_d = BigUint::one();
    let mut add_err = |text: &str| -> Result<()> {
        let (n, d) = parse_internal_fraction_str(text)?;
        let (rn, rd) = reduce_pair(&sum_n * &d + &n * &sum_d, &sum_d * &d);
        sum_n = rn;
        sum_d = rd;
        Ok(())
    };
    if let Some(s) = submitted["submitted_phase_leaf"]["max_error"].as_str() {
        add_err(s)?;
    }
    if let Some(design) = submitted["submitted_full_run"]["design"].as_object() {
        for group in ["qft", "phase_product"] {
            if let Some(entries) = design.get(group).and_then(Value::as_object) {
                for entry in entries.values() {
                    if let Some(s) = entry.get("max_error").and_then(Value::as_str) {
                        add_err(s)?;
                    }
                }
            }
        }
    }
    Ok((sum_n, sum_d))
}

fn extract_method_partition(
    bill: &Value,
    binding: &Value,
    rotations: &BigUint,
) -> std::collections::BTreeMap<String, BigUint> {
    use std::collections::BTreeMap;
    let is_rot_method = |m: &str| {
        matches!(
            m,
            "ross_selinger" | "fallback" | "mixed_fallback" | "direct"
        )
    };
    let mut part: BTreeMap<String, BigUint> = BTreeMap::new();

    // 1. `native_hrs` / `native_j5hybrid` explicit `method_counts`.
    if let Some(mc) = bill.get("method_counts").and_then(Value::as_object) {
        let mut sum = BigUint::zero();
        let mut ok = true;
        for (m, v) in mc {
            if let Some(cnt) = parse_biguint_value(v) {
                if !cnt.is_zero() {
                    if !is_rot_method(m) {
                        ok = false;
                        break;
                    }
                    sum += &cnt;
                    *part.entry(m.clone()).or_insert_with(BigUint::zero) += cnt;
                }
            }
        }
        if ok && sum == *rotations && !part.is_empty() {
            return part;
        }
        part.clear();
    }

    // 2. `native_synthesis/src/full.rs` `attribution.sites`: preserves exact per-site
    // synthesis methods (`submitted_full_run.design.synthesis`) AND never overwrites
    // coherent `exponent` IQFT rotations with `leaf_method`.
    if let Some(sites) = bill
        .get("attribution")
        .and_then(|a| a.get("sites"))
        .and_then(Value::as_object)
    {
        let mut sum = BigUint::zero();
        let mut ok = true;
        for s in sites.values() {
            let cnt = s
                .get("rotations")
                .and_then(parse_biguint_value)
                .unwrap_or_else(BigUint::zero);
            if cnt.is_zero() {
                continue;
            }
            if let Some(m) = s
                .get("method")
                .and_then(Value::as_str)
                .filter(|m| is_rot_method(m))
            {
                sum += &cnt;
                *part.entry(m.to_string()).or_insert_with(BigUint::zero) += cnt;
            } else {
                ok = false;
                break;
            }
        }
        if ok && sum == *rotations && !part.is_empty() {
            return part;
        }
        part.clear();
    }

    // 3. `native_kicks` `attribution.methods`.
    if let Some(methods) = bill
        .get("attribution")
        .and_then(|a| a.get("methods"))
        .and_then(Value::as_object)
    {
        let mut sum = BigUint::zero();
        let mut ok = true;
        for s in methods.values() {
            let cnt = s
                .get("rotations")
                .and_then(parse_biguint_value)
                .unwrap_or_else(BigUint::zero);
            if cnt.is_zero() {
                continue;
            }
            if let Some(m) = s
                .get("method")
                .and_then(Value::as_str)
                .filter(|m| is_rot_method(m))
            {
                sum += &cnt;
                *part.entry(m.to_string()).or_insert_with(BigUint::zero) += cnt;
            } else {
                ok = false;
                break;
            }
        }
        if ok && sum == *rotations && !part.is_empty() {
            return part;
        }
        part.clear();
    }

    // 4. `native_synthesis/src/single.rs` / `cma.rs` `attribution.method`.
    if let Some(attr) = bill.get("attribution").and_then(Value::as_object) {
        if let Some(m) = attr.get("method").and_then(Value::as_str) {
            if is_rot_method(m) {
                part.insert(m.to_string(), rotations.clone());
                return part;
            }
            if m == "cma" {
                let rest_m = attr
                    .get("rest")
                    .and_then(Value::as_str)
                    .filter(|r| is_rot_method(r))
                    .unwrap_or("ross_selinger");
                part.insert(rest_m.to_string(), rotations.clone());
                return part;
            }
            if m == "signed_product" {
                part.insert("ross_selinger".to_string(), rotations.clone());
                return part;
            }
        }
    }

    // 5. Fallback: honor `submitted_full_run.design.synthesis.global`, or `leaf_method`
    // ONLY on non-full boards (never apply `leaf_method` blindly to coherent `exponent` IQFT).
    let fallback_m = binding["submitted"]["submitted_full_run"]["design"]["synthesis"]["global"]
        .as_str()
        .filter(|m| is_rot_method(m))
        .or_else(|| {
            if binding["board"] != "full"
                && binding["submitted"]["submitted_phase_leaf"]["form"] == "rotations"
            {
                binding["submitted"]["submitted_phase_leaf"]["method"]
                    .as_str()
                    .filter(|m| is_rot_method(m))
            } else {
                None
            }
        })
        .unwrap_or("ross_selinger");
    part.insert(fallback_m.to_string(), rotations.clone());
    part
}

/// Core delta-rescaling engine. Called by
/// `rescale_bill_for_delta` whenever `delta.is_explicit && !delta.is_default_one_percent()`.
fn apply_delta_rescaling(mut bill: Value, binding: &Value, delta: &DeltaSpec) -> Result<Value> {
    let is_full = binding["board"] == "full";
    let pool_err = if is_full {
        "transform_pool_exhausted"
    } else {
        "error_pool_exhausted"
    };
    let (half_n, half_d) = delta.half_delta();
    let half_str = format!("{half_n}/{half_d}");

    // Extract exact reserved error share (from bill's error_budget/budget or submitted declarations).
    let (res_n, res_d) = if let Some(eb) = bill.get("error_budget") {
        if let Some(s) = eb.get("reserved_before_rotations").and_then(Value::as_str) {
            parse_internal_fraction_str(s)?
        } else {
            collect_reserved_from_submitted(&binding["submitted"])?
        }
    } else if let Some(b) = bill.get("budget") {
        if let Some(den) = b.get("denominator").and_then(parse_biguint_value) {
            if den.is_zero() {
                return Err("invalid_delta");
            }
            let mut used = BigUint::zero();
            for key in [
                "reserved",
                "preparation",
                "cut_units",
                "family_units",
                "phase_units",
                "prep_units",
                "rounding_units",
                "preparation_units",
            ] {
                if let Some(u) = b.get(key).and_then(parse_biguint_value) {
                    used += u;
                }
            }
            reduce_pair(used, den)
        } else if b.get("residualEps").is_some() {
            // `native_kicks` represented-sine ledger: exact float-free sum of `deviation + prepBudget`.
            let dev = b.get("deviation").and_then(Value::as_f64).unwrap_or(0.0);
            let prep_b = b.get("prepBudget").and_then(Value::as_f64).unwrap_or(0.0);
            let dev_r = f64_to_exact_bigrat(dev).ok_or("invalid_delta")?;
            let prep_r = f64_to_exact_bigrat(prep_b).ok_or("invalid_delta")?;
            let sum_r = dev_r.add(&prep_r);
            let sum_num = sum_r.num.to_biguint().ok_or("invalid_delta")?;
            (sum_num, sum_r.den)
        } else {
            collect_reserved_from_submitted(&binding["submitted"])?
        }
    } else {
        collect_reserved_from_submitted(&binding["submitted"])?
    };

    let rotations = bill
        .get("rotations")
        .and_then(parse_biguint_value)
        .or_else(|| {
            bill.get("counts")
                .and_then(|c| c.get("rotation"))
                .and_then(parse_biguint_value)
        })
        .or_else(|| {
            bill.get("error_budget")
                .and_then(|eb| eb.get("rotation_count"))
                .and_then(parse_biguint_value)
        })
        .unwrap_or_else(BigUint::zero);

    // Allow `reserved == delta / 2` (zero remaining pool) when `rotations == 0` (`catalyticB2`),
    // while strictly enforcing `reserved < delta / 2` whenever `rotations > 0`.
    let Some((avail_n, avail_d)) = sub_frac_nonneg(&half_n, &half_d, &res_n, &res_d) else {
        return Err(pool_err);
    };
    if !rotations.is_zero() && avail_n.is_zero() {
        return Err(pool_err);
    }

    let base_opt = bill
        .get("base_T")
        .and_then(parse_biguint_value)
        .or_else(|| bill.get("base").and_then(parse_biguint_value))
        .or_else(|| {
            bill.get("attribution")
                .and_then(|a| a.get("base_T"))
                .and_then(parse_biguint_value)
        });

    // Preserve `- attribution.shell_saving_T` (on `signed_product` / `cma` rows) and
    // `+ attribution.row_T` (on standalone `cma` rows) in exact float-free `BigUint` arithmetic.
    let shell_saving = bill
        .get("attribution")
        .and_then(|a| a.get("shell_saving_T"))
        .and_then(parse_biguint_value)
        .unwrap_or_else(BigUint::zero);
    let row_t = bill
        .get("attribution")
        .and_then(|a| a.get("row_T"))
        .and_then(parse_biguint_value)
        .unwrap_or_else(BigUint::zero);
    let net_base_opt = match base_opt {
        Some(base_t) => {
            let gross = base_t + &row_t;
            if gross < shell_saving {
                return Err("invalid_delta");
            }
            Some(gross - &shell_saving)
        }
        None => None,
    };

    // Preserve `prep_T` whether stored at top-level `bill.prep_T`, `attribution.prep_T`,
    // or `attribution.prepT` (catalyticB2 / full synthesis / selective_kick / hybrid).
    let prep_t = bill
        .get("prep_T")
        .and_then(Value::as_f64)
        .or_else(|| {
            bill.get("attribution")
                .and_then(|a| a.get("prep_T"))
                .and_then(Value::as_f64)
        })
        .or_else(|| {
            bill.get("attribution")
                .and_then(|a| a.get("prepT"))
                .and_then(Value::as_f64)
        })
        .unwrap_or(0.0);

    if !rotations.is_zero() {
        let (eps_n, eps_d) = reduce_pair(avail_n.clone(), &avail_d * &rotations);
        let eps_down = crate::transforms::lower(&eps_n, &eps_d)?;
        let method_part = extract_method_partition(&bill, binding, &rotations);
        let single_rs = method_part.len() == 1 && method_part.contains_key("ross_selinger");

        if single_rs {
            let (per_rot, total_opt) = if let Some(ref net_base) = net_base_opt {
                let (pr, tot) =
                    DeltaSpec::rs_price_with_pool(net_base, &rotations, &avail_n, &avail_d)?;
                (pr, Some(tot))
            } else {
                let eps_rat = BigRat::from_biguints(eps_n.clone(), eps_d.clone())
                    .map_err(|_| "invalid_delta")?;
                let pr = ross_selinger_t_per_rot(&eps_rat).map_err(|_| "invalid_delta")?;
                (pr, None)
            };
            let rate_f = rat_to_f64(&per_rot);
            bill["rate"] = json!(rate_f);
            bill["rate_num"] = json!(per_rot.num.to_string());
            bill["rate_den"] = json!(per_rot.den.to_string());
            if let Some(tot) = total_opt {
                let full_tot = if prep_t > 0.0 {
                    let prep_rat = f64_to_exact_bigrat(prep_t).ok_or("invalid_delta")?;
                    tot.add(&prep_rat)
                } else {
                    tot
                };
                bill["T"] = json!(rat_to_f64(&full_tot));
                bill["T_num"] = json!(full_tot.num.to_string());
                bill["T_den"] = json!(full_tot.den.to_string());
            } else if let Some(old_t) = bill["T"].as_f64() {
                let (old_avail_n, old_avail_d) =
                    sub_frac(&BigUint::one(), &BigUint::from(200u32), &res_n, &res_d)
                        .unwrap_or((BigUint::one(), BigUint::from(200u32)));
                let (old_eps_n, old_eps_d) = reduce_pair(old_avail_n, old_avail_d * &rotations);
                let old_eps_rat =
                    BigRat::from_biguints(old_eps_n, old_eps_d).map_err(|_| "invalid_delta")?;
                let old_pr =
                    ross_selinger_t_per_rot(&old_eps_rat).map_err(|_| "invalid_delta")?;
                let rot_rat = BigRat::from_biguints(rotations.clone(), BigUint::one())
                    .map_err(|_| "invalid_delta")?;
                let diff = per_rot.sub(&old_pr).mul(&rot_rat);
                bill["T"] = json!(old_t + rat_to_f64(&diff));
            }
        } else {
            let eps_rat = BigRat::from_biguints(eps_n.clone(), eps_d.clone())
                .map_err(|_| "invalid_delta")?;
            let rate_for = |m: &str| -> Result<(f64, BigRat)> {
                if m == "ross_selinger" {
                    let pr = ross_selinger_t_per_rot(&eps_rat).map_err(|_| "invalid_delta")?;
                    Ok((rat_to_f64(&pr), pr))
                } else {
                    let r = native_synthesis::preparation_rate(
                        eps_n.clone(),
                        eps_d.clone(),
                        eps_down,
                        m,
                    )
                    .map_err(|e| {
                        if e == native_synthesis::DIRECT_BELOW_FLOOR {
                            "direct_below_floor"
                        } else {
                            "product_overlay"
                        }
                    })?;
                    let rr = f64_to_exact_bigrat(r).ok_or("product_overlay")?;
                    Ok((r, rr))
                }
            };

            let mut rot_total_rat = BigRat::zero();
            let mut single_rate_out: Option<(f64, BigRat)> = None;
            for (m, cnt) in &method_part {
                let (rf, rr) = rate_for(m)?;
                if method_part.len() == 1 {
                    single_rate_out = Some((rf, rr.clone()));
                }
                let cnt_rat = BigRat::from_biguints(cnt.clone(), BigUint::one())
                    .map_err(|_| "invalid_delta")?;
                rot_total_rat = rot_total_rat.add(&rr.mul(&cnt_rat));
            }
            if let Some((rf, rr)) = single_rate_out {
                bill["rate"] = json!(rf);
                bill["rate_num"] = json!(rr.num.to_string());
                bill["rate_den"] = json!(rr.den.to_string());
            }
            if let Some(ref net_base) = net_base_opt {
                let base_rat = BigRat::from_biguints(net_base.clone(), BigUint::one())
                    .map_err(|_| "invalid_delta")?;
                let mut full_tot = base_rat.add(&rot_total_rat);
                if prep_t > 0.0 {
                    let prep_rat = f64_to_exact_bigrat(prep_t).ok_or("invalid_delta")?;
                    full_tot = full_tot.add(&prep_rat);
                }
                bill["T"] = json!(rat_to_f64(&full_tot));
                bill["T_num"] = json!(full_tot.num.to_string());
                bill["T_den"] = json!(full_tot.den.to_string());
            } else if let Some(old_t) = bill["T"].as_f64() {
                let (old_avail_n, old_avail_d) =
                    sub_frac(&BigUint::one(), &BigUint::from(200u32), &res_n, &res_d)
                        .unwrap_or((BigUint::one(), BigUint::from(200u32)));
                let (old_eps_n, old_eps_d) = reduce_pair(old_avail_n, old_avail_d * &rotations);
                let old_eps = crate::transforms::lower(&old_eps_n, &old_eps_d)?;
                let old_eps_rat = BigRat::from_biguints(old_eps_n.clone(), old_eps_d.clone())
                    .map_err(|_| "invalid_delta")?;
                let mut old_rot_rat = BigRat::zero();
                for (m, cnt) in &method_part {
                    let old_rr = if m == "ross_selinger" {
                        ross_selinger_t_per_rot(&old_eps_rat).map_err(|_| "invalid_delta")?
                    } else {
                        let r = native_synthesis::preparation_rate(
                            old_eps_n.clone(),
                            old_eps_d.clone(),
                            old_eps,
                            m,
                        )
                        .map_err(|_| "product_overlay")?;
                        f64_to_exact_bigrat(r).ok_or("product_overlay")?
                    };
                    let cnt_rat = BigRat::from_biguints(cnt.clone(), BigUint::one())
                        .map_err(|_| "invalid_delta")?;
                    old_rot_rat = old_rot_rat.add(&old_rr.mul(&cnt_rat));
                }
                let diff = rot_total_rat.sub(&old_rot_rat);
                bill["T"] = json!(old_t + rat_to_f64(&diff));
            }
        }
        if bill.get("eps").is_some() {
            bill["eps"] = json!(eps_down);
        }
        // Keep the attribution in step with the rescaled rates: its `rate` is
        // the bill's single-method rate, and `delta_T` is that method's extra T
        // over Ross-Selinger at the same per-rotation error.
        if let Some(rf) = bill["rate"].as_f64() {
            let rs = BigRat::from_biguints(eps_n.clone(), eps_d.clone())
                .ok()
                .and_then(|e| ross_selinger_t_per_rot(&e).ok())
                .map(|r| rat_to_f64(&r));
            let count = rotations.to_f64();
            if let Some(attr) = bill.get_mut("attribution").and_then(Value::as_object_mut) {
                if attr.contains_key("rate") {
                    attr.insert("rate".into(), json!(rf));
                }
                if let (true, Some(rs), Some(count)) = (attr.contains_key("delta_T"), rs, count) {
                    attr.insert("delta_T".into(), json!(count * (rf - rs)));
                }
            }
        }
        if let Some(eb) = bill.get_mut("error_budget").and_then(Value::as_object_mut) {
            let avail_s = format!("{avail_n}/{avail_d}");
            eb.insert("pool".into(), json!(half_str));
            eb.insert("for_rotations".into(), json!(avail_s));
            eb.insert("per_use_down".into(), json!(eps_down));
            eb.insert("unallocated".into(), json!("0"));
            bill["remaining_error_budget"] = json!(format!("{avail_n}/{avail_d}"));
        }
        if let Some(b) = bill.get_mut("budget").and_then(Value::as_object_mut) {
            if let Some(den) = b.get("denominator").and_then(parse_biguint_value) {
                // Scale denominator cleanly by `half_d` so `pool = half_n * den` is exact.
                let new_den = &den * &half_d;
                let new_pool = &den * &half_n;
                let mut fixed_used = BigUint::zero();
                let mut scaled_keys = Vec::new();
                for key in [
                    "reserved",
                    "preparation",
                    "cut_units",
                    "family_units",
                    "phase_units",
                    "prep_units",
                    "rounding_units",
                    "preparation_units",
                ] {
                    if let Some(u) = b.get(key).and_then(parse_biguint_value) {
                        let su = &u * &half_d;
                        fixed_used += &su;
                        scaled_keys.push((key, su));
                    }
                }
                if fixed_used >= new_pool {
                    return Err(pool_err);
                }
                let rem = &new_pool - &fixed_used;
                b.insert("denominator".into(), json!(new_den.to_string()));
                b.insert("pool".into(), json!(new_pool.to_string()));
                for (k, v) in scaled_keys {
                    b.insert(k.into(), json!(v.to_string()));
                }
                if b.contains_key("synthesis") {
                    b.insert("synthesis".into(), json!(rem.to_string()));
                } else if b.contains_key("synthesis_units") {
                    b.insert("synthesis_units".into(), json!(rem.to_string()));
                } else if b.contains_key("residual_units") {
                    b.insert("residual_units".into(), json!(rem.to_string()));
                    if b.contains_key("unused_units") {
                        b.insert("unused_units".into(), json!("0"));
                    }
                }
            } else if b.contains_key("residualEps") {
                let pool_f = crate::transforms::lower(&half_n, &half_d).unwrap_or(0.0);
                let rot_f = rotations.to_string().parse::<f64>().unwrap_or(0.0);
                let synth_f = rot_f * eps_down;
                let dev_f = b.get("deviation").and_then(Value::as_f64).unwrap_or(0.0);
                let prep_f = b.get("prepBudget").and_then(Value::as_f64).unwrap_or(0.0);
                b.insert("pool".into(), json!(pool_f));
                b.insert("residualEps".into(), json!(eps_down));
                b.insert("synthesis".into(), json!(synth_f));
                b.insert("spent".into(), json!(dev_f + prep_f + synth_f));
            }
        }
    } else {
        if let Some(b) = bill.get_mut("budget").and_then(Value::as_object_mut) {
            if let Some(den) = b.get("denominator").and_then(parse_biguint_value) {
                let new_den = &den * &half_d;
                let new_pool = &den * &half_n;
                let mut fixed_used = BigUint::zero();
                let mut scaled_keys = Vec::new();
                for key in [
                    "reserved",
                    "preparation",
                    "cut_units",
                    "family_units",
                    "phase_units",
                    "prep_units",
                    "rounding_units",
                    "preparation_units",
                ] {
                    if let Some(u) = b.get(key).and_then(parse_biguint_value) {
                        let su = &u * &half_d;
                        fixed_used += &su;
                        scaled_keys.push((key, su));
                    }
                }
                if fixed_used > new_pool {
                    return Err(pool_err);
                }
                let rem = &new_pool - &fixed_used;
                b.insert("denominator".into(), json!(new_den.to_string()));
                b.insert("pool".into(), json!(new_pool.to_string()));
                for (k, v) in scaled_keys {
                    b.insert(k.into(), json!(v.to_string()));
                }
                if b.contains_key("synthesis") {
                    b.insert("synthesis".into(), json!(rem.to_string()));
                } else if b.contains_key("synthesis_units") {
                    b.insert("synthesis_units".into(), json!(rem.to_string()));
                } else if b.contains_key("residual_units") {
                    b.insert("residual_units".into(), json!("0"));
                    if b.contains_key("unused_units") {
                        b.insert("unused_units".into(), json!(rem.to_string()));
                    }
                }
            }
        }
        let avail_s = if avail_n.is_zero() {
            "0".to_string()
        } else {
            format!("{avail_n}/{avail_d}")
        };
        if let Some(eb) = bill.get_mut("error_budget").and_then(Value::as_object_mut) {
            eb.insert("pool".into(), json!(half_str));
            eb.insert("for_rotations".into(), json!("0"));
            eb.insert("unallocated".into(), json!(avail_s));
            bill["remaining_error_budget"] = json!(avail_s);
        }
    }

    bill["delta"] = json!(delta.label);
    bill["delta_num"] = json!(delta.num.to_string());
    bill["delta_den"] = json!(delta.den.to_string());
    bill["rotation_pool"] = json!(half_str);
    Ok(bill)
}

/// Rescale a priced fixed-board bill (`pp`, `ptp`, or `full`) to an explicit non-`1e-2`
/// `delta` target using exact float-free rationals, refusing whenever reservations exhaust
/// `delta / 2`. Short-circuits when `delta` is omitted OR equal to default `1e-2` so
/// explicit `"delta": "1e-2"` is 100% byte-identical to omitting `delta`.
fn rescale_bill_for_delta(bill: Value, binding: &Value, delta: &DeltaSpec) -> Result<Value> {
    if !delta.is_explicit || delta.is_default_one_percent() {
        return Ok(bill);
    }
    apply_delta_rescaling(bill, binding, delta)
}

/// Delta-parameterized counterpart to `allocation::settle` when explicit `delta != 1e-2`
/// is supplied on `board: "full"`. Keeps the workspace peak (`method_rules::peak`) and
/// the error-budget gate (`order_finding_s5::plan_cost_order_finding_settle` with zero
/// cost terms: it refuses an over-budget ledger and otherwise returns Q unchanged).
pub fn settle_for_delta(b: &Value, delta: &DeltaSpec) -> Result<Value> {
    let (half_n, half_d) = delta.half_delta();
    let (model, budget_ok, budget_err) = if let Some(s) = b.get("error_budget") {
        let (mut total_n, mut total_d) = (BigUint::zero(), BigUint::one());
        for name in ["reserved_before_rotations", "for_rotations", "unallocated"] {
            let txt = s[name].as_str().ok_or("ledger_fraction")?;
            let (n, d) = parse_internal_fraction_str(txt).map_err(|_| "ledger_fraction")?;
            total_n = total_n * &d + n * &total_d;
            total_d *= d;
        }
        let ok = &total_n * &half_d == &half_n * &total_d;
        ("synthesis_partition", ok, "synthesis_mismatch")
    } else if let Some(v) = b.get("budget") {
        if let Some(den) = v.get("denominator").and_then(parse_biguint_value) {
            let names: &[&str] = if v.get("residual_units").is_some() {
                &[
                    "rounding_units",
                    "preparation_units",
                    "unused_units",
                    "residual_units",
                ]
            } else if v.get("cut_units").is_some() {
                if v.get("phase_units").is_some() {
                    &[
                        "cut_units",
                        "family_units",
                        "phase_units",
                        "prep_units",
                        "synthesis_units",
                    ]
                } else {
                    &["cut_units", "family_units", "prep_units", "synthesis_units"]
                }
            } else {
                &["reserved", "preparation", "synthesis"]
            };
            let mut used = BigUint::zero();
            for name in names {
                used += parse_biguint_value(&v[*name]).ok_or("ledger_units")?;
            }
            let ok = !den.is_zero() && (&used * &half_d == &den * &half_n);
            ("delta_scaled_partition", ok, "allocation_mismatch")
        } else {
            ("reference_pool", b.get("Q").is_some(), "allocation_mismatch")
        }
    } else {
        ("reference_pool", b.get("Q").is_some(), "allocation_mismatch")
    };

    let attr = &b["attribution"];
    let registers = number(b.get("registers").unwrap_or(&attr["registers"]))?;
    let resident = b["catalyst"]
        .as_u64()
        .or_else(|| attr["resident"].as_u64())
        .unwrap_or(0);
    let (peak, channel) = if attr.get("chargedPeak").is_some() {
        let extra = if b["borrow"] == "internal" {
            0
        } else {
            number(&b["channel_ancilla"])?
        };
        (number(&attr["chargedPeak"])?, extra)
    } else if attr.get("peak_including_channel").is_some() {
        (number(&attr["peak_including_channel"])?, 0)
    } else if b.get("reference_Q").is_some() {
        let mut high = number(&b["reference_Q"])?
            .checked_sub(registers)
            .ok_or("workspace_floor")?;
        for site in b["changes"]
            .as_object()
            .ok_or("workspace_changes")?
            .values()
        {
            high = high.max(number(&site["workspace"])?);
        }
        (high, 0)
    } else {
        let extra = if b["borrow"] == "internal" {
            0
        } else {
            b["measured_ancilla"].as_u64().unwrap_or(0)
        };
        (number(&b["peak_extra"])?, extra)
    };
    let combined = resident.checked_add(channel).ok_or("workspace_range")?;
    let q = method_rules::peak(registers, registers, peak, combined).ok_or("workspace_range")?;
    // Error-budget gate only: with zero cost terms the kernel returns q as is.
    let (_, _, settled_q) =
        match order_finding_s5::plan_cost_order_finding_settle(0, 0, 0, q, 0, budget_ok) {
            Some(v) => v,
            None if !budget_ok => return Err(budget_err),
            None => return Err("workspace_range"),
        };
    if settled_q != number(&b["Q"])? {
        return Err("workspace_mismatch");
    }
    Ok(json!({
        "registers": registers,
        "max_window": peak,
        "resident_gradient": resident,
        "separately_charged_channel": channel,
        "Q": settled_q,
        "delta": delta.label,
        "rotation_pool": delta.half_delta_str(),
        "accounting": model,
        "scope": "logical allocation check at explicit delta; component completeness and achieved synthesis accuracy remain assumptions"
    }))
}

// Reuse one validated policy's *unadjusted* census across selector edits.
// Never cache an overlay or a decision about a parent or its method choices.
#[derive(Default)]
pub struct Census {
    policy: Vec<u8>,
    components: Value,
}

/// The order-finding geometry of a full-board request: `sizes[0].n` when the request names
/// its size, the board instance (`PRIMARY_N`) when it names none. A size that is present but
/// malformed, or outside the supported range, is refused, never defaulted.
pub(crate) fn binding_geometry(binding: &Value) -> Result<OrderFindingGeometry> {
    sizes_geometry(binding.get("sizes"))
}

/// `binding_geometry` from the request's `sizes` value alone.
pub(crate) fn sizes_geometry(sizes: Option<&Value>) -> Result<OrderFindingGeometry> {
    let Some(sizes) = sizes.filter(|v| !v.is_null()) else {
        return OrderFindingGeometry::for_n(PRIMARY_N).map_err(|e| e.code());
    };
    let entry = sizes
        .as_array()
        .filter(|a| a.len() == 1)
        .and_then(|a| a[0].as_object())
        .filter(|o| o.len() == 3 && ["n", "work", "rounds"].iter().all(|k| o.contains_key(*k)))
        .ok_or("sizes")?;
    let field = |key: &str| entry[key].as_u64().ok_or("sizes");
    let n = u32::try_from(field("n")?).map_err(|_| "sizes")?;
    let geo = OrderFindingGeometry::for_n(n).map_err(|e| e.code())?;
    // The work and rounds registers are the geometry's: a declared value that differs names a
    // different run than the one priced, so it is refused rather than ignored.
    if field("work")? != geo.work_w || field("rounds")? != geo.x_w {
        return Err("sizes");
    }
    Ok(geo)
}

/// The run's delta as a reduced `(num, den)` pair, or `None` at the
/// default 1e-2.
fn kick_delta_of(delta: &DeltaSpec) -> Option<(u128, u128)> {
    if delta.is_default_one_percent() {
        None
    } else {
        forshor_product::delta_u128(&delta.num, &delta.den)
    }
}

/// The arithmeticCT driver components a full-board design builds beside the
/// walk itself: each one kicks too, so its sites belong in the one shared
/// catalyst the walk's gradient is chosen for.
fn ct_terms(choices: &Value, request: &Value, geo: &OrderFindingGeometry) -> Vec<native_borrow::CtTerm> {
    if request["overflow"] != "shave" {
        return Vec::new();
    }
    let drivers = &choices["submitted_aqft_driver"];
    let mut terms = Vec::new();
    for (role, width, calls) in [
        ("work", geo.work_w, 2 * geo.x_w),
        ("dataCarry", geo.data_carry_w, 2 * geo.x_w),
        ("scratch", geo.scratch_w, 4 * geo.x_w),
    ] {
        if drivers[role]["choice"] != "arithmeticCT" {
            continue;
        }
        if let Some(t) = drivers[role]["t"].as_u64().filter(|t| *t > 0) {
            terms.push(native_borrow::CtTerm { width, t, calls: calls as u32 });
        }
    }
    terms
}

/// The catalytic phase steps of a full-board design on the plain
/// ancilla-free walk, as the walk's `phase_steps`: `{"stepN": {"max_error",
/// "max_leaf_bits"?}}`. None when there are none, or when another route
/// (the hybrid) builds the run.
fn shave_phase_steps(binding: &Value) -> Option<Value> {
    if binding["board"] != "full"
        || binding["request"]["overflow"] != "shave"
        || binding["submitted"]["submitted_comparator"] == "HRS-PP-hybrid"
    {
        return None;
    }
    let steps = binding["submitted"]["submitted_full_run"]["design"]["phase_product"].as_object()?;
    let mut out = serde_json::Map::new();
    for (key, step) in steps {
        if step["backend"] != "catalytic" {
            continue;
        }
        let mut entry = json!({"max_error": step["max_error"]});
        if let Some(bits) = step.get("max_leaf_bits") {
            entry["max_leaf_bits"] = bits.clone();
        }
        out.insert(key.clone(), entry);
    }
    (!out.is_empty()).then_some(Value::Object(out))
}

/// The shares of the run's rotation pool (delta/2) the design's one kick
/// catalyst may spend: what is left after every loss the design has already
/// declared (approximate families, catalytic steps, driver tails), split in
/// half between the gradient's rounding and its preparation. A design that
/// declares nothing keeps the product boards' delta/4 and delta/4.
fn kick_shares(binding: &Value, delta: &DeltaSpec) -> Result<native_borrow::KickShares> {
    let kick_delta = kick_delta_of(delta);
    let quarters = native_borrow::KickShares::quarters(kick_delta);
    if binding["board"] != "full" || binding["request"]["overflow"] != "shave" {
        return Ok(quarters);
    }
    // A semiclassical readout keeps one feedback rotation per round after the kick, and those
    // rotations are synthesised out of the same pool. The catalyst then takes half of what the
    // design's declared losses leave, not all of it, so the run's ledger closes.
    let feedback = binding["submitted"]["submitted_readout"] == "semiclassical";
    // Catalytic steps beside no run-wide form leave the other parts'
    // rotations to synthesise from the same pool, as the feedback does.
    let survive = feedback
        || (binding["request"].get("phase_steps").is_some()
            && native_borrow::resolve_cfg(&binding["request"])
                .is_ok_and(|(cfg, _)| cfg.kick_form == native_borrow::KickForm::None));
    let (claim, unit) = crate::transforms::declared_claim(binding).unwrap_or_else(|_| {
        (BigUint::zero(), BigUint::one())
    });
    if claim.is_zero() && !survive {
        return Ok(quarters);
    }
    // pool = delta / 2; remaining = pool - claim/unit.
    let (dn, dd) = kick_delta.unwrap_or((1, 100));
    let (pool_n, pool_d) = (BigUint::from(dn), BigUint::from(dd) * 2u32);
    let left_n = &pool_n * &unit;
    let right_n = &claim * &pool_d;
    if left_n <= right_n {
        // Nothing is left for the catalyst: the walk refuses with figures.
        return Ok(native_borrow::KickShares {
            rounding: (BigUint::zero(), BigUint::one()),
            prep: (BigUint::zero(), BigUint::one()),
        });
    }
    let rem_n = left_n - right_n;
    let rem_d = pool_d * unit;
    // Round the surviving share down to 62 decimal places, so the figure the
    // receipt carries is exact, readable and never larger than what is left.
    // Two shares without surviving rotations (rounding, preparation); four with them,
    // so that the feedback rotations keep half of what is left.
    let parts = if survive { 4u32 } else { 2u32 };
    let places = BigUint::from(10u32).pow(62);
    let half = reduce_pair(rem_n * &places / (rem_d * parts), places);
    if half.0.is_zero() {
        return Ok(native_borrow::KickShares {
            rounding: (BigUint::zero(), BigUint::one()),
            prep: (BigUint::zero(), BigUint::one()),
        });
    }
    Ok(native_borrow::KickShares { rounding: half.clone(), prep: half })
}

/// The two shares of the run's budget the ledger's shared kick catalyst
/// reserves: its gradient's rounding, and its preparation's rotations.
fn kick_claim(row: &Value) -> Option<(BigUint, BigUint)> {
    let kick = &row["kick"];
    let read = |key: &str| -> Option<(BigUint, BigUint)> {
        let text = kick[key].as_str()?;
        let (n, d) = text.split_once('/')?;
        Some((n.parse().ok()?, d.parse().ok()?))
    };
    match (read("rounding_share"), read("prep_share")) {
        (Some((rn, rd)), Some((pn, pd))) => {
            // rn/rd + pn/pd
            Some((&rn * &pd + &pn * &rd, rd * pd))
        }
        (Some(one), None) | (None, Some(one)) => Some(one),
        (None, None) => None,
    }
}

/// The design's shared kick catalyst, as the ledger row records it.
fn ledger_kick_width(row: &Value) -> native_borrow::KickWidth {
    let kick = &row["kick"];
    match kick["form"].as_str() {
        Some("b2u") => kick["W"]
            .as_u64()
            .map(|b| native_borrow::KickWidth::B2u { b })
            .unwrap_or_default(),
        Some("b2r") => match (kick["W"].as_u64(), kick["g"].as_u64(), kick["mstar"].as_u64()) {
            (Some(w), Some(g), Some(m)) => native_borrow::KickWidth::B2r {
                w,
                g,
                mstar: m as u32,
            },
            _ => native_borrow::KickWidth::None,
        },
        Some("b3") => native_borrow::KickWidth::B3,
        _ => native_borrow::KickWidth::None,
    }
}

impl Census {
    fn ledger(
        &mut self,
        request: &Value,
        geo: &OrderFindingGeometry,
        product: &Value,
    ) -> Result<&Value> {
        self.ledger_at(
            request,
            geo,
            product,
            &DeltaSpec::default_one_percent(),
            &[],
            &native_borrow::KickShares::quarters(None),
        )
    }

    /// The census at the run's delta: the ancilla-free walk's kick forms size
    /// their catalyst and B3 sites against it, together with the design's
    /// other kicking parts (`ext`).
    fn ledger_at(
        &mut self,
        request: &Value,
        geo: &OrderFindingGeometry,
        product: &Value,
        delta: &DeltaSpec,
        ext: &[native_borrow::CtTerm],
        shares: &native_borrow::KickShares,
    ) -> Result<&Value> {
        let kick_delta = kick_delta_of(delta);
        let mut key = bytes(request);
        key.extend_from_slice(format!("\0n={}", geo.n).as_bytes());
        if let Some((n, d)) = kick_delta {
            key.extend_from_slice(format!("\0delta={n}/{d}").as_bytes());
        }
        for term in ext {
            key.extend_from_slice(
                format!("\0ct={}:{}:{}", term.width, term.t, term.calls).as_bytes(),
            );
        }
        key.extend_from_slice(
            format!(
                "\0shares={}/{}:{}/{}",
                shares.rounding.0, shares.rounding.1, shares.prep.0, shares.prep.1
            )
            .as_bytes(),
        );
        if !method_rules::same(&key, &self.policy) {
            let row = if request["overflow"] == "shave" {
                native_borrow::ledger_shared_at(request, geo, product, kick_delta, ext, shares)
                    .map_err(shave_refusal)?
            } else {
                native_census::derive(request, geo).map_err(|_| "no_component_ledger")?
            };
            self.components = row;
            self.policy = key;
        }
        Ok(&self.components)
    }
}

/// The ancilla-free walk's refusal, typed where the walk says why.
fn shave_refusal(error: String) -> &'static str {
    if let Some(facts) = native_synthesis::take_b3_refusal_facts() {
        crate::json::record_refusal_facts("kick_b3_atlas", facts);
        return "kick_b3_atlas";
    }
    if let Some(rest) = error.strip_prefix("kick_b3_atlas: ") {
        let sites = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok());
        let required = rest
            .rsplit_once("required_ppb=")
            .and_then(|(_, v)| v.trim().parse::<u64>().ok());
        let max_sites = rest
            .split_once("at most ")
            .and_then(|(_, v)| v.split_whitespace().next())
            .and_then(|v| v.parse::<u64>().ok());
        crate::json::record_refusal_facts(
            "kick_b3_atlas",
            json!({"kick_sites": sites, "atlas_max_sites": max_sites,
                   "required_ppb": required}),
        );
        return "kick_b3_atlas";
    }
    if error == "phase leaf beside kick_form" {
        return "phase_leaf_beside_kick_form";
    }
    // The design's other declared losses leave the kick catalyst no share.
    if error.starts_with("B2 rounding exceeds") || error.starts_with("B2r rounding exceeds") {
        return "transform_pool_exhausted";
    }
    "shave_scope"
}

/// A full-board ancilla-free walk takes its phase leaf inside the walk:
/// `uniform` and `cma` kick the taps' rotations (B2 sites; catalytic register
/// kicks with the leaf's cutoff and a rounding claim of at most its
/// `max_error`), `signed_product` makes every grid leaf the signed shell. The
/// design is priced as that walk, by the same accounting as any other.
fn fold_shave_leaf(binding: &Value, plan: &Value, product: &Value) -> Result<Option<(Value, Value)>> {
    if binding["board"] != "full" || binding["request"]["overflow"] != "shave" {
        return Ok(None);
    }
    let mut folded = binding.clone();
    if let Some(leaf) = binding["submitted"]
        .get("submitted_phase_leaf")
        .filter(|l| matches!(l["form"].as_str(), Some("uniform" | "cma" | "signed_product")))
    {
        folded["request"]["phase_leaf"] = leaf.clone();
        folded["submitted"]
            .as_object_mut()
            .ok_or("choices")?
            .remove("submitted_phase_leaf");
    } else {
        return Ok(None);
    }
    let mut inner = crate::methods::resolve(&folded["submitted"], 2, product, true)?;
    if let Some(schedule) = plan["order_finding"].get("schedule") {
        inner["order_finding"]["schedule"] = schedule.clone();
    }
    if let Some(limits) = plan.get("admission_limits") {
        inner["admission_limits"] = limits.clone();
    }
    Ok(Some((folded, inner)))
}

/// Price the reference walk's own rotations. `reserved` is what a shared kick
/// catalyst has already claimed of this run's rotation pool (its gradient's
/// rounding and its preparation): the rotations that survive the kick are
/// synthesised inside what is left, never inside the whole pool.
/// Entry hook of the ledger sums a priced walk has left for the design pricer.
/// Under the `trap-legacy-fold` feature it panics, so a test run proves that no
/// request the design pricer covers still reaches them.
#[cfg(feature = "trap-legacy-fold")]
fn trap_legacy_fold(site: &str) {
    panic!("LEGACY_FOLD_REACHED(forshor_cli): {}", site);
}

#[cfg(not(feature = "trap-legacy-fold"))]
#[inline]
fn trap_legacy_fold(_site: &str) {}

fn reference(row: &Value, choices: &Value, delta: &DeltaSpec) -> Result<Value> {
    reference_reserving(row, choices, delta, kick_claim(row))
}

fn reference_reserving(
    row: &Value,
    choices: &Value,
    delta: &DeltaSpec,
    reserved: Option<(BigUint, BigUint)>,
) -> Result<Value> {
    let parts = row["parts"].as_array().ok_or("missing_components")?;
    let index = number(&row["iqft"])? as usize;
    let rounds = number(&row["widths"]["xW"])?;
    if !parts
        .get(index)
        .is_some_and(|part| part["site"] == "qft" && part["xw"] == rounds && part["count"] == 1)
    {
        return Err("iqft_identity");
    }
    let registers = number(&row["base_registers"])?;
    let measured = choices["submitted_readout"] == "semiclassical";
    let body = registers.checked_sub(rounds).ok_or("exponent_registers")?;
    let (live, extra) = method_rules::live_width(
        body,
        rounds,
        number(&row["measured_extra"])?,
        number(&row["iqft_extra"])?,
        measured,
    )
    .ok_or("workspace_range")?;
    if !measured && row["coherent_extra"] != extra {
        return Err("inconsistent_workspace");
    }
    // The walk's base T, rotations and qubits are one design pass over the
    // ledger. Only a walk the decoder does not write, or one past a limit of the
    // tree, keeps the ledger sums.
    let (base, r, q) = match crate::design::price_full::walk(row, measured) {
        Ok(w) => (w.base_t, w.rotations, w.q),
        Err(e) if crate::design::price_full::ledger_may_answer(&e) => {
            trap_legacy_fold("accounting::reference_reserving part sums");
            let bases = parts
                .iter()
                .map(|p| number(&p["base"]))
                .collect::<Result<Vec<_>>>()?;
            let rotations = parts
                .iter()
                .map(|p| number(&p["rotations"]))
                .collect::<Result<Vec<_>>>()?;
            method_rules::assemble(&bases, &rotations, index, rounds, registers, extra, measured)
                .ok_or("unsupported_component_range")?
        }
        Err(e) => return Err(crate::design::price_full::price_refusal(&e)),
    };
    if q != live + extra {
        return Err("inconsistent_workspace");
    }
    let mut terms = parts.clone();
    if measured {
        terms[index] =
            json!({"site":"feedback","xw":1,"zw":0,"count":rounds-1,"base":0,"rotations":rounds-1});
    }
    // The pool the surviving rotations may spend: delta / 2, less the kick's claim.
    let (pool_n, pool_d) = delta.half_delta();
    let (left_n, left_d) = match &reserved {
        None => (pool_n.clone(), pool_d.clone()),
        Some((cn, cd)) => {
            let num = &pool_n * cd;
            let cut = cn * &pool_d;
            if num <= cut && r > 0 {
                return Err("transform_pool_exhausted");
            }
            (
                if num > cut { num - cut } else { BigUint::zero() },
                &pool_d * cd,
            )
        }
    };
    if !delta.is_explicit {
        let share = BigRat::from_biguints(left_n.clone(), left_d.clone())
            .map(|r| rat_to_f64(&r))
            .unwrap_or(0.005);
        let rate = if r == 0 {
            0.0
        } else {
            (3.075 * (r as f64 / share).log2() + 0.86).max(1.0)
        };
        let t_kind = if row["kick"]["form"] == "b3" { "expected" } else { "FIT" };
        return Ok(
            json!({"Q":q,"T":base as f64+r as f64*rate,"base_T":base,"rotations":r,
            "rate":rate,"delta":"1e-2","widths":row["widths"],"parts":terms,"registers":live,"peak_extra":extra,
            "readout":if measured {"semiclassical"}else{"coherent"},
            "readout_ledger":{"body_registers":body,"exponent_wires":live-body,"feedback":if measured {rounds-1}else{0},
                "body_extra":row["measured_extra"],"active_iqft_extra":if measured {0}else{number(&row["iqft_extra"])?}},
            "readout_rounds":if measured {rounds}else{1},"T_kind":t_kind,
            "scope":"one reference order-finding run; single-run logical circuit cost only"}),
        );
    }
    let (half_n, half_d) = (left_n, left_d);
    let (per_rot, total_t) = DeltaSpec::rs_price_with_pool(
        &BigUint::from(base),
        &BigUint::from(r),
        &half_n,
        &half_d,
    )?;
    // At explicit `"delta": "1e-2"`, keep `(Q, T, rate)` 100% bit-identical to omitted
    // `delta` while still attaching exact rational `T_num`/`T_den`/`rate_num`/`rate_den`.
    let (rate_f, total_f) = if delta.is_default_one_percent() && reserved.is_none() {
        let rate = if r == 0 {
            0.0
        } else {
            (3.075 * (r as f64 / 0.005).log2() + 0.86).max(1.0)
        };
        (rate, base as f64 + r as f64 * rate)
    } else {
        (rat_to_f64(&per_rot), rat_to_f64(&total_t))
    };
    Ok(json!({
        "Q": q,
        "T": total_f,
        "T_num": total_t.num.to_string(),
        "T_den": total_t.den.to_string(),
        "base_T": base,
        "rotations": r,
        "rate": rate_f,
        "rate_num": per_rot.num.to_string(),
        "rate_den": per_rot.den.to_string(),
        "delta": delta.label,
        "delta_num": delta.num.to_string(),
        "delta_den": delta.den.to_string(),
        "rotation_pool": delta.half_delta_str(),
        "widths": row["widths"],
        "parts": terms,
        "registers": live,
        "peak_extra": extra,
        "readout": if measured { "semiclassical" } else { "coherent" },
        "readout_ledger": {
            "body_registers": body,
            "exponent_wires": live - body,
            "feedback": if measured { rounds - 1 } else { 0 },
            "body_extra": row["measured_extra"],
            "active_iqft_extra": if measured { 0 } else { number(&row["iqft_extra"])? }
        },
        "readout_rounds": if measured { rounds } else { 1 },
        "T_kind": "FIT",
        "scope": "one reference order-finding run; single-run logical circuit cost only"
    }))
}

#[allow(dead_code)]
pub fn calculate(
    binding: &Value,
    product: &Value,
    plan: &Value,
    census: &mut Census,
) -> Result<(&'static str, Value)> {
    calculate_with_delta(binding, product, plan, census, &DeltaSpec::default_one_percent())
}

/// Standalone `pp` / `ptp` bill for a compose-overlay leaf (`hwp`, `load_free_leaf_p`).
/// The product's plain bill goes through the compose overlay (`compose::standalone_leaf`);
/// this board then reserves the leaf's own rounding loss from the rotation share
/// `delta / 2` and prices the remaining rotations with Ross-Selinger on what is left, as
/// every other fixed-board leaf is priced (`apply_delta_rescaling`, exact rationals).
fn overlay_leaf_bill(
    binding: &Value,
    product: &Value,
    leaf_v: &Value,
    delta: &DeltaSpec,
) -> Result<Value> {
    use crate::compose::standalone_leaf;
    let leaf = standalone_leaf::parse(leaf_v)?;
    let plain = &product["resources"];
    let width = binding["request"]["widths"]
        .as_array()
        .and_then(|a| a.first())
        .and_then(Value::as_u64)
        .unwrap_or(u64::from(PRIMARY_N));
    let (half_n, half_d) = delta.half_delta();
    let pool_ppb = (&half_n * BigUint::from(1_000_000_000u32) / &half_d)
        .to_u64()
        .ok_or("invalid_delta")?;
    // The overlay refuses a rounding loss larger than the share as `error_limit`; on a fixed
    // board that is the share running out, as for every other leaf.
    let priced = standalone_leaf::price(&binding["request"], plain, width, &leaf, pool_ppb)
        .map_err(|e| if e == "error_limit" { "error_pool_exhausted" } else { e })?;
    let reserved = if priced.reserved_ppb == 0 {
        "0".to_string()
    } else {
        format!("{}/1000000000", priced.reserved_ppb)
    };
    let form = leaf_v["form"].as_str().unwrap_or("");
    // Mixed rounding draws each kickback's rounding at random: its loss is an expectation.
    // Under a fixed seed every shot applies the same rounding.
    let t_kind = if leaf_v["mixed_rounding"] == true && leaf_v.get("seed_policy").is_none_or(|p| p["kind"] != "fixed") {
        "expected"
    } else {
        "deterministic"
    };
    let bill = json!({
        "Q": priced.q_live,
        "Q_disjoint": priced.q_disjoint,
        "base_T": priced.base_t.to_string(),
        "rotations": priced.rotations.to_string(),
        "T_kind": t_kind,
        "attribution": {
            "method": form,
            "rotation_method": "ross_selinger",
            "leaf": priced.evidence,
            "product": {"Q": plain["Q"], "base_T": plain["base_T"], "rotations": plain["rotations"]},
        },
        "error_budget": {"reserved_before_rotations": reserved, "reserved_for": "leaf rounding"},
    });
    apply_delta_rescaling(bill, binding, delta)
}

/// A `signed_product` leaf on a standalone ancilla-free (shave) module.
///
/// There is one shave walk and one Q law for this choice: `native_borrow`'s
/// `signed_shave_product` charges the walk with every grid leaf replaced by the
/// shell (`tariffs::signed_shell`, the same walk and law the full board's
/// ledger charges), plus only the control surcharge the board adds beside the
/// walk, after checking that the same walk without the shell reproduces the
/// product engine's plain charge. Clean qubits beyond the registers are
/// `max(adder_need, leaf_need)`: a shell and an adder never run together.
///
/// A walk that cannot be built is `shave_signed_walk` (an unpriced leaf); a
/// walk that disagrees with the product engine is `unpriced_result` (a fault).
fn shave_signed_product_resources(binding: &Value, product: &Value) -> Result<Option<Value>> {
    let request = &binding["request"];
    if request["overflow"] != "shave"
        || binding["submitted"]["submitted_phase_leaf"]["form"] != "signed_product"
    {
        return Ok(None);
    }
    let resources = if request["mode"] == "PhaseTripleProduct" {
        native_borrow::signed_shave_triple_product(request, product)
    } else if request["mode"] == "PhaseProduct" {
        native_borrow::signed_shave_product(request, product)
    } else {
        return Ok(None);
    }
    .map_err(|e| {
        if std::env::var_os("FORSHOR_TRACE_REFUSAL").is_some() {
            eprintln!("forshor: signed shave walk refused: {e}");
        }
        if e.starts_with(native_borrow::WALK_DISAGREEMENT) {
            "unpriced_result"
        } else {
            "shave_signed_walk"
        }
    })?;
    let mut swapped = product.clone();
    swapped["resources"] = resources;
    Ok(Some(swapped))
}

/// A choice whose own construction divides the run's pool (a primitive, the
/// uniform leaf, the catalytic `cma` leaf with its gradient preparation): it
/// is derived at the run's delta, never priced at 1e-2 and rescaled, because a
/// rescale keeps the 1e-2 preparation share and its T.
fn is_uniform_or_primitive(choices: &Value) -> bool {
    choices.get("submitted_primitive").is_some()
        || matches!(
            choices
                .get("submitted_phase_leaf")
                .and_then(|v| v.get("form"))
                .and_then(Value::as_str),
            Some("uniform" | "cma")
        )
}

pub fn calculate_with_delta(
    binding: &Value,
    product: &Value,
    plan: &Value,
    census: &mut Census,
    delta: &DeltaSpec,
) -> Result<(&'static str, Value)> {
    let (state, bill) = priced_at(binding, product, plan, census, delta)?;
    if binding["board"] == "full" {
        // A block composed in one piece is one opaque design node, so its
        // figures are published through one design pass like every other.
        crate::design::price_full::legacy_pass(state, &bill)?;
    }
    Ok((state, bill))
}

fn priced_at(
    binding: &Value,
    product: &Value,
    plan: &Value,
    census: &mut Census,
    delta: &DeltaSpec,
) -> Result<(&'static str, Value)> {
    let choices = &binding["submitted"];
    let non_default_delta = delta.is_explicit && !delta.is_default_one_percent();
    let geo = &binding_geometry(binding)?;
    if binding["board"] != "full" {
        if choices.get("submitted_primitive").is_none()
            && choices.get("submitted_phase_leaf").is_none()
        {
            let bill = if non_default_delta {
                rescale_bill_for_delta(product["resources"].clone(), binding, delta)?
            } else {
                product["resources"].clone()
            };
            return Ok(("native_product", bill));
        }
        if let Some(lv) = choices
            .get("submitted_phase_leaf")
            .filter(|v| crate::compose::standalone_leaf::is_overlay_leaf(v))
        {
            return Ok(("native_synthesis", overlay_leaf_bill(binding, product, lv, delta)?));
        }
        let signed_walk = shave_signed_product_resources(binding, product)?;
        let product = signed_walk.as_ref().unwrap_or(product);
        let is_primitive = is_uniform_or_primitive(choices);
        let mut bill = if is_primitive && non_default_delta {
            native_synthesis::derive_with_delta(
                binding,
                product,
                None,
                &delta.num,
                &delta.den,
                &delta.label,
            )
        } else {
            native_synthesis::derive(binding, product, None)
        }
        .map_err(|e| {
            if std::env::var_os("FORSHOR_TRACE_REFUSAL").is_some() {
                eprintln!("forshor: synthesis refused: {e}");
            }
            if e.starts_with("kick_b3_atlas: ") {
                shave_refusal(e)
            } else if e == "error_pool_exhausted" || e == "B2 rounding exceeds share" {
                "error_pool_exhausted"
            } else if e == "no_catalytic_shape" {
                "no_catalytic_shape"
            } else if e == native_synthesis::DIRECT_BELOW_FLOOR {
                "direct_below_floor"
            } else {
                "product_overlay"
            }
        })?;
        if non_default_delta {
            if is_primitive {
                bill["delta"] = json!(delta.label);
                bill["delta_num"] = json!(delta.num.to_string());
                bill["delta_den"] = json!(delta.den.to_string());
                bill["rotation_pool"] = json!(delta.half_delta_str());
                if let Some(t_f) = bill["T"].as_f64() {
                    if let Some(t_rat) = f64_to_exact_bigrat(t_f) {
                        bill["T_num"] = json!(t_rat.num.to_string());
                        bill["T_den"] = json!(t_rat.den.to_string());
                    }
                }
            } else {
                bill = rescale_bill_for_delta(bill, binding, delta)?;
            }
        }
        return Ok(("native_synthesis", bill));
    }
    if let Some((folded, inner)) = fold_shave_leaf(binding, plan, product)? {
        let (state, mut bill) = calculate_with_delta(&folded, product, &inner, census, delta)?;
        bill["phase_leaf"] = json!({
            "selection": binding["submitted"]["submitted_phase_leaf"],
            "realized_as": match binding["submitted"]["submitted_phase_leaf"]["form"].as_str() {
                Some("uniform") => "B2 kick at every tap site of the ancilla-free walk",
                Some("cma") => "catalytic register kicks (B2r) in the ancilla-free walk",
                _ => "signed-product shell at every grid leaf of the ancilla-free walk",
            },
            "walk": census.components.get("phase_leaf").cloned().unwrap_or(Value::Null)
        });
        return Ok((state, bill));
    }
    if binding["request"]["sliced_add"] == true {
        let mut original = binding["request"].clone();
        original
            .as_object_mut()
            .ok_or("product_object")?
            .remove("sliced_add");
        let unsliced = census.ledger(&original, geo, product)?;
        // native_sliced::derive checks reference["delta"] == "1e-2". Derive the
        // structural sliced ledger at the default 1e-2 snapshot, then rescale cleanly
        // to the requested delta below.
        let plain = reference(unsliced, choices, &DeltaSpec::default_one_percent())?;
        // A primitive or a pool-dividing leaf is sized against the run's pool
        // (a B2 width, the B3 atlas, a gradient preparation): price it at the
        // run's delta on the sliced census rather than rescaling a 1e-2 sizing.
        if non_default_delta && is_uniform_or_primitive(choices) {
            let mut base = binding.clone();
            let mut validator = forshor_product::Session::default();
            let checked = validator.check(&bytes(&original));
            if checked["ok"] != true {
                return Err("unsliced_policy");
            }
            base["request"] = original;
            let at = reference(unsliced, choices, delta)?;
            let (_, cost) = compose(&base, &checked, plan, unsliced, at, delta)?;
            let mut bill = native_sliced::compose_at(
                binding,
                geo,
                &plain,
                &cost,
                Some((&delta.num, &delta.den, &delta.label)),
            )
            .map_err(|_| "sliced_overlay")?;
            bill["component_source"] = json!("computed");
            return Ok(("native_sliced", bill));
        }
        let mut bill = if let Ok(bill) = native_sliced::derive(binding, geo, &plain) {
            bill
        } else {
            let mut base = binding.clone();
            let mut validator = forshor_product::Session::default();
            let checked = validator.check(&bytes(&original));
            if checked["ok"] != true {
                return Err("unsliced_policy");
            }
            base["request"] = original;
            let (_, cost) = compose(
                &base,
                &checked,
                plan,
                unsliced,
                plain.clone(),
                &DeltaSpec::default_one_percent(),
            )?;
            native_sliced::compose(binding, geo, &plain, &cost).map_err(|_| "sliced_overlay")?
        };
        if non_default_delta {
            bill = rescale_bill_for_delta(bill, binding, delta)?;
        }
        bill["component_source"] = json!("computed");
        return Ok(("native_sliced", bill));
    }
    // A catalytic phase step on the ancilla-free walk is an AF-B2r kick of
    // its own step's sites on the run's one gradient (ForShor
    // `KScopes.ofDecl`'s `stepForm`); the walk builds it (`phase_steps`).
    let stepped;
    let binding = match shave_phase_steps(binding) {
        Some(steps) => {
            let mut b = binding.clone();
            b["request"]["phase_steps"] = steps;
            stepped = b;
            &stepped
        }
        None => binding,
    };
    let ext = ct_terms(choices, &binding["request"], geo);
    let shares = kick_shares(binding, delta)?;
    let row = census.ledger_at(&binding["request"], geo, product, delta, &ext, &shares)?;
    let reference = reference(row, choices, delta)?;
    let measured = choices["submitted_readout"] == "semiclassical";
    let explicit_iqft = choices["submitted_full_run"]["design"]["qft"]
        .get("exponent")
        .is_some();
    // Fixed templates borrow within the arithmetic operands only. Table
    // evidence covers row restoration, not physical or circuit fidelity.
    // Compute expected feedback dynamically from `widths.xW` (`m - 1`, preserving `4094` at `n = 2048`).
    let expected_feedback = row["widths"]["xW"]
        .as_u64()
        .and_then(|m| m.checked_sub(1));
    let feedback_ready = !measured
        || expected_feedback.is_some_and(|exp| {
            exp > 0 && reference["readout_ledger"]["feedback"].as_u64() == Some(exp)
        });
    let table_restored = matches!(
        product["table_evidence"].as_str(),
        Some("verified_matrix_and_columns" | "verified_matrix")
    );
    if !method_rules::readout_ok(
        measured,
        explicit_iqft,
        table_restored,
        false,
        feedback_ready,
    ) {
        return Err("readout_contract");
    }
    // The ancilla-free walk, with or without one borrowed outside qubit.
    let ancilla_free = matches!(row["borrow"].as_str(), Some("internal" | "external"));
    if ancilla_free && choices["submitted_comparator"] == "HRS-PP-hybrid" {
        let mut bill =
            native_j5hybrid::derive_at(binding, geo, row, kick_delta_of(delta)).map_err(|reason| {
                if std::env::var_os("FORSHOR_TRACE_REFUSAL").is_some() {
                    eprintln!("forshor: j5 hybrid refused: {reason}");
                }
                match reason.as_str() {
                    "hybrid synthesis pool exhausted" => "transform_pool_exhausted",
                    "kick_b3_atlas" => match native_j5hybrid::last_kick_b3_refusal() {
                        Some(text) => shave_refusal(text),
                        None => "kick_b3_atlas",
                    },
                    "AF hybrid selective kick beside kick form" => "j5_hybrid_kick_form",
                    _ => "j5_hybrid_overlay",
                }
            })?;
        if non_default_delta {
            bill = rescale_bill_for_delta(bill, binding, delta)?;
        }
        bill["component_source"] = json!("computed");
        return Ok(("native_j5_hybrid", bill));
    }
    let (state, mut bill) = compose(binding, product, plan, row, reference.clone(), delta)?;
    if non_default_delta && state != "native_order_finding" {
        if state == "native_synthesis" && is_uniform_or_primitive(choices) {
            bill["delta"] = json!(delta.label);
            bill["delta_num"] = json!(delta.num.to_string());
            bill["delta_den"] = json!(delta.den.to_string());
            bill["rotation_pool"] = json!(delta.half_delta_str());
            if let Some(t_f) = bill["T"].as_f64() {
                if let Some(t_rat) = f64_to_exact_bigrat(t_f) {
                    bill["T_num"] = json!(t_rat.num.to_string());
                    bill["T_den"] = json!(t_rat.den.to_string());
                }
            }
        } else {
            bill = rescale_bill_for_delta(bill, binding, delta)?;
        }
    }
    if ancilla_free {
        bill["circuit"] = json!("j5");
        bill["borrow"] = row["borrow"].clone();
        // The walk's one shared kick catalyst, with the shares of the run's
        // budget its rounding and its preparation each reserve.
        if !row["kick"].is_null() {
            let mut k = row["kick"].clone();
            if measured && k["form"] == "b3" && k["external_sites"].as_u64() == Some(0) {
                if let Some(bs) = k["body_sites"].as_u64() {
                    k["sites"] = json!(bs);
                    k["kick_sites"] = json!(bs);
                }
                if let Some(bp) = k["body_phase_T"].as_u64() {
                    k["phase_T"] = json!(bp);
                }
            }
            bill["kick"] = k;
        }
        bill["pre_overlay_phase_peaks"] = row["phasePeaks"].clone();
        bill["currency"] = row["currency"].clone();
        bill["pre_overlay_readout_ledger"] = reference["readout_ledger"].clone();
        bill["readout"] = reference["readout"].clone();
        if state != "native_order_finding" {
            let mut active = reference["readout_ledger"].clone();
            let iqft = if measured {
                0
            } else if let Some(site) = bill["changes"].get("exponent") {
                number(&site["workspace"])?
            } else if let Some(site) = bill["attribution"]["sites"].get("exponent") {
                number(&site["workspace"])? + u64::from(site["channel_here"] == true)
            } else {
                number(&row["iqft_extra"])?
            };
            active["active_iqft_extra"] = json!(iqft);
            // The body's own peak: the template step's `unit + max(2, negation)`,
            // or the row's widest phase when its adders hold more (Gidney).
            let mut body = 3u64.max(number(&row["measured_extra"]).unwrap_or(0));
            for name in [
                "data", "work", "scratch", "step1", "step2", "step4", "step5", "feedback",
            ] {
                if let Some(site) = bill["changes"].get(name) {
                    body = body.max(number(&site["workspace"])?);
                }
                if let Some(site) = bill["attribution"]["sites"].get(name) {
                    body = body
                        .max(number(&site["workspace"])? + u64::from(site["channel_here"] == true));
                }
            }
            active["body_extra"] = json!(body);
            let resident = bill["catalyst"]
                .as_u64()
                .or_else(|| bill["attribution"]["resident"].as_u64())
                .unwrap_or(0);
            active["resident"] = json!(resident);
            if number(&bill["Q"])? != number(&reference["registers"])? + body.max(iqft) + resident {
                return Err("j5_peak_mismatch");
            }
            bill["readout_ledger"] = active;
        }
        let counts = if measured {
            &row["body_counts"]
        } else {
            &row["coherent_counts"]
        };
        bill["pre_overlay_counts"] = counts.clone();
        if state == "native_order_finding" {
            bill["phasePeaks"] = row["phasePeaks"].clone();
            bill["shaveCensus"] = counts.clone();
            let rot_c = number(&bill["rotations"])?;
            let rot_eps = if rot_c == 0 {
                f64::INFINITY
            } else if !non_default_delta {
                0.005 / rot_c as f64
            } else {
                let (hn, hd) = delta.half_delta();
                crate::transforms::lower(&hn, &(hd * BigUint::from(rot_c.max(1))))?
            };
            bill["rotation_eps"] = json!(rot_eps);
            return Ok(("native_shave", bill));
        }
    }
    Ok((state, bill))
}

// Only arithmetic CT retains product twiddles. Bind the selected policy and
// width here, then let the ordinary site owner allocate synthesis and error.
fn synthesis(binding: &Value, product: &Value, row: &Value, delta: &DeltaSpec) -> Result<Value> {
    let geo = &binding_geometry(binding)?;
    let drivers = &binding["submitted"]["submitted_aqft_driver"];
    let mut components = std::borrow::Cow::Borrowed(row);
    if binding["submitted"]["submitted_full_run"]["design"]["phase_product"]
        .as_object()
        .is_some_and(|steps| steps.values().any(|v| v["backend"] == "catalytic"))
    {
        if let Err(e) = native_synthesis::precheck_full_b3_and_leaf(
            binding,
            row,
            &delta.num,
            &delta.den,
            &delta.label,
        ) {
            return Err(match e.as_str() {
                _ if e.starts_with("kick_b3_atlas: ") => shave_refusal(e),
                "error_pool_exhausted" => "transform_pool_exhausted",
                "R:leaf-no-site" => "R:leaf-no-site",
                _ => "full_overlay",
            });
        }
        components.to_mut()["phase_changes"] = crate::transforms::step_changes(binding, row)?;
    }
    for (role, name, width) in [
        ("work", "work", geo.work_w),
        ("dataCarry", "data", geo.data_carry_w),
        ("scratch", "scratch", geo.scratch_w),
    ] {
        if drivers[role]["choice"] != "arithmeticCT" {
            continue;
        }
        let t = number(&drivers[role]["t"])?;
        let request = &binding["request"];
        let (base, rotations, workspace) = if request["overflow"] == "shave" {
            native_borrow::arithmetic_ct_shared(
                request,
                geo,
                width,
                t,
                kick_delta_of(delta),
                ledger_kick_width(row),
            )
            .map_err(|_| "shave_ct_range")?
        } else {
            let (b, r, w, _, _) =
                native_census::arithmetic_ct(request, geo, width, t).map_err(|_| "ct_range")?;
            (b, r, w)
        };
        components.to_mut()["arithmetic_ct"][name] =
            json!({"t":t,"width":width,"base":base,"rotations":rotations,"workspace":workspace});
    }
    let is_primitive = is_uniform_or_primitive(&binding["submitted"]);
    let res = if is_primitive && delta.is_explicit && !delta.is_default_one_percent() {
        native_synthesis::derive_with_delta(
            binding,
            product,
            Some(&components),
            &delta.num,
            &delta.den,
            &delta.label,
        )
    } else {
        native_synthesis::derive(binding, product, Some(&components))
    };
    res.map_err(|e| match e.as_str() {
        _ if std::env::var_os("FORSHOR_TRACE_REFUSAL").is_some() && {
            eprintln!("forshor: full overlay refused: {e}");
            false
        } =>
        {
            unreachable!()
        }
        _ if e.starts_with("kick_b3_atlas: ") => shave_refusal(e.clone()),
        "error_pool_exhausted" | "B2 rounding exceeds share" => "transform_pool_exhausted",
        "R:leaf-no-site" => "R:leaf-no-site",
        "different product shell required for J5" => "j5_shell_not_derived",
        native_synthesis::DIRECT_BELOW_FLOOR => "direct_below_floor",
        "unsupported full CMA angle census" => "full_cma_census",
        _ => "full_overlay",
    })
}

fn compose(
    binding: &Value,
    product: &Value,
    plan: &Value,
    row: &Value,
    reference: Value,
    delta: &DeltaSpec,
) -> Result<(&'static str, Value)> {
    let geo = &binding_geometry(binding)?;
    let choices = &binding["submitted"];
    let plain = choices.as_object().is_some_and(|m| {
        m.keys()
            .all(|k| k == "submitted_readout" || k == "submitted_comparator" && m[k] == "scratch")
    });
    let (state, mut bill) = if plain {
        ("native_order_finding", reference)
    } else if choices["submitted_full_run"]["design"]["phase_product"]
        .as_object()
        .is_some_and(|steps| steps.values().any(|s| s["backend"] == "selective_kick"))
    {
        (
            "native_kick",
            native_kicks::derive(binding, geo, &reference, &plan["order_finding"]).map_err(|error| {
                match error {
                    "internal tap expansion"
                    | "controlled_census_scope"
                    | "controlled_internal_scope"
                    | "census_budget_exceeded"
                    | "grow leaf expansion"
                    | "grow enumeration bound"
                    | "kick companion construction"
                    | "synthesis calibration" => error,
                    _ => "kick_accounting",
                }
            })?,
        )
    } else if choices["submitted_comparator"] == "HRS-PP-hybrid" {
        (
            "native_hybrid",
            native_hrs::derive_at(binding, geo, row, &plan["order_finding"], kick_delta_of(delta)).map_err(
                |reason| match reason.as_str() {
                    "hybrid synthesis pool exhausted" => "transform_pool_exhausted",
                    "stacked approximate family" => "stacked_driver",
                    "phase_grid_unavailable" => "phase_grid_unavailable",
                    "phase_grid_boundary" => "phase_grid_boundary",
                    "no_catalytic_shape" => "no_catalytic_shape",
                    "phase_grid_limit" => "phase_grid_limit",
                    "census_budget_exceeded" => "census_budget_exceeded",
                    "component_worker_error" => "component_worker_error",
                    "hybrid_phase_placement" => "hybrid_phase_placement",
                    "kick_b3_atlas" => match native_hrs::last_b3_refusal() {
                        Some(text) => shave_refusal(text),
                        None => "kick_b3_atlas",
                    },
                    _ => "hybrid_overlay",
                },
            )?,
        )
    } else {
        match crate::transforms::price_at(
            &reference,
            binding,
            plan,
            kick_delta_of(delta),
            ledger_kick_width(row),
            kick_claim(row),
        ) {
            Ok(bill) => ("native_transform", bill),
            Err("transform_pool_exhausted") => return Err("transform_pool_exhausted"),
            Err(
                reason @ ("phase_grid_unavailable"
                | "phase_grid_boundary"
                | "no_catalytic_shape"
                | "census_budget_exceeded"
                | "component_worker_error"
                | "phase_grid_limit"
                | "grow_leaf_scope"
                | "round_factor_scope"),
            ) => return Err(reason),
            Err(_) => ("native_synthesis", synthesis(binding, product, row, delta)?),
        }
    };
    bill["component_source"] = if [&bill["attribution"]["phase_changes"], &bill["changes"]]
        .iter()
        .any(|value| {
            value
                .as_object()
                .is_some_and(|changes| changes.values().any(|v| v.get("grid_root").is_some()))
        }) {
        json!("computed_with_calibrated_phase_grid")
    } else {
        json!("computed")
    };
    Ok((state, bill))
}

/// Compute the binary receipt's `rotation_price` object (plus `prep_rotation_price` when
/// catalyst preparation is direct-priced finer than `2^-56`) for any `pp`, `ptp`, or `full`
/// run that prices direct rotations finer than `2^-56` (both `LIVE_TABLE` and `BOUND`).
/// Returns `(rotation_price, unranked_wait)`.
pub(crate) fn direct_rotation_receipt_for_bill(
    bill: &Value,
    binding: &Value,
    delta: &DeltaSpec,
) -> Option<(Value, bool)> {
    let rotations = bill
        .get("rotations")
        .and_then(parse_biguint_value)
        .or_else(|| {
            bill.get("counts")
                .and_then(|c| c.get("rotation"))
                .and_then(parse_biguint_value)
        })
        .or_else(|| {
            bill.get("error_budget")
                .and_then(|eb| eb.get("rotation_count"))
                .and_then(parse_biguint_value)
        })
        .unwrap_or_else(BigUint::zero);

    let (half_n, half_d) = delta.half_delta();
    let (res_n, res_d) = if let Some(eb) = bill.get("error_budget") {
        if let Some(s) = eb.get("reserved_before_rotations").and_then(Value::as_str) {
            parse_internal_fraction_str(s).ok()?
        } else {
            collect_reserved_from_submitted(&binding["submitted"]).ok()?
        }
    } else if let Some(b) = bill.get("budget") {
        if let Some(den) = b.get("denominator").and_then(parse_biguint_value) {
            if den.is_zero() {
                return None;
            }
            let mut used = BigUint::zero();
            for key in [
                "reserved",
                "preparation",
                "cut_units",
                "family_units",
                "phase_units",
                "prep_units",
                "rounding_units",
                "preparation_units",
            ] {
                if let Some(u) = b.get(key).and_then(parse_biguint_value) {
                    used += u;
                }
            }
            reduce_pair(used, den)
        } else if b.get("residualEps").is_some() {
            let dev = b.get("deviation").and_then(Value::as_f64).unwrap_or(0.0);
            let prep_b = b.get("prepBudget").and_then(Value::as_f64).unwrap_or(0.0);
            let dev_r = f64_to_exact_bigrat(dev)?;
            let prep_r = f64_to_exact_bigrat(prep_b)?;
            let sum_r = dev_r.add(&prep_r);
            let sum_num = sum_r.num.to_biguint()?;
            (sum_num, sum_r.den)
        } else {
            collect_reserved_from_submitted(&binding["submitted"]).ok()?
        }
    } else {
        collect_reserved_from_submitted(&binding["submitted"]).ok()?
    };

    let sampled_sha =
        crate::digest(forshor_schema::rotation_pricing::SAMPLED_MEAN_TABLE_JSON.as_bytes());

    let mut main_rp: Option<(Value, bool)> = None;
    if !rotations.is_zero() {
        let method_part = extract_method_partition(bill, binding, &rotations);
        if method_part.contains_key("direct") {
            if let Some((avail_n, avail_d)) = sub_frac_nonneg(&half_n, &half_d, &res_n, &res_d) {
                if !avail_n.is_zero() {
                    let (eps_n, eps_d) = reduce_pair(avail_n, &avail_d * &rotations);
                    if native_synthesis::is_finer_than_56_bits(&eps_n, &eps_d) {
                        if let Ok(price) = native_synthesis::direct_rotation_price(
                            &eps_n,
                            &eps_d,
                            native_synthesis::RotationBasis::V111Live,
                        ) {
                            let rj = native_synthesis::rotation_price_receipt_json(
                                &price,
                                &eps_n,
                                &eps_d,
                                &sampled_sha,
                            );
                            main_rp = Some((rj, !price.rankable));
                        }
                    }
                }
            }
        }
    }

    // Also check catalyst preparation rotations when global synthesis is `direct`.
    let prep_method = bill["attribution"]["prep_method"].as_str();
    let prep_prec = &bill["attribution"]["prep_precision"];
    let mut prep_rp: Option<(Value, bool)> = None;
    if prep_method == Some("direct") && prep_prec.is_object() {
        if let (Some(share_str), Some(count)) = (
            prep_prec.get("share").and_then(Value::as_str),
            prep_prec.get("count").and_then(Value::as_u64).filter(|&c| c > 0),
        ) {
            if let Ok((pn, pd)) = parse_internal_fraction_str(share_str) {
                let (eps_n, eps_d) = reduce_pair(pn, pd * BigUint::from(count));
                if native_synthesis::is_finer_than_56_bits(&eps_n, &eps_d) {
                    if let Ok(price) = native_synthesis::direct_rotation_price(
                        &eps_n,
                        &eps_d,
                        native_synthesis::RotationBasis::V111Live,
                    ) {
                        let rj = native_synthesis::rotation_price_receipt_json(
                            &price,
                            &eps_n,
                            &eps_d,
                            &sampled_sha,
                        );
                        prep_rp = Some((rj, !price.rankable));
                    }
                }
            }
        }
    }

    match (main_rp, prep_rp) {
        (Some((mut mr, mw)), Some((pr, pw))) => {
            mr["prep_rotation_price"] = pr;
            Some((mr, mw || pw))
        }
        (Some(m), None) => Some(m),
        (None, Some(p)) => Some(p),
        (None, None) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn delta_spec_parsing_monotonic_pricing_and_refusals() {
        let d_def = DeltaSpec::parse_opt(None).unwrap();
        assert!(!d_def.is_explicit);
        assert_eq!(d_def.half_delta_str(), "1/200");

        let d_3e4 = DeltaSpec::parse_opt(Some(&json!("3e-4"))).unwrap();
        assert_eq!(d_3e4.half_delta_str(), "3/20000");

        let d_1e4 = DeltaSpec::parse_opt(Some(&json!("1e-4"))).unwrap();
        assert_eq!(d_1e4.half_delta_str(), "1/20000");

        let d_1e6 = DeltaSpec::parse_opt(Some(&json!("1e-6"))).unwrap();
        assert_eq!(d_1e6.half_delta_str(), "1/2000000");

        let d_arr = DeltaSpec::parse_opt(Some(&json!([3, 10000]))).unwrap();
        assert_eq!(d_arr.half_delta(), d_3e4.half_delta());

        let base = BigUint::from(1000u64);
        let rots = BigUint::from(4096u64);
        let (h0, d0) = d_def.half_delta();
        let (h1, d1) = d_3e4.half_delta();
        let (h2, d2) = d_1e6.half_delta();
        let (r0, t0) = DeltaSpec::rs_price_with_pool(&base, &rots, &h0, &d0).unwrap();
        let (r1, t1) = DeltaSpec::rs_price_with_pool(&base, &rots, &h1, &d1).unwrap();
        let (r2, t2) = DeltaSpec::rs_price_with_pool(&base, &rots, &h2, &d2).unwrap();
        assert!(rat_to_f64(&r0) < rat_to_f64(&r1) && rat_to_f64(&r1) < rat_to_f64(&r2));
        assert!(rat_to_f64(&t0) < rat_to_f64(&t1) && rat_to_f64(&t1) < rat_to_f64(&t2));

        for bad in [
            json!("0"),
            json!("0e-2"),
            json!("-1e-2"),
            json!("1"),
            json!("1e-0"),
            json!("1/1"),
            json!("1/0"),
            json!("1e-61"),
            json!("abc"),
            json!([0, 100]),
            json!([1, 1]),
            json!(true),
        ] {
            assert_eq!(DeltaSpec::parse_opt(Some(&bad)), Err("invalid_delta"), "bad={bad}");
        }
    }

    #[test]
    fn prep_t_included_in_exact_t_num_t_den() {
        let binding = json!({"board": "full", "submitted": {}});
        let delta = DeltaSpec::parse_opt(Some(&json!("9e-3"))).unwrap();
        let bill = json!({
            "Q": 9000,
            "base_T": 100000,
            "rotations": 1000,
            "prep_T": 1928.25,
            "T": 150000.0,
        });
        let scaled = rescale_bill_for_delta(bill, &binding, &delta).unwrap();
        let tn = scaled["T_num"].as_str().unwrap();
        let td = scaled["T_den"].as_str().unwrap();
        assert!(tn.bytes().all(|b| b.is_ascii_digit()));
        assert!(td.bytes().all(|b| b.is_ascii_digit()));
        let t_rat = BigRat::parse_str_pair(tn, td).unwrap();
        let t_from_rat: f64 = t_rat.to_decimal_string(12).parse().unwrap();
        let t_disp = scaled["T"].as_f64().unwrap();
        assert!((t_from_rat - t_disp).abs() < 1e-6, "T_num/T_den={t_from_rat} != T={t_disp}");
    }

    #[test]
    fn explicit_1e2_short_circuits_and_delta_rescale_invariants() {
        // Explicit "delta": "1e-2" MUST short-circuit rescale_bill_for_delta byte-identically!
        let d_1e2 = DeltaSpec::parse_opt(Some(&json!("1e-2"))).unwrap();
        assert!(d_1e2.is_explicit && d_1e2.is_default_one_percent());
        let orig = json!({"Q": 5003, "T": 540736466332.2338, "base_T": 1000, "rotations": 5000});
        let binding_hyb = json!({
            "board": "full",
            "submitted": {
                "submitted_full_run": {
                    "design": {
                        "synthesis": {"global": "mixed_fallback"}
                    }
                }
            }
        });
        assert_eq!(
            rescale_bill_for_delta(orig.clone(), &binding_hyb, &d_1e2).unwrap(),
            orig
        );

        let d_9e3 = DeltaSpec::parse_opt(Some(&json!("9e-3"))).unwrap();

        // Honor `submitted_full_run.design.synthesis` (`mixed_fallback`) & `method_counts`,
        // NEVER overwrite with Ross-Selinger!
        let bill_mf = json!({
            "Q": 5003,
            "base_T": 100000,
            "rotations": 1000000,
            "prep_T": 464.75,
            "method_counts": {"mixed_fallback": 1000000},
            "T": 25000000.0
        });
        let scaled_mf = apply_delta_rescaling(bill_mf, &binding_hyb, &d_9e3).unwrap();
        let bill_rs = json!({
            "Q": 5003,
            "base_T": 100000,
            "rotations": 1000000,
            "prep_T": 464.75,
            "method_counts": {"ross_selinger": 1000000},
            "T": 100000000.0
        });
        let scaled_rs = apply_delta_rescaling(bill_rs, &json!({"board":"full","submitted":{}}), &d_9e3).unwrap();
        // mixed_fallback T is much smaller (~3x lower rate) than Ross-Selinger!
        assert!(
            scaled_mf["T"].as_f64().unwrap() < scaled_rs["T"].as_f64().unwrap() * 0.5,
            "mixed_fallback must not be overwritten with RS: mf={} rs={}",
            scaled_mf["T"], scaled_rs["T"]
        );

        // Preserve `- attribution.shell_saving_T` on `signed_product` rows!
        let bill_signed = json!({
            "Q": 4207,
            "T": 23661215.0,
            "attribution": {
                "method": "signed_product",
                "base_T": 20000000,
                "shell_saving_T": 1260000,
                "rotations": 100000
            },
            "error_budget": {
                "pool": "1/200",
                "for_rotations": "1/200",
                "rotation_count": 100000,
                "unallocated": "0",
                "reserved_before_rotations": "0"
            }
        });
        let bill_nosave = json!({
            "Q": 4207,
            "T": 24921215.0,
            "attribution": {
                "method": "signed_product",
                "base_T": 20000000,
                "shell_saving_T": 0,
                "rotations": 100000
            },
            "error_budget": {
                "pool": "1/200",
                "for_rotations": "1/200",
                "rotation_count": 100000,
                "unallocated": "0",
                "reserved_before_rotations": "0"
            }
        });
        let b_pp = json!({"board": "pp", "submitted": {"submitted_phase_leaf": {"form": "signed_product"}}});
        let s_saved = apply_delta_rescaling(bill_signed, &b_pp, &d_9e3).unwrap();
        let s_nosave = apply_delta_rescaling(bill_nosave, &b_pp, &d_9e3).unwrap();
        let diff_save = s_nosave["T"].as_f64().unwrap() - s_saved["T"].as_f64().unwrap();
        assert!((diff_save - 1_260_000.0).abs() < 1e-6, "shell_saving_T diff={diff_save}");

        // Never apply `leaf_method` to coherent `exponent` IQFT rotations!
        let bill_coh_leaf = json!({
            "Q": 13483,
            "T": 1000000.0,
            "attribution": {
                "base_T": 500000,
                "rotations": 10000,
                "shell_saving_T": 0,
                "sites": {
                    "step1": {"rotations": 9000, "method": "mixed_fallback"},
                    "exponent": {"rotations": 1000, "method": "ross_selinger"}
                }
            },
            "error_budget": {
                "pool": "1/200",
                "for_rotations": "1/200",
                "rotation_count": 10000,
                "unallocated": "0",
                "reserved_before_rotations": "0"
            }
        });
        let bill_all_mf = json!({
            "Q": 13483,
            "T": 1000000.0,
            "attribution": {
                "base_T": 500000,
                "rotations": 10000,
                "shell_saving_T": 0,
                "sites": {
                    "step1": {"rotations": 9000, "method": "mixed_fallback"},
                    "exponent": {"rotations": 1000, "method": "mixed_fallback"}
                }
            },
            "error_budget": {
                "pool": "1/200",
                "for_rotations": "1/200",
                "rotation_count": 10000,
                "unallocated": "0",
                "reserved_before_rotations": "0"
            }
        });
        let b_leaf_full = json!({
            "board": "full",
            "submitted": {
                "submitted_phase_leaf": {"form": "rotations", "method": "mixed_fallback"}
            }
        });
        let s_coh = apply_delta_rescaling(bill_coh_leaf, &b_leaf_full, &d_9e3).unwrap();
        let s_all = apply_delta_rescaling(bill_all_mf, &b_leaf_full, &d_9e3).unwrap();
        // Coherent exponent staying RS costs strictly MORE than applying mixed_fallback to exponent!
        assert!(
            s_coh["T"].as_f64().unwrap() > s_all["T"].as_f64().unwrap() + 10000.0,
            "exponent IQFT must stay RS: coh={} all_mf={}",
            s_coh["T"], s_all["T"]
        );

        // Preserve `attribution.prep_T` when top-level `prep_T` is absent!
        let bill_attr_prep = json!({
            "Q": 9292,
            "T": 1000000.0,
            "attribution": {
                "base_T": 500000,
                "rotations": 4094,
                "prep_T": 2149.77,
                "shell_saving_T": 0
            },
            "error_budget": {
                "pool": "1/200",
                "for_rotations": "9/4000",
                "rotation_count": 4094,
                "unallocated": "0",
                "reserved_before_rotations": "11/4000"
            }
        });
        let mut bill_no_prep = bill_attr_prep.clone();
        bill_no_prep["attribution"]["prep_T"] = json!(0.0);
        let s_wp = apply_delta_rescaling(bill_attr_prep, &json!({"board":"full","submitted":{}}), &d_9e3).unwrap();
        let s_np = apply_delta_rescaling(bill_no_prep, &json!({"board":"full","submitted":{}}), &d_9e3).unwrap();
        assert!(
            ((s_wp["T"].as_f64().unwrap() - s_np["T"].as_f64().unwrap()) - 2149.77).abs() < 1e-6,
            "attribution.prep_T dropped"
        );

        // Preserve `native_kicks` represented-sine ledger (`deviation + prepBudget`)!
        let bill_kick = json!({
            "Q": 9289,
            "T": 1000000.0,
            "base_T": 500000,
            "rotations": 8000,
            "prep_T": 1500.0,
            "budget": {
                "pool": 0.005,
                "eps0": 5e-7,
                "residualEps": 5e-7,
                "deviation": 0.0005,
                "prepBudget": 0.0005,
                "synthesis": 0.004,
                "spent": 0.005
            },
            "attribution": {
                "methods": {"step1": {"rotations": 8000, "method": "ross_selinger"}}
            }
        });
        // With deviation+prepBudget = 0.001, at delta = 1e-3 (pool = 0.0005 < 0.001) MUST refuse!
        let d_1e3 = DeltaSpec::parse_opt(Some(&json!("1e-3"))).unwrap();
        assert_eq!(
            apply_delta_rescaling(bill_kick.clone(), &json!({"board":"full","submitted":{}}), &d_1e3),
            Err("transform_pool_exhausted")
        );
        // At delta = 9e-3 (pool = 0.0045 > 0.001), succeeds and uses avail = 0.0035 (NOT 0.0045)!
        let s_kick = apply_delta_rescaling(bill_kick, &json!({"board":"full","submitted":{}}), &d_9e3).unwrap();
        assert_eq!(s_kick["rotation_pool"], "9/2000");

        // Parse >128-digit (~1,400-digit `2^2347`) internal fraction cleanly!
        let big_den = (BigUint::from(7u32) << 4400usize) * BigUint::from(10u32).pow(62);
        let big_num = &big_den / BigUint::from(1000u32);
        assert!(big_den.to_string().len() > 1300);
        let big_frac = format!("{big_num}/{big_den}");
        let bill_big = json!({
            "Q": 9209,
            "T": 1000000.0,
            "attribution": {"base_T": 500000, "rotations": 10000, "shell_saving_T": 0},
            "error_budget": {
                "pool": "1/200",
                "for_rotations": "1/250",
                "rotation_count": 10000,
                "unallocated": "0",
                "reserved_before_rotations": big_frac
            }
        });
        let s_big = apply_delta_rescaling(bill_big, &json!({"board":"full","submitted":{}}), &d_9e3).unwrap();
        assert!(s_big["T"].as_f64().unwrap() > 500000.0);
        assert!(settle_for_delta(
            &json!({
                "Q": 9209, "registers": 8796, "peak_extra": 413, "borrow": "grow",
                "attribution": {"registers": 8796, "peak_including_channel": 413},
                "error_budget": s_big["error_budget"]
            }),
            &d_9e3
        )
        .is_ok());

        // Allow `lhs == rhs` (zero remaining pool) when `rotation_count == 0`!
        let bill_zero_rot = json!({
            "Q": 4833,
            "T": 26478500.0,
            "error_budget": {
                "pool": "1/200",
                "for_rotations": "0",
                "rotation_count": 0,
                "unallocated": "0",
                "reserved_before_rotations": "5e-3"
            }
        });
        let s_z = apply_delta_rescaling(bill_zero_rot.clone(), &json!({"board":"pp","submitted":{}}), &d_1e2).unwrap();
        assert_eq!(s_z["error_budget"]["unallocated"], "0");
        assert_eq!(s_z["error_budget"]["for_rotations"], "0");
        // Strictly refuse `lhs == rhs` when `rotation_count > 0`!
        let mut bill_nonzero_rot = bill_zero_rot;
        bill_nonzero_rot["error_budget"]["rotation_count"] = json!(1);
        assert_eq!(
            apply_delta_rescaling(bill_nonzero_rot, &json!({"board":"pp","submitted":{}}), &d_1e2),
            Err("error_pool_exhausted")
        );
    }

    /// The composed-design walk (`native_j5param::walk::Walk`) and the board
    /// walk (`native_borrow::shave_walk_charge`) are separate code; with the
    /// signed-product shell at every grid leaf they must build the same
    /// circuit: the same Toffoli-class units, rotations, shell need and
    /// workspace, for every band set, adder and width, square or rectangular.
    #[test]
    fn compose_walk_and_board_walk_build_the_same_signed_shells() {
        let k2 = json!({"threshold": 14, "k": 2, "points": [[false, 0], [false, -1], [false, 1]],
            "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0],
                    [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]});
        let k3 = json!({"threshold": 81, "k": 3,
            "points": [[false, 0], [false, 1], [true, 0], [false, -1], [false, -2]],
            "ops": [[3, 1, 2, 0, 0], [3, 1, 0, 0, 0], [4, 0], [4, 1], [4, 2], [2, 1],
                    [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [3, 0, 1, 0, 0], [3, 1, 0, 0, 0],
                    [3, 1, 2, 0, 1], [4, 0], [4, 1], [2, 1], [3, 1, 2, 0, 1], [0, 0, 1],
                    [3, 0, 1, 0, 0], [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [1, 1, 1]]});
        let band_sets = [vec![k2.clone()], vec![k3.clone()], vec![k3, k2]];
        let shapes = [(64, 64), (100, 73), (73, 100), (300, 257), (1100, 1101), (2048, 2048)];
        for bands in &band_sets {
            for gidney in [false, true] {
                for &(x, z) in &shapes {
                    let mut req = json!({"mode": "PhaseProduct", "bands": bands,
                        "exact_widths": true, "overflow": "shave", "scratch_negation": false});
                    if gidney {
                        req["adder"] = json!("gidney");
                    }
                    let board = native_borrow::shave_walk_charge(&req, x, z, false, true)
                        .expect("board walk");
                    let compose = native_j5param::walk::Walk::new(bands)
                        .expect("compose bands")
                        .with_signed_leaf()
                        .with_adder(forshor_schema::PricedAdder::from_bool(gidney))
                        .signed(x, z)
                        .expect("compose walk");
                    let (base, rotations) = compose.charge().expect("compose charge");
                    let at = format!("bands {} gidney {gidney} {x}x{z}", bands.len());
                    assert_eq!(board.base / 4, base / 4, "Toffoli-class units, {at}");
                    assert_eq!(board.rotations, rotations, "rotations, {at}");
                    assert_eq!(u64::from(board.leaf_need), compose.leaf_need(), "shell need, {at}");
                    assert_eq!(board.workspace(), compose.workspace(), "workspace, {at}");
                    assert!(board.leaf_need > 0, "a shell was built, {at}");
                }
            }
        }
    }

    #[cfg(feature = "trap-legacy-fold")]
    #[test]
    #[should_panic(expected = "LEGACY_FOLD_REACHED")]
    fn reference_reserving_part_sums_are_trapped() {
        trap_legacy_fold("accounting::reference_reserving part sums");
    }
}
