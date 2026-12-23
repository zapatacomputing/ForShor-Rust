//! Verify an unconditional KLMPP Fig. 1 phase site, not a coherent control.
//! HTSXW words run left to right; empty means identity. Fresh independent
//! component draw per site and shot, clean |0> ancilla, reset and discard all
//! records after feed-forward. See README for bounds, costs and input limits.
#![forbid(unsafe_code)]

mod bounds;
mod ring;

use bounds::Target;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use ring::{Omega, Word};
use serde_json::{json, Value};

const BITS: usize = 384;
const OUTPUT: usize = 128;

struct Component {
    weight: (u64, u64),
    projective: Word,
    correction: Word,
}

fn size(value: &Value) -> Result<usize, String> {
    value
        .as_object()
        .map(|m| m.len())
        .ok_or_else(|| "expected object".into())
}

const CHANNEL_ANCILLA: u64 = 1;

fn parse(num: i128, den: u64, spec: &Value) -> Result<(Vec<Component>, BigInt, bool), String> {
    let (items, mixed) = match spec.get("kind").and_then(Value::as_str) {
        Some("fallback") => (std::slice::from_ref(spec), false),
        Some("mixed_fallback") if size(spec)? == 2 => {
            let list = spec["components"].as_array().ok_or("expected components array")?;
            (list.as_slice(), true)
        }
        _ => return Err("invalid protocol kind or fields".into()),
    };
    let abs_num = num.unsigned_abs();
    if !order_finding_s5::channel14_domain_ok(
        (abs_num >> 64) as u64,
        abs_num as u64,
        den,
        items.len() as u64,
        mixed,
    ) {
        if abs_num > (1u128 << 100) || !(1..=(1u64 << 42)).contains(&den) {
            return Err("angle out of range".into());
        }
        return Err("expected 1..64 components".into());
    }
    let mut parts = Vec::with_capacity(items.len());
    let mut sum = BigInt::zero();
    let mut denominator = BigInt::one();
    let mut bytes = 0;
    for item in items {
        if size(item)? != 3 {
            return Err("unexpected component fields".into());
        }
        let (n, d) = if mixed {
            let w = item["weight"].as_array().ok_or("expected weight pair")?;
            if w.len() != 2 {
                return Err("expected weight pair".into());
            }
            match (w[0].as_u64(), w[1].as_u64()) {
                (Some(n), Some(d)) => (n, d),
                _ => return Err("weight requires u64 0 < numerator <= denominator".into()),
            }
        } else {
            (1, 1)
        };
        let mut word = |key: &str| -> Result<Word, String> {
            let text = item[key].as_str().ok_or("missing or non-string word")?;
            let next_bytes = bytes + text.len();
            if !order_finding_s5::channel14_weight_ok(
                n,
                d,
                text.len() as u64,
                next_bytes as u64,
            ) {
                if n == 0 || n > d {
                    return Err("weight requires u64 0 < numerator <= denominator".into());
                }
                if text.len() > 4096 {
                    return Err("word exceeds 4096 bytes".into());
                }
                return Err("protocol exceeds 32768 word bytes".into());
            }
            bytes = next_bytes;
            Word::parse(text)
        };
        let projective = word("projective")?;
        let correction = word("correction")?;
        sum = sum * d + &denominator * n;
        denominator *= d;
        parts.push(Component {
            weight: (n, d),
            projective,
            correction,
        });
    }
    let weights_sum_one = sum == denominator;
    Ok((parts, denominator, weights_sum_one))
}

fn enclosure_ints(value: &Omega, denominator: &BigInt) -> (BigInt, BigInt) {
    let negative = Omega::default().minus(value);
    let lo = value.real(denominator) >> (BITS - OUTPUT);
    let hi = -(negative.real(denominator) >> (BITS - OUTPUT));
    (lo, hi)
}

fn enclosure(value: &Omega, denominator: &BigInt) -> (String, String) {
    let (lo, hi) = enclosure_ints(value, denominator);
    (lo.to_string(), hi.to_string())
}

/// Target diag(1, exp(i*pi*num/den)). All `*_units` are decimal integers
/// scaled by 2^128. error_units bounds diamond/2; mean_operator_units bounds
/// mean projective operator distance over component and measurement branches.
/// Returns `(evidence_json, weights_sum_one)` verified via `order_finding_s5::channel14_cost_invariant_ok`.
pub fn verify_pi_checked(num: i128, den: u64, spec: &Value) -> Result<(Value, bool), String> {
    let (parts, weights_den, weights_sum_one) = parse(num, den, spec)?;
    let target = Target::new(num, den.into());
    let h_max = parts
        .iter()
        .map(|p| p.projective.h + p.correction.h)
        .max()
        .ok_or("empty protocol")?;
    let denominator = &weights_den << h_max;
    let mut choi: [[Omega; 4]; 4] = Default::default();
    let mut mean = Omega::default();
    let mut worst = 0u64;
    let mut operator = BigInt::zero();
    let mut probabilities = Vec::with_capacity(parts.len());
    for part in parts {
        let (n, d) = part.weight;
        let weight = (&weights_den / d) * n;
        let [a, b, c, diag] = part.projective.matrix;
        let [u, v, w, x] = part.correction.matrix;
        let h = part.projective.h;
        let success = [a, Omega::default(), Omega::default(), diag];
        // On failure Pauli Y gives diag(-ic, ib); strip common phase -i.
        let minus_b = Omega::default().minus(&b);
        let failure = [u.times(&c), v.times(&minus_b), w.times(&c), x.times(&minus_b)];
        let reachable_t = if c.zero() { 0 } else { part.correction.t };
        worst = worst.max(part.projective.t + reachable_t);
        let q = success[0].times(&success[0].conjugate());
        let r = c.times(&c.conjugate());
        let prob_den = BigInt::one() << h;
        let (q_lo, q_hi) = enclosure(&q, &prob_den);
        let (r_lo, r_hi) = enclosure(&r, &prob_den);
        probabilities.push(json!({
            "success_lower_units": q_lo, "success_upper_units": q_hi,
            "failure_lower_units": r_lo, "failure_upper_units": r_hi,
            "failure_reachable": !c.zero(), "success_reachable": !success[0].zero()
        }));
        let expected = Omega::integer(&prob_den * part.projective.t)
            .plus(&r.scale(&BigInt::from(part.correction.t)));
        mean = mean.plus(&expected.scale(&(&weight << (h_max - h))));

        // The failure Kraus numerator includes B. Give its probability
        // the matching squared denominator before evaluating the distance.
        let failure_mass = r.scale(&(BigInt::one() << part.correction.h));
        let failure_power = h + part.correction.h;
        for (k, p, power) in [(success, q, h), (failure, failure_mass, failure_power)] {
            if p.zero() {
                continue;
            }
            operator += &weight * target.operator(&k, &p, &(BigInt::one() << power));
            let factor = &weight << (h_max - power);
            for i in 0..4 {
                for j in i..4 {
                    let entry = k[i].times(&k[j].conjugate());
                    choi[i][j] = choi[i][j].plus(&entry.scale(&factor));
                }
            }
        }
    }
    let divisor = weights_den << (BITS - OUTPUT);
    let mean_operator = (operator + &divisor - 1u32) / divisor;
    let limit = mean_operator.clone().min(BigInt::one() << OUTPUT);
    let error = target.event(&choi, &denominator, limit);
    let (lo_int, hi_int) = enclosure_ints(&mean, &denominator);
    if !order_finding_s5::channel14_cost_invariant_ok(
        lo_int <= hi_int,
        hi_int <= (BigInt::from(worst) << OUTPUT),
        CHANNEL_ANCILLA,
        weights_sum_one,
    ) {
        if !weights_sum_one {
            return Err("weights must sum exactly to one".into());
        }
        return Err("channel cost invariant violated".into());
    }
    let (lo, hi) = (lo_int.to_string(), hi_int.to_string());
    Ok((
        json!({
            "error_units": error.to_string(), "mean_operator_units": mean_operator.to_string(),
            "worst_t": worst, "mean_t_lower_units": lo, "mean_t_upper_units": hi,
            "ancilla": CHANNEL_ANCILLA, "component_probabilities": probabilities
        }),
        weights_sum_one,
    ))
}

/// Target diag(1, exp(i*pi*num/den)). JSON-only wrapper over `verify_pi_checked`.
pub fn verify_pi(num: i128, den: u64, spec: &Value) -> Result<Value, String> {
    verify_pi_checked(num, den, spec).map(|(v, _)| v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn channel14_enforces_weight_bounds_and_unit_sum_via_s5() {
        let bad_gt_one = json!({
            "kind": "mixed_fallback",
            "components": [
                {"weight": [2, 1], "projective": "H", "correction": "S"}
            ]
        });
        assert_eq!(
            verify_pi(1, 4, &bad_gt_one).unwrap_err(),
            "weight requires u64 0 < numerator <= denominator"
        );
        let bad_zero = json!({
            "kind": "mixed_fallback",
            "components": [
                {"weight": [0, 1], "projective": "H", "correction": "S"}
            ]
        });
        assert_eq!(
            verify_pi(1, 4, &bad_zero).unwrap_err(),
            "weight requires u64 0 < numerator <= denominator"
        );
        let bad_sum_lt = json!({
            "kind": "mixed_fallback",
            "components": [
                {"weight": [1, 3], "projective": "H", "correction": "S"},
                {"weight": [1, 3], "projective": "H", "correction": "S"}
            ]
        });
        assert_eq!(
            verify_pi(1, 4, &bad_sum_lt).unwrap_err(),
            "weights must sum exactly to one"
        );
        let bad_sum_gt = json!({
            "kind": "mixed_fallback",
            "components": [
                {"weight": [2, 3], "projective": "H", "correction": "S"},
                {"weight": [2, 3], "projective": "H", "correction": "S"}
            ]
        });
        assert_eq!(
            verify_pi(1, 4, &bad_sum_gt).unwrap_err(),
            "weights must sum exactly to one"
        );
        let bad_angle = json!({"kind": "fallback", "projective": "H", "correction": "S"});
        assert_eq!(verify_pi(1, 0, &bad_angle).unwrap_err(), "angle out of range");
        let good = json!({"kind": "fallback", "projective": "T", "correction": "S"});
        let (ev, sum_one) = verify_pi_checked(1, 4, &good).unwrap();
        assert!(sum_one);
        assert_eq!(ev["ancilla"], 1);
    }
}
