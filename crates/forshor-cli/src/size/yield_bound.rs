//! Integer specialization of the conditional #102 order-to-divisor bound.
//! This code cannot discharge the circuit, distribution or precision premises.
use super::algebra::{width, Charge};
use crate::json::{object, Result};
use num_bigint::BigUint as Nat;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};

pub(crate) fn ratio(mut a: Nat, mut b: Nat) -> String {
    let (mut x, mut y) = (a.clone(), b.clone());
    while !y.is_zero() {
        (x, y) = (y.clone(), x % y);
    }
    a /= &x;
    b /= x;
    format!("{a}/{b}")
}

/// B=1/b, U=error/scale. Both the literal order program and the conditional
/// composition scenario use the same conservative #102 constants.
pub(crate) fn order_terms(bits: &Nat, m: &Nat, h: u32) -> (Nat, Nat, Nat) {
    let exponent = (bits - 1u32).bits();
    let factor = if h % 2 == 0 { 57u32 } else { 40u32 };
    (
        Nat::from(7 * exponent),
        m * 2u32 * factor,
        Nat::one() << (h / 2),
    )
}

fn eligible(n: &Nat) -> Result<&'static str> {
    if !n.bit(0) || n < &Nat::from(15u32) {
        return Err("ineligible_modulus");
    }
    let Some(mut m) = n.to_u32() else {
        // prime-divisor decomposition: catch easy prime-power counterexamples
        // such as 3^21. The first odd divisor is prime. A non-unit cofactor
        // after removing all its powers establishes two distinct prime factors.
        if let Some(p) = (3u32..=255).step_by(2).find(|p| (n % *p).is_zero()) {
            let mut cofactor = n.clone();
            while (&cofactor % p).is_zero() {
                cofactor /= p;
            }
            if cofactor.is_one() {
                return Err("prime_power_modulus");
            }
            return Ok("odd_non_prime_power_checked");
        }
        return Ok("odd_checked_non_prime_power_assumed");
    };
    let mut p = 3u32;
    while p <= m / p && m % p != 0 {
        p += 2;
    }
    if m % p != 0 {
        return Err("prime_modulus");
    }
    while m % p == 0 {
        m /= p;
    }
    if m == 1 {
        return Err("prime_power_modulus");
    }
    Ok("odd_non_prime_power_checked")
}

pub struct Scenario {
    pub dimensions: Vec<Value>,
    bits: Nat,
    h: u32,
    eligibility: &'static str,
    additional: u64,
}

impl Scenario {
    pub fn parse(row: &Value) -> Result<Self> {
        object(row, &["bits", "modulus", "h", "additional_loss_ppb"])?;
        let h = row["h"]
            .as_u64()
            .filter(|h| (2..=512).contains(h))
            .ok_or("precision_exponent")? as u32;
        let additional = match row.get("additional_loss_ppb") {
            None => 0,
            Some(v) => v
                .as_u64()
                .filter(|v| *v <= 1_000_000_000)
                .ok_or("loss_range")?,
        };
        let (bits, rounds, eligibility) = match (row.get("bits"), row.get("modulus")) {
            (Some(b), None) => {
                let bits = width(b)?;
                if bits < Nat::from(4u32) {
                    return Err("insufficient_modulus_bits");
                }
                let high = &bits * 2u32;
                (
                    bits,
                    vec![&high - 1u32, high],
                    "odd_non_prime_power_assumed",
                )
            }
            (None, Some(value)) => {
                let text = match value {
                    Value::Number(n) => n.as_str(),
                    Value::String(s) => s.as_str(),
                    _ => return Err("modulus"),
                };
                if text.is_empty()
                    || text.len() > 10000
                    || text.starts_with('0')
                    || !text.bytes().all(|b| b.is_ascii_digit())
                {
                    return Err("modulus_format");
                }
                let n = text.parse::<Nat>().map_err(|_| "modulus")?;
                let class = eligible(&n)?;
                (
                    Nat::from(n.bits()),
                    vec![Nat::from((&n * &n).bits())],
                    class,
                )
            }
            _ => return Err("choose_bits_or_modulus"),
        };
        // Compute ceil(log2((2^h+4)^2))-2 exactly. At h=150 a binary64
        // logarithm rounds away the +4 and can lose one active work wire.
        let x = (Nat::one() << h) + 4u32;
        let extra = (&x * &x - 1u32).bits() - 2;
        let work = &bits + extra;
        let dimensions = rounds
            .iter()
            .map(|m| json!({"n":bits.to_string(),"work":work.to_string(),"rounds":m.to_string()}))
            .collect();
        Ok(Scenario {
            dimensions,
            bits,
            h,
            eligibility,
            additional,
        })
    }

    pub fn bound(&self, branches: &[(Charge, Nat)]) -> Result<Value> {
        self.with_event_loss(branches, 5_000_000 + self.additional)
    }

    pub(crate) fn with_event_loss(
        &self,
        branches: &[(Charge, Nat)],
        loss_ppb: u64,
    ) -> Result<Value> {
        let m = self.dimensions.last().ok_or("missing_branch")?["rounds"]
            .as_str()
            .ok_or("rounds")?
            .parse::<Nat>()
            .map_err(|_| "rounds")?;
        let (b, error, scale) = order_terms(&self.bits, &m, self.h);
        let ppb = Nat::from(1_000_000_000u64);
        let delta = Nat::from(loss_ppb);
        let ideal = &scale * &ppb;
        let loss = &b * (&error * &ppb + &delta * &scale);
        let num = if ideal > loss {
            &ideal - &loss
        } else {
            Nat::zero()
        };
        let den = &b * &ideal * 2u32;
        let mut result = json!({"status":if num.is_zero(){"vacuous"}else{"conditional_lower_bound"},
            "per_draw_lower":ratio(num.clone(),den.clone()),"eta":format!("2^-{}",self.h),
            "B":format!("1/{b}"),"rounds_upper":m.to_string(),"arithmetic_loss_upper":ratio(error,scale),
            "additional_event_loss_per_good_base":ratio(delta,ppb),"modulus_eligibility":self.eligibility,
            "premises":["odd N>2 not a prime power; fresh uniform coprime base in [2,N-1]",
            "For stopping and expected spend: IID complete trials, including base, resets, measurement and errors; alternatively the same success floor after every failure history and a uniform cost ceiling",
            "correct order instance, #102 precision and valid disjoint layout for the actual lowerer",
            "complete continued-fraction recovery and verified divisor check",
            "per-good-base additional event loss <= stated allowance, including synthesis and feedback; no double counting"],
            "circuit_certified":false,"expected_logical_upper":null,"shots99_sufficient":null});
        if num.is_zero() {
            return Ok(result);
        }
        // Worst case over the actual branches, never assume monotone rounding.
        let mut q = Nat::zero();
        let mut base = Nat::zero();
        let mut rotations = Nat::zero();
        for (cost, peak) in branches {
            q = q.max(peak.clone());
            base = base.max(cost.base.clone());
            rotations = rotations.max(cost.rotations.clone());
        }
        let attempts = ratio(den.clone(), num.clone());
        let t = |amount: Nat| ratio(amount * &den, num.clone());
        result["expected_logical_upper"] = json!({"attempts":attempts,"peak_Q":q.to_string(),
            "base_T":t(base.clone()),"rotations":t(rotations.clone()),
            "QT_constant":t(&q*&base),"QT_per_word_T":t(&q*&rotations),
            "expression":"QT_constant + QT_per_word_T * tau; tau must bound every rotation word at the required tolerance",
            "scope":"conditional on the declared ceilings and IID draws; classical work excluded"});
        // Exact crossing for practical bounds. For very small positive
        // floors use ln(100)<5 and (1-p)^k <= exp(-kp), without a huge power.
        let sufficient = (&den * 5u32 + &num - 1u32) / &num;
        if let Some(mut hi) = sufficient
            .to_u32()
            .filter(|n| *n <= 10000 && den.bits() <= 192)
        {
            let mut lo = 0;
            let failure = &den - &num;
            while hi - lo > 1 {
                let middle = (hi + lo) / 2;
                if failure.pow(middle) * 100u32 <= den.pow(middle) {
                    hi = middle
                } else {
                    lo = middle
                }
            }
            result["shots99_sufficient"] = json!(hi.to_string());
            result["threshold_rule"] = json!("least integer for rational lower floor");
        } else {
            result["shots99_sufficient"] = json!(sufficient.to_string());
            result["threshold_rule"] = json!("conservative ceil(5/p)");
        }
        Ok(result)
    }
}
