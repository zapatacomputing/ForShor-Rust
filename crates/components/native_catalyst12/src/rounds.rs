//! #397 leaf_census.round_r and phase_rounds._grid_counts at the chosen grid.
use super::{number, Leaf, Result};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Zero};
use serde_json::Value;
use std::collections::BTreeMap;

pub(super) type Factor = (BigInt, BigUint);

pub(super) fn factors(step: &str, a: &BigUint, n: &BigUint, calls: u64) -> Result<Vec<Factor>> {
    if calls == 0 || calls > forshor_schema::MAX_CATALYTIC_ROUNDS || a <= &BigUint::one() || a >= n {
        return Err("controlled scope requires 1 < a < N and 1..=65536 calls".into());
    }
    let inverse = a
        .modinv(n)
        .ok_or("controlled base must be a unit modulo N")?;
    // Inversion commutes with squaring. No exponent powers are skipped, even
    // when the multiplier becomes zero.
    let mut c = if step == "step1" { a.clone() } else { inverse };
    let mut out = Vec::with_capacity(calls as usize);
    for _ in 0..calls {
        let r = if step == "step1" {
            &c - 1u32
        } else {
            (n + 1u32 - &c) % n
        };
        out.push((r.into(), n.clone()));
        c = (&c * &c) % n;
    }
    Ok(out)
}

/// Multi-generator catalytic round factors (`MAX_CATALYTIC_ROUNDS = 65536`),
/// honoring per-generator `invert` for multi-base schedules.
pub fn factors_schedule(
    step: &str,
    schedule: &forshor_schema::GeneratorSchedule,
) -> Result<Vec<Factor>> {
    if step != "step1" && step != "step5" {
        return Err("controlled catalytic factors require step1 or step5".into());
    }
    let total = schedule.total_rounds();
    if total == 0 || total > forshor_schema::MAX_CATALYTIC_ROUNDS {
        return Err("controlled schedule exceeds MAX_CATALYTIC_ROUNDS".into());
    }
    let mut out = Vec::with_capacity(total as usize);
    let n = &schedule.modulus;
    for term in &schedule.terms {
        let inv = term
            .base
            .modinv(n)
            .ok_or("controlled base must be a unit modulo N")?;
        // step1 applies effective base; step5 applies its inverse.
        // If `term.invert == true`, the effective base is `inv`, so step1 uses `inv` and step5 uses `base`.
        let use_inv = (step == "step5") ^ term.invert;
        let mut c = if use_inv { inv } else { term.base.clone() };
        for _ in 0..term.width {
            let r = if step == "step1" {
                &c - 1u32
            } else {
                (n + 1u32 - &c) % n
            };
            out.push((r.into(), n.clone()));
            c = (&c * &c) % n;
        }
    }
    Ok(out)
}

// I1 optimizes the sum across all rounds. Recover actual per-call charges
// without dividing by the call count: round_half_up, discard the carry, and
// count nonzero signed digits below and within the top W positions separately.
// Uses arbitrary-width BigUint limb iteration so extended W > 64 grids
// (e.g., tight max_error = 1e-18 / 1e-30) never panic.
fn row_ands(num: &BigInt, den: &BigUint, w: u64, g: u64) -> Result<u64> {
    if w < 2 {
        return Err("catalytic grid width W must be >= 2".into());
    }
    if den.is_zero() {
        return Err("zero denominator in catalytic round".into());
    }
    let mut residue = num.magnitude() % den;
    if num.sign() == Sign::Minus && !residue.is_zero() {
        residue = den - residue;
    }
    let f = w.checked_add(g).ok_or("catalytic bit width overflow")?;
    let shift = f.checked_add(1).ok_or("catalytic shift overflow")?;
    let mut k = (((residue << shift) / den) + 1u32) >> 1usize;
    k.set_bit(f, false);
    let mut digits = ((&k * 3u32) ^ k) >> 1usize;
    digits.set_bit(f, false);
    let high = &digits >> g;
    let total_ones = digits.count_ones();
    let high_ones = high.count_ones();
    let low_ones = total_ones.saturating_sub(high_ones);
    let w_minus_2 = w - 2;
    let mut ands = low_ones
        .checked_mul(w_minus_2)
        .ok_or("catalytic AND count overflow")?;
    for (limb_idx, limb_val) in high.iter_u64_digits().enumerate() {
        let base_bit = (limb_idx as u64)
            .checked_mul(64)
            .ok_or("catalytic limb index overflow")?;
        if base_bit >= w_minus_2 {
            break;
        }
        let mut limb = limb_val;
        while limb != 0 {
            let bit_pos = base_bit + u64::from(limb.trailing_zeros());
            if bit_pos >= w_minus_2 {
                break;
            }
            ands = ands
                .checked_add(w_minus_2 - bit_pos)
                .ok_or("catalytic AND count overflow")?;
            limb &= limb - 1;
        }
    }
    Ok(ands)
}

pub(super) fn per_call(leaves: &[Leaf], factors: &[Factor], grid: &Value) -> Result<Vec<u64>> {
    if factors.is_empty() {
        return Err("empty catalytic round factors".into());
    }
    let w = number(&grid["W"])?;
    let expected_ands = number(&grid["ands"])?;
    if w == 0 {
        if expected_ands == 0 {
            return Ok(vec![0; factors.len()]);
        }
        return Err("zero catalytic width with nonzero ANDs".into());
    }
    let mut guards = BTreeMap::new();
    if let Some(gs) = grid["G"].as_array() {
        for (shape, g) in grid["shapes"]
            .as_array()
            .ok_or("guard shapes")?
            .iter()
            .zip(gs)
        {
            guards.insert((number(&shape[0])?, number(&shape[1])?), number(g)?);
        }
    }
    let mut active = Vec::new();
    for (num, den, x, z, mult) in leaves {
        if grid["cutoff"].as_u64().is_some_and(|limit| x + z > limit) {
            continue;
        }
        let guard = grid["G"]
            .as_u64()
            .or_else(|| guards.get(&(*x, *z)).copied())
            .ok_or("missing guard")?;
        active.push((num, den * &factors[0].1, *mult, guard));
    }
    let mut cache: BTreeMap<&BigInt, u64> = BTreeMap::new();
    let mut out = Vec::with_capacity(factors.len());
    for (r, _) in factors {
        let cost = if let Some(&cached) = cache.get(r) {
            cached
        } else {
            let mut sum = 0u64;
            for (num, den, mult, g) in &active {
                let row = row_ands(&(*num * r), den, w, *g)?;
                let term = row
                    .checked_mul(*mult)
                    .ok_or("catalytic round AND overflow")?;
                sum = sum
                    .checked_add(term)
                    .ok_or("catalytic round AND overflow")?;
            }
            cache.insert(r, sum);
            sum
        };
        out.push(cost);
    }
    let total = out
        .iter()
        .try_fold(0u64, |acc, &v| acc.checked_add(v))
        .ok_or("catalytic total AND overflow")?;
    if total != expected_ands {
        return Err("round ANDs disagree with catalytic grid".into());
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_w_over_64_controlled_grids_reconcile_without_panic() {
        let leaves = vec![
            (
                BigInt::from(314159265i64),
                BigUint::from(1_000_000_007u64),
                13,
                13,
                4000,
            ),
            (
                BigInt::from(-271828182i64),
                BigUint::from(1_000_000_009u64),
                13,
                13,
                3000,
            ),
        ];
        let mults = factors("step1", &BigUint::from(2u32), &BigUint::from(21u32), 9).unwrap();
        for eps in ["1e-6", "1e-18", "1e-30"] {
            let grid = native_catalytic::controlled(&leaves, &mults, eps, None).unwrap();
            let w = grid["W"].as_u64().unwrap();
            if eps != "1e-6" {
                assert!(w > 64, "expected extended W > 64 for {eps}, got W={w}");
            }
            let rows = per_call(&leaves, &mults, &grid).unwrap();
            assert_eq!(rows.len(), 9);
            assert_eq!(rows.iter().sum::<u64>(), grid["ands"].as_u64().unwrap());
        }
        // Empty cutoff (W=0, ands=0) returns clean zero vector.
        let empty = native_catalytic::controlled(&leaves, &mults, "1e-4", Some(24)).unwrap();
        let zero_rows = per_call(&leaves, &mults, &empty).unwrap();
        assert_eq!(zero_rows, vec![0; 9]);
        // Invalid W=1 returns Err instead of panicking.
        assert!(row_ands(&BigInt::from(3), &BigUint::from(7u32), 1, 4).is_err());
    }
}
