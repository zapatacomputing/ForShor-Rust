//! Toffoli census of the scratch-free quotient-stream Steps 3 and 4 (lane Q "W1").
//!
//! A transcription of ForShor's Lean `Shor.AF.Quotient.Census` modulus-free bounds
//! (`Implementation/AF/Quotient/Census.lean`: `mcx`, `ctrlTof`, `chain`, `takahashi`, `increment`,
//! `carryUB`, `offsetUBAux`, `offsetUB`, `visitUB`, `step3UB`, `step4UB`) and of `indexWidth`
//! (`Nat.log2 m + 1`). Every function is integer-only and checked: an overflow is `None`.
//! The Lean statement `Numerals2048Stmt` fixes `step3UB 2049 = 178276`,
//! `step4UB 2049 2347 = 836740653` and `indexWidth 2347 = 12`; the tests reproduce them.
//!
//! The lowering's hypotheses are `3 <= d`, `3 <= m`, `d <= m + 2` (`d` = dataCarry width
//! `n + 1`, `m` = work width); `round` refuses any other geometry.

fn mcx(k: u128) -> u128 {
    if k > 2 {
        4 * (k - 2)
    } else if k == 2 {
        1
    } else {
        0
    }
}

fn ctrl_tof(controlled: bool) -> u128 {
    if controlled {
        mcx(3)
    } else {
        1
    }
}

/// `chain i k0 = 2 * (i - 1) + [k0]` with natural subtraction.
fn chain(i: u128, k0: bool) -> Option<u128> {
    2u128.checked_mul(i.saturating_sub(1))?.checked_add(u128::from(k0))
}

fn takahashi(n: u128) -> Option<u128> {
    if n <= 1 {
        Some(0)
    } else {
        2u128.checked_mul(n)?.checked_sub(2)
    }
}

fn increment(n: u128) -> Option<u128> {
    if n <= 1 {
        Some(0)
    } else {
        2u128.checked_mul(takahashi(n)?)
    }
}

fn carry_ub(n: u128, controlled: bool) -> Option<u128> {
    let c = u128::from(controlled);
    match n {
        0 => Some(0),
        1 => Some(c),
        2 => c.checked_add(ctrl_tof(controlled)),
        _ => c
            .checked_add(2u128.checked_mul(ctrl_tof(controlled))?)?
            .checked_add(2u128.checked_mul(chain(n - 2, true)?)?),
    }
}

/// `offsetUBAux fuel n controlled`.
fn offset_ub_aux(fuel: u128, n: u128, controlled: bool) -> Option<u128> {
    if fuel == 0 || n <= 1 {
        return Some(0);
    }
    let l = (n + 1) / 2;
    2u128
        .checked_mul(carry_ub(l, controlled)?)?
        .checked_add(2u128.checked_mul(increment(n - l + 1)?)?)?
        .checked_add(offset_ub_aux(fuel - 1, l, controlled)?)?
        .checked_add(offset_ub_aux(fuel - 1, n - l, controlled)?)
}

fn offset_ub(n: u128, controlled: bool) -> Option<u128> {
    offset_ub_aux(n, n, controlled)
}

/// `indexWidth m = Nat.log2 m + 1`.
pub fn index_width(m: u128) -> u128 {
    if m == 0 {
        1
    } else {
        u128::from(127 - m.leading_zeros()) + 1
    }
}

fn visit_ub(d: u128, m: u128) -> Option<u128> {
    let ib = index_width(m);
    carry_ub(d.checked_sub(1)?, false)?
        .checked_add(offset_ub(d - 1, true)?)?
        .checked_add(mcx(ib))?
        .checked_add(mcx(ib + 1))
}

pub fn step3_ub(d: u128) -> Option<u128> {
    carry_ub(d, false)?.checked_add(offset_ub(d, true)?)
}

pub fn step4_ub(d: u128, m: u128) -> Option<u128> {
    2u128
        .checked_mul(carry_ub(d, false)?)?
        .checked_add(2u128.checked_mul(m)?.checked_mul(visit_ub(d, m)?)?)?
        .checked_add(1)
}

/// One round of the quotient-stream Steps 3 + 4 for an `n`-bit modulus and a `work`-qubit
/// precision register: (Toffoli count, T count at 4 T per Toffoli, clean peak `2 + indexWidth`).
pub struct Round {
    pub step3_toffoli: u128,
    pub step4_toffoli: u128,
    pub t: u128,
    pub clean_peak: u64,
    pub index_width: u64,
}

pub fn round(n: u64, work: u64) -> Option<Round> {
    let d = u128::from(n).checked_add(1)?;
    let m = u128::from(work);
    if d < 3 || m < 3 || d > m.checked_add(2)? {
        return None;
    }
    let s3 = step3_ub(d)?;
    let s4 = step4_ub(d, m)?;
    let ib = index_width(m);
    Some(Round {
        step3_toffoli: s3,
        step4_toffoli: s4,
        t: 4u128.checked_mul(s3.checked_add(s4)?)?,
        clean_peak: u64::try_from(2 + ib).ok()?,
        index_width: u64::try_from(ib).ok()?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_numerals_at_2048() {
        // Shor.AF.Quotient.Numerals2048Stmt.
        assert_eq!(step3_ub(2049), Some(178_276));
        assert_eq!(step4_ub(2049, 2347), Some(836_740_653));
        assert_eq!(index_width(2347), 12);
        let r = round(2048, 2347).unwrap();
        assert_eq!(r.step3_toffoli + r.step4_toffoli, 836_918_929);
        assert_eq!(r.t, 3_347_675_716);
        assert_eq!(r.clean_peak, 14);
    }

    #[test]
    fn small_n_simulator_bounds() {
        // qsverify/stage1/qsim.py c_step3_ub(n+1), c_step4_ub(n+1, w), index_width(w): the modulus-free
        // bounds of the independently simulated census (exhaustive over basis states for d <= 6).
        for (n, w, s3, s4, ib) in [(4u64, 5u64, 88u128, 685u128, 3u64), (6, 8, 148, 2249, 4), (8, 11, 220, 4413, 4),
                                   (12, 16, 376, 11801, 5)] {
            let r = round(n, w).unwrap();
            assert_eq!((r.step3_toffoli, r.step4_toffoli, r.index_width), (s3, s4, ib), "n={n} w={w}");
            assert_eq!(r.t, 4 * (s3 + s4));
            assert_eq!(r.clean_peak, 2 + ib);
        }
        // The lowering's hypotheses: 3 <= d, 3 <= m, d <= m + 2.
        assert!(round(1, 5).is_none());
        assert!(round(4, 2).is_none());
        assert!(round(8, 6).is_none());
        assert!(round(8, 7).is_some());
    }
}
