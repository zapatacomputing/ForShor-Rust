//! Dirty-borrow adder Toffoli census: the single source of these counts.
//!
//! Integer-only, checked, no floats. Every executable function is proved against the
//! modulus-free census definitions of ForShor's Lean `Shor.AF.Quotient.Census`
//! (`mcx`, `ctrlTof`, `chain`, `takahashi`, `increment`, `carryUB`, `offsetUBAux`, `offsetUB`):
//! a `Some(v)` result equals the specification value, and an overflow is `None`.
//! `offset_ub` is iterative: an explicit work stack holds the pending (fuel, width) halves.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

pub open spec fn mcx_s(k: int) -> int {
    if k > 2 { 4 * (k - 2) } else if k == 2 { 1 } else { 0 }
}

pub open spec fn ctrl_tof_s(c: bool) -> int {
    if c { mcx_s(3) } else { 1 }
}

pub open spec fn b2i(c: bool) -> int {
    if c { 1int } else { 0int }
}

pub open spec fn chain_s(i: int, k0: bool) -> int {
    2 * (if i > 1 { i - 1 } else { 0int }) + b2i(k0)
}

pub open spec fn takahashi_s(n: int) -> int {
    if n <= 1 { 0 } else { 2 * n - 2 }
}

pub open spec fn increment_s(n: int) -> int {
    if n <= 1 { 0 } else { 2 * takahashi_s(n) }
}

pub open spec fn carry_s(n: int, c: bool) -> int {
    if n <= 0 { 0 }
    else if n == 1 { b2i(c) }
    else if n == 2 { b2i(c) + ctrl_tof_s(c) }
    else { b2i(c) + 2 * ctrl_tof_s(c) + 2 * chain_s(n - 2, true) }
}

/// `offsetUBAux fuel n controlled`.
pub open spec fn off_aux_s(fuel: int, n: int, c: bool) -> int
    decreases (if fuel > 0 { fuel } else { 0int })
{
    if fuel <= 0 || n <= 1 { 0 }
    else {
        2 * carry_s((n + 1) / 2, c) + 2 * increment_s(n - (n + 1) / 2 + 1)
            + off_aux_s(fuel - 1, (n + 1) / 2, c) + off_aux_s(fuel - 1, n - (n + 1) / 2, c)
    }
}

pub open spec fn offset_s(n: int, c: bool) -> int {
    off_aux_s(n, n, c)
}

pub open spec fn ctrl_mod_add_s(n: int) -> int {
    2 * carry_s(n, true) + 2 * offset_s(n, true)
}

fn add(a: u128, b: u128) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == a + b,
{
    if a > u128::MAX - b { None } else { Some(a + b) }
}

fn mul2(a: u128) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == 2 * a,
{
    if a > u128::MAX / 2 { None } else { Some(2 * a) }
}

pub fn mcx(k: u128) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == mcx_s(k as int),
{
    if k > 2 {
        if k - 2 > u128::MAX / 4 { None } else { Some(4 * (k - 2)) }
    } else if k == 2 { Some(1) } else { Some(0) }
}

fn ctrl_tof(c: bool) -> (r: u128)
    ensures r == ctrl_tof_s(c),
{
    if c { 4 } else { 1 }
}

/// `chain i k0 = 2 * (i - 1) + [k0]` with natural subtraction.
fn chain(i: u128, k0: bool) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == chain_s(i as int, k0),
{
    let m = if i > 1 { i - 1 } else { 0 };
    match mul2(m) {
        None => None,
        Some(t) => add(t, if k0 { 1 } else { 0 }),
    }
}

pub fn takahashi(n: u128) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == takahashi_s(n as int),
{
    if n <= 1 { Some(0) } else {
        match mul2(n) { None => None, Some(t) => Some(t - 2) }
    }
}

pub fn increment(n: u128) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == increment_s(n as int),
{
    if n <= 1 { Some(0) } else {
        match takahashi(n) { None => None, Some(t) => mul2(t) }
    }
}

pub fn carry_ub(n: u128, ctrl: bool) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == carry_s(n as int, ctrl),
{
    let c: u128 = if ctrl { 1 } else { 0 };
    if n == 0 { Some(0) }
    else if n == 1 { Some(c) }
    else if n == 2 { Some(c + ctrl_tof(ctrl)) }
    else {
        let ch = match chain(n - 2, true) { None => return None, Some(v) => v };
        let ch2 = match mul2(ch) { None => return None, Some(v) => v };
        let t2 = 2 * ctrl_tof(ctrl);
        let a = c + t2;
        add(a, ch2)
    }
}

// Sum of the pending (fuel, width) halves on the work stack.
pub open spec fn stack_sum(s: Seq<(u128, u128)>, c: bool) -> int
    decreases s.len()
{
    if s.len() == 0 { 0 } else {
        off_aux_s(s.last().0 as int, s.last().1 as int, c) + stack_sum(s.drop_last(), c)
    }
}

// Termination measure: a leaf weighs 1, a width n >= 1 weighs 2n - 1; a split of n >= 2 loses 1.
pub open spec fn wt(n: int) -> int { if n <= 0 { 1 } else { 2 * n - 1 } }

pub open spec fn stack_wt(s: Seq<(u128, u128)>) -> int
    decreases s.len()
{
    if s.len() == 0 { 0 } else { wt(s.last().1 as int) + stack_wt(s.drop_last()) }
}

proof fn stack_wt_nonneg(s: Seq<(u128, u128)>)
    ensures stack_wt(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 { stack_wt_nonneg(s.drop_last()); }
}

/// `offsetUB n controlled = offsetUBAux n n controlled`, iteratively.
pub fn offset_ub(n: u128, ctrl: bool) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == offset_s(n as int, ctrl),
{
    let mut acc: u128 = 0;
    let mut stack: Vec<(u128, u128)> = Vec::new();
    stack.push((n, n));
    proof {
        let s0 = Seq::<(u128, u128)>::empty().push((n, n));
        assert(stack@ =~= s0);
        assert(s0.drop_last() =~= Seq::<(u128, u128)>::empty());
        assert(stack_sum(s0, ctrl) == off_aux_s(n as int, n as int, ctrl) + stack_sum(s0.drop_last(), ctrl));
    }
    while stack.len() > 0
        invariant
            acc as int + stack_sum(stack@, ctrl) == offset_s(n as int, ctrl),
        decreases stack_wt(stack@),
    {
        proof { stack_wt_nonneg(stack@); }
        let ghost old = stack@;
        let (fuel, m) = stack.pop().unwrap();
        proof {
            assert(old.drop_last() =~= stack@);
            assert(old.last() == (fuel, m));
            assert(stack_sum(old, ctrl) == off_aux_s(fuel as int, m as int, ctrl) + stack_sum(stack@, ctrl));
            assert(stack_wt(old) == wt(m as int) + stack_wt(stack@));
        }
        if fuel == 0 || m <= 1 {
            proof {
                assert(off_aux_s(fuel as int, m as int, ctrl) == 0);
                assert(wt(m as int) >= 1);
                assert(stack_wt(stack@) < stack_wt(old));
            }
        } else {
            let l = m / 2 + m % 2;
            let r2 = m - l;
            assert(1 <= l && 1 <= r2 && l + r2 == m);
            assert(l as int == (m as int + 1) / 2);
            let cl = match carry_ub(l, ctrl) { None => return None, Some(v) => v };
            let inc = match increment(m - l + 1) { None => return None, Some(v) => v };
            let t1 = match mul2(cl) { None => return None, Some(v) => v };
            let t2 = match mul2(inc) { None => return None, Some(v) => v };
            let s = match add(t1, t2) { None => return None, Some(v) => v };
            acc = match add(acc, s) { None => return None, Some(v) => v };
            let ghost before = stack@;
            stack.push((fuel - 1, l));
            stack.push((fuel - 1, r2));
            proof {
                let s1 = before.push(((fuel - 1) as u128, l));
                assert(s1.drop_last() =~= before);
                assert(stack@.drop_last() =~= s1);
                assert(stack_sum(s1, ctrl) == off_aux_s(fuel as int - 1, l as int, ctrl) + stack_sum(before, ctrl));
                assert(stack_sum(stack@, ctrl)
                    == off_aux_s(fuel as int - 1, r2 as int, ctrl) + stack_sum(s1, ctrl));
                assert(stack_wt(s1) == wt(l as int) + stack_wt(before));
                assert(stack_wt(stack@) == wt(r2 as int) + stack_wt(s1));
                assert(stack_wt(old) == wt(m as int) + stack_wt(before));
                assert(before =~= old.drop_last());
                assert(stack_wt(stack@) < stack_wt(old));
            }
        }
        proof { stack_wt_nonneg(stack@); }
    }
    proof { assert(stack@.len() == 0); }
    Some(acc)
}

/// Controlled modular add: `2 * carryUB n true + 2 * offsetUB n true`.
pub fn ctrl_mod_add_ub(n: u128) -> (r: Option<u128>)
    ensures r.is_some() ==> r.unwrap() == ctrl_mod_add_s(n as int),
{
    let g = match carry_ub(n, true) { None => return None, Some(v) => v };
    let o = match offset_ub(n, true) { None => return None, Some(v) => v };
    let a = match mul2(g) { None => return None, Some(v) => v };
    let b = match mul2(o) { None => return None, Some(v) => v };
    add(a, b)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn census_matches_lean_values() {
        assert_eq!(takahashi(2048), Some(4094));
        assert_eq!(increment(2048), Some(8188));
        assert_eq!(carry_ub(2048, true), Some(8191));
        assert_eq!(offset_ub(2048, true), Some(169_986));
        assert_eq!(ctrl_mod_add_ub(8), Some(370));
        assert_eq!(ctrl_mod_add_ub(64), Some(6_018));
        assert_eq!(ctrl_mod_add_ub(2048), Some(356_354));
        assert_eq!(ctrl_mod_add_ub(128), Some(14_082));
        assert_eq!(ctrl_mod_add_ub(16384), Some(3_637_250));
    }

    #[test]
    fn census_overflow_is_none() {
        assert_eq!(offset_ub(u128::MAX, true), None);
    }
}
