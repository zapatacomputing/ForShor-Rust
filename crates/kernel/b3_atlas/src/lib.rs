//! Pinned adaptive-B3 atlas descriptors (`b3_atlas`).
//!
//! Four certified-digit atlases are pinned here by rule, file digest, per-site
//! half-diamond allowance (`1/allowance_den`) and per-site expected T
//! (`t_num/t_den`). The kernel converts a site count into the two numbers a
//! board needs: the exact rounded-up T charge and the exact rounded-up share of
//! the error pool, in units of 10^-60 so that it composes with the sixty-digit
//! decimal pool arithmetic without any floating point.
//!
//! Both conversions round UP, in exact integer arithmetic, and are verified by
//! `verus --no-cheating --compile` on this exact file. Out-of-domain inputs are
//! fail-closed: an unusable descriptor yields the saturated answer, never a
//! silently cheaper one.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

/// Largest denominator the sixty-digit claim conversion accepts (2^60).
pub const MAX_ALLOWANCE_DEN: u128 = 1_152_921_504_606_846_976;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AtlasId {
    Standalone,
    Pow2Neg40,
    Pow2Neg41,
    Pow2Neg45,
}

#[derive(Clone, Copy)]
pub struct Atlas {
    pub id: AtlasId,
    pub rule: &'static str,
    pub sha256: &'static str,
    /// Per-site half-diamond loss is exactly `1 / allowance_den`.
    pub allowance_den: u128,
    /// Per-site expected T is exactly `t_num / t_den`.
    pub t_num: u64,
    pub t_den: u64,
}

pub open spec fn radix(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 10 * radix((n - 1) as nat) }
}

/// Value of the suffix `d[i..]` of a sixty-digit fraction, in units of 10^-60.
pub open spec fn value(d: Seq<u8>, i: int) -> nat
    decreases 60 - i,
{
    if 0 <= i < 60 && d.len() == 60 {
        d[i] as nat * radix((59 - i) as nat) + value(d, i + 1)
    } else { 0 }
}

/// Value of the prefix `d[..i]` read as an integer.
pub open spec fn prefix_value(d: Seq<u8>, i: int) -> nat
    decreases i,
{
    if 0 < i <= d.len() {
        10 * prefix_value(d, i - 1) + d[i - 1] as nat
    } else { 0 }
}

pub open spec fn digits(d: Seq<u8>) -> bool {
    d.len() == 60 && forall|j: int| 0 <= j < 60 ==> d[j] <= 9
}

/// A descriptor whose allowance is usable for `sites` sites: the total loss
/// `sites / allowance_den` stays below one and the arithmetic stays exact.
pub open spec fn in_domain(sites: u64, a: Atlas) -> bool {
    0 < a.allowance_den <= MAX_ALLOWANCE_DEN && (sites as nat) < a.allowance_den as nat
}

proof fn radix_step(n: nat)
    ensures radix(n + 1) == 10 * radix(n),
{
}

proof fn radix_pos(n: nat)
    ensures radix(n) > 0,
    decreases n,
{
    if n > 0 { radix_pos((n - 1) as nat); }
}

proof fn suffix_agrees(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        a.len() == 60, b.len() == 60, 0 <= i <= 60,
        forall|j: int| i <= j < 60 ==> a[j] == b[j],
    ensures value(a, i) == value(b, i),
    decreases 60 - i,
{
    if i < 60 {
        assert(a[i] == b[i]);
        suffix_agrees(a, b, i + 1);
    }
}

proof fn prefix_agrees(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        a.len() == 60, b.len() == 60, 0 <= i <= 60,
        forall|j: int| 0 <= j < i ==> a[j] == b[j],
    ensures prefix_value(a, i) == prefix_value(b, i),
    decreases i,
{
    if i > 0 {
        assert(a[i - 1] == b[i - 1]);
        prefix_agrees(a, b, i - 1);
    }
}

/// Shifting one decimal column: the only nonlinear fact the two loops need.
proof fn shift_column(v: nat, rest: nat, dig: nat, w: nat)
    requires v == 10 * rest + dig,
    ensures rest * (10 * w) + dig * w == v * w,
{
    assert((10 * rest + dig) * w == rest * (10 * w) + dig * w) by (nonlinear_arith);
}

/// Prefix and suffix split the whole sixty-digit value at any column.
proof fn split(d: Seq<u8>, i: int)
    requires d.len() == 60, 0 <= i <= 60,
    ensures prefix_value(d, i) * radix((60 - i) as nat) + value(d, i) == value(d, 0),
    decreases i,
{
    if i == 0 {
        assert(prefix_value(d, 0) == 0);
        assert(0 * radix(60) == 0);
    } else {
        split(d, i - 1);
        let w = radix((60 - i) as nat);
        radix_step((60 - i) as nat);
        assert(radix((61 - i) as nat) == 10 * w);
        let p = prefix_value(d, i - 1) as nat;
        let dig = d[i - 1] as nat;
        assert(prefix_value(d, i) == 10 * p + dig);
        assert(value(d, i - 1) == dig * w + value(d, i));
        shift_column(10 * p + dig, p, dig, w);
    }
}

/// Exact per-site T charge, rounded up: the least `t` with `t * t_den >= sites * t_num`.
/// A descriptor with no denominator is fail-closed at the saturated charge.
pub fn phase_t(sites: u64, a: &Atlas) -> (t: u128)
    ensures
        a.t_den != 0 ==> (t as int) * (a.t_den as int) >= (sites as int) * (a.t_num as int),
        a.t_den != 0 ==> ((t as int) - 1) * (a.t_den as int) < (sites as int) * (a.t_num as int),
        a.t_den == 0 ==> t == u128::MAX,
{
    if a.t_den == 0 {
        return u128::MAX;
    }
    let den: u128 = a.t_den as u128;
    assert((sites as int) * (a.t_num as int) <= (u64::MAX as int) * (u64::MAX as int))
        by (nonlinear_arith)
        requires sites <= u64::MAX, a.t_num <= u64::MAX;
    let num: u128 = (sites as u128) * (a.t_num as u128);
    if num == 0 {
        assert(0 * (den as int) == 0);
        assert((0int - 1) * (den as int) < 0) by (nonlinear_arith) requires den >= 1;
        return 0;
    }
    let m: u128 = num - 1;
    let q: u128 = m / den;
    let _r: u128 = m % den;
    assert(q * den + _r == m && _r < den) by (nonlinear_arith)
        requires q == m / den, _r == m % den, den > 0;
    assert(q <= q * den) by (nonlinear_arith) requires den >= 1, q >= 0;
    assert(((q + 1) as int) * (den as int) == (q as int) * (den as int) + (den as int))
        by (nonlinear_arith);
    q + 1
}

/// Exact share of the error pool claimed by `sites` sites, rounded up, as sixty
/// decimal digits (units of 10^-60): the least `c` with `c * allowance_den >=
/// sites * 10^60`. Out-of-domain descriptors and site counts are fail-closed at
/// the saturated claim (sixty nines).
pub fn claim_units60_ceil(sites: u64, a: &Atlas) -> (out: [u8; 60])
    ensures
        in_domain(sites, *a) ==> digits(out@)
            && (value(out@, 0) as int) * (a.allowance_den as int)
                >= (sites as int) * (radix(60) as int)
            && ((value(out@, 0) as int) - 1) * (a.allowance_den as int)
                < (sites as int) * (radix(60) as int),
        !in_domain(sites, *a) ==> forall|j: int| 0 <= j < 60 ==> out@[j] == 9u8,
{
    let den: u128 = a.allowance_den;
    if den == 0 || den > MAX_ALLOWANCE_DEN || (sites as u128) >= den {
        let saturated = [9u8; 60];
        assert(forall|j: int| 0 <= j < 60 ==> saturated@[j] == 9u8);
        return saturated;
    }
    claim_digits(sites, den)
}

/// The in-domain body of `claim_units60_ceil`: the sixty rounded-up digits of
/// `sites * 10^60 / den`. Kept on plain integers so the loops carry no borrow.
fn claim_digits(sites: u64, den: u128) -> (out: [u8; 60])
    requires
        0 < den <= MAX_ALLOWANCE_DEN,
        (sites as nat) < den as nat,
    ensures
        digits(out@),
        (value(out@, 0) as int) * (den as int) >= (sites as int) * (radix(60) as int),
        ((value(out@, 0) as int) - 1) * (den as int) < (sites as int) * (radix(60) as int),
{
    // 1. The sixty zero-padded decimal digits of `den - 1`, most significant first.
    let mut e = [0u8; 60];
    let mut v: u128 = den - 1;
    let mut i: usize = 60;
    assert(radix(0) == 1);
    assert(value(e@, 60) == 0);
    assert((v as nat) * radix(0) == (v as nat)) by (nonlinear_arith);
    while i > 0
        invariant
            i <= 60,
            0 < den <= MAX_ALLOWANCE_DEN,
            forall|j: int| i <= j < 60 ==> e@[j] <= 9,
            (v as nat) * radix((60 - i) as nat) + value(e@, i as int) == (den - 1) as nat,
        decreases i,
    {
        let ghost v_old = v as nat;
        let ghost w = radix((60 - i) as nat);
        let ghost old_e = e@;
        i -= 1;
        let digit: u8 = (v % 10) as u8;
        let rest: u128 = v / 10;
        assert(10 * rest + digit == v) by (nonlinear_arith)
            requires rest == v / 10, digit == v % 10;
        e[i] = digit;
        proof {
            suffix_agrees(old_e, e@, i + 1);
            radix_step((60 - i - 1) as nat);
            assert(radix((60 - i) as nat) == 10 * w);
            assert(value(e@, i as int) == (digit as nat) * w + value(old_e, (i + 1) as int));
            shift_column(v_old, rest as nat, digit as nat, w);
        }
        v = rest;
    }
    proof {
        assert(radix(60) > MAX_ALLOWANCE_DEN) by (compute_only);
        assert((v as nat) * radix(60) + value(e@, 0) == (den - 1) as nat);
        if v > 0 {
            assert((v as nat) * radix(60) >= 1 * radix(60)) by (nonlinear_arith) requires v >= 1;
            assert(false);
        }
        assert(0 * radix(60) == 0);
        assert(value(e@, 0) == (den - 1) as nat);
    }
    // 2. Streaming long division of `sites * 10^60 + (den - 1)` by `den`: the
    //    quotient digits ARE the rounded-up claim, with no carry pass.
    let mut out = [0u8; 60];
    let mut rem: u128 = sites as u128;
    let mut j: usize = 0;
    assert(radix(0) == 1);
    assert((sites as nat) * radix(0) == (sites as nat)) by (nonlinear_arith);
    assert(prefix_value(e@, 0) == 0 && prefix_value(out@, 0) == 0);
    assert(0 * (den as nat) == 0);
    while j < 60
        invariant
            j <= 60,
            0 < den <= MAX_ALLOWANCE_DEN,
            rem < den,
            value(e@, 0) == (den - 1) as nat,
            digits(e@),
            out@.len() == 60,
            forall|k: int| 0 <= k < j ==> out@[k] <= 9,
            (sites as nat) * radix(j as nat) + prefix_value(e@, j as int)
                == prefix_value(out@, j as int) * (den as nat) + (rem as nat),
        decreases 60 - j,
    {
        assert(e@[j as int] <= 9);
        let cur: u128 = rem * 10 + (e[j] as u128);
        let digit: u128 = cur / den;
        let next: u128 = cur % den;
        assert(digit * den + next == cur && next < den) by (nonlinear_arith)
            requires digit == cur / den, next == cur % den, den > 0;
        assert(cur < 10 * den) by (nonlinear_arith)
            requires rem < den, cur == rem * 10 + (e@[j as int] as u128), e@[j as int] <= 9;
        assert(digit < 10) by (nonlinear_arith)
            requires digit * den + next == cur, next >= 0, cur < 10 * den, den > 0;
        let ghost old_out = out@;
        let ghost po = prefix_value(out@, j as int) as nat;
        let ghost pe = prefix_value(e@, j as int) as nat;
        out[j] = digit as u8;
        proof {
            prefix_agrees(old_out, out@, j as int);
            radix_step(j as nat);
            assert(radix((j + 1) as nat) == 10 * radix(j as nat));
            assert(prefix_value(out@, (j + 1) as int) == 10 * po + digit as nat);
            assert(prefix_value(e@, (j + 1) as int) == 10 * pe + (e@[j as int]) as nat);
            shift_column(10 * (sites as nat), sites as nat, 0, radix(j as nat));
            assert((sites as nat) * (10 * radix(j as nat))
                == 10 * ((sites as nat) * radix(j as nat))) by (nonlinear_arith);
            assert((10 * po + digit as nat) * (den as nat)
                == 10 * (po * (den as nat)) + (digit as nat) * (den as nat))
                by (nonlinear_arith);
        }
        rem = next;
        j += 1;
    }
    proof {
        split(out@, 60);
        split(e@, 60);
        assert(radix(0) == 1);
        assert(value(out@, 60) == 0 && value(e@, 60) == 0);
        assert(prefix_value(out@, 60) * 1 == prefix_value(out@, 60)) by (nonlinear_arith);
        assert(prefix_value(e@, 60) * 1 == prefix_value(e@, 60)) by (nonlinear_arith);
        let c = value(out@, 0) as int;
        let d = den as int;
        // sites * 10^60 + (den - 1) == c * den + rem, with 0 <= rem < den.
        assert((c as int) * d + (rem as int) == (sites as int) * (radix(60) as int) + d - 1);
        assert(((c - 1) as int) * d == c * d - d) by (nonlinear_arith);
    }
    out
}

/// The four pinned atlases, ordered by ascending per-site expected T.
pub const ATLASES: [Atlas; 4] = [
    Atlas {
        id: AtlasId::Standalone,
        rule: "standalone-b3-certified-digits/v1",
        sha256: "30fd0481b413753e564c48fc57ca430820447d312929cf388bdf70450d258a41",
        allowance_den: 225_000_000_000,
        t_num: 114_001,
        t_den: 100,
    },
    Atlas {
        id: AtlasId::Pow2Neg40,
        rule: "full-run-b3-certified-digits/v1",
        sha256: "da285fc20507e7a9f8d229bcd5261c1c8514c17cca40489bd8e3369823781873",
        allowance_den: 1_099_511_627_776,
        t_num: 120_101,
        t_den: 100,
    },
    Atlas {
        id: AtlasId::Pow2Neg41,
        rule: "full-run-b3-certified-digits/v1",
        sha256: "a58a5ebf24fd8a6bb2054ee50452cc6755454667e28ff5223895b5430937f93d",
        allowance_den: 2_199_023_255_552,
        t_num: 138_401,
        t_den: 100,
    },
    Atlas {
        id: AtlasId::Pow2Neg45,
        rule: "full-run-b3-certified-digits/v1",
        sha256: "255c5e7e21f7d4e077eba30efb6e71af7cfc9d295440ad18128d71e0741604cc",
        allowance_den: 35_184_372_088_832,
        t_num: 150_101,
        t_den: 100,
    },
];

/// Sanity pin on the shipped table: exactly the four certified descriptors,
/// in strictly ascending per-site expected T, each with a usable allowance.
/// Invoked by the CLI before it prints or prices anything from the table.
pub fn atlases_pinned() -> (ok: bool)
    ensures ok,
{
    let _t = ATLASES;
    assert(_t[0].allowance_den == 225_000_000_000 && _t[0].t_num == 114_001 && _t[0].t_den == 100);
    assert(_t[1].allowance_den == 1_099_511_627_776 && _t[1].t_num == 120_101 && _t[1].t_den == 100);
    assert(_t[2].allowance_den == 2_199_023_255_552 && _t[2].t_num == 138_401 && _t[2].t_den == 100);
    assert(_t[3].allowance_den == 35_184_372_088_832 && _t[3].t_num == 150_101 && _t[3].t_den == 100);
    assert(_t[0].t_num < _t[1].t_num && _t[1].t_num < _t[2].t_num && _t[2].t_num < _t[3].t_num);
    assert(0 < _t[0].allowance_den <= MAX_ALLOWANCE_DEN);
    assert(0 < _t[1].allowance_den <= MAX_ALLOWANCE_DEN);
    assert(0 < _t[2].allowance_den <= MAX_ALLOWANCE_DEN);
    assert(0 < _t[3].allowance_den <= MAX_ALLOWANCE_DEN);
    true
}

} // verus!
