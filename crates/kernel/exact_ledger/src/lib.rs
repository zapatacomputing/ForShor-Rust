//! The exact error ledger of one run, in units of 10^-60.
//!
//! Every item carries its own bound as sixty big-endian decimal digits
//! (numeric, not ASCII), rounded up once when the item was created. The ledger
//! total is the exact sum of those bounds under the pool's weights: an operator
//! norm counts in full, and a half-diamond distance counts half under the
//! half-delta pool (rounded up once per item) and in full under the full pool.
//! A ledger whose total does not fit sixty digits, i.e. reaches one, is refused:
//! no pool reaches one, so such a total can never be below a pool.
//!
//! The decision is `total < pool`, strictly: a total equal to the pool is
//! refused. Callers own the provenance, sufficiency and completeness of the
//! item bounds they supply.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub open spec fn radix(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 10 * radix((n - 1) as nat) }
}

pub open spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

/// At column i the digit has weight 10^(len-1-i).
pub open spec fn value(d: Seq<u8>, i: int) -> nat
    decreases d.len() - i,
{
    if 0 <= i < d.len() {
        d[i] as nat * radix((d.len() - 1 - i) as nat) + value(d, i + 1)
    } else { 0 }
}

pub open spec fn digits(d: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < d.len() ==> d[j] <= 9
}

/// The ceiling of `v / 2`: a half-diamond item is never rounded down.
pub open spec fn half_up(v: nat) -> nat {
    (v + 1) / 2
}

/// `q` is the ceiling of `a / b`: the unique multiple-of-`b` step at or above
/// `a` by less than `b`. Stated without division so the proofs stay integral.
pub open spec fn is_ceil(q: nat, a: nat, b: nat) -> bool {
    b * q >= a && b * q < a + b
}

/// The norm in which an item's bound is stated. Mirrors the schema's
/// `ErrorUnit`; a kernel carries no dependencies, so it keeps its own copy.
#[derive(Clone, Copy)]
pub enum Unit {
    OperatorNorm,
    HalfDiamond,
}

/// The pool the ledger is compared with. Mirrors the schema's `BudgetRule`:
/// `HalfDelta` is delta/2 = 5 * 10^57 units, `Delta` is 10^58 units.
#[derive(Clone, Copy)]
pub enum Pool {
    HalfDelta,
    Delta,
}

/// One item's bound in units of 10^-60, with the norm it is stated in.
pub struct LedgerItem {
    pub units: [u8; 60],
    pub unit: Unit,
}

pub open spec fn pool_value(p: Pool) -> nat {
    match p {
        Pool::HalfDelta => 5 * radix(57),
        Pool::Delta => radix(58),
    }
}

/// What one item contributes to the total under `p`.
pub open spec fn item_units(it: LedgerItem, p: Pool) -> nat {
    if (it.unit is HalfDiamond) && (p is HalfDelta) {
        half_up(value(it.units@, 0))
    } else {
        value(it.units@, 0)
    }
}

pub open spec fn ledger(items: Seq<LedgerItem>, p: Pool, i: int) -> nat
    decreases items.len() - i,
{
    if 0 <= i < items.len() {
        item_units(items[i], p) + ledger(items, p, i + 1)
    } else { 0 }
}

pub open spec fn all_digits(items: Seq<LedgerItem>, i: int) -> bool
    decreases items.len() - i,
{
    if 0 <= i < items.len() {
        digits(items[i].units@) && all_digits(items, i + 1)
    } else { true }
}

// ---------------------------------------------------------------- proof base

proof fn radix_pos(n: nat)
    ensures radix(n) > 0,
    decreases n,
{
    if n > 0 { radix_pos((n - 1) as nat); }
}

proof fn pow2_pos(n: nat)
    ensures pow2(n) > 0,
    decreases n,
{
    if n > 0 { pow2_pos((n - 1) as nat); }
}

proof fn suffix_agrees(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        a.len() == b.len(), 0 <= i <= a.len(),
        forall|j: int| i <= j < a.len() ==> a[j] == b[j],
    ensures value(a, i) == value(b, i),
    decreases a.len() - i,
{
    if i < a.len() {
        assert(a[i] == b[i]);
        suffix_agrees(a, b, i + 1);
    }
}

proof fn zero_suffix(d: Seq<u8>, i: int)
    requires 0 <= i <= d.len(), forall|j: int| i <= j < d.len() ==> d[j] == 0,
    ensures value(d, i) == 0,
    decreases d.len() - i,
{
    if i < d.len() {
        assert(d[i] == 0);
        zero_suffix(d, i + 1);
    }
}

/// A sequence of digits is strictly below the power of ten of its own length.
proof fn value_bound(d: Seq<u8>, i: int)
    requires digits(d), 0 <= i <= d.len(),
    ensures value(d, i) < radix((d.len() - i) as nat),
    decreases d.len() - i,
{
    if i < d.len() {
        value_bound(d, i + 1);
        let w = radix((d.len() - 1 - i) as nat);
        radix_pos((d.len() - 1 - i) as nat);
        assert(radix((d.len() - i) as nat) == 10 * w);
        assert(d[i] as nat * w + w <= 10 * w) by (nonlinear_arith)
            requires d[i] <= 9, w > 0;
    }
}

/// Writing one digit into an all-zero column adds exactly its weight.
proof fn prefix_update(old: Seq<u8>, new: Seq<u8>, i: int, k: int)
    requires
        old.len() == new.len(), 0 <= k <= i < old.len(), old[i] == 0,
        forall|j: int| 0 <= j < old.len() && j != i ==> old[j] == new[j],
    ensures value(new, k) == value(old, k) + new[i] as nat * radix((old.len() - 1 - i) as nat),
    decreases i - k,
{
    if k < i {
        assert(old[k] == new[k]);
        prefix_update(old, new, i, k + 1);
    } else {
        suffix_agrees(old, new, i + 1);
    }
}

/// One decimal column of a comparison: the more significant digit decides.
proof fn column_compare(x: u8, y: u8, va: nat, vb: nat, w: nat)
    requires x <= 9, y <= 9, w > 0, va < w, vb < w,
    ensures
        x < y ==> x * w + va < y * w + vb,
        x > y ==> !(x * w + va < y * w + vb),
        x == y ==> ((x * w + va < y * w + vb) == (va < vb)),
{
    if x < y {
        assert((x + 1) * w <= y * w) by (nonlinear_arith) requires x + 1 <= y, w > 0;
        assert(x * w + w == (x + 1) * w) by (nonlinear_arith);
    }
    if x > y {
        assert((y + 1) * w <= x * w) by (nonlinear_arith) requires y + 1 <= x, w > 0;
        assert(y * w + w == (y + 1) * w) by (nonlinear_arith);
    }
}

/// One decimal column of a halving: `2 * digit + outgoing = 10 * incoming + d`.
proof fn column_halve(d: u8, out: u8, incoming: u8, outgoing: u8, w: nat)
    requires 2 * out + outgoing == 10 * incoming + d, w > 0,
    ensures 2 * (out as nat * w) + outgoing as nat * w
        == incoming as nat * (10 * w) + d as nat * w,
{
    assert((2 * out + outgoing) * w == (10 * incoming + d) * w);
    assert(2 * (out as nat * w) + outgoing as nat * w
        == incoming as nat * (10 * w) + d as nat * w)
        by (nonlinear_arith)
        requires (2 * out + outgoing) * w == (10 * incoming + d) * w;
}

/// One decimal column of an addition, with the incoming and outgoing carry.
proof fn column_add(a: u8, b: u8, digit: u8, incoming: u8, outgoing: u8, w: nat)
    requires a + b + incoming == digit + 10 * outgoing, w > 0,
    ensures a as nat * w + b as nat * w + incoming as nat * w
        == digit as nat * w + outgoing as nat * (10 * w),
{
    assert((a + b + incoming) * w == (digit + 10 * outgoing) * w);
    assert(a as nat * w + b as nat * w + incoming as nat * w
        == digit as nat * w + outgoing as nat * (10 * w))
        by (nonlinear_arith)
        requires (a + b + incoming) * w == (digit + 10 * outgoing) * w;
}

/// At most one natural number is the ceiling of `a / b`.
proof fn ceil_unique(q1: nat, q2: nat, a: nat, b: nat)
    requires b > 0, b * q1 >= a, b * q1 < a + b, b * q2 >= a, b * q2 < a + b,
    ensures q1 == q2,
{
    assert(q1 == q2) by (nonlinear_arith)
        requires b > 0, b * q1 >= a, b * q1 < a + b, b * q2 >= a, b * q2 < a + b;
}

/// The halving remainder characterizes `half_up`.
proof fn half_up_is(v: nat, h: nat)
    requires 2 * h >= v, 2 * h < v + 2,
    ensures h == half_up(v),
{
    let q = (v + 1) / 2;
    let r = (v + 1) % 2;
    assert(v + 1 == 2 * q + r) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((v + 1) as int, 2);
    }
    assert(r < 2) by {
        vstd::arithmetic::div_mod::lemma_mod_bound((v + 1) as int, 2);
    }
}

// ------------------------------------------------------------------- machines

/// Whether every digit of `d` is a decimal digit.
pub fn checked(d: &[u8; 60]) -> (ok: bool)
    ensures ok <==> digits(d@),
{
    let mut i: usize = 0;
    while i < 60
        invariant i <= 60, forall|j: int| 0 <= j < i ==> d@[j] <= 9,
        decreases 60 - i,
    {
        if d[i] > 9 {
            assert(!digits(d@));
            return false;
        }
        i += 1;
    }
    true
}

/// Strictly below: `a < b`, refusing either malformed operand.
pub fn below(a: &[u8; 60], b: &[u8; 60]) -> (lt: bool)
    ensures lt <==> digits(a@) && digits(b@) && value(a@, 0) < value(b@, 0),
{
    if !checked(a) || !checked(b) {
        return false;
    }
    let mut i: usize = 60;
    let mut lt = false;
    while i > 0
        invariant
            i <= 60, digits(a@), digits(b@),
            lt == (value(a@, i as int) < value(b@, i as int)),
        decreases i,
    {
        i -= 1;
        let x = a[i];
        let y = b[i];
        proof {
            radix_pos((59 - i) as nat);
            value_bound(a@, i + 1);
            value_bound(b@, i + 1);
            assert((60 - (i + 1)) as nat == (59 - i) as nat);
            column_compare(x, y, value(a@, i + 1), value(b@, i + 1), radix((59 - i) as nat));
        }
        if x < y {
            lt = true;
        } else if x > y {
            lt = false;
        }
    }
    lt
}

/// Whether the exact ledger total fits strictly inside `p`.
pub fn accept(total: &[u8; 60], p: Pool) -> (ok: bool)
    ensures ok <==> digits(total@) && value(total@, 0) < pool_value(p),
{
    let pool = pool_digits(p);
    below(total, &pool)
}

/// The pool's own sixty digits: delta/2 = .005, or delta = .01.
pub fn pool_digits(p: Pool) -> (d: [u8; 60])
    ensures digits(d@), value(d@, 0) == pool_value(p),
{
    let mut d = [0u8; 60];
    match p {
        Pool::HalfDelta => {
            d[2] = 5;
            proof {
                zero_suffix(d@, 3);
                assert(d@[0] == 0 && d@[1] == 0 && d@[2] == 5);
                assert(value(d@, 2) == 5 * radix(57) + value(d@, 3));
                assert(value(d@, 1) == 0 * radix(58) + value(d@, 2));
                assert(value(d@, 0) == 0 * radix(59) + value(d@, 1));
                assert(value(d@, 0) == 5 * radix(57));
            }
        }
        Pool::Delta => {
            d[1] = 1;
            proof {
                zero_suffix(d@, 2);
                assert(d@[0] == 0 && d@[1] == 1);
                assert(value(d@, 1) == radix(58) + value(d@, 2));
                assert(value(d@, 0) == 0 * radix(59) + value(d@, 1));
                assert(value(d@, 0) == radix(58));
            }
        }
    }
    d
}

/// `a + b`, or `None` when the sum reaches one.
fn add60(a: &[u8; 60], b: &[u8; 60]) -> (r: Option<[u8; 60]>)
    requires digits(a@), digits(b@),
    ensures
        r.is_some() <==> value(a@, 0) + value(b@, 0) < radix(60),
        r.is_some() ==> digits(r.unwrap()@)
            && value(r.unwrap()@, 0) == value(a@, 0) + value(b@, 0),
{
    let mut out = [0u8; 60];
    let mut i: usize = 60;
    let mut carry = 0u8;
    while i > 0
        invariant
            i <= 60, carry <= 1, digits(a@), digits(b@), digits(out@),
            forall|j: int| 0 <= j < i ==> out@[j] == 0,
            value(a@, i as int) + value(b@, i as int)
                == carry as nat * radix((60 - i) as nat) + value(out@, i as int),
        decreases i,
    {
        i -= 1;
        let s = a[i] + b[i] + carry;
        let next = if s >= 10 { 1u8 } else { 0u8 };
        let digit = s - 10 * next;
        let ghost old_out = out@;
        out[i] = digit;
        proof {
            prefix_update(old_out, out@, i as int, i as int);
            suffix_agrees(old_out, out@, i + 1);
            radix_pos((59 - i) as nat);
            column_add(a@[i as int], b@[i as int], digit, carry, next, radix((59 - i) as nat));
            assert(radix((60 - i) as nat) == 10 * radix((59 - i) as nat));
        }
        carry = next;
    }
    proof {
        value_bound(out@, 0);
        radix_pos(60);
    }
    if carry == 1 { None } else { Some(out) }
}

/// `d / 2` with the discarded bit, over any width.
fn halve<const N: usize>(d: &[u8; N]) -> (r: ([u8; N], u8))
    requires digits(d@), N > 0,
    ensures
        digits(r.0@), r.1 <= 1,
        2 * value(r.0@, 0) + r.1 as nat == value(d@, 0),
{
    let mut out = [0u8; N];
    let mut rem = 0u8;
    let mut i: usize = 0;
    proof {
        zero_suffix(out@, 0);
        assert(radix((N - 0) as nat) >= 0);
    }
    while i < N
        invariant
            i <= N, rem <= 1, digits(d@), digits(out@),
            forall|j: int| i <= j < N ==> out@[j] == 0,
            2 * value(out@, 0) + rem as nat * radix((N - i) as nat) + value(d@, i as int)
                == value(d@, 0),
        decreases N - i,
    {
        let cur = 10 * rem + d[i];
        let digit = cur / 2;
        let next = cur % 2;
        let ghost old_out = out@;
        out[i] = digit;
        proof {
            prefix_update(old_out, out@, i as int, 0);
            radix_pos((N - 1 - i) as nat);
            column_halve(d@[i as int], digit, rem, next, radix((N - 1 - i) as nat));
            assert(radix((N - i) as nat) == 10 * radix((N - 1 - i) as nat));
        }
        rem = next;
        i += 1;
    }
    proof {
        zero_suffix(out@, N as int);
        assert(radix(0) == 1);
    }
    (out, rem)
}

/// `half_up(d)`: a half-diamond item's contribution under the half-delta pool.
fn half_ceil60(d: &[u8; 60]) -> (r: [u8; 60])
    requires digits(d@),
    ensures digits(r@), value(r@, 0) == half_up(value(d@, 0)),
{
    let (out, bit) = halve::<60>(d);
    if bit == 0 {
        proof { half_up_is(value(d@, 0), value(out@, 0)); }
        out
    } else {
        let mut one = [0u8; 60];
        let ghost zero = one@;
        proof { zero_suffix(zero, 0); }
        one[59] = 1;
        proof {
            prefix_update(zero, one@, 59, 0);
            assert(one@[59] == 1);
            assert(radix(0) == 1);
            assert(one@[59] as nat * radix(0) == 1) by (nonlinear_arith)
                requires one@[59] == 1, radix(0) == 1;
            assert(value(one@, 0) == 1);
            value_bound(d@, 0);
            value_bound(out@, 0);
            radix_pos(60);
            assert(value(out@, 0) + 1 < radix(60)) by (nonlinear_arith)
                requires
                    2 * value(out@, 0) + 1 == value(d@, 0),
                    value(d@, 0) < radix(60),
                    radix(60) > 0;
        }
        match add60(&out, &one) {
            Some(x) => {
                proof {
                    assert(value(x@, 0) == value(out@, 0) + 1);
                    half_up_is(value(d@, 0), value(x@, 0));
                }
                x
            }
            None => out,
        }
    }
}

/// Whether an item in `u` counts half in `p`.
fn weighs_half(u: Unit, p: Pool) -> (r: bool)
    ensures r == ((u is HalfDiamond) && (p is HalfDelta)),
{
    match u {
        Unit::HalfDiamond => match p {
            Pool::HalfDelta => true,
            Pool::Delta => false,
        },
        Unit::OperatorNorm => false,
    }
}

/// One item's own sixty digits.
fn copy60(d: &[u8; 60]) -> (r: [u8; 60])
    ensures r@ == d@,
{
    *d
}

/// The exact weighted total of `items` under `p`, or `None` when it reaches
/// one (no pool reaches one, so such a ledger is refused).
pub fn weighted_total(items: &[LedgerItem], p: Pool) -> (r: Option<[u8; 60]>)
    ensures
        r.is_some() <==> all_digits(items@, 0) && ledger(items@, p, 0) < radix(60),
        r.is_some() ==> digits(r.unwrap()@)
            && value(r.unwrap()@, 0) == ledger(items@, p, 0),
{
    let mut acc = [0u8; 60];
    let mut i: usize = 0;
    proof { zero_suffix(acc@, 0); }
    while i < items.len()
        invariant
            i <= items.len(), digits(acc@),
            all_digits(items@, 0) == all_digits(items@, i as int),
            value(acc@, 0) + ledger(items@, p, i as int) == ledger(items@, p, 0),
        decreases items.len() - i,
    {
        let unit = items[i].unit;
        let units = copy60(&items[i].units);
        if !checked(&units) {
            assert(!all_digits(items@, i as int));
            return None;
        }
        let term = if weighs_half(unit, p) {
            half_ceil60(&units)
        } else {
            copy60(&units)
        };
        assert(value(term@, 0) == item_units(items@[i as int], p));
        match add60(&acc, &term) {
            Some(next) => acc = next,
            None => {
                assert(ledger(items@, p, i as int) >= item_units(items@[i as int], p));
                return None;
            }
        }
        i += 1;
    }
    proof { value_bound(acc@, 0); }
    Some(acc)
}

/// The first column below sixty that holds a nonzero digit, or sixty.
fn first_nonzero_below_60(buf: &[u8; 120]) -> (r: usize)
    ensures
        r <= 60,
        forall|m: int| 0 <= m < r ==> buf@[m] == 0,
        r < 60 ==> buf@[r as int] != 0,
{
    let mut j: usize = 0;
    while j < 60 && buf[j] == 0
        invariant
            j <= 60,
            forall|m: int| 0 <= m < j ==> buf@[m] == 0,
        decreases 60 - j,
    {
        j += 1;
    }
    j
}

/// A bound held in units of 2^-128, re-expressed in units of 10^-60 and
/// rounded up once. `x` holds the count of 2^-128 units as sixty digits;
/// `None` when the count or its conversion reaches one.
pub fn round_up_2neg128(x: &[u8; 60]) -> (r: Option<[u8; 60]>)
    ensures
        r.is_some() ==> digits(r.unwrap()@)
            && is_ceil(value(r.unwrap()@, 0), value(x@, 0) * radix(60), pow2(128)),
        r.is_none() ==> !digits(x@) || forall|q: nat|
            #[trigger] is_ceil(q, value(x@, 0) * radix(60), pow2(128)) ==> q >= radix(60),
{
    if !checked(x) {
        return None;
    }
    // The count scaled by 10^60: the sixty digits move into the high columns.
    let mut buf = [0u8; 120];
    let mut k: usize = 0;
    while k < 60
        invariant
            k <= 60, digits(x@), digits(buf@),
            forall|j: int| 0 <= j < k ==> buf@[j] == x@[j],
            forall|j: int| k <= j < 120 ==> buf@[j] == 0,
        decreases 60 - k,
    {
        buf[k] = x[k];
        k += 1;
    }
    let ghost scaled = value(x@, 0) * radix(60);
    let ghost mut rest: nat = 0;
    let mut shifts: usize = 0;
    let mut inexact = false;
    proof {
        scaled_value(x@, buf@);
        assert(pow2(0) == 1);
        assert(pow2(0) * value(buf@, 0) == value(buf@, 0));
    }
    while shifts < 128
        invariant
            shifts <= 128, digits(buf@),
            scaled == value(x@, 0) * radix(60),
            pow2(shifts as nat) * value(buf@, 0) + rest == scaled,
            rest < pow2(shifts as nat),
            inexact == (rest > 0),
        decreases 128 - shifts,
    {
        let ghost before = value(buf@, 0);
        let (next, bit) = halve::<120>(&buf);
        proof {
            pow2_pos(shifts as nat);
            let k = pow2(shifts as nat);
            assert(pow2((shifts + 1) as nat) == 2 * k);
            assert(2 * k * value(next@, 0) + bit as nat * k == k * before)
                by (nonlinear_arith)
                requires 2 * value(next@, 0) + bit as nat == before;
            assert(bit as nat * k <= k) by (nonlinear_arith) requires bit <= 1, k > 0;
            assert(bit == 0 ==> bit as nat * k == 0) by (nonlinear_arith);
            assert(bit == 1 ==> bit as nat * k == k) by (nonlinear_arith);
            rest = rest + bit as nat * k;
        }
        buf = next;
        if bit == 1 {
            inexact = true;
        }
        shifts += 1;
    }

    // The quotient's own sixty digits: anything above them is at least one.
    let j = first_nonzero_below_60(&buf);
    if j < 60 {
        proof {
            pow2_pos(128);
            value_ge_digit(buf@, j as int);
            radix_ge(60, (119 - j) as nat);
            radix_pos((119 - j) as nat);
            let w = radix((119 - j) as nat);
            assert(buf@[j as int] as nat * w >= w) by (nonlinear_arith)
                requires buf@[j as int] >= 1, w > 0;
            assert(value(buf@, 0) >= radix(60));
            refuse_above_one(scaled, rest, value(buf@, 0));
            assert(scaled == value(x@, 0) * radix(60));
            assert forall|q: nat|
                #[trigger] is_ceil(q, value(x@, 0) * radix(60), pow2(128))
                implies q >= radix(60) by {
                assert(is_ceil(q, scaled, pow2(128)));
            }
        }
        return None;
    }
    assert(forall|m: int| 0 <= m < 60 ==> buf@[m] == 0);
    let mut out = [0u8; 60];
    let mut m: usize = 0;
    while m < 60
        invariant
            m <= 60, digits(buf@), digits(out@),
            scaled == value(x@, 0) * radix(60),
            inexact == (rest > 0), rest < pow2(128),
            pow2(128) * value(buf@, 0) + rest == scaled,
            forall|t: int| 0 <= t < 60 ==> buf@[t] == 0,
            forall|t: int| 0 <= t < m ==> out@[t] == buf@[60 + t],
            forall|t: int| m <= t < 60 ==> out@[t] == 0,
        decreases 60 - m,
    {
        out[m] = buf[60 + m];
        m += 1;
    }
    proof {
        zero_prefix(buf@);
        tail_value(buf@, out@, 0);
        pow2_pos(128);
    }
    if !inexact {
        return Some(out);
    }
    let mut one = [0u8; 60];
    let ghost zero = one@;
    proof { zero_suffix(zero, 0); }
    one[59] = 1;
    proof {
        prefix_update(zero, one@, 59, 0);
        assert(one@[59] == 1);
        assert(radix(0) == 1);
        assert(one@[59] as nat * radix(0) == 1) by (nonlinear_arith)
            requires one@[59] == 1, radix(0) == 1;
        assert(value(one@, 0) == 1);
    }
    match add60(&out, &one) {
        Some(q) => {
            proof {
                assert(value(q@, 0) == value(out@, 0) + 1);
                assert(pow2(128) * (value(out@, 0) + 1) == pow2(128) * value(out@, 0) + pow2(128))
                    by (nonlinear_arith);
            }
            Some(q)
        }
        None => {
            proof { refuse_rounded_up(scaled, rest, value(out@, 0)); }
            None
        }
    }
}

/// `10^(a+b) = 10^a * 10^b`.
proof fn radix_add(a: nat, b: nat)
    ensures radix(a + b) == radix(a) * radix(b),
    decreases b,
{
    if b > 0 {
        let c = (b - 1) as nat;
        radix_add(a, c);
        assert(b == c + 1);
        assert(radix(b) == 10 * radix(c));
        assert((a + b) as nat == (a + c) as nat + 1);
        assert(radix((a + b) as nat) == 10 * radix((a + c) as nat));
        assert(10 * (radix(a) * radix(c)) == radix(a) * (10 * radix(c))) by (nonlinear_arith);
    } else {
        assert(radix(0) == 1);
        assert(radix(a) * radix(0) == radix(a)) by (nonlinear_arith) requires radix(0) == 1;
        assert((a + b) as nat == a);
    }
}

/// Powers of ten grow with their exponent.
proof fn radix_ge(a: nat, b: nat)
    requires a <= b,
    ensures radix(b) >= radix(a),
    decreases b - a,
{
    if a < b {
        radix_ge(a, (b - 1) as nat);
        radix_pos((b - 1) as nat);
    }
}

/// A number is at least any one of its own columns.
proof fn value_ge_digit(d: Seq<u8>, j: int)
    requires 0 <= j < d.len(),
    ensures value(d, 0) >= d[j] as nat * radix((d.len() - 1 - j) as nat),
{
    value_ge_digit_from(d, j, 0);
}

proof fn value_ge_digit_from(d: Seq<u8>, j: int, k: int)
    requires 0 <= k <= j < d.len(),
    ensures value(d, k) >= d[j] as nat * radix((d.len() - 1 - j) as nat),
    decreases j - k,
{
    if k < j {
        value_ge_digit_from(d, j, k + 1);
    }
}

/// The sixty high columns of the scaled buffer carry the scaling.
proof fn scaled_value(x: Seq<u8>, buf: Seq<u8>)
    requires
        x.len() == 60, buf.len() == 120,
        forall|j: int| 0 <= j < 60 ==> buf[j] == x[j],
        forall|j: int| 60 <= j < 120 ==> buf[j] == 0,
    ensures value(buf, 0) == value(x, 0) * radix(60),
{
    scaled_value_from(x, buf, 0);
}

proof fn scaled_value_from(x: Seq<u8>, buf: Seq<u8>, k: int)
    requires
        x.len() == 60, buf.len() == 120, 0 <= k <= 60,
        forall|j: int| 0 <= j < 60 ==> buf[j] == x[j],
        forall|j: int| 60 <= j < 120 ==> buf[j] == 0,
    ensures value(buf, k) == value(x, k) * radix(60),
    decreases 60 - k,
{
    if k < 60 {
        scaled_value_from(x, buf, k + 1);
        radix_add((59 - k) as nat, 60);
        assert((119 - k) as nat == (59 - k) as nat + 60);
        let w = radix((59 - k) as nat);
        let s = radix(60);
        let hi = x[k] as nat;
        let lo = value(x, k + 1);
        assert(buf[k] == x[k]);
        assert(value(buf, k) == buf[k] as nat * radix((119 - k) as nat) + value(buf, k + 1));
        assert(value(x, k) == x[k] as nat * radix((59 - k) as nat) + value(x, k + 1));
        assert(radix((119 - k) as nat) == w * s);
        assert(value(buf, k) == hi * (w * s) + lo * s);
        assert(value(x, k) == hi * w + lo);
        assert((hi * w + lo) * s == hi * (w * s) + lo * s) by (nonlinear_arith);
    } else {
        zero_suffix(buf, 60);
        assert(value(x, k) == 0);
        assert(value(x, k) * radix(60) == 0) by (nonlinear_arith) requires value(x, k) == 0;
    }
}

/// Sixty zero columns in front change nothing.
proof fn zero_prefix(d: Seq<u8>)
    requires d.len() == 120, forall|j: int| 0 <= j < 60 ==> d[j] == 0,
    ensures value(d, 0) == value(d, 60),
{
    zero_prefix_from(d, 0);
}

proof fn zero_prefix_from(d: Seq<u8>, k: int)
    requires d.len() == 120, 0 <= k <= 60, forall|j: int| 0 <= j < 60 ==> d[j] == 0,
    ensures value(d, k) == value(d, 60),
    decreases 60 - k,
{
    if k < 60 {
        zero_prefix_from(d, k + 1);
        assert(d[k] == 0);
    }
}

/// The low sixty columns of the buffer, read on their own.
proof fn tail_value(buf: Seq<u8>, out: Seq<u8>, k: int)
    requires
        buf.len() == 120, out.len() == 60, 0 <= k <= 60,
        forall|t: int| 0 <= t < 60 ==> out[t] == buf[60 + t],
    ensures value(buf, 60 + k) == value(out, k),
    decreases 60 - k,
{
    if k < 60 {
        tail_value(buf, out, k + 1);
        assert(out[k] == buf[60 + k]);
        assert((119 - (60 + k)) as nat == (59 - k) as nat);
    }
}

/// A quotient that already reaches one leaves no admissible ceiling below one.
proof fn refuse_above_one(scaled: nat, rest: nat, floor: nat)
    requires
        pow2(128) * floor + rest == scaled, pow2(128) > 0, floor >= radix(60),
    ensures forall|q: nat| #[trigger] is_ceil(q, scaled, pow2(128)) ==> q >= radix(60),
{
    assert forall|q: nat| #[trigger] is_ceil(q, scaled, pow2(128)) implies q >= radix(60) by {
        assert(pow2(128) * q >= pow2(128) * floor) by (nonlinear_arith)
            requires pow2(128) * q >= scaled, pow2(128) * floor + rest == scaled;
        assert(q >= floor) by (nonlinear_arith)
            requires pow2(128) * q >= pow2(128) * floor, pow2(128) > 0;
    }
}

/// The rounded-up quotient reaches one, so no admissible ceiling is below one.
proof fn refuse_rounded_up(scaled: nat, rest: nat, floor: nat)
    requires
        pow2(128) * floor + rest == scaled, pow2(128) > 0, rest > 0,
        floor + 1 >= radix(60),
    ensures forall|q: nat| #[trigger] is_ceil(q, scaled, pow2(128)) ==> q >= radix(60),
{
    assert forall|q: nat| #[trigger] is_ceil(q, scaled, pow2(128)) implies q >= radix(60) by {
        assert(pow2(128) * q > pow2(128) * floor) by (nonlinear_arith)
            requires pow2(128) * q >= scaled, pow2(128) * floor + rest == scaled, rest > 0;
        assert(q > floor) by (nonlinear_arith)
            requires pow2(128) * q > pow2(128) * floor, pow2(128) > 0;
    }
}

} // verus!

#[cfg(test)]
mod tests;
