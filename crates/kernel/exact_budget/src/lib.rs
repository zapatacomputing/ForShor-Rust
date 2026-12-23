//! Arithmetic for the default .005 synthesis pool, in units of 10^-60.
//! Each normalized reservation or derived charge is a big-endian sequence
//! of sixty fractional digits (numeric, not ASCII). Callers are responsible
//! for the provenance, sufficiency, and completeness of the supplied costs.
//!
//! Exact integer decimal-pool reservation accounting for one PP, PTP, or
//! full order-finding run. At delta = 0.01 the default half-pool is 0.005.
//! This strict-residual check enforces exact conservation of the pool and
//! leaves sublimit policy checks to higher-level callers.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub open spec fn radix(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 10 * radix((n - 1) as nat) }
}

pub open spec fn pool() -> nat { 5 * radix(57) }

// At column i the digit has weight 10^(59-i).
pub open spec fn value(d: Seq<u8>, i: int) -> nat
    decreases 60 - i,
{
    if 0 <= i < 60 && d.len() == 60 {
        d[i] as nat * radix((59 - i) as nat) + value(d, i + 1)
    } else { 0 }
}

pub open spec fn digits(d: Seq<u8>) -> bool {
    d.len() == 60 && forall|j: int| 0 <= j < 60 ==> d[j] <= 9
}

pub open spec fn valid(d: Seq<u8>) -> bool {
    digits(d) && value(d, 0) > 0
}

pub open spec fn total(terms: Seq<Vec<u8>>, i: int) -> nat
    decreases terms.len() - i,
{
    if 0 <= i < terms.len() {
        value(terms[i]@, 0) + total(terms, i + 1)
    } else { 0 }
}

pub open spec fn all_valid(terms: Seq<Vec<u8>>, i: int) -> bool
    decreases terms.len() - i,
{
    if 0 <= i < terms.len() {
        valid(terms[i]@) && all_valid(terms, i + 1)
    } else { true }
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

proof fn zero_suffix(d: Seq<u8>, i: int)
    requires d.len() == 60, 0 <= i <= 60, forall|j: int| i <= j < 60 ==> d[j] == 0,
    ensures value(d, i) == 0,
    decreases 60 - i,
{
    if i < 60 {
        assert(d[i] == 0);
        zero_suffix(d, i + 1);
    }
}

fn initial() -> (balance: [u8; 60])
    ensures valid(balance@), value(balance@, 0) == pool(),
{
    let mut balance = [0u8; 60];
    balance[2] = 5;
    proof {
        zero_suffix(balance@, 3);
        assert(balance@[0] == 0 && balance@[1] == 0 && balance@[2] == 5);
        assert(value(balance@, 2) == pool());
        assert(value(balance@, 1) == pool());
        assert(value(balance@, 0) == pool());
        assert(radix(57) > 0) by (compute_only);
    }
    balance
}

// One decimal column, including the incoming and outgoing borrow. Keeping
// the products here isolates nonlinear reasoning from the executable loop.
proof fn column(a: u8, b: u8, digit: u8, incoming: u8, outgoing: u8, w: nat)
    requires
        a <= 9, b <= 9, digit <= 9, w > 0,
        a + 10 * outgoing == b + incoming + digit,
    ensures
        a * w + outgoing * (10 * w) == b * w + incoming * w + digit * w,
        digit * w + w <= 10 * w,
        (digit * w == 0) == (digit == 0),
        (b * w == 0) == (b == 0),
{
    assert((a + 10 * outgoing) * w == (b + incoming + digit) * w);
    assert(a * w + outgoing * (10 * w) == b * w + incoming * w + digit * w)
        by (nonlinear_arith)
        requires (a + 10 * outgoing) * w == (b + incoming + digit) * w;
    assert(digit * w + w <= 10 * w) by (nonlinear_arith) requires digit <= 9, w > 0;
    assert((digit * w == 0) == (digit == 0)) by (nonlinear_arith) requires w > 0;
    assert((b * w == 0) == (b == 0)) by (nonlinear_arith) requires w > 0;
}

fn debit(balance: &[u8; 60], term: &Vec<u8>) -> (result: Option<[u8; 60]>)
    requires valid(balance@),
    ensures
        result.is_some() <==> valid(term@) && value(term@, 0) < value(balance@, 0),
        result.is_some() ==> valid(result.unwrap()@)
            && value(result.unwrap()@, 0) + value(term@, 0) == value(balance@, 0),
{
    if term.len() != 60 { return None; }
    let mut out = [0u8; 60];
    let mut i: usize = 60;
    let mut borrow = 0u8;
    let mut nonzero_term = false;
    let mut nonzero_out = false;
    while i > 0
        invariant
            i <= 60, valid(balance@), term.len() == 60, borrow <= 1,
            forall|j: int| i <= j < 60 ==> term@[j] <= 9,
            forall|j: int| i <= j < 60 ==> out@[j] <= 9,
            nonzero_term == (value(term@, i as int) > 0),
            nonzero_out == (value(out@, i as int) > 0),
            value(out@, i as int) < radix((60 - i) as nat),
            value(balance@, i as int) + borrow * radix((60 - i) as nat)
                == value(term@, i as int) + value(out@, i as int),
        decreases i,
    {
        i -= 1;
        let b = term[i];
        if b > 9 {
            assert(!digits(term@));
            return None;
        }
        let a = balance[i];
        let sub = b + borrow;
        let next = if a < sub { 1u8 } else { 0u8 };
        let digit = a + 10 * next - sub;
        let ghost old_out = out@;
        out[i] = digit;
        proof {
            suffix_agrees(old_out, out@, i + 1);
            column(a, b, digit, borrow, next, radix((59 - i) as nat));
            assert(radix((60 - i) as nat) == 10 * radix((59 - i) as nat));
        }
        borrow = next;
        nonzero_term = nonzero_term || b != 0;
        nonzero_out = nonzero_out || digit != 0;
    }
    if !nonzero_term || borrow != 0 || !nonzero_out { None } else { Some(out) }
}

/// Empty input leaves the pool intact. Reject malformed or zero terms,
/// overdraw, and exact exhaustion. No rounding or floating comparison.
pub fn allocate(terms: &[Vec<u8>]) -> (result: Option<[u8; 60]>)
    ensures
        result.is_some() <==> all_valid(terms@, 0) && total(terms@, 0) < pool(),
        result.is_none() <==> !all_valid(terms@, 0) || total(terms@, 0) >= pool(),
        result.is_some() ==> valid(result.unwrap()@)
            && total(terms@, 0) + value(result.unwrap()@, 0) == pool(),
{
    let mut balance = initial();
    let mut i: usize = 0;
    while i < terms.len()
        invariant
            i <= terms.len(), valid(balance@),
            all_valid(terms@, 0) == all_valid(terms@, i as int),
            total(terms@, 0) + value(balance@, 0) == pool() + total(terms@, i as int),
        decreases terms.len() - i,
    {
        match debit(&balance, &terms[i]) {
            Some(rest) => balance = rest,
            None => return None,
        }
        i += 1;
    }
    Some(balance)
}

proof fn radix_pos(n: nat)
    ensures radix(n) > 0,
    decreases n,
{
    if n > 0 { radix_pos((n - 1) as nat); }
}

/// Validate an arbitrary 60-digit fractional pool (units of 10^-60)
/// for generalized multi-run (delta/s) or participant-selected error budgets.
pub fn check_pool(p: &[u8; 60]) -> (ok: bool)
    ensures ok <==> valid(p@),
{
    let mut i: usize = 60;
    let mut nonzero = false;
    while i > 0
        invariant
            i <= 60,
            forall|j: int| i <= j < 60 ==> p@[j] <= 9,
            nonzero == (value(p@, i as int) > 0),
        decreases i,
    {
        i -= 1;
        if p[i] > 9 {
            assert(!digits(p@));
            return false;
        }
        proof {
            radix_pos((59 - i) as nat);
            assert((p[i as int] as nat * radix((59 - i) as nat) == 0) == (p[i as int] == 0))
                by (nonlinear_arith)
                requires radix((59 - i) as nat) > 0;
        }
        nonzero = nonzero || p[i] != 0;
    }
    if !nonzero { return false; }
    true
}

/// Exact 60-digit decimal allocation from an arbitrary verified pool `pool_digits`.
pub fn allocate_from(pool_digits: &[u8; 60], terms: &[Vec<u8>]) -> (result: Option<[u8; 60]>)
    ensures
        result.is_some() <==> valid(pool_digits@) && all_valid(terms@, 0) && total(terms@, 0) < value(pool_digits@, 0),
        result.is_none() <==> !valid(pool_digits@) || !all_valid(terms@, 0) || total(terms@, 0) >= value(pool_digits@, 0),
        result.is_some() ==> valid(result.unwrap()@)
            && total(terms@, 0) + value(result.unwrap()@, 0) == value(pool_digits@, 0),
{
    if !check_pool(pool_digits) { return None; }
    let mut balance = *pool_digits;
    let mut i: usize = 0;
    while i < terms.len()
        invariant
            i <= terms.len(), valid(balance@),
            all_valid(terms@, 0) == all_valid(terms@, i as int),
            total(terms@, 0) + value(balance@, 0) == value(pool_digits@, 0) + total(terms@, i as int),
        decreases terms.len() - i,
    {
        match debit(&balance, &terms[i]) {
            Some(rest) => balance = rest,
            None => return None,
        }
        i += 1;
    }
    Some(balance)
}

} // verus!
