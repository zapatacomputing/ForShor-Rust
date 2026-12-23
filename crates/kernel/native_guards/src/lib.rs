//! Arithmetic contracts for native IQFT layers, dyadic workspace and error shares.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub open spec fn valid_layer(m: u32, d: u32) -> bool {
    2 <= d <= m <= 1048576
}

// A layer of controlled P(-1/2^d) gates has one gate per eligible target.
pub fn iqft_layer(m: u32, d: u32) -> (out: Option<(u32, u32)>)
    ensures
        out.is_some() <==> valid_layer(m, d),
        out.is_some() ==> out.unwrap().0 == m + 1 - d && out.unwrap().1 == d + 1,
{
    if m > 1048576 || d < 2 || d > m { return None; }
    Some((m + 1 - d, d + 1))
}

pub fn qft_control(target: u32, d: u32, m: u32) -> (out: Option<u32>)
    ensures
        out.is_some() <==> valid_layer(m, d) && target < m + 1 - d,
        out.is_some() <==> valid_layer(m, d) && target + d - 1 < m,
        out.is_some() ==> target < out.unwrap() < m && out.unwrap() == target + d - 1,
{
    match iqft_layer(m, d) {
        Some((count, _)) if target < count => Some(target + d - 1),
        _ => None,
    }
}

pub open spec fn layer_sum(m: int, d: int) -> int
    decreases m + 1 - d,
{
    if d > m { 0 } else { m + 1 - d + layer_sum(m, d + 1) }
}

proof fn double_sum(m: int, d: int)
    requires d <= m + 1,
    ensures 2 * layer_sum(m, d) == (m + 1 - d) * (m + 2 - d),
    decreases m + 1 - d,
{
    if d <= m {
        double_sum(m, d + 1);
        assert(2 * (m + 1 - d) + (m - d) * (m + 1 - d)
            == (m + 1 - d) * (m + 2 - d)) by (nonlinear_arith);
    }
}

pub fn iqft_pairs(m: u32) -> (out: Option<u64>)
    ensures
        out.is_some() <==> 1 <= m <= 1048576,
        out.is_some() ==> out.unwrap() == layer_sum(m as int, 2),
        out.is_some() ==> out.unwrap() == (m * (m - 1)) / 2,
{
    if m == 0 || m > 1048576 { return None; }
    proof {
        double_sum(m as int, 2);
        assert(m * (m - 1) == (m - 1) * m) by (nonlinear_arith);
        assert(m * (m - 1) <= u64::MAX) by (nonlinear_arith)
            requires 1 <= m <= 1048576;
    }
    let width = m as u64;
    Some(width * (width - 1) / 2)
}

pub open spec fn two_pow(h: int) -> int
    decreases h,
{
    if h <= 0 { 1 } else { 2 * two_pow(h - 1) }
}

pub open spec fn square(x: int) -> int { x * x }

// Characterize the ceiling directly: equality is allowed only at the upper end.
pub open spec fn ceil_exponent(h: int, k: int) -> bool {
    k > 0 && two_pow(k - 1) < square(two_pow(h) + 4) <= two_pow(k)
}

proof fn large_exponent(h: int)
    requires h >= 4,
    ensures
        two_pow(h) >= 16,
        square(two_pow(h)) == two_pow(2 * h),
        ceil_exponent(h, 2 * h + 1),
    decreases h,
{
    if h == 4 {
        assert(two_pow(4) == 16 && two_pow(8) == 256 && two_pow(9) == 512) by (compute);
    } else {
        large_exponent(h - 1);
        let y = two_pow(h - 1);
        assert(two_pow(2 * h) == 4 * two_pow(2 * (h - 1))) by {
            reveal_with_fuel(two_pow, 3);
        }
        assert(square(2 * y) == 4 * square(y)) by (nonlinear_arith);
    }
    let x = two_pow(h);
    assert(square(x) < square(x + 4) <= 2 * square(x)) by (nonlinear_arith)
        requires x >= 16;
}

pub fn dyadic_work(n: u32, h: u32) -> (out: Option<u32>)
    ensures
        out.is_some() <==> 2 <= n <= 1048576 && 2 <= h <= 512,
        out.is_some() ==> ceil_exponent(h as int, out.unwrap() + 2 - n),
        out.is_some() ==> out.unwrap() == n + 2 * h - (if h <= 3 { 0int } else { 1int }),
{
    if n < 2 || n > 1048576 || h < 2 || h > 512 { return None; }
    if h <= 3 {
        proof {
            assert(ceil_exponent(2, 6) && ceil_exponent(3, 8)) by (compute);
        }
        Some(n + 2 * h)
    } else {
        proof { large_exponent(h as int); }
        Some(n + 2 * h - 1)
    }
}

pub fn error_fits(used: u64, next: u64, cap: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> used + next <= cap,
        out.is_some() ==> out.unwrap() == used + next && used + next <= u64::MAX,
{
    if used > cap || next > cap - used { return None; }
    Some(used + next)
}

// Each operand has its own reserve. The unsigned-to-signed extension costs
// exactly one wire even where padding and the recursive need are both zero.
pub fn owner_fits(cap: u64, pad: u64, need: u64) -> (ok: bool)
    ensures ok <==> pad + need + 1 <= cap,
{
    pad < cap && need < cap - pad
}

// An edit changes the capacity only if its demand escapes the maximum
// supplied by other active sites, or it removes the previous unique maximum.
pub fn replace_capacity(elsewhere: u64, old: u64, new: u64) -> (out: (u64,u64))
    ensures
        out.0 == if elsewhere >= old { elsewhere } else { old },
        out.1 == if elsewhere >= new { elsewhere } else { new },
        out.0 != out.1 <==> old != new && (old > elsewhere || new > elsewhere),
{
    (if old > elsewhere { old } else { elsewhere },
     if new > elsewhere { new } else { elsewhere })
}

// Keys 1,2,4,5 identify distinct consumer interfaces. An implementation
// cannot stand in for an inverse or a coherent control by price equality.
pub fn phase_site(step: u8, controlled: bool, adjoint: bool) -> (ok: bool)
    ensures ok <==> (step == 1 && controlled && !adjoint)
             || (step == 2 && !controlled && !adjoint)
             || (step == 4 && !controlled)
             || (step == 5 && controlled && adjoint),
{
    match step {
        1 => controlled && !adjoint,
        2 => !controlled && !adjoint,
        4 => !controlled,
        5 => controlled && adjoint,
        _ => false,
    }
}

} // verus!

verus! {

// z varies fastest. Reversing the adjoint traversal undoes a prior reversal.
pub fn pair_at(x: u32, z: u32, ordinal: u32, reverse: bool, adjoint: bool)
    -> (out: Option<(u32, u32)>)
    ensures
        out.is_some() <==> 1 <= x <= 32 && 1 <= z <= 32 && ordinal < x * z,
        out.is_some() ==> out.unwrap().0 < x && out.unwrap().1 < z,
        out.is_some() ==> out.unwrap().0 * z + out.unwrap().1 ==
            (if reverse == adjoint { ordinal as int } else { x * z - 1 - ordinal }),
{
    if x == 0 || x > 32 || z == 0 || z > 32 { return None; }
    assert(1 <= x * z <= 1024) by (nonlinear_arith)
        requires 1 <= x <= 32, 1 <= z <= 32;
    let count = x * z;
    if ordinal >= count { return None; }
    let flat = if reverse != adjoint { count - 1 - ordinal } else { ordinal };
    let row = flat / z;
    let col = flat % z;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(flat as int, z as int);
        assert(row < x) by (nonlinear_arith)
            requires row * z + col < x * z, z > 0, col >= 0;
    }
    Some((row, col))
}

pub fn primitive_at(controlled: bool, adjoint: bool, ordinal: u32) -> (out: Option<u32>)
    ensures
        out.is_some() <==> ordinal < (if controlled { 9int } else { 5int }),
        out.is_some() ==> out.unwrap() < (if controlled { 9int } else { 5int }),
        out.is_some() && !adjoint ==> out.unwrap() == ordinal,
        out.is_some() && adjoint ==> out.unwrap() + ordinal == (if controlled { 8int } else { 4int }),
{
    let count: u32 = if controlled { 9 } else { 5 };
    if ordinal >= count { return None; }
    Some(if adjoint { count - 1 - ordinal } else { ordinal })
}

pub fn phase_observed(step: u8, controlled: bool, adjoint: bool, second: bool) -> (ok: bool)
    ensures ok <==> (step == 1 && controlled && !adjoint && !second)
             || (step == 2 && !controlled && !adjoint && !second)
             || (step == 4 && !controlled && adjoint == second)
             || (step == 5 && controlled && adjoint && !second),
{
    phase_site(step, controlled, adjoint) && (if step == 4 { adjoint == second } else { !second })
}

proof fn weight_shift(k: u32)
    requires k <= 31,
    ensures (1u64 << k) == two_pow(k as int), 1 <= (1u64 << k) <= 2147483648,
    decreases k,
{
    assert(1 <= (1u64 << k) <= 2147483648) by (bit_vector) requires k <= 31;
    if k == 0 {
        assert(1u64 << 0 == 1) by (bit_vector);
    } else {
        weight_shift((k - 1) as u32);
        assert((1u64 << k) == 2 * (1u64 << ((k - 1) as u32))) by (bit_vector)
            requires 1 <= k <= 31;
    }
}

pub fn signed_weight(width: u32, i: u32) -> (out: Option<i64>)
    ensures
        out.is_some() <==> 1 <= width <= 32 && i < width,
        out.is_some() ==> out.unwrap() ==
            (if i + 1 == width { -two_pow(i as int) } else { two_pow(i as int) }),
{
    if width == 0 || width > 32 || i >= width { return None; }
    proof { weight_shift(i); }
    let weight = (1u64 << i) as i64;
    Some(if i + 1 == width { -weight } else { weight })
}

} // verus!

verus! {

// A zero unit costs nothing for any multiplicity, including u64::MAX.
pub fn charge_occurrences(total: u64, unit: u64, copies: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> total + unit * copies <= u64::MAX,
        out.is_some() ==> out.unwrap() == total + unit * copies,
        unit == 0 ==> out == Some(total),
{
    match unit.checked_mul(copies) {
        Some(charge) => error_fits(total, charge, u64::MAX),
        None => None,
    }
}

// Ordinary gates are charged by call; shared and reset states by preparation.
pub fn rotation_uses(kind: u8, calls: u64, preparations: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (kind == 0 && preparations == 0)
            || (kind == 1 && calls > 0 && preparations == 1)
            || (kind == 2 && calls == preparations),
        out.is_some() ==> out.unwrap() == (if kind == 1 { 1u64 } else { calls }),
{
    match kind {
        0 if preparations == 0 => Some(calls),
        1 if calls > 0 && preparations == 1 => Some(1),
        2 if calls == preparations => Some(calls),
        _ => None,
    }
}

// Phase in pi units. Keep the input denominator, even at residue zero.
pub fn phase_key(num: i128, den: u64) -> (out: Option<(u64, u64)>)
    ensures
        out.is_some() <==> 1 <= den <= (1u64 << 42) && -(1i128 << 100) <= num <= (1i128 << 100),
        out.is_some() ==> out.unwrap().1 == den && out.unwrap().0 < 2 * den,
        out.is_some() ==> out.unwrap().0 == (num as int) % (2 * den),
        out.is_some() ==> num == (2 * den) * ((num as int) / (2 * den)) + out.unwrap().0,
{
    assert(0 < (1i128 << 100) && (1u64 << 42) < u64::MAX / 2) by (bit_vector);
    let limit = 1i128 << 100;
    if den == 0 || den > (1u64 << 42) || num < -limit || num > limit {
        return None;
    }
    let period = (2 * den) as i128;
    let rem = num % period;
    let residue = if rem < 0 { rem + period } else { rem };
    proof {
        use vstd::arithmetic::div_mod::*;
        let n = num as int;
        let p = period as int;
        lemma_fundamental_div_mod(n, p);
        if n >= 0 {
            assert(rem == n % p);
        } else {
            // Rust truncates toward zero. For a nonzero negative remainder,
            // adding one period to it subtracts one from the quotient.
            assert(rem == -((-n) % p));
            lemma_fundamental_div_mod(-n, p);
            let truncated = -((-n) / p);
            let q = if rem < 0 { truncated - 1 } else { truncated };
            assert(n == q * p + residue) by (nonlinear_arith)
                requires -n == p * (-truncated) - rem,
                    (q == truncated - 1 && residue == rem + p)
                    || (q == truncated && residue == rem);
            lemma_fundamental_div_mod_converse_mod(n, p, q, residue as int);
        }
    }
    Some((residue as u64, den))
}

} // verus!
