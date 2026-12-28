//! Rust proof boundary for table instructions and exact coefficient arithmetic.
//! None requests arbitrary-precision replay. It is never a semantic verdict.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

// Largest shift a table instruction may carry. Admissibility comes from the
// shared geometry; this is the arithmetic premise.
pub const ARITH_SHIFT_BOUND: u64 = 32768;

pub open spec fn well_formed(op: Seq<u32>, k: int) -> bool {
    &&& op.len() >= 2
    &&& op[1] < k
    &&& if op[0] == 0 || op[0] == 1 {
        op.len() == 3 && op[2] <= ARITH_SHIFT_BOUND
    } else if op[0] == 2 || op[0] == 4 {
        op.len() == 2
    } else {
        op[0] == 3 && op.len() == 5 && op[2] < k && op[1] != op[2]
            && op[3] <= 1 && op[4] <= ARITH_SHIFT_BOUND
    }
}

pub fn valid_op(op: &[u32], k: u8) -> (ok: bool)
    ensures ok == well_formed(op@, k as int),
{
    if op.len() < 2 || op[1] >= k as u32 { return false; }
    match op[0] {
        0 | 1 => op.len() == 3 && op[2] as u64 <= ARITH_SHIFT_BOUND,
        2 | 4 => op.len() == 2,
        3 => op.len() == 5 && op[1] != op[2] && op[2] < k as u32
             && op[3] <= 1 && op[4] as u64 <= ARITH_SHIFT_BOUND,
        _ => false,
    }
}

pub fn checkpoints(k: u8, triple: bool) -> (count: usize)
    ensures k >= 2 ==> count == (if triple { 3 * k - 2 } else { 2 * k - 1 }),
            k < 2 ==> count == 0,
{
    if k < 2 { return 0; }
    if triple { 3 * k as usize - 2 } else { 2 * k as usize - 1 }
}

pub open spec fn scaled(x: int, n: nat) -> int
    decreases n,
{
    if n == 0 { x } else { 2 * scaled(x, (n-1) as nat) }
}

fn narrow(value: i128) -> (out: Option<i64>)
    ensures out.is_some() <==> i64::MIN <= value <= i64::MAX,
            out.is_some() ==> out.unwrap() == value,
{
    if value < i64::MIN as i128 || value > i64::MAX as i128 { None }
    else { Some(value as i64) }
}

pub fn add_scaled(dst: i64, src: i64, neg: bool, shift: u32) -> (out: Option<i64>)
    ensures out.is_some() ==> out.unwrap() == dst + scaled(if neg { -(src as int) } else { src as int }, shift as nat),
{
    let mut term: i128 = if neg { -(src as i128) } else { src as i128 };
    if term > i64::MAX as i128 { return None; }
    let mut i: u32 = 0;
    while i < shift
        invariant
            i <= shift, i64::MIN <= term <= i64::MAX,
            term == scaled(if neg { -(src as int) } else { src as int }, i as nat),
        decreases shift - i,
    {
        term *= 2;
        if term < i64::MIN as i128 || term > i64::MAX as i128 { return None; }
        i += 1;
    }
    narrow(dst as i128 + term)
}

pub fn exact_right(value: i64, shift: u32) -> (out: Option<i64>)
    ensures out.is_some() ==> scaled(out.unwrap() as int, shift as nat) == value,
    decreases shift,
{
    if shift == 0 { return Some(value); }
    if shift > 63 { return None; }
    if value % 2 != 0 { return None; }
    let half = value / 2;
    assert(2 * half == value);
    exact_right(half, shift-1)
}

pub fn multiply(a: i64, b: i64) -> (out: Option<i64>)
    ensures out.is_some() ==> out.unwrap() == a*b,
{
    assert(i128::MIN <= a*b <= i128::MAX) by(nonlinear_arith)
        requires i64::MIN <= a <= i64::MAX, i64::MIN <= b <= i64::MAX;
    narrow((a as i128)*(b as i128))
}

pub fn plan_step(width: u32, k: u8, child: u32, tree: bool) -> (action: u8)
    ensures
        (action == 0) <==> tree && child >= width,
        (action == 1) <==> child < width && (tree || k <= width),
        (action == 2) <==> !tree && (child >= width || k > width),
{
    if child >= width {
        if tree { 0 } else { 2 }
    } else if !tree && k as u32 > width { 2 } else { 1 }
}

}
