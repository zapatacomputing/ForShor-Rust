//! Per-occurrence integer prices for the reference model. No floating-point fits in the proof.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub open spec fn product(x: int, y: int) -> int {
    2*x*y - if x > y { x } else { y }
}

pub open spec fn fold(w: int) -> int {
    w + (w-1)
}

// Product and inverse followed by two or four controlled sign folds and
// their inverses. PTP's second product consumes the untruncated double width.
pub fn leaf(width: u32, triple: bool) -> (terms: (u64, u64, u64))
    ensures
        width == 0 || width > 2048 ==> terms == (0u64, 0u64, 0u64),
        1 <= width <= 2048 ==> ({
            let w = width as int;
            &&& terms.0 == 2*(product(w,w) + if triple { product(2*w,w) } else { 0int })
            &&& terms.1 == 2*(2*fold(w) + if triple { fold(w)+fold(2*w) } else { 0int })
            &&& terms.2 == if triple { 3*w-2 } else { 2*w }
        }),
{
    if width == 0 || width > 2048 { return (0,0,0); }
    let w = width as u64;
    assert(w*w <= 4194304) by(nonlinear_arith) requires 1 <= w <= 2048;
    assert(w*w >= w) by(nonlinear_arith) requires 1 <= w <= 2048;
    let square = w*w;
    assert(2*w*w == 2*square) by(nonlinear_arith) requires square == w*w;
    if triple {
        assert(2*(2*w)*w == 4*square) by(nonlinear_arith) requires square == w*w;
        (12*square-6*w,20*w-8,3*w-2)
    } else {
        (4*square-2*w,8*w-4,2*w)
    }
}

pub open spec fn clipped(x: int) -> int { if x < 0 { 0 } else { x } }

pub fn negation(width: u32, scratch: bool) -> (toffoli: u64)
    ensures toffoli == clipped(if scratch { 2*width - 3 }
        else if width % 2 == 0 { 12*width - 28 } else { 10*width - 18 }),
{
    let w = width as u64;
    if scratch { (2*w).saturating_sub(3) }
    else if width % 2 == 0 { (12*w).saturating_sub(28) }
    else { (10*w).saturating_sub(18) }
}

pub fn adder(width: u32, shift: u32, sliced: bool) -> (ands: u64)
    ensures ands == clipped(width - (if sliced { shift as int } else { 0int }) - 1),
{
    let effective = if sliced { width.saturating_sub(shift) } else { width };
    effective.saturating_sub(1) as u64
}

}
