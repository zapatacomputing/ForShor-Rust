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
// A width outside 1..=2048 has no leaf: the caller must refuse (never price 0).
pub fn leaf(width: u32, triple: bool) -> (terms: Option<(u64, u64, u64)>)
    ensures
        terms.is_none() <==> (width == 0 || width > 2048),
        terms.is_some() ==> ({
            let terms = terms.unwrap();
            let w = width as int;
            &&& terms.0 == 2*(product(w,w) + if triple { product(2*w,w) } else { 0int })
            &&& terms.1 == 2*(2*fold(w) + if triple { fold(w)+fold(2*w) } else { 0int })
            &&& terms.2 == if triple { 3*w-2 } else { 2*w }
        }),
{
    if width == 0 || width > 2048 { return None; }
    let w = width as u64;
    assert(w*w <= 4194304) by(nonlinear_arith) requires 1 <= w <= 2048;
    assert(w*w >= w) by(nonlinear_arith) requires 1 <= w <= 2048;
    let square = w*w;
    assert(2*w*w == 2*square) by(nonlinear_arith) requires square == w*w;
    if triple {
        assert(2*(2*w)*w == 4*square) by(nonlinear_arith) requires square == w*w;
        Some((12*square-6*w,20*w-8,3*w-2))
    } else {
        Some((4*square-2*w,8*w-4,2*w))
    }
}

pub open spec fn clipped(x: int) -> int { if x < 0 { 0 } else { x } }

// One negation x -> -x mod 2^w, as ONE circuit.
// scratch: complement, then a Cuccaro add of a clean constant-one register:
//   2w-3 Toffoli, w+1 clean qubits.
// oneQubit: complement, then Gidney's 2015 increment on one borrowed bit
//   (Barenco MCX ladders and Cuccaro subtractions on the register's own bits).
//   Its generated gate list has 12w-28 (even) / 10w-18 (odd) Toffoli from
//   w = 7 and 0, 0, 1, 9, 11, 23 at w = 1..6; it touches the extra qubit only
//   from w = 4.
pub open spec fn onequbit_units(w: int) -> int {
    if w <= 2 { 0 } else if w == 3 { 1 } else if w == 4 { 9 } else if w == 5 { 11 }
    else if w == 6 { 23 } else if w % 2 == 0 { 12*w - 28 } else { 10*w - 18 }
}

pub open spec fn negation_units(w: int, scratch: bool) -> int {
    if scratch { clipped(2*w - 3) } else { onequbit_units(w) }
}

pub open spec fn negation_qubits(w: int, scratch: bool) -> int {
    if scratch { w + 1 } else if w >= 4 { 1 } else { 0 }
}

pub fn negation(width: u32, scratch: bool) -> (toffoli: u64)
    ensures toffoli == negation_units(width as int, scratch),
{
    let w = width as u64;
    if scratch { (2*w).saturating_sub(3) }
    else if w <= 2 { 0 } else if w == 3 { 1 } else if w == 4 { 9 } else if w == 5 { 11 }
    else if w == 6 { 23 }
    else if width % 2 == 0 { 12*w - 28 }
    else { 10*w - 18 }
}

pub fn negation_ancilla(width: u32, scratch: bool) -> (q: u64)
    ensures q == negation_qubits(width as int, scratch),
{
    if scratch { width as u64 + 1 } else if width >= 4 { 1 } else { 0 }
}

pub fn adder(width: u32, shift: u32, sliced: bool) -> (ands: u64)
    ensures ands == clipped(width - (if sliced { shift as int } else { 0int }) - 1),
{
    let effective = if sliced { width.saturating_sub(shift) } else { width };
    effective.saturating_sub(1) as u64
}

// One in-place addition dst += (src << shift) mod 2^width, as ONE circuit.
// Cuccaro et al. 2004 (mod 2^e): 2e-3 Toffoli, 1 clean ancilla.
// Gidney 2018: e-1 temporary ANDs (measured uncompute), e-1 clean ancillas
// live for the whole add. e = width - shift when sliced, else width.
pub open spec fn effective(width: int, shift: int, sliced: bool) -> int {
    clipped(width - if sliced { shift } else { 0int })
}

pub open spec fn add_units(e: int, gidney: bool) -> int {
    if e < 2 { 0 } else if gidney { e - 1 } else { 2*e - 3 }
}

pub open spec fn add_ancilla(e: int, gidney: bool) -> int {
    if e < 2 { 0 } else if gidney { e - 1 } else { 1 }
}

pub fn add_circuit(width: u32, shift: u32, sliced: bool, gidney: bool) -> (r: (u64, u64))
    ensures
        r.0 == add_units(effective(width as int, shift as int, sliced), gidney),
        r.1 == add_ancilla(effective(width as int, shift as int, sliced), gidney),
{
    let e = (if sliced { width.saturating_sub(shift) } else { width }) as u64;
    if e < 2 { (0, 0) } else if gidney { (e - 1, e - 1) } else { (2*e - 3, 1) }
}

pub open spec fn max2(a: int, b: int) -> int { if a > b { a } else { b } }
pub open spec fn min2(a: int, b: int) -> int { if a < b { a } else { b } }

// Ancillas beyond the operand registers of the priced product leaf (unsigned
// schoolbook Product, rows along the shorter operand, Gidney row adds, two
// controlled sign folds, wx+wz rotations, inverse): the wx+wz product
// register, the max(wx,wz) row register and max(wx,wz) carries.
pub open spec fn product_need(x: int, z: int) -> int { x + z + 2*max2(x, z) }

// The signed shell: product register wx+wz, a (wz+1)-bit row and wz carries,
// oriented along the cheaper operand.
pub open spec fn signed_need(x: int, z: int) -> int { min2(x + 3*z, z + 3*x) + 1 }

// PTP: p1 = x*y held while p2 = p1*z is formed.
pub open spec fn triple_need(x: int, y: int, z: int) -> int {
    (x + y) + product_need(x + y, z)
}

pub fn leaf_need(x: u32, z: u32, signed: bool) -> (q: u64)
    ensures q == if signed { signed_need(x as int, z as int) } else { product_need(x as int, z as int) },
{
    let (x, z) = (x as u64, z as u64);
    if signed {
        let a = x + 3*z;
        let b = z + 3*x;
        (if a < b { a } else { b }) + 1
    } else {
        x + z + 2*(if x > z { x } else { z })
    }
}

// The `signed_product` shell as ONE circuit, and the only place it is priced:
// rows AND(x_i, z) added into a sliding (z+1)-bit window with sign extension,
// the top (sign) row subtracted, one rotation per product bit, inverted.
// Measured gate by gate in oracle/sim/leaves.py (`signed_shell`): 4*x*z
// Toffoli-class units, x+z rotations, `signed_need` clean qubits while it runs.
// An ancilla-free (shave) walk that selects this leaf puts it where the plain
// walk taps the grid, so the walk charges these three numbers and nothing else.
// A width outside 1..=MAX_SHELL has no shell: the caller must refuse, never price 0.
pub open spec fn shell_units(x: int, z: int) -> int { 4*x*z }

pub const MAX_SHELL: u32 = 1048576;

pub fn signed_shell(x: u32, z: u32) -> (r: Option<(u64, u64, u64)>)
    ensures
        r.is_none() <==> (x == 0 || z == 0 || x > MAX_SHELL || z > MAX_SHELL),
        r.is_some() ==> ({
            let r = r.unwrap();
            &&& r.0 == shell_units(x as int, z as int)
            &&& r.1 == x + z
            &&& r.2 == signed_need(x as int, z as int)
        }),
{
    if x == 0 || z == 0 || x > MAX_SHELL || z > MAX_SHELL { return None; }
    let (a, b) = (x as u64, z as u64);
    assert(a*b <= 1099511627776) by(nonlinear_arith)
        requires 1 <= a <= 1048576, 1 <= b <= 1048576;
    let units = a*b;
    assert(4*units == 4*a*b) by(nonlinear_arith) requires units == a*b;
    Some((4*units, a + b, leaf_need(x, z, true)))
}

pub fn triple_leaf_need(x: u32, y: u32, z: u32) -> (q: u64)
    ensures q == triple_need(x as int, y as int, z as int),
{
    let (x, y, z) = (x as u64, y as u64, z as u64);
    let xy = x + y;
    xy + xy + z + 2*(if xy > z { xy } else { z })
}

}
