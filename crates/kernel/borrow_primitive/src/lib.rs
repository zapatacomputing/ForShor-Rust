//! Local ancilla-free internal-borrow primitives before currency conversion.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

// A fitting node conserves operand width and strictly decreases the width
// of every possible child, even before the optional borrowed bit is removed.
pub fn split(width: u32, k: u32) -> (r: (u32, u32))
    ensures
        k < 2 || k > width ==> r == (0u32, 0u32),
        2 <= k <= width ==> ({
            &&& r.0 == width / k
            &&& (k - 1)*r.0 + r.1 == width
            &&& 1 <= r.0 <= r.1 < width
        }),
{
    if k < 2 || k > width { return (0, 0); }
    let low = width / k;
    assert(1 <= low && k*low <= width) by(nonlinear_arith)
        requires 2 <= k <= width, low == width / k;
    assert(1 <= (k-1)*low <= width - low) by(nonlinear_arith)
        requires k >= 2, low >= 1, k*low <= width;
    (low, width - (k - 1)*low)
}

// The residue loses precisely the bit used as the internal borrowed carry.
// A one-entry row is already a register and incurs no carry or sign change.
pub fn residue(width: u32, signed: bool, single: bool) -> (r: (u32, bool, u32))
    ensures
        r.0 + r.2 == width,
        r.2 == if single || width == 0 { 0int } else { 1int },
        r.1 == (single && signed),
{
    if single { (width, signed, 0) }
    else if width == 0 { (0, false, 0) }
    else { (width - 1, false, 1) }
}

pub open spec fn active(src: int, md: int, shift: int) -> int {
    if shift >= md { 0 } else if md - shift < src { md - shift } else { src }
}

// (active bits, masked high bits, Toffoli, CNOT) of one nonzero NAF digit.
// The static mask is a suffix: a fully consumed signed limb still contributes
// its sign bit. All other masks already contain it. Costs include the return.
pub fn term(src: u32, signed: bool, md: u32, shift: u32) -> (r: (u32, u32, u64, u64))
    ensures
        r.0 == active(src as int, md as int, shift as int),
        r.1 <= src,
        r.1 == if signed && r.0 == src && src != 0 { 1int } else { src - r.0 },
        r.0 == 0 ==> r.2 == 0 && r.3 == 0,
        r.0 > 0 ==> r.2 == 2*r.0 + 2*(r.0 - 1),
        r.0 > 0 ==> r.3 == 4*r.0 + (4*(r.0 - 1) + 2),
{
    let available = md.saturating_sub(shift);
    let a = if available < src { available } else { src };
    if a == 0 { return (0, src, 0, 0); }
    let mask = if a == src && signed { 1 } else { src - a };
    (a, mask, 4*(a as u64) - 2, 8*(a as u64) - 2)
}

// The adder pair of one nonzero NAF digit with `a` active bits, by the adder
// law. Departure: the in-place add of the a source bits into the destination
// window, carry-in = the borrowed destination bit, carry-out tapped mid-add.
// Return: the same add without its carry-out.
//   cuccaro (Cuccaro 2004 ripple; the carries live in the source, and each
//     dirty-target Toffoli holds 1 clean helper qubit): 2a + 2(a-1) Toffoli, 1
//     clean qubit live during the adder.
//   gidney (Gidney 2018, measured uncompute): carries c1..ca on clean qubits,
//     ca tapped, so a + (a-1) ANDs and a clean qubits live during the departure.
// Result: (Toffoli, AND, clean qubits live at the adder's peak).
pub open spec fn adder_units(a: int, gidney: bool) -> (int, int, int) {
    if a <= 0 { (0, 0, 0) }
    else if gidney { (0, 2*a - 1, a) }
    else { (4*a - 2, 0, 1) }
}

pub fn term_adders(a: u32, gidney: bool) -> (r: (u64, u64, u32))
    ensures
        (r.0 as int, r.1 as int, r.2 as int) == adder_units(a as int, gidney),
{
    if a == 0 { (0, 0, 0) }
    else if gidney { (0, 2*(a as u64) - 1, a) }
    else { (4*(a as u64) - 2, 0, 1) }
}

// One flush per nonempty group. The phase channel is CP or CCP at the caller.
pub fn taps(blocks: u32, partners: u32) -> (r: (u64, u64))
    ensures
        r.0 == blocks * partners,
        r.1 == if blocks == 0 || partners == 0 { 0int } else { blocks + partners },
{
    if blocks == 0 || partners == 0 { return (0, 0); }
    let b = blocks as u64;
    let p = partners as u64;
    assert(b*p <= u64::MAX) by(nonlinear_arith)
        requires b <= 4294967295, p <= 4294967295;
    (b*p, b+p)
}

// Equal-width equal-sign call_child: two unsigned corrections against the
// non-sign partner bits, or none for a signed call. A zero-width tap is empty.
pub fn compensation(width: u32, signed: bool) -> (r: (u64, u64))
    ensures
        signed || width <= 1 ==> r == (0u64, 0u64),
        !signed && width > 1 ==> r.0 == 2*(width - 1) && r.1 == 2*width,
{
    if signed || width <= 1 { return (0, 0); }
    let (phase, linear) = taps(1, width - 1);
    (2*phase, 2*linear)
}

// CNOT-conjugated equal-width PTP leaf: (CP, CNOT).
pub fn triple_grid(width: u32) -> (r: (u64, u64))
    ensures
        width <= 65536 ==> r.0 == width*width*width + 2*width*width && r.1 == 2*width*width,
        65536 < width ==> r == (0u64, 0u64),
{
    if width > 65536 { return (0, 0); }
    let w = width as u64;
    assert(w*w <= 4294967296) by(nonlinear_arith) requires w <= 65536;
    let sq = w*w;
    assert(sq*w <= 281474976710656) by(nonlinear_arith) requires sq <= 4294967296, w <= 65536;
    assert(2*sq == 2*w*w) by(nonlinear_arith) requires sq == w*w;
    (sq*w + 2*sq, 2*sq)
}

}
