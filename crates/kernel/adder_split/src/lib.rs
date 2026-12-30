//! Verified adder T/Q split and sliced shifted-adder tariff kernel.
//!
//! Covers:
//!   - `adder_split(width, sliced, delta)`: exact `(T, Q)` of one in-place adder of
//!     effective width `width` (`4 * (2*w - 3)` T, `1` clean ancilla for `w >= 2`),
//!     monotone in width and additive across calls under `Pool::HalfDelta | Pool::Delta`;
//!   - `adder_circuit(width, gidney)`: exact `(units, ancilla)` of one Cuccaro (`2*e - 3`, `1`)
//!     or Gidney (`e - 1`, `e - 1`) in-place addition;
//!   - `sliced_tariff(width, negative, gidney)`: exact `(T, clifford, cnot)` of a shifted
//!     adder slice (`native_sliced::tariff`), and `sliced_saving` (`old - new`) per shift.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pool {
    HalfDelta,
    Delta,
}

pub open spec fn clipped(x: int) -> int {
    if x < 0 { 0 } else { x }
}

pub open spec fn effective_width(width: int, shift: int, sliced: bool) -> int {
    clipped(width - if sliced { shift } else { 0int })
}

pub open spec fn add_units_spec(e: int, gidney: bool) -> int {
    if e < 2 { 0 } else if gidney { e - 1 } else { 2 * e - 3 }
}

pub open spec fn add_ancilla_spec(e: int, gidney: bool) -> int {
    if e < 2 { 0 } else if gidney { e - 1 } else { 1 }
}

pub open spec fn adder_split_t_spec(w: int) -> int {
    4 * add_units_spec(w, false)
}

pub open spec fn adder_split_q_spec(w: int) -> int {
    add_ancilla_spec(w, false)
}

pub open spec fn sliced_t_spec(w: int, gidney: bool) -> int {
    4 * add_units_spec(w, gidney)
}

pub open spec fn sliced_clifford_spec(w: int, negative: bool) -> int {
    if w <= 0 {
        0
    } else if w == 1 {
        1
    } else if negative {
        10 * w - 10
    } else {
        7 * w - 10
    }
}

pub open spec fn sliced_cnot_spec(w: int) -> int {
    if w <= 0 {
        0
    } else if w == 1 {
        1
    } else {
        12 * w - 15
    }
}

/// Exact `(T, Q)` of one primitive or sliced adder of effective width `width` at `delta`.
/// `T = 4 * (2 * width - 3)` for `width >= 2` (`0` for `width < 2`), `Q = 1` (`0` for `width < 2`).
pub fn adder_split(width: u32, sliced: bool, delta: Pool) -> (out: (u128, u64))
    ensures
        out.0 as int == adder_split_t_spec(width as int),
        out.1 as int == adder_split_q_spec(width as int),
        width < 2 ==> out == (0u128, 0u64),
        width >= 2 ==> out.0 as int == 8 * (width as int) - 12 && out.1 == 1u64,
{
    let _ = sliced;
    let _ = delta;
    if width < 2u32 {
        (0u128, 0u64)
    } else {
        let w: u128 = width as u128;
        let units: u128 = 2u128 * w - 3u128;
        let t: u128 = 4u128 * units;
        (t, 1u64)
    }
}

/// Sum the `(T, Q)` of two sequential adder calls of widths `w1` and `w2`:
/// `T` is additive and peak ancilla `Q` is the maximum (`max(q1, q2)`).
pub fn adder_split_pair(w1: u32, w2: u32, sliced: bool, delta: Pool) -> (out: (u128, u64))
    ensures
        out.0 as int == adder_split_t_spec(w1 as int) + adder_split_t_spec(w2 as int),
        out.1 as int == if adder_split_q_spec(w1 as int) >= adder_split_q_spec(w2 as int) {
            adder_split_q_spec(w1 as int)
        } else {
            adder_split_q_spec(w2 as int)
        },
{
    let (t1, q1) = adder_split(w1, sliced, delta);
    let (t2, q2) = adder_split(w2, sliced, delta);
    let q = if q1 >= q2 { q1 } else { q2 };
    (t1 + t2, q)
}

/// Proof lemma: `adder_split` T and Q are monotone in `width`, and strictly increasing in T for `w >= 1`.
pub proof fn lemma_adder_split_monotone(w1: u32, w2: u32)
    requires
        w1 <= w2,
    ensures
        adder_split_t_spec(w1 as int) <= adder_split_t_spec(w2 as int),
        adder_split_q_spec(w1 as int) <= adder_split_q_spec(w2 as int),
        (w1 >= 1 && w1 < w2) ==> adder_split_t_spec(w1 as int) < adder_split_t_spec(w2 as int),
{
}

/// One in-place addition of effective width `e`: returns `(toffoli_or_and_units, clean_ancillas)`.
pub fn adder_circuit(e: u64, gidney: bool) -> (out: (u64, u64))
    requires
        e <= u32::MAX as u64,
    ensures
        out.0 as int == add_units_spec(e as int, gidney),
        out.1 as int == add_ancilla_spec(e as int, gidney),
{
    if e < 2u64 {
        (0u64, 0u64)
    } else if gidney {
        (e - 1u64, e - 1u64)
    } else {
        (2u64 * e - 3u64, 1u64)
    }
}

/// Full-path Qualtran Add/Subtract tariff `(T, clifford, cnot)` for a slice of `width` bits.
/// Matches `native_sliced::tariff` exactly.
pub fn sliced_tariff(width: u64, negative: bool, gidney: bool) -> (out: (u64, u64, u64))
    requires
        width <= u32::MAX as u64,
    ensures
        out.0 as int == sliced_t_spec(width as int, gidney),
        out.1 as int == sliced_clifford_spec(width as int, negative),
        out.2 as int == sliced_cnot_spec(width as int),
{
    if width == 0u64 {
        (0u64, 0u64, 0u64)
    } else if width == 1u64 {
        (0u64, 1u64, 1u64)
    } else {
        let units: u64 = if gidney { width - 1u64 } else { 2u64 * width - 3u64 };
        let t: u64 = 4u64 * units;
        let factor: u64 = if negative { 10u64 } else { 7u64 };
        let cliff: u64 = factor * width - 10u64;
        let cnot: u64 = 12u64 * width - 15u64;
        (t, cliff, cnot)
    }
}

/// Per-shift savings `(saved_t, saved_clifford, saved_cnot)` when a `width`-bit adder is
/// shifted by `shift` bits (surviving width `width.saturating_sub(shift)`).
pub fn sliced_saving(width: u64, shift: u64, negative: bool, gidney: bool) -> (out: (u64, u64, u64))
    requires
        width <= u32::MAX as u64,
    ensures
        ({
            let rem = effective_width(width as int, shift as int, true);
            &&& out.0 as int == sliced_t_spec(width as int, gidney) - sliced_t_spec(rem, gidney)
            &&& out.1 as int == sliced_clifford_spec(width as int, negative) - sliced_clifford_spec(rem, negative)
            &&& out.2 as int == sliced_cnot_spec(width as int) - sliced_cnot_spec(rem)
        }),
{
    let rem: u64 = if shift >= width { 0u64 } else { width - shift };
    let (old_t, old_cl, old_cn) = sliced_tariff(width, negative, gidney);
    let (new_t, new_cl, new_cn) = sliced_tariff(rem, negative, gidney);
    (old_t - new_t, old_cl - new_cl, old_cn - new_cn)
}

} // verus!

#[cfg(test)]
mod tests;
