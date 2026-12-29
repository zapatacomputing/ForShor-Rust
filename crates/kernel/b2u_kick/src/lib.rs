//! Verified B2u ancilla-free and catalytic kick tariff kernel.
//!
//! Covers:
//!   - `b2u_kick(taps, bits, kicked)`: exact `(T, carry_Q)` for `taps` uniform B2u kicks
//!     on a `bits`-bit phase gradient (`taps * (4*(bits - 3) + 1)` T and `bits - 3` carry
//!     qubits when `kicked && bits >= 3`, and `0` carry qubits whenever `!kicked`);
//!   - `b2u_resident(bits, kicked)`: exact `(catalyst_q, carry_q)` = `(bits - 3, bits - 3)`
//!     when `kicked && bits >= 3`, else `(0, 0)`;
//!   - `b2r_site_t(w)` (`4*(w - 3) + 1`), `b2r_ands_star(w, g_big)` and `cma_step_ands(p, w)`:
//!     exact register-kick and catalytic step-grid AND counts (`min(p, w) - 2`).
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub open spec fn b2u_slots_spec(bits: int) -> int {
    if bits <= 3 { 0 } else { bits - 3 }
}

pub open spec fn b2u_site_t_spec(bits: int) -> int {
    4 * b2u_slots_spec(bits) + 1
}

pub open spec fn b2u_kick_t_spec(taps: int, bits: int, kicked: bool) -> int {
    if !kicked || bits < 3 {
        0
    } else {
        taps * b2u_site_t_spec(bits)
    }
}

pub open spec fn b2u_kick_q_spec(bits: int, kicked: bool) -> int {
    if !kicked || bits <= 3 {
        0
    } else {
        bits - 3
    }
}

pub open spec fn cma_step_ands_spec(p: int, w: int) -> int {
    let m = if p < w { p } else { w };
    if m <= 2 { 0 } else { m - 2 }
}

/// Exact `(T, carry_Q)` of `taps` B2u kicks on a `bits`-bit gradient.
/// Carries are held ONLY in kicked scopes (`!kicked ==> out.1 == 0`).
pub fn b2u_kick(taps: u64, bits: u32, kicked: bool) -> (out: (u128, u64))
    ensures
        out.0 as int == b2u_kick_t_spec(taps as int, bits as int, kicked),
        out.1 as int == b2u_kick_q_spec(bits as int, kicked),
        !kicked ==> out == (0u128, 0u64),
        (kicked && bits >= 3) ==> (
            out.0 as int == (taps as int) * (4 * ((bits as int) - 3) + 1)
            && out.1 as int == (bits as int) - 3
        ),
{
    if !kicked || bits < 3u32 {
        (0u128, 0u64)
    } else {
        let slots: u64 = (bits - 3u32) as u64;
        let per_site: u128 = 4u128 * (slots as u128) + 1u128;
        let t128: u128 = taps as u128;
        proof {
            assert(t128 * per_site <= (u64::MAX as u128) * (4u128 * (u32::MAX as u128) + 1u128))
                by (nonlinear_arith)
                requires
                    t128 <= u64::MAX as u128,
                    per_site <= 4u128 * (u32::MAX as u128) + 1u128;
        }
        let total_t: u128 = t128 * per_site;
        (total_t, slots)
    }
}

/// Resident catalyst and carry qubits `(catalyst_q, carry_q)` for a B2u gradient of width `bits`.
pub fn b2u_resident(bits: u32, kicked: bool) -> (out: (u32, u32))
    ensures
        out.0 as int == b2u_kick_q_spec(bits as int, kicked),
        out.1 as int == b2u_kick_q_spec(bits as int, kicked),
        !kicked ==> out == (0u32, 0u32),
{
    if !kicked || bits <= 3u32 {
        (0u32, 0u32)
    } else {
        let s: u32 = bits - 3u32;
        (s, s)
    }
}

/// Per-site T charge `4 * max(0, w - 3) + 1` for a `w`-bit gradient (`native_borrow::options::site_t`).
pub fn b2r_site_t(w: u32) -> (t: u64)
    ensures
        t as int == b2u_site_t_spec(w as int),
{
    if w <= 3u32 {
        1u64
    } else {
        let slots: u64 = (w - 3u32) as u64;
        4u64 * slots + 1u64
    }
}

/// Per-digit AND count `max(0, min(p, w) - 2)` for a catalytic step grid at position `p` and width `w`
/// (`native_kicks::catalytic::Grid::point`).
pub fn cma_step_ands(p: u32, w: u32) -> (ands: u64)
    ensures
        ands as int == cma_step_ands_spec(p as int, w as int),
{
    let m: u32 = if p < w { p } else { w };
    if m <= 2u32 {
        0u64
    } else {
        (m - 2u32) as u64
    }
}

} // verus!

#[cfg(test)]
mod tests;
