//! Verified HRS signed-leaf and CMA phase-leaf tariff kernel.
//!
//! Covers:
//!   - `hrs_signed_leaf(width)`: exact `(T, Q)` of the `width x width` signed product leaf
//!     (`T = 16 * width * width` from `4 * width * width` Toffoli-class units at 4 T each;
//!     ancilla `Q = 4 * width + 1 >= 2 * width + 1` Lean 0-ancilla operands + workspace);
//!   - `hrs_signed_leaf_rect(x, z)`: exact `(base_t, ancilla_q, saving_t)` for rectangular
//!     `x x z` signed leaves (`base_t = 16 * x * z`, `ancilla_q = min(x + 3*z, z + 3*x) + 1`,
//!     `saving_t = 16*(x + z) - 8*max(x, z) - 16`);
//!   - `cma_rows(w, g)` and `cma_leaf_qubits(lx, lz, width, controlled)`: exact CMA leaf
//!     AND-row count and peak workspace (`native_hrs::leaf`).
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub open spec fn max2(a: int, b: int) -> int {
    if a > b { a } else { b }
}

pub open spec fn min2(a: int, b: int) -> int {
    if a < b { a } else { b }
}

pub open spec fn signed_need_spec(x: int, z: int) -> int {
    min2(x + 3 * z, z + 3 * x) + 1
}

pub open spec fn hrs_signed_leaf_t_spec(w: int) -> int {
    if w <= 0 { 0 } else { 16 * w * w }
}

pub open spec fn hrs_signed_leaf_q_spec(w: int) -> int {
    if w <= 0 { 0 } else { 4 * w + 1 }
}

pub open spec fn signed_saving_spec(x: int, z: int) -> int {
    if x <= 0 || z <= 0 {
        0
    } else {
        let s = 16 * (x + z) - 8 * max2(x, z) - 16;
        if s < 0 { 0 } else { s }
    }
}

pub open spec fn cma_rows_spec(w: int, g: int) -> int {
    if w < 4 || g < 0 {
        0
    } else {
        let tail = w - 4 + (g % 2);
        let len = (tail + 1) / 2;
        (g / 2 + 1) * (w - 2) + len * (tail + 1 - len)
    }
}

pub open spec fn cma_leaf_qubits_spec(lx: int, lz: int, width: int, controlled: bool) -> int {
    let n = lx + lz;
    let q = if controlled { n } else { 0 };
    let w_sub = if width >= 2 { width - 2 } else { 0 };
    n + max2(2 * lz + 1, q + w_sub)
}

/// Exact `(T, Q)` of a `width x width` signed product leaf:
/// `T = 16 * width^2` (`4 * width^2` Toffolis at 4 T each), `Q = 4 * width + 1`
/// (`Q >= 2 * width + 1`, the Lean 0-ancilla operand + flag register count plus workspace).
pub fn hrs_signed_leaf(width: u32) -> (out: (u128, u64))
    ensures
        out.0 as int == hrs_signed_leaf_t_spec(width as int),
        out.1 as int == hrs_signed_leaf_q_spec(width as int),
        width > 0 ==> out.1 as int >= 2 * (width as int) + 1,
{
    if width == 0u32 {
        (0u128, 0u64)
    } else {
        let w128: u128 = width as u128;
        let w64: u64 = width as u64;
        proof {
            assert(16u128 * (w128 * w128) <= 16u128 * (u32::MAX as u128) * (u32::MAX as u128))
                by (nonlinear_arith)
                requires
                    w128 <= u32::MAX as u128;
        }
        let sq: u128 = w128 * w128;
        let t: u128 = 16u128 * sq;
        proof {
            assert((t as int) == 16 * (width as int) * (width as int))
                by (nonlinear_arith)
                requires
                    sq == w128 * w128,
                    t == 16u128 * sq,
                    w128 == width as u128;
        }
        let q: u64 = 4u64 * w64 + 1u64;
        (t, q)
    }
}

/// Rectangular `x x z` signed-product leaf `(base_t, ancilla_q, saving_t)`.
pub fn hrs_signed_leaf_rect(x: u32, z: u32) -> (out: (u64, u64, u64))
    requires
        x <= 1_000_000u32,
        z <= 1_000_000u32,
    ensures
        (x == 0 || z == 0) ==> out == (0u64, 0u64, 0u64),
        (x > 0 && z > 0) ==> (
            out.0 as int == 16 * (x as int) * (z as int)
            && out.1 as int == signed_need_spec(x as int, z as int)
            && out.2 as int == signed_saving_spec(x as int, z as int)
            && out.1 as int >= (x as int) + (z as int) + 1
        ),
{
    if x == 0u32 || z == 0u32 {
        (0u64, 0u64, 0u64)
    } else {
        let x64: u64 = x as u64;
        let z64: u64 = z as u64;
        proof {
            assert(16u64 * (x64 * z64) <= 16_000_000_000_000u64)
                by (nonlinear_arith)
                requires
                    x64 <= 1_000_000u64,
                    z64 <= 1_000_000u64;
        }
        let prod: u64 = x64 * z64;
        let base_t: u64 = 16u64 * prod;
        proof {
            assert((base_t as int) == 16 * (x as int) * (z as int))
                by (nonlinear_arith)
                requires
                    prod == x64 * z64,
                    base_t == 16u64 * prod,
                    x64 == x as u64,
                    z64 == z as u64;
        }
        let a: u64 = x64 + 3u64 * z64;
        let b: u64 = z64 + 3u64 * x64;
        let min_ab: u64 = if a < b { a } else { b };
        let anc_q: u64 = min_ab + 1u64;
        let mx: u64 = if x64 > z64 { x64 } else { z64 };
        let gross: u64 = 16u64 * (x64 + z64);
        let ded: u64 = 8u64 * mx + 16u64;
        let saving_t: u64 = if gross > ded { gross - ded } else { 0u64 };
        (base_t, anc_q, saving_t)
    }
}

/// CMA leaf AND-row count (`native_hrs::leaf::cma_rows`).
pub fn cma_rows(w: u32, g: u32) -> (rows: u64)
    requires
        w <= 65_536u32,
        g <= 65_536u32,
    ensures
        rows as int == cma_rows_spec(w as int, g as int),
{
    if w < 4u32 {
        0u64
    } else {
        let w64: u64 = w as u64;
        let g64: u64 = g as u64;
        let rem: u64 = g64 % 2u64;
        let tail: u64 = w64 - 4u64 + rem;
        let len: u64 = (tail + 1u64) / 2u64;
        let g_half_plus_1: u64 = g64 / 2u64 + 1u64;
        let w_minus_2: u64 = w64 - 2u64;
        let tail_rem: u64 = tail + 1u64 - len;
        proof {
            assert(g_half_plus_1 * w_minus_2 <= 32_769u64 * 65_534u64
                && len * tail_rem <= 32_768u64 * 32_768u64)
                by (nonlinear_arith)
                requires
                    g_half_plus_1 <= 32_769u64,
                    w_minus_2 <= 65_534u64,
                    len <= 32_768u64,
                    tail_rem <= 32_768u64;
        }
        let term1: u64 = g_half_plus_1 * w_minus_2;
        let term2: u64 = len * tail_rem;
        term1 + term2
    }
}

/// CMA leaf peak qubits (`native_hrs::leaf::settle_cma`).
pub fn cma_leaf_qubits(lx: u32, lz: u32, width: u32, controlled: bool) -> (q: u64)
    requires
        lx <= 1_000_000u32,
        lz <= 1_000_000u32,
        width <= 1_000_000u32,
    ensures
        q as int == cma_leaf_qubits_spec(lx as int, lz as int, width as int, controlled),
{
    let x64: u64 = lx as u64;
    let z64: u64 = lz as u64;
    let w64: u64 = width as u64;
    let n: u64 = x64 + z64;
    let ctrl_q: u64 = if controlled { n } else { 0u64 };
    let w_sub: u64 = if w64 >= 2u64 { w64 - 2u64 } else { 0u64 };
    let lhs: u64 = 2u64 * z64 + 1u64;
    let rhs: u64 = ctrl_q + w_sub;
    let mx: u64 = if lhs > rhs { lhs } else { rhs };
    n + mx
}

} // verus!

#[cfg(test)]
mod tests;
