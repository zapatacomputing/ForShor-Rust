//! Live Layer-1 Verus+Aeneas S5 fast-check bridge (`forshor-kernel-toomcook-fast`).
//!
//! Invokes all `9/9` `pub fn`s of `forshor-kernel-toomcook-fast`
//! (`29/29` Lean 4 theorems, `#![forbid(unsafe_code)]`, 100% float-free):
//!   - Witnessed integer matrix-inverse C2 certificate (`goodPointsByInv`):
//!     `mat_dot_row_checked`, `good_points_inv_entry_ok`, `good_points_by_inv_ok`
//!   - O(1) witnessed-exponent exact width & `RowSummary` dominance frontier (`PeakWitness`):
//!     `witnessed_exact_width_ok`, `row_summary_dominates_ok`, `row_summary_demand_checked`
//!   - Flat-row step verification & C4 return-to-identity (`ToomCookFast`):
//!     `flat_row_add_step_ok`, `flat_row_shift_r_step_ok`, `flat_identity_matrix_ok`

use num_bigint::BigInt;
use num_traits::ToPrimitive;

/// Build the flat row-major `dim x dim` Vandermonde / interpolation matrix `M` over `i128`
/// for `dim` evaluation points `(reciprocal, value)`.
/// - Integer point `(false, z)` -> `[1, z, z^2, ..., z^(dim - 1)]`.
/// - Reciprocal point `(true, z)` -> `[z^(dim - 1), ..., z, 1]` (with `(true, 0) = ∞ -> [0, ..., 0, 1]`).
/// Returns `None` if `dim == 0`, `points.len() != dim`, or any entry overflows `i128`.
pub fn build_vandermonde_flat(points: &[(bool, BigInt)], dim: usize) -> Option<Vec<i128>> {
    if dim == 0 || points.len() != dim {
        return None;
    }
    let total = dim.checked_mul(dim)?;
    let mut flat = Vec::with_capacity(total);
    let mut row_buf = vec![0i128; dim];
    for (reciprocal, val) in points {
        let z = val.to_i128()?;
        let mut pow: i128 = 1;
        for i in 0..dim {
            row_buf[i] = pow;
            if i + 1 < dim {
                pow = pow.checked_mul(z)?;
            }
        }
        if *reciprocal {
            row_buf.reverse();
        }
        flat.extend_from_slice(&row_buf);
    }
    Some(flat)
}

/// Certify `det(M) != 0` via the witnessed integer matrix-inverse C2 certificate
/// `M * inv_t^T = scale_d * I` (`scale_d != 0`) using `forshor-kernel-toomcook-fast`.
pub fn certify_points_by_inv(
    m_flat: &[i128],
    inv_t_flat: &[i128],
    dim: usize,
    scale_d: i128,
) -> bool {
    if !forshor_kernel_toomcook_fast::good_points_by_inv_ok(m_flat, inv_t_flat, dim, scale_d) {
        return false;
    }
    let m_row0 = &m_flat[0..dim];
    let inv_row0 = &inv_t_flat[0..dim];
    let (dot_ok, dot_val) = forshor_kernel_toomcook_fast::mat_dot_row_checked(m_row0, inv_row0);
    if !dot_ok || dot_val != scale_d {
        return false;
    }
    if !forshor_kernel_toomcook_fast::good_points_inv_entry_ok(m_row0, inv_row0, true, scale_d) {
        return false;
    }
    if dim >= 2 {
        let inv_row1 = &inv_t_flat[dim..(2 * dim)];
        if !forshor_kernel_toomcook_fast::good_points_inv_entry_ok(m_row0, inv_row1, false, scale_d)
        {
            return false;
        }
    }
    true
}

/// Compute and certify the exact signed bit-width `1 + ceil(log2(demand))` of a nonnegative-top
/// `RowSummary` `(pos_lo, neg_lo, top)` at lower-limb width `wx` and top-limb width `wz`
/// using `row_summary_demand_checked` and O(1) `witnessed_exact_width_ok`.
/// Returns `None` if the demand overflows `u128` or exceeds `2^127` (caller falls back to `BigUint`).
pub fn summary_exact_width(
    pos_lo: u64,
    neg_lo: u64,
    top: u64,
    wx: u64,
    wz: u64,
) -> Option<u32> {
    let (ok, demand) =
        forshor_kernel_toomcook_fast::row_summary_demand_checked(pos_lo, neg_lo, top, wx, wz);
    if !ok {
        return None;
    }
    let exp_e: u32 = if demand <= 1 {
        0
    } else {
        128 - (demand - 1).leading_zeros()
    };
    if forshor_kernel_toomcook_fast::witnessed_exact_width_ok(demand, exp_e) {
        Some(1 + exp_e)
    } else {
        None
    }
}

/// Prune strictly dominated `(pos_lo, neg_lo, top)` summaries using the Layer-1
/// `row_summary_dominates_ok` predicate (`PeakWitness.RowSummary` dominance poset).
/// Deduplicates identical summaries first, then retains only maximal frontier elements.
pub fn prune_row_summary_frontier(summaries: &[(u64, u64, u64)]) -> Vec<(u64, u64, u64)> {
    let mut unique: Vec<(u64, u64, u64)> = Vec::with_capacity(summaries.len());
    for &s in summaries {
        if !unique.contains(&s) {
            unique.push(s);
        }
    }
    let mut frontier: Vec<(u64, u64, u64)> = Vec::with_capacity(unique.len());
    for (i, &b) in unique.iter().enumerate() {
        let dominated = unique.iter().enumerate().any(|(j, &a)| {
            i != j
                && forshor_kernel_toomcook_fast::row_summary_dominates_ok(
                    a.0, a.1, a.2, b.0, b.1, b.2,
                )
        });
        if !dominated {
            frontier.push(b);
        }
    }
    frontier
}

/// Verify a checked flat-row addition/subtraction step via `flat_row_add_step_ok`.
pub fn verify_flat_add_step(
    dst_before: &[i128],
    src: &[i128],
    dst_after: &[i128],
    sign_neg: bool,
) -> bool {
    forshor_kernel_toomcook_fast::flat_row_add_step_ok(dst_before, src, dst_after, sign_neg)
}

/// Verify a checked exact right-shift step via `flat_row_shift_r_step_ok`.
pub fn verify_flat_shift_r_step(row_before: &[i128], row_after: &[i128], shift: u32) -> bool {
    forshor_kernel_toomcook_fast::flat_row_shift_r_step_ok(row_before, row_after, shift)
}

/// Verify C4 return-to-identity on a flat row-major `dim x dim` matrix via `flat_identity_matrix_ok`.
pub fn verify_flat_identity(flat: &[i128], dim: usize) -> bool {
    forshor_kernel_toomcook_fast::flat_identity_matrix_ok(flat, dim)
}

/// Verify asymmetric Toom-Cook point count (`kx + kz - 1` on PP, `kx + ky + kz - 2` on PTP)
/// and radix bounds (`2 <= kx, ky, kz <= 64`) via `forshor-kernel-toomcook-fast`.
pub fn verify_rect_points(kx: u8, ky: u8, kz: u8, triple: bool, num_points: usize) -> bool {
    forshor_kernel_toomcook_fast::rect_toom_points_ok(kx, ky, kz, triple, num_points)
}

/// Certify `det(M) != 0` on an asymmetric `(kx, ky, kz)` Toom-Cook band via `good_points_by_inv_rect_ok`.
pub fn certify_points_by_inv_rect(
    m_flat: &[i128],
    inv_t_flat: &[i128],
    kx: u8,
    ky: u8,
    kz: u8,
    triple: bool,
    scale_d: i128,
) -> bool {
    if !forshor_kernel_toomcook_fast::good_points_by_inv_rect_ok(
        m_flat, inv_t_flat, kx, ky, kz, triple, scale_d,
    ) {
        return false;
    }
    let dim = if triple {
        (kx as usize) + (ky as usize) + (kz as usize) - 2
    } else {
        (kx as usize) + (kz as usize) - 1
    };
    certify_points_by_inv(m_flat, inv_t_flat, dim, scale_d)
}

/// Convert a slice of `BigInt` cells into `Vec<i128>` when every entry fits in `i128`.
pub fn row_to_i128(row: &[BigInt]) -> Option<Vec<i128>> {
    row.iter().map(ToPrimitive::to_i128).collect()
}

/// Convert a `dim x dim` matrix of `BigInt` rows into a flat row-major `Vec<i128>`.
pub fn matrix_to_flat_i128(rows: &[Vec<BigInt>]) -> Option<Vec<i128>> {
    let dim = rows.len();
    let total = dim.checked_mul(dim)?;
    let mut flat = Vec::with_capacity(total);
    for row in rows {
        if row.len() != dim {
            return None;
        }
        for cell in row {
            flat.push(cell.to_i128()?);
        }
    }
    Some(flat)
}
