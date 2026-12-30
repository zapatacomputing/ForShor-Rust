//! Shipped Layer-1 Verus S5 Kernel: Fast Toom-Cook Table & Peak-Width Verification
//! (`ForShor@53257d5`: `ToomCookFastCheck.lean` witnessed integer matrix-inverse C2
//! certificate `goodPointsByInv`, flat-row step & C4 identity checks, and `PeakWitness.lean`
//! O(1) witnessed-exponent width & `RowSummary` dominance frontier checks)
//! (`forshor-kernel-toomcook-fast`).
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64`, ZERO `Vec`/closures/traits/erased `requires`.
//!   - Pure `vstd` leaf crate (`0` workspace dependencies).
//!   - Verified & compiled directly by `verus --no-cheating --compile`.
//!   - Extracted deterministically via Charon (`nightly-2026-11-25`) -> Aeneas -> Lean `v4.36.0`
//!     into `ToomCookFastCore.lean` and linked to Lean 4 Mathlib matrix-determinant (`M.det != 0`),
//!     `Nat.clog 2 D` width-uniqueness, and `RowSummary` dominance monotonicity theorems in
//!     `ToomCookFastBridge.lean` & `ToomCookFastNonVacuity.lean`.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

// ============================================================================
// Pure Mathematical Specifications (Ghost / Spec Only)
// ============================================================================

pub open spec fn pow2(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1nat
    } else {
        2nat * pow2((k - 1) as nat)
    }
}

pub open spec fn i128_fits(x: int) -> bool {
    (i128::MIN as int) <= x && x <= (i128::MAX as int)
}

pub open spec fn u128_fits(x: nat) -> bool {
    x <= (u128::MAX as nat)
}

pub open spec fn spec_dot_prefix(a: Seq<i128>, b: Seq<i128>, k: nat) -> int
    decreases k,
{
    if k == 0 {
        0int
    } else {
        let prev = (k - 1) as nat;
        spec_dot_prefix(a, b, prev) + (a[prev as int] as int) * (b[prev as int] as int)
    }
}

pub open spec fn spec_dot_no_overflow(a: Seq<i128>, b: Seq<i128>, k: nat) -> bool
    decreases k,
{
    if k == 0 {
        true
    } else {
        let prev = (k - 1) as nat;
        spec_dot_no_overflow(a, b, prev)
            && i128_fits((a[prev as int] as int) * (b[prev as int] as int))
            && i128_fits(spec_dot_prefix(a, b, k))
    }
}

pub open spec fn spec_flat_dot_prefix(
    a: Seq<i128>,
    b: Seq<i128>,
    off_a: nat,
    off_b: nat,
    k: nat,
) -> int
    decreases k,
{
    if k == 0 {
        0int
    } else {
        let prev = (k - 1) as nat;
        spec_flat_dot_prefix(a, b, off_a, off_b, prev)
            + (a[(off_a + prev) as int] as int) * (b[(off_b + prev) as int] as int)
    }
}

pub open spec fn spec_flat_dot_no_overflow(
    a: Seq<i128>,
    b: Seq<i128>,
    off_a: nat,
    off_b: nat,
    k: nat,
) -> bool
    decreases k,
{
    if k == 0 {
        true
    } else {
        let prev = (k - 1) as nat;
        spec_flat_dot_no_overflow(a, b, off_a, off_b, prev)
            && i128_fits((a[(off_a + prev) as int] as int) * (b[(off_b + prev) as int] as int))
            && i128_fits(spec_flat_dot_prefix(a, b, off_a, off_b, k))
    }
}

pub open spec fn spec_inv_entry_ok(
    m_flat: Seq<i128>,
    inv_t_flat: Seq<i128>,
    dim: nat,
    scale_d: i128,
    i: nat,
    j: nat,
) -> bool {
    spec_flat_dot_no_overflow(m_flat, inv_t_flat, i * dim, j * dim, dim)
        && spec_flat_dot_prefix(m_flat, inv_t_flat, i * dim, j * dim, dim)
            == (if i == j { scale_d as int } else { 0int })
}

pub open spec fn spec_id_entry_ok(flat: Seq<i128>, dim: nat, i: nat, j: nat) -> bool {
    (flat[(i * dim + j) as int] as int) == (if i == j { 1int } else { 0int })
}

pub open spec fn rect_toom_radices_ok_spec(kx: nat, ky: nat, kz: nat, triple: bool) -> bool {
    2nat <= kx && kx <= 64nat
        && 2nat <= kz && kz <= 64nat
        && (!triple || (2nat <= ky && ky <= 64nat))
}

pub open spec fn rect_toom_points_spec(kx: nat, ky: nat, kz: nat, triple: bool) -> nat {
    if triple {
        (kx + ky + kz - 2) as nat
    } else {
        (kx + kz - 1) as nat
    }
}

pub open spec fn good_points_by_inv_spec(
    m_flat: Seq<i128>,
    inv_t_flat: Seq<i128>,
    dim: nat,
    scale_d: i128,
) -> bool {
    scale_d != 0i128
        && dim >= 1nat
        && dim * dim <= (usize::MAX as nat)
        && m_flat.len() == dim * dim
        && inv_t_flat.len() == dim * dim
        && forall|i: nat, j: nat|
            i < dim && j < dim ==> #[trigger] spec_inv_entry_ok(
                m_flat,
                inv_t_flat,
                dim,
                scale_d,
                i,
                j,
            )
}

pub open spec fn witnessed_exact_width_spec(demand: nat, exp_e: nat) -> bool {
    exp_e <= 127nat
        && demand <= pow2(exp_e)
        && (exp_e == 0nat || pow2((exp_e - 1) as nat) < demand)
}

pub open spec fn row_summary_dominates_spec(
    pos_lo_a: u64,
    neg_lo_a: u64,
    top_a: u64,
    pos_lo_b: u64,
    neg_lo_b: u64,
    top_b: u64,
) -> bool {
    pos_lo_a >= pos_lo_b && neg_lo_a >= neg_lo_b && top_a >= top_b
}

pub open spec fn row_summary_top_lo_spec(top: nat, wz: nat) -> nat {
    if wz == 0 {
        0nat
    } else {
        top * pow2((wz - 1) as nat)
    }
}

pub open spec fn row_summary_top_hi_spec(top: nat, wz: nat) -> nat {
    if wz == 0 {
        0nat
    } else {
        top * ((pow2((wz - 1) as nat) - 1) as nat)
    }
}

pub open spec fn row_summary_lo_term_spec(neg_lo: nat, top: nat, wx: nat, wz: nat) -> nat {
    neg_lo * ((pow2(wx) - 1) as nat) + row_summary_top_lo_spec(top, wz)
}

pub open spec fn row_summary_hi_term_spec(pos_lo: nat, top: nat, wx: nat, wz: nat) -> nat {
    pos_lo * ((pow2(wx) - 1) as nat) + row_summary_top_hi_spec(top, wz) + 1nat
}

pub open spec fn row_summary_demand_spec(
    pos_lo: nat,
    neg_lo: nat,
    top: nat,
    wx: nat,
    wz: nat,
) -> nat {
    let lo = row_summary_lo_term_spec(neg_lo, top, wx, wz);
    let hi = row_summary_hi_term_spec(pos_lo, top, wx, wz);
    if lo >= hi {
        lo
    } else {
        hi
    }
}

pub open spec fn row_summary_demand_fits_spec(
    pos_lo: nat,
    neg_lo: nat,
    top: nat,
    wx: nat,
    wz: nat,
) -> bool {
    wx <= 127nat
        && wz <= 128nat
        && u128_fits(row_summary_lo_term_spec(neg_lo, top, wx, wz))
        && u128_fits(row_summary_hi_term_spec(pos_lo, top, wx, wz))
}

// ============================================================================
// Proof Helpers (Ghost Only — Completely Erased Before Codegen)
// ============================================================================

proof fn lemma_pow2_pos(k: nat)
    ensures
        pow2(k) >= 1nat,
    decreases k,
{
    if k > 0 {
        lemma_pow2_pos((k - 1) as nat);
    }
}

proof fn lemma_shift_u128_u32_eq_pow2(k: u32)
    requires
        k < 128u32,
    ensures
        ((1u128 << k) as nat) == pow2(k as nat),
    decreases k,
{
    if k == 0u32 {
        assert((1u128 << 0u32) == 1u128) by (bit_vector);
    } else {
        let km1: u32 = (k - 1u32) as u32;
        lemma_shift_u128_u32_eq_pow2(km1);
        assert((1u128 << (km1 + 1u32)) == 2u128 * (1u128 << km1)) by (bit_vector)
            requires km1 < 127u32;
    }
}

proof fn lemma_shift_u128_u64_eq_pow2(k: u64)
    requires
        k < 128u64,
    ensures
        ((1u128 << k) as nat) == pow2(k as nat),
    decreases k,
{
    if k == 0u64 {
        assert((1u128 << 0u64) == 1u128) by (bit_vector);
    } else {
        let km1: u64 = (k - 1u64) as u64;
        lemma_shift_u128_u64_eq_pow2(km1);
        assert((1u128 << (km1 + 1u64)) == 2u128 * (1u128 << km1)) by (bit_vector)
            requires km1 < 127u64;
    }
}

proof fn lemma_shift_i128_u32_eq_pow2(k: u32)
    requires
        k < 127u32,
    ensures
        ((1i128 << k) as int) == (pow2(k as nat) as int),
        (1i128 << k) >= 1i128,
    decreases k,
{
    if k == 0u32 {
        assert((1i128 << 0u32) == 1i128) by (bit_vector);
    } else {
        let km1: u32 = (k - 1u32) as u32;
        lemma_shift_i128_u32_eq_pow2(km1);
        assert((1i128 << (km1 + 1u32)) == 2i128 * (1i128 << km1) && (1i128 << (km1 + 1u32)) >= 1i128)
            by (bit_vector)
            requires km1 < 126u32;
    }
}

proof fn lemma_dot_no_overflow_mono(a: Seq<i128>, b: Seq<i128>, k: nat, m: nat)
    requires
        k <= m,
        spec_dot_no_overflow(a, b, m),
    ensures
        spec_dot_no_overflow(a, b, k),
    decreases m - k,
{
    if k < m {
        lemma_dot_no_overflow_mono(a, b, k, (m - 1) as nat);
    }
}

proof fn lemma_flat_dot_no_overflow_mono(
    a: Seq<i128>,
    b: Seq<i128>,
    off_a: nat,
    off_b: nat,
    k: nat,
    m: nat,
)
    requires
        k <= m,
        spec_flat_dot_no_overflow(a, b, off_a, off_b, m),
    ensures
        spec_flat_dot_no_overflow(a, b, off_a, off_b, k),
    decreases m - k,
{
    if k < m {
        lemma_flat_dot_no_overflow_mono(a, b, off_a, off_b, k, (m - 1) as nat);
    }
}

proof fn lemma_row_offset_bound(idx: usize, dim: usize, total: usize)
    requires
        idx < dim,
        (dim as nat) * (dim as nat) == (total as nat),
    ensures
        (idx as nat) * (dim as nat) + (dim as nat) <= (total as nat),
{
    assert((idx as nat) * (dim as nat) + (dim as nat) <= (dim as nat) * (dim as nat))
        by (nonlinear_arith)
        requires idx < dim;
}

// ============================================================================
// 1. Witnessed Integer Matrix-Inverse C2 Certificate (`goodPointsByInv`)
// ============================================================================

/// 1. Exact checked dot product of two `i128` rows (zero overflow, total domain).
pub fn mat_dot_row_checked(m_row: &[i128], inv_t_row: &[i128]) -> (res: (bool, i128))
    ensures
        res.0 <==> (
            m_row@.len() == inv_t_row@.len()
            && spec_dot_no_overflow(m_row@, inv_t_row@, m_row@.len())
        ),
        res.0 ==> (res.1 as int) == spec_dot_prefix(m_row@, inv_t_row@, m_row@.len()),
        !res.0 ==> res.1 == 0i128,
{
    let n: usize = m_row.len();
    if n != inv_t_row.len() {
        return (false, 0i128);
    }
    let mut acc: i128 = 0i128;
    let mut t: usize = 0usize;
    while t < n
        invariant
            n == m_row@.len(),
            n == inv_t_row@.len(),
            t <= n,
            spec_dot_no_overflow(m_row@, inv_t_row@, t as nat),
            (acc as int) == spec_dot_prefix(m_row@, inv_t_row@, t as nat),
        decreases n - t,
    {
        let prod: i128 = match m_row[t].checked_mul(inv_t_row[t]) {
            Some(p) => p,
            None => {
                proof {
                    if spec_dot_no_overflow(m_row@, inv_t_row@, n as nat) {
                        lemma_dot_no_overflow_mono(m_row@, inv_t_row@, (t + 1) as nat, n as nat);
                        assert(false);
                    }
                }
                return (false, 0i128);
            }
        };
        let next_acc: i128 = match acc.checked_add(prod) {
            Some(s) => s,
            None => {
                proof {
                    if spec_dot_no_overflow(m_row@, inv_t_row@, n as nat) {
                        lemma_dot_no_overflow_mono(m_row@, inv_t_row@, (t + 1) as nat, n as nat);
                        assert(false);
                    }
                }
                return (false, 0i128);
            }
        };
        acc = next_acc;
        t = t + 1usize;
    }
    (true, acc)
}

/// 2. Check one matrix-inverse entry: `scale_d != 0`, `m_row.len() == inv_t_row.len() >= 1`,
///    and exact checked dot product equals `if same_idx { scale_d } else { 0 }`.
pub fn good_points_inv_entry_ok(
    m_row: &[i128],
    inv_t_row: &[i128],
    same_idx: bool,
    scale_d: i128,
) -> (ok: bool)
    ensures
        ok <==> (
            scale_d != 0i128
            && m_row@.len() >= 1
            && m_row@.len() == inv_t_row@.len()
            && spec_dot_no_overflow(m_row@, inv_t_row@, m_row@.len())
            && spec_dot_prefix(m_row@, inv_t_row@, m_row@.len())
                == (if same_idx { scale_d as int } else { 0int })
        ),
{
    if scale_d == 0i128 {
        return false;
    }
    if m_row.len() == 0usize || m_row.len() != inv_t_row.len() {
        return false;
    }
    let (dot_ok, dot) = mat_dot_row_checked(m_row, inv_t_row);
    let expected: i128 = if same_idx { scale_d } else { 0i128 };
    dot_ok && dot == expected
}

/// Private helper: checked dot product of `m_flat[off_i .. off_i + dim]` and
/// `inv_t_flat[off_j .. off_j + dim]` (total-domain, zero panics).
fn flat_dot_checked(
    m_flat: &[i128],
    inv_t_flat: &[i128],
    off_i: usize,
    off_j: usize,
    dim: usize,
) -> (res: (bool, i128))
    ensures
        res.0 <==> (
            (off_i as nat) + (dim as nat) <= m_flat@.len()
            && (off_j as nat) + (dim as nat) <= inv_t_flat@.len()
            && spec_flat_dot_no_overflow(m_flat@, inv_t_flat@, off_i as nat, off_j as nat, dim as nat)
        ),
        res.0 ==> (res.1 as int)
            == spec_flat_dot_prefix(m_flat@, inv_t_flat@, off_i as nat, off_j as nat, dim as nat),
        !res.0 ==> res.1 == 0i128,
{
    let m_len: usize = m_flat.len();
    let inv_len: usize = inv_t_flat.len();
    if off_i > m_len || dim > m_len - off_i {
        return (false, 0i128);
    }
    if off_j > inv_len || dim > inv_len - off_j {
        return (false, 0i128);
    }
    let mut acc: i128 = 0i128;
    let mut t: usize = 0usize;
    while t < dim
        invariant
            m_len == m_flat@.len(),
            inv_len == inv_t_flat@.len(),
            off_i <= m_len && dim <= m_len - off_i,
            off_j <= inv_len && dim <= inv_len - off_j,
            t <= dim,
            spec_flat_dot_no_overflow(m_flat@, inv_t_flat@, off_i as nat, off_j as nat, t as nat),
            (acc as int) == spec_flat_dot_prefix(m_flat@, inv_t_flat@, off_i as nat, off_j as nat, t as nat),
        decreases dim - t,
    {
        let prod: i128 = match m_flat[off_i + t].checked_mul(inv_t_flat[off_j + t]) {
            Some(p) => p,
            None => {
                proof {
                    if spec_flat_dot_no_overflow(
                        m_flat@,
                        inv_t_flat@,
                        off_i as nat,
                        off_j as nat,
                        dim as nat,
                    ) {
                        lemma_flat_dot_no_overflow_mono(
                            m_flat@,
                            inv_t_flat@,
                            off_i as nat,
                            off_j as nat,
                            (t + 1) as nat,
                            dim as nat,
                        );
                        assert(false);
                    }
                }
                return (false, 0i128);
            }
        };
        let next_acc: i128 = match acc.checked_add(prod) {
            Some(s) => s,
            None => {
                proof {
                    if spec_flat_dot_no_overflow(
                        m_flat@,
                        inv_t_flat@,
                        off_i as nat,
                        off_j as nat,
                        dim as nat,
                    ) {
                        lemma_flat_dot_no_overflow_mono(
                            m_flat@,
                            inv_t_flat@,
                            off_i as nat,
                            off_j as nat,
                            (t + 1) as nat,
                            dim as nat,
                        );
                        assert(false);
                    }
                }
                return (false, 0i128);
            }
        };
        acc = next_acc;
        t = t + 1usize;
    }
    (true, acc)
}

/// Private helper: check all columns `j in 0..dim` for row `i` of `M * invT^T = d * I`.
fn good_points_by_inv_row_ok(
    m_flat: &[i128],
    inv_t_flat: &[i128],
    dim: usize,
    scale_d: i128,
    i: usize,
) -> (ok: bool)
    ensures
        ok <==> (
            scale_d != 0i128
            && dim >= 1usize
            && i < dim
            && (dim as nat) * (dim as nat) <= (usize::MAX as nat)
            && m_flat@.len() == (dim as nat) * (dim as nat)
            && inv_t_flat@.len() == (dim as nat) * (dim as nat)
            && forall|j: nat|
                j < (dim as nat) ==> #[trigger] spec_inv_entry_ok(
                    m_flat@,
                    inv_t_flat@,
                    dim as nat,
                    scale_d,
                    i as nat,
                    j,
                )
        ),
{
    if scale_d == 0i128 || dim == 0usize || i >= dim {
        return false;
    }
    let total: usize = match dim.checked_mul(dim) {
        Some(v) => v,
        None => return false,
    };
    if m_flat.len() != total || inv_t_flat.len() != total {
        return false;
    }
    proof {
        lemma_row_offset_bound(i, dim, total);
    }
    let off_i: usize = i * dim;
    let mut j: usize = 0usize;
    while j < dim
        invariant
            scale_d != 0i128,
            dim >= 1usize,
            i < dim,
            (dim as nat) * (dim as nat) == (total as nat),
            m_flat@.len() == (total as nat),
            inv_t_flat@.len() == (total as nat),
            (off_i as nat) == (i as nat) * (dim as nat),
            (off_i as nat) + (dim as nat) <= (total as nat),
            j <= dim,
            forall|k: nat|
                k < (j as nat) ==> #[trigger] spec_inv_entry_ok(
                    m_flat@,
                    inv_t_flat@,
                    dim as nat,
                    scale_d,
                    i as nat,
                    k,
                ),
        decreases dim - j,
    {
        proof {
            lemma_row_offset_bound(j, dim, total);
        }
        let off_j: usize = j * dim;
        let (dot_ok, dot) = flat_dot_checked(m_flat, inv_t_flat, off_i, off_j, dim);
        let expected: i128 = if i == j { scale_d } else { 0i128 };
        if !dot_ok || dot != expected {
            proof {
                assert(!spec_inv_entry_ok(m_flat@, inv_t_flat@, dim as nat, scale_d, i as nat, j as nat));
            }
            return false;
        }
        j = j + 1usize;
    }
    true
}

/// 3. Full witnessed integer matrix-inverse C2 certificate (`M * invT^T = scale_d * I`, `scale_d != 0`).
///    Row-major `m_flat[i * dim + t] = M_{i,t}` and `inv_t_flat[j * dim + t] = (M_inv)_{t,j}`.
///    Certifies `det(M) != 0` in O(dim^3) checked integer ops for any `dim >= 1` (zero factorial expansion!).
pub fn good_points_by_inv_ok(
    m_flat: &[i128],
    inv_t_flat: &[i128],
    dim: usize,
    scale_d: i128,
) -> (ok: bool)
    ensures
        ok <==> (
            scale_d != 0i128
            && dim >= 1usize
            && (dim as nat) * (dim as nat) <= (usize::MAX as nat)
            && m_flat@.len() == (dim as nat) * (dim as nat)
            && inv_t_flat@.len() == (dim as nat) * (dim as nat)
            && forall|i: nat, j: nat|
                i < (dim as nat) && j < (dim as nat) ==> #[trigger] spec_inv_entry_ok(
                    m_flat@,
                    inv_t_flat@,
                    dim as nat,
                    scale_d,
                    i,
                    j,
                )
        ),
{
    if scale_d == 0i128 || dim == 0usize {
        return false;
    }
    let total: usize = match dim.checked_mul(dim) {
        Some(v) => v,
        None => return false,
    };
    if m_flat.len() != total || inv_t_flat.len() != total {
        return false;
    }
    let mut i: usize = 0usize;
    while i < dim
        invariant
            scale_d != 0i128,
            dim >= 1usize,
            (dim as nat) * (dim as nat) == (total as nat),
            m_flat@.len() == (total as nat),
            inv_t_flat@.len() == (total as nat),
            i <= dim,
            forall|r: nat, c: nat|
                r < (i as nat) && c < (dim as nat) ==> #[trigger] spec_inv_entry_ok(
                    m_flat@,
                    inv_t_flat@,
                    dim as nat,
                    scale_d,
                    r,
                    c,
                ),
        decreases dim - i,
    {
        if !good_points_by_inv_row_ok(m_flat, inv_t_flat, dim, scale_d, i) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

// ============================================================================
// 2. O(1) Witnessed-Exponent Width Check & RowSummary Dominance (`PeakWitness`)
// ============================================================================

/// 4. O(1) witnessed-exponent exact width certificate (`PeakWitness.exactLeastExp_eq_iff`):
///    `exp_e <= 127 && demand <= (1u128 << exp_e) && (exp_e == 0 || (1u128 << (exp_e - 1)) < demand)`.
///    Uniquely pins `exp_e == ceil(log2(demand))` (`Nat.clog 2 demand`) in O(1) bit shifts.
pub fn witnessed_exact_width_ok(demand: u128, exp_e: u32) -> (ok: bool)
    ensures
        ok <==> witnessed_exact_width_spec(demand as nat, exp_e as nat),
{
    if exp_e > 127u32 {
        return false;
    }
    proof {
        lemma_shift_u128_u32_eq_pow2(exp_e);
    }
    let hi: u128 = 1u128 << exp_e;
    if demand > hi {
        return false;
    }
    if exp_e == 0u32 {
        true
    } else {
        let prev_e: u32 = exp_e - 1u32;
        proof {
            lemma_shift_u128_u32_eq_pow2(prev_e);
        }
        let lo: u128 = 1u128 << prev_e;
        lo < demand
    }
}

/// 5. Exact `PeakWitness.RowSummary` componentwise dominance predicate:
///    `pos_lo_a >= pos_lo_b && neg_lo_a >= neg_lo_b && top_a >= top_b`.
pub fn row_summary_dominates_ok(
    pos_lo_a: u64,
    neg_lo_a: u64,
    top_a: u64,
    pos_lo_b: u64,
    neg_lo_b: u64,
    top_b: u64,
) -> (ok: bool)
    ensures
        ok <==> row_summary_dominates_spec(pos_lo_a, neg_lo_a, top_a, pos_lo_b, neg_lo_b, top_b),
{
    pos_lo_a >= pos_lo_b && neg_lo_a >= neg_lo_b && top_a >= top_b
}

/// 6. Exact pure-integer `PeakWitness.summaryDemand` box demand for a `RowSummary`
///    `(pos_lo, neg_lo, top)` at lower-limb bit-width `wx` (`p_w = 2^wx - 1`, `wx <= 127`)
///    and top-limb bit-width `wz` (`p_t = if wz == 0 { 0 } else { 2^(wz - 1) }`, `wz <= 128`):
///      `lo_term = neg_lo * p_w + (if wz == 0 { 0 } else { top * p_t })`
///      `hi_term = pos_lo * p_w + (if wz == 0 { 0 } else { top * (p_t - 1) }) + 1`
///      `demand  = max(lo_term, hi_term)`.
pub fn row_summary_demand_checked(
    pos_lo: u64,
    neg_lo: u64,
    top: u64,
    wx: u64,
    wz: u64,
) -> (res: (bool, u128))
    ensures
        res.0 <==> row_summary_demand_fits_spec(
            pos_lo as nat,
            neg_lo as nat,
            top as nat,
            wx as nat,
            wz as nat,
        ),
        res.0 ==> (res.1 as nat)
            == row_summary_demand_spec(
                pos_lo as nat,
                neg_lo as nat,
                top as nat,
                wx as nat,
                wz as nat,
            ),
        !res.0 ==> res.1 == 0u128,
{
    if wx > 127u64 || wz > 128u64 {
        return (false, 0u128);
    }
    proof {
        lemma_pow2_pos(wx as nat);
        lemma_shift_u128_u64_eq_pow2(wx);
    }
    let p_w: u128 = (1u128 << wx) - 1u128;

    let (top_lo, top_hi): (u128, u128) = if wz == 0u64 {
        (0u128, 0u128)
    } else {
        let wz_m1: u64 = wz - 1u64;
        proof {
            lemma_pow2_pos(wz_m1 as nat);
            lemma_shift_u128_u64_eq_pow2(wz_m1);
        }
        let p_t: u128 = 1u128 << wz_m1;
        let t_lo: u128 = match (top as u128).checked_mul(p_t) {
            Some(v) => v,
            None => return (false, 0u128),
        };
        let t_hi: u128 = match (top as u128).checked_mul(p_t - 1u128) {
            Some(v) => v,
            None => return (false, 0u128),
        };
        (t_lo, t_hi)
    };

    let neg_prod: u128 = match (neg_lo as u128).checked_mul(p_w) {
        Some(v) => v,
        None => return (false, 0u128),
    };
    let lo_term: u128 = match neg_prod.checked_add(top_lo) {
        Some(v) => v,
        None => return (false, 0u128),
    };

    let pos_prod: u128 = match (pos_lo as u128).checked_mul(p_w) {
        Some(v) => v,
        None => return (false, 0u128),
    };
    let hi_sum: u128 = match pos_prod.checked_add(top_hi) {
        Some(v) => v,
        None => return (false, 0u128),
    };
    let hi_term: u128 = match hi_sum.checked_add(1u128) {
        Some(v) => v,
        None => return (false, 0u128),
    };

    let demand: u128 = if lo_term >= hi_term { lo_term } else { hi_term };
    (true, demand)
}

// ============================================================================
// 3. Flat-Row Step Verification (`ToomCookFast.applyOpFlat?` & C4 Identity)
// ============================================================================

/// 7. Exact checked flat-row addition/subtraction step equality:
///    `dst_after[j] == if sign_neg { dst_before[j] - src[j] } else { dst_before[j] + src[j] }`.
pub fn flat_row_add_step_ok(
    dst_before: &[i128],
    src: &[i128],
    dst_after: &[i128],
    sign_neg: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            dst_before@.len() >= 1
            && dst_before@.len() == src@.len()
            && dst_before@.len() == dst_after@.len()
            && forall|j: int|
                0 <= j < dst_before@.len() ==> (#[trigger] dst_after@[j] as int)
                    == (if sign_neg {
                        (dst_before@[j] as int) - (src@[j] as int)
                    } else {
                        (dst_before@[j] as int) + (src@[j] as int)
                    })
        ),
{
    let n: usize = dst_before.len();
    if n == 0usize || n != src.len() || n != dst_after.len() {
        return false;
    }
    let mut j: usize = 0usize;
    while j < n
        invariant
            n >= 1usize,
            n == dst_before@.len(),
            n == src@.len(),
            n == dst_after@.len(),
            j <= n,
            forall|k: int|
                0 <= k < (j as int) ==> (#[trigger] dst_after@[k] as int)
                    == (if sign_neg {
                        (dst_before@[k] as int) - (src@[k] as int)
                    } else {
                        (dst_before@[k] as int) + (src@[k] as int)
                    }),
        decreases n - j,
    {
        let expected_opt: Option<i128> = if sign_neg {
            dst_before[j].checked_sub(src[j])
        } else {
            dst_before[j].checked_add(src[j])
        };
        match expected_opt {
            Some(exp) => {
                if dst_after[j] != exp {
                    return false;
                }
            }
            None => {
                proof {
                    assert(i128_fits(dst_after@[j as int] as int));
                }
                return false;
            }
        }
        j = j + 1usize;
    }
    true
}

/// 8. Exact checked divisibility-preserving right-shift step (`ToomCookFast.rowShiftRFlat?`):
///    `shift < 127` and for every `j`, `row_after[j] * (1 << shift) == row_before[j]`.
pub fn flat_row_shift_r_step_ok(
    row_before: &[i128],
    row_after: &[i128],
    shift: u32,
) -> (ok: bool)
    ensures
        ok <==> (
            shift < 127u32
            && row_before@.len() >= 1
            && row_before@.len() == row_after@.len()
            && forall|j: int|
                0 <= j < row_before@.len() ==> (row_after@[j] as int) * (pow2(shift as nat) as int)
                    == (#[trigger] row_before@[j] as int)
        ),
{
    if shift >= 127u32 {
        return false;
    }
    let n: usize = row_before.len();
    if n == 0usize || n != row_after.len() {
        return false;
    }
    proof {
        lemma_shift_i128_u32_eq_pow2(shift);
    }
    let factor: i128 = 1i128 << shift;
    let mut j: usize = 0usize;
    while j < n
        invariant
            shift < 127u32,
            (factor as int) == (pow2(shift as nat) as int),
            n >= 1usize,
            n == row_before@.len(),
            n == row_after@.len(),
            j <= n,
            forall|k: int|
                0 <= k < (j as int) ==> (row_after@[k] as int) * (pow2(shift as nat) as int)
                    == (#[trigger] row_before@[k] as int),
        decreases n - j,
    {
        match row_after[j].checked_mul(factor) {
            Some(prod) => {
                if prod != row_before[j] {
                    return false;
                }
            }
            None => {
                proof {
                    assert(i128_fits(row_before@[j as int] as int));
                }
                return false;
            }
        }
        j = j + 1usize;
    }
    true
}

/// Private helper: check row `i` of a flat `dim x dim` row-major identity matrix.
fn flat_identity_row_ok(flat: &[i128], dim: usize, i: usize) -> (ok: bool)
    ensures
        ok <==> (
            dim >= 1usize
            && i < dim
            && (dim as nat) * (dim as nat) <= (usize::MAX as nat)
            && flat@.len() == (dim as nat) * (dim as nat)
            && forall|j: nat| j < (dim as nat) ==> #[trigger] spec_id_entry_ok(flat@, dim as nat, i as nat, j)
        ),
{
    if dim == 0usize || i >= dim {
        return false;
    }
    let total: usize = match dim.checked_mul(dim) {
        Some(v) => v,
        None => return false,
    };
    if flat.len() != total {
        return false;
    }
    proof {
        lemma_row_offset_bound(i, dim, total);
    }
    let off_i: usize = i * dim;
    let mut j: usize = 0usize;
    while j < dim
        invariant
            dim >= 1usize,
            i < dim,
            (dim as nat) * (dim as nat) == (total as nat),
            flat@.len() == (total as nat),
            (off_i as nat) == (i as nat) * (dim as nat),
            (off_i as nat) + (dim as nat) <= (total as nat),
            j <= dim,
            forall|k: nat| k < (j as nat) ==> #[trigger] spec_id_entry_ok(flat@, dim as nat, i as nat, k),
        decreases dim - j,
    {
        let expected: i128 = if i == j { 1i128 } else { 0i128 };
        if flat[off_i + j] != expected {
            proof {
                assert(!spec_id_entry_ok(flat@, dim as nat, i as nat, j as nat));
            }
            return false;
        }
        j = j + 1usize;
    }
    true
}

/// 9. C4 return-to-identity check on a flat row-major `dim x dim` matrix (`dim >= 1`).
pub fn flat_identity_matrix_ok(flat: &[i128], dim: usize) -> (ok: bool)
    ensures
        ok <==> (
            dim >= 1usize
            && (dim as nat) * (dim as nat) <= (usize::MAX as nat)
            && flat@.len() == (dim as nat) * (dim as nat)
            && forall|i: nat, j: nat|
                i < (dim as nat) && j < (dim as nat) ==> #[trigger] spec_id_entry_ok(flat@, dim as nat, i, j)
        ),
{
    if dim == 0usize {
        return false;
    }
    let total: usize = match dim.checked_mul(dim) {
        Some(v) => v,
        None => return false,
    };
    if flat.len() != total {
        return false;
    }
    let mut i: usize = 0usize;
    while i < dim
        invariant
            dim >= 1usize,
            (dim as nat) * (dim as nat) == (total as nat),
            flat@.len() == (total as nat),
            i <= dim,
            forall|r: nat, c: nat|
                r < (i as nat) && c < (dim as nat) ==> #[trigger] spec_id_entry_ok(flat@, dim as nat, r, c),
        decreases dim - i,
    {
        if !flat_identity_row_ok(flat, dim, i) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

// ============================================================================
// 4. Asymmetric / Rectangular Toom-Cook Point-Count & Inverse Certificate
// ============================================================================

/// 10. Asymmetric Toom-Cook point-count check (`kx + kz - 1` on `PhaseProduct`
///     and `kx + ky + kz - 2` on `PhaseTripleProduct`, with `2 <= kx, ky, kz <= 64`).
pub fn rect_toom_points_ok(
    kx: u8,
    ky: u8,
    kz: u8,
    triple: bool,
    num_points: usize,
) -> (ok: bool)
    ensures
        ok <==> (
            rect_toom_radices_ok_spec(kx as nat, ky as nat, kz as nat, triple)
            && (num_points as nat) == rect_toom_points_spec(kx as nat, ky as nat, kz as nat, triple)
        ),
{
    if kx < 2u8 || kx > 64u8 || kz < 2u8 || kz > 64u8 {
        return false;
    }
    if triple && (ky < 2u8 || ky > 64u8) {
        return false;
    }
    let expected: usize = if triple {
        (kx as usize) + (ky as usize) + (kz as usize) - 2usize
    } else {
        (kx as usize) + (kz as usize) - 1usize
    };
    num_points == expected
}

/// 11. Asymmetric Toom-Cook witnessed integer matrix-inverse C2 certificate
///     for `dim = kx + kz - 1` (`PhaseProduct`) or `kx + ky + kz - 2` (`PhaseTripleProduct`).
pub fn good_points_by_inv_rect_ok(
    m_flat: &[i128],
    inv_t_flat: &[i128],
    kx: u8,
    ky: u8,
    kz: u8,
    triple: bool,
    scale_d: i128,
) -> (ok: bool)
    ensures
        ok <==> (
            rect_toom_radices_ok_spec(kx as nat, ky as nat, kz as nat, triple)
            && good_points_by_inv_spec(
                m_flat@,
                inv_t_flat@,
                rect_toom_points_spec(kx as nat, ky as nat, kz as nat, triple),
                scale_d,
            )
        ),
{
    if kx < 2u8 || kx > 64u8 || kz < 2u8 || kz > 64u8 {
        return false;
    }
    if triple && (ky < 2u8 || ky > 64u8) {
        return false;
    }
    let dim: usize = if triple {
        (kx as usize) + (ky as usize) + (kz as usize) - 2usize
    } else {
        (kx as usize) + (kz as usize) - 1usize
    };
    good_points_by_inv_ok(m_flat, inv_t_flat, dim, scale_d)
}

} // verus!
