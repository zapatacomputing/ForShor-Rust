//! Verified bipartite expander certificate checker for Mode B syndrome breeding
//! (`arXiv:2612.35432`, Lemma 4.6).
//!
//! Enumerates every variable subset `S` of size `1 <= |S| <= s_max` in `0..m`
//! and checks the lossless vertex expansion bound
//! `|N(S)| >= (1 - gamma) * d * |S|`, i.e.,
//! `|N(S)| * gamma_den >= (gamma_den - gamma_num) * d * |S|`.
//! Refuses with `EXPANDER_CHECK_LIMIT` (`2`) if enumeration exceeds `2^32` steps.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub const MAX_EXPANDER_M: usize = 256;
pub const MAX_EXPANDER_CHECKS: usize = 512;
pub const MAX_S_MAX: usize = 16;
pub const MAX_ENUM_STEPS: u64 = 4_294_967_296u64;

pub const EXPANDER_CHECK_OK: u8 = 0;
pub const EXPANDER_CHECK_INVALID: u8 = 1;
pub const EXPANDER_CHECK_LIMIT: u8 = 2;

pub open spec fn params_valid_spec(
    h_len: int,
    m: usize,
    n_checks: usize,
    s_max: usize,
    d: u64,
    gamma_num: u64,
    gamma_den: u64,
) -> bool {
    &&& 4 <= m <= MAX_EXPANDER_M
    &&& m % 4 == 0
    &&& 1 <= n_checks <= MAX_EXPANDER_CHECKS
    &&& 1 <= s_max <= m
    &&& s_max <= MAX_S_MAX
    &&& 1 <= d <= (n_checks as u64)
    &&& gamma_den >= 1
    &&& gamma_num < gamma_den
    &&& h_len == (n_checks as int) * (m as int)
}

pub open spec fn expansion_ineq_spec(
    neigh: u64,
    d: u64,
    k: usize,
    gamma_num: u64,
    gamma_den: u64,
) -> bool {
    (neigh as int) * (gamma_den as int)
        >= ((gamma_den as int) - (gamma_num as int)) * (d as int) * (k as int)
}

/// Check whether `|N(S)| * gamma_den >= (gamma_den - gamma_num) * d * k` holds in `u128`.
pub fn check_expansion_bound(
    neigh: u64,
    d: u64,
    k: usize,
    gamma_num: u64,
    gamma_den: u64,
) -> (ok: bool)
    requires
        d <= MAX_EXPANDER_CHECKS as u64,
        k <= MAX_S_MAX,
        gamma_den >= 1u64,
        gamma_num < gamma_den,
        neigh <= MAX_EXPANDER_CHECKS as u64,
    ensures
        ok <==> expansion_ineq_spec(neigh, d, k, gamma_num, gamma_den),
{
    let n128: u128 = neigh as u128;
    let gd128: u128 = gamma_den as u128;
    let diff: u128 = (gamma_den - gamma_num) as u128;
    let d128: u128 = d as u128;
    let k128: u128 = k as u128;
    proof {
        assert(n128 * gd128 <= 512u128 * (u64::MAX as u128))
            by (nonlinear_arith)
            requires
                n128 <= 512u128,
                gd128 <= u64::MAX as u128;
        assert(d128 * k128 <= 8192u128)
            by (nonlinear_arith)
            requires
                d128 <= 512u128,
                k128 <= 16u128;
        assert(diff * (d128 * k128) <= (u64::MAX as u128) * 8192u128)
            by (nonlinear_arith)
            requires
                diff <= u64::MAX as u128,
                d128 * k128 <= 8192u128;
        assert(((n128 * gd128) as int) == (neigh as int) * (gamma_den as int))
            by (nonlinear_arith)
            requires
                n128 == neigh as u128,
                gd128 == gamma_den as u128;
        assert(((diff * (d128 * k128)) as int) == ((gamma_den as int) - (gamma_num as int)) * (d as int) * (k as int))
            by (nonlinear_arith)
            requires
                gamma_num < gamma_den,
                diff == (gamma_den - gamma_num) as u128,
                d128 == d as u128,
                k128 == k as u128;
    }
    let lhs: u128 = n128 * gd128;
    let dk: u128 = d128 * k128;
    let rhs: u128 = diff * dk;
    lhs >= rhs
}

/// Check whether check row `c` is adjacent to at least one variable in `comb[..k]`.
#[allow(unused_variables)]
pub fn row_hits_subset(
    h_flat: &[u8],
    m: usize,
    n_checks: usize,
    c: usize,
    comb: &[usize; MAX_S_MAX],
    k: usize,
) -> (hit: bool)
    requires
        1 <= m <= MAX_EXPANDER_M,
        1 <= n_checks <= MAX_EXPANDER_CHECKS,
        c < n_checks,
        1 <= k <= MAX_S_MAX,
        h_flat.len() == n_checks * m,
        forall|j: int| 0 <= j < k ==> (#[trigger] comb@[j]) < m,
{
    proof {
        assert(c * m < n_checks * m)
            by (nonlinear_arith)
            requires
                c < n_checks,
                n_checks <= 512usize,
                1 <= m <= 256usize;
    }
    let row_off: usize = c * m;
    let mut j: usize = 0usize;
    while j < k
        invariant
            1 <= m <= MAX_EXPANDER_M,
            1 <= n_checks <= MAX_EXPANDER_CHECKS,
            c < n_checks,
            row_off == c * m,
            1 <= k <= MAX_S_MAX,
            h_flat.len() == n_checks * m,
            forall|q: int| 0 <= q < k ==> (#[trigger] comb@[q]) < m,
            j <= k,
        decreases k - j,
    {
        let v: usize = comb[j];
        proof {
            assert(row_off + v < n_checks * m)
                by (nonlinear_arith)
                requires
                    c < n_checks,
                    row_off == c * m,
                    v < m,
                    m >= 1usize;
        }
        if h_flat[row_off + v] != 0u8 {
            return true;
        }
        j = j + 1usize;
    }
    false
}

/// Count how many check rows `c in 0..n_checks` are adjacent to at least one variable in `comb[..k]`.
pub fn count_neighbors(
    h_flat: &[u8],
    m: usize,
    n_checks: usize,
    comb: &[usize; MAX_S_MAX],
    k: usize,
) -> (neigh: u64)
    requires
        1 <= m <= MAX_EXPANDER_M,
        1 <= n_checks <= MAX_EXPANDER_CHECKS,
        1 <= k <= MAX_S_MAX,
        h_flat.len() == n_checks * m,
        forall|j: int| 0 <= j < k ==> (#[trigger] comb@[j]) < m,
    ensures
        neigh <= n_checks as u64,
{
    let mut neigh: u64 = 0u64;
    let mut c: usize = 0usize;
    while c < n_checks
        invariant
            1 <= m <= MAX_EXPANDER_M,
            1 <= n_checks <= MAX_EXPANDER_CHECKS,
            1 <= k <= MAX_S_MAX,
            h_flat.len() == n_checks * m,
            forall|j: int| 0 <= j < k ==> (#[trigger] comb@[j]) < m,
            c <= n_checks,
            neigh <= c as u64,
        decreases n_checks - c,
    {
        if row_hits_subset(h_flat, m, n_checks, c, comb, k) {
            neigh = neigh + 1u64;
        }
        c = c + 1usize;
    }
    neigh
}

/// Count the check degree of a single variable column `v`.
pub fn column_degree(
    h_flat: &[u8],
    m: usize,
    n_checks: usize,
    v: usize,
) -> (deg: u64)
    requires
        1 <= m <= MAX_EXPANDER_M,
        1 <= n_checks <= MAX_EXPANDER_CHECKS,
        v < m,
        h_flat.len() == n_checks * m,
    ensures
        deg <= n_checks as u64,
{
    let mut deg: u64 = 0u64;
    let mut c: usize = 0usize;
    while c < n_checks
        invariant
            1 <= m <= MAX_EXPANDER_M,
            1 <= n_checks <= MAX_EXPANDER_CHECKS,
            v < m,
            c <= n_checks,
            deg <= c as u64,
            h_flat.len() == n_checks * m,
        decreases n_checks - c,
    {
        proof {
            assert(c * m + v < n_checks * m)
                by (nonlinear_arith)
                requires
                    c < n_checks,
                    n_checks <= 512usize,
                    v < m,
                    1 <= m <= 256usize;
        }
        if h_flat[c * m + v] != 0u8 {
            deg = deg + 1u64;
        }
        c = c + 1usize;
    }
    deg
}

/// Check that every variable column `v in 0..m` has exact check degree `d`.
pub fn check_column_degrees(
    h_flat: &[u8],
    m: usize,
    n_checks: usize,
    d: u64,
) -> (ok: bool)
    requires
        1 <= m <= MAX_EXPANDER_M,
        1 <= n_checks <= MAX_EXPANDER_CHECKS,
        h_flat.len() == n_checks * m,
{
    let mut v: usize = 0usize;
    while v < m
        invariant
            1 <= m <= MAX_EXPANDER_M,
            1 <= n_checks <= MAX_EXPANDER_CHECKS,
            h_flat.len() == n_checks * m,
            v <= m,
        decreases m - v,
    {
        if column_degree(h_flat, m, n_checks, v) != d {
            return false;
        }
        v = v + 1usize;
    }
    true
}

/// Find the rightmost pivot `p < k` where `comb[p] < m - k + p`, or `k` if none exists.
pub fn find_comb_pivot(
    comb: &[usize; MAX_S_MAX],
    m: usize,
    k: usize,
) -> (pivot: usize)
    requires
        1 <= k <= m <= MAX_EXPANDER_M,
        k <= MAX_S_MAX,
        forall|q: int| 0 <= q < k ==> (#[trigger] comb@[q]) < m,
    ensures
        pivot <= k,
        pivot < k ==> comb@[pivot as int] < m - k + pivot,
{
    let mut idx: usize = k;
    while idx > 0usize
        invariant
            1 <= k <= m <= MAX_EXPANDER_M,
            k <= MAX_S_MAX,
            idx <= k,
            forall|q: int| 0 <= q < k ==> (#[trigger] comb@[q]) < m,
        decreases idx,
    {
        let cand: usize = idx - 1usize;
        let max_at_cand: usize = m - k + cand;
        if comb[cand] < max_at_cand {
            return cand;
        }
        idx = cand;
    }
    k
}

/// Single-loop state machine enumerating all `k`-combinations of `0..m` for `k in 1..=s_max`
/// and verifying `|N(S)| * gamma_den >= (gamma_den - gamma_num) * d * |S|`.
/// Returns `(status, steps_used)` where `status` is `EXPANDER_CHECK_OK` (`0`),
/// `EXPANDER_CHECK_INVALID` (`1`), or `EXPANDER_CHECK_LIMIT` (`2`).
pub fn verify_expander_with_steps(
    h_flat: &[u8],
    m: usize,
    n_checks: usize,
    s_max: usize,
    d: u64,
    gamma_num: u64,
    gamma_den: u64,
    step_limit: u64,
) -> (res: (u8, u64))
    ensures
        !params_valid_spec(h_flat@.len() as int, m, n_checks, s_max, d, gamma_num, gamma_den)
            ==> res.0 != EXPANDER_CHECK_OK,
        step_limit > MAX_ENUM_STEPS ==> res.0 == EXPANDER_CHECK_LIMIT,
        res.0 == EXPANDER_CHECK_OK ==> (
            params_valid_spec(h_flat@.len() as int, m, n_checks, s_max, d, gamma_num, gamma_den)
            && res.1 >= (s_max as u64)
            && res.1 <= step_limit
            && step_limit <= MAX_ENUM_STEPS
        ),
{
    if step_limit > MAX_ENUM_STEPS {
        return (EXPANDER_CHECK_LIMIT, 0u64);
    }
    if m < 4usize
        || m > MAX_EXPANDER_M
        || m % 4usize != 0usize
        || n_checks < 1usize
        || n_checks > MAX_EXPANDER_CHECKS
        || s_max < 1usize
        || s_max > m
        || s_max > MAX_S_MAX
        || d < 1u64
        || d > (n_checks as u64)
        || gamma_den < 1u64
        || gamma_num >= gamma_den
    {
        return (EXPANDER_CHECK_INVALID, 0u64);
    }
    proof {
        assert(n_checks * m <= 131072usize)
            by (nonlinear_arith)
            requires
                n_checks <= 512usize,
                m <= 256usize;
    }
    if h_flat.len() != n_checks * m {
        return (EXPANDER_CHECK_INVALID, 0u64);
    }
    if !check_column_degrees(h_flat, m, n_checks, d) {
        return (EXPANDER_CHECK_INVALID, 0u64);
    }

    let mut steps: u64 = 0u64;
    let mut k: usize = 1usize;
    let mut comb: [usize; MAX_S_MAX] = [0usize; MAX_S_MAX];
    // phase 0: initialize comb[j] = j for j in 0..k
    // phase 1: check current comb[..k] and find pivot
    // phase 2: advance comb[q] = base + (q - pivot) for q in pivot..k
    let mut phase: u8 = 0u8;
    let mut j: usize = 0usize;
    let mut pivot: usize = 0usize;
    let mut base: usize = 0usize;
    let mut q: usize = 0usize;
    let mut last_ok: bool = false;

    loop
        invariant
            params_valid_spec(h_flat@.len() as int, m, n_checks, s_max, d, gamma_num, gamma_den),
            step_limit <= MAX_ENUM_STEPS,
            1 <= k <= s_max + 1,
            phase <= 2u8,
            steps >= (k - 1) as u64,
            steps <= step_limit,
            comb@.len() == MAX_S_MAX,
            k > s_max ==> (last_ok && comb@[0] == m - s_max),
            phase == 0u8 && k <= s_max ==> (
                j <= k
                && forall|idx: int| 0 <= idx < j ==> (#[trigger] comb@[idx]) < m
            ),
            phase == 1u8 && k <= s_max ==> (
                forall|idx: int| 0 <= idx < k ==> (#[trigger] comb@[idx]) < m
            ),
            phase == 2u8 && k <= s_max ==> (
                pivot < k
                && pivot <= q <= k
                && base <= m - k + pivot
                && forall|idx: int| 0 <= idx < k ==> (#[trigger] comb@[idx]) < m
            ),
        decreases
            (s_max + 1usize) - k,
            (MAX_ENUM_STEPS + 1u64) - steps,
            if phase == 0u8 { (2usize * MAX_S_MAX + 2usize) - j }
            else if phase == 2u8 { (MAX_S_MAX + 1usize) - q }
            else { 0int },
    {
        if k > s_max {
            if !last_ok || comb[0usize] != m - s_max {
                return (EXPANDER_CHECK_INVALID, steps);
            }
            return (EXPANDER_CHECK_OK, steps);
        }
        if phase == 0u8 {
            if j < k {
                comb[j] = j;
                j = j + 1usize;
            } else {
                phase = 1u8;
            }
        } else if phase == 1u8 {
            if steps >= step_limit {
                return (EXPANDER_CHECK_LIMIT, steps);
            }
            steps = steps + 1u64;

            let neigh: u64 = count_neighbors(h_flat, m, n_checks, &comb, k);
            let ok: bool = check_expansion_bound(neigh, d, k, gamma_num, gamma_den);
            if !ok {
                return (EXPANDER_CHECK_INVALID, steps);
            }
            last_ok = ok;

            let pv: usize = find_comb_pivot(&comb, m, k);
            if pv == k {
                if comb[0usize] != m - k {
                    return (EXPANDER_CHECK_INVALID, steps);
                }
                k = k + 1usize;
                j = 0usize;
                phase = 0u8;
            } else {
                pivot = pv;
                base = comb[pv] + 1usize;
                q = pv;
                phase = 2u8;
            }
        } else {
            if q < k {
                let val: usize = base + (q - pivot);
                if val >= m {
                    return (EXPANDER_CHECK_INVALID, steps);
                }
                comb[q] = val;
                q = q + 1usize;
            } else {
                phase = 1u8;
            }
        }
    }
}

/// Standard entry point using `MAX_ENUM_STEPS = 2^32`.
pub fn verify_expander(
    h_flat: &[u8],
    m: usize,
    n_checks: usize,
    s_max: usize,
    d: u64,
    gamma_num: u64,
    gamma_den: u64,
) -> (code: u8)
    ensures
        !params_valid_spec(h_flat@.len() as int, m, n_checks, s_max, d, gamma_num, gamma_den)
            ==> code != EXPANDER_CHECK_OK,
        code == EXPANDER_CHECK_OK ==> params_valid_spec(
            h_flat@.len() as int,
            m,
            n_checks,
            s_max,
            d,
            gamma_num,
            gamma_den,
        ),
{
    let (code, _steps) = verify_expander_with_steps(
        h_flat,
        m,
        n_checks,
        s_max,
        d,
        gamma_num,
        gamma_den,
        MAX_ENUM_STEPS,
    );
    code
}

} // verus!

#[cfg(test)]
mod tests;
