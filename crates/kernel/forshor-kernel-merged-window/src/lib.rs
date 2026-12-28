//! Layer-1 Verus kernel: merged-window table lookup verification
//! (`forshor-kernel-merged-window`).
//!
//! A merged-window lookup redefines one table whose address is the concatenation of
//! disjoint bit slices taken from several registers, instead of one table per window.
//! This kernel proves the node-level facts that pricing a merged lookup depends on:
//!
//!   1. Bit-partition completeness and pairwise slice disjointness (`0` overlapping bits,
//!      `0` uncovered bits, exact half-open slice bounds).
//!   2. Measurement discipline: a measured unlookup phase fixup is refused fail-closed
//!      whenever the lookup runs under coherent control or under the adjoint.
//!   3. Non-aliasing and liveness: a slice register never aliases the step target or any
//!      prior target, every register id lies in `1..=max_register_id` with no silent
//!      clamping, a step that requires a clean target is refused when a prior step left it
//!      dirty, and under coherent control or the adjoint every touched register exits clean.
//!   4. Exact table-redefinition AND counts, exact per-step workspace, overflow-checked
//!      schedule totals, and peak live qubits as `max over steps` (never a blind sum).
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64`, ZERO `HashMap`/closures/traits/erased `requires`.
//!   - Pure `vstd` leaf crate (`0` workspace dependencies).
//!   - Verified and compiled directly by `verus --no-cheating -V spinoff-all --crate-type=lib`.
//!   - `O(n + total_slices + max_register_id)` single-pass register-table liveness and non-aliasing.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

// ============================================================================
// Constants
// ============================================================================

pub const REDEF_COHERENT_QROM: u8 = 0u8;
pub const REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP: u8 = 1u8;
pub const REDEF_ANF_REDEF: u8 = 2u8;

pub const PARTITION_OK: u8 = 0u8;
pub const PARTITION_ERR_INVALID_RANGE: u8 = 1u8;
pub const PARTITION_ERR_OVERLAP: u8 = 2u8;
pub const PARTITION_ERR_UNCOVERED: u8 = 3u8;

pub const LIVENESS_OK: u8 = 0u8;
pub const LIVENESS_ERR_INVALID_INPUT: u8 = 1u8;
pub const LIVENESS_ERR_MEASURE_UNDER_CONTROL: u8 = 2u8;
pub const LIVENESS_ERR_REG_ID_RANGE: u8 = 3u8;
pub const LIVENESS_ERR_REGISTER_ALIAS: u8 = 4u8;
pub const LIVENESS_ERR_DIRTY_REUSE: u8 = 5u8;
pub const LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL: u8 = 6u8;

pub const MAX_MERGED_STEPS: usize = 65_536usize;
pub const MAX_SLICES_PER_STEP: usize = 64usize;
pub const MAX_TABLE_IN_BITS: u64 = 27u64;
pub const MAX_ANF_TABLE_IN_BITS: u64 = 27u64;
pub const MAX_TABLE_OUT_BITS: u64 = 65_536u64;
pub const MAX_REGISTER_ID: u64 = 65_536u64;
pub const MAX_TOTAL_BITS: u64 = 1_048_576u64;
pub const MAX_ANF_AND_NODES: u64 = 65_536u64;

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

pub open spec fn spec_ranges_valid(total_bits: u64, lo: Seq<u64>, hi: Seq<u64>) -> bool {
    total_bits >= 1u64
        && total_bits <= MAX_TOTAL_BITS
        && lo.len() == hi.len()
        && lo.len() >= 1
        && lo.len() <= MAX_MERGED_STEPS * MAX_SLICES_PER_STEP
        && forall|i: int| 0 <= i < lo.len() ==> (lo[i] < hi[i] && hi[i] <= total_bits)
}

pub open spec fn spec_pair_disjoint(lo_i: u64, hi_i: u64, lo_j: u64, hi_j: u64) -> bool {
    hi_i <= lo_j || hi_j <= lo_i
}

pub open spec fn spec_all_disjoint(lo: Seq<u64>, hi: Seq<u64>) -> bool {
    forall|i: int, j: int|
        0 <= i < lo.len() && 0 <= j < lo.len() && i != j ==>
            spec_pair_disjoint(lo[i], hi[i], lo[j], hi[j])
}

pub open spec fn spec_sum_lengths(lo: Seq<u64>, hi: Seq<u64>, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0nat
    } else {
        let prev = (k - 1) as nat;
        let seg: nat = if hi[prev as int] >= lo[prev as int] {
            (hi[prev as int] - lo[prev as int]) as nat
        } else {
            0nat
        };
        spec_sum_lengths(lo, hi, prev) + seg
    }
}

pub open spec fn spec_sum_u64_prefix(xs: Seq<u64>, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0nat
    } else {
        spec_sum_u64_prefix(xs, (k - 1) as nat) + (xs[(k - 1) as int] as nat)
    }
}

pub open spec fn spec_max_u64_prefix(xs: Seq<u64>, k: nat) -> u64
    decreases k,
{
    if k == 0 {
        0u64
    } else {
        let prev = spec_max_u64_prefix(xs, (k - 1) as nat);
        let cur = xs[(k - 1) as int];
        if cur > prev { cur } else { prev }
    }
}

/// Live per-register cleanliness state machine:
/// Before step 0 every register is clean (`true`).
/// After step `prev` targeting `target_regs[prev]`, that register's cleanliness becomes
/// `leaves_clean_after[prev]`, while all other registers preserve their prior state.
pub open spec fn spec_reg_clean_after(
    target_regs: Seq<u64>,
    leaves_clean_after: Seq<bool>,
    reg: u64,
    k: nat,
) -> bool
    decreases k,
{
    if k == 0 {
        true
    } else {
        let prev = (k - 1) as nat;
        if target_regs[prev as int] == reg {
            leaves_clean_after[prev as int]
        } else {
            spec_reg_clean_after(target_regs, leaves_clean_after, reg, prev)
        }
    }
}

pub open spec fn spec_step_counts_valid(
    step_slice_counts: Seq<u64>,
    total_slices: nat,
) -> bool {
    (forall|s: int| 0 <= s < step_slice_counts.len() ==> (
        1u64 <= step_slice_counts[s] && (step_slice_counts[s] as nat) <= (MAX_SLICES_PER_STEP as nat)
    ))
    && spec_sum_u64_prefix(step_slice_counts, step_slice_counts.len()) == total_slices
}

pub open spec fn spec_no_meas_under_coherent(
    modes: Seq<u8>,
    coherent_ctx: bool,
) -> bool {
    forall|i: int| 0 <= i < modes.len() ==> (
        modes[i] <= REDEF_ANF_REDEF
        && !(coherent_ctx && modes[i] == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP)
    )
}

pub open spec fn spec_regs_in_range(
    target_regs: Seq<u64>,
    slice_regs: Seq<u64>,
    max_register_id: u64,
) -> bool {
    (forall|i: int| 0 <= i < target_regs.len() ==> (
        1u64 <= target_regs[i] && target_regs[i] <= max_register_id
    ))
    && (forall|k: int| 0 <= k < slice_regs.len() ==> (
        1u64 <= slice_regs[k] && slice_regs[k] <= max_register_id
    ))
}

/// Per-step non-aliasing: every slice `k in [off, end)` belonging to step `s`
/// must not equal `target_regs[s]` (current target) OR any `target_regs[p]` for `p < s`,
/// AND when `under_adjoint == true` (reverse execution) must not equal ANY `target_regs[p]`
/// for `0 <= p < target_regs.len()` (covering both `p <= s` and `p > s`).
pub open spec fn spec_step_slices_non_aliasing(
    off: int,
    end: int,
    s: int,
    slice_regs: Seq<u64>,
    target_regs: Seq<u64>,
    under_adjoint: bool,
) -> bool {
    forall|k: int, p: int|
        off <= k && k < end && 0 <= p && p < target_regs.len()
            && (under_adjoint || p <= s)
            ==> slice_regs[k] != target_regs[p]
}

/// Strict non-aliasing across all steps `0..target_regs.len()`.
pub open spec fn spec_slices_non_aliasing(
    step_slice_counts: Seq<u64>,
    slice_regs: Seq<u64>,
    target_regs: Seq<u64>,
    under_adjoint: bool,
) -> bool {
    forall|s: int|
        0 <= s < target_regs.len() ==>
            #[trigger] spec_step_slices_non_aliasing(
                spec_sum_u64_prefix(step_slice_counts, s as nat) as int,
                spec_sum_u64_prefix(step_slice_counts, (s + 1) as nat) as int,
                s,
                slice_regs,
                target_regs,
                under_adjoint,
            )
}

/// Live cleanliness before every step requiring a clean target.
pub open spec fn spec_clean_before_all_steps(
    target_regs: Seq<u64>,
    req_clean_before: Seq<bool>,
    leaves_clean_after: Seq<bool>,
) -> bool {
    forall|j: int|
        #![auto]
        0 <= j < target_regs.len() && req_clean_before[j] ==>
            spec_reg_clean_after(target_regs, leaves_clean_after, target_regs[j], j as nat)
}

/// Final clean exit across every touched register under coherent control or adjoint.
pub open spec fn spec_final_clean_under_coherent(
    target_regs: Seq<u64>,
    leaves_clean_after: Seq<bool>,
    coherent_ctx: bool,
) -> bool {
    coherent_ctx ==> forall|i: int|
        #![auto]
        0 <= i < target_regs.len() ==>
            spec_reg_clean_after(target_regs, leaves_clean_after, target_regs[i], target_regs.len())
}

// ============================================================================
// Proof Helpers (Ghost Only)
// ============================================================================

proof fn lemma_shift_u64_eq_pow2(k: u64)
    requires
        k < 64u64,
    ensures
        ((1u64 << k) as nat) == pow2(k as nat),
        (1u64 << k) >= 1u64,
    decreases k,
{
    if k == 0u64 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    } else {
        let km1: u64 = (k - 1u64) as u64;
        lemma_shift_u64_eq_pow2(km1);
        assert((1u64 << (km1 + 1u64)) == 2u64 * (1u64 << km1)) by (bit_vector)
            requires km1 < 63u64;
    }
}

proof fn lemma_pow2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow2(a) <= pow2(b),
    decreases b - a,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
    }
}

proof fn lemma_reg_clean_untouched_is_true(
    target_regs: Seq<u64>,
    leaves_clean_after: Seq<bool>,
    reg: u64,
    k: nat,
)
    requires
        k <= target_regs.len(),
        forall|i: int| 0 <= i < (k as int) ==> target_regs[i] != reg,
    ensures
        spec_reg_clean_after(target_regs, leaves_clean_after, reg, k),
    decreases k,
{
    if k > 0 {
        lemma_reg_clean_untouched_is_true(target_regs, leaves_clean_after, reg, (k - 1) as nat);
    }
}

// ============================================================================
// 1. Bit-Partition Completeness & Pairwise Disjointness
// ============================================================================

/// 1. Verify exact bit-partition of `[0, total_bits)` across half-open ranges `[slice_lo[i], slice_hi[i])`:
///    - `PARTITION_OK` (0): valid ranges, pairwise disjoint, exact coverage `sum(hi - lo) == total_bits`.
///    - `PARTITION_ERR_INVALID_RANGE` (1): malformed lengths, empty slice, or out-of-bounds.
///    - `PARTITION_ERR_OVERLAP` (2): overlapping slices (`E:merged-window-bit-overlap`).
///    - `PARTITION_ERR_UNCOVERED` (3): sum of slice widths != `total_bits` (`E:merged-window-bit-uncovered`).
pub fn merged_window_bit_partition_check(
    total_bits: u64,
    slice_lo: &[u64],
    slice_hi: &[u64],
) -> (code: u8)
    ensures
        code == PARTITION_OK <==> (
            spec_ranges_valid(total_bits, slice_lo@, slice_hi@)
            && spec_all_disjoint(slice_lo@, slice_hi@)
            && spec_sum_lengths(slice_lo@, slice_hi@, slice_lo@.len()) == (total_bits as nat)
        ),
        code == PARTITION_ERR_OVERLAP ==> (
            spec_ranges_valid(total_bits, slice_lo@, slice_hi@)
            && !spec_all_disjoint(slice_lo@, slice_hi@)
        ),
        code == PARTITION_ERR_UNCOVERED ==> (
            spec_ranges_valid(total_bits, slice_lo@, slice_hi@)
            && spec_all_disjoint(slice_lo@, slice_hi@)
            && spec_sum_lengths(slice_lo@, slice_hi@, slice_lo@.len()) != (total_bits as nat)
        ),
{
    let n: usize = slice_lo.len();
    let max_slices: usize = MAX_MERGED_STEPS * MAX_SLICES_PER_STEP;
    if total_bits < 1u64 || total_bits > MAX_TOTAL_BITS || n != slice_hi.len() || n < 1usize || n > max_slices {
        return PARTITION_ERR_INVALID_RANGE;
    }

    let mut i: usize = 0usize;
    let mut sum_bits: u128 = 0u128;
    while i < n
        invariant
            i <= n,
            n == slice_lo@.len() && n == slice_hi@.len(),
            1usize <= n && n <= max_slices,
            max_slices == MAX_MERGED_STEPS * MAX_SLICES_PER_STEP,
            1u64 <= total_bits && total_bits <= MAX_TOTAL_BITS,
            forall|k: int| 0 <= k < (i as int) ==> (slice_lo@[k] < slice_hi@[k] && slice_hi@[k] <= total_bits),
            (sum_bits as nat) == spec_sum_lengths(slice_lo@, slice_hi@, i as nat),
            (sum_bits as nat) <= (i as nat) * (MAX_TOTAL_BITS as nat),
        decreases n - i,
    {
        let lo: u64 = slice_lo[i];
        let hi: u64 = slice_hi[i];
        if lo >= hi || hi > total_bits {
            return PARTITION_ERR_INVALID_RANGE;
        }
        let width: u64 = hi - lo;
        proof {
            assert((sum_bits as nat) + (width as nat) <= ((i + 1) as nat) * (MAX_TOTAL_BITS as nat))
                by (nonlinear_arith)
                requires
                    (sum_bits as nat) <= (i as nat) * (MAX_TOTAL_BITS as nat),
                    width <= MAX_TOTAL_BITS;
            assert(((i + 1) as nat) * (MAX_TOTAL_BITS as nat) <= (max_slices as nat) * (MAX_TOTAL_BITS as nat))
                by (nonlinear_arith)
                requires
                    i < n,
                    n <= max_slices,
                    max_slices == 65_536usize * 64usize,
                    MAX_TOTAL_BITS == 1_048_576u64;
        }
        sum_bits = sum_bits + (width as u128);
        i = i + 1usize;
    }

    let mut a: usize = 0usize;
    while a < n
        invariant
            a <= n,
            n == slice_lo@.len() && n == slice_hi@.len(),
            spec_ranges_valid(total_bits, slice_lo@, slice_hi@),
            forall|p: int, q: int|
                0 <= p < (a as int) && p < q && q < (n as int) ==>
                    spec_pair_disjoint(slice_lo@[p], slice_hi@[p], slice_lo@[q], slice_hi@[q]),
        decreases n - a,
    {
        let lo_a: u64 = slice_lo[a];
        let hi_a: u64 = slice_hi[a];
        let mut b: usize = a + 1usize;
        while b < n
            invariant
                a < n && a < b && b <= n,
                n == slice_lo@.len() && n == slice_hi@.len(),
                lo_a == slice_lo@[a as int] && hi_a == slice_hi@[a as int],
                spec_ranges_valid(total_bits, slice_lo@, slice_hi@),
                forall|p: int, q: int|
                    0 <= p < (a as int) && p < q && q < (n as int) ==>
                        spec_pair_disjoint(slice_lo@[p], slice_hi@[p], slice_lo@[q], slice_hi@[q]),
                forall|q: int|
                    #![auto]
                    (a as int) < q && q < (b as int) ==>
                        spec_pair_disjoint(slice_lo@[a as int], slice_hi@[a as int], slice_lo@[q], slice_hi@[q]),
            decreases n - b,
        {
            let lo_b: u64 = slice_lo[b];
            let hi_b: u64 = slice_hi[b];
            if !(hi_a <= lo_b || hi_b <= lo_a) {
                proof {
                    assert(!spec_pair_disjoint(
                        slice_lo@[a as int],
                        slice_hi@[a as int],
                        slice_lo@[b as int],
                        slice_hi@[b as int],
                    ));
                }
                return PARTITION_ERR_OVERLAP;
            }
            b = b + 1usize;
        }
        a = a + 1usize;
    }

    proof {
        assert forall|p: int, q: int|
            0 <= p < (n as int) && 0 <= q < (n as int) && p != q
            implies spec_pair_disjoint(slice_lo@[p], slice_hi@[p], slice_lo@[q], slice_hi@[q])
        by {
            if p < q {
                assert(spec_pair_disjoint(slice_lo@[p], slice_hi@[p], slice_lo@[q], slice_hi@[q]));
            } else {
                assert(spec_pair_disjoint(slice_lo@[q], slice_hi@[q], slice_lo@[p], slice_hi@[p]));
            }
        };
    }

    if sum_bits != (total_bits as u128) {
        return PARTITION_ERR_UNCOVERED;
    }
    PARTITION_OK
}

// ============================================================================
// 2. Measurement Discipline, Non-Aliasing & Live Cleanliness
// ============================================================================

/// 2. Full merged-window admissibility verification:
///    - measurement: refuses `REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP` under `under_coherent_control || under_adjoint`.
///    - range: enforces `1 <= register_id <= max_register_id <= MAX_REGISTER_ID` for ALL target
///      and slice registers with ZERO silent clamping (`LIVENESS_ERR_REG_ID_RANGE`).
///    - aliasing: refuses `slice_reg_ids[k] == step_target_regs[s]` AND any prior-target
///      aliasing `slice_reg_ids[k] == step_target_regs[p]` for `p < s` (`LIVENESS_ERR_REGISTER_ALIAS`).
///    - cleanliness state machine: refuses reusing a target register at step `j` with
///      `step_req_clean_before[j] == true` when its live cleanliness state is dirty (`LIVENESS_ERR_DIRTY_REUSE`).
///    - final clean exit: under `under_coherent_control || under_adjoint`, every touched
///      register must exit clean at step `n` (`LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL`).
pub fn merged_window_liveness_and_aliasing_check(
    step_target_regs: &[u64],
    step_redef_modes: &[u8],
    step_req_clean_before: &[bool],
    step_leaves_clean_after: &[bool],
    step_slice_counts: &[u64],
    slice_reg_ids: &[u64],
    max_register_id: u64,
    under_coherent_control: bool,
    under_adjoint: bool,
) -> (code: u8)
    ensures
        code == LIVENESS_OK <==> (
            step_target_regs@.len() >= 1
            && step_target_regs@.len() <= MAX_MERGED_STEPS
            && step_target_regs@.len() == step_redef_modes@.len()
            && step_target_regs@.len() == step_req_clean_before@.len()
            && step_target_regs@.len() == step_leaves_clean_after@.len()
            && step_target_regs@.len() == step_slice_counts@.len()
            && 1u64 <= max_register_id
            && max_register_id <= MAX_REGISTER_ID
            && spec_step_counts_valid(step_slice_counts@, slice_reg_ids@.len())
            && spec_no_meas_under_coherent(step_redef_modes@, under_coherent_control || under_adjoint)
            && spec_regs_in_range(step_target_regs@, slice_reg_ids@, max_register_id)
            && spec_slices_non_aliasing(
                step_slice_counts@,
                slice_reg_ids@,
                step_target_regs@,
                under_adjoint,
            )
            && spec_clean_before_all_steps(step_target_regs@, step_req_clean_before@, step_leaves_clean_after@)
            && spec_final_clean_under_coherent(
                step_target_regs@,
                step_leaves_clean_after@,
                under_coherent_control || under_adjoint,
            )
        ),
        (code == LIVENESS_OK && (under_coherent_control || under_adjoint)) ==> (
            forall|r: u64|
                spec_reg_clean_after(step_target_regs@, step_leaves_clean_after@, r, step_target_regs@.len())
        ),
{
    let n: usize = step_target_regs.len();
    if n < 1usize
        || n > MAX_MERGED_STEPS
        || n != step_redef_modes.len()
        || n != step_req_clean_before.len()
        || n != step_leaves_clean_after.len()
        || n != step_slice_counts.len()
        || max_register_id < 1u64
        || max_register_id > MAX_REGISTER_ID
    {
        return LIVENESS_ERR_INVALID_INPUT;
    }

    // Validate step_slice_counts and total slice count.
    let mut i0: usize = 0usize;
    let mut total_slices: usize = 0usize;
    while i0 < n
        invariant
            i0 <= n,
            n <= MAX_MERGED_STEPS,
            n == step_slice_counts@.len(),
            (total_slices as nat) == spec_sum_u64_prefix(step_slice_counts@, i0 as nat),
            total_slices <= i0 * MAX_SLICES_PER_STEP,
            forall|s: int| 0 <= s < (i0 as int) ==> (
                1u64 <= step_slice_counts@[s]
                && (step_slice_counts@[s] as nat) <= (MAX_SLICES_PER_STEP as nat)
            ),
        decreases n - i0,
    {
        let cnt: u64 = step_slice_counts[i0];
        if cnt < 1u64 || cnt > (MAX_SLICES_PER_STEP as u64) {
            return LIVENESS_ERR_INVALID_INPUT;
        }
        proof {
            assert((total_slices as nat) + (cnt as nat) <= ((i0 + 1) as nat) * (MAX_SLICES_PER_STEP as nat))
                by (nonlinear_arith)
                requires
                    total_slices <= i0 * MAX_SLICES_PER_STEP,
                    (cnt as nat) <= (MAX_SLICES_PER_STEP as nat);
            assert(((i0 + 1) as nat) * (MAX_SLICES_PER_STEP as nat) <= (MAX_MERGED_STEPS as nat) * (MAX_SLICES_PER_STEP as nat))
                by (nonlinear_arith)
                requires i0 < n, n <= MAX_MERGED_STEPS;
        }
        total_slices = total_slices + (cnt as usize);
        i0 = i0 + 1usize;
    }
    if total_slices != slice_reg_ids.len() {
        return LIVENESS_ERR_INVALID_INPUT;
    }

    // Measurement discipline: coherent-control / adjoint propagation.
    let coherent_ctx: bool = under_coherent_control || under_adjoint;
    let mut i1: usize = 0usize;
    while i1 < n
        invariant
            i1 <= n,
            n == step_redef_modes@.len(),
            coherent_ctx == (under_coherent_control || under_adjoint),
            forall|k: int| 0 <= k < (i1 as int) ==> (
                step_redef_modes@[k] <= REDEF_ANF_REDEF
                && !(coherent_ctx && step_redef_modes@[k] == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP)
            ),
        decreases n - i1,
    {
        let m: u8 = step_redef_modes[i1];
        if m > REDEF_ANF_REDEF {
            return LIVENESS_ERR_INVALID_INPUT;
        }
        if coherent_ctx && m == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP {
            return LIVENESS_ERR_MEASURE_UNDER_CONTROL;
        }
        i1 = i1 + 1usize;
    }

    // liveness: strict register-ID range check (zero silent clamping).
    let mut i2: usize = 0usize;
    while i2 < n
        invariant
            i2 <= n,
            n == step_target_regs@.len(),
            forall|k: int| 0 <= k < (i2 as int) ==> (
                1u64 <= step_target_regs@[k] && step_target_regs@[k] <= max_register_id
            ),
        decreases n - i2,
    {
        let r: u64 = step_target_regs[i2];
        if r < 1u64 || r > max_register_id {
            return LIVENESS_ERR_REG_ID_RANGE;
        }
        i2 = i2 + 1usize;
    }

    let n_slices: usize = slice_reg_ids.len();
    let mut k0: usize = 0usize;
    while k0 < n_slices
        invariant
            k0 <= n_slices,
            n_slices == slice_reg_ids@.len(),
            forall|k: int| 0 <= k < (k0 as int) ==> (
                1u64 <= slice_reg_ids@[k] && slice_reg_ids@[k] <= max_register_id
            ),
        decreases n_slices - k0,
    {
        let sr: u64 = slice_reg_ids[k0];
        if sr < 1u64 || sr > max_register_id {
            return LIVENESS_ERR_REG_ID_RANGE;
        }
        k0 = k0 + 1usize;
    }

    // liveness: O(n + total_slices + max_register_id) strict non-aliasing via bounded register tables
    // (current target, all prior targets p < s, AND all future targets p > s when under_adjoint).
    let table_len: usize = (max_register_id as usize) + 1usize;
    let mut seen_prior_target: Vec<bool> = Vec::new();
    let mut all_target: Vec<bool> = Vec::new();
    let mut reg_clean: Vec<bool> = Vec::new();
    let mut t_init: usize = 0usize;
    while t_init < table_len
        invariant
            t_init <= table_len,
            table_len == (max_register_id as usize) + 1usize,
            max_register_id <= MAX_REGISTER_ID,
            seen_prior_target@.len() == t_init,
            all_target@.len() == t_init,
            reg_clean@.len() == t_init,
            forall|r: int| 0 <= r < (t_init as int) ==> !seen_prior_target@[r],
            forall|r: int| 0 <= r < (t_init as int) ==> !all_target@[r],
            forall|r: int| 0 <= r < (t_init as int) ==> reg_clean@[r],
        decreases table_len - t_init,
    {
        seen_prior_target.push(false);
        all_target.push(false);
        reg_clean.push(true);
        t_init = t_init + 1usize;
    }

    if under_adjoint {
        let mut t_all: usize = 0usize;
        while t_all < n
            invariant
                t_all <= n,
                n == step_target_regs@.len(),
                1u64 <= max_register_id && max_register_id <= MAX_REGISTER_ID,
                (table_len as int) == (max_register_id as int) + 1,
                all_target@.len() == table_len,
                forall|k: int| 0 <= k < (n as int) ==> (
                    1u64 <= step_target_regs@[k] && step_target_regs@[k] <= max_register_id
                ),
                forall|r: int| 0 <= r < (table_len as int) ==> (
                    all_target@[r] <==> exists|p: int| 0 <= p < (t_all as int) && (step_target_regs@[p] as int) == r
                ),
            decreases n - t_all,
        {
            let tr: usize = step_target_regs[t_all] as usize;
            all_target.set(tr, true);
            proof {
                assert forall|r: int| 0 <= r < (table_len as int) implies (
                    all_target@[r] <==> exists|p: int| 0 <= p < ((t_all + 1) as int) && (step_target_regs@[p] as int) == r
                ) by {
                    if r == (tr as int) {
                        assert(0 <= (t_all as int) && (t_all as int) < ((t_all + 1) as int)
                            && (step_target_regs@[t_all as int] as int) == r);
                    } else {
                        if exists|p: int| 0 <= p < ((t_all + 1) as int) && (step_target_regs@[p] as int) == r {
                            let p = choose|p: int| 0 <= p < ((t_all + 1) as int) && (step_target_regs@[p] as int) == r;
                            assert(p < (t_all as int));
                        }
                    }
                };
            }
            t_all = t_all + 1usize;
        }
    }

    let mut s: usize = 0usize;
    let mut off: usize = 0usize;
    while s < n
        invariant
            s <= n,
            n == step_target_regs@.len() && n == step_slice_counts@.len(),
            n_slices == slice_reg_ids@.len(),
            1u64 <= max_register_id && max_register_id <= MAX_REGISTER_ID,
            (table_len as int) == (max_register_id as int) + 1,
            seen_prior_target@.len() == table_len,
            all_target@.len() == table_len,
            spec_step_counts_valid(step_slice_counts@, slice_reg_ids@.len()),
            (off as nat) == spec_sum_u64_prefix(step_slice_counts@, s as nat),
            off <= n_slices,
            forall|k: int| 0 <= k < (n as int) ==> (
                1u64 <= step_target_regs@[k] && step_target_regs@[k] <= max_register_id
            ),
            forall|k: int| 0 <= k < (n_slices as int) ==> (
                1u64 <= slice_reg_ids@[k] && slice_reg_ids@[k] <= max_register_id
            ),
            forall|r: int| 0 <= r < (table_len as int) ==> (
                seen_prior_target@[r] <==> exists|p: int| 0 <= p < (s as int) && (step_target_regs@[p] as int) == r
            ),
            under_adjoint ==> (forall|r: int| 0 <= r < (table_len as int) ==> (
                all_target@[r] <==> exists|p: int| 0 <= p < (n as int) && (step_target_regs@[p] as int) == r
            )),
            forall|si: int|
                0 <= si < (s as int) ==>
                    #[trigger] spec_step_slices_non_aliasing(
                        spec_sum_u64_prefix(step_slice_counts@, si as nat) as int,
                        spec_sum_u64_prefix(step_slice_counts@, (si + 1) as nat) as int,
                        si,
                        slice_reg_ids@,
                        step_target_regs@,
                        under_adjoint,
                    ),
        decreases n - s,
    {
        let cnt: usize = step_slice_counts[s] as usize;
        proof {
            assert(spec_sum_u64_prefix(step_slice_counts@, (s + 1) as nat) <= (n_slices as nat)) by {
                lemma_prefix_sum_le_total(step_slice_counts@, (s + 1) as nat);
            };
        }
        let end: usize = off + cnt;
        let mut k: usize = off;
        while k < end
            invariant
                s < n,
                n == step_target_regs@.len() && n == step_slice_counts@.len(),
                n_slices == slice_reg_ids@.len(),
                1u64 <= max_register_id && max_register_id <= MAX_REGISTER_ID,
                (table_len as int) == (max_register_id as int) + 1,
                seen_prior_target@.len() == table_len,
                all_target@.len() == table_len,
                spec_step_counts_valid(step_slice_counts@, slice_reg_ids@.len()),
                (off as nat) == spec_sum_u64_prefix(step_slice_counts@, s as nat),
                (end as nat) == spec_sum_u64_prefix(step_slice_counts@, (s + 1) as nat),
                off <= k && k <= end && end <= n_slices,
                forall|ki: int| 0 <= ki < (n_slices as int) ==> (
                    1u64 <= slice_reg_ids@[ki] && slice_reg_ids@[ki] <= max_register_id
                ),
                forall|r: int| 0 <= r < (table_len as int) ==> (
                    seen_prior_target@[r] <==> exists|p: int| 0 <= p < (s as int) && (step_target_regs@[p] as int) == r
                ),
                under_adjoint ==> (forall|r: int| 0 <= r < (table_len as int) ==> (
                    all_target@[r] <==> exists|p: int| 0 <= p < (n as int) && (step_target_regs@[p] as int) == r
                )),
                forall|si: int|
                    0 <= si < (s as int) ==>
                        #[trigger] spec_step_slices_non_aliasing(
                            spec_sum_u64_prefix(step_slice_counts@, si as nat) as int,
                            spec_sum_u64_prefix(step_slice_counts@, (si + 1) as nat) as int,
                            si,
                            slice_reg_ids@,
                            step_target_regs@,
                            under_adjoint,
                        ),
                forall|ki: int, pi: int|
                    (off as int) <= ki && ki < (k as int) && 0 <= pi && pi < (n as int)
                        && (under_adjoint || pi <= (s as int))
                        ==> slice_reg_ids@[ki] != step_target_regs@[pi],
            decreases end - k,
        {
            let sreg: u64 = slice_reg_ids[k];
            let sreg_idx: usize = sreg as usize;
            // Check current target register explicitly (p == s).
            if sreg == step_target_regs[s] {
                proof {
                    assert(!spec_step_slices_non_aliasing(
                        spec_sum_u64_prefix(step_slice_counts@, s as nat) as int,
                        spec_sum_u64_prefix(step_slice_counts@, (s + 1) as nat) as int,
                        s as int,
                        slice_reg_ids@,
                        step_target_regs@,
                        under_adjoint,
                    ));
                }
                return LIVENESS_ERR_REGISTER_ALIAS;
            }
            // O(1) check against all prior target registers p < s.
            if seen_prior_target[sreg_idx] {
                proof {
                    let p = choose|p: int| 0 <= p < (s as int) && (step_target_regs@[p] as int) == (sreg_idx as int);
                    assert(slice_reg_ids@[k as int] == step_target_regs@[p]);
                    assert(!spec_step_slices_non_aliasing(
                        spec_sum_u64_prefix(step_slice_counts@, s as nat) as int,
                        spec_sum_u64_prefix(step_slice_counts@, (s + 1) as nat) as int,
                        s as int,
                        slice_reg_ids@,
                        step_target_regs@,
                        under_adjoint,
                    ));
                }
                return LIVENESS_ERR_REGISTER_ALIAS;
            }
            // Under unitary adjoint (reverse execution n-1 -> 0), O(1) check against all future targets q > s.
            if under_adjoint && all_target[sreg_idx] {
                proof {
                    let q = choose|q: int| 0 <= q < (n as int) && (step_target_regs@[q] as int) == (sreg_idx as int);
                    assert(slice_reg_ids@[k as int] == step_target_regs@[q]);
                    assert(!spec_step_slices_non_aliasing(
                        spec_sum_u64_prefix(step_slice_counts@, s as nat) as int,
                        spec_sum_u64_prefix(step_slice_counts@, (s + 1) as nat) as int,
                        s as int,
                        slice_reg_ids@,
                        step_target_regs@,
                        under_adjoint,
                    ));
                }
                return LIVENESS_ERR_REGISTER_ALIAS;
            }
            k = k + 1usize;
        }
        proof {
            assert(spec_step_slices_non_aliasing(
                spec_sum_u64_prefix(step_slice_counts@, s as nat) as int,
                spec_sum_u64_prefix(step_slice_counts@, (s + 1) as nat) as int,
                s as int,
                slice_reg_ids@,
                step_target_regs@,
                under_adjoint,
            ));
        }
        let tr_s: usize = step_target_regs[s] as usize;
        seen_prior_target.set(tr_s, true);
        proof {
            assert forall|r: int| 0 <= r < (table_len as int) implies (
                seen_prior_target@[r] <==> exists|p: int| 0 <= p < ((s + 1) as int) && (step_target_regs@[p] as int) == r
            ) by {
                if r == (tr_s as int) {
                    assert(0 <= (s as int) && (s as int) < ((s + 1) as int)
                        && (step_target_regs@[s as int] as int) == r);
                } else {
                    if exists|p: int| 0 <= p < ((s + 1) as int) && (step_target_regs@[p] as int) == r {
                        let p = choose|p: int| 0 <= p < ((s + 1) as int) && (step_target_regs@[p] as int) == r;
                        assert(p < (s as int));
                    }
                }
            };
        }
        off = end;
        s = s + 1usize;
    }

    // liveness: O(n) live per-register cleanliness state machine.
    let mut j: usize = 0usize;
    while j < n
        invariant
            j <= n,
            n == step_target_regs@.len()
                && n == step_req_clean_before@.len()
                && n == step_leaves_clean_after@.len(),
            1u64 <= max_register_id && max_register_id <= MAX_REGISTER_ID,
            (table_len as int) == (max_register_id as int) + 1,
            reg_clean@.len() == table_len,
            forall|k: int| 0 <= k < (n as int) ==> (
                1u64 <= step_target_regs@[k] && step_target_regs@[k] <= max_register_id
            ),
            forall|r: int| 1 <= r && r <= (max_register_id as int) ==> (
                reg_clean@[r] == spec_reg_clean_after(
                    step_target_regs@,
                    step_leaves_clean_after@,
                    r as u64,
                    j as nat,
                )
            ),
            forall|ji: int|
                #![auto]
                0 <= ji < (j as int) && step_req_clean_before@[ji] ==>
                    spec_reg_clean_after(step_target_regs@, step_leaves_clean_after@, step_target_regs@[ji], ji as nat),
        decreases n - j,
    {
        let tr_u64: u64 = step_target_regs[j];
        let tr_j: usize = tr_u64 as usize;
        if step_req_clean_before[j] {
            let clean_before: bool = reg_clean[tr_j];
            if !clean_before {
                return LIVENESS_ERR_DIRTY_REUSE;
            }
        }
        reg_clean.set(tr_j, step_leaves_clean_after[j]);
        proof {
            assert forall|r: int| 1 <= r && r <= (max_register_id as int) implies (
                reg_clean@[r] == spec_reg_clean_after(
                    step_target_regs@,
                    step_leaves_clean_after@,
                    r as u64,
                    (j + 1) as nat,
                )
            ) by {
                if r == (tr_j as int) {
                    assert((r as u64) == tr_u64);
                } else {
                    assert((r as u64) != tr_u64);
                }
            };
        }
        j = j + 1usize;
    }

    // liveness: O(n) final clean exit under coherent control or adjoint.
    if coherent_ctx {
        let mut f: usize = 0usize;
        while f < n
            invariant
                f <= n,
                n == step_target_regs@.len() && n == step_leaves_clean_after@.len(),
                1u64 <= max_register_id && max_register_id <= MAX_REGISTER_ID,
                (table_len as int) == (max_register_id as int) + 1,
                reg_clean@.len() == table_len,
                coherent_ctx,
                coherent_ctx == (under_coherent_control || under_adjoint),
                forall|k: int| 0 <= k < (n as int) ==> (
                    1u64 <= step_target_regs@[k] && step_target_regs@[k] <= max_register_id
                ),
                forall|r: int| 1 <= r && r <= (max_register_id as int) ==> (
                    reg_clean@[r] == spec_reg_clean_after(
                        step_target_regs@,
                        step_leaves_clean_after@,
                        r as u64,
                        n as nat,
                    )
                ),
                forall|fi: int|
                    #![auto]
                    0 <= fi < (f as int) ==>
                        spec_reg_clean_after(
                            step_target_regs@,
                            step_leaves_clean_after@,
                            step_target_regs@[fi],
                            n as nat,
                        ),
            decreases n - f,
        {
            let rf_u64: u64 = step_target_regs[f];
            let clean_end: bool = reg_clean[rf_u64 as usize];
            if !clean_end {
                return LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL;
            }
            proof {
                assert(((rf_u64 as int) as u64) == rf_u64);
                assert(reg_clean@[rf_u64 as int] == spec_reg_clean_after(
                    step_target_regs@,
                    step_leaves_clean_after@,
                    rf_u64,
                    n as nat,
                ));
            }
            f = f + 1usize;
        }
        proof {
            assert forall|r: u64|
                spec_reg_clean_after(step_target_regs@, step_leaves_clean_after@, r, step_target_regs@.len())
            by {
                if exists|idx: int| 0 <= idx < (n as int) && step_target_regs@[idx] == r {
                    let idx = choose|idx: int| 0 <= idx < (n as int) && step_target_regs@[idx] == r;
                    assert(step_target_regs@[idx] == r);
                } else {
                    lemma_reg_clean_untouched_is_true(
                        step_target_regs@,
                        step_leaves_clean_after@,
                        r,
                        n as nat,
                    );
                }
            };
        }
    }

    LIVENESS_OK
}

proof fn lemma_prefix_sum_le_total(xs: Seq<u64>, k: nat)
    requires
        k <= xs.len(),
    ensures
        spec_sum_u64_prefix(xs, k) <= spec_sum_u64_prefix(xs, xs.len()),
    decreases xs.len() - k,
{
    if k < xs.len() {
        lemma_prefix_sum_le_total(xs, k + 1nat);
    }
}

// 4. Exact Per-Step & Schedule Peak-Live Q + Redefinition AND/Rot Costing
// ============================================================================

/// 3b. THE unary-iteration pricer: one table load over an `a`-bit address, as the
///    circuit is built. Babbush et al. unary iteration splits the top address bit with
///    one Clifford X (no ancilla, no AND), so the tree has `2^a - 2` AND nodes over a
///    path of `a - 1` ancillas, and nothing else. Its Gidney ANDs are uncomputed by
///    measuring the tree's own ancilla and fixing a Clifford, which is admissible under
///    coherent control: the loaded table is never what is measured.
///
///    - `erase_by_reload = false`: the load alone, `2^a - 2` AND pairs;
///    - `erase_by_reload = true`: the load, then the same load again to XOR the table
///      back out of its register -- `2^(a+1) - 4` AND pairs.
///
///    Every unary iteration a merged-window count contains goes through this function
///    (the load, the coherent erase, and the high half of the measured fixup), so one
///    concept has one pricer. The `unary_shared` family is the same circuit.
pub fn unary_iteration_ands(addr_bits: u64, erase_by_reload: bool) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1u64 <= addr_bits && addr_bits <= MAX_TABLE_IN_BITS),
        out.is_some() ==> (
            (!erase_by_reload ==> (out.unwrap() as nat) == ((pow2(addr_bits as nat) - 2) as nat))
            && (erase_by_reload ==> (out.unwrap() as nat)
                == 2nat * ((pow2(addr_bits as nat) - 2) as nat))
        ),
{
    if addr_bits < 1u64 || addr_bits > MAX_TABLE_IN_BITS {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(addr_bits);
        lemma_pow2_mono(addr_bits as nat, 27nat);
        assert(pow2(27) == 134_217_728nat) by (compute_only);
        assert(pow2(1) == 2nat) by (compute_only);
        lemma_pow2_mono(1nat, addr_bits as nat);
    }
    let tree: u64 = (1u64 << addr_bits) - 2u64;
    if erase_by_reload {
        Some(2u64 * tree)
    } else {
        Some(tree)
    }
}

/// 3b'. The one-hot register pricer: all `2^a` one-hot lines of an `a`-bit address held
///    at once. Each line is split by one AND into its `bit = 1` child and the parent
///    becomes its `bit = 0` child for free; the first split is two Clifford copies of the
///    top bit, so the register costs `2^a - 2` AND pairs and occupies `2^a` qubits.
pub fn one_hot_register_ands(addr_bits: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1u64 <= addr_bits && addr_bits <= MAX_TABLE_IN_BITS),
        out.is_some() ==> (out.unwrap() as nat) == ((pow2(addr_bits as nat) - 2) as nat),
{
    if addr_bits < 1u64 || addr_bits > MAX_TABLE_IN_BITS {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(addr_bits);
        lemma_pow2_mono(addr_bits as nat, 27nat);
        assert(pow2(27) == 134_217_728nat) by (compute_only);
        assert(pow2(1) == 2nat) by (compute_only);
        lemma_pow2_mono(1nat, addr_bits as nat);
    }
    Some((1u64 << addr_bits) - 2u64)
}

/// The qubits that one-hot register occupies: `2^a`.
pub fn one_hot_register_q(addr_bits: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1u64 <= addr_bits && addr_bits <= MAX_TABLE_IN_BITS),
        out.is_some() ==> (out.unwrap() as nat) == pow2(addr_bits as nat),
{
    if addr_bits < 1u64 || addr_bits > MAX_TABLE_IN_BITS {
        return None;
    }
    proof {
        lemma_shift_u64_eq_pow2(addr_bits);
        lemma_pow2_mono(addr_bits as nat, 27nat);
        assert(pow2(27) == 134_217_728nat) by (compute_only);
    }
    Some(1u64 << addr_bits)
}

/// 3d. The measured phase fixup of a `c`-bit table, composed of the two pricers above:
///    the low `c/2` bits held one-hot, and a unary iteration over the high `(c+1)/2`
///    bits applying the measured Z pattern to that register. Returns
///    `(and_pairs, workspace_q)`: `2^(c/2) + 2^((c+1)/2) - 4` AND pairs, and
///    `2^(c/2) + (c+1)/2 - 1` qubits beside the address.
pub fn measured_fixup_cost(table_width_in: u64) -> (out: Option<(u64, u64)>)
    ensures
        out.is_some() <==> (2u64 <= table_width_in && table_width_in <= MAX_TABLE_IN_BITS),
        out.is_some() ==> (
            (out.unwrap().0 as nat)
                == ((pow2(((table_width_in as nat) / 2nat))
                    + pow2((((table_width_in as nat) + 1nat) / 2nat)) - 4) as nat)
            && (out.unwrap().1 as nat)
                == (pow2(((table_width_in as nat) / 2nat))
                    + (((table_width_in as nat) + 1nat) / 2nat) - 1) as nat
        ),
{
    if table_width_in < 2u64 || table_width_in > MAX_TABLE_IN_BITS {
        return None;
    }
    let lo: u64 = table_width_in / 2u64;
    let hi: u64 = (table_width_in + 1u64) / 2u64;
    proof {
        assert(pow2(1) == 2nat) by (compute_only);
        lemma_pow2_mono(1nat, lo as nat);
        lemma_pow2_mono(1nat, hi as nat);
        lemma_pow2_mono(lo as nat, 14nat);
        lemma_pow2_mono(hi as nat, 14nat);
        assert(pow2(14) == 16_384nat) by (compute_only);
    }
    let one_hot: u64 = match one_hot_register_ands(lo) {
        Some(v) => v,
        None => return None,
    };
    let high: u64 = match unary_iteration_ands(hi, false) {
        Some(v) => v,
        None => return None,
    };
    let one_hot_q: u64 = match one_hot_register_q(lo) {
        Some(v) => v,
        None => return None,
    };
    let path_q: u64 = match unary_iteration_workspace_q(hi) {
        Some(v) => v,
        None => return None,
    };
    Some((one_hot + high, one_hot_q + path_q))
}

/// 3c. The ancilla peak of that same iteration: the path, `a - 1` qubits.
pub fn unary_iteration_workspace_q(addr_bits: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (1u64 <= addr_bits && addr_bits <= MAX_TABLE_IN_BITS),
        out.is_some() ==> (out.unwrap() as nat) == ((addr_bits - 1u64) as nat),
{
    if addr_bits < 1u64 || addr_bits > MAX_TABLE_IN_BITS {
        return None;
    }
    Some(addr_bits - 1u64)
}

/// 4. Exact per-step merged-window table-redefinition cost, fail-closed on measurement.
///    Every count is the AND count of the circuit the step builds.
///    Returns `Some((redef_and_pairs, redef_rotations, step_workspace_qubits))`.
///    - `REDEF_COHERENT_QROM` (0): one unary-iteration table load (`2^w_in - 2` AND pairs)
///      and its coherent inverse: `2 * (2^w_in - 2)` AND pairs, `0` rots,
///      `(w_in - 1) + w_out` workspace Q (the iteration scratch and the table register).
///    - `REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP` (1): the same load (`2^w_in - 2`) erased by a
///      measured unlookup whose phase fixup holds the low half of the address one-hot
///      (`2^(w_in/2)` qubits, `2^(w_in/2) - 2` ANDs) and iterates the high half over it
///      (`2^((w_in+1)/2) - 2` ANDs), so `2^(w_in/2) + 2^((w_in+1)/2) - 4` AND pairs and
///      `0` rots. Its workspace is the LARGER of the load's `(w_in - 1) + w_out` and the
///      fixup's `2^(w_in/2) + (w_in + 1)/2 - 1`, since the table register is measured out
///      before the fixup runs. Needs `w_in >= 2`, refused under coherent control or the
///      adjoint.
///    - `REDEF_ANF_REDEF` (2): `(if clean { 2 } else { 1 }) * anf_and_nodes` AND pairs,
///      `0` rots, `anf_and_nodes + w_out` workspace Q.
pub fn merged_window_step_redef_cost(
    redef_mode: u8,
    table_width_in: u64,
    table_width_out: u64,
    anf_and_nodes: u64,
    anf_clean_uncompute: bool,
    under_coherent_control: bool,
    under_adjoint: bool,
) -> (out: Option<(u64, u64, u64)>)
    ensures
        out.is_some() <==> (
            redef_mode <= REDEF_ANF_REDEF
            && !((under_coherent_control || under_adjoint)
                && redef_mode == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP)
            && !((under_coherent_control || under_adjoint)
                && redef_mode == REDEF_ANF_REDEF
                && !anf_clean_uncompute)
            && (if redef_mode == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP { 2u64 } else { 1u64 }) <= table_width_in
            && table_width_in <= (if redef_mode == REDEF_ANF_REDEF { MAX_ANF_TABLE_IN_BITS } else { MAX_TABLE_IN_BITS })
            && 1u64 <= table_width_out && table_width_out <= MAX_TABLE_OUT_BITS
            && anf_and_nodes <= MAX_ANF_AND_NODES
        ),
        out.is_some() ==> (
            out.unwrap().1 == 0u64
            && (redef_mode == REDEF_COHERENT_QROM ==> (
                (out.unwrap().0 as nat) == 2nat * ((pow2(table_width_in as nat) - 2) as nat)
                && (out.unwrap().2 as nat) == ((table_width_in - 1u64) as nat) + (table_width_out as nat)
            ))
            && (redef_mode == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP ==> (
                (out.unwrap().0 as nat) == ((pow2(table_width_in as nat) - 2) as nat)
                    + ((pow2(((table_width_in as nat) / 2nat))
                        + pow2((((table_width_in as nat) + 1nat) / 2nat)) - 4) as nat)
                // the workspace is the larger of the load's and the fixup's, exactly
                && (out.unwrap().2 as nat) >= ((table_width_in - 1u64) as nat) + (table_width_out as nat)
                && (out.unwrap().2 as nat)
                    >= (pow2(((table_width_in as nat) / 2nat))
                        + (((table_width_in as nat) + 1nat) / 2nat) - 1) as nat
                && ((out.unwrap().2 as nat) == ((table_width_in - 1u64) as nat) + (table_width_out as nat)
                    || (out.unwrap().2 as nat)
                        == (pow2(((table_width_in as nat) / 2nat))
                            + (((table_width_in as nat) + 1nat) / 2nat) - 1) as nat)
            ))
            && (redef_mode == REDEF_ANF_REDEF ==> (
                (out.unwrap().0 as nat) == (if anf_clean_uncompute { 2nat } else { 1nat }) * (anf_and_nodes as nat)
                && (out.unwrap().2 as nat) == (anf_and_nodes as nat) + (table_width_out as nat)
            ))
        ),
{
    let max_table_in: u64 = if redef_mode == REDEF_ANF_REDEF {
        MAX_ANF_TABLE_IN_BITS
    } else {
        MAX_TABLE_IN_BITS
    };
    let min_table_in: u64 = if redef_mode == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP {
        2u64
    } else {
        1u64
    };
    if redef_mode > REDEF_ANF_REDEF
        || table_width_in < min_table_in
        || table_width_in > max_table_in
        || table_width_out < 1u64
        || table_width_out > MAX_TABLE_OUT_BITS
        || anf_and_nodes > MAX_ANF_AND_NODES
    {
        return None;
    }
    if (under_coherent_control || under_adjoint)
        && redef_mode == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP
    {
        return None;
    }
    if (under_coherent_control || under_adjoint)
        && redef_mode == REDEF_ANF_REDEF
        && !anf_clean_uncompute
    {
        return None;
    }
    if redef_mode == REDEF_COHERENT_QROM {
        // the one unary-iteration pricer: the load and the load again to erase
        let ands: u64 = match unary_iteration_ands(table_width_in, true) {
            Some(v) => v,
            None => return None,
        };
        let path: u64 = match unary_iteration_workspace_q(table_width_in) {
            Some(v) => v,
            None => return None,
        };
        let ws: u64 = path + table_width_out;
        Some((ands, 0u64, ws))
    } else if redef_mode == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP {
        proof {
            // bounds only: every count below comes from a pricer's ensures
            lemma_pow2_mono(table_width_in as nat, 27nat);
            lemma_pow2_mono((table_width_in as nat) / 2nat, 14nat);
            lemma_pow2_mono(((table_width_in as nat) + 1nat) / 2nat, 14nat);
            assert(pow2(27) == 134_217_728nat) by (compute_only);
            assert(pow2(14) == 16_384nat) by (compute_only);
        }
        // the same pricer again: one load, nothing reloaded
        let lookup_ands: u64 = match unary_iteration_ands(table_width_in, false) {
            Some(v) => v,
            None => return None,
        };
        // and the fixup, composed of the one-hot and unary-iteration pricers
        let (fixup_ands, fixup_ws) = match measured_fixup_cost(table_width_in) {
            Some(v) => v,
            None => return None,
        };
        // the table register is measured out before the fixup runs, so the two
        // workspaces never coexist: the step holds the larger of them
        let load_ws: u64 = (table_width_in - 1u64) + table_width_out;
        let ws: u64 = if load_ws >= fixup_ws { load_ws } else { fixup_ws };
        proof {
            assert(pow2(1) == 2nat) by (compute_only);
            lemma_pow2_mono(1nat, table_width_in as nat);
            lemma_pow2_mono(1nat, (table_width_in as nat) / 2nat);
            lemma_pow2_mono(1nat, ((table_width_in as nat) + 1nat) / 2nat);
            assert(pow2(table_width_in as nat) <= 134_217_728nat);
            assert(pow2((table_width_in as nat) / 2nat) <= 16_384nat);
            assert(pow2(((table_width_in as nat) + 1nat) / 2nat) <= 16_384nat);
            assert((lookup_ands as int) == (pow2(table_width_in as nat) as int) - 2);
            assert((fixup_ands as int)
                == (pow2((table_width_in as nat) / 2nat) as int)
                    + (pow2(((table_width_in as nat) + 1nat) / 2nat) as int) - 4);
        }
        Some((lookup_ands + fixup_ands, 0u64, ws))
    } else {
        let ands: u64 = if anf_clean_uncompute {
            2u64 * anf_and_nodes
        } else {
            anf_and_nodes
        };
        let ws: u64 = anf_and_nodes + table_width_out;
        Some((ands, 0u64, ws))
    }
}

/// 4b. Exact erase (unlookup) AND count of one merged table of `c = table_width_in` bits:
///    - the coherent inverse of the unary load: `2^c - 2` AND pairs, admissible everywhere;
///    - a measured unlookup: the table register is measured out, and the phase fixup
///      (`measured_fixup_cost`) costs `2^(c/2) + 2^((c+1)/2) - 4` AND pairs; refused
///      fail-closed under coherent control or under the adjoint.
pub fn merged_window_unlookup_ands(
    measured: bool,
    table_width_in: u64,
    under_coherent_control: bool,
    under_adjoint: bool,
) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (
            (if measured { 2u64 } else { 1u64 }) <= table_width_in
            && table_width_in <= MAX_TABLE_IN_BITS
            && !(measured && (under_coherent_control || under_adjoint))
        ),
        out.is_some() ==> (
            (measured ==> (out.unwrap() as nat)
                == ((pow2(((table_width_in as nat) / 2nat))
                    + pow2((((table_width_in as nat) + 1nat) / 2nat)) - 4) as nat))
            && (!measured ==> (out.unwrap() as nat) == ((pow2(table_width_in as nat) - 2) as nat))
        ),
{
    // the measured arm's `c >= 2` floor is the fixup pricer's own
    if measured && (under_coherent_control || under_adjoint) {
        return None;
    }
    if measured {
        // the fixup, from its pricer
        match measured_fixup_cost(table_width_in) {
            Some((ands, _)) => Some(ands),
            None => None,
        }
    } else {
        // erasing coherently is running the same load once more: the one pricer again
        unary_iteration_ands(table_width_in, false)
    }
}

/// 4c. Exact workspace (ancilla peak) of one erase of a `c = table_width_in` bit table,
///    in qubits, beside the address and the table register:
///    - coherent inverse of the unary load: the iteration path, `c - 1` qubits;
///    - measured unlookup: the low half of the address held one-hot (`2^(c/2)` qubits)
///      and the high half's iteration path (`(c+1)/2 - 1` qubits).
pub fn merged_window_unlookup_workspace_q(measured: bool, table_width_in: u64) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (
            (if measured { 2u64 } else { 1u64 }) <= table_width_in
            && table_width_in <= MAX_TABLE_IN_BITS
        ),
        out.is_some() ==> (
            (measured ==> (out.unwrap() as nat)
                == (pow2(((table_width_in as nat) / 2nat))
                    + (((table_width_in as nat) + 1nat) / 2nat) - 1) as nat)
            && (!measured ==> (out.unwrap() as nat) == ((table_width_in - 1u64) as nat))
        ),
{
    // both arms' width bounds are their pricers' own
    if measured {
        match measured_fixup_cost(table_width_in) {
            Some((_, ws)) => Some(ws),
            None => None,
        }
    } else {
        unary_iteration_workspace_q(table_width_in)
    }
}

/// 4d. Live qubits of one erase, under the exact basis: the address, the table register
///    being erased (`w = table_width_out`), and the erase's own workspace, counting only
///    what is live at the same instant.
///    - coherent: the reload runs with the table register still holding its value:
///      `c + w + (c - 1)`;
///    - measured: the table register is measured out BEFORE the fixup allocates its
///      one-hot register, so the two never coexist: `c + max(w, fixup workspace)`.
pub fn merged_window_unlookup_live_q(
    measured: bool,
    table_width_in: u64,
    table_width_out: u64,
) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (
            (if measured { 2u64 } else { 1u64 }) <= table_width_in
            && table_width_in <= MAX_TABLE_IN_BITS
            && 1u64 <= table_width_out
            && table_width_out <= MAX_TABLE_OUT_BITS
        ),
        out.is_some() ==> (
            (!measured ==> (out.unwrap() as nat)
                == (table_width_in as nat) + (table_width_out as nat)
                    + ((table_width_in - 1u64) as nat))
            && (measured ==> {
                let fx = (pow2(((table_width_in as nat) / 2nat))
                    + (((table_width_in as nat) + 1nat) / 2nat) - 1) as nat;
                (out.unwrap() as nat) == (table_width_in as nat)
                    + (if (table_width_out as nat) >= fx { table_width_out as nat } else { fx })
            })
        ),
{
    // the address bounds are the pricers' own; the table register's are checked here
    if table_width_out < 1u64 || table_width_out > MAX_TABLE_OUT_BITS {
        return None;
    }
    if measured {
        let ws: u64 = match measured_fixup_cost(table_width_in) {
            Some((_, w)) => w,
            None => return None,
        };
        let held: u64 = if table_width_out >= ws { table_width_out } else { ws };
        Some(table_width_in + held)
    } else {
        let path: u64 = match unary_iteration_workspace_q(table_width_in) {
            Some(v) => v,
            None => return None,
        };
        Some(table_width_in + table_width_out + path)
    }
}

/// 5. Exact overflow-checked single-step live qubit sum: `persistent_q + step_workspace_q + adapter_delta_q`.
pub fn merged_window_step_live_q_checked(
    persistent_q: u64,
    step_workspace_q: u64,
    adapter_delta_q: u64,
) -> (out: Option<u64>)
    ensures
        out.is_some() <==> (
            (persistent_q as nat) + (step_workspace_q as nat) + (adapter_delta_q as nat) <= (u64::MAX as nat)
        ),
        out.is_some() ==> (
            (out.unwrap() as nat)
                == (persistent_q as nat) + (step_workspace_q as nat) + (adapter_delta_q as nat)
        ),
{
    if persistent_q > u64::MAX - step_workspace_q {
        return None;
    }
    let s1: u64 = persistent_q + step_workspace_q;
    if s1 > u64::MAX - adapter_delta_q {
        return None;
    }
    Some(s1 + adapter_delta_q)
}

/// 6. Exact overflow-checked schedule accumulation returning
///    `(total_redef_and_pairs, total_redef_rotations, peak_live_qubits)` where
///    `peak_live_qubits == max_step Q_live(step)`.
pub fn merged_window_schedule_cost_checked(
    step_and_pairs: &[u64],
    step_rotations: &[u64],
    step_live_q: &[u64],
) -> (out: Option<(u128, u128, u64)>)
    ensures
        out.is_some() <==> (
            step_and_pairs@.len() >= 1
            && step_and_pairs@.len() <= MAX_MERGED_STEPS
            && step_and_pairs@.len() == step_rotations@.len()
            && step_and_pairs@.len() == step_live_q@.len()
        ),
        out.is_some() ==> (
            (out.unwrap().0 as nat) == spec_sum_u64_prefix(step_and_pairs@, step_and_pairs@.len())
            && (out.unwrap().1 as nat) == spec_sum_u64_prefix(step_rotations@, step_rotations@.len())
            && out.unwrap().2 == spec_max_u64_prefix(step_live_q@, step_live_q@.len())
        ),
{
    let n: usize = step_and_pairs.len();
    if n < 1usize || n > MAX_MERGED_STEPS || n != step_rotations.len() || n != step_live_q.len() {
        return None;
    }
    let mut sum_and: u128 = 0u128;
    let mut sum_rot: u128 = 0u128;
    let mut peak_q: u64 = 0u64;
    let mut i: usize = 0usize;
    while i < n
        invariant
            i <= n,
            n == step_and_pairs@.len() && n == step_rotations@.len() && n == step_live_q@.len(),
            n <= MAX_MERGED_STEPS,
            (sum_and as nat) == spec_sum_u64_prefix(step_and_pairs@, i as nat),
            (sum_rot as nat) == spec_sum_u64_prefix(step_rotations@, i as nat),
            (sum_and as nat) <= (i as nat) * (u64::MAX as nat),
            (sum_rot as nat) <= (i as nat) * (u64::MAX as nat),
            peak_q == spec_max_u64_prefix(step_live_q@, i as nat),
        decreases n - i,
    {
        let a_i: u64 = step_and_pairs[i];
        let r_i: u64 = step_rotations[i];
        let q_i: u64 = step_live_q[i];
        proof {
            assert((sum_and as nat) + (a_i as nat) <= ((i + 1) as nat) * (u64::MAX as nat))
                by (nonlinear_arith)
                requires (sum_and as nat) <= (i as nat) * (u64::MAX as nat), a_i <= u64::MAX;
            assert((sum_rot as nat) + (r_i as nat) <= ((i + 1) as nat) * (u64::MAX as nat))
                by (nonlinear_arith)
                requires (sum_rot as nat) <= (i as nat) * (u64::MAX as nat), r_i <= u64::MAX;
            assert(((i + 1) as nat) * (u64::MAX as nat) <= (MAX_MERGED_STEPS as nat) * (u64::MAX as nat))
                by (nonlinear_arith)
                requires i < n, n <= MAX_MERGED_STEPS, MAX_MERGED_STEPS == 65_536usize;
        }
        sum_and = sum_and + (a_i as u128);
        sum_rot = sum_rot + (r_i as u128);
        if q_i > peak_q {
            peak_q = q_i;
        }
        i = i + 1usize;
    }
    Some((sum_and, sum_rot, peak_q))
}

} // verus!
