//! Shipped Declarative Participant Gadget-DAG S5 Verified Kernel (`gadget_dag_core`).
//!
//! Verified directly by `verus --no-cheating --compile` AND extracted deterministically
//! via Charon (`nightly-2026-11-25`) -> Aeneas -> Lean `v4.36.0` with ZERO erased `requires`,
//! ZERO `Vec`/closures/traits, ZERO floats, `#![forbid(unsafe_code)]`, and live callers
//! inside `forshor-cost`.
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

pub const OP_TOFFOLI: u8 = 0;
pub const OP_AND: u8 = 1;
pub const OP_AND_DAGGER: u8 = 2;
pub const OP_CSWAP: u8 = 3;
pub const OP_CONTROLLED_ADD: u8 = 4;
pub const OP_QROM_LOOKUP: u8 = 5;
pub const OP_QROM_UNLOOKUP: u8 = 6;
pub const OP_RZ_ROTATION: u8 = 7;
pub const OP_PHASE_PRODUCT: u8 = 8;
pub const OP_MEASURE_RESET: u8 = 9;
pub const OP_CLIFFORD: u8 = 10;

pub const MAX_DAG_QUBITS: u64 = 16_777_216;
pub const MAX_DAG_GATES: u64 = 1_000_000_000_000;

/// 1. Check node operation admissibility, arity constraints, and coherent-control measurement safety
/// (`OP_MEASURE_RESET` and measurement-based `OP_AND_DAGGER` are forbidden under `under_control`).
pub fn dag_op_admissible(
    op_code: u8,
    num_controls: u64,
    num_targets: u64,
    under_control: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            op_code <= OP_CLIFFORD
            && num_targets >= 1
            && !(under_control && (op_code == OP_MEASURE_RESET || op_code == OP_AND_DAGGER))
            && (if op_code == OP_TOFFOLI || op_code == OP_AND || op_code == OP_AND_DAGGER {
                    num_controls == 2 && num_targets == 1
                } else if op_code == OP_CSWAP {
                    num_controls == 1 && num_targets == 2
                } else if op_code == OP_MEASURE_RESET {
                    num_controls == 0 && num_targets >= 1
                } else {
                    true
                })
        ),
{
    if op_code > 10 || num_targets < 1 {
        return false;
    }
    if under_control && (op_code == 9 || op_code == 2) {
        return false;
    }
    if op_code == 0 || op_code == 1 || op_code == 2 {
        return num_controls == 2 && num_targets == 1;
    }
    if op_code == 3 {
        return num_controls == 1 && num_targets == 2;
    }
    if op_code == 9 {
        return num_controls == 0;
    }
    true
}

/// 1b. Extended context-algebra guard: forbids ANY node with `uses_mx == true`
/// (e.g., measurement-based `OP_QROM_LOOKUP`/`OP_QROM_UNLOOKUP`) or `global_phase_exact == false`
/// (`-I` phase-kickback firewall) under `under_control == true`.
pub fn dag_op_context_admissible(
    op_code: u8,
    num_controls: u64,
    num_targets: u64,
    under_control: bool,
    uses_mx: bool,
    global_phase_exact: bool,
) -> (ok: bool)
    ensures
        ok <==> (
            op_code <= OP_CLIFFORD
            && num_targets >= 1
            && !(under_control && (op_code == OP_MEASURE_RESET || op_code == OP_AND_DAGGER || uses_mx || !global_phase_exact))
            && (if op_code == OP_TOFFOLI || op_code == OP_AND || op_code == OP_AND_DAGGER {
                    num_controls == 2 && num_targets == 1
                } else if op_code == OP_CSWAP {
                    num_controls == 1 && num_targets == 2
                } else if op_code == OP_MEASURE_RESET {
                    num_controls == 0 && num_targets >= 1
                } else {
                    true
                })
        ),
{
    if under_control && (uses_mx || !global_phase_exact) {
        return false;
    }
    dag_op_admissible(op_code, num_controls, num_targets, under_control)
}

/// 2. Ordered two-control pin distinctness check (`c0 != c1 && c0 != target && c1 != target`).
pub fn dag_ordered_two_ctrl_distinct(c0: u64, c1: u64, target: u64) -> (ok: bool)
    ensures
        ok <==> (c0 != c1 && c0 != target && c1 != target),
{
    c0 != c1 && c0 != target && c1 != target
}

pub open spec fn slice_no_dup(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j ==> s[i] != s[j]
}

pub open spec fn slices_disjoint(a: Seq<u64>, b: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() ==> a[i] != b[j]
}

fn check_no_dup(s: &[u64]) -> (ok: bool)
    ensures
        ok <==> slice_no_dup(s@),
{
    let n: usize = s.len();
    let mut ok: bool = true;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == s@.len(),
            ok <==> (forall|p: int, q: int| 0 <= p < i && p < q && q < n ==> s@[p] != s@[q]),
        decreases n - i,
    {
        let mut j: usize = i + 1;
        while j < n
            invariant
                0 <= i < n,
                i + 1 <= j <= n,
                n == s@.len(),
                ok <==> (
                    (forall|p: int, q: int| 0 <= p < i && p < q && q < n ==> s@[p] != s@[q])
                    && (forall|q: int| (i as int) < q && q < (j as int) ==> s@[i as int] != s@[q])
                ),
            decreases n - j,
        {
            if s[i] == s[j] {
                ok = false;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    proof {
        if ok {
            assert forall|p: int, q: int| 0 <= p < s@.len() && 0 <= q < s@.len() && p != q implies s@[p] != s@[q] by {
                if p < q {
                    assert(s@[p] != s@[q]);
                } else {
                    assert(s@[q] != s@[p]);
                }
            };
        }
    }
    ok
}

fn check_pair_disjoint(a: &[u64], b: &[u64]) -> (ok: bool)
    ensures
        ok <==> slices_disjoint(a@, b@),
{
    let na: usize = a.len();
    let nb: usize = b.len();
    let mut ok: bool = true;
    let mut i: usize = 0;
    while i < na
        invariant
            0 <= i <= na,
            na == a@.len(),
            nb == b@.len(),
            ok <==> (forall|p: int, q: int| 0 <= p < i && 0 <= q < nb ==> a@[p] != b@[q]),
        decreases na - i,
    {
        let mut j: usize = 0;
        while j < nb
            invariant
                0 <= i < na,
                0 <= j <= nb,
                na == a@.len(),
                nb == b@.len(),
                ok <==> (
                    (forall|p: int, q: int| 0 <= p < i && 0 <= q < nb ==> a@[p] != b@[q])
                    && (forall|q: int| 0 <= q < j ==> a@[i as int] != b@[q])
                ),
            decreases nb - j,
        {
            if a[i] == b[j] {
                ok = false;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    ok
}

/// 3. Exact pairwise wire disjointness & duplicate-free check across all 4 node wire roles:
/// controls, targets, clean_ancillas, and dirty_ancillas.
pub fn dag_wire_disjoint_slices(
    controls: &[u64],
    targets: &[u64],
    clean_ancs: &[u64],
    dirty_ancs: &[u64],
) -> (ok: bool)
    ensures
        ok <==> (
            slice_no_dup(controls@)
            && slice_no_dup(targets@)
            && slice_no_dup(clean_ancs@)
            && slice_no_dup(dirty_ancs@)
            && slices_disjoint(controls@, targets@)
            && slices_disjoint(controls@, clean_ancs@)
            && slices_disjoint(controls@, dirty_ancs@)
            && slices_disjoint(targets@, clean_ancs@)
            && slices_disjoint(targets@, dirty_ancs@)
            && slices_disjoint(clean_ancs@, dirty_ancs@)
        ),
{
    if !check_no_dup(controls) {
        return false;
    }
    if !check_no_dup(targets) {
        return false;
    }
    if !check_no_dup(clean_ancs) {
        return false;
    }
    if !check_no_dup(dirty_ancs) {
        return false;
    }
    if !check_pair_disjoint(controls, targets) {
        return false;
    }
    if !check_pair_disjoint(controls, clean_ancs) {
        return false;
    }
    if !check_pair_disjoint(controls, dirty_ancs) {
        return false;
    }
    if !check_pair_disjoint(targets, clean_ancs) {
        return false;
    }
    if !check_pair_disjoint(targets, dirty_ancs) {
        return false;
    }
    check_pair_disjoint(clean_ancs, dirty_ancs)
}

/// 4. Exact clean ancilla & `And`/`And†` balance conservation check.
pub fn dag_ancilla_balance_ok(
    and_allocs: u64,
    and_uncomputes: u64,
    clean_alloc_wires: u64,
    clean_freed_wires: u64,
) -> (ok: bool)
    ensures
        ok <==> (and_allocs == and_uncomputes && clean_alloc_wires == clean_freed_wires),
{
    and_allocs == and_uncomputes && clean_alloc_wires == clean_freed_wires
}

/// 5. Exact DAG topological acyclicity edge check (`src_pos < dst_pos`).
pub fn dag_edge_topological_ok(src_pos: u64, dst_pos: u64) -> (ok: bool)
    ensures
        ok <==> src_pos < dst_pos,
{
    src_pos < dst_pos
}

/// 6. Exact Live-Qubit Peak (`base_q + peak_clean_anc + dirty_q`) and 4-T Arithmetic T-Count
/// (`4 * (toffoli_count + and_count)`) with zero overflow.
pub fn dag_live_peak_and_t_arith(
    base_q: u64,
    peak_clean_anc: u64,
    dirty_q: u64,
    toffoli_count: u64,
    and_count: u64,
) -> (out: Option<(u64, u128)>)
    ensures
        out.is_some() <==> (
            base_q <= MAX_DAG_QUBITS
            && peak_clean_anc <= MAX_DAG_QUBITS
            && dirty_q <= MAX_DAG_QUBITS
            && toffoli_count <= MAX_DAG_GATES
            && and_count <= MAX_DAG_GATES
        ),
        out.is_some() ==> (
            (out.unwrap().0 as nat) == (base_q as nat) + (peak_clean_anc as nat) + (dirty_q as nat)
            && (out.unwrap().1 as nat) == 4 * ((toffoli_count as nat) + (and_count as nat))
        ),
{
    if base_q > 16_777_216
        || peak_clean_anc > 16_777_216
        || dirty_q > 16_777_216
        || toffoli_count > 1_000_000_000_000
        || and_count > 1_000_000_000_000
    {
        return None;
    }
    let live_q: u64 = base_q + peak_clean_anc + dirty_q;
    let t_arith: u128 = 4u128 * ((toffoli_count as u128) + (and_count as u128));
    Some((live_q, t_arith))
}

} // verus!
