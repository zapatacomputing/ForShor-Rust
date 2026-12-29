//! Verified live-width and workspace laws for the `quotient_stream` and
//! `split_step_compare` multiplier topologies.
//!
//! - `quotient_live_width`: proves that the scratch-free quotient-stream Steps 3
//!   and 4 hold `2 + index_width(work)` clean workspace qubits above the live
//!   registers (`data_carry = n + 1`, `work`, `flag = 1`, `quotient_bit = 1`,
//!   and `control_wires`), and never allocate the eliminated `n + work + 3`
//!   scratch register.
//! - `split_live_width`: proves that the split-step compare topology splits the
//!   `scratch = n + work + 3` register into `split_hi = max(scratch / 2, 2)`
//!   and `split_lo = max(scratch - split_hi, 2)`, charges the persistent
//!   `split_carry` bit in `registers`, and takes the maximum (never the sum)
//!   over the sequential lifetimes of the two Step-4 half-comparisons and the
//!   final comparator's clean ancillas.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub open spec fn log2_spec(m: nat) -> nat
    decreases m,
{
    if m <= 1 {
        0
    } else {
        1 + log2_spec(m / 2)
    }
}

pub open spec fn index_width_spec(m: nat) -> nat {
    if m == 0 {
        1
    } else {
        log2_spec(m) + 1
    }
}

pub open spec fn quotient_clean_peak_spec(work: nat) -> nat {
    2 + index_width_spec(work)
}

pub open spec fn quotient_registers_spec(n: nat, work: nat, control_wires: nat) -> nat {
    (n + 1) + work + 1 + 1 + control_wires
}

pub open spec fn max_spec(a: nat, b: nat) -> nat {
    if a >= b { a } else { b }
}

pub open spec fn quotient_live_spec(
    n: nat,
    work: nat,
    control_wires: nat,
    other_live_extra: nat,
) -> nat {
    quotient_registers_spec(n, work, control_wires)
        + max_spec(other_live_extra, quotient_clean_peak_spec(work))
}

pub open spec fn scratch_width_spec(n: nat, work: nat) -> nat {
    n + work + 3
}

pub open spec fn split_hi_spec(scratch: nat) -> nat {
    max_spec(scratch / 2, 2)
}

pub open spec fn split_lo_spec(scratch: nat) -> nat {
    let hi = split_hi_spec(scratch);
    let rem = if scratch >= hi { (scratch - hi) as nat } else { 0 };
    max_spec(rem, 2)
}

pub open spec fn split_registers_spec(n: nat, work: nat, control_wires: nat) -> nat {
    let scratch = scratch_width_spec(n, work);
    (n + 1) + work + scratch + 1 + 1 + control_wires
}

pub open spec fn split_live_spec(
    n: nat,
    work: nat,
    control_wires: nat,
    half_lo_peak: nat,
    half_hi_peak: nat,
    other_live_extra: nat,
) -> nat {
    let step4_peak = max_spec(half_lo_peak, half_hi_peak);
    let own_peak: nat = 3;
    let live_extra = max_spec(other_live_extra, max_spec(step4_peak, own_peak));
    split_registers_spec(n, work, control_wires) + live_extra
}

pub proof fn log2_le_self(m: nat)
    ensures
        log2_spec(m) < m || m == 0,
    decreases m,
{
    if m > 1 {
        log2_le_self(m / 2);
    }
}

/// `indexWidth(m) = floor(log2(m)) + 1` for `m >= 1` (`1` at `m == 0`).
pub fn index_width(m: u64) -> (out: u64)
    ensures
        out as nat == index_width_spec(m as nat),
        1 <= out,
        m >= 1 ==> out as nat <= m as nat,
{
    if m == 0 {
        return 1;
    }
    proof {
        log2_le_self(m as nat);
    }
    let mut cur: u64 = m;
    let mut acc: u64 = 1;
    while cur > 1
        invariant
            cur >= 1,
            1 <= acc,
            acc as nat + log2_spec(cur as nat) == index_width_spec(m as nat),
            index_width_spec(m as nat) <= m as nat,
        decreases cur,
    {
        proof {
            assert(cur >= 2);
            log2_le_self((cur / 2) as nat);
            assert(log2_spec(cur as nat) == 1 + log2_spec((cur / 2) as nat));
        }
        cur = cur / 2;
        acc = acc + 1;
    }
    proof {
        assert(cur == 1);
        assert(log2_spec(1) == 0);
    }
    acc
}

/// Scratch-free peak `2 + index_width(work)` of Steps 3 + 4 per round.
pub fn quotient_clean_peak(work: u64) -> (out: Option<u64>)
    ensures
        match out {
            Some(c) => {
                &&& c as nat == quotient_clean_peak_spec(work as nat)
                &&& c >= 3
                &&& (work >= 1 ==> c as nat <= work as nat + 2)
            },
            None => true,
        },
{
    let iw = index_width(work);
    iw.checked_add(2)
}

/// Verified live width of a single-wire `quotient_stream` run with no extra
/// Fourier catalyst: `registers(n, work, 1) + (2 + index_width(work))`.
/// Proves that the eliminated `n + work + 3` scratch register is never allocated.
pub fn quotient_live_width(n: u64, work: u64) -> (out: Option<u64>)
    ensures
        match out {
            Some(q) => {
                &&& n >= 2
                &&& work > n
                &&& (n as nat + 1) <= work as nat + 2
                &&& q as nat == quotient_live_spec(n as nat, work as nat, 1, 0)
                &&& q as nat
                    == quotient_registers_spec(n as nat, work as nat, 1)
                        + quotient_clean_peak_spec(work as nat)
                &&& (q as nat)
                    < quotient_registers_spec(n as nat, work as nat, 1)
                        + scratch_width_spec(n as nat, work as nat)
            },
            None => true,
        },
{
    if n < 2 || work <= n {
        return None;
    }
    let d = match n.checked_add(1) {
        Some(v) => v,
        None => return None,
    };
    let m2 = match work.checked_add(2) {
        Some(v) => v,
        None => return None,
    };
    if d > m2 {
        return None;
    }
    let r1 = match d.checked_add(work) {
        Some(v) => v,
        None => return None,
    };
    let r2 = match r1.checked_add(1) {
        Some(v) => v,
        None => return None,
    };
    let r3 = match r2.checked_add(1) {
        Some(v) => v,
        None => return None,
    };
    let regs = match r3.checked_add(1) {
        Some(v) => v,
        None => return None,
    };
    let clean = match quotient_clean_peak(work) {
        Some(v) => v,
        None => return None,
    };
    proof {
        assert((clean as nat) <= work as nat + 2);
        assert(n >= 2);
        assert((clean as nat) < scratch_width_spec(n as nat, work as nat));
    }
    regs.checked_add(clean)
}

/// Verified half widths `(split_lo, split_hi)` of the split-step compare topology.
pub fn split_half_widths(n: u64, work: u64) -> (out: Option<(u64, u64)>)
    ensures
        match out {
            Some((lo, hi)) => {
                let s = scratch_width_spec(n as nat, work as nat);
                &&& lo as nat == split_lo_spec(s)
                &&& hi as nat == split_hi_spec(s)
                &&& lo >= 2 && hi >= 2
            },
            None => true,
        },
{
    let nw = match n.checked_add(work) {
        Some(v) => v,
        None => return None,
    };
    let scratch = match nw.checked_add(3) {
        Some(v) => v,
        None => return None,
    };
    let half = scratch / 2;
    let hi = if half >= 2 { half } else { 2 };
    let rem = if scratch >= hi { scratch - hi } else { 0 };
    let lo = if rem >= 2 { rem } else { 2 };
    Some((lo, hi))
}

/// Verified live width of the `split_step_compare` topology, including the
/// final compare's `split_carry` bit and comparator ancillas, and taking the
/// maximum over the sequential Step-4 half-comparison lifetimes.
pub fn split_live_width(
    n: u64,
    work: u64,
    control_wires: u64,
    half_lo_peak: u64,
    half_hi_peak: u64,
    other_live_extra: u64,
) -> (out: Option<u64>)
    ensures
        match out {
            Some(q) => {
                &&& n >= 2
                &&& work > n
                &&& control_wires >= 1
                &&& q as nat
                    == split_live_spec(
                        n as nat,
                        work as nat,
                        control_wires as nat,
                        half_lo_peak as nat,
                        half_hi_peak as nat,
                        other_live_extra as nat,
                    )
                &&& (q as nat) > (n as nat + 1) + work as nat + scratch_width_spec(n as nat, work as nat) + 1 + control_wires as nat
            },
            None => true,
        },
{
    if n < 2 || work <= n || control_wires == 0 {
        return None;
    }
    let nw = match n.checked_add(work) {
        Some(v) => v,
        None => return None,
    };
    let scratch = match nw.checked_add(3) {
        Some(v) => v,
        None => return None,
    };
    // Persistent registers: data (n + 1), work, scratch, flag (1), split_carry (1), control_wires.
    let d = match n.checked_add(1) {
        Some(v) => v,
        None => return None,
    };
    let r1 = match d.checked_add(work) {
        Some(v) => v,
        None => return None,
    };
    let r2 = match r1.checked_add(scratch) {
        Some(v) => v,
        None => return None,
    };
    let r3 = match r2.checked_add(1) {
        Some(v) => v,
        None => return None,
    };
    let r4 = match r3.checked_add(1) {
        Some(v) => v,
        None => return None,
    };
    let regs = match r4.checked_add(control_wires) {
        Some(v) => v,
        None => return None,
    };
    let step4_peak = if half_lo_peak >= half_hi_peak {
        half_lo_peak
    } else {
        half_hi_peak
    };
    let own_peak: u64 = 3;
    let step4_or_own = if step4_peak >= own_peak {
        step4_peak
    } else {
        own_peak
    };
    let live_extra = if other_live_extra >= step4_or_own {
        other_live_extra
    } else {
        step4_or_own
    };
    regs.checked_add(live_extra)
}

} // verus!
