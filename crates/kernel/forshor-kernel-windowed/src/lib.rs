//! Layer-1 Verus kernel for windowed modular exponentiation: node-level facts only
//! (`forshor-kernel-windowed`).
//!
//! Proves:
//!   1. Run admissibility (`runs_verdict`, `runs_ok`): every window width lies in
//!      `MIN_WINDOW_WIDTH..=MAX_WINDOW_WIDTH`, `Σ count·width == exponent_bits`, and
//!      `Σ count <= max_windows`. The window-count bound is a caller parameter (it comes
//!      from the order-finding geometry); nothing here fixes it.
//!   2. Lookup + erase closed form (`lookup_erase_t`): the exact T count of one window's
//!      table lookup and measured erase, transcribed from the ForShor Lean library
//!      (`ForShor/Extensions/VE2/TCount.lean`):
//!        line 74: `def lookupT (n k c : ℕ) : ℕ := 4 * (2 ^ (c - k) - 2 + 2 * n * (2 ^ k - 1))`
//!        line 77: `def eraseT (c : ℕ) : ℕ := 4 * (2 ^ (c / 2) + 2 ^ ((c + 1) / 2) - 4)`
//!      with Lean's truncated natural subtraction. `None` is returned exactly when the
//!      value does not fit in `u128`.
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, no floating point, no closures, no traits.
//!   - Pure `vstd` leaf crate (no workspace dependencies).
//!   - Pure integer functions with bounded `while` loops, so they extract through
//!     Charon/Aeneas.
//!   - No wrapping or saturating arithmetic. Pricing arithmetic (`lookup_erase_t`) uses
//!     `checked_*`; the run sums in `runs_verdict` use plain `+`/`*` that Verus proves
//!     cannot overflow (`9 * cnt <= bits <= exponent_bits`).
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

// ============================================================================
// Constants
// ============================================================================

/// Smallest certified window width (bits).
pub const MIN_WINDOW_WIDTH: u8 = 9u8;
/// Largest certified window width (bits).
pub const MAX_WINDOW_WIDTH: u8 = 27u8;

/// `runs_verdict` codes.
pub const RUNS_OK: u8 = 0u8;
pub const RUNS_WIDTH_OUT_OF_RANGE: u8 = 1u8;
pub const RUNS_COUNT_UNCERTIFIED: u8 = 2u8;
pub const RUNS_SUM_MISMATCH: u8 = 3u8;

// ============================================================================
// Specifications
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

/// Lean's truncated natural subtraction `a - b`.
pub open spec fn tsub(a: nat, b: nat) -> nat {
    if a >= b {
        (a - b) as nat
    } else {
        0nat
    }
}

/// `TCount.lookupT n k c` (TCount.lean:74).
pub open spec fn lean_lookup_t(n: nat, k: nat, c: nat) -> nat {
    4nat * (tsub(pow2(tsub(c, k)), 2nat) + 2nat * n * tsub(pow2(k), 1nat))
}

/// `TCount.eraseT c` (TCount.lean:77).
pub open spec fn lean_erase_t(c: nat) -> nat {
    4nat * tsub(pow2(c / 2) + pow2((c + 1) / 2), 4nat)
}

pub open spec fn lean_lookup_erase_t(n: nat, k: nat, c: nat) -> nat {
    lean_lookup_t(n, k, c) + lean_erase_t(c)
}

pub open spec fn u128_max() -> nat {
    u128::MAX as nat
}

pub open spec fn width_in_range(w: u8) -> bool {
    MIN_WINDOW_WIDTH <= w && w <= MAX_WINDOW_WIDTH
}

pub open spec fn widths_in_range(s: Seq<(u32, u8)>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> width_in_range(#[trigger] s[i].1)
}

pub open spec fn sum_bits(s: Seq<(u32, u8)>, k: nat) -> nat
    decreases k,
{
    if k == 0 || k > s.len() {
        0nat
    } else {
        let j = (k - 1) as int;
        sum_bits(s, (k - 1) as nat) + (s[j].0 as nat) * (s[j].1 as nat)
    }
}

pub open spec fn sum_count(s: Seq<(u32, u8)>, k: nat) -> nat
    decreases k,
{
    if k == 0 || k > s.len() {
        0nat
    } else {
        let j = (k - 1) as int;
        sum_count(s, (k - 1) as nat) + (s[j].0 as nat)
    }
}

/// Verdict precedence: width, then sum, then count.
pub open spec fn runs_verdict_spec(s: Seq<(u32, u8)>, exponent_bits: nat, max_windows: nat) -> u8 {
    if !widths_in_range(s) {
        RUNS_WIDTH_OUT_OF_RANGE
    } else if sum_bits(s, s.len()) != exponent_bits {
        RUNS_SUM_MISMATCH
    } else if sum_count(s, s.len()) > max_windows {
        RUNS_COUNT_UNCERTIFIED
    } else {
        RUNS_OK
    }
}

pub open spec fn runs_ok_spec(s: Seq<(u32, u8)>, exponent_bits: nat, max_windows: nat) -> bool {
    widths_in_range(s) && sum_bits(s, s.len()) == exponent_bits && sum_count(s, s.len())
        <= max_windows
}

// ============================================================================
// Lemmas
// ============================================================================

pub proof fn lemma_pow2_pos(k: nat)
    ensures
        pow2(k) >= 1,
    decreases k,
{
    if k > 0 {
        lemma_pow2_pos((k - 1) as nat);
    }
}

pub proof fn lemma_pow2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow2(a) <= pow2(b),
    decreases b - a,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
        lemma_pow2_pos((b - 1) as nat);
    }
}

pub proof fn lemma_sum_bits_mono(s: Seq<(u32, u8)>, i: nat, j: nat)
    requires
        i <= j <= s.len(),
    ensures
        sum_bits(s, i) <= sum_bits(s, j),
    decreases j - i,
{
    if i < j {
        lemma_sum_bits_mono(s, i, (j - 1) as nat);
        let t = (s[(j - 1) as int].0 as nat) * (s[(j - 1) as int].1 as nat);
        assert(t >= 0);
    }
}

// ============================================================================
// Executable kernel
// ============================================================================

/// `2^e` in `u128`, or `None` exactly when `2^e > u128::MAX`.
pub fn pow2_checked(e: u32) -> (r: Option<u128>)
    ensures
        match r {
            Some(v) => v as nat == pow2(e as nat),
            None => pow2(e as nat) > u128_max(),
        },
{
    let mut acc: u128 = 1u128;
    let mut i: u32 = 0u32;
    while i < e
        invariant
            i <= e,
            acc as nat == pow2(i as nat),
        decreases e - i,
    {
        match acc.checked_mul(2u128) {
            Some(next) => {
                acc = next;
            },
            None => {
                proof {
                    lemma_pow2_mono((i + 1) as nat, e as nat);
                }
                return None;
            },
        }
        i = i + 1;
    }
    Some(acc)
}

/// Lean `TCount.lookupT data_bits swap_bits c`, or `None` exactly on `u128` overflow.
pub fn lookup_t(c: u8, swap_bits: u8, data_bits: u32) -> (r: Option<u128>)
    ensures
        match r {
            Some(v) => v as nat == lean_lookup_t(data_bits as nat, swap_bits as nat, c as nat),
            None => lean_lookup_t(data_bits as nat, swap_bits as nat, c as nat) > u128_max(),
        },
{
    let ghost n = data_bits as nat;
    let ghost k = swap_bits as nat;
    let ghost cc = c as nat;
    let e1: u32 = if c >= swap_bits { (c as u32) - (swap_bits as u32) } else { 0u32 };
    assert(e1 as nat == tsub(cc, k));
    let p: u128 = match pow2_checked(e1) {
        Some(v) => v,
        None => {
            proof {
                let x = pow2(tsub(cc, k));
                let y = 2nat * n * tsub(pow2(k), 1nat);
                assert(4nat * (tsub(x, 2nat) + y) > u128_max()) by (nonlinear_arith)
                    requires x > u128_max(), y >= 0, tsub(x, 2nat) == x - 2;
            }
            return None;
        },
    };
    let p_sub: u128 = if p >= 2u128 { p - 2u128 } else { 0u128 };
    assert(p_sub as nat == tsub(pow2(tsub(cc, k)), 2nat));
    let blocks: u128 = if data_bits == 0u32 {
        assert(2nat * n * tsub(pow2(k), 1nat) == 0) by (nonlinear_arith)
            requires n == 0;
        0u128
    } else {
        let q: u128 = match pow2_checked(swap_bits as u32) {
            Some(v) => v,
            None => {
                proof {
                    let x = tsub(pow2(tsub(cc, k)), 2nat);
                    let q1 = tsub(pow2(k), 1nat);
                    assert(4nat * (x + 2nat * n * q1) > u128_max()) by (nonlinear_arith)
                        requires q1 >= u128_max(), n >= 1;
                }
                return None;
            },
        };
        proof {
            lemma_pow2_pos(k);
        }
        let q1: u128 = q - 1u128;
        let two_n: u128 = (data_bits as u128) * 2u128;
        match two_n.checked_mul(q1) {
            Some(v) => {
                assert(v as nat == 2nat * n * tsub(pow2(k), 1nat)) by (nonlinear_arith)
                    requires v as nat == (two_n as nat) * (q1 as nat), two_n as nat == n * 2,
                        q1 as nat == tsub(pow2(k), 1nat);
                v
            },
            None => {
                proof {
                    let x = tsub(pow2(tsub(cc, k)), 2nat);
                    let m = (two_n as nat) * (q1 as nat);
                    assert(m == 2nat * n * tsub(pow2(k), 1nat)) by (nonlinear_arith)
                        requires two_n as nat == n * 2, q1 as nat == tsub(pow2(k), 1nat),
                            m == (two_n as nat) * (q1 as nat);
                    assert(4nat * (x + m) > u128_max()) by (nonlinear_arith)
                        requires m > u128_max();
                }
                return None;
            },
        }
    };
    let s: u128 = match p_sub.checked_add(blocks) {
        Some(v) => v,
        None => {
            proof {
                let m = (p_sub as nat) + (blocks as nat);
                assert(4nat * m > u128_max()) by (nonlinear_arith)
                    requires m > u128_max();
            }
            return None;
        },
    };
    s.checked_mul(4u128)
}

/// Lean `TCount.eraseT c`, or `None` exactly on `u128` overflow.
pub fn erase_t(c: u8) -> (r: Option<u128>)
    ensures
        match r {
            Some(v) => v as nat == lean_erase_t(c as nat),
            None => lean_erase_t(c as nat) > u128_max(),
        },
{
    let ghost cc = c as nat;
    let lo_e: u32 = (c as u32) / 2u32;
    let hi_e: u32 = ((c as u32) + 1u32) / 2u32;
    proof {
        lemma_pow2_pos(cc / 2);
        lemma_pow2_pos((cc + 1) / 2);
    }
    let a: u128 = match pow2_checked(lo_e) {
        Some(v) => v,
        None => {
            proof {
                let x = pow2(cc / 2) + pow2((cc + 1) / 2);
                assert(4nat * tsub(x, 4nat) > u128_max()) by (nonlinear_arith)
                    requires x > u128_max() + 1, tsub(x, 4nat) == x - 4;
            }
            return None;
        },
    };
    let b: u128 = match pow2_checked(hi_e) {
        Some(v) => v,
        None => {
            proof {
                let x = pow2(cc / 2) + pow2((cc + 1) / 2);
                assert(4nat * tsub(x, 4nat) > u128_max()) by (nonlinear_arith)
                    requires x > u128_max() + 1, tsub(x, 4nat) == x - 4;
            }
            return None;
        },
    };
    let s: u128 = match a.checked_add(b) {
        Some(v) => v,
        None => {
            proof {
                let x = pow2(cc / 2) + pow2((cc + 1) / 2);
                assert(4nat * tsub(x, 4nat) > u128_max()) by (nonlinear_arith)
                    requires x > u128_max(), tsub(x, 4nat) == x - 4;
            }
            return None;
        },
    };
    let t: u128 = if s >= 4u128 { s - 4u128 } else { 0u128 };
    t.checked_mul(4u128)
}

/// Lean `TCount.lookupT data_bits swap_bits c + TCount.eraseT c`, or `None` exactly on
/// `u128` overflow.
pub fn lookup_erase_t(c: u8, swap_bits: u8, data_bits: u32) -> (r: Option<u128>)
    ensures
        match r {
            Some(v) => v as nat == lean_lookup_erase_t(data_bits as nat, swap_bits as nat, c as nat),
            None => lean_lookup_erase_t(data_bits as nat, swap_bits as nat, c as nat) > u128_max(),
        },
{
    let l: u128 = match lookup_t(c, swap_bits, data_bits) {
        Some(v) => v,
        None => {
            return None;
        },
    };
    let e: u128 = match erase_t(c) {
        Some(v) => v,
        None => {
            return None;
        },
    };
    l.checked_add(e)
}

/// Admissibility verdict for a run-length window schedule `runs = [(count, width)]`.
pub fn runs_verdict(runs: &[(u32, u8)], exponent_bits: u32, max_windows: u32) -> (r: u8)
    ensures
        r == runs_verdict_spec(runs@, exponent_bits as nat, max_windows as nat),
{
    let len: usize = runs.len();
    // Pass 1: widths.
    let mut i: usize = 0usize;
    while i < len
        invariant
            len == runs@.len(),
            i <= len,
            forall|j: int| 0 <= j < i ==> width_in_range(#[trigger] runs@[j].1),
        decreases len - i,
    {
        let w: u8 = runs[i].1;
        if w < MIN_WINDOW_WIDTH || w > MAX_WINDOW_WIDTH {
            assert(!width_in_range(runs@[i as int].1));
            return RUNS_WIDTH_OUT_OF_RANGE;
        }
        i = i + 1;
    }
    assert(widths_in_range(runs@));
    // Pass 2: sums. `bits` never exceeds `exponent_bits`, and every width is at least
    // 9, so `9 * cnt <= bits` keeps both accumulators far inside `u64`.
    let mut bits: u64 = 0u64;
    let mut cnt: u64 = 0u64;
    let mut i: usize = 0usize;
    while i < len
        invariant
            len == runs@.len(),
            i <= len,
            widths_in_range(runs@),
            bits as nat == sum_bits(runs@, i as nat),
            cnt as nat == sum_count(runs@, i as nat),
            bits <= exponent_bits as u64,
            9 * (cnt as nat) <= bits as nat,
        decreases len - i,
    {
        let count: u32 = runs[i].0;
        let w: u8 = runs[i].1;
        assert(width_in_range(runs@[i as int].1));
        assert((count as nat) * (w as nat) <= 4294967295nat * 27nat) by (nonlinear_arith)
            requires count as nat <= 4294967295nat, w as nat <= 27nat;
        let term: u64 = (count as u64) * (w as u64);
        assert(9 * (count as nat) <= term as nat) by (nonlinear_arith)
            requires term as nat == (count as nat) * (w as nat), w >= 9;
        let nb: u64 = bits + term;
        assert(sum_bits(runs@, (i + 1) as nat) == nb as nat);
        if nb > exponent_bits as u64 {
            proof {
                lemma_sum_bits_mono(runs@, (i + 1) as nat, len as nat);
            }
            return RUNS_SUM_MISMATCH;
        }
        bits = nb;
        cnt = cnt + (count as u64);
        i = i + 1;
    }
    if bits != exponent_bits as u64 {
        return RUNS_SUM_MISMATCH;
    }
    if cnt > max_windows as u64 {
        return RUNS_COUNT_UNCERTIFIED;
    }
    RUNS_OK
}

/// `true` exactly when the schedule is admissible (`runs_verdict == RUNS_OK`).
pub fn runs_ok(runs: &[(u32, u8)], exponent_bits: u32, max_windows: u32) -> (r: bool)
    ensures
        r == runs_ok_spec(runs@, exponent_bits as nat, max_windows as nat),
{
    runs_verdict(runs, exponent_bits, max_windows) == RUNS_OK
}

} // verus!
