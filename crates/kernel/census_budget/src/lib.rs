//! A deterministic operation budget for the leaf and tap census.
//!
//! A census verdict must not depend on how fast the machine is. The census
//! therefore counts its own work in operations and refuses once the count
//! would pass a cap that depends only on the size of the census, never on a
//! clock. One operation is one unit of census work: one round multiplier
//! computed, one interpolation term, one tree node or leaf visited, one table
//! instruction compiled, or one leaf site or tap screened at one round.
//!
//! The cap is `OPS_PER_CELL * rounds * (sites + width * width)`, where
//! `width` is the widest register of the census, `sites` the rotation sites
//! of one call and `rounds` the number of round multipliers the census
//! screens (one for an uncontrolled product). It is proved monotone in each
//! argument and strictly increasing in the width; `census_cap` returns `None`
//! instead of overflowing. `Budget::charge` is checked before the work it
//! pays for and is never saturating: it refuses exactly when the running
//! total would pass the cap, and a refused charge leaves the total unchanged.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

/// Operations allowed per cell of `rounds * (sites + width^2)`.
pub const OPS_PER_CELL: u128 = 1;

pub open spec fn cap_spec(sites: nat, rounds: nat, width: nat) -> nat {
    OPS_PER_CELL as nat * (rounds * (sites + width * width))
}

/// The cap never shrinks when the census grows in any dimension.
pub proof fn cap_monotone(s1: nat, r1: nat, w1: nat, s2: nat, r2: nat, w2: nat)
    requires
        s1 <= s2,
        r1 <= r2,
        w1 <= w2,
    ensures
        cap_spec(s1, r1, w1) <= cap_spec(s2, r2, w2),
{
    assert(w1 * w1 <= w2 * w2) by (nonlinear_arith)
        requires w1 <= w2;
    assert(s1 + w1 * w1 <= s2 + w2 * w2);
    assert(r1 * (s1 + w1 * w1) <= r2 * (s2 + w2 * w2)) by (nonlinear_arith)
        requires r1 <= r2, s1 + w1 * w1 <= s2 + w2 * w2;
    assert(OPS_PER_CELL as nat * (r1 * (s1 + w1 * w1))
        <= OPS_PER_CELL as nat * (r2 * (s2 + w2 * w2))) by (nonlinear_arith)
        requires r1 * (s1 + w1 * w1) <= r2 * (s2 + w2 * w2);
}

/// The cap depends on the width: a wider census always gets a larger cap.
pub proof fn cap_grows_with_width(s: nat, r: nat, w1: nat, w2: nat)
    requires
        r >= 1,
        w1 < w2,
    ensures
        cap_spec(s, r, w1) < cap_spec(s, r, w2),
{
    assert(w1 * w1 < w2 * w2) by (nonlinear_arith)
        requires w1 < w2;
    assert(r * (s + w1 * w1) < r * (s + w2 * w2)) by (nonlinear_arith)
        requires r >= 1, s + w1 * w1 < s + w2 * w2;
    assert(OPS_PER_CELL as nat * (r * (s + w1 * w1))
        < OPS_PER_CELL as nat * (r * (s + w2 * w2))) by (nonlinear_arith)
        requires r * (s + w1 * w1) < r * (s + w2 * w2), OPS_PER_CELL as nat >= 1;
}

/// The cap of a census, or `None` when it does not fit in `u128`.
pub fn census_cap(sites: u64, rounds: u64, width: u64) -> (out: Option<u128>)
    ensures
        match out {
            Some(c) => c as nat == cap_spec(sites as nat, rounds as nat, width as nat),
            None => cap_spec(sites as nat, rounds as nat, width as nat) > u128::MAX as nat,
        },
{
    let w = width as u128;
    assert(w * w <= u64::MAX as nat * u64::MAX as nat) by (nonlinear_arith)
        requires w <= u64::MAX;
    assert(u64::MAX as nat * u64::MAX as nat <= u128::MAX as nat) by (compute_only);
    let square: u128 = w * w;
    let inner = match square.checked_add(sites as u128) {
        Some(x) => x,
        None => {
            proof {
                assert(rounds as nat * (sites as nat + width as nat * width as nat)
                    >= sites as nat + width as nat * width as nat || rounds == 0);
            }
            if rounds == 0 {
                proof {
                    assert(rounds as nat * (sites as nat + width as nat * width as nat) == 0);
                }
                return Some(0);
            }
            proof {
                let i = sites as nat + width as nat * width as nat;
                assert(rounds as nat * i >= i) by (nonlinear_arith)
                    requires rounds >= 1;
                assert(OPS_PER_CELL as nat * (rounds as nat * i) >= rounds as nat * i) by (nonlinear_arith)
                    requires OPS_PER_CELL as nat >= 1;
            }
            return None;
        },
    };
    assert(inner as nat == sites as nat + width as nat * width as nat);
    let cells = match (rounds as u128).checked_mul(inner) {
        Some(x) => x,
        None => {
            proof {
                let c = rounds as nat * inner as nat;
                assert(OPS_PER_CELL as nat * c >= c) by (nonlinear_arith)
                    requires OPS_PER_CELL as nat >= 1;
            }
            return None;
        },
    };
    match OPS_PER_CELL.checked_mul(cells) {
        Some(c) => Some(c),
        None => None,
    }
}

/// The running total of census operations against its cap.
pub struct Budget {
    spent: u128,
    cap: u128,
}

impl Budget {
    pub closed spec fn spent_spec(&self) -> nat {
        self.spent as nat
    }

    pub closed spec fn cap_spec(&self) -> nat {
        self.cap as nat
    }

    /// The total never passes the cap.
    pub open spec fn wf(&self) -> bool {
        self.spent_spec() <= self.cap_spec()
    }

    pub fn new(cap: u128) -> (b: Budget)
        ensures
            b.spent_spec() == 0,
            b.cap_spec() == cap as nat,
            b.wf(),
    {
        Budget { spent: 0, cap }
    }

    pub fn spent(&self) -> (out: u128)
        ensures out as nat == self.spent_spec(),
    {
        self.spent
    }

    pub fn cap(&self) -> (out: u128)
        ensures out as nat == self.cap_spec(),
    {
        self.cap
    }

    /// Pay for `ops` operations before doing them. Refuses exactly when the
    /// running total would pass the cap; a refused charge changes nothing.
    pub fn charge(&mut self, ops: u128) -> (r: Result<(), ()>)
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            r.is_ok() <==> old(self).spent_spec() + ops <= old(self).cap_spec(),
            r.is_ok() ==> final(self).spent_spec() == old(self).spent_spec() + ops,
            r.is_err() ==> final(self).spent_spec() == old(self).spent_spec(),
            old(self).wf() ==> final(self).wf(),
    {
        let next = match self.spent.checked_add(ops) {
            Some(x) => x,
            None => return Err(()),
        };
        if next > self.cap {
            return Err(());
        }
        self.spent = next;
        Ok(())
    }

    /// Pay for `count` units of `each` operations (for example one tap at
    /// every round). The product of two `u64` always fits in `u128`.
    pub fn charge_product(&mut self, count: u64, each: u64) -> (r: Result<(), ()>)
        ensures
            final(self).cap_spec() == old(self).cap_spec(),
            r.is_ok() <==> old(self).spent_spec() + count * each <= old(self).cap_spec(),
            r.is_ok() ==> final(self).spent_spec() == old(self).spent_spec() + count * each,
            r.is_err() ==> final(self).spent_spec() == old(self).spent_spec(),
            old(self).wf() ==> final(self).wf(),
    {
        assert(count as nat * each as nat <= u64::MAX as nat * u64::MAX as nat) by (nonlinear_arith)
            requires count <= u64::MAX, each <= u64::MAX;
        assert(u64::MAX as nat * u64::MAX as nat <= u128::MAX as nat) by (compute_only);
        let ops = (count as u128) * (each as u128);
        self.charge(ops)
    }
}

} // verus!

/// The text every census refusal starts with, so a caller can tell a spent
/// budget apart from a malformed census.
pub const EXCEEDED: &str = "census budget exceeded";

/// The refusal text of a spent budget: it states the bound.
pub fn exceeded(budget: &Budget) -> String {
    format!("{EXCEEDED}: the census needs more than {} operations", budget.cap())
}

/// The cap a refusal text states, if the text is a spent-budget refusal.
pub fn stated_cap(text: &str) -> Option<u128> {
    let rest = text.strip_prefix(EXCEEDED)?;
    let rest = rest.strip_prefix(": the census needs more than ")?;
    let digits = rest.strip_suffix(" operations")?;
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    digits.parse().ok()
}
