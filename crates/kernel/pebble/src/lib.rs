//! Reversible tree pebbling: schedule check, live-set peak and per-node multiplicity.
//!
//! A pebbled subtree trades recomputation for fewer simultaneously live outputs. This
//! kernel decides whether a submitted schedule is a legal reversible pebbling of a tree
//! and measures it; it prices nothing itself.
//!
//! # Encoding
//!
//! * **Tree shape**: a parent array `parent` of length `k` (`1 <= k <=
//!   MAX_PEBBLE_NODES`). Nodes are numbered in a topological order with every child
//!   before its parent: the root is node `k - 1` and `parent[k - 1] == k - 1`; every
//!   other node `i` has `i < parent[i] < k`, so the shape is a tree by construction.
//!   Node `c` is a child of `v` exactly when `c < k - 1` and `parent[c] == v`. A node
//!   with no children reads only the subtree's inputs, which are never pebbles.
//! * **Schedule**: two parallel slices of equal length `L <= MAX_SCHEDULE_LEN`; step
//!   `t` is `(ops[t], nodes[t])`, where `ops[t] == true` computes node `nodes[t]` and
//!   `ops[t] == false` uncomputes it (runs its adjoint).
//! * **State**: the set of pebbled (live) node outputs, a `k`-long boolean sequence,
//!   empty before step 0; step `t` sets entry `nodes[t]` to `ops[t]`.
//!
//! # Rules (the reversible pebble game)
//!
//! A schedule is accepted by [`pebble_schedule_ok`] exactly when
//! 1. every compute of `v` finds `v` unpebbled and every child of `v` pebbled;
//! 2. every uncompute of `v` finds `v` pebbled (so it follows a compute of `v`) and
//!    every child of `v` pebbled (so no child its adjoint needs was released first);
//! 3. after the last step only the root is pebbled;
//! 4. the number of live pebbles never exceeds the declared peak, at any step.
//!
//! [`pebble_peak`] weighs the live set by per-node output widths and returns its
//! maximum over the schedule; [`pebble_cost_multiplicity`] counts how many times a node
//! is executed (computes plus uncomputes).
//!
//! Both are cross-checks on a pricer, never a pricing path of their own: a pebbled
//! subtree is priced by folding the plain circuit the schedule expands into. In
//! particular [`pebble_peak`] weighs **outputs only**. The qubit peak of the run is
//! `max over steps of (live outputs + the scratch the executing node's own work holds
//! while it runs)`, and this kernel never sees that scratch; a fold that reports
//! [`pebble_peak`] as the peak would under-count. The occurrence count the fold
//! charges `T` from should agree with [`pebble_cost_multiplicity`].
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

/// Largest pebbled subtree (node count).
pub const MAX_PEBBLE_NODES: usize = 1024;
/// Longest schedule (steps).
pub const MAX_SCHEDULE_LEN: usize = 65536;
/// Largest per-node output width accepted by [`pebble_peak`].
pub const MAX_NODE_WIDTH: u64 = 4294967296;

pub open spec fn shape_ok(parent: Seq<u32>) -> bool {
    &&& 1 <= parent.len() <= MAX_PEBBLE_NODES
    &&& parent[parent.len() - 1] as int == parent.len() - 1
    &&& forall|i: int| 0 <= i < parent.len() - 1 ==> i < parent[i] as int && (parent[i] as int) < parent.len()
}

pub open spec fn schedule_shape_ok(k: int, ops: Seq<bool>, nodes: Seq<u32>) -> bool {
    &&& ops.len() == nodes.len()
    &&& nodes.len() <= MAX_SCHEDULE_LEN
    &&& forall|t: int| 0 <= t < nodes.len() ==> (nodes[t] as int) < k
}

/// Pebbles after the first `t` steps.
pub open spec fn state(k: nat, ops: Seq<bool>, nodes: Seq<u32>, t: int) -> Seq<bool>
    decreases t,
{
    if t <= 0 {
        Seq::new(k, |i: int| false)
    } else {
        state(k, ops, nodes, t - 1).update(nodes[t - 1] as int, ops[t - 1])
    }
}

pub open spec fn children_pebbled(parent: Seq<u32>, s: Seq<bool>, v: int) -> bool {
    forall|c: int| 0 <= c < parent.len() - 1 && parent[c] as int == v ==> s[c]
}

/// Rule 1: a compute finds its node unpebbled and all its children pebbled.
pub open spec fn computes_ok(parent: Seq<u32>, ops: Seq<bool>, nodes: Seq<u32>) -> bool {
    forall|t: int| 0 <= t < nodes.len() && ops[t] ==> {
        let s = #[trigger] state(parent.len(), ops, nodes, t);
        &&& !s[nodes[t] as int]
        &&& children_pebbled(parent, s, nodes[t] as int)
    }
}

/// Rule 2: an uncompute finds its node pebbled and all its children pebbled.
pub open spec fn uncomputes_ok(parent: Seq<u32>, ops: Seq<bool>, nodes: Seq<u32>) -> bool {
    forall|t: int| 0 <= t < nodes.len() && !ops[t] ==> {
        let s = #[trigger] state(parent.len(), ops, nodes, t);
        &&& s[nodes[t] as int]
        &&& children_pebbled(parent, s, nodes[t] as int)
    }
}

/// Rule 3: only the root is pebbled at the end.
pub open spec fn final_root_only(parent: Seq<u32>, ops: Seq<bool>, nodes: Seq<u32>) -> bool {
    let s = state(parent.len(), ops, nodes, nodes.len() as int);
    forall|i: int| 0 <= i < parent.len() ==> s[i] == (i == parent.len() - 1)
}

/// Weighted live set of `s[0..n]`.
pub open spec fn live(s: Seq<bool>, w: Seq<u64>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { live(s, w, n - 1) + if s[n - 1] { w[n - 1] as int } else { 0 } }
}

pub open spec fn ones(k: nat) -> Seq<u64> { Seq::new(k, |i: int| 1u64) }

pub open spec fn live_count(s: Seq<bool>) -> int { live(s, ones(s.len()), s.len() as int) }

/// Rule 4: the live-pebble count never exceeds `declared`.
pub open spec fn peak_within(parent: Seq<u32>, ops: Seq<bool>, nodes: Seq<u32>, declared: int) -> bool {
    forall|t: int| 0 <= t <= nodes.len() ==> live_count(#[trigger] state(parent.len(), ops, nodes, t)) <= declared
}

pub open spec fn schedule_ok(parent: Seq<u32>, ops: Seq<bool>, nodes: Seq<u32>, declared: int) -> bool {
    &&& shape_ok(parent)
    &&& schedule_shape_ok(parent.len() as int, ops, nodes)
    &&& computes_ok(parent, ops, nodes)
    &&& uncomputes_ok(parent, ops, nodes)
    &&& final_root_only(parent, ops, nodes)
    &&& peak_within(parent, ops, nodes, declared)
}

/// Every uncompute of a node is preceded by a compute of that node.
pub open spec fn uncompute_follows_compute(ops: Seq<bool>, nodes: Seq<u32>) -> bool {
    forall|t: int| 0 <= t < nodes.len() && !ops[t] ==>
        exists|u: int| 0 <= u < t && ops[u] && #[trigger] nodes[u] == nodes[t]
}

/// Maximum weighted live set over states `0..=t`.
pub open spec fn peak_upto(k: nat, w: Seq<u64>, ops: Seq<bool>, nodes: Seq<u32>, t: int) -> int
    decreases t,
{
    let here = live(state(k, ops, nodes, t), w, k as int);
    if t <= 0 {
        here
    } else {
        let before = peak_upto(k, w, ops, nodes, t - 1);
        if before >= here { before } else { here }
    }
}

/// Number of steps among the first `t` that touch `node`.
pub open spec fn multiplicity(nodes: Seq<u32>, node: u32, t: int) -> int
    decreases t,
{
    if t <= 0 { 0 } else { multiplicity(nodes, node, t - 1) + if nodes[t - 1] == node { 1int } else { 0int } }
}

proof fn lemma_state_len(k: nat, ops: Seq<bool>, nodes: Seq<u32>, t: int)
    ensures state(k, ops, nodes, t).len() == k,
    decreases t,
{
    if t > 0 { lemma_state_len(k, ops, nodes, t - 1); }
}

proof fn lemma_live_update(s: Seq<bool>, w: Seq<u64>, n: int, v: int, b: bool)
    requires 0 <= v < s.len(), 0 <= n <= s.len(),
    ensures
        live(s.update(v, b), w, n) == live(s, w, n)
            + if v < n { (if b { w[v] as int } else { 0int }) - (if s[v] { w[v] as int } else { 0int }) } else { 0int },
    decreases n,
{
    if n > 0 { lemma_live_update(s, w, n - 1, v, b); }
}

proof fn lemma_live_bound(s: Seq<bool>, w: Seq<u64>, n: int, m: int)
    requires 0 <= n <= w.len(), forall|i: int| 0 <= i < w.len() ==> w[i] as int <= m, m >= 0,
    ensures 0 <= live(s, w, n) <= n * m,
    decreases n,
{
    if n > 0 {
        lemma_live_bound(s, w, n - 1, m);
        assert((n - 1) * m + m == n * m) by(nonlinear_arith);
    }
}

proof fn lemma_live_zero(k: nat, w: Seq<u64>, n: int)
    requires 0 <= n <= k,
    ensures live(Seq::new(k, |i: int| false), w, n) == 0,
    decreases n,
{
    if n > 0 { lemma_live_zero(k, w, n - 1); }
}

proof fn lemma_pebbled_was_computed(k: nat, ops: Seq<bool>, nodes: Seq<u32>, t: int, v: int)
    requires
        0 <= t <= nodes.len(), ops.len() == nodes.len(), 0 <= v < k,
        state(k, ops, nodes, t)[v],
        forall|u: int| 0 <= u < nodes.len() ==> (nodes[u] as int) < k,
    ensures exists|u: int| 0 <= u < t && ops[u] && nodes[u] as int == v,
    decreases t,
{
    lemma_state_len(k, ops, nodes, t);
    if t > 0 {
        lemma_state_len(k, ops, nodes, t - 1);
        if nodes[t - 1] as int == v {
            assert(ops[t - 1]);
        } else {
            lemma_pebbled_was_computed(k, ops, nodes, t - 1, v);
            let u = choose|u: int| 0 <= u < t - 1 && ops[u] && nodes[u] as int == v;
            assert(0 <= u < t && ops[u] && nodes[u] as int == v);
        }
    }
}

proof fn lemma_accepted_uncompute_follows_compute(parent: Seq<u32>, ops: Seq<bool>, nodes: Seq<u32>, declared: int)
    requires schedule_ok(parent, ops, nodes, declared),
    ensures uncompute_follows_compute(ops, nodes),
{
    assert forall|t: int| 0 <= t < nodes.len() && !ops[t] implies
        exists|u: int| 0 <= u < t && ops[u] && #[trigger] nodes[u] == nodes[t] by {
        assert(state(parent.len(), ops, nodes, t)[nodes[t] as int]);
        lemma_pebbled_was_computed(parent.len(), ops, nodes, t, nodes[t] as int);
        let u = choose|u: int| 0 <= u < t && ops[u] && nodes[u] as int == nodes[t] as int;
        assert(nodes[u] == nodes[t]);
    };
}

fn shape_check(parent: &[u32]) -> (ok: bool)
    ensures ok <==> shape_ok(parent@),
{
    let k = parent.len();
    if k == 0 || k > MAX_PEBBLE_NODES { return false; }
    if parent[k - 1] as usize != k - 1 { return false; }
    let mut i: usize = 0;
    while i < k - 1
        invariant
            1 <= k <= MAX_PEBBLE_NODES, k == parent@.len(), 0 <= i <= k - 1,
            parent@[k - 1] as int == k - 1,
            forall|j: int| 0 <= j < i ==> j < parent@[j] as int && (parent@[j] as int) < k,
        decreases k - 1 - i,
    {
        let p = parent[i] as usize;
        if !(i < p && p < k) { return false; }
        i = i + 1;
    }
    true
}

fn nodes_in_range(k: usize, nodes: &[u32]) -> (ok: bool)
    ensures ok <==> forall|t: int| 0 <= t < nodes@.len() ==> (nodes@[t] as int) < k,
{
    let mut t: usize = 0;
    while t < nodes.len()
        invariant 0 <= t <= nodes@.len(), forall|u: int| 0 <= u < t ==> (nodes@[u] as int) < k,
        decreases nodes@.len() - t,
    {
        if nodes[t] as usize >= k { return false; }
        t = t + 1;
    }
    true
}

fn empty_state(k: usize) -> (s: Vec<bool>)
    ensures s@ == Seq::new(k as nat, |i: int| false),
{
    let mut s: Vec<bool> = Vec::new();
    while s.len() < k
        invariant s.len() <= k, forall|i: int| 0 <= i < s@.len() ==> !s@[i],
        decreases k - s.len(),
    {
        s.push(false);
    }
    assert(s@ =~= Seq::new(k as nat, |i: int| false));
    s
}

/// Do all children of `v` hold a pebble in `s`?
fn children_check(parent: &[u32], s: &Vec<bool>, v: usize) -> (ok: bool)
    requires 1 <= parent@.len(), s@.len() == parent@.len(),
    ensures ok <==> children_pebbled(parent@, s@, v as int),
{
    let k = parent.len();
    let mut c: usize = 0;
    while c < k - 1
        invariant
            k == parent@.len(), 1 <= k, s@.len() == k, 0 <= c <= k - 1,
            forall|d: int| 0 <= d < c && parent@[d] as int == v ==> s@[d],
        decreases k - 1 - c,
    {
        if parent[c] as usize == v && !s[c] { return false; }
        c = c + 1;
    }
    true
}

/// Is `(ops, nodes)` a legal reversible pebbling of the tree `parent` whose live-pebble
/// count never exceeds `declared_peak`? Malformed or over-cap inputs return `false`.
pub fn pebble_schedule_ok(parent: &[u32], ops: &[bool], nodes: &[u32], declared_peak: u64) -> (ok: bool)
    ensures
        ok <==> schedule_ok(parent@, ops@, nodes@, declared_peak as int),
        ok ==> uncompute_follows_compute(ops@, nodes@),
{
    if !shape_check(parent) { return false; }
    let k = parent.len();
    if ops.len() != nodes.len() || nodes.len() > MAX_SCHEDULE_LEN { return false; }
    if !nodes_in_range(k, nodes) { return false; }
    let ghost kk: nat = k as nat;
    let mut s = empty_state(k);
    proof {
        lemma_live_zero(kk, ones(kk), k as int);
        assert(s@ =~= state(kk, ops@, nodes@, 0));
    }
    let mut count: u64 = 0;
    let n = nodes.len();
    let mut t: usize = 0;
    while t < n
        invariant
            shape_ok(parent@), k == parent@.len(), kk == k, n == nodes@.len(), n == ops@.len(),
            schedule_shape_ok(k as int, ops@, nodes@),
            0 <= t <= n,
            s@ == state(kk, ops@, nodes@, t as int),
            count as int == live_count(s@),
            count <= k,
            forall|u: int| 0 <= u <= t ==> live_count(#[trigger] state(kk, ops@, nodes@, u)) <= declared_peak as int,
            forall|u: int| 0 <= u < t && ops@[u] ==> {
                let su = #[trigger] state(kk, ops@, nodes@, u);
                !su[nodes@[u] as int] && children_pebbled(parent@, su, nodes@[u] as int)
            },
            forall|u: int| 0 <= u < t && !ops@[u] ==> {
                let su = #[trigger] state(kk, ops@, nodes@, u);
                su[nodes@[u] as int] && children_pebbled(parent@, su, nodes@[u] as int)
            },
        decreases n - t,
    {
        proof { lemma_state_len(kk, ops@, nodes@, t as int); }
        let v = nodes[t] as usize;
        let op = ops[t];
        if op == s[v] {
            proof {
                if op {
                    assert(!computes_ok(parent@, ops@, nodes@));
                } else {
                    assert(!uncomputes_ok(parent@, ops@, nodes@));
                }
            }
            return false;
        }
        if !children_check(parent, &s, v) {
            proof {
                if op {
                    assert(!computes_ok(parent@, ops@, nodes@));
                } else {
                    assert(!uncomputes_ok(parent@, ops@, nodes@));
                }
            }
            return false;
        }
        proof {
            lemma_live_update(s@, ones(kk), k as int, v as int, op);
            assert(s@.update(v as int, op).len() == kk);
            lemma_live_bound(s@.update(v as int, op), ones(kk), k as int, 1);
        }
        s.set(v, op);
        if op { count = count + 1; } else { count = count - 1; }
        proof {
            assert(s@ == state(kk, ops@, nodes@, t as int + 1));
            lemma_live_bound(s@, ones(kk), k as int, 1);
        }
        if count > declared_peak {
            proof {
                assert(live_count(state(kk, ops@, nodes@, t as int + 1)) > declared_peak as int);
                assert(!peak_within(parent@, ops@, nodes@, declared_peak as int));
            }
            return false;
        }
        t = t + 1;
    }
    proof { lemma_state_len(kk, ops@, nodes@, n as int); }
    let mut i: usize = 0;
    while i < k
        invariant
            s@ == state(kk, ops@, nodes@, nodes@.len() as int), n == nodes@.len(),
            k == parent@.len(), kk == k, 0 <= i <= k, s@.len() == k,
            forall|j: int| 0 <= j < i ==> s@[j] == (j == k - 1),
        decreases k - i,
    {
        if s[i] != (i == k - 1) {
            proof {
                assert(s@ == state(kk, ops@, nodes@, nodes@.len() as int));
                assert(!final_root_only(parent@, ops@, nodes@));
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(schedule_ok(parent@, ops@, nodes@, declared_peak as int));
        lemma_accepted_uncompute_follows_compute(parent@, ops@, nodes@, declared_peak as int);
    }
    true
}

/// Maximum width-weighted live set over the schedule (states `0..=L`). `None` when the
/// shape, the schedule lengths, a node index or a width is out of range. Legality of
/// the schedule is [`pebble_schedule_ok`]'s job; this only measures.
pub fn pebble_peak(parent: &[u32], widths: &[u64], ops: &[bool], nodes: &[u32]) -> (peak: Option<u64>)
    ensures
        peak.is_some() <==> (
            shape_ok(parent@) && schedule_shape_ok(parent@.len() as int, ops@, nodes@)
            && widths@.len() == parent@.len()
            && forall|i: int| 0 <= i < widths@.len() ==> widths@[i] <= MAX_NODE_WIDTH),
        peak.is_some() ==> peak.unwrap() as int == peak_upto(parent@.len(), widths@, ops@, nodes@, nodes@.len() as int),
{
    if !shape_check(parent) { return None; }
    let k = parent.len();
    if widths.len() != k || ops.len() != nodes.len() || nodes.len() > MAX_SCHEDULE_LEN { return None; }
    if !nodes_in_range(k, nodes) { return None; }
    let mut i: usize = 0;
    while i < k
        invariant k == widths@.len(), 0 <= i <= k, forall|j: int| 0 <= j < i ==> widths@[j] <= MAX_NODE_WIDTH,
        decreases k - i,
    {
        if widths[i] > MAX_NODE_WIDTH { return None; }
        i = i + 1;
    }
    let ghost kk: nat = k as nat;
    let mut s = empty_state(k);
    proof {
        lemma_live_zero(kk, widths@, k as int);
        assert(s@ =~= state(kk, ops@, nodes@, 0));
    }
    let mut cur: u64 = 0;
    let mut best: u64 = 0;
    let n = nodes.len();
    let mut t: usize = 0;
    while t < n
        invariant
            k == parent@.len(), kk == k, k <= MAX_PEBBLE_NODES, k == widths@.len(),
            n == nodes@.len(), n == ops@.len(),
            schedule_shape_ok(k as int, ops@, nodes@),
            forall|j: int| 0 <= j < k ==> widths@[j] <= MAX_NODE_WIDTH,
            0 <= t <= n,
            s@ == state(kk, ops@, nodes@, t as int),
            cur as int == live(s@, widths@, k as int),
            best as int == peak_upto(kk, widths@, ops@, nodes@, t as int),
            cur <= best,
        decreases n - t,
    {
        proof { lemma_state_len(kk, ops@, nodes@, t as int); }
        let v = nodes[t] as usize;
        let op = ops[t];
        let wv = widths[v];
        proof {
            lemma_live_update(s@, widths@, k as int, v as int, op);
            lemma_live_bound(s@.update(v as int, op), widths@, k as int, MAX_NODE_WIDTH as int);
        }
        let old_on = s[v];
        s.set(v, op);
        proof {
            assert(s@ == state(kk, ops@, nodes@, t as int + 1));
            lemma_live_bound(s@, widths@, k as int, MAX_NODE_WIDTH as int);
            assert(k * (MAX_NODE_WIDTH as int) <= 1024 * 4294967296) by(nonlinear_arith)
                requires k <= 1024;
        }
        if old_on && !op { cur = cur - wv; } else if !old_on && op { cur = cur + wv; }
        if cur > best { best = cur; }
        t = t + 1;
    }
    Some(best)
}

/// How many times `node` is executed (computed plus uncomputed) by the schedule.
pub fn pebble_cost_multiplicity(nodes: &[u32], node: u32) -> (m: u64)
    requires nodes@.len() <= MAX_SCHEDULE_LEN,
    ensures m as int == multiplicity(nodes@, node, nodes@.len() as int),
{
    let mut m: u64 = 0;
    let mut t: usize = 0;
    while t < nodes.len()
        invariant
            nodes@.len() <= MAX_SCHEDULE_LEN, 0 <= t <= nodes@.len(),
            m as int == multiplicity(nodes@, node, t as int), m <= t,
        decreases nodes@.len() - t,
    {
        if nodes[t] == node { m = m + 1; }
        t = t + 1;
    }
    m
}

} // verus!
