//! The one composition pricer: fold a preorder token encoding of a design tree
//! over per-node costs.
//!
//! Tokens, all `u32`: `0, idx` a node; `1, arity` a sequence; `2, arity` a
//! parallel block; `3, controls` a control; `4` an adjoint; `5, lo, hi` a
//! repeat; `6, arity, frame_lo, frame_hi` a tree node with `arity >= 2`
//! children (its own part first); `7, lo, hi` a window step; `8, slot` a module; `9, scope, form`
//! an overlay. A `u64` payload is carried low half first. The slice must be
//! exactly one tree, with no tokens left over.
//!
//! The kernel range-checks only the node index, against the cost table. The
//! slot, scope and form indices are opaque here; the schema checks those.
//!
//! Connector nesting deeper than `MAX_FOLD_DEPTH` is refused rather than
//! folded, and every total is computed with checked arithmetic: a total that
//! does not fit is reported, never wrapped.
#![forbid(unsafe_code)]

mod grammar;
use vstd::prelude::*;

verus! {

/// What one node of a design tree costs: exact T numerator, Toffoli count,
/// peak width, and `live`, the width it holds resident on entry and on exit
/// (nodes are clean: the width after equals the width before). A provider
/// that draws no distinction between scratch and resident width sets
/// `live = peak`, and then a parallel block's peak is the plain sum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeCost {
    pub t_num: u128,
    pub toffoli: u128,
    pub peak: u64,
    pub live: u64,
}

/// What a whole design tree costs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoldOut {
    pub t_num: u128,
    pub t_ceil: u128,
    pub toffoli: u128,
    pub peak: u64,
    pub live: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldError {
    Malformed,
    Overflow,
    TooDeep,
}

pub const MAX_FOLD_DEPTH: usize = 256;

// ============================================================================
// Machine values
// ============================================================================
#[derive(Clone, Copy)]
struct Val {
    t_num: u128,
    toffoli: u128,
    peak: u64,
    live: u64,
    dep: u32,
}

#[derive(Clone, Copy)]
struct Frame {
    tag: u32,
    aux: u64,
    rem: u64,
    acc: Val,
}

spec fn val_abs(v: Val) -> grammar::Cost4 {
    grammar::Cost4 {
        t_num: v.t_num as int,
        toffoli: v.toffoli as int,
        peak: v.peak as int,
        live: v.live as int,
        dep: v.dep as int,
    }
}

spec fn frame_abs(f: Frame) -> grammar::FrameS {
    grammar::FrameS { tag: f.tag, aux: f.aux as int, rem: f.rem as int, acc: val_abs(f.acc) }
}

spec fn frames_abs(fs: Seq<Frame>, d: int) -> Seq<grammar::FrameS> {
    Seq::new(d as nat, |j: int| frame_abs(fs[j]))
}

spec fn sum_rem(fs: Seq<Frame>, d: int) -> int
    decreases d,
{
    if d <= 0 {
        0int
    } else {
        sum_rem(fs, d - 1) + fs[d - 1].rem as int
    }
}

proof fn sum_rem_nonneg(fs: Seq<Frame>, d: int)
    ensures
        sum_rem(fs, d) >= 0,
        d >= 1 ==> sum_rem(fs, d) >= fs[d - 1].rem,
    decreases d,
{
    if d > 0 {
        sum_rem_nonneg(fs, d - 1);
    }
}

proof fn sum_rem_same(fs: Seq<Frame>, gs: Seq<Frame>, d: int)
    requires
        0 <= d,
        forall|j: int| 0 <= j < d ==> fs[j] == gs[j],
    ensures
        sum_rem(fs, d) == sum_rem(gs, d),
    decreases d,
{
    if d > 0 {
        sum_rem_same(fs, gs, d - 1);
    }
}

proof fn sum_rem_update(fs: Seq<Frame>, d: int, k: int, f: Frame)
    requires
        0 <= k < d <= fs.len(),
    ensures
        sum_rem(fs.update(k, f), d) == sum_rem(fs, d) - fs[k].rem + f.rem,
    decreases d,
{
    if k == d - 1 {
        sum_rem_same(fs.update(k, f), fs, d - 1);
    } else {
        sum_rem_update(fs, d - 1, k, f);
    }
}

/// The cost table the fold reads: the caller's, or node `ind` counted once.
spec fn cost_seq(n: int, costs: Seq<NodeCost>, ind: int) -> Seq<NodeCost> {
    if 0 <= ind < n {
        grammar::indicator(n, ind)
    } else {
        costs
    }
}

fn zero_val() -> (v: Val)
    ensures
        val_abs(v) == grammar::zero4(),
{
    Val { t_num: 0, toffoli: 0, peak: 0, live: 0, dep: 0 }
}

// ============================================================================
// Header reading
// ============================================================================
/// Read the header at `i`: its token count, its arity, and its payload.
fn read_header(tokens: &[u32], n_nodes: usize, i: usize) -> (r: Option<(usize, u64, u64)>)
    requires
        i < tokens.len(),
    ensures
        match r {
            Some(x) => grammar::header(n_nodes as int, tokens@, i as int) && x.0
                == grammar::hdr_len(tokens@, i as int) && x.1 as int == grammar::arity(
                tokens@,
                i as int,
            ) && x.2 as int == grammar::aux(tokens@, i as int) && x.0 >= 1,
            None => !grammar::header(n_nodes as int, tokens@, i as int),
        },
{
    let tag = tokens[i];
    if tag == 4 {
        return Some((1, 1, 0));
    }
    if tag > 9 {
        return None;
    }
    let avail = tokens.len() - i;
    if avail < 2 {
        return None;
    }
    let p1 = tokens[i + 1];
    if tag == 0 {
        if (p1 as usize) < n_nodes {
            Some((2, 0, 0))
        } else {
            None
        }
    } else if tag == 1 || tag == 2 {
        if p1 >= 1 {
            Some((2, p1 as u64, 0))
        } else {
            None
        }
    } else if tag == 3 {
        if p1 >= 1 {
            Some((2, 1, 0))
        } else {
            None
        }
    } else if tag == 8 {
        Some((2, 1, 0))
    } else if tag == 5 || tag == 7 {
        if avail < 3 {
            return None;
        }
        let hi = tokens[i + 2] as u64;
        assert(hi * 4294967296 <= 18446744069414584320u64) by (nonlinear_arith)
            requires
                hi <= 4294967295u64,
        ;
        let k = (p1 as u64) + hi * 4294967296;
        if k >= 1 {
            Some((3, 1, k))
        } else {
            None
        }
    } else if tag == 9 {
        if avail < 3 {
            None
        } else {
            Some((3, 1, 0))
        }
    } else {
        if avail < 4 {
            return None;
        }
        if p1 < 2 {
            return None;
        }
        let hi = tokens[i + 3] as u64;
        assert(hi * 4294967296 <= 18446744069414584320u64) by (nonlinear_arith)
            requires
                hi <= 4294967295u64,
        ;
        let fr = (tokens[i + 2] as u64) + hi * 4294967296;
        Some((4, p1 as u64, fr))
    }
}

/// The leaf value of node `idx`, from the cost table or as one occurrence.
fn leaf_val(costs: &[NodeCost], n_nodes: usize, ind: usize, idx: usize) -> (v: Val)
    requires
        idx < n_nodes,
        ind >= n_nodes ==> costs.len() == n_nodes,
    ensures
        val_abs(v) == grammar::leaf_cost(
            cost_seq(n_nodes as int, costs@, ind as int),
            idx as int,
        ),
{
    if ind < n_nodes {
        Val {
            t_num: if idx == ind {
                1u128
            } else {
                0u128
            },
            toffoli: 0,
            peak: 0,
            live: 0,
            dep: 0,
        }
    } else {
        let c = costs[idx];
        Val { t_num: c.t_num, toffoli: c.toffoli, peak: c.peak, live: c.live, dep: 0 }
    }
}

// ============================================================================
// The composition law, in machine arithmetic
// ============================================================================
/// Fold one finished child into an open connector's accumulator.
fn combine_exec(tag: u32, a: Val, v: Val) -> (r: Option<Val>)
    ensures
        match r {
            Some(o) => val_abs(o) == grammar::combine(tag, val_abs(a), val_abs(v)),
            None => !grammar::fits(grammar::combine(tag, val_abs(a), val_abs(v))),
        },
{
    let t_num = match a.t_num.checked_add(v.t_num) {
        Some(x) => x,
        None => return None,
    };
    let toffoli = match a.toffoli.checked_add(v.toffoli) {
        Some(x) => x,
        None => return None,
    };
    let dep = if a.dep >= v.dep {
        a.dep
    } else {
        v.dep
    };
    if tag == 2 {
        let p1 = match a.peak.checked_add(v.live) {
            Some(x) => x,
            None => return None,
        };
        let p2 = match v.peak.checked_add(a.live) {
            Some(x) => x,
            None => return None,
        };
        let live = match a.live.checked_add(v.live) {
            Some(x) => x,
            None => return None,
        };
        Some(
            Val {
                t_num,
                toffoli,
                peak: if p1 >= p2 {
                    p1
                } else {
                    p2
                },
                live,
                dep,
            },
        )
    } else {
        Some(
            Val {
                t_num,
                toffoli,
                peak: if a.peak >= v.peak {
                    a.peak
                } else {
                    v.peak
                },
                live: if a.live >= v.live {
                    a.live
                } else {
                    v.live
                },
                dep,
            },
        )
    }
}

/// Close an open connector over the children it read.
fn finish_exec(tag: u32, x: u64, a: Val) -> (r: Option<Val>)
    requires
        a.dep < 0xffff_ffffu32,
    ensures
        match r {
            Some(o) => val_abs(o) == grammar::finish(tag, x as int, val_abs(a)),
            None => !grammar::fits(grammar::finish(tag, x as int, val_abs(a))),
        },
{
    let dep = a.dep + 1;
    if tag == 5 || tag == 7 {
        let t_num = match a.t_num.checked_mul(x as u128) {
            Some(y) => y,
            None => return None,
        };
        let toffoli = match a.toffoli.checked_mul(x as u128) {
            Some(y) => y,
            None => return None,
        };
        Some(Val { t_num, toffoli, peak: a.peak, live: a.live, dep })
    } else if tag == 6 {
        let peak = match a.peak.checked_add(x) {
            Some(y) => y,
            None => return None,
        };
        let live = match a.live.checked_add(x) {
            Some(y) => y,
            None => return None,
        };
        Some(Val { t_num: a.t_num, toffoli: a.toffoli, peak, live, dep })
    } else {
        Some(Val { t_num: a.t_num, toffoli: a.toffoli, peak: a.peak, live: a.live, dep })
    }
}

// ============================================================================
// The fold
// ============================================================================
/// The one composition pricer. `ind < n_nodes` prices occurrences of node
/// `ind` instead of the cost table.
fn core(tokens: &[u32], n_nodes: usize, costs: &[NodeCost], ind: usize, t_den: u128) -> (r: Result<
    FoldOut,
    FoldError,
>)
    requires
        t_den >= 1,
        ind >= n_nodes ==> costs.len() == n_nodes,
    ensures
        ({
            let n = n_nodes as int;
            let t = tokens@;
            let c = cost_seq(n, costs@, ind as int);
            let rc = grammar::root_cost(n, t, c);
            let valid = grammar::one(n, t, 0, t.len() as int);
            &&& match r {
                Ok(o) => valid && o.t_num as int == rc.t_num && o.toffoli as int == rc.toffoli
                    && o.peak as int == rc.peak && o.live as int == rc.live && o.t_ceil as int
                    == grammar::ceil_div(rc.t_num, t_den as int),
                Err(FoldError::Malformed) => !valid,
                Err(FoldError::TooDeep) => !valid || rc.dep > MAX_FOLD_DEPTH,
                Err(FoldError::Overflow) => !valid || !grammar::fits(rc),
            }
            &&& valid && rc.dep <= MAX_FOLD_DEPTH && grammar::fits(rc) ==> r is Ok
        }),
{
    let ghost n = n_nodes as int;
    let ghost t = tokens@;
    let ghost c = cost_seq(n, costs@, ind as int);
    let ghost rc = grammar::root_cost(n, t, c);
    let ghost valid = grammar::one(n, t, 0, t.len() as int);
    let mut frames: [Frame; MAX_FOLD_DEPTH] = [Frame { tag: 1, aux: 0, rem: 0, acc: zero_val() }
        ; MAX_FOLD_DEPTH];
    let mut d: usize = 0;
    let mut i: usize = 0;
    let mut absorbing: bool = false;
    let mut v: Val = zero_val();
    let ghost mut ends: Seq<int> = Seq::empty();
    let ghost mut pending: int = 1;
    proof {
        grammar::singleton(n, t);
        assert(frames_abs(frames@, 0) =~= Seq::empty());
    }
    loop
        invariant
            n == n_nodes as int,
            t == tokens@,
            c == cost_seq(n, costs@, ind as int),
            rc == grammar::root_cost(n, t, c),
            valid == grammar::one(n, t, 0, t.len() as int),
            t_den >= 1,
            ind >= n_nodes ==> costs.len() == n_nodes,
            i <= tokens.len(),
            d <= MAX_FOLD_DEPTH,
            frames@.len() == MAX_FOLD_DEPTH,
            ends.len() == d,
            pending >= 0,
            pending == sum_rem(frames@, d as int) + if !absorbing && d == 0 {
                1int
            } else {
                0int
            },
            !absorbing && d == 0 ==> i == 0,
            forall|j: int|
                0 <= j < d ==> (#[trigger] frames@[j]).tag != 0 && frames@[j].tag <= 9 && (
                frames@[j].tag == 5 || frames@[j].tag == 7 ==> frames@[j].aux >= 1)
                    && frames@[j].acc.dep + j + 1 <= MAX_FOLD_DEPTH,
            absorbing ==> v.dep + d <= MAX_FOLD_DEPTH,
            valid <==> grammar::forest(n, t, i as int, t.len() as int, pending),
            valid ==> grammar::wf_chain(n, t, frames_abs(frames@, d as int), ends, i as int),
            valid && absorbing ==> rc == grammar::dabsorb(
                n,
                t,
                c,
                frames_abs(frames@, d as int),
                ends,
                i as int,
                val_abs(v),
            ),
            valid && !absorbing ==> rc == grammar::dparse(
                n,
                t,
                c,
                frames_abs(frames@, d as int),
                ends,
                i as int,
            ),
            !absorbing && d > 0 ==> frames@[d - 1].rem >= 1,
        decreases
                tokens.len() - i,
                d,
                if absorbing {
                    1int
                } else {
                    0int
                },
    {
        proof {
            assert(grammar::frames_sane(frames_abs(frames@, d as int))) by {
                assert forall|j: int| 0 <= j < d implies #[trigger] grammar::nonneg(
                    frames_abs(frames@, d as int)[j].acc,
                ) && (frames_abs(frames@, d as int)[j].tag == 5 || frames_abs(
                    frames@,
                    d as int,
                )[j].tag == 7 ==> frames_abs(frames@, d as int)[j].aux >= 1) && frames_abs(
                    frames@,
                    d as int,
                )[j].aux >= 0 by {
                    assert(frames@[j].tag == 5 || frames@[j].tag == 7 ==> frames@[j].aux >= 1);
                }
            }
        }
        if absorbing {
            if d == 0 {
                proof {
                    grammar::finished(n, t, i as int, pending);
                }
                if i != tokens.len() {
                    return Err(FoldError::Malformed);
                }
                proof {
                    assert(valid);
                    assert(rc == val_abs(v));
                }
                let t_ceil = if v.t_num == 0 {
                    0u128
                } else {
                    let q = v.t_num / t_den;
                    let r0 = v.t_num % t_den;
                    if r0 == 0 {
                        q
                    } else {
                        proof {
                            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(
                                v.t_num as int,
                                t_den as int,
                            );
                            assert(q < v.t_num) by (nonlinear_arith)
                                requires
                                    t_den >= 1,
                                    r0 >= 1,
                                    v.t_num == t_den * q + r0,
                            ;
                        }
                        q + 1
                    }
                };
                return Ok(
                    FoldOut {
                        t_num: v.t_num,
                        t_ceil,
                        toffoli: v.toffoli,
                        peak: v.peak,
                        live: v.live,
                    },
                );
            }
            let k = d - 1;
            let f = frames[k];
            let ghost fa = frames_abs(frames@, d as int);
            proof {
                grammar::dabsorb_ge_acc(n, t, c, fa, ends, i as int, val_abs(v));
            }
            let acc2 = match combine_exec(f.tag, f.acc, v) {
                Some(x) => x,
                None => return Err(FoldError::Overflow),
            };
            if f.rem == 0 {
                let w = match finish_exec(f.tag, f.aux, acc2) {
                    Some(x) => x,
                    None => return Err(FoldError::Overflow),
                };
                proof {
                    if valid {
                        grammar::pop_step(n, t, c, fa, ends, i as int, val_abs(v));
                        assert(frames_abs(frames@, k as int) =~= fa.take(k as int));
                    }
                    ends = ends.take(k as int);
                }
                d = k;
                v = w;
            } else {
                let g = Frame { tag: f.tag, aux: f.aux, rem: f.rem, acc: acc2 };
                proof {
                    if valid {
                        grammar::keep_step(n, t, c, fa, ends, i as int, val_abs(v));
                    }
                }
                let ghost before = frames@;
                frames[k] = g;
                proof {
                    assert(frames_abs(frames@, d as int) =~= fa.update(
                        k as int,
                        grammar::FrameS {
                            acc: grammar::combine(f.tag, frame_abs(f).acc, val_abs(v)),
                            ..fa[k as int]
                        },
                    ));
                    assert(frames@ =~= before.update(k as int, g));
                    sum_rem_update(before, d as int, k as int, g);
                }
                absorbing = false;
            }
        } else {
            if i >= tokens.len() {
                proof {
                    grammar::finished(n, t, i as int, pending);
                }
                return Err(FoldError::Malformed);
            }
            let ghost fa = frames_abs(frames@, d as int);
            let ghost m = grammar::tree_end(n, t, fa, ends, i as int);
            proof {
                sum_rem_nonneg(frames@, d as int);
                grammar::step(n, t, i as int, pending);
            }
            let hdr = match read_header(tokens, n_nodes, i) {
                Some(x) => x,
                None => return Err(FoldError::Malformed),
            };
            let h = hdr.0;
            let ar = hdr.1;
            let ax = hdr.2;
            let tag = tokens[i];
            proof {
                if valid {
                    grammar::consume(n, t, c, fa, ends, i as int);
                }
            }
            let ghost before = frames@;
            if d > 0 {
                let mut f0 = frames[d - 1];
                f0.rem = f0.rem - 1;
                frames[d - 1] = f0;
                proof {
                    assert(frames@ =~= before.update((d - 1) as int, f0));
                    sum_rem_update(before, d as int, (d - 1) as int, f0);
                }
            }
            proof {
                assert(frames_abs(frames@, d as int) =~= grammar::dec_top(fa));
                assert(sum_rem(frames@, d as int) == pending - 1);
                pending = pending - 1 + ar as int;
            }
            let ghost mid_arr = frames@;
            if tag == 0 {
                let leaf = leaf_val(costs, n_nodes, ind, tokens[i + 1] as usize);
                proof {
                    if valid {
                        grammar::leaf_step(n, t, c, i as int, m);
                    }
                }
                v = leaf;
                i = i + 2;
                absorbing = true;
            } else {
                if d == MAX_FOLD_DEPTH {
                    proof {
                        if valid {
                            grammar::tcost_nonneg(n, t, c, i as int, m);
                            let s = if i + grammar::hdr_len(t, i as int) <= m {
                                i + grammar::hdr_len(t, i as int)
                            } else {
                                m
                            };
                            grammar::fcost_mono(
                                n,
                                t,
                                c,
                                s,
                                m,
                                grammar::arity(t, i as int),
                                grammar::zero4(),
                                t[i as int],
                            );
                            assert(grammar::tcost(n, t, c, i as int, m).dep >= 1);
                            grammar::dabsorb_mono(
                                n,
                                t,
                                c,
                                grammar::dec_top(fa),
                                ends,
                                m,
                                grammar::tcost(n, t, c, i as int, m),
                            );
                        }
                    }
                    return Err(FoldError::TooDeep);
                }
                let g = Frame { tag, aux: ax, rem: ar, acc: zero_val() };
                proof {
                    if valid {
                        grammar::push_step(n, t, c, grammar::dec_top(fa), ends, i as int, m, frame_abs(g));
                    }
                }
                frames[d] = g;
                proof {
                    ends = ends.push(m);
                    assert(frames_abs(frames@, (d + 1) as int) =~= grammar::dec_top(fa).push(
                        frame_abs(g),
                    ));
                    sum_rem_same(frames@, mid_arr, d as int);
                    assert(sum_rem(frames@, (d + 1) as int) == sum_rem(mid_arr, d as int)
                        + ar as int);
                }
                d = d + 1;
                i = i + h;
            }
        }
    }
}

/// Price a design tree: the exact T numerator, the T count it rounds up to,
/// the Toffoli count, and the peak and resident widths.
pub fn fold(tokens: &[u32], costs: &[NodeCost], t_den: u128) -> (r: Result<FoldOut, FoldError>)
    requires
        t_den >= 1,
    ensures
        ({
            let n = costs.len() as int;
            let t = tokens@;
            let rc = grammar::root_cost(n, t, costs@);
            let s = grammar::spec_fold(t, costs@, t_den as int);
            let valid = grammar::one(n, t, 0, t.len() as int);
            &&& match r {
                Ok(o) => valid && o.t_num as int == s.t_num && o.t_ceil as int == s.t_ceil
                    && o.toffoli as int == s.toffoli && o.peak as int == s.peak && o.live as int
                    == s.live,
                Err(FoldError::Malformed) => !valid,
                Err(FoldError::TooDeep) => !valid || rc.dep > MAX_FOLD_DEPTH,
                Err(FoldError::Overflow) => !valid || !grammar::fits(rc),
            }
            &&& valid && rc.dep <= MAX_FOLD_DEPTH && grammar::fits(rc) ==> r is Ok
        }),
{
    let r = core(tokens, costs.len(), costs, costs.len(), t_den);
    proof {
        assert(cost_seq(costs.len() as int, costs@, costs.len() as int) == costs@);
    }
    r
}

/// Count each node's occurrences, weighted by the repeats that enclose them.
/// `occ` must have one slot per node.
pub fn occurrences(tokens: &[u32], n_nodes: usize, occ: &mut [u128]) -> (r: Result<(), FoldError>)
    requires
        old(occ)@.len() == n_nodes,
    ensures
        final(occ)@.len() == n_nodes,
        r is Ok ==> grammar::one(n_nodes as int, tokens@, 0, tokens@.len() as int),
        r is Ok ==> forall|j: int|
            0 <= j < n_nodes ==> #[trigger] final(occ)@[j] as int == grammar::spec_occ(
                n_nodes as int,
                tokens@,
                j,
            ),
        r is Err && r.unwrap_err() == FoldError::Malformed ==> !grammar::one(
            n_nodes as int,
            tokens@,
            0,
            tokens@.len() as int,
        ),
        grammar::one(n_nodes as int, tokens@, 0, tokens@.len() as int) && (forall|j: int|
            #![trigger grammar::indicator(n_nodes as int, j)]
            0 <= j < n_nodes ==> grammar::fits(
                grammar::root_cost(n_nodes as int, tokens@, grammar::indicator(n_nodes as int, j)),
            ) && grammar::root_cost(
                n_nodes as int,
                tokens@,
                grammar::indicator(n_nodes as int, j),
            ).dep <= MAX_FOLD_DEPTH) ==> r is Ok,
{
    let empty: [NodeCost; 0] = [];
    if n_nodes == 0 {
        proof {
            if grammar::one(0, tokens@, 0, tokens@.len() as int) {
                grammar::no_nodes_no_tree(0, tokens@, 0, tokens@.len() as int);
            }
        }
        match core(tokens, 0, &empty, 0, 1) {
            Ok(_) => return Ok(()),
            Err(e) => return Err(e),
        }
    }
    let mut j: usize = 0;
    while j < n_nodes
        invariant
            j <= n_nodes,
            occ@.len() == n_nodes,
            n_nodes > 0,
            forall|x: int|
                0 <= x < j ==> #[trigger] occ@[x] as int == grammar::spec_occ(
                    n_nodes as int,
                    tokens@,
                    x,
                ),
            j > 0 ==> grammar::one(n_nodes as int, tokens@, 0, tokens@.len() as int),
        decreases n_nodes - j,
    {
        let out = match core(tokens, n_nodes, &empty, j, 1) {
            Ok(o) => o,
            Err(e) => {
                proof {
                    assert(cost_seq(n_nodes as int, empty@, j as int) =~= grammar::indicator(
                        n_nodes as int,
                        j as int,
                    ));
                    assert(!(grammar::one(n_nodes as int, tokens@, 0, tokens@.len() as int)
                        && grammar::fits(
                        grammar::root_cost(
                            n_nodes as int,
                            tokens@,
                            grammar::indicator(n_nodes as int, j as int),
                        ),
                    ) && grammar::root_cost(
                        n_nodes as int,
                        tokens@,
                        grammar::indicator(n_nodes as int, j as int),
                    ).dep <= MAX_FOLD_DEPTH));
                }
                return Err(e);
            },
        };
        occ[j] = out.t_num;
        j = j + 1;
    }
    Ok(())
}

} // verus!
