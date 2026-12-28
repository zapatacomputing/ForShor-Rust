//! Recursive, half-open interval grammar for the preorder design-tree encoding,
//! and the composition law the kernel folds over it.
//!
//! Scope index fields (`Module`'s slot, `Overlay`'s scope and form) are opaque
//! here: the kernel never range-checks them, the schema does. Only the node
//! index is checked, against the per-node cost table.
// The node cost table is read only by the specification, which the compiler
// erases: the import and the ghost records below have no compiled form.
#[allow(unused_imports)]
use crate::NodeCost;
use vstd::prelude::*;

verus! {

pub open spec fn boundary(start: int, mid: int, end: int) -> bool {
    start < mid <= end
}

/// Tokens of the header at `i`, including the tag itself.
pub open spec fn hdr_len(t: Seq<u32>, i: int) -> int {
    if t[i] == 4 {
        1int
    } else if t[i] == 5 || t[i] == 7 || t[i] == 9 {
        3int
    } else if t[i] == 6 {
        4int
    } else {
        2int
    }
}

/// Children the header at `i` declares.
pub open spec fn arity(t: Seq<u32>, i: int) -> int {
    if t[i] == 0 {
        0int
    } else if t[i] == 1 || t[i] == 2 {
        t[i + 1] as int
    } else if t[i] == 6 {
        2 * (t[i + 1] as int)
    } else {
        1int
    }
}

/// A `u64` payload carried as two tokens, low half first.
pub open spec fn pair64(t: Seq<u32>, lo: int) -> int {
    t[lo] as int + (t[lo + 1] as int) * 4294967296
}

/// The repeat count of `Repeat`/`WindowStep`, the frame of `TreeNode`, else 0.
pub open spec fn aux(t: Seq<u32>, i: int) -> int {
    if t[i] == 5 || t[i] == 7 {
        pair64(t, i + 1)
    } else if t[i] == 6 {
        pair64(t, i + 2)
    } else {
        0int
    }
}

pub open spec fn header(n: int, t: Seq<u32>, i: int) -> bool {
    &&& 0 <= i < t.len()
    &&& t[i] <= 9
    &&& i + hdr_len(t, i) <= t.len()
    &&& (t[i] == 0 ==> t[i + 1] < n)
    &&& (t[i] == 1 || t[i] == 2 || t[i] == 3 ==> t[i + 1] >= 1)
    &&& (t[i] == 5 || t[i] == 7 ==> aux(t, i) >= 1)
    &&& (t[i] == 6 ==> t[i + 1] >= 2)
}

pub open spec fn one(n: int, t: Seq<u32>, start: int, end: int) -> bool
    decreases end - start, 0int,
{
    &&& 0 <= start < end <= t.len()
    &&& header(n, t, start)
    &&& start + hdr_len(t, start) <= end
    &&& forest(n, t, start + hdr_len(t, start), end, arity(t, start))
}

pub open spec fn forest(n: int, t: Seq<u32>, start: int, end: int, count: int) -> bool
    decreases end - start, 1int,
{
    &&& 0 <= start <= end <= t.len()
    &&& if count == 0 {
        start == end
    } else {
        &&& count > 0
        &&& exists|mid: int| #[trigger] boundary(start, mid, end) && one(n, t, start, mid)
            && forest(n, t, mid, end, count - 1)
    }
}

// The split is existential: a node's children form their own contiguous
// forest, independent of the arities of the following siblings.
proof fn concatenate(n: int, t: Seq<u32>, start: int, end: int, left: int, right: int)
    requires
        0 <= start <= end <= t.len(),
        left >= 0,
        right >= 0,
    ensures
        forest(n, t, start, end, left + right) <==> exists|cut: int|
            start <= cut <= end && #[trigger] forest(n, t, start, cut, left) && forest(
                n,
                t,
                cut,
                end,
                right,
            ),
    decreases left,
{
    if left == 0 {
        assert(forest(n, t, start, start, 0));
        return ;
    }
    if forest(n, t, start, end, left + right) {
        let mid = choose|mid: int|
            #[trigger] boundary(start, mid, end) && one(n, t, start, mid) && forest(
                n,
                t,
                mid,
                end,
                left + right - 1,
            );
        concatenate(n, t, mid, end, left - 1, right);
        let cut = choose|cut: int|
            mid <= cut <= end && #[trigger] forest(n, t, mid, cut, left - 1) && forest(
                n,
                t,
                cut,
                end,
                right,
            );
        assert(boundary(start, mid, cut));
        assert(forest(n, t, start, cut, left));
    }
    if exists|cut: int|
        start <= cut <= end && #[trigger] forest(n, t, start, cut, left) && forest(
            n,
            t,
            cut,
            end,
            right,
        ) {
        let cut = choose|cut: int|
            start <= cut <= end && #[trigger] forest(n, t, start, cut, left) && forest(
                n,
                t,
                cut,
                end,
                right,
            );
        let mid = choose|mid: int|
            #[trigger] boundary(start, mid, cut) && one(n, t, start, mid) && forest(
                n,
                t,
                mid,
                cut,
                left - 1,
            );
        concatenate(n, t, mid, end, left - 1, right);
        assert(forest(n, t, mid, end, left - 1 + right));
        assert(boundary(start, mid, end));
    }
}

pub proof fn singleton(n: int, t: Seq<u32>)
    ensures
        one(n, t, 0, t.len() as int) <==> forest(n, t, 0, t.len() as int, 1),
{
    assert(forest(n, t, t.len() as int, t.len() as int, 0));
    if forest(n, t, 0, t.len() as int, 1) {
        let mid = choose|mid: int|
            #[trigger] boundary(0, mid, t.len() as int) && one(n, t, 0, mid) && forest(
                n,
                t,
                mid,
                t.len() as int,
                0,
            );
        assert(mid == t.len());
    }
    if one(n, t, 0, t.len() as int) {
        assert(boundary(0, t.len() as int, t.len() as int));
    }
}

pub proof fn finished(n: int, t: Seq<u32>, i: int, cnt: int)
    requires
        0 <= i <= t.len(),
        cnt >= 0,
        i == t.len() || cnt == 0,
    ensures
        forest(n, t, i, t.len() as int, cnt) <==> i == t.len() && cnt == 0,
{
}

pub proof fn step(n: int, t: Seq<u32>, i: int, cnt: int)
    requires
        0 <= i < t.len(),
        cnt > 0,
    ensures
        forest(n, t, i, t.len() as int, cnt) <==> (header(n, t, i) && forest(
            n,
            t,
            i + hdr_len(t, i),
            t.len() as int,
            arity(t, i) + cnt - 1,
        )),
{
    let end = t.len() as int;
    let h = hdr_len(t, i);
    let a = arity(t, i);
    // From the grammar, join a node's children to the remaining trees.
    if forest(n, t, i, end, cnt) {
        let mid = choose|mid: int|
            #[trigger] boundary(i, mid, end) && one(n, t, i, mid) && forest(n, t, mid, end, cnt - 1);
        concatenate(n, t, i + h, end, a, cnt - 1);
        assert(forest(n, t, i + h, mid, a));
        assert(forest(n, t, i + h, end, a + cnt - 1));
    }
    // In reverse, split off exactly the declared children.
    if header(n, t, i) {
        concatenate(n, t, i + h, end, a, cnt - 1);
        if forest(n, t, i + h, end, a + cnt - 1) {
            let cut = choose|cut: int|
                i + h <= cut <= end && #[trigger] forest(n, t, i + h, cut, a) && forest(
                    n,
                    t,
                    cut,
                    end,
                    cnt - 1,
                );
            assert(boundary(i, cut, end));
            assert(one(n, t, i, cut));
        }
    }
}

/// Every tree bottoms out in nodes, so an empty cost table admits no tree.
pub proof fn no_nodes_no_tree(n: int, t: Seq<u32>, start: int, end: int)
    requires
        n <= 0,
        one(n, t, start, end),
    ensures
        false,
    decreases end - start, 0int,
{
    assert(header(n, t, start));
    assert(t[start] != 0);
    assert(arity(t, start) >= 1);
    no_nodes_no_forest(n, t, start + hdr_len(t, start), end, arity(t, start));
}

pub proof fn no_nodes_no_forest(n: int, t: Seq<u32>, start: int, end: int, count: int)
    requires
        n <= 0,
        count >= 1,
        forest(n, t, start, end, count),
    ensures
        false,
    decreases end - start, 1int,
{
    let mid = choose|mid: int|
        #[trigger] boundary(start, mid, end) && one(n, t, start, mid) && forest(
            n,
            t,
            mid,
            end,
            count - 1,
        );
    no_nodes_no_tree(n, t, start, mid);
}

// ============================================================================
// The composition law
// ============================================================================
/// Resource totals of a subtree: exact T numerator and Toffoli count, peak
/// width, resident (live) width, and connector nesting depth.
#[allow(dead_code)]
pub ghost struct Cost4 {
    pub t_num: int,
    pub toffoli: int,
    pub peak: int,
    pub live: int,
    pub dep: int,
}

pub open spec fn zero4() -> Cost4 {
    Cost4 { t_num: 0int, toffoli: 0int, peak: 0int, live: 0int, dep: 0int }
}

pub open spec fn max2(a: int, b: int) -> int {
    if a >= b {
        a
    } else {
        b
    }
}

pub open spec fn leaf_cost(c: Seq<NodeCost>, idx: int) -> Cost4 {
    Cost4 {
        t_num: c[idx].t_num as int,
        toffoli: c[idx].toffoli as int,
        peak: c[idx].peak as int,
        live: c[idx].live as int,
        dep: 0int,
    }
}

/// Fold one more child into a connector's accumulator. `Par` takes the proved
/// pairwise max law; every other connector shares the sum/max law.
pub open spec fn combine(tag: u32, a: Cost4, v: Cost4) -> Cost4 {
    if tag == 2 {
        Cost4 {
            t_num: a.t_num + v.t_num,
            toffoli: a.toffoli + v.toffoli,
            peak: max2(a.peak + v.live, v.peak + a.live),
            live: a.live + v.live,
            dep: max2(a.dep, v.dep),
        }
    } else {
        Cost4 {
            t_num: a.t_num + v.t_num,
            toffoli: a.toffoli + v.toffoli,
            peak: max2(a.peak, v.peak),
            live: max2(a.live, v.live),
            dep: max2(a.dep, v.dep),
        }
    }
}

/// Close a connector: a repeat multiplies the counts, a tree node adds its
/// frame to both widths, and every connector is one level of nesting.
pub open spec fn finish(tag: u32, x: int, a: Cost4) -> Cost4 {
    if tag == 5 || tag == 7 {
        Cost4 {
            t_num: a.t_num * x,
            toffoli: a.toffoli * x,
            peak: a.peak,
            live: a.live,
            dep: a.dep + 1,
        }
    } else if tag == 6 {
        Cost4 {
            t_num: a.t_num,
            toffoli: a.toffoli,
            peak: a.peak + x,
            live: a.live + x,
            dep: a.dep + 1,
        }
    } else {
        Cost4 {
            t_num: a.t_num,
            toffoli: a.toffoli,
            peak: a.peak,
            live: a.live,
            dep: a.dep + 1,
        }
    }
}

/// The sibling boundary of the first of `count` trees in `[start, end)`.
pub open spec fn split(n: int, t: Seq<u32>, start: int, end: int, count: int) -> int {
    choose|mid: int|
        #[trigger] boundary(start, mid, end) && one(n, t, start, mid) && forest(
            n,
            t,
            mid,
            end,
            count - 1,
        )
}

pub open spec fn tcost(n: int, t: Seq<u32>, c: Seq<NodeCost>, start: int, end: int) -> Cost4
    decreases end - start, 0int,
{
    if start < 0 || start >= end || end > t.len() {
        zero4()
    } else if t[start] == 0 {
        leaf_cost(c, t[start + 1] as int)
    } else {
        let s = if start + hdr_len(t, start) <= end {
            start + hdr_len(t, start)
        } else {
            end
        };
        finish(
            t[start],
            aux(t, start),
            fcost(n, t, c, s, end, arity(t, start), zero4(), t[start]),
        )
    }
}

pub open spec fn fcost(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    start: int,
    end: int,
    count: int,
    acc: Cost4,
    tag: u32,
) -> Cost4
    decreases end - start, 1int,
{
    if count <= 0 || start >= end {
        acc
    } else {
        let raw = split(n, t, start, end, count);
        let mid = if start < raw && raw <= end {
            raw
        } else {
            end
        };
        fcost(n, t, c, mid, end, count - 1, combine(tag, acc, tcost(n, t, c, start, mid)), tag)
    }
}

/// The whole token slice as exactly one tree.
pub open spec fn root_cost(n: int, t: Seq<u32>, c: Seq<NodeCost>) -> Cost4 {
    tcost(n, t, c, 0, t.len() as int)
}

/// `a` divided by `d`, rounded up; `d >= 1` and `a >= 0` in every use.
pub open spec fn ceil_div(a: int, d: int) -> int {
    if a % d == 0 {
        a / d
    } else {
        a / d + 1
    }
}

/// What a whole design tree costs, as the fold reports it.
#[allow(dead_code)]
pub ghost struct FoldSpec {
    pub t_num: int,
    pub t_ceil: int,
    pub toffoli: int,
    pub peak: int,
    pub live: int,
}

/// The specification `fold` meets: the root cost over the cost table, with the
/// T count rounded up once, at the root.
pub open spec fn spec_fold(t: Seq<u32>, c: Seq<NodeCost>, t_den: int) -> FoldSpec {
    let rc = root_cost(c.len() as int, t, c);
    FoldSpec {
        t_num: rc.t_num,
        t_ceil: ceil_div(rc.t_num, t_den),
        toffoli: rc.toffoli,
        peak: rc.peak,
        live: rc.live,
    }
}

/// Every total of the whole tree lands inside the machine types.
pub open spec fn fits(v: Cost4) -> bool {
    &&& v.t_num <= u128::MAX
    &&& v.toffoli <= u128::MAX
    &&& v.peak <= u64::MAX
    &&& v.live <= u64::MAX
}

/// Node `j` counted once per occurrence, weighted by the enclosing repeats.
pub open spec fn indicator(n: int, j: int) -> Seq<NodeCost> {
    Seq::new(
        n as nat,
        |i: int|
            NodeCost {
                t_num: if i == j {
                    1u128
                } else {
                    0u128
                },
                toffoli: 0u128,
                peak: 0u64,
                live: 0u64,
            },
    )
}

pub open spec fn spec_occ(n: int, t: Seq<u32>, j: int) -> int {
    root_cost(n, t, indicator(n, j)).t_num
}

// ============================================================================
// What a partly folded stack still owes: the denotation of a machine state
// ============================================================================
/// One open connector: its tag, its payload, the children it has still to
/// read, and what its children so far have cost.
#[allow(dead_code)]
pub ghost struct FrameS {
    pub tag: u32,
    pub aux: int,
    pub rem: int,
    pub acc: Cost4,
}

pub open spec fn dec_top(fs: Seq<FrameS>) -> Seq<FrameS> {
    if fs.len() == 0 {
        fs
    } else {
        let k = fs.len() - 1;
        fs.update(k, FrameS { rem: fs[k].rem - 1, ..fs[k] })
    }
}

/// The whole tree's cost, from a state about to read a subtree at `i`.
pub open spec fn dparse(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    fs: Seq<FrameS>,
    ends: Seq<int>,
    i: int,
) -> Cost4
    decreases fs.len(), 0int,
{
    if fs.len() == 0 {
        tcost(n, t, c, i, t.len() as int)
    } else {
        let k = fs.len() - 1;
        let f = fs[k];
        let v = finish(f.tag, f.aux, fcost(n, t, c, i, ends[k], f.rem, f.acc, f.tag));
        dabsorb(n, t, c, fs.take(k), ends.take(k), ends[k], v)
    }
}

/// The whole tree's cost, from a state holding a finished subtree's value `v`
/// at position `p`.
pub open spec fn dabsorb(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    fs: Seq<FrameS>,
    ends: Seq<int>,
    p: int,
    v: Cost4,
) -> Cost4
    decreases fs.len(), 1int,
{
    if fs.len() == 0 {
        v
    } else {
        let k = fs.len() - 1;
        let f = fs[k];
        dparse(n, t, c, fs.update(k, FrameS { acc: combine(f.tag, f.acc, v), ..f }), ends, p)
    }
}

pub open spec fn wf_chain(n: int, t: Seq<u32>, fs: Seq<FrameS>, ends: Seq<int>, p: int) -> bool {
    &&& ends.len() == fs.len()
    &&& (fs.len() > 0 ==> ends[0] == t.len())
    &&& (fs.len() > 0 ==> forest(n, t, p, ends[fs.len() - 1], fs[fs.len() - 1].rem))
    &&& forall|j: int|
        1 <= j < fs.len() ==> #[trigger] forest(n, t, ends[j], ends[j - 1], fs[j - 1].rem)
}

pub open spec fn nonneg(v: Cost4) -> bool {
    v.t_num >= 0 && v.toffoli >= 0 && v.peak >= 0 && v.live >= 0 && v.dep >= 0
}

pub open spec fn le4(a: Cost4, b: Cost4) -> bool {
    a.t_num <= b.t_num && a.toffoli <= b.toffoli && a.peak <= b.peak && a.live <= b.live && a.dep
        <= b.dep
}

/// Every frame is a connector whose payload cannot shrink its children.
pub open spec fn frames_sane(fs: Seq<FrameS>) -> bool {
    forall|j: int|
        0 <= j < fs.len() ==> #[trigger] nonneg(fs[j].acc) && (fs[j].tag == 5 || fs[j].tag == 7
            ==> fs[j].aux >= 1) && fs[j].aux >= 0
}

// ============================================================================
// The law never loses: every partial total is a lower bound on the whole
// ============================================================================
pub proof fn combine_mono(tag: u32, a: Cost4, v: Cost4)
    requires
        nonneg(a),
        nonneg(v),
    ensures
        le4(a, combine(tag, a, v)),
        le4(v, combine(tag, a, v)),
        nonneg(combine(tag, a, v)),
        combine(tag, a, v).dep == max2(a.dep, v.dep),
{
}

pub proof fn finish_nonneg(tag: u32, x: int, a: Cost4)
    requires
        nonneg(a),
        x >= 0,
    ensures
        nonneg(finish(tag, x, a)),
        finish(tag, x, a).dep == a.dep + 1,
{
    if tag == 5 || tag == 7 {
        assert(a.t_num * x >= 0) by (nonlinear_arith)
            requires
                a.t_num >= 0,
                x >= 0,
        ;
        assert(a.toffoli * x >= 0) by (nonlinear_arith)
            requires
                a.toffoli >= 0,
                x >= 0,
        ;
    }
}

pub proof fn finish_mono(tag: u32, x: int, a: Cost4)
    requires
        nonneg(a),
        x >= 0,
        tag == 5 || tag == 7 ==> x >= 1,
    ensures
        le4(a, finish(tag, x, a)),
        nonneg(finish(tag, x, a)),
        finish(tag, x, a).dep == a.dep + 1,
{
    finish_nonneg(tag, x, a);
    if tag == 5 || tag == 7 {
        assert(a.t_num * x >= a.t_num * 1) by (nonlinear_arith)
            requires
                a.t_num >= 0,
                x >= 1,
        ;
        assert(a.toffoli * x >= a.toffoli * 1) by (nonlinear_arith)
            requires
                a.toffoli >= 0,
                x >= 1,
        ;
    }
}

pub proof fn tcost_nonneg(n: int, t: Seq<u32>, c: Seq<NodeCost>, start: int, end: int)
    ensures
        nonneg(tcost(n, t, c, start, end)),
    decreases end - start, 0int,
{
    if start < 0 || start >= end || end > t.len() {
    } else if t[start] == 0 {
    } else {
        let s = if start + hdr_len(t, start) <= end {
            start + hdr_len(t, start)
        } else {
            end
        };
        fcost_mono(n, t, c, s, end, arity(t, start), zero4(), t[start]);
        finish_nonneg(
            t[start],
            aux(t, start),
            fcost(n, t, c, s, end, arity(t, start), zero4(), t[start]),
        );
    }
}

pub proof fn fcost_mono(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    start: int,
    end: int,
    count: int,
    acc: Cost4,
    tag: u32,
)
    requires
        nonneg(acc),
    ensures
        nonneg(fcost(n, t, c, start, end, count, acc, tag)),
        le4(acc, fcost(n, t, c, start, end, count, acc, tag)),
    decreases end - start, 1int,
{
    if count <= 0 || start >= end {
    } else {
        let raw = split(n, t, start, end, count);
        let mid = if start < raw && raw <= end {
            raw
        } else {
            end
        };
        tcost_nonneg(n, t, c, start, mid);
        combine_mono(tag, acc, tcost(n, t, c, start, mid));
        fcost_mono(n, t, c, mid, end, count - 1, combine(tag, acc, tcost(n, t, c, start, mid)), tag);
    }
}

pub proof fn finish_mono_arg(tag: u32, x: int, a: Cost4, b: Cost4)
    requires
        nonneg(a),
        le4(a, b),
        x >= 0,
    ensures
        le4(finish(tag, x, a), finish(tag, x, b)),
{
    if tag == 5 || tag == 7 {
        assert(a.t_num * x <= b.t_num * x) by (nonlinear_arith)
            requires
                a.t_num <= b.t_num,
                x >= 0,
        ;
        assert(a.toffoli * x <= b.toffoli * x) by (nonlinear_arith)
            requires
                a.toffoli <= b.toffoli,
                x >= 0,
        ;
    }
}

/// A finished subtree's value is a lower bound on the whole tree's, and every
/// open connector above it adds one level of nesting.
pub proof fn dabsorb_mono(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    fs: Seq<FrameS>,
    ends: Seq<int>,
    p: int,
    v: Cost4,
)
    requires
        nonneg(v),
        frames_sane(fs),
    ensures
        le4(v, dabsorb(n, t, c, fs, ends, p, v)),
        dabsorb(n, t, c, fs, ends, p, v).dep >= v.dep + fs.len(),
    decreases fs.len(),
{
    if fs.len() == 0 {
    } else {
        let k = fs.len() - 1;
        let f = fs[k];
        let acc2 = combine(f.tag, f.acc, v);
        let fs2 = fs.update(k, FrameS { acc: acc2, ..f });
        combine_mono(f.tag, f.acc, v);
        let inner = fcost(n, t, c, p, ends[k], f.rem, acc2, f.tag);
        fcost_mono(n, t, c, p, ends[k], f.rem, acc2, f.tag);
        finish_mono(f.tag, f.aux, inner);
        let v2 = finish(f.tag, f.aux, inner);
        assert(fs2.take(k) =~= fs.take(k));
        assert(frames_sane(fs.take(k)));
        dabsorb_mono(n, t, c, fs.take(k), ends.take(k), ends[k], v2);
        assert(dabsorb(n, t, c, fs, ends, p, v) == dabsorb(
            n,
            t,
            c,
            fs.take(k),
            ends.take(k),
            ends[k],
            v2,
        ));
    }
}

/// Neither the children an open connector has already read, nor closing it
/// over them, can exceed what the whole tree costs.
pub proof fn dabsorb_ge_acc(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    fs: Seq<FrameS>,
    ends: Seq<int>,
    p: int,
    v: Cost4,
)
    requires
        fs.len() > 0,
        nonneg(v),
        frames_sane(fs),
    ensures
        ({
            let f = fs[fs.len() - 1];
            let acc2 = combine(f.tag, f.acc, v);
            &&& le4(acc2, dabsorb(n, t, c, fs, ends, p, v))
            &&& le4(finish(f.tag, f.aux, acc2), dabsorb(n, t, c, fs, ends, p, v))
        }),
{
    let k = fs.len() - 1;
    let f = fs[k];
    let acc2 = combine(f.tag, f.acc, v);
    let fs2 = fs.update(k, FrameS { acc: acc2, ..f });
    assert(nonneg(fs[k].acc));
    combine_mono(f.tag, f.acc, v);
    let inner = fcost(n, t, c, p, ends[k], f.rem, acc2, f.tag);
    fcost_mono(n, t, c, p, ends[k], f.rem, acc2, f.tag);
    finish_mono_arg(f.tag, f.aux, acc2, inner);
    finish_mono(f.tag, f.aux, inner);
    let v2 = finish(f.tag, f.aux, inner);
    assert(fs2.take(k) =~= fs.take(k));
    assert(frames_sane(fs.take(k)));
    dabsorb_mono(n, t, c, fs.take(k), ends.take(k), ends[k], v2);
    assert(dabsorb(n, t, c, fs, ends, p, v) == dabsorb(
        n,
        t,
        c,
        fs.take(k),
        ends.take(k),
        ends[k],
        v2,
    ));
}

// ============================================================================
// One machine step keeps the denotation
// ============================================================================
/// Where the subtree that starts at `i` ends.
pub open spec fn tree_end(n: int, t: Seq<u32>, fs: Seq<FrameS>, ends: Seq<int>, i: int) -> int {
    if fs.len() == 0 {
        t.len() as int
    } else {
        split(n, t, i, ends[fs.len() - 1], fs[fs.len() - 1].rem)
    }
}

/// Reading the subtree at `i` out of the open forest leaves the rest of the
/// fold unchanged: the state owing that subtree and the state holding its
/// value price the same tree.
pub proof fn consume(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    fs: Seq<FrameS>,
    ends: Seq<int>,
    i: int,
)
    requires
        wf_chain(n, t, fs, ends, i),
        fs.len() == 0 ==> one(n, t, i, t.len() as int),
        fs.len() > 0 ==> fs[fs.len() - 1].rem >= 1,
    ensures
        one(n, t, i, tree_end(n, t, fs, ends, i)),
        wf_chain(n, t, dec_top(fs), ends, tree_end(n, t, fs, ends, i)),
        dparse(n, t, c, fs, ends, i) == dabsorb(
            n,
            t,
            c,
            dec_top(fs),
            ends,
            tree_end(n, t, fs, ends, i),
            tcost(n, t, c, i, tree_end(n, t, fs, ends, i)),
        ),
{
    let m = tree_end(n, t, fs, ends, i);
    if fs.len() == 0 {
        assert(dec_top(fs) =~= fs);
    } else {
        let k = fs.len() - 1;
        let f = fs[k];
        let e = ends[k];
        assert(forest(n, t, i, e, f.rem));
        assert(f.rem > 0);
        let w = choose|mid: int|
            #[trigger] boundary(i, mid, e) && one(n, t, i, mid) && forest(n, t, mid, e, f.rem - 1);
        assert(boundary(i, w, e) && one(n, t, i, w) && forest(n, t, w, e, f.rem - 1));
        assert(m == split(n, t, i, e, f.rem));
        assert(boundary(i, m, e) && one(n, t, i, m) && forest(n, t, m, e, f.rem - 1));
        let g = dec_top(fs);
        assert(g.len() == fs.len());
        assert(g[k].rem == f.rem - 1);
        assert(forall|j: int| 0 <= j < k ==> g[j] == fs[j]);
        assert(wf_chain(n, t, g, ends, m));
        // One unfolding of the open forest at the top frame.
        let v_in = tcost(n, t, c, i, m);
        let acc2 = combine(f.tag, f.acc, v_in);
        assert(fcost(n, t, c, i, e, f.rem, f.acc, f.tag) == fcost(
            n,
            t,
            c,
            m,
            e,
            f.rem - 1,
            acc2,
            f.tag,
        ));
        let g2 = g.update(k, FrameS { acc: acc2, ..g[k] });
        assert(dabsorb(n, t, c, g, ends, m, v_in) == dparse(n, t, c, g2, ends, m));
        assert(g2[k].rem == f.rem - 1);
        assert(g2.take(k) =~= fs.take(k));
        assert(dparse(n, t, c, g2, ends, m) == dabsorb(
            n,
            t,
            c,
            fs.take(k),
            ends.take(k),
            e,
            finish(f.tag, f.aux, fcost(n, t, c, m, e, f.rem - 1, acc2, f.tag)),
        ));
    }
}

/// A leaf token is a whole subtree of two tokens.
pub proof fn leaf_step(n: int, t: Seq<u32>, c: Seq<NodeCost>, i: int, m: int)
    requires
        one(n, t, i, m),
        t[i] == 0,
    ensures
        m == i + 2,
        tcost(n, t, c, i, m) == leaf_cost(c, t[i + 1] as int),
{
    assert(forest(n, t, i + 2, m, 0));
}

/// Opening a connector costs nothing by itself.
pub proof fn push_step(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    fs: Seq<FrameS>,
    ends: Seq<int>,
    i: int,
    m: int,
    f: FrameS,
)
    requires
        one(n, t, i, m),
        t[i] != 0,
        f.tag == t[i],
        f.aux == aux(t, i),
        f.rem == arity(t, i),
        f.acc == zero4(),
        wf_chain(n, t, fs, ends, m),
        fs.len() == 0 ==> m == t.len(),
    ensures
        dabsorb(n, t, c, fs, ends, m, tcost(n, t, c, i, m)) == dparse(
            n,
            t,
            c,
            fs.push(f),
            ends.push(m),
            i + hdr_len(t, i),
        ),
        wf_chain(n, t, fs.push(f), ends.push(m), i + hdr_len(t, i)),
{
    let k = fs.len();
    let fs2 = fs.push(f);
    let ends2 = ends.push(m);
    assert(fs2.take(k as int) =~= fs);
    assert(ends2.take(k as int) =~= ends);
    assert(forall|j: int| 0 <= j < k ==> fs2[j] == fs[j] && ends2[j] == ends[j]);
    assert(forest(n, t, i + hdr_len(t, i), m, arity(t, i)));
    assert(wf_chain(n, t, fs2, ends2, i + hdr_len(t, i)));
    assert(tcost(n, t, c, i, m) == finish(
        t[i],
        aux(t, i),
        fcost(n, t, c, i + hdr_len(t, i), m, arity(t, i), zero4(), t[i]),
    ));
}

/// Closing a connector: its payload applies once, to the children it read.
pub proof fn pop_step(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    fs: Seq<FrameS>,
    ends: Seq<int>,
    p: int,
    v: Cost4,
)
    requires
        fs.len() > 0,
        fs[fs.len() - 1].rem == 0,
        wf_chain(n, t, fs, ends, p),
    ensures
        p == ends[fs.len() - 1],
        wf_chain(n, t, fs.take(fs.len() - 1), ends.take(fs.len() - 1), ends[fs.len() - 1]),
        dabsorb(n, t, c, fs, ends, p, v) == dabsorb(
            n,
            t,
            c,
            fs.take(fs.len() - 1),
            ends.take(fs.len() - 1),
            ends[fs.len() - 1],
            finish(
                fs[fs.len() - 1].tag,
                fs[fs.len() - 1].aux,
                combine(fs[fs.len() - 1].tag, fs[fs.len() - 1].acc, v),
            ),
        ),
{
    let k = fs.len() - 1;
    let f = fs[k];
    assert(forest(n, t, p, ends[k], 0));
    let fs2 = fs.update(k, FrameS { acc: combine(f.tag, f.acc, v), ..f });
    assert(fs2.take(k) =~= fs.take(k));
    assert(fcost(n, t, c, p, ends[k], 0, fs2[k].acc, f.tag) == fs2[k].acc);
    if k > 0 {
        assert(forest(n, t, ends[k], ends[k - 1], fs[k - 1].rem));
        assert(forall|j: int|
            1 <= j < k ==> #[trigger] forest(
                n,
                t,
                ends.take(k)[j],
                ends.take(k)[j - 1],
                fs.take(k)[j - 1].rem,
            ));
    }
}

/// Folding a finished subtree into an open connector that still owes children.
pub proof fn keep_step(
    n: int,
    t: Seq<u32>,
    c: Seq<NodeCost>,
    fs: Seq<FrameS>,
    ends: Seq<int>,
    p: int,
    v: Cost4,
)
    requires
        fs.len() > 0,
        wf_chain(n, t, fs, ends, p),
    ensures
        ({
            let k = fs.len() - 1;
            let fs2 = fs.update(
                k,
                FrameS { acc: combine(fs[k].tag, fs[k].acc, v), ..fs[k] },
            );
            &&& dabsorb(n, t, c, fs, ends, p, v) == dparse(n, t, c, fs2, ends, p)
            &&& wf_chain(n, t, fs2, ends, p)
        }),
{
    let k = fs.len() - 1;
    let fs2 = fs.update(k, FrameS { acc: combine(fs[k].tag, fs[k].acc, v), ..fs[k] });
    assert(forall|j: int| 0 <= j < k ==> fs2[j] == fs[j]);
    assert(fs2[k].rem == fs[k].rem);
}

} // verus!
