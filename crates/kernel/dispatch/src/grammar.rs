//! Recursive, half-open interval grammar. No pending counter in the definition:
//! each nonempty forest has a first subtree and an exact sibling boundary.
use vstd::prelude::*;

verus! {

pub open spec fn boundary(start: int, mid: int, end: int) -> bool {
    start < mid <= end
}

pub open spec fn node_header(r: Seq<u8>, t: Seq<u32>, i: int) -> bool {
    &&& 0 <= i && i + 3 <= t.len()
    &&& t[i] == 2
    &&& t[i + 1] < r.len()
    &&& r[t[i + 1] as int] >= 2
    &&& t[i + 2] == 2 * r[t[i + 1] as int] - 1
}

pub open spec fn one(r: Seq<u8>, t: Seq<u32>, start: int, end: int) -> bool
    decreases end - start, 0int,
{
    &&& 0 <= start < end <= t.len()
    &&& if t[start] == 0 || t[start] == 1 {
        end == start + 1
    } else {
        &&& node_header(r, t, start)
        &&& start + 3 <= end
        &&& forest(r, t, start + 3, end, t[start + 2] as int)
    }
}

pub open spec fn forest(r: Seq<u8>, t: Seq<u32>, start: int, end: int, count: int) -> bool
    decreases end - start, 1int,
{
    &&& 0 <= start <= end <= t.len()
    &&& if count == 0 {
        start == end
    } else {
        &&& count > 0
        &&& exists|mid: int| #[trigger] boundary(start, mid, end) && one(r, t, start, mid)
            && forest(r, t, mid, end, count - 1)
    }
}

// The split is existential: a node's children form their own contiguous
// forest, independent of the arities of the following siblings.
proof fn concatenate(r: Seq<u8>, t: Seq<u32>, start: int, end: int, left: int, right: int)
    requires 0 <= start <= end <= t.len(), left >= 0, right >= 0,
    ensures forest(r, t, start, end, left + right) <==>
        exists|cut: int| start <= cut <= end && #[trigger] forest(r, t, start, cut, left)
            && forest(r, t, cut, end, right),
    decreases left,
{
    if left == 0 {
        assert(forest(r, t, start, start, 0));
        return;
    }
    if forest(r, t, start, end, left + right) {
        let mid = choose|mid: int| #[trigger] boundary(start, mid, end) && one(r, t, start, mid)
            && forest(r, t, mid, end, left + right - 1);
        concatenate(r, t, mid, end, left - 1, right);
        let cut = choose|cut: int| mid <= cut <= end && #[trigger] forest(r, t, mid, cut, left - 1)
            && forest(r, t, cut, end, right);
        assert(boundary(start, mid, cut));
        assert(forest(r, t, start, cut, left));
    }
    if exists|cut: int| start <= cut <= end && #[trigger] forest(r, t, start, cut, left)
        && forest(r, t, cut, end, right) {
        let cut = choose|cut: int| start <= cut <= end && #[trigger] forest(r, t, start, cut, left)
            && forest(r, t, cut, end, right);
        let mid = choose|mid: int| #[trigger] boundary(start, mid, cut) && one(r, t, start, mid)
            && forest(r, t, mid, cut, left - 1);
        concatenate(r, t, mid, end, left - 1, right);
        assert(forest(r, t, mid, end, left - 1 + right));
        assert(boundary(start, mid, end));
    }
}

pub proof fn singleton(r: Seq<u8>, t: Seq<u32>)
    ensures one(r, t, 0, t.len() as int) <==> forest(r, t, 0, t.len() as int, 1),
{
    assert(forest(r, t, t.len() as int, t.len() as int, 0));
    if forest(r, t, 0, t.len() as int, 1) {
        let mid = choose|mid: int| #[trigger] boundary(0, mid, t.len() as int) && one(r, t, 0, mid)
            && forest(r, t, mid, t.len() as int, 0);
        assert(mid == t.len());
    }
    if one(r, t, 0, t.len() as int) {
        assert(boundary(0, t.len() as int, t.len() as int));
    }
}

pub proof fn finished(r: Seq<u8>, t: Seq<u32>, i: int, n: int)
    requires 0 <= i <= t.len(), n >= 0, i == t.len() || n == 0,
    ensures forest(r, t, i, t.len() as int, n) <==> i == t.len() && n == 0,
{
}

pub proof fn step(r: Seq<u8>, t: Seq<u32>, i: int, n: int)
    requires 0 <= i < t.len(), n > 0,
    ensures forest(r, t, i, t.len() as int, n) <==> (
        if t[i] == 0 || t[i] == 1 {
            forest(r, t, i + 1, t.len() as int, n - 1)
        } else {
            &&& node_header(r, t, i)
            &&& forest(r, t, i + 3, t.len() as int, t[i + 2] + n - 1)
        }),
{
    let end = t.len() as int;
    // From the grammar, join a node's children to the remaining trees.
    if forest(r, t, i, end, n) {
        let mid = choose|mid: int| #[trigger] boundary(i, mid, end) && one(r, t, i, mid)
            && forest(r, t, mid, end, n - 1);
        if t[i] == 2 {
            concatenate(r, t, i + 3, end, t[i + 2] as int, n - 1);
            assert(forest(r, t, i + 3, mid, t[i + 2] as int));
            assert(forest(r, t, i + 3, end, t[i + 2] + n - 1));
        }
    }
    // In reverse, split off exactly the declared children.
    if t[i] == 0 || t[i] == 1 {
        assert(boundary(i, i + 1, end));
        assert(one(r, t, i, i + 1));
    } else if node_header(r, t, i) {
        let arity = t[i + 2] as int;
        concatenate(r, t, i + 3, end, arity, n - 1);
        if forest(r, t, i + 3, end, arity + n - 1) {
            let cut = choose|cut: int| i + 3 <= cut <= end
                && #[trigger] forest(r, t, i + 3, cut, arity) && forest(r, t, cut, end, n - 1);
            assert(boundary(i, cut, end));
            assert(one(r, t, i, cut));
        }
    }
}

}
