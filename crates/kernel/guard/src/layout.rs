//! Verify preorder spans and child offsets, including skipped descendants.
use crate::Node;
use vstd::prelude::*;

verus! {

pub open spec fn segment(t: Seq<u32>, ends: Seq<usize>, starts: Seq<Vec<usize>>, p: int) -> bool {
    let xs = starts[p]@;
    &&& p < ends[p] <= t.len()
    &&& if t[p] <= 1 {
        ends[p] == p+1 && xs.len() == 0
    } else {
        &&& t[p] == 2 && p+2 < t.len()
        &&& xs.len() == t[p+2] && xs.len() > 0
        &&& xs[0] == p+3
        &&& forall |i:int| 0 <= i < xs.len() ==> (#[trigger] xs[i] < t.len() &&
            xs[i] < ends[xs[i] as int] && ends[xs[i] as int] ==
                (if i+1 < xs.len() { xs[i+1] } else { ends[p] }))
    }
}

fn check_segment(t: &[u32], ends: &[usize], starts: &[Vec<usize>], p: usize) -> (ok: bool)
    requires t.len() == ends.len() == starts.len(), p < t.len(),
    ensures ok ==> segment(t@,ends@,starts@,p as int),
{
    let xs = &starts[p];
    if ends[p] <= p || ends[p] > t.len() { return false; }
    if t[p] <= 1 { return ends[p] == p+1 && xs.len()==0; }
    if t[p] != 2 || t.len()-p < 3 || xs.len() != t[p+2] as usize || xs.len()==0 || xs[0] != p+3 {
        return false;
    }
    let mut i = 0usize;
    while i < xs.len()
        invariant i <= xs.len(), ends.len() == t.len(), p < ends.len(),
            forall |j:int| 0 <= j < i ==> (#[trigger] xs[j] < t.len() &&
                xs[j] < ends[xs[j] as int] && ends[xs[j] as int] ==
                 (if j+1 < xs.len() { xs[j+1] } else { ends[p as int] })),
        decreases xs.len()-i,
    {
        let child = xs[i];
        let limit = if i+1 < xs.len() {xs[i+1]} else {ends[p]};
        if child >= t.len() || child >= limit || ends[child] != limit { return false; }
        i += 1;
    }
    true
}

pub open spec fn route(t: Seq<u32>, p: int) -> Option<usize> {
    if t[p] == 1 { None } else { Some(p as usize) }
}

pub open spec fn ordered(g: Seq<Node>, t: Seq<u32>, starts: Seq<Vec<usize>>, n: int) -> bool {
    let node = g[n];
    match node.offset {
        None => forall |j:int| 0 <= j < node.children.len() && #[trigger] node.children[j].is_some() ==>
            node.children[j].unwrap() < g.len() && g[node.children[j].unwrap() as int].offset.is_none(),
        Some(p) => {
            &&& p < t.len() && t[p as int] != 1
            &&& node.band.is_some() ==> (node.children.len() == starts[p as int].len() &&
                forall |j:int| 0 <= j < node.children.len() && #[trigger] node.children[j].is_some() ==>
                    node.children[j].unwrap() < g.len() && starts[p as int][j] < t.len() &&
                    g[node.children[j].unwrap() as int].offset == route(t,starts[p as int][j] as int))
        }
    }
}

fn check_order(g: &[Node], t: &[u32], starts: &[Vec<usize>], n: usize) -> (ok: bool)
    requires n < g.len(), starts.len()==t.len(),
    ensures ok ==> ordered(g@,t@,starts@,n as int),
{
    let node = &g[n];
    if let Some(p) = node.offset {
        if p >= t.len() || t[p]==1 {return false;}
        if node.band.is_none() {return true;}
        if starts[p].len()!=node.children.len() {return false;}
    }
    let mut i = 0usize;
    while i < node.children.len()
        invariant i <= node.children.len(), starts.len()==t.len(),
            node.offset.is_some() ==> node.offset.unwrap() < t.len() &&
                starts[node.offset.unwrap() as int].len()==node.children.len(),
            forall |j:int| 0 <= j < i && #[trigger] node.children[j].is_some() ==>
                node.children[j].unwrap() < g.len() && match node.offset {
                    None => g[node.children[j].unwrap() as int].offset.is_none(),
                    Some(p) => starts[p as int][j] < t.len() &&
                        g[node.children[j].unwrap() as int].offset == route(t@,starts[p as int][j] as int),
                },
        decreases node.children.len()-i,
    {
        if let Some(c) = node.children[i] {
            if c >= g.len() {return false;}
            if let Some(p) = node.offset {
                let pos = starts[p][i];
                if pos >= t.len() {return false;}
                if t[pos] == 1 {
                    if g[c].offset.is_some() {return false;}
                } else {
                    match g[c].offset { Some(q) => if q != pos {return false;}, None => return false }
                }
            } else if g[c].offset.is_some() {return false;}
        }
        i += 1;
    }
    true
}

pub fn layout_valid(g: &[Node], t: &[u32], ends: &[usize], starts: &[Vec<usize>]) -> (ok: bool)
    ensures ok ==> ({
        &&& g.len() > 0 && t.len() == ends.len() == starts.len()
        &&& if t.len()==0 { g[0].offset.is_none() }
            else { ends[0] == t.len() && g[0].offset == route(t@,0) }
        &&& forall |p:int| 0 <= p < ends.len() && #[trigger] ends[p] != 0 ==>
            segment(t@,ends@,starts@,p)
        &&& forall |n:int| 0 <= n < g.len() ==> #[trigger] ordered(g@,t@,starts@,n)
    }),
{
    if g.len()==0 || ends.len()!=t.len() || starts.len()!=t.len() {return false;}
    if t.len()!=0 && ends[0]!=t.len() {return false;}
    if t.len()==0 || t[0]==1 {
        if g[0].offset.is_some() {return false;}
    } else if g[0].offset != Some(0usize) {return false;}
    let mut p = 0usize;
    while p < t.len()
        invariant p <= t.len(), t.len()==ends.len()==starts.len(),
            forall |i:int| 0 <= i < p && #[trigger] ends[i] != 0 ==> segment(t@,ends@,starts@,i),
        decreases t.len()-p,
    {
        if ends[p]!=0 && !check_segment(t,ends,starts,p) {return false;}
        p += 1;
    }
    let mut n = 0usize;
    while n < g.len()
        invariant n <= g.len(), starts.len()==t.len(),
            forall |i:int| 0 <= i < n ==> #[trigger] ordered(g@,t@,starts@,i),
        decreases g.len()-n,
    {
        if !check_order(g,t,starts,n) {return false;}
        n += 1;
    }
    true
}

}
