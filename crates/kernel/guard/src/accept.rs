//! Final typed structural gate, including all inactive bands. It consumes
//! the actual graph, the original operation slices and sealed matrix evidence.
use crate::{Certificate,Node};
use vstd::prelude::*;

verus! {

pub struct InputBand<'a> {
    pub proof: &'a Certificate,
    pub key: Vec<u8>,
    pub points: Vec<(bool,bool,Vec<u8>)>,
    pub ops: &'a [Vec<u32>],
}

pub open spec fn bound(b:&InputBand, k:u8, triple:bool, tree:bool) -> bool {
    &&& 2 <= k <= 64int
    &&& b.proof.binds(k,triple,b.points@,b.ops@,b.key@)
}

pub fn accept(bands:&[InputBand], ks:&[u8], ts:&[u64], tree:&[u32], explicit:bool,
              exact:bool, triple:bool, scratch:bool, sliced:bool, shave:bool,
              graph:&[Node], ends:&[usize], starts:&[Vec<usize>], parents:&[(usize,usize)],
              root:u64) -> (ok:bool)
    requires root <= tariffs::ARITH_WIDTH_BOUND,
    ensures ok ==> ({
        &&& exact && !(triple && explicit) && !(scratch && sliced) && !(shave && (scratch || sliced))
        &&& 1 <= bands.len() == ks.len() == ts.len() <= 4096
        &&& forall |i:int| 0 <= i < bands.len() ==> bound(&bands[i],ks[i],triple,explicit)
        &&& forall |i:int| 1 <= i < ts.len() ==> ts[i-1] > #[trigger] ts[i]
        &&& if explicit {call_ensures(dispatch::tree_valid,(ks,tree),true)} else {tree.len()==0}
        &&& graph.len()>0 && graph[0].width==root && graph[0].signed
        &&& call_ensures(crate::graph_valid,(graph,ks,ts,tree,triple,shave,root),true)
        &&& call_ensures(crate::layout_valid,(graph,tree,ends,starts),true)
        &&& call_ensures(crate::rooted,(graph,parents),true)
    }),
{
    if crate::compatible(exact,triple,explicit,scratch,sliced,shave)!=0 {return false;}
    if bands.len()!=ks.len() || bands.len()!=ts.len() || bands.len()>4096 || !dispatch::descending(ts) {
        return false;
    }
    if explicit {
        if !dispatch::tree_valid(ks,tree) {return false;}
    } else if tree.len()!=0 {return false;}
    let mut i = 0usize;
    while i<bands.len()
        invariant bands.len()==ks.len(), i<=bands.len(),
            forall |j:int| 0 <= j < i ==> bound(&bands[j],ks[j],triple,explicit),
        decreases bands.len()-i,
    {
        let b = &bands[i];
        let k = ks[i];
        if k<2 || k>64 {return false;}
        if !b.proof.authorizes(k,triple,b.points.as_slice(),b.ops,b.key.as_slice()) {return false;}
        i += 1;
    }
    crate::graph_valid(graph,ks,ts,tree,triple,shave,root)
        && crate::layout_valid(graph,tree,ends,starts)
        && crate::rooted(graph,parents)
}

}
