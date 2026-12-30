use vstd::prelude::*;

verus! {

pub struct Node {
    pub width: u32,
    pub signed: bool,
    pub offset: Option<usize>,
    pub band: Option<usize>,
    pub common: u32,
    pub children: Vec<Option<usize>>,
    pub proposal: Option<(usize,u32)>,
    pub targets: Vec<(u32,bool)>,
}

pub open spec fn edge(g: Seq<Node>, p: int, child: Option<usize>, shave: bool) -> bool {
    match child {
        None => shave,
        Some(c) => c < g.len() && 0 < g[c as int].width <= g[p].common < g[p].width &&
            (shave || g[p].offset.is_some() || g[c as int].width == g[p].common),
    }
}

pub open spec fn target(g: Seq<Node>, child: Option<usize>, expected: (u32,bool)) -> bool {
    match child {
        None => expected.0 == 0,
        Some(c) => c < g.len() && g[c as int].width == expected.0 && g[c as int].signed == expected.1,
    }
}

// Width calculation is a separate obligation. Check that the selected row and
// proposed common width actually justify splitting or stopping on this route.
pub open spec fn decision(n: Node, ks: Seq<u8>, ts: Seq<u64>, tree: Seq<u32>, shave: bool) -> bool {
    match n.proposal {
        None => n.band.is_none() && match n.offset {
            Some(p) => p < tree.len() && tree[p as int] == 0,
            None => forall |j:int| 0 <= j < ts.len() ==> ts[j] > n.width,
        },
        Some((b,w)) => {
            &&& b < ks.len()
            &&& match n.offset {
                Some(p) => p+1 < tree.len() && tree[p as int] == 2 && tree[p+1] == b,
                None => ts[b as int] <= n.width && forall |j:int| 0 <= j < b ==> ts[j] > n.width,
            }
            &&& if shave { (n.width >= ks[b as int]) == (n.band == Some(b)) }
                else { (w < n.width) == (n.band == Some(b)) && (tree.len()>0 ||
                    (ks[b as int] <= n.width && w < n.width)) && (n.band.is_some() ==> n.common == w) }
            &&& n.band.is_some() ==> n.band == Some(b)
        }
    }
}

fn selected(n:&Node,ks:&[u8],ts:&[u64],tree:&[u32],shave:bool) -> (ok:bool)
    requires ks.len()==ts.len(),
    ensures ok ==> decision(*n,ks@,ts@,tree@,shave),
{
    let index = if let Some(p) = n.offset {
        if p >= tree.len() {return false;}
        if tree[p]==0 {None} else {
            if tree[p]!=2 || tree.len()-p<2 {return false;}
            Some(tree[p+1] as usize)
        }
    } else { dispatch::select(ts,n.width as u64) };
    match n.proposal {
        None => index.is_none() && n.band.is_none(),
        Some((b,w)) => {
            if b >= ks.len() || index != Some(b) {return false;}
            if shave {
                if n.width >= ks[b] as u32 { n.band == Some(b) } else { n.band.is_none() }
            } else if w < n.width {
                n.band == Some(b) && n.common == w && (tree.len()>0 || ks[b] as u32 <= n.width)
            } else { tree.len()>0 && n.band.is_none() }
        }
    }
}

pub open spec fn local(g: Seq<Node>, i: int, ks: Seq<u8>, ts: Seq<u64>,
                       tree: Seq<u32>, triple: bool, shave: bool, root: u64) -> bool {
    let n = g[i];
    &&& 1 <= n.width <= root
    &&& decision(n,ks,ts,tree,shave)
    &&& n.targets.len()==n.children.len()
    &&& forall |j:int| 0 <= j < n.children.len() ==> target(g,#[trigger] n.children[j],n.targets[j])
    &&& n.offset.is_some() ==> n.offset.unwrap() < tree.len()
    &&& match n.band {
        None => n.common == 0 && n.children.len() == 0,
        Some(b) => {
            &&& b < ks.len() && 2 <= ks[b as int] <= 64
            &&& n.common < n.width
            &&& n.children.len() == (if triple {3*ks[b as int]-2} else {2*ks[b as int]-1})
            &&& match n.offset {
                None => ts[b as int] <= n.width && forall |j:int| 0 <= j < b ==> ts[j] > n.width,
                Some(p) => p+2 < tree.len() && tree[p as int] == 2 &&
                    tree[p+1] == b && tree[p+2] == n.children.len(),
            }
            &&& forall |j:int| 0 <= j < n.children.len() ==> edge(g,i,#[trigger] n.children[j],shave)
        },
    }
}

fn node_valid(g: &[Node], i: usize, ks: &[u8], ts: &[u64], tree: &[u32], triple: bool, shave: bool,
              root: u64) -> (ok: bool)
    requires i < g.len(), ks.len() == ts.len(),
    ensures ok ==> local(g@,i as int,ks@,ts@,tree@,triple,shave,root),
{
    let n = &g[i];
    if !selected(n,ks,ts,tree,shave) || n.children.len()!=n.targets.len() {return false;}
    if n.width == 0 || n.width as u64 > root { return false; }
    if let Some(offset) = n.offset {
        if offset >= tree.len() { return false; }
    }
    let b = match n.band {
        None => return n.common == 0 && n.children.len() == 0,
        Some(b) => b,
    };
    if b >= ks.len() || ks[b] < 2 || ks[b] > 64 || n.common >= n.width { return false; }
    if product_kernel::checkpoints(ks[b],triple) != n.children.len() { return false; }
    match n.offset {
        Some(p) => {
            if tree.len()-p < 3 || tree[p] != 2 || tree[p+1] as usize != b ||
                tree[p+2] as usize != n.children.len() { return false; }
        }
        None => {
            match dispatch::select(ts,n.width as u64) {
                Some(index) => if index != b { return false; },
                None => return false,
            }
        }
    }
    let mut j = 0usize;
    while j < n.children.len()
        invariant i < g.len(), n == &g[i as int], j <= n.children.len()==n.targets.len(),
            forall |l:int| 0 <= l < j ==> edge(g@,i as int,#[trigger] n.children[l],shave),
            forall |l:int| 0 <= l < j ==> target(g@,#[trigger] n.children[l],n.targets[l]),
        decreases n.children.len()-j,
    {
        match n.children[j] {
            None => if !shave || n.targets[j].0 != 0 { return false; },
            Some(c) => {
                if c >= g.len() || g[c].width == 0 || g[c].width > n.common || n.common >= n.width { return false; }
                if g[c].width != n.targets[j].0 || g[c].signed != n.targets[j].1 {return false;}
                if !shave && n.offset.is_none() && g[c].width != n.common { return false; }
            }
        }
        j += 1;
    }
    true
}

pub fn rooted(g: &[Node], parents:&[(usize,usize)]) -> (ok: bool)
    ensures ok ==> (parents.len()==g.len() && g.len()>0 &&
        forall |i:int| 1 <= i < g.len() ==> ({
            let (p,j) = #[trigger] parents[i];
            p < i && j < g[p as int].children.len() && g[p as int].children[j as int] == Some(i as usize)
        })),
{
    if parents.len()!=g.len() || g.len()==0 {return false;}
    let mut i = 1usize;
    while i < g.len()
        invariant i<=g.len()==parents.len(),
            forall |a:int| 1 <= a < i ==> ({
                let (p,j) = #[trigger] parents[a];
                p < a && j < g[p as int].children.len() && g[p as int].children[j as int] == Some(a as usize)
            }),
        decreases g.len()-i,
    {
        let (p,j) = parents[i];
        if p>=i || j>=g[p].children.len() || g[p].children[j]!=Some(i) {return false;}
        i += 1;
    }
    true
}

// The root is the request's register width; nodes never exceed it.
pub fn graph_valid(g: &[Node], ks: &[u8], ts: &[u64], tree: &[u32], triple: bool, shave: bool,
                   root: u64) -> (ok: bool)
    requires root <= tariffs::ARITH_WIDTH_BOUND,
    ensures ok ==> (g.len() > 0 && g[0].width == root && g[0].signed && ks.len() == ts.len()
        && forall |i:int| 0 <= i < g.len() ==> #[trigger] local(g@,i,ks@,ts@,tree@,triple,shave,root)),
{
    if g.len()==0 || g[0].width as u64 != root || !g[0].signed || ks.len()!=ts.len() { return false; }
    let mut i = 0usize;
    while i < g.len()
        invariant i <= g.len(), ks.len()==ts.len(),
            forall |j:int| 0 <= j < i ==> #[trigger] local(g@,j,ks@,ts@,tree@,triple,shave,root),
        decreases g.len()-i,
    {
        if !node_valid(g,i,ks,ts,tree,triple,shave,root) { return false; }
        i += 1;
    }
    true
}

}
