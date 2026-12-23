//! Local terms for a grow call, excluding its children. Quantities below
//! are in the reference model currency, not a claim about synthesized circuit cost.
use vstd::prelude::*;

verus! {

pub fn working_width(demands: &[u32]) -> (w:u32)
    ensures
        w >= 1,
        forall |j:int| 0 <= j < demands.len() ==> demands[j] <= w,
        w == 1 || exists |j:int| 0 <= j < demands.len() && demands[j] == w,
{
    let mut i = 0usize;
    let mut result = 1u32;
    while i < demands.len()
        invariant i <= demands.len(), result >= 1,
            forall |j:int| 0 <= j < i ==> demands[j] <= result,
            result == 1 || exists |j:int| 0 <= j < i && demands[j] == result,
        decreases demands.len()-i,
    {
        if demands[i] > result { result=demands[i]; }
        i += 1;
    }
    result
}

pub open spec fn tariff(w: int, scratch: bool) -> int {
    tariffs::clipped(if scratch { 2*w-3 } else if w%2==0 { 12*w-28 } else { 10*w-18 })
}

pub open spec fn work(ops: Seq<Vec<u32>>, w: int, scratch: bool, sliced: bool, n: nat) -> (int,int,int)
    recommends n <= ops.len(),
    decreases n,
{
    if n == 0 { (0,0,0) } else {
        let op = ops[n-1]@;
        let (t,a,q) = work(ops,w,scratch,sliced,(n-1) as nat);
        if op.len() > 0 && op[0] == 2 {
            (t + tariff(w,scratch),a,if scratch {w+1} else {1})
        } else if op.len() == 5 && op[0] == 3 {
            (t,a+tariffs::clipped(w-(if sliced {op[4] as int} else {0int})-1),if q == 0 {1} else {q})
        } else { (t,a,q) }
    }
}

pub fn local_terms(ops: &[Vec<u32>], width: u32, triple: bool, scratch: bool, sliced: bool)
    -> (terms: Option<(u64,u64,u64)>)
    ensures terms.is_some() ==> ({
        let (t,a,q) = work(ops@,width as int,scratch,sliced,ops@.len());
        let sides = if triple {3int} else {2int};
        &&& terms.unwrap().0 == sides*t
        &&& terms.unwrap().1 == sides*a
        &&& terms.unwrap().2 == q
    }),
{
    if ops.len() > 65536 || width == 0 || width > 2048 { return None; }
    let mut i = 0usize;
    let mut t = 0u64;
    let mut a = 0u64;
    let mut q = 0u64;
    while i < ops.len()
        invariant
            i <= ops.len() <= 65536, 1 <= width <= 2048,
            t <= 24576*i, a <= 2048*i,
            (t as int,a as int,q as int) == work(ops@,width as int,scratch,sliced,i as nat),
        decreases ops.len()-i,
    {
        let op = &ops[i];
        if op.len()==0 {return None;}
        if op[0]==2 {
            t += tariffs::negation(width,scratch);
            q = if scratch {width as u64+1} else {1};
        } else if op[0]==3 {
            if op.len()!=5 {return None;}
            a += tariffs::adder(width,op[4],sliced);
            if q == 0 { q = 1; }
        }
        i += 1;
    }
    let sides = if triple {3u64} else {2u64};
    Some((sides*t,sides*a,q))
}

pub fn check_peak(growth: u64, scratch: u64, children: &[u64], proposal: u64) -> (ok: bool)
    ensures ok ==> ({
        &&& proposal >= growth + scratch
        &&& forall |i:int| 0 <= i < children.len() ==> proposal >= growth + children[i]
        &&& proposal == growth + scratch || exists |i:int| 0 <= i < children.len()
            && proposal == growth + children[i]
    }),
{
    if proposal < growth { return false; }
    let remaining = proposal - growth;
    if remaining < scratch { return false; }
    let mut attained = remaining == scratch;
    let mut i = 0usize;
    while i < children.len()
        invariant i <= children.len(),
            forall |j:int| 0 <= j < i ==> remaining >= children[j],
            attained ==> (remaining == scratch || exists |j:int| 0 <= j < i && remaining == children[j]),
        decreases children.len()-i,
    {
        if children[i] > remaining { return false; }
        if children[i] == remaining { attained = true; }
        i += 1;
    }
    attained
}

}
