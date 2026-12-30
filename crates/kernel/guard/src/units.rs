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

pub open spec fn tariff(w: int, scratch: bool) -> int { tariffs::negation_units(w, scratch) }

pub open spec fn neg_q(w: int, scratch: bool) -> int { tariffs::negation_qubits(w, scratch) }

// (negation Toffoli, adder Toffoli-class units, scratch qubits) of one node's
// own operations: each add is one circuit (`tariffs::add_circuit`), and the
// node's scratch is the largest any single operation holds.
pub open spec fn work(ops: Seq<Vec<u32>>, w: int, scratch: bool, sliced: bool, gidney: bool, n: nat) -> (int,int,int)
    recommends n <= ops.len(),
    decreases n,
{
    if n == 0 { (0,0,0) } else {
        let op = ops[n-1]@;
        let (t,a,q) = work(ops,w,scratch,sliced,gidney,(n-1) as nat);
        if op.len() > 0 && op[0] == 2 {
            (t + tariff(w,scratch),a,tariffs::max2(q, neg_q(w,scratch)))
        } else if op.len() == 5 && op[0] == 3 {
            let e = tariffs::effective(w, op[4] as int, sliced);
            (t,a+tariffs::add_units(e,gidney),tariffs::max2(q, tariffs::add_ancilla(e,gidney)))
        } else { (t,a,q) }
    }
}

pub fn local_terms(ops: &[Vec<u32>], width: u32, triple: bool, scratch: bool, sliced: bool, gidney: bool,
                   root: u64) -> (terms: Option<(u64,u64,u64)>)
    requires root <= tariffs::ARITH_WIDTH_BOUND,
    ensures terms.is_some() ==> ({
        let (t,a,q) = work(ops@,width as int,scratch,sliced,gidney,ops@.len());
        let sides = if triple {3int} else {2int};
        &&& terms.unwrap().0 == sides*t
        &&& terms.unwrap().1 == sides*a
        &&& terms.unwrap().2 == q
        &&& terms.unwrap().2 <= root+1
    }),
{
    if ops.len() > 65536 || width == 0 || width as u64 > root { return None; }
    let mut i = 0usize;
    let mut t = 0u64;
    let mut a = 0u64;
    let mut q = 0u64;
    while i < ops.len()
        invariant
            i <= ops.len() <= 65536, 1 <= width <= root, root <= tariffs::ARITH_WIDTH_BOUND,
            t <= 786432*i, a <= 131072*i, q <= root + 1,
            (t as int,a as int,q as int) == work(ops@,width as int,scratch,sliced,gidney,i as nat),
        decreases ops.len()-i,
    {
        let op = &ops[i];
        if op.len()==0 {return None;}
        if op[0]==2 {
            t += tariffs::negation(width,scratch);
            let nq = tariffs::negation_ancilla(width,scratch);
            if nq > q { q = nq; }
        } else if op[0]==3 {
            if op.len()!=5 {return None;}
            let (units, anc) = tariffs::add_circuit(width,op[4],sliced,gidney);
            a += units;
            if anc > q { q = anc; }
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
