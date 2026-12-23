//! Natural-number folding for repeated child calls.
use crate::Node;
use vstd::prelude::*;

verus! {

pub open spec fn radix(n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { 4294967296 * radix((n-1) as nat) }
}

// Prefix evaluation is zero-extended. It is independent of digit padding.
pub open spec fn prefix(x: Seq<u32>, n: nat) -> int
    decreases n,
{
    if n == 0 { 0 } else {
        let d = if n <= x.len() { x[n-1] as int } else { 0int };
        prefix(x,(n-1) as nat) + d * radix((n-1) as nat)
    }
}

pub open spec fn value(x: Seq<u32>) -> int { prefix(x,x.len()) }

proof fn zero_extend(x: Seq<u32>, n: nat)
    requires n >= x.len(),
    ensures prefix(x,n) == value(x),
    decreases n-x.len(),
{
    if n > x.len() { zero_extend(x,(n-1) as nat); }
}

proof fn append(x: Seq<u32>, d: u32, n: nat)
    requires n <= x.len(),
    ensures prefix(x.push(d),n) == prefix(x,n),
    decreases n,
{
    if n != 0 { append(x,d,(n-1) as nat); }
}

proof fn carry_step(acc: int, lhs: int, rhs: int, pos: int, a: int, b: int,
                    c: int, next: int, digit: int)
    requires acc + c * pos == lhs + rhs, a+b+c == digit+4294967296*next,
    ensures acc + digit*pos + next*(4294967296*pos) == (lhs+a*pos) + (rhs+b*pos),
{
    assert((a+b+c)*pos == a*pos + b*pos + c*pos) by(nonlinear_arith);
    assert((digit+4294967296*next)*pos == digit*pos + next*(4294967296*pos)) by(nonlinear_arith);
}

fn add(x: &[u32], y: &[u32]) -> (out: Vec<u32>)
    ensures value(out@) == value(x@)+value(y@),
{
    let n = if x.len() > y.len() { x.len() } else { y.len() };
    let mut result = Vec::<u32>::new();
    let mut i = 0usize;
    let mut carry = 0u64;
    while i < n
        invariant i <= n, carry <= 1, result.len() == i,
            value(result@) + carry*radix(i as nat) == prefix(x@,i as nat) + prefix(y@,i as nat),
        decreases n-i,
    {
        let a = if i < x.len() { x[i] as u64 } else { 0 };
        let b = if i < y.len() { y[i] as u64 } else { 0 };
        let total = a + b + carry;
        let digit = (total % 4294967296u64) as u32;
        let next = total / 4294967296u64;
        proof {
            carry_step(value(result@),prefix(x@,i as nat),prefix(y@,i as nat),radix(i as nat),
                       a as int,b as int,carry as int,next as int,digit as int);
            append(result@,digit,i as nat);
        }
        result.push(digit);
        carry = next;
        i += 1;
    }
    proof {
        zero_extend(x@,n as nat);
        zero_extend(y@,n as nat);
    }
    if carry != 0 {
        proof { append(result@,1,n as nat); }
        result.push(1);
    }
    result
}

pub open spec fn children(ids: Seq<Option<usize>>, amounts: Seq<Vec<u32>>, n: nat) -> int
    recommends n <= ids.len(),
    decreases n,
{
    if n == 0 { 0 } else {
        let term = match ids[n-1] {
            Some(id) => if id < amounts.len() { value(amounts[id as int]@) } else { 0int },
            None => 0int,
        };
        children(ids,amounts,(n-1) as nat) + term
    }
}

// Repeated child IDs add repeated charges. A null edge is a zero-width
// primary product and is legal only under the separate graph predicate.
fn equation(node: &Node, unit: u64, amounts: &[Vec<u32>], claimed: &[u32]) -> (ok: bool)
    ensures ok ==> value(claimed@) == unit + children(node.children@,amounts@,node.children@.len()),
{
    let mut total = Vec::<u32>::new();
    total.push((unit%4294967296) as u32);
    total.push((unit/4294967296) as u32);
    proof {
        assert(unit/4294967296 <= u32::MAX);
        assert(unit == unit%4294967296 + (unit/4294967296)*4294967296);
        assert(prefix(total@,0) == 0);
        assert(radix(0)==1);
        assert(radix(1)==4294967296);
        assert(prefix(total@,1) == unit%4294967296);
        assert(prefix(total@,2) == prefix(total@,1)+(unit/4294967296)*radix(1));
        assert(value(total@) == unit);
    }
    let mut i = 0usize;
    while i < node.children.len()
        invariant i <= node.children.len(),
            value(total@) == unit + children(node.children@,amounts@,i as nat),
        decreases node.children.len()-i,
    {
        if let Some(c) = node.children[i] {
            if c >= amounts.len() { return false; }
            total = add(total.as_slice(), amounts[c].as_slice());
        }
        i += 1;
    }
    equal_nat(total.as_slice(),claimed)
}

pub fn reconciles(graph: &[Node], units: &[u64], amounts: &[Vec<u32>]) -> (ok: bool)
    ensures ok ==> (graph.len() == units.len() == amounts.len() &&
        forall |i:int| 0 <= i < graph.len() ==> value(#[trigger] amounts[i]@) ==
            units[i] + children(graph[i].children@,amounts@,graph[i].children@.len())),
{
    if graph.len()!=units.len() || units.len()!=amounts.len() { return false; }
    let mut i = 0usize;
    while i < graph.len()
        invariant i <= graph.len(), graph.len()==units.len()==amounts.len(),
            forall |j:int| 0 <= j < i ==> value(#[trigger] amounts[j]@) == units[j] +
                children(graph[j].children@,amounts@,graph[j].children@.len()),
        decreases graph.len()-i,
    {
        if !equation(&graph[i],units[i],amounts,amounts[i].as_slice()) {return false;}
        i += 1;
    }
    true
}

fn equal_nat(x: &[u32], y: &[u32]) -> (ok: bool)
    ensures ok ==> value(x@) == value(y@),
{
    let mut i = 0usize;
    while i < x.len() || i < y.len()
        invariant prefix(x@,i as nat) == prefix(y@,i as nat),
        decreases x.len()+y.len()-i,
    {
        let a = if i < x.len() { x[i] } else { 0 };
        let b = if i < y.len() { y[i] } else { 0 };
        if a != b { return false; }
        i += 1;
    }
    proof { zero_extend(x@,i as nat); zero_extend(y@,i as nat); }
    true
}

// Values are little-endian radix-2^32 naturals of arbitrary length. The
// primitive census includes its subtrees; slice and compensation rows are
// audit subtotals and must not be charged a second time.
pub fn borrow_bill(tof: &[u32], cx: &[u32], cp: &[u32], ccp: &[u32],
                   toffoli: &[u32], clifford: &[u32], rotations: &[u32], base: &[u32],
                   leaves: &[u32], slice_leaves: &[u32], all_leaves: &[u32]) -> (ok: bool)
    ensures ok ==> ({
        &&& value(toffoli@) == value(tof@) + 2*value(ccp@)
        &&& value(clifford@) == value(cx@) + 2*(value(cp@)+value(ccp@))
        &&& value(rotations@) == 3*value(cp@)+5*value(ccp@)
        &&& value(base@) == 4*value(toffoli@)
        &&& value(all_leaves@) == value(leaves@)+value(slice_leaves@)
    }),
{
    let twice = add(ccp,ccp);
    let phases = add(cp,ccp);
    let pair = add(phases.as_slice(),phases.as_slice());
    let three = add(pair.as_slice(),phases.as_slice());
    let double_tof = add(toffoli,toffoli);
    equal_nat(add(tof,twice.as_slice()).as_slice(),toffoli)
        && equal_nat(add(cx,pair.as_slice()).as_slice(),clifford)
        && equal_nat(add(three.as_slice(),twice.as_slice()).as_slice(),rotations)
        && equal_nat(add(double_tof.as_slice(),double_tof.as_slice()).as_slice(),base)
        && equal_nat(add(leaves,slice_leaves).as_slice(),all_leaves)
}

// Empty residues incur cleanup, but no controlled product. Each nonempty
// residue must generate all three axis calls, not merely one per width.
pub fn slice_triplet(axis: &[u32], empty: &[u32], roots: &[u32]) -> (ok:bool)
    ensures ok ==> value(roots@) + 3*value(empty@) == 3*value(axis@),
{
    let twice = add(axis,axis);
    let due = add(twice.as_slice(),axis);
    let skipped = add(add(empty,empty).as_slice(),empty);
    let accounted = add(roots,skipped.as_slice());
    equal_nat(due.as_slice(),accounted.as_slice())
}

}
