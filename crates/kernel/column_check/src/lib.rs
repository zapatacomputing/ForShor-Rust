//! Independent, proof-checked certificate for the actual ordered operation
//! vectors. Each column replay has at most 64 cells. A failed certificate
//! cannot be used as a proof that a large table is invalid.
#![forbid(unsafe_code)]
use product_kernel::{add_scaled, checkpoints, exact_right, multiply, valid_op};
use vstd::prelude::*;

verus! {

// Deferred left shifts are needed by historical tables that temporarily
// shift a register by 230 places, observe a different row, then shift back.
#[derive(Clone, Copy)]
struct Cell {
    base: i64,
    shift: u32,
}

proof fn compose(x: int, a: nat, b: nat)
    ensures product_kernel::scaled(product_kernel::scaled(x,a),b) == product_kernel::scaled(x,a+b),
    decreases b,
{
    if b != 0 { compose(x,a,(b-1) as nat); }
}

impl Cell {
    spec fn value(self) -> int { product_kernel::scaled(self.base as int, self.shift as nat) }

    fn number(self) -> (out: Option<i64>)
        ensures out.is_some() ==> out.unwrap() == self.value(),
    {
        if self.shift > 63 { return None; }
        add_scaled(0, self.base, false, self.shift)
    }

    fn right(self, n: u32) -> (out: Option<Cell>)
        ensures out.is_some() ==> product_kernel::scaled(out.unwrap().value(), n as nat) == self.value(),
    {
        if n <= self.shift {
            proof { compose(self.base as int, (self.shift-n) as nat, n as nat); }
            Some(Cell { base: self.base, shift: self.shift-n })
        } else {
            let x = exact_right(self.base, n-self.shift)?;
            proof { compose(x as int, (n-self.shift) as nat, self.shift as nat); }
            Some(Cell { base: x, shift: 0 })
        }
    }
}

pub open spec fn power(x: int, n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { x * power(x,(n-1) as nat) }
}

pub open spec fn entry(p: (bool,i64), k: int, j: int) -> int {
    power(p.1 as int, if p.0 { (k-1-j) as nat } else { j as nat })
}

fn expected(p: (bool,i64), k: usize, j: usize) -> (out: Option<i64>)
    requires j < k,
    ensures out.is_some() ==> out.unwrap() == entry(p,k as int,j as int),
{
    let n = if p.0 { k-1-j } else { j };
    let mut i = 0usize;
    let mut value = 1i64;
    while i < n
        invariant i <= n, value == power(p.1 as int, i as nat),
        decreases n-i,
    {
        value = multiply(p.1,value)?;
        i += 1;
    }
    Some(value)
}

pub ghost struct State {
    pub cells: Seq<int>,
    pub seen: nat,
}

pub open spec fn basis(k: int, j: int) -> Seq<int> {
    Seq::new(k as nat, |i: int| if i == j { 1int } else { 0int })
}

#[verifier::opaque]
pub open spec fn follows(a: State, b: State, op: Seq<u32>, pts: Seq<(bool,i64)>, k: int, j: int) -> bool {
    let d = op[1] as int;
    &&& product_kernel::well_formed(op,k)
    &&& a.cells.len() == k && b.cells.len() == k
    &&& if op[0] == 4 {
        &&& a.seen < pts.len() && b.seen == a.seen+1
        &&& a.cells == b.cells
        &&& a.cells[d] == entry(pts[a.seen as int],k,j)
    } else {
        &&& a.seen == b.seen
        &&& forall |h: int| 0 <= h < k && h != d ==> b.cells[h] == a.cells[h]
        &&& match op[0] {
            0 => b.cells[d] == product_kernel::scaled(a.cells[d],op[2] as nat),
            1 => product_kernel::scaled(b.cells[d],op[2] as nat) == a.cells[d],
            2 => b.cells[d] == -a.cells[d],
            _ => {
                let src = a.cells[op[2] as int];
                b.cells[d] == a.cells[d] + product_kernel::scaled(if op[3] == 1 { -src } else { src }, op[4] as nat)
            },
        }
    }
}

spec fn state(regs: [Cell;64], k: int, seen: usize) -> State {
    State { cells: Seq::new(k as nat, |i:int| regs[i].value()), seen: seen as nat }
}

pub open spec fn history(ops: Seq<Vec<u32>>, pts: Seq<(bool,i64)>, k: int, j: int,
                         trace: Seq<State>) -> bool {
    &&& trace.len() == ops.len()+1
    &&& trace[0].cells == basis(k,j) && trace[0].seen == 0
    &&& trace.last().cells == basis(k,j) && trace.last().seen == pts.len()
    &&& forall |i:int| 0 <= i < ops.len() ==> follows(trace[i], trace[i+1], #[trigger] ops[i]@,pts,k,j)
}

fn instruction(regs: &mut [Cell;64], seen: &mut usize, k: u8, j: usize,
               op: &[u32], points: &[(bool,i64)]) -> (out: Option<()>)
    requires 2 <= k <= 64, j < k,
    ensures out.is_some() ==> follows(state(*old(regs),k as int,*old(seen)),
        state(*final(regs),k as int,*final(seen)),op@,points@,k as int,j as int),
{
    proof { reveal(follows); }
    if !valid_op(op,k) { return None; }
    let d = op[1] as usize;
    let old_cell = regs[d];
    match op[0] {
        0 => {
            if old_cell.shift > u32::MAX - op[2] { return None; }
            proof { compose(old_cell.base as int,old_cell.shift as nat,op[2] as nat); }
            regs[d] = Cell { base: old_cell.base, shift: old_cell.shift + op[2] };
        }
        1 => { regs[d] = old_cell.right(op[2])?; }
        2 => {
            let v = old_cell.number()?;
            let y = add_scaled(0,v,true,0)?;
            regs[d] = Cell { base: y, shift: 0 };
        }
        3 => {
            let dst = old_cell.number()?;
            let src = regs[op[2] as usize].number()?;
            let y = add_scaled(dst,src,op[3] == 1,op[4])?;
            regs[d] = Cell { base: y, shift: 0 };
        }
        _ => {
            if *seen >= points.len() { return None; }
            let p = points[*seen];
            if old_cell.number()? != expected(p,k as usize,j)? { return None; }
            *seen += 1;
        }
    }
    Some(())
}

pub open spec fn column_ok(ops: Seq<Vec<u32>>, pts: Seq<(bool,i64)>, k: int, j: int) -> bool {
    exists |trace:Seq<State>| #[trigger] history(ops,pts,k,j,trace)
}

fn column(ops: &[Vec<u32>], pts: &[(bool,i64)], k: u8, j: usize) -> (out: Option<()>)
    requires 2 <= k <= 64, j < k,
    ensures out.is_some() ==> column_ok(ops@,pts@,k as int,j as int),
{
    let mut regs = [Cell { base:0, shift:0 };64];
    regs[j] = Cell { base:1, shift:0 };
    let mut seen = 0usize;
    let mut i = 0usize;
    assert(state(regs,k as int,seen).cells =~= basis(k as int,j as int));
    let ghost mut trace = seq![state(regs,k as int,seen)];
    while i < ops.len()
        invariant i <= ops.len(), 2 <= k <= 64, j < k,
            trace.len() == i+1, trace[0].cells == basis(k as int,j as int), trace[0].seen == 0,
            trace.last() == state(regs,k as int,seen),
            forall |a:int| 0 <= a < i ==> follows(trace[a], trace[a+1],#[trigger] ops[a]@,pts@,k as int,j as int),
        decreases ops.len()-i,
    {
        instruction(&mut regs, &mut seen, k, j, &ops[i], pts)?;
        proof {
            assert(follows(trace[i as int],state(regs,k as int,seen),ops[i as int]@,pts@,k as int,j as int));
            trace = trace.push(state(regs,k as int,seen));
        }
        i += 1;
    }
    let result = restored(&regs,k,j,seen,pts.len());
    proof {
        if result.is_some() {
            assert(state(regs,k as int,seen).cells =~= basis(k as int,j as int));
            assert(history(ops@,pts@,k as int,j as int,trace));
        }
    }
    result
}

fn restored(regs: &[Cell;64], k: u8, j: usize, seen: usize, count: usize) -> (out: Option<()>)
    requires 2 <= k <= 64, j < k,
    ensures out.is_some() ==> seen == count,
        out.is_some() ==> forall |a:int| 0 <= a < k ==>
        #[trigger] regs[a].value() == basis(k as int,j as int)[a],
{
    if seen != count { return None; }
    let mut h = 0usize;
    while h < k as usize
        invariant h <= k <= 64, j < k,
            forall |a:int| 0 <= a < h ==> #[trigger] regs[a].value() == basis(k as int,j as int)[a],
        decreases k-h,
    {
        let wanted = if h == j { 1i64 } else { 0i64 };
        if regs[h].number()? != wanted { return None; }
        h += 1;
    }
    Some(())
}

// z and 1/m can coincide over the integers only for z = m = 1 or -1.
// In particular, int 0 and frac 0 (infinity) are different points.
pub open spec fn same(a: (bool,i64), b: (bool,i64)) -> bool {
    a.1 == b.1 && (a.0 == b.0 || a.1 == 1 || a.1 == -1)
}

pub open spec fn distinct(pts: Seq<(bool,i64)>, n: int) -> bool {
    forall |i:int,j:int| 0 <= i < j < n ==> !same(#[trigger] pts[i], #[trigger] pts[j])
}

fn fresh(pts: &[(bool,i64)], j: usize) -> (pass: bool)
    requires j < pts.len(),
    ensures pass ==> forall |h:int| 0 <= h < j ==> !same(#[trigger] pts[h],pts[j as int]),
{
    let a = pts[j];
    let mut i = 0usize;
    while i < j
        invariant i <= j < pts.len(), a == pts[j as int],
            forall |h:int| 0 <= h < i ==> !same(#[trigger] pts[h],a),
        decreases j-i,
    {
        let b = pts[i];
        if a.1 == b.1 && (a.0 == b.0 || a.1 == 1 || a.1 == -1) { return false; }
        i += 1;
    }
    true
}

fn unique(pts: &[(bool,i64)]) -> (pass: bool)
    ensures pass ==> distinct(pts@,pts.len() as int),
{
    let mut j = 0usize;
    while j < pts.len()
        invariant j <= pts.len(), distinct(pts@,j as int),
        decreases pts.len()-j,
    {
        if !fresh(pts,j) { return false; }
        j += 1;
    }
    true
}

pub open spec fn admissible(k: int, triple: bool, pts: Seq<(bool,i64)>, ops: Seq<Vec<u32>>) -> bool {
    &&& 2 <= k <= 64
    &&& pts.len() == (if triple { 3*k-2 } else { 2*k-1 })
    &&& distinct(pts,pts.len() as int)
    &&& forall |j:int| 0 <= j < k ==> column_ok(ops,pts,k,j)
}

pub fn certify(k: u8, triple: bool, pts: &[(bool,i64)], ops: &[Vec<u32>]) -> (pass: bool)
    ensures pass ==> admissible(k as int,triple,pts@,ops@),
{
    if k < 2 || k > 64 || pts.len() != checkpoints(k,triple) || !unique(pts) { return false; }
    let mut j = 0usize;
    while j < k as usize
        invariant 2 <= k <= 64, j <= k,
            forall |c:int| 0 <= c < j ==> column_ok(ops@,pts@,k as int,c),
        decreases k-j,
    {
        if column(ops,pts,k,j).is_none() { return false; }
        j += 1;
    }
    true
}

}
