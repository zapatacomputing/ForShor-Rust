//! Independent exact replay in radix 256, little endian, with signed i8 digits.
#![forbid(unsafe_code)]
use vstd::prelude::*;

pub type Point = (bool, bool, Vec<u8>);
type Number = Vec<i8>;
type Row = Vec<Number>;

verus! {

// Largest shift a table instruction may carry; the same bound as
// `product_kernel::ARITH_SHIFT_BOUND`, restated because kernels have no deps.
pub const ARITH_SHIFT_BOUND: u64 = 32768;

pub open spec fn two(n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { 2 * two((n-1) as nat) }
}

proof fn compose(a: nat, b: nat)
    ensures two(a+b) == two(a)*two(b),
    decreases b,
{
    if b > 0 {
        let c = (b-1) as nat;
        compose(a,c);
        assert(two(a+b) == 2*two(a+c));
        assert(two(b) == 2*two(c));
        assert(two(a)*(2*two(c)) == 2*(two(a)*two(c))) by(nonlinear_arith);
    }
}

spec fn place(i: nat) -> int { two(8*i) }

proof fn next(i: nat)
    ensures place(i+1) == 256*place(i),
{
    compose(8*i,8);
    assert(two(8) == 256) by(compute);
}

// A prefix beyond the end is zero-extended.
spec fn prefix(s: Seq<i8>, i: nat) -> int
    decreases i,
{
    if i == 0 { 0 } else {
        prefix(s,(i-1) as nat) + place((i-1) as nat)*digit(s,i-1)
    }
}

spec fn digit(s: Seq<i8>, i: int) -> int {
    if 0 <= i < s.len() { s[i] as int } else { 0 }
}

spec fn value(s: Seq<i8>) -> int { prefix(s,s.len()) }

proof fn extended(s: Seq<i8>, i: nat)
    requires i >= s.len(),
    ensures prefix(s,i) == value(s),
    decreases i,
{
    if i > s.len() { extended(s,(i-1) as nat); }
}

proof fn same_prefix(s: Seq<i8>, t: Seq<i8>, i: nat)
    requires i <= s.len(), i <= t.len(), forall |j:int| 0 <= j < i ==> s[j] == t[j],
    ensures prefix(s,i) == prefix(t,i),
    decreases i,
{
    if i > 0 { same_prefix(s,t,(i-1) as nat); }
}

fn append(s: &mut Vec<i8>, d: i8)
    requires old(s).len() < usize::MAX,
    ensures final(s).len() == old(s).len()+1,
        value(final(s)@) == value(old(s)@) + place(old(s)@.len())*d,
{
    let ghost before = s@;
    s.push(d);
    proof { same_prefix(before,s@,before.len()); }
}

proof fn popped(s: Seq<i8>, t: Seq<i8>)
    requires s.len() == t.len()+1, s[t.len() as int] == 0,
        forall |j:int| 0 <= j < t.len() ==> s[j] == t[j],
    ensures value(s) == value(t),
{
    same_prefix(s,t,t.len());
    assert(digit(s,t.len() as int) == 0);
    assert(place(t.len()) * digit(s,t.len() as int) == 0);
    assert(prefix(s,t.len()+1) == prefix(s,t.len()));
}

fn trim(s: &mut Vec<i8>)
    ensures value(final(s)@) == value(old(s)@),
        final(s).len() == 0 || final(s)@.last() != 0,
{
    while s.len() > 0
        invariant value(s@) == value(old(s)@),
        decreases s.len(),
    {
        if s[s.len()-1] != 0 { return; }
        let ghost before = s@;
        s.pop();
        proof { popped(before,s@); }
    }
}

fn read(s: &[i8], i: usize) -> (d: i32)
    ensures d == digit(s@,i as int), -128 <= d <= 127,
{
    if i < s.len() { s[i] as i32 } else { 0 }
}

// Offset to a nonnegative dividend so Rust's truncating division implements
// floor. Subtract the bias in the quotient, recenter the residue in [-128,127].
fn split(x: i32) -> (r: (i8,i32))
    requires -66048 <= x <= 66048,
    ensures x == r.0 + 256*r.1, -259 <= r.1 <= 259,
        -259 <= x <= 259 ==> -1 <= r.1 <= 1,
        -1 <= x <= 1 ==> r.1 == 0,
{
    let t = x + 128 + 256*260;
    ((t%256 - 128) as i8, t/256 - 260)
}

proof fn advance(v: int, a: int, b: int, x: int, y: int, m: int, n: int,
                 c: int, d: int, q: int, p: int)
    requires v + p*c == a*m + b*n, x*m + y*n + c == d + 256*q,
    ensures v + p*d + 256*p*q == (a+p*x)*m + (b+p*y)*n,
{
    assert(v + p*d + 256*p*q == (a+p*x)*m + (b+p*y)*n) by(nonlinear_arith)
        requires v + p*c == a*m + b*n, x*m + y*n + c == d + 256*q;
}

fn product(x: i32, m: i32) -> (p: i32)
    requires -128 <= x <= 127, -256 <= m <= 256,
    ensures p == x*m, -32768 <= p <= 32768,
{
    assert(-32768 <= x*m <= 32768) by(nonlinear_arith)
        requires -128 <= x <= 127, -256 <= m <= 256;
    x*m
}

// One fused recurrence serves addition, subtraction, small shifts and Horner
// multiplication. Exactly two extra digits suffice to flush either carry sign.
fn linear(a: &[i8], m: i32, b: &[i8], n: i32) -> (out: Option<Vec<i8>>)
    requires -256 <= m <= 256, -256 <= n <= 256,
    ensures out.is_some() ==> value(out.unwrap()@) == value(a@)*m + value(b@)*n,
        out.is_some() ==> out.unwrap().len() == 0 || out.unwrap()@.last() != 0,
{
    let count = if a.len() > b.len() { a.len() } else { b.len() };
    if count > usize::MAX-2 { return None; }
    let mut s = Vec::<i8>::new();
    let mut i = 0usize;
    let mut carry = 0i32;
    while i < count+2
        invariant i <= count+2 <= usize::MAX, s.len() == i,
            a.len() <= count, b.len() <= count,
            -256 <= m <= 256, -256 <= n <= 256,
            -259 <= carry <= 259, i > count ==> -1 <= carry <= 1,
            i == count+2 ==> carry == 0,
            value(s@) + place(i as nat)*carry == prefix(a@,i as nat)*m + prefix(b@,i as nat)*n,
        decreases count+2-i,
    {
        let x = read(a,i);
        let y = read(b,i);
        let (d,q) = split(product(x,m) + product(y,n) + carry);
        proof {
            next(i as nat);
            advance(value(s@),prefix(a@,i as nat),prefix(b@,i as nat),x as int,y as int,
                m as int,n as int,carry as int,d as int,q as int,place(i as nat));
        }
        append(&mut s,d);
        carry = q;
        i += 1;
    }
    proof { extended(a@,i as nat); extended(b@,i as nat); }
    trim(&mut s);
    Some(s)
}

proof fn magnitude(s: Seq<i8>, i: nat)
    requires i <= s.len(),
    ensures -place(i) < prefix(s,i) < place(i),
        i > 0 && digit(s,i-1) != 0 ==> prefix(s,i) != 0,
    decreases i,
{
    if i > 0 {
        let j = (i-1) as nat;
        magnitude(s,j);
        next(j);
        let p = place(j);
        let x = prefix(s,j);
        let d = digit(s,i-1);
        assert(-256*p < x+p*d < 256*p && (d != 0 ==> x+p*d != 0)) by(nonlinear_arith)
            requires -p < x < p, -128 <= d <= 127;
    }
}

fn equal(a: &[i8], b: &[i8]) -> (out: Option<bool>)
    ensures out.is_some() ==> (out.unwrap() == (value(a@) == value(b@))),
{
    let delta = linear(a,1,b,-1)?;
    proof { magnitude(delta@,delta@.len()); }
    Some(delta.len() == 0)
}

fn factor(r: u32) -> (m: i32)
    requires r <= 8,
    ensures m == two(r as nat), 1 <= m <= 256,
{
    let mut m = 1i32;
    let mut i = 0u32;
    while i < r
        invariant i <= r <= 8, m == two(i as nat), 1 <= m <= 256,
        decreases r-i,
    {
        proof {
            assert(i <= 7);
            reveal_with_fuel(two,9);
            assert(m <= 128);
        }
        m *= 2;
        i += 1;
    }
    m
}

proof fn assoc(a: int, b: int, c: int)
    ensures (a*b)*c == a*(b*c),
{
    assert((a*b)*c == a*(b*c)) by(nonlinear_arith);
}

fn left(a: &[i8], bits: u32) -> (out: Option<Vec<i8>>)
    requires bits <= ARITH_SHIFT_BOUND,
    ensures out.is_some() ==> value(out.unwrap()@) == value(a@)*two(bits as nat),
{
    let bytes = (bits/8) as usize;
    let m = factor(bits%8);
    let v = linear(a,m,&[],0)?;
    if v.len() == 0 {
        assert(value(a@) == 0) by(nonlinear_arith) requires value(a@)*m == 0, m > 0;
        return Some(v);
    }
    if v.len() > usize::MAX-bytes { return None; }
    let mut s = Vec::<i8>::new();
    while s.len() < bytes
        invariant s.len() <= bytes, value(s@) == 0,
        decreases bytes-s.len(),
    {
        append(&mut s,0);
    }
    let mut i = 0usize;
    while i < v.len()
        invariant i <= v.len(), s.len() == bytes+i, v.len()+bytes <= usize::MAX,
            value(s@) == prefix(v@,i as nat)*place(bytes as nat),
        decreases v.len()-i,
    {
        proof {
            compose(8*(i as nat),8*(bytes as nat));
            let p = place(i as nat);
            let q = place(bytes as nat);
            let d = v[i as int] as int;
            let x = prefix(v@,i as nat);
            assert(x*q + (p*q)*d == (x+p*d)*q) by(nonlinear_arith);
        }
        append(&mut s,v[i]);
        i += 1;
    }
    proof {
        compose((bits%8) as nat,8*(bytes as nat));
        assoc(value(a@),m as int,place(bytes as nat));
    }
    Some(s)
}

// First align the division to a byte boundary by multiplying by 2^(8-r).
// Exactness then amounts to checking every discarded digit, even for negatives.
fn right(a: &[i8], bits: u32) -> (out: Option<Vec<i8>>)
    requires bits <= ARITH_SHIFT_BOUND,
    ensures out.is_some() ==> value(out.unwrap()@)*two(bits as nat) == value(a@),
{
    let bytes = (bits/8 + 1) as usize;
    let m = factor(8-bits%8);
    let v = linear(a,m,&[],0)?;
    let mut i = 0usize;
    while i < bytes
        invariant i <= bytes, prefix(v@,i as nat) == 0,
        decreases bytes-i,
    {
        if read(v.as_slice(),i) != 0 { return None; }
        assert(digit(v@,i as int) == 0);
        assert(prefix(v@,i as nat+1) == prefix(v@,i as nat) + place(i as nat)*0);
        i += 1;
    }
    let mut s = Vec::<i8>::new();
    while i < v.len()
        invariant bytes <= i, i <= v.len() || i == bytes, s.len()+bytes == i,
            prefix(v@,i as nat) == value(s@)*place(bytes as nat),
        decreases v.len()-i,
    {
        proof {
            compose(8*s@.len(),8*(bytes as nat));
            let p = place(s@.len());
            let q = place(bytes as nat);
            let d = v[i as int] as int;
            let x = value(s@);
            assert(x*q + (p*q)*d == (x+p*d)*q) by(nonlinear_arith);
        }
        append(&mut s,v[i]);
        i += 1;
    }
    proof {
        extended(v@,i as nat);
        compose(bits as nat,(8-bits%8) as nat);
        let x = value(s@);
        let y = value(a@);
        let p = two(bits as nat);
        assert(x*(p*m) == y*m);
        assert(x*p == y) by(nonlinear_arith) requires x*(p*m) == y*m, m > 0;
    }
    Some(s)
}

pub open spec fn bytes(s: Seq<u8>, i: nat) -> int
    decreases s.len()-i,
{
    if i >= s.len() { 0 } else { s[i as int] + 256*bytes(s,i+1) }
}

pub open spec fn signed(p: Point) -> int {
    if p.1 { -bytes(p.2@,0) } else { bytes(p.2@,0) }
}

pub open spec fn canonical(p: Point) -> bool {
    p.2.len() <= 128 && (if p.2.len() == 0 { !p.1 } else { p.2@.last() != 0 })
}

fn unit(one: bool) -> (out: Number)
    ensures value(out@) == (if one { 1int } else { 0int }),
{
    let mut v = Vec::new();
    if one { append(&mut v,1); }
    v
}

// Descending bytes, Horner form. The accumulator and multiplicand have no
// machine-word bound. The sign is applied once to each byte of the point.
fn multiply(a: &[i8], p: &Point) -> (out: Option<Number>)
    ensures out.is_some() ==> value(out.unwrap()@) == value(a@)*signed(*p),
{
    let mut acc = Vec::new();
    let mut i = p.2.len();
    let ghost x = if p.1 { -value(a@) } else { value(a@) };
    while i > 0
        invariant i <= p.2.len(), value(acc@) == x*bytes(p.2@,i as nat),
            x == (if p.1 { -value(a@) } else { value(a@) }),
        decreases i,
    {
        i -= 1;
        let d = p.2[i] as i32;
        let m = if p.1 { -d } else { d };
        proof {
            let y = bytes(p.2@,i as nat+1);
            assert(bytes(p.2@,i as nat) == d+256*y);
            assert(value(a@)*m == x*d) by(nonlinear_arith)
                requires (m == d && value(a@) == x) || (m == -d && -value(a@) == x);
            assert((x*y)*256 + x*d == x*(d+256*y)) by(nonlinear_arith);
        }
        acc = linear(acc.as_slice(),256,a,m)?;
    }
    assert((-value(a@))*bytes(p.2@,0) == value(a@)*(-bytes(p.2@,0))) by(nonlinear_arith);
    Some(acc)
}

pub open spec fn same(a: Point, b: Point) -> bool {
    signed(a) == signed(b) && (a.0 == b.0 || signed(a) == 1 || signed(a) == -1)
}

pub open spec fn distinct(pts: Seq<Point>, n: int) -> bool {
    &&& forall |i:int| 0 <= i < n ==> canonical(#[trigger] pts[i])
    &&& forall |i:int,j:int| 0 <= i < j < n ==> !same(#[trigger] pts[i],#[trigger] pts[j])
}

fn points_ok(pts: &[Point]) -> (out: Option<()>)
    ensures out.is_some() ==> distinct(pts@,pts.len() as int),
{
    let one = unit(true);
    let minus = linear(one.as_slice(),-1,&[],0)?;
    let mut numbers = Vec::<Number>::new();
    let mut j = 0usize;
    while j < pts.len()
        invariant j <= pts.len(), numbers.len() == j, distinct(pts@,j as int),
            value(one@) == 1, value(minus@) == -1,
            forall |h:int| 0 <= h < j ==> value(#[trigger] numbers[h]@) == signed(pts[h]),
        decreases pts.len()-j,
    {
        let p = &pts[j];
        let len = p.2.len();
        if len > 128 || (if len == 0 { p.1 } else { p.2[len-1] == 0 }) { return None; }
        let z = multiply(one.as_slice(),p)?;
        let is_unit = equal(z.as_slice(),one.as_slice())? || equal(z.as_slice(),minus.as_slice())?;
        let mut i = 0usize;
        while i < j
            invariant i <= j < pts.len(), numbers.len() == j, *p == pts[j as int],
                value(z@) == signed(*p), is_unit == (signed(*p) == 1 || signed(*p) == -1),
                forall |h:int| 0 <= h < j ==> value(#[trigger] numbers[h]@) == signed(pts[h]),
                forall |h:int| 0 <= h < i ==> !same(#[trigger] pts[h],*p),
            decreases j-i,
        {
            if (is_unit || pts[i].0 == p.0) && equal(numbers[i].as_slice(),z.as_slice())? {
                return None;
            }
            i += 1;
        }
        numbers.push(z);
        j += 1;
    }
    Some(())
}

pub open spec fn power(x: int, n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { power(x,(n-1) as nat)*x }
}

pub open spec fn target(p: Point, k: int, j: int) -> int {
    power(signed(p),if p.0 { (k-1-j) as nat } else { j as nat })
}

spec fn row(r: Row) -> Seq<int> {
    Seq::new(r@.len(), |j:int| value(r[j]@))
}

// Visit a reciprocal row backwards, so each successive entry costs one
// multiplication, including the projective zero (infinity) case.
fn checkpoint(r: &Row, p: &Point) -> (out: Option<()>)
    ensures out.is_some() ==> forall |j:int| 0 <= j < r.len() ==>
        #[trigger] row(*r)[j] == target(*p,r.len() as int,j),
{
    let mut v = unit(true);
    let mut i = 0usize;
    while i < r.len()
        invariant i <= r.len(), value(v@) == power(signed(*p),i as nat),
            forall |j:int| 0 <= j < r.len() && (if p.0 { r.len()-1-j } else { j }) < i ==>
                #[trigger] row(*r)[j] == target(*p,r.len() as int,j),
        decreases r.len()-i,
    {
        let j = if p.0 { r.len()-1-i } else { i };
        if !equal(r[j].as_slice(),v.as_slice())? { return None; }
        assert(row(*r)[j as int] == target(*p,r.len() as int,j as int));
        i += 1;
        if i == r.len() { return Some(()); }
        v = multiply(v.as_slice(),p)?;
    }
    Some(())
}

pub open spec fn well_formed(op: Seq<u32>, k: int) -> bool {
    &&& op.len() >= 2 && op[1] < k
    &&& match op[0] {
        0 | 1 => op.len() == 3 && op[2] <= ARITH_SHIFT_BOUND,
        2 | 4 => op.len() == 2,
        3 => op.len() == 5 && op[2] < k && op[2] != op[1] && op[3] <= 1 && op[4] <= ARITH_SHIFT_BOUND,
        _ => false,
    }
}

fn valid(op: &[u32], k: usize) -> (ok: bool)
    ensures ok == well_formed(op@,k as int),
{
    if op.len() < 2 || op[1] as usize >= k { return false; }
    match op[0] {
        0 | 1 => op.len() == 3 && op[2] as u64 <= ARITH_SHIFT_BOUND,
        2 | 4 => op.len() == 2,
        3 => op.len() == 5 && (op[2] as usize) < k && op[2] != op[1] && op[3] <= 1 && op[4] as u64 <= ARITH_SHIFT_BOUND,
        _ => false,
    }
}

pub open spec fn transition(op: Seq<u32>, a: int, b: int, z: int) -> bool {
    match op[0] {
        0 => z == a*two(op[2] as nat),
        1 => z*two(op[2] as nat) == a,
        2 => z == -a,
        3 => z == (if op[3] == 1 { a-b*two(op[4] as nat) } else { a+b*two(op[4] as nat) }),
        _ => false,
    }
}

fn change(a: &Row, b: &Row, op: &[u32]) -> (out: Option<Row>)
    requires a.len() == b.len(), well_formed(op@,a.len() as int), op[0] != 4,
    ensures out.is_some() ==> out.unwrap().len() == a.len(),
        out.is_some() ==> forall |j:int| 0 <= j < a.len() ==>
            transition(op@,row(*a)[j],row(*b)[j],#[trigger] row(out.unwrap())[j]),
{
    let mut result = Row::new();
    let mut j = 0usize;
    while j < a.len()
        invariant j <= a.len() == b.len(), result.len() == j,
            well_formed(op@,a.len() as int), op[0] != 4,
            forall |h:int| 0 <= h < j ==>
                transition(op@,row(*a)[h],row(*b)[h],value(#[trigger] result[h]@)),
        decreases a.len()-j,
    {
        let x = a[j].as_slice();
        let z = match op[0] {
            0 => left(x,op[2])?,
            1 => right(x,op[2])?,
            2 => linear(x,-1,&[],0)?,
            _ => {
                let y = left(b[j].as_slice(),op[4])?;
                if op[3] == 1 { linear(x,1,y.as_slice(),-1)? }
                else { linear(x,1,y.as_slice(),1)? }
            }
        };
        assert(transition(op@,row(*a)[j as int],row(*b)[j as int],value(z@)));
        result.push(z);
        j += 1;
    }
    Some(result)
}

pub open spec fn basis(k: int, i: int) -> Seq<int> {
    Seq::new(k as nat, |j:int| if i == j { 1int } else { 0int })
}

fn initial_row(k: usize, i: usize) -> (r: Row)
    ensures r.len() == k, row(r) == basis(k as int,i as int),
{
    let mut r = Row::new();
    let mut j = 0usize;
    while j < k
        invariant j <= k, r.len() == j,
            forall |h:int| 0 <= h < j ==> value(#[trigger] r[h]@) == basis(k as int,i as int)[h],
        decreases k-j,
    {
        r.push(unit(j == i));
        j += 1;
    }
    assert(row(r) =~= basis(k as int,i as int));
    r
}

fn restored(r: &Row, i: usize) -> (out: Option<()>)
    ensures out.is_some() ==> row(*r) == basis(r.len() as int,i as int),
{
    let mut j = 0usize;
    while j < r.len()
        invariant j <= r.len(), forall |h:int| 0 <= h < j ==>
            value(#[trigger] r[h]@) == basis(r.len() as int,i as int)[h],
        decreases r.len()-j,
    {
        let wanted = unit(i == j);
        if !equal(r[j].as_slice(),wanted.as_slice())? { return None; }
        j += 1;
    }
    assert(row(*r) =~= basis(r.len() as int,i as int));
    Some(())
}

pub ghost struct State {
    pub cells: Seq<Seq<int>>,
    pub seen: nat,
}

spec fn state(rows: Seq<Row>, seen: usize) -> State {
    State { cells: Seq::new(rows.len(), |i:int| row(rows[i])), seen: seen as nat }
}

spec fn square(rows: Seq<Row>, k: int) -> bool {
    rows.len() == k && forall |i:int| 0 <= i < k ==> (#[trigger] rows[i]).len() == k
}

pub open spec fn identity(k: int) -> Seq<Seq<int>> {
    Seq::new(k as nat, |i:int| basis(k,i))
}

#[verifier::opaque]
pub open spec fn follows(a: State, b: State, op: Seq<u32>, pts: Seq<Point>, k: int) -> bool {
    let d = op[1] as int;
    let s = if op[0] == 3 { op[2] as int } else { d };
    &&& well_formed(op,k)
    &&& a.cells.len() == k && b.cells.len() == k
    &&& forall |i:int| #![trigger a.cells[i]] #![trigger b.cells[i]]
        0 <= i < k ==> a.cells[i].len() == k && b.cells[i].len() == k
    &&& if op[0] == 4 {
        &&& a.cells == b.cells
        &&& a.seen < pts.len() && b.seen == a.seen+1
        &&& forall |j:int| 0 <= j < k ==> #[trigger] a.cells[d][j] == target(pts[a.seen as int],k,j)
    } else {
        &&& b.seen == a.seen
        &&& forall |i:int| 0 <= i < k && i != d ==> b.cells[i] == a.cells[i]
        &&& forall |j:int| 0 <= j < k ==>
            transition(op,a.cells[d][j],a.cells[s][j],#[trigger] b.cells[d][j])
    }
}

fn step(rows: &mut Vec<Row>, seen: &mut usize, op: &[u32], pts: &[Point]) -> (out: Option<()>)
    requires square(old(rows)@,old(rows).len() as int),
    ensures out.is_some() ==> square(final(rows)@,old(rows).len() as int),
        out.is_some() ==> follows(state(old(rows)@,*old(seen)),state(final(rows)@,*final(seen)),
            op@,pts@,old(rows).len() as int),
{
    proof { reveal(follows); }
    let k = rows.len();
    if !valid(op,k) { return None; }
    let d = op[1] as usize;
    if op[0] == 4 {
        if *seen >= pts.len() { return None; }
        checkpoint(&rows[d],&pts[*seen])?;
        *seen += 1;
    } else {
        let s = if op[0] == 3 { op[2] as usize } else { d };
        let result = change(&rows[d],&rows[s],op)?;
        rows.set(d,result);
    }
    Some(())
}

pub open spec fn history(k: int, pts: Seq<Point>, ops: Seq<Vec<u32>>, trace: Seq<State>) -> bool {
    &&& trace.len() == ops.len()+1
    &&& trace[0].cells == identity(k) && trace[0].seen == 0
    &&& trace.last().cells == identity(k) && trace.last().seen == pts.len()
    &&& forall |i:int| 0 <= i < ops.len() ==>
        follows(trace[i],trace[i+1],#[trigger] ops[i]@,pts,k)
}

pub open spec fn admissible(k: int, triple: bool, pts: Seq<Point>, ops: Seq<Vec<u32>>) -> bool {
    &&& 2 <= k <= 64
    &&& 1 <= ops.len() <= 65536
    &&& pts.len() == (if triple { 3*k-2 } else { 2*k-1 })
    &&& distinct(pts,pts.len() as int)
    &&& exists |trace:Seq<State>| #[trigger] history(k,pts,ops,trace)
}

fn replay(k: usize, pts: &[Point], ops: &[Vec<u32>]) -> (out: Option<()>)
    ensures out.is_some() ==> exists |trace:Seq<State>| #[trigger] history(k as int,pts@,ops@,trace),
{
    let mut rows = Vec::<Row>::new();
    while rows.len() < k
        invariant rows.len() <= k,
            forall |i:int| 0 <= i < rows.len() ==> row(#[trigger] rows[i]) == basis(k as int,i),
        decreases k-rows.len(),
    {
        let r = initial_row(k,rows.len());
        rows.push(r);
    }
    assert(square(rows@,k as int));
    let mut seen = 0usize;
    assert(state(rows@,seen).cells =~= identity(k as int));
    let ghost mut trace = seq![state(rows@,seen)];
    let mut i = 0usize;
    while i < ops.len()
        invariant i <= ops.len(), square(rows@,k as int),
            trace.len() == i+1, trace[0].cells == identity(k as int), trace[0].seen == 0,
            trace.last() == state(rows@,seen),
            forall |h:int| 0 <= h < i ==>
                follows(trace[h],trace[h+1],#[trigger] ops[h]@,pts@,k as int),
        decreases ops.len()-i,
    {
        step(&mut rows,&mut seen,ops[i].as_slice(),pts)?;
        proof {
            assert(follows(trace[i as int],state(rows@,seen),ops[i as int]@,pts@,k as int));
            trace = trace.push(state(rows@,seen));
        }
        i += 1;
    }
    if seen != pts.len() { return None; }
    let mut d = 0usize;
    while d < k
        invariant d <= k, square(rows@,k as int),
            forall |h:int| 0 <= h < d ==> row(#[trigger] rows[h]) == basis(k as int,h),
        decreases k-d,
    {
        restored(&rows[d],d)?;
        d += 1;
    }
    assert(state(rows@,seen).cells =~= identity(k as int));
    assert(history(k as int,pts@,ops@,trace));
    Some(())
}

/// Success certifies the original operation vectors, with one simultaneous
/// integer matrix trace. The caller budgets total coefficient work.
pub fn certify(k: u8, triple: bool, pts: &[(bool,bool,Vec<u8>)], ops: &[Vec<u32>]) -> (pass: bool)
    ensures pass ==> admissible(k as int,triple,pts@,ops@),
{
    if k < 2 || k > 64 || ops.len() == 0 || ops.len() > 65536 { return false; }
    let size = k as usize;
    let count = if triple { 3*size-2 } else { 2*size-1 };
    if pts.len() != count || points_ok(pts).is_none() { return false; }
    replay(size,pts,ops).is_some()
}

}
