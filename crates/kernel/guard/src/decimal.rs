//! Bind JSON integer tokens to the verifier's little-endian sign/magnitude
//! representation. No reliance on the host's floating-point number parser.
use vstd::prelude::*;

verus! {

pub open spec fn base256(n: nat) -> int
    decreases n,
{
    if n==0 {1} else {256*base256((n-1) as nat)}
}

pub open spec fn lo(x: Seq<u8>, n: nat) -> int
    recommends n <= x.len(),
    decreases n,
{
    if n==0 {0} else {lo(x,(n-1) as nat) + x[n-1]*base256((n-1) as nat)}
}

proof fn prefix_unchanged(x: Seq<u8>, d: u8, i: nat)
    requires i <= x.len(),
    ensures lo(x.push(d),i) == lo(x,i),
    decreases i,
{
    if i>0 { prefix_unchanged(x,d,(i-1) as nat); }
}

proof fn split(x: Seq<u8>, i: nat)
    requires i <= x.len(),
    ensures lo(x,x.len()) == lo(x,i) + base256(i)*wide_check::bytes(x,i),
    decreases x.len()-i,
{
    if i < x.len() {
        split(x,i+1);
        let b = base256(i);
        let tail = wide_check::bytes(x,i+1);
        let digit = x[i as int] as int;
        assert(b*(digit+256*tail) == digit*b + (256*b)*tail) by(nonlinear_arith);
    }
}

proof fn mul_step(b:int, carry:int, next:int, limb:int, answer:int)
    requires 10*limb+carry == answer+256*next,
    ensures (10*limb+carry)*b == 10*(limb*b)+carry*b,
            (answer+256*next)*b == answer*b+next*(256*b),
{
    assert((10*limb+carry)*b == 10*(limb*b)+carry*b) by(nonlinear_arith);
    assert((answer+256*next)*b == answer*b+next*(256*b)) by(nonlinear_arith);
}

fn extend(x:&[u8], digit:u8) -> (y:Vec<u8>)
    requires digit < 10, x.len()<=128,
    ensures wide_check::bytes(y@,0) == 10*wide_check::bytes(x@,0)+digit,
{
    let mut out = Vec::<u8>::new();
    let mut carry = digit as u16;
    let mut i = 0usize;
    while i < x.len()
        invariant i <= x.len() <= 128, out.len()==i, carry<10,
            lo(out@,i as nat)+carry*base256(i as nat) == 10*lo(x@,i as nat)+digit,
        decreases x.len()-i,
    {
        let v = 10*(x[i] as u16) + carry;
        let low = (v%256) as u8;
        let high = v/256;
        proof {
            prefix_unchanged(out@,low,i as nat);
            mul_step(base256(i as nat),carry as int,high as int,x[i as int] as int,low as int);
        }
        out.push(low);
        carry = high;
        i += 1;
    }
    if carry != 0 {
        proof {prefix_unchanged(out@,carry as u8,i as nat);}
        out.push(carry as u8);
    }
    proof { split(x@,0); split(out@,0); }
    out
}

pub open spec fn decimal(d: Seq<u8>, start: int, end: int) -> int
    recommends 0 <= start <= end <= d.len(),
    decreases end-start,
{
    if end <= start {0} else {10*decimal(d,start,end-1) + d[end-1] - 48}
}

pub open spec fn digits(d: Seq<u8>, start: int, end: int) -> bool {
    forall |i:int| start <= i < end ==> 48 <= #[trigger] d[i] <= 57
}

pub fn point(text:&[u8]) -> (out:Option<(bool,Vec<u8>)>)
    ensures out.is_some() ==> ({
        let start = if text[0]==45 {1int} else {0int};
        let n = decimal(text@,start,text.len() as int);
        let pair = out.unwrap();
        &&& start < text.len() <= 310
        &&& digits(text@,start,text.len() as int)
        &&& pair.1.len() <= 128
        &&& (if pair.0 { -wide_check::bytes(pair.1@,0) } else { wide_check::bytes(pair.1@,0) })
            == (if start==1 { -n } else { n })
    }),
{
    if text.len()==0 || text.len()>310 {return None;}
    let negative = text[0] == b'-';
    let start = if negative {1usize} else {0usize};
    if start >= text.len() || (text[start]==b'0' && text.len()>start+1) {return None;}
    let mut bytes = Vec::<u8>::new();
    let mut i = start;
    while i < text.len()
        invariant start <= i <= text.len(), bytes.len()<=128,
            digits(text@,start as int,i as int),
            wide_check::bytes(bytes@,0)==decimal(text@,start as int,i as int),
        decreases text.len()-i,
    {
        if text[i]<48 || text[i]>57 {return None;}
        bytes = extend(bytes.as_slice(),text[i]-48);
        if bytes.len()>128 {return None;}
        i += 1;
    }
    Some((negative && bytes.len()!=0,bytes))
}

// Only the rank of a threshold above the registered root is observable.
// Verify saturation without attempting to fit the whole decimal into u64.
pub fn threshold(text:&[u8], root:u64) -> (out: Option<u64>)
    requires root <= tariffs::ARITH_WIDTH_BOUND,
    ensures out.is_some() ==> ({
        let n = decimal(text@,0,text.len() as int);
        &&& text.len() > 0 && digits(text@,0,text.len() as int)
        &&& out.unwrap() == if n>root {root+1int} else {n}
    }),
{
    if text.len()==0 || (text.len()>1 && text[0]==48) {return None;}
    let mut x = 0u64;
    let mut i = 0usize;
    while i < text.len()
        invariant i <= text.len(), digits(text@,0,i as int), root <= tariffs::ARITH_WIDTH_BOUND, x<=root+1,
            x == (if decimal(text@,0,i as int)>root {root+1int} else {decimal(text@,0,i as int)}),
        decreases text.len()-i,
    {
        if text[i]<48 || text[i]>57 {return None;}
        let v = 10*x+(text[i]-48) as u64;
        x = if v > root { root + 1 } else { v };
        i += 1;
    }
    Some(x)
}

}
