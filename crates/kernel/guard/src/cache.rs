//! An immutable witness can only be manufactured by a successful signed
//! arbitrary-precision replay. Hits compare all typed inputs, not a digest.
use vstd::prelude::*;

verus! {

type Point = (bool,bool,Vec<u8>);

pub struct Certificate {
    k: u8,
    triple: bool,
    points: Vec<Point>,
    ops: Vec<Vec<u32>>,
    key: Vec<u8>,
}

pub open spec fn ops_equiv(x: Seq<Vec<u32>>, y: Seq<Vec<u32>>) -> bool {
    x.len()==y.len() && forall |i:int| 0 <= i < x.len() ==> x[i]@ == y[i]@
}

pub open spec fn points_equiv(x: Seq<Point>, y: Seq<Point>) -> bool {
    x.len()==y.len() && forall |i:int| 0 <= i < x.len() ==>
        x[i].0 == y[i].0 && x[i].1 == y[i].1 && x[i].2@ == y[i].2@
}

fn same_ops(x: &[Vec<u32>], y: &[Vec<u32>]) -> (equal: bool)
    ensures equal ==> ops_equiv(x@,y@),
{
    if x.len()!=y.len() { return false; }
    let mut i = 0usize;
    while i < x.len()
        invariant x.len()==y.len(), i <= x.len(),
            forall |j:int| 0 <= j < i ==> x[j]@ == y[j]@,
        decreases x.len()-i,
    {
        if x[i] != y[i] {return false;}
        i += 1;
    }
    true
}

fn same_points(x: &[Point], y: &[Point]) -> (equal: bool)
    ensures equal ==> points_equiv(x@,y@),
{
    if x.len()!=y.len() { return false; }
    let mut i = 0usize;
    while i < x.len()
        invariant x.len()==y.len(), i <= x.len(),
            forall |j:int| 0 <= j < i ==> x[j].0 == y[j].0 && x[j].1 == y[j].1 && x[j].2@ == y[j].2@,
        decreases x.len()-i,
    {
        if x[i].0 != y[i].0 || x[i].1 != y[i].1 || x[i].2 != y[i].2 {return false;}
        i += 1;
    }
    true
}

impl Certificate {
    #[verifier::type_invariant]
    spec fn valid(&self) -> bool {
        wide_check::admissible(self.k as int,self.triple,self.points@,self.ops@)
    }

    pub closed spec fn binds(&self,k:u8,triple:bool,pts:Seq<Point>,ops:Seq<Vec<u32>>,key:Seq<u8>) -> bool {
        &&& self.key@ == key
        &&& self.k == k && self.triple == triple
        &&& wide_check::admissible(k as int,triple,self.points@,self.ops@)
        &&& points_equiv(self.points@,pts) && ops_equiv(self.ops@,ops)
    }

    pub fn new(k: u8, triple: bool, points: Vec<Point>, ops: Vec<Vec<u32>>, key: Vec<u8>)
        -> (out: Option<Self>)
        ensures out.is_some() ==> wide_check::admissible(k as int,triple,points@,ops@),
    {
        if !wide_check::certify(k,triple,points.as_slice(),ops.as_slice()) { return None; }
        Some(Certificate { k, triple, points, ops, key })
    }

    pub fn authorizes(&self, k: u8, triple: bool, points: &[Point], ops: &[Vec<u32>], key: &[u8])
        -> (ok: bool)
        ensures ok ==> self.binds(k,triple,points@,ops@,key@),
    {
        proof { use_type_invariant(self); }
        self.k == k && self.triple == triple && crate::identical(self.key.as_slice(),key)
            && same_points(self.points.as_slice(),points) && same_ops(self.ops.as_slice(),ops)
    }
}

}
