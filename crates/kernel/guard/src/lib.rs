//! Verified runtime checks used on the scientific path, independent of serde,
//! the graph builder, hash function, BigUint library and floating point model.
#![forbid(unsafe_code)]
use vstd::prelude::*;
mod graph;
mod sum;
mod units;
mod layout;
mod cache;
pub use cache::*;
mod decimal;
pub use decimal::*;
mod accept;
pub use accept::*;
pub use graph::*;
pub use sum::*;
pub use units::*;
pub use layout::*;

verus! {

// The standard engine's own scope: exact widths and no PhaseTripleProduct
// tree (that walk is the extended engine's). Which options a board offers is
// decided once in `method_rules`; a shave walk reaches here with the fields
// `method_rules::canonical_shave_fields` drops already dropped.
pub fn compatible(exact: bool, triple: bool, tree: bool, scratch: bool, sliced: bool, shave: bool)
    -> (status: u8)
    ensures
        status <= 4,
        (status == 0) <==> exact && !(triple && tree) && !(shave && (scratch || sliced)),
        (status == 1) <==> !exact,
        (status == 2) <==> exact && triple && tree,
{
    if !exact { 1 }
    else if triple && tree { 2 }
    else if shave && (scratch || sliced) { 4 }
    else { 0 }
}

pub fn identical(left: &[u8], right: &[u8]) -> (same: bool)
    ensures same == (left@ == right@),
{
    if left.len() != right.len() { return false; }
    let mut i = 0usize;
    while i < left.len()
        invariant left.len() == right.len(), i <= left.len(),
            forall |j:int| 0 <= j < i ==> left[j] == right[j],
        decreases left.len()-i,
    {
        if left[i] != right[i] { return false; }
        i += 1;
    }
    assert(left@ =~= right@);
    true
}

// A request below the record limit cannot overflow a usize when paired with
// its output. Reject before allocating when the complete frame will not fit.
pub open spec fn frame(input: Seq<u8>, reply: Seq<u8>) -> Seq<u8> {
    seq![70u8, 83u8, 53u8, 0u8] + input + seq![0u8] + reply
}

pub fn seal(input: &[u8], reply: &[u8]) -> (ret: Option<Vec<u8>>)
    ensures
        ret.is_some() <==> input.len() + reply.len() + 5 <= 134217728 && !input@.contains(0u8),
        ret.is_some() ==> ret.unwrap()@ == frame(input@, reply@),
{
    if input.len() > 134217723 || reply.len() > 134217723-input.len() { return None; }
    let mut out = Vec::new();
    out.push(70u8);
    out.push(83u8);
    out.push(53u8);
    out.push(0u8);
    let mut i = 0usize;
    while i < input.len()
        invariant i <= input.len(),
            out@ == seq![70u8,83u8,53u8,0u8] + input@.take(i as int),
            forall |j:int| 0 <= j < i ==> input[j] != 0,
        decreases input.len()-i,
    {
        if input[i] == 0 { return None; }
        out.push(input[i]);
        i += 1;
        assert(out@ =~= seq![70u8,83u8,53u8,0u8] + input@.take(i as int));
    }
    out.push(0u8);
    assert(out@ =~= frame(input@,Seq::empty()));
    let mut j = 0usize;
    while j < reply.len()
        invariant j <= reply.len(), out@ == frame(input@,reply@.take(j as int)),
        decreases reply.len()-j,
    {
        out.push(reply[j]);
        j += 1;
        assert(out@ =~= frame(input@,reply@.take(j as int)));
    }
    assert(out@ =~= frame(input@,reply@));
    Some(out)
}

pub fn matches(input: &[u8], reply: &[u8], claim: &[u8]) -> (result: bool)
    ensures result <==> input.len()+reply.len()+5 <= 134217728 && !input@.contains(0u8)
                         && claim@ == frame(input@,reply@),
{
    match seal(input,reply) {
        None => false,
        Some(fresh) => identical(fresh.as_slice(),claim),
    }
}

}
