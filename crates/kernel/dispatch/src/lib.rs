//! Phase-product band selection and preorder syntax.
#![forbid(unsafe_code)]

mod grammar;
use vstd::prelude::*;

verus! {

/// First eligible band in input order, even for an unsorted list.
pub fn select(thresholds: &[u64], width: u64) -> (result: Option<usize>)
    ensures
        match result {
            Some(i) => i < thresholds.len() && thresholds[i as int] <= width
                && forall|j: int| 0 <= j < i ==> thresholds[j] > width,
            None => forall|j: int| 0 <= j < thresholds.len() ==> thresholds[j] > width,
        },
{
    let mut i = 0usize;
    while i < thresholds.len()
        invariant
            i <= thresholds.len(),
            forall|j: int| 0 <= j < i ==> thresholds[j] > width,
        decreases thresholds.len() - i,
    {
        if thresholds[i] <= width {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// A nonempty list whose adjacent thresholds strictly decrease.
pub fn descending(thresholds: &[u64]) -> (valid: bool)
    ensures valid <==> thresholds.len() > 0 && (forall|j: int| 1 <= j < thresholds.len()
        ==> thresholds[j - 1] > #[trigger] thresholds[j]),
{
    if thresholds.is_empty() {
        return false;
    }
    let mut i = 1usize;
    while i < thresholds.len()
        invariant
            1 <= i <= thresholds.len(),
            forall|j: int| 1 <= j < i ==> thresholds[j - 1] > #[trigger] thresholds[j],
        decreases thresholds.len() - i,
    {
        if thresholds[i - 1] <= thresholds[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Exactly one tree. A node's children precede all its outstanding siblings.
pub fn tree_valid(radices: &[u8], tree: &[u32]) -> (valid: bool)
    ensures valid <==> grammar::one(radices@, tree@, 0, tree.len() as int),
{
    let mut i = 0usize;
    // Even an all-header prefix adds at most 508 slots per node.
    let mut pending = 1u128;
    proof { grammar::singleton(radices@, tree@); }
    while i < tree.len() && pending > 0
        invariant
            i <= tree.len(),
            pending <= 1 + 508 * i,
            grammar::one(radices@, tree@, 0, tree.len() as int) <==>
                grammar::forest(radices@, tree@, i as int, tree.len() as int, pending as int),
        decreases tree.len() - i,
    {
        proof { grammar::step(radices@, tree@, i as int, pending as int); }
        let tag = tree[i];
        pending -= 1;
        if tag == 0 || tag == 1 {
            i += 1;
        } else {
            if tag != 2 || tree.len() - i < 3 {
                return false;
            }
            let band = tree[i + 1] as usize;
            if band >= radices.len() {
                return false;
            }
            let k = radices[band] as u32;
            let arity = tree[i + 2];
            if k < 2 || arity != 2 * k - 1 {
                return false;
            }
            pending += arity as u128;
            i += 3;
        }
    }
    proof { grammar::finished(radices@, tree@, i as int, pending as int); }
    i == tree.len() && pending == 0
}

}
