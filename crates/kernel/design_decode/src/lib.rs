//! Verified token-stream recognizer for the preorder design-tree encoding
//! (`forshor.design_tree_tokens/v1`).
//!
//! Enforces:
//!   - Preorder token grammar (`0..=9` tags, `TreeNode{arity >= 2, frame}`,
//!     `Repeat`/`WindowStep` count >= 1, `Seq`/`Par`/`Ctrl` arity >= 1,
//!     `Module` slot `< 7`, `Overlay` scope `< 9` and form `< 5`, exact single
//!     tree with no trailing tokens);
//!   - Coherent-control and adjoint safety: every node under `Ctrl` must be
//!     `coherent`, every node under `Adj` must be `coherent && adjointable`, and
//!     measured overlay forms (`b3` = 0, `kick` = 4) are forbidden under `Ctrl` or `Adj`;
//!   - Connector nesting depth `<= MAX_FOLD_DEPTH` (256).
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

pub const MAX_FOLD_DEPTH: usize = 256;
pub const MAX_TOKENS: usize = 1024;
pub const MODULE_SLOTS_LEN: u32 = 7;
pub const OVERLAY_SCOPES_LEN: u32 = 9;
pub const OVERLAY_FORMS_LEN: u32 = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeFlags {
    pub coherent: bool,
    pub adjointable: bool,
}

#[derive(Clone, Copy)]
struct DecFrame {
    rem: u64,
    in_ctrl: bool,
    in_adj: bool,
}

pub open spec fn pair64_spec(lo: u32, hi: u32) -> int {
    (lo as int) + (hi as int) * 4294967296
}

pub open spec fn is_measured_overlay_form_spec(form: u32) -> bool {
    form == 0u32 || form == 4u32
}

pub open spec fn hdr_len_spec(t: Seq<u32>, i: int) -> int {
    if t[i] == 4 {
        1int
    } else if t[i] == 5 || t[i] == 7 || t[i] == 9 {
        3int
    } else if t[i] == 6 {
        4int
    } else {
        2int
    }
}

pub open spec fn arity_spec(t: Seq<u32>, i: int) -> int {
    if t[i] == 0 {
        0int
    } else if t[i] == 1 || t[i] == 2 || t[i] == 6 {
        t[i + 1] as int
    } else {
        1int
    }
}

pub open spec fn header_ok_spec(
    t: Seq<u32>,
    len: int,
    nodes: Seq<NodeFlags>,
    i: int,
    in_ctrl: bool,
    in_adj: bool,
) -> bool {
    &&& 0 <= i < len <= t.len()
    &&& t[i] <= 9
    &&& i + hdr_len_spec(t, i) <= len
    &&& (t[i] == 0 ==> (
        (t[i + 1] as int) < nodes.len()
        && (in_ctrl ==> nodes[t[i + 1] as int].coherent)
        && (in_adj ==> (nodes[t[i + 1] as int].coherent && nodes[t[i + 1] as int].adjointable))
    ))
    &&& (t[i] == 1 || t[i] == 2 || t[i] == 3 ==> t[i + 1] >= 1)
    &&& (t[i] == 5 || t[i] == 7 ==> pair64_spec(t[i + 1], t[i + 2]) >= 1)
    &&& (t[i] == 6 ==> t[i + 1] >= 2)
    &&& (t[i] == 8 ==> t[i + 1] < MODULE_SLOTS_LEN)
    &&& (t[i] == 9 ==> (
        t[i + 1] < OVERLAY_SCOPES_LEN
        && t[i + 2] < OVERLAY_FORMS_LEN
        && ((in_ctrl || in_adj) ==> !is_measured_overlay_form_spec(t[i + 2]))
    ))
}

fn is_measured_overlay_form(form: u32) -> (b: bool)
    ensures
        b == is_measured_overlay_form_spec(form),
{
    form == 0u32 || form == 4u32
}

/// Check the header at index `i` in `tokens[..len]`, returning `(hdr_len, arity, next_ctrl, next_adj)`.
pub fn check_header(
    tokens: &[u32],
    len: usize,
    nodes: &[NodeFlags],
    i: usize,
    in_ctrl: bool,
    in_adj: bool,
) -> (r: Option<(usize, u64, bool, bool)>)
    requires
        len <= tokens.len(),
        i < len,
    ensures
        match r {
            Some(x) => (
                header_ok_spec(tokens@, len as int, nodes@, i as int, in_ctrl, in_adj)
                && x.0 as int == hdr_len_spec(tokens@, i as int)
                && x.1 as int == arity_spec(tokens@, i as int)
                && x.2 == (in_ctrl || tokens@[i as int] == 3u32)
                && x.3 == (in_adj || tokens@[i as int] == 4u32)
                && x.0 >= 1usize
            ),
            None => !header_ok_spec(tokens@, len as int, nodes@, i as int, in_ctrl, in_adj),
        },
{
    let tag = tokens[i];
    if tag == 4u32 {
        return Some((1usize, 1u64, in_ctrl, true));
    }
    if tag > 9u32 {
        return None;
    }
    let avail = len - i;
    if avail < 2usize {
        return None;
    }
    let p1 = tokens[i + 1usize];
    if tag == 0u32 {
        let idx = p1 as usize;
        if idx >= nodes.len() {
            return None;
        }
        let nf = nodes[idx];
        if in_ctrl && !nf.coherent {
            return None;
        }
        if in_adj && !(nf.coherent && nf.adjointable) {
            return None;
        }
        Some((2usize, 0u64, in_ctrl, in_adj))
    } else if tag == 1u32 || tag == 2u32 {
        if p1 >= 1u32 {
            Some((2usize, p1 as u64, in_ctrl, in_adj))
        } else {
            None
        }
    } else if tag == 3u32 {
        if p1 >= 1u32 {
            Some((2usize, 1u64, true, in_adj))
        } else {
            None
        }
    } else if tag == 8u32 {
        if p1 < MODULE_SLOTS_LEN {
            Some((2usize, 1u64, in_ctrl, in_adj))
        } else {
            None
        }
    } else if tag == 5u32 || tag == 7u32 {
        if avail < 3usize {
            return None;
        }
        let hi = tokens[i + 2usize] as u64;
        proof {
            assert(hi * 4294967296u64 <= 18446744069414584320u64)
                by (nonlinear_arith)
                requires
                    hi <= 4294967295u64;
        }
        let k = (p1 as u64) + hi * 4294967296u64;
        if k >= 1u64 {
            Some((3usize, 1u64, in_ctrl, in_adj))
        } else {
            None
        }
    } else if tag == 9u32 {
        if avail < 3usize {
            return None;
        }
        let form = tokens[i + 2usize];
        if p1 >= OVERLAY_SCOPES_LEN || form >= OVERLAY_FORMS_LEN {
            return None;
        }
        if (in_ctrl || in_adj) && is_measured_overlay_form(form) {
            return None;
        }
        Some((3usize, 1u64, in_ctrl, in_adj))
    } else {
        // tag == 6: TreeNode { arity, frame_lo, frame_hi }
        if avail < 4usize || p1 < 2u32 {
            return None;
        }
        Some((4usize, p1 as u64, in_ctrl, in_adj))
    }
}

/// Verify a dynamic token slice `tokens[..len]` against `nodes` using an explicit
/// stack of depth `<= MAX_FOLD_DEPTH` (single-loop state machine with `absorbing`).
pub fn well_formed_slice(tokens: &[u32], len: usize, nodes: &[NodeFlags]) -> (ok: bool)
    ensures
        (len == 0 || len > tokens.len() || nodes.len() == 0) ==> !ok,
        ok ==> (
            1 <= len && len <= tokens.len()
            && nodes.len() >= 1
            && header_ok_spec(tokens@, len as int, nodes@, 0, false, false)
        ),
{
    if len == 0usize || len > tokens.len() || nodes.len() == 0usize {
        return false;
    }
    let first = check_header(tokens, len, nodes, 0usize, false, false);
    if first.is_none() {
        return false;
    }
    let mut stack: [DecFrame; MAX_FOLD_DEPTH] = [
        DecFrame { rem: 0u64, in_ctrl: false, in_adj: false };
        MAX_FOLD_DEPTH
    ];
    let mut d: usize = 0usize;
    let mut i: usize = 0usize;
    let mut absorbing: bool = false;
    loop
        invariant
            1 <= len <= tokens.len(),
            nodes.len() >= 1,
            i <= len,
            d <= MAX_FOLD_DEPTH,
            stack@.len() == MAX_FOLD_DEPTH,
            header_ok_spec(tokens@, len as int, nodes@, 0, false, false),
            !absorbing && d > 0usize ==> stack@[d - 1].rem >= 1u64,
        decreases
            len - i,
            d,
            if absorbing { 1int } else { 0int },
    {
        if absorbing {
            if d == 0usize {
                if i != len {
                    return false;
                }
                proof {
                    assert(i == len && d == 0usize);
                }
                return true;
            }
            let k = d - 1usize;
            if stack[k].rem == 0u64 {
                d = k;
            } else {
                absorbing = false;
            }
        } else {
            if i >= len {
                return false;
            }
            let in_ctrl = if d == 0usize { false } else { stack[d - 1usize].in_ctrl };
            let in_adj = if d == 0usize { false } else { stack[d - 1usize].in_adj };
            let hdr = match check_header(tokens, len, nodes, i, in_ctrl, in_adj) {
                Some(h) => h,
                None => return false,
            };
            let hlen = hdr.0;
            let arity = hdr.1;
            let next_ctrl = hdr.2;
            let next_adj = hdr.3;
            if d > 0usize {
                let top = d - 1usize;
                let f = stack[top];
                stack[top] = DecFrame { rem: f.rem - 1u64, in_ctrl: f.in_ctrl, in_adj: f.in_adj };
                proof {
                    assert(stack@[top as int].rem == (f.rem - 1u64));
                }
            }
            i = i + hlen;
            if arity > 0u64 {
                if d == MAX_FOLD_DEPTH {
                    return false;
                }
                stack[d] = DecFrame { rem: arity, in_ctrl: next_ctrl, in_adj: next_adj };
                d = d + 1usize;
            } else {
                absorbing = true;
            }
        }
    }
}

/// Fixed-array entry point (`tokens: &[u32; MAX_TOKENS]`, `len: usize`, `nodes: &[NodeFlags]`).
pub fn well_formed_with_nodes(
    tokens: &[u32; MAX_TOKENS],
    len: usize,
    nodes: &[NodeFlags],
) -> (ok: bool)
    ensures
        (len == 0 || len > MAX_TOKENS) ==> !ok,
        ok ==> (1 <= len && len <= MAX_TOKENS && nodes.len() >= 1 && header_ok_spec(tokens@, len as int, nodes@, 0, false, false)),
{
    if len > MAX_TOKENS {
        return false;
    }
    well_formed_slice(tokens.as_slice(), len, nodes)
}

/// Fixed-array structural recognizer (`tokens: &[u32; MAX_TOKENS]`, `len: usize`) where
/// node indices `< MAX_TOKENS` are assumed coherent and adjointable (`NodeFlags` checked
/// separately when node metadata is supplied via `well_formed_with_nodes`).
pub fn well_formed(tokens: &[u32; MAX_TOKENS], len: usize) -> (ok: bool)
    ensures
        (len == 0 || len > MAX_TOKENS) ==> !ok,
{
    if len == 0usize || len > MAX_TOKENS {
        return false;
    }
    let default_nodes: [NodeFlags; 64] = [
        NodeFlags { coherent: true, adjointable: true };
        64
    ];
    well_formed_slice(tokens.as_slice(), len, default_nodes.as_slice())
}

} // verus!

#[cfg(test)]
mod tests;
