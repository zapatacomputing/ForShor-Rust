use super::*;

fn pad_tokens(slice: &[u32]) -> ([u32; MAX_TOKENS], usize) {
    let mut arr = [0u32; MAX_TOKENS];
    for (i, &v) in slice.iter().enumerate() {
        arr[i] = v;
    }
    (arr, slice.len())
}

#[test]
fn decode_refuses_ctrl_over_measured() {
    // Node 0 = b3/measured (coherent: false), Node 1 = adder (coherent: true)
    let nodes = [
        NodeFlags { coherent: false, adjointable: false },
        NodeFlags { coherent: true, adjointable: true },
    ];
    // Ctrl(1) -> Seq(2) -> [Node(0), Node(1)]
    let (toks, len) = pad_tokens(&[3, 1, 1, 2, 0, 0, 0, 1]);
    assert!(!well_formed_with_nodes(&toks, len, &nodes));

    // Plain Seq(2) -> [Node(0), Node(1)] without Ctrl is accepted!
    let (toks_ok, len_ok) = pad_tokens(&[1, 2, 0, 0, 0, 1]);
    assert!(well_formed_with_nodes(&toks_ok, len_ok, &nodes));

    // Measured overlay (form 0 = b3) under Ctrl(1) -> Overlay(scope=7, form=0) -> Node(1) is refused!
    let (toks_ov, len_ov) = pad_tokens(&[3, 1, 9, 7, 0, 0, 1]);
    assert!(!well_formed_with_nodes(&toks_ov, len_ov, &nodes));
    assert!(!well_formed(&toks_ov, len_ov));

    // Adjoint over non-adjointable node is refused!
    let nodes_noadj = [NodeFlags { coherent: true, adjointable: false }];
    let (toks_adj, len_adj) = pad_tokens(&[4, 0, 0]);
    assert!(!well_formed_with_nodes(&toks_adj, len_adj, &nodes_noadj));
}

#[test]
fn decode_refuses_arity_mismatch() {
    let nodes = [NodeFlags { coherent: true, adjointable: true }; 4];
    // TreeNode declaring arity=3 with only 2 children present -> false
    let (bad_short, len_short) = pad_tokens(&[6, 3, 0, 0, 0, 0, 0, 1]);
    assert!(!well_formed_with_nodes(&bad_short, len_short, &nodes));
    assert!(!well_formed(&bad_short, len_short));

    // TreeNode declaring arity=2 with 3 children (trailing child) -> false
    let (bad_long, len_long) = pad_tokens(&[6, 2, 0, 0, 0, 0, 0, 1, 0, 2]);
    assert!(!well_formed_with_nodes(&bad_long, len_long, &nodes));

    // TreeNode declaring arity=1 (< 2) -> false
    let (bad_arity1, len_arity1) = pad_tokens(&[6, 1, 0, 0, 0, 0]);
    assert!(!well_formed_with_nodes(&bad_arity1, len_arity1, &nodes));

    // Valid TreeNode declaring arity=3 with 3 children -> true
    let (ok_tn, len_ok) = pad_tokens(&[6, 3, 48, 0, 0, 0, 0, 1, 0, 2]);
    assert!(well_formed_with_nodes(&ok_tn, len_ok, &nodes));
    assert!(well_formed(&ok_tn, len_ok));
}

#[test]
fn valid_mixed_tree_accepted() {
    let mixed = [1, 4, 5, 3, 0, 0, 0, 3, 1, 0, 1, 6, 4, 0, 0, 0, 2, 0, 3, 0, 3, 0, 3, 4, 0, 4];
    let (toks, len) = pad_tokens(&mixed);
    assert!(well_formed(&toks, len));
}
