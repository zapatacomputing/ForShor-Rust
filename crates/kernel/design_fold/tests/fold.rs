//! Plain-Rust acceptance tests for the composition pricer, on the same source
//! Verus verifies. Fixed vectors follow the proved connector laws: Par takes
//! the pairwise max law, a tree node carries its own frame.
use design_fold::{fold, occurrences, FoldError, FoldOut, NodeCost};

fn nc(t_num: u128, toffoli: u128, peak: u64, live: u64) -> NodeCost {
    NodeCost { t_num, toffoli, peak, live }
}

fn costs() -> [NodeCost; 5] {
    [nc(6000, 100, 50, 20), nc(84, 3, 8, 4), nc(0, 40, 41, 41), nc(2, 0, 5, 5), nc(123, 5, 9, 9)]
}

fn deep_seq(depth: usize) -> Vec<u32> {
    let mut v = Vec::new();
    for _ in 0..depth {
        v.push(1);
        v.push(1);
    }
    v.push(0);
    v.push(0);
    v
}

fn tuple(o: &FoldOut) -> (u128, u128, u128, u64, u64) {
    (o.t_num, o.t_ceil, o.toffoli, o.peak, o.live)
}

const MIXED: [u32; 26] =
    [1, 4, 5, 3, 0, 0, 0, 3, 1, 0, 1, 6, 4, 0, 0, 0, 2, 0, 3, 0, 3, 0, 3, 4, 0, 4];

#[test]
fn mixed_tree_exact() {
    let o = fold(&MIXED, &costs(), 6).unwrap();
    assert_eq!(tuple(&o), (18213, 3036, 348, 50, 41));
    let mut occ = [0u128; 5];
    occurrences(&MIXED, 5, &mut occ).unwrap();
    assert_eq!(occ, [3, 1, 1, 3, 1]);
}

#[test]
fn fold_headroom_at_max_n_and_overflow_is_limit() {
    // A 32768-round repeat over a node with t_num = 2^100 fits; 2^120 does not,
    // and the kernel reports the limit instead of wrapping.
    assert!(fold(&[5, 32768, 0, 0, 0], &[nc(1u128 << 100, 1, 1, 1)], 1).is_ok());
    assert_eq!(
        fold(&[5, 32768, 0, 0, 0], &[nc(1u128 << 120, 1, 1, 1)], 1).unwrap_err(),
        FoldError::Overflow
    );
}

#[test]
fn overlay_identity_par_max_law() {
    // Overlay passes its child through; Par takes max(peak_a + live_b, peak_b + live_a).
    let o = fold(&[2, 2, 0, 0, 9, 0, 0, 0, 1], &costs(), 6).unwrap();
    assert_eq!((o.t_num, o.toffoli, o.peak, o.live), (6084, 103, 54, 24));
}

#[test]
fn par_sum_when_tight() {
    // Both children are tight windows (live == peak), so the max law is the sum.
    let o = fold(&[2, 2, 0, 2, 0, 3], &costs(), 6).unwrap();
    assert_eq!((o.peak, o.live), (46, 46));
}

#[test]
fn treenode_frame() {
    // max(own, children) + frame, on both peak and live.
    let o = fold(&[6, 4, 7, 0, 0, 2, 0, 3, 0, 3, 0, 3], &costs(), 6).unwrap();
    assert_eq!((o.peak, o.live), (48, 48));
}

#[test]
fn malformed_tokens() {
    for t in [
        &[][..],
        &[1, 2, 0, 0][..],
        &[0, 9][..],
        &[5, 0, 0, 0, 0][..],
        &[0, 0, 0, 0][..],
        &[6, 1, 0, 0, 0, 0][..],
        &[6, 3, 0, 0, 0, 0, 0, 0][..],
        &[9, 0, 0][..],
        &[2, 0][..],
    ] {
        assert_eq!(fold(t, &costs(), 1).unwrap_err(), FoldError::Malformed);
    }
    // The depth limit counts connectors: 256 nested sequences still fold.
    assert_eq!(fold(&deep_seq(257), &costs(), 1).unwrap_err(), FoldError::TooDeep);
    assert!(fold(&deep_seq(256), &costs(), 1).is_ok());
}

#[test]
fn occurrences_scale_with_enclosing_repeats() {
    // Repeat(3) over Par(n0, WindowStep(5)(n0)) counts node 0 three and fifteen times.
    let tokens = [5u32, 3, 0, 2, 2, 0, 0, 7, 5, 0, 0, 0];
    let mut occ = [0u128; 5];
    occurrences(&tokens, 5, &mut occ).unwrap();
    assert_eq!(occ, [18, 0, 0, 0, 0]);
}

#[test]
fn fold_rounds_expected_t_once_at_root() {
    // Two adaptive-b3 subtrees with t_exact = 5/2 and 7/2 (common denominator t_den = 2):
    // root T must round once as ceil((5 + 7) / 2) = 6, NOT ceil(5/2) + ceil(7/2) = 3 + 4 = 7.
    let tokens = [1u32, 2, 0, 0, 0, 1];
    let b3_costs = [nc(5, 0, 5, 5), nc(7, 0, 5, 5)];
    let o = fold(&tokens, &b3_costs, 2).unwrap();
    assert_eq!(o.t_num, 12);
    assert_eq!(o.t_ceil, 6);
}
