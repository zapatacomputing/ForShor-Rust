use super::*;

fn disjoint_blocks_matrix(m: usize, d: usize) -> Vec<u8> {
    // Each variable v in 0..m has its own disjoint set of d check rows -> |N(S)| = d * |S|.
    let n_checks = m * d;
    let mut flat = vec![0u8; n_checks * m];
    for v in 0..m {
        for r in 0..d {
            let c = v * d + r;
            flat[c * m + v] = 1;
        }
    }
    flat
}

#[test]
fn valid_expander_accepted() {
    let m = 8usize;
    let d = 3usize;
    let flat = disjoint_blocks_matrix(m, d);
    let (code, steps) = verify_expander_with_steps(&flat, m, m * d, 3, d as u64, 1, 6, MAX_ENUM_STEPS);
    assert_eq!(code, EXPANDER_CHECK_OK);
    // C(8,1) + C(8,2) + C(8,3) = 8 + 28 + 56 = 92 subsets
    assert_eq!(steps, 92);
    assert_eq!(verify_expander(&flat, m, m * d, 3, d as u64, 1, 6), EXPANDER_CHECK_OK);
}

#[test]
fn non_expanding_subset_refused() {
    // 4 variables all connected to the SAME 3 checks -> |N({0,1})| = 3 < (1 - 1/6)*3*2 = 5
    let m = 4usize;
    let n_checks = 3usize;
    let flat = vec![1u8; n_checks * m];
    assert_eq!(verify_expander(&flat, m, n_checks, 2, 3, 1, 6), EXPANDER_CHECK_INVALID);
}

#[test]
fn step_limit_exceeded_refuses_as_limit() {
    let m = 8usize;
    let d = 3usize;
    let flat = disjoint_blocks_matrix(m, d);
    let (code, _) = verify_expander_with_steps(&flat, m, m * d, 3, d as u64, 1, 6, 10);
    assert_eq!(code, EXPANDER_CHECK_LIMIT);
}
