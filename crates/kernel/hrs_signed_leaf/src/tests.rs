use super::*;

#[test]
fn hrs_leaf_matches_live_top13() {
    // Live top-13 HRS rows use Toom-Cook / Karatsuba leaf widths (e.g. w = 13, 14, 15, 29, 30,
    // 58, 59, 64, 65, 74, 128, 147, 2048); verify exact T, Q, and shell savings across all 13:
    let top13_widths: [u32; 13] = [13, 14, 15, 29, 30, 58, 59, 64, 65, 74, 128, 147, 2048];
    for w in top13_widths {
        let (t, q) = hrs_signed_leaf(w);
        let (rt, rq, sav) = hrs_signed_leaf_rect(w, w);
        assert_eq!(t, 16 * (w as u128) * (w as u128));
        assert_eq!(q, 4 * (w as u64) + 1);
        assert_eq!(rt as u128, t);
        assert_eq!(rq, q);
        assert_eq!(sav, 24 * (w as u64) - 16);
    }

    // CMA rows & leaf qubits parity
    assert_eq!(cma_rows(16, 4), (4 / 2 + 1) * 14 + 7 * 6);
    assert_eq!(cma_leaf_qubits(14, 14, 16, false), 28 + 29);
    assert_eq!(cma_leaf_qubits(14, 14, 16, true), 28 + 42);
}

#[test]
fn hrs_leaf_q_at_least_lean_zero_ancilla() {
    for w in 1u32..=2048 {
        let (_t, q) = hrs_signed_leaf(w);
        let lean_zero_ancilla_q = 2 * (w as u64) + 1;
        let workspace = 2 * (w as u64);
        assert_eq!(q, lean_zero_ancilla_q + workspace);
        assert!(q >= lean_zero_ancilla_q);
    }
    assert_eq!(hrs_signed_leaf(0), (0, 0));
    assert_eq!(hrs_signed_leaf_rect(0, 10), (0, 0, 0));
}
