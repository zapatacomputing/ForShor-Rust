//! Node-level tests for the windowed kernel: run admissibility and the
//! lookup + erase closed form.

use forshor_kernel_windowed::{
    lookup_erase_t, runs_ok, runs_verdict, RUNS_OK, RUNS_WIDTH_OUT_OF_RANGE,
    RUNS_COUNT_UNCERTIFIED, RUNS_SUM_MISMATCH,
};

const EXP_2048: u32 = 4096;
const MAXW_2048: u32 = 158;

#[test]
fn runs_ok_native() {
    assert!(runs_ok(&[(14, 27), (143, 26)], EXP_2048, MAXW_2048));
}

#[test]
fn runs_ok_edges() {
    // width 9 at the lower Lean edge: 9 + 151*27 + 10 = 4096, 153 windows.
    assert!(runs_ok(&[(1, 9), (151, 27), (1, 10)], EXP_2048, MAXW_2048));
    // width 27 at the upper Lean edge: 151*27 + 19 = 4096, 152 windows.
    assert!(runs_ok(&[(151, 27), (1, 19)], EXP_2048, MAXW_2048));
    // width 8 and width 28 are refused even though the sum and count fit.
    assert!(!runs_ok(&[(1, 8), (151, 27), (1, 11)], EXP_2048, MAXW_2048));
    assert!(!runs_ok(&[(1, 28), (150, 27), (1, 18)], EXP_2048, MAXW_2048));
    // 158 windows accepted: 12*25 + 146*26 = 4096.
    assert!(runs_ok(&[(12, 25), (146, 26)], EXP_2048, MAXW_2048));
    // 159 windows refused: 38*25 + 121*26 = 4096.
    assert!(!runs_ok(&[(38, 25), (121, 26)], EXP_2048, MAXW_2048));
    // ... and accepted when the caller's certificate covers 159 (no hard-coded bound).
    assert!(runs_ok(&[(38, 25), (121, 26)], EXP_2048, 159));
    // sum != 4096 refused.
    assert!(!runs_ok(&[(14, 27), (142, 26)], EXP_2048, MAXW_2048));
    assert!(!runs_ok(&[(14, 27), (144, 26)], EXP_2048, MAXW_2048));
    // empty schedule refused.
    assert!(!runs_ok(&[], EXP_2048, MAXW_2048));
}

#[test]
fn runs_verdict_codes() {
    assert_eq!(runs_verdict(&[(14, 27), (143, 26)], EXP_2048, MAXW_2048), RUNS_OK);
    assert_eq!(runs_verdict(&[(1, 28), (150, 27), (1, 18)], EXP_2048, MAXW_2048), RUNS_WIDTH_OUT_OF_RANGE);
    assert_eq!(runs_verdict(&[(38, 25), (121, 26)], EXP_2048, MAXW_2048), RUNS_COUNT_UNCERTIFIED);
    assert_eq!(runs_verdict(&[(256, 16)], EXP_2048, MAXW_2048), RUNS_COUNT_UNCERTIFIED);
    assert_eq!(runs_verdict(&[(14, 27), (142, 26)], EXP_2048, MAXW_2048), RUNS_SUM_MISMATCH);
    // width beats sum: a bad width is reported even when the sum is also wrong.
    assert_eq!(runs_verdict(&[(1, 8)], EXP_2048, MAXW_2048), RUNS_WIDTH_OUT_OF_RANGE);
}

#[test]
fn runs_ok_never_overflows() {
    assert!(!runs_ok(&[(u32::MAX, 27), (u32::MAX, 27)], u32::MAX, u32::MAX));
    assert_eq!(runs_verdict(&[(u32::MAX, 9); 4], EXP_2048, MAXW_2048), RUNS_SUM_MISMATCH);
}

#[test]
fn lookup_erase_values() {
    // Lean `TCount.lookupT 2048 7 c + TCount.eraseT c`.
    assert_eq!(lookup_erase_t(9, 7, 2048), Some(2_080_952));
    assert_eq!(lookup_erase_t(26, 7, 2048), Some(4_243_432));
    assert_eq!(lookup_erase_t(27, 7, 2048), Some(6_373_352));
    // Lean truncated subtraction: c < k gives 2^0 - 2 = 0.
    assert_eq!(lookup_erase_t(5, 7, 10), Some(10_192));
}

#[test]
fn lookup_erase_monotone() {
    for c in 9u8..27 {
        let lo = lookup_erase_t(c, 7, 2048).expect("fits");
        let hi = lookup_erase_t(c + 1, 7, 2048).expect("fits");
        assert!(hi > lo, "c={c}");
    }
}

#[test]
fn lookup_erase_task6_c_part() {
    // The c-dependent part of the one-window closed form; the rest is 4*2*2048*127.
    for c in 9u8..=27 {
        let c32 = c as u32;
        let part = 4 * ((1u128 << (c32 - 7)) - 2)
            + 4 * ((1u128 << (c32 / 2)) + (1u128 << ((c32 + 1) / 2)) - 4);
        assert_eq!(lookup_erase_t(c, 7, 2048), Some(part + 2_080_768), "c={c}");
    }
}

#[test]
fn overflow_is_none() {
    assert_eq!(lookup_erase_t(255, 7, 2048), None);
    assert_eq!(lookup_erase_t(27, 255, u32::MAX), None);
    // No overflow when the 2^k factor is multiplied by zero data bits
    // (c < k, so the lookup term is 4*(2^0 - 2) = 0 under truncation).
    assert_eq!(lookup_erase_t(9, 255, 0), Some(4 * (16 + 32 - 4)));
}
