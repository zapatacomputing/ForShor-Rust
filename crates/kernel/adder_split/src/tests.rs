use super::*;

#[test]
fn adder_split_monotone_in_width() {
    for p in [Pool::HalfDelta, Pool::Delta] {
        for sliced in [false, true] {
            for w in [128u32, 2048u32, 16384u32] {
                let (t0, q0) = adder_split(w, sliced, p);
                let (t1, q1) = adder_split(w + 1, sliced, p);
                assert!(t0 < t1, "T must be strictly increasing at w={w}");
                assert!(q0 <= q1, "Q must be non-decreasing at w={w}");
                assert_eq!(t0, 8 * (w as u128) - 12);
                assert_eq!(t1, 8 * ((w + 1) as u128) - 12);
                assert_eq!(q0, 1);
                assert_eq!(q1, 1);
            }
        }
    }
    assert_eq!(adder_split(0, false, Pool::HalfDelta), (0, 0));
    assert_eq!(adder_split(1, true, Pool::Delta), (0, 0));
    assert_eq!(adder_split(2, false, Pool::HalfDelta), (4, 1));
}

#[test]
fn adder_split_additive() {
    for (a, b) in [(128u32, 256u32), (2048u32, 4398u32), (16384u32, 16384u32), (1u32, 2048u32)] {
        for p in [Pool::HalfDelta, Pool::Delta] {
            let (ta, qa) = adder_split(a, false, p);
            let (tb, qb) = adder_split(b, false, p);
            let (t_pair, q_pair) = adder_split_pair(a, b, false, p);
            assert_eq!(t_pair, ta + tb);
            assert_eq!(q_pair, qa.max(qb));
        }
    }
}

#[test]
fn adder_split_live_rows_unchanged() {
    // Reference template adders at n=2048: one 2049-bit add + four 4398-bit adds
    let (u_data_c, a_data_c) = adder_circuit(2049, false);
    let (u_scr_c, a_scr_c) = adder_circuit(4398, false);
    assert_eq!((u_data_c, a_data_c), (4095, 1));
    assert_eq!((u_scr_c, a_scr_c), (8793, 1));

    let (u_data_g, a_data_g) = adder_circuit(2049, true);
    let (u_scr_g, a_scr_g) = adder_circuit(4398, true);
    assert_eq!((u_data_g, a_data_g), (2048, 2048));
    assert_eq!((u_scr_g, a_scr_g), (4397, 4397));

    // Sliced tariff and saving match native_sliced::tariff
    assert_eq!(sliced_tariff(0, false, false), (0, 0, 0));
    assert_eq!(sliced_tariff(1, true, true), (0, 1, 1));
    assert_eq!(sliced_tariff(64, false, false), (4 * 125, 7 * 64 - 10, 12 * 64 - 15));
    assert_eq!(sliced_tariff(64, true, true), (4 * 63, 10 * 64 - 10, 12 * 64 - 15));
    let sav = sliced_saving(64, 8, false, false);
    let old = sliced_tariff(64, false, false);
    let new = sliced_tariff(56, false, false);
    assert_eq!(sav, (old.0 - new.0, old.1 - new.1, old.2 - new.2));
}
