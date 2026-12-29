use super::*;

#[test]
fn b2u_carries_only_in_kicked_scopes() {
    for bits in [0u32, 1, 2, 3, 4, 12, 16, 48, 64, 256] {
        for taps in [0u64, 1, 100, 1_017_476_460] {
            let (t_off, q_off) = b2u_kick(taps, bits, false);
            assert_eq!(t_off, 0, "unkicked scope must charge 0 kick T");
            assert_eq!(q_off, 0, "unkicked scope must hold 0 carry Q");
            assert_eq!(b2u_resident(bits, false), (0, 0));
        }
    }
    let (t_on, q_on) = b2u_kick(10, 48, true);
    assert_eq!(q_on, 45);
    assert_eq!(t_on, 10 * (4 * 45 + 1));
    assert_eq!(b2u_resident(48, true), (45, 45));
}

#[test]
fn b2u_pp_and_ptp_ancilla_free_walk_n2048_matches_live_receipt() {
    // Live PP ancilla-free walk at n=2048 (k=2 Karatsuba band, b=44 -> 41 slots, 165 T/site;
    // and full-board HRS B2u b=53 -> 50 slots, 201 T/site):
    let (t_pp, q_pp) = b2u_kick(282_475_249, 44, true);
    assert_eq!(q_pp, 41);
    assert_eq!(t_pp, 282_475_249u128 * 165u128);
    assert_eq!(b2r_site_t(44), 165);

    let (t_ptp, q_ptp) = b2u_kick(1_017_476_460, 53, true);
    assert_eq!(q_ptp, 50);
    assert_eq!(t_ptp, 1_017_476_460u128 * 201u128);
    assert_eq!(b2r_site_t(53), 201);

    assert_eq!(cma_step_ands(2, 48), 0);
    assert_eq!(cma_step_ands(10, 48), 8);
    assert_eq!(cma_step_ands(60, 48), 46);
}
