use forshor_schema::geometry::{OrderFindingGeometry, MAX_ROOT_WIDTH};

#[test]
fn canonical_2048_matches_live_board() {
    let g = OrderFindingGeometry::for_n(2048).unwrap();
    assert_eq!(
        (g.x_w, g.feedback_rotations, g.data_carry_w, g.work_w, g.scratch_w),
        (4095, 4094, 2049, 2347, 4398)
    );
    assert_eq!(
        (g.base_registers_coherent, g.base_registers_measured),
        (12890, 8796)
    );
    assert_eq!(
        g.widths_json(),
        serde_json::json!({"xW":4095,"yW":2048,"workW":2347,"scratchW":4398})
    );
    assert_eq!(
        (g.step1_dims, g.step2_dims, g.step4_dims, g.step5_dims),
        ((2049, 2348), (2348, 2050), (2348, 4399), (2050, 2348))
    );
    assert_eq!((g.max_turn_bits, g.max_shift_bits), (2348 + 4399 + 512 + 1, 4096));
}

#[test]
fn geometry_bounds_inclusive() {
    assert!(OrderFindingGeometry::for_n(128).is_ok());
    assert!(OrderFindingGeometry::for_n(16384).is_ok());
    assert_eq!(OrderFindingGeometry::for_n(127).unwrap_err().code(), "width_out_of_range");
    assert_eq!(OrderFindingGeometry::for_n(16385).unwrap_err().code(), "width_out_of_range");
    assert_eq!(OrderFindingGeometry::for_n(0).unwrap_err().code(), "width_out_of_range");
    assert_eq!(OrderFindingGeometry::for_n(u32::MAX).unwrap_err().code(), "width_out_of_range");
}

#[test]
fn max_n_fits_root_width() {
    let g = OrderFindingGeometry::for_n(16384).unwrap();
    assert_eq!((g.work_w, g.scratch_w, g.step4_dims.1), (16683, 33070, 33071));
    assert!(g.step4_dims.1 <= MAX_ROOT_WIDTH);
}

#[test]
fn monotone_over_all_supported_n() {
    let mut prev = OrderFindingGeometry::for_n(128).unwrap();
    for n in 129..=16384u32 {
        let g = OrderFindingGeometry::for_n(n).unwrap();
        assert!(g.work_w > prev.work_w, "work_w at {n}");
        assert!(g.scratch_w > prev.scratch_w, "scratch_w at {n}");
        assert!(g.base_registers_coherent > prev.base_registers_coherent, "coherent at {n}");
        assert!(g.base_registers_measured > prev.base_registers_measured, "measured at {n}");
        prev = g;
    }
}

#[test]
fn for_n_with_rejects_bad_extras() {
    assert_eq!(OrderFindingGeometry::for_n_with(2048, 0, 4096).unwrap_err().code(), "work_extra_out_of_range");
    assert_eq!(OrderFindingGeometry::for_n_with(2048, 299, 1).unwrap_err().code(), "exponent_bits_out_of_range");
    assert_eq!(OrderFindingGeometry::for_n_with(2048, 299, 32_769).unwrap_err().code(), "exponent_bits_out_of_range");
}
