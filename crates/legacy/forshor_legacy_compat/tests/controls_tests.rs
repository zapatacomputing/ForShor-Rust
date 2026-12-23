use forshor_legacy_compat::{
    classify_json_bytes, classify_request, sha256_hex, BehaviorVersion, CompatRequest, ProfileMode,
    RefusalCode,
};

#[test]
fn n2_capability_negative_stg02_windowed_submission() {
    let v = classify_request(&CompatRequest::StagedFeature {
        feature: "windowed_submission".to_owned(),
        plain_band_shave_only: true,
    });
    assert!(!v.ok);
    let r = v.refusal.unwrap();
    assert_eq!(r.code, RefusalCode::StagedDisabled);
    assert_eq!(r.reason, "R:window-staged-held");
}

#[test]
fn n2_capability_negative_con04_all_7_typed_only_profiles() {
    for prof in [
        "splitStep4Kicks",
        "splitStep2FallbackStep4Kicks",
        "quotientExact",
        "quotientCatalytic",
        "quotientBandedDataCatalyticWork",
        "quotientFallbackDataCatalyticWork",
        "quotientStep2Fallback",
    ] {
        let v = classify_request(&CompatRequest::Con04Profile { profile: prof.to_owned() });
        assert!(!v.ok, "CON-04 profile {prof} must be refused");
        assert_eq!(v.refusal.unwrap().code, RefusalCode::CapabilityUnsupported);
    }
}

#[test]
fn n3_ex07_prediction_swap_rejected_both_indices() {
    for (idx, claimed, ver) in [
        (121, true, BehaviorVersion::E1F1UncontrolledKicks),
        (131, true, BehaviorVersion::Legacy397_102),
        (121, false, BehaviorVersion::G1L1ControlledKicks),
    ] {
        let v = classify_request(&CompatRequest::Ex07PredictionCheck {
            source_index: idx, claimed_priced: claimed, behavior_version: ver,
        });
        assert!(!v.ok && v.refusal.unwrap().code == RefusalCode::Ex07VersionMismatch);
    }
}

#[test]
fn ex06_exact_multi_term_pool_boundary_zero_float() {
    let ok = classify_request(&CompatRequest::Ex06Pool {
        ceilings: vec!["25e-4".to_owned(), "24e-4".to_owned(), "99e-6".to_owned()],
        behavior_version: BehaviorVersion::Legacy102Typed,
    });
    assert!(ok.ok);
    let exact_pool = classify_request(&CompatRequest::Ex06Pool {
        ceilings: vec!["25e-4".to_owned(), "25e-4".to_owned()],
        behavior_version: BehaviorVersion::Legacy102Typed,
    });
    assert!(!exact_pool.ok && exact_pool.refusal.unwrap().reason == "budget_exhausted");
}

#[test]
fn ops01_con01_route_overflow_validated_before_no_driver() {
    let staged = classify_request(&CompatRequest::Con01Driver {
        route: "tree_bands".to_owned(), has_driver: false,
        overflow: "shave".to_owned(), parent_route_matched: false,
    });
    let sr = staged.refusal.unwrap();
    assert!(!staged.ok && sr.code == RefusalCode::StagedDisabled && sr.reason == "R:shave-pending");

    let bogus = classify_request(&CompatRequest::Con01Driver {
        route: "bogus".to_owned(), has_driver: false,
        overflow: "bogus".to_owned(), parent_route_matched: false,
    });
    assert!(!bogus.ok && bogus.refusal.unwrap().code == RefusalCode::Malformed);

    let mismatched = classify_request(&CompatRequest::Con01Driver {
        route: "tree_bands".to_owned(), has_driver: true,
        overflow: "grow".to_owned(), parent_route_matched: false,
    });
    assert!(!mismatched.ok && mismatched.refusal.unwrap().reason == "R:pp-input-policy");

    let shave_drv = classify_request(&CompatRequest::Con01Driver {
        route: "band".to_owned(), has_driver: true,
        overflow: "shave".to_owned(), parent_route_matched: true,
    });
    assert!(!shave_drv.ok && shave_drv.refusal.unwrap().code == RefusalCode::StagedDisabled);
}

#[test]
fn con02_rule125_all_conflict_branches() {
    let fallback_cat = classify_request(&CompatRequest::Con02Rule125 {
        scaled_route: "B-ext".to_owned(), comparator_backend: Some("ross_selinger".to_owned()),
        comparator_approx: false, has_comparator_method: true, approx_on_cut_family: false,
    });
    assert!(!fallback_cat.ok && fallback_cat.refusal.unwrap().reason == "R:fallback-catalytic");

    let stacked = classify_request(&CompatRequest::Con02Rule125 {
        scaled_route: "A".to_owned(), comparator_backend: Some("catalytic".to_owned()),
        comparator_approx: false, has_comparator_method: false, approx_on_cut_family: true,
    });
    assert!(!stacked.ok && stacked.refusal.unwrap().reason == "R:cmp-approx-stacked");

    let route_a_ok = classify_request(&CompatRequest::Con02Rule125 {
        scaled_route: "A".to_owned(), comparator_backend: Some("catalytic".to_owned()),
        comparator_approx: true, has_comparator_method: false, approx_on_cut_family: false,
    });
    assert!(route_a_ok.ok);
}

#[test]
fn ops02_v06_con03_hybrid_catalytic_coherent_and_staged_shave_plain_band() {
    // OPS-02: coherent readout + catalytic step MUST refuse R:semiclassical even under hybrid=true
    let hybrid_coh_cat = classify_request(&CompatRequest::Con03Composed {
        readout: "coherent".to_owned(), hybrid: true, has_b2: false, has_rotations_leaf: false,
        has_cma: false, has_catalytic_step: true, has_step4_cat: false,
        method_on_driver_family: false, has_any_method: false, coherent_non_exp_design: false,
    });
    let hr = hybrid_coh_cat.refusal.unwrap();
    assert!(!hybrid_coh_cat.ok && hr.code == RefusalCode::ConConflict && hr.reason == "R:semiclassical");

    let nonhybrid_coh_cat = classify_request(&CompatRequest::Con03Composed {
        readout: "coherent".to_owned(), hybrid: false, has_b2: false, has_rotations_leaf: false,
        has_cma: false, has_catalytic_step: true, has_step4_cat: false,
        method_on_driver_family: false, has_any_method: false, coherent_non_exp_design: false,
    });
    assert!(!nonhybrid_coh_cat.ok && nonhybrid_coh_cat.refusal.unwrap().reason == "R:semiclassical");

    let hybrid_step4_cat = classify_request(&CompatRequest::Con03Composed {
        readout: "semiclassical".to_owned(), hybrid: true, has_b2: false, has_rotations_leaf: false,
        has_cma: false, has_catalytic_step: true, has_step4_cat: true,
        method_on_driver_family: false, has_any_method: false, coherent_non_exp_design: false,
    });
    assert!(!hybrid_step4_cat.ok && hybrid_step4_cat.refusal.unwrap().reason == "R:cmp-step4-method");

    let hybrid_cma_ok = classify_request(&CompatRequest::Con03Composed {
        readout: "semiclassical".to_owned(), hybrid: true, has_b2: false, has_rotations_leaf: false,
        has_cma: true, has_catalytic_step: false, has_step4_cat: false,
        method_on_driver_family: false, has_any_method: false, coherent_non_exp_design: false,
    });
    assert!(hybrid_cma_ok.ok);

    // OPS-02 / V-06: ("shave_plain_band", false) -> explicit E:legacy-staged-disabled (NEVER unknown selector)
    let spb_false = classify_request(&CompatRequest::StagedFeature {
        feature: "shave_plain_band".to_owned(), plain_band_shave_only: false,
    });
    let spbr = spb_false.refusal.unwrap();
    assert!(!spb_false.ok && spbr.code == RefusalCode::StagedDisabled && spbr.reason == "R:shave-pending");
}

#[test]
fn v03_strict_json_fail_closed_and_raw_request_sha256() {
    let valid = br#"{"kind":"selector","axis":"primitive","value":"catalyticB2","mode":"fixed_legacy"}"#;
    let v = classify_json_bytes(valid);
    assert!(v.ok && v.request_sha256 == sha256_hex(valid));

    let compose = br#"{"kind":"selector","axis":"primitive","value":"catalyticB2","mode":"parameterized_compose"}"#;
    let vc = classify_json_bytes(compose);
    assert!(!vc.ok && vc.refusal.unwrap().code == RefusalCode::CapabilityUnsupported);
    assert_eq!(vc.request_sha256, sha256_hex(compose));

    let adverse: [&[u8]; 7] = [
        br#"{"kind":"selector","axis":"primitive","value":"catalyticB2","mode":"fixed_legacy","BOGUS":999}"#,
        br#"{"kind":"selector","axis":"primitive","axis":"primitive","value":"catalyticB2","mode":"fixed_legacy"}"#,
        br#"{"kind":"selector","\u0061xis":"primitive","axis":"primitive","value":"catalyticB2","mode":"fixed_legacy"}"#,
        br#"{"kind":"selector","axis":"primitive","value":"catalyticB2","mode":"fixed_legacy","$serde_json::private::Number":"1"}"#,
        br#"{"kind":"selector","axis":"primitive","value":"catalyticB2","mode":"fixed_legacy","\u0024serde_json::private::Number":"1"}"#,
        br#"{"kind":"selector","axis":"primitive","value":"catalyticB2","mode":"fixed_legacy"} trailing"#,
        br#"{"kind":"ex07_kick","step":1.0,"max_gradient_bits":32,"readout":"coherent","behavior_version":"g1-l1-controlled-kicks"}"#,
    ];
    for raw in adverse {
        let vr = classify_json_bytes(raw);
        assert!(!vr.ok, "adverse input unexpectedly accepted: {}", String::from_utf8_lossy(raw));
        assert_eq!(vr.refusal.unwrap().code, RefusalCode::Malformed);
        assert_eq!(vr.request_sha256, sha256_hex(raw));
    }
    let huge = vec![b' '; 70_000];
    let vh = classify_json_bytes(&huge);
    assert!(!vh.ok && vh.refusal.unwrap().code == RefusalCode::Malformed && vh.request_sha256 == sha256_hex(&huge));
    let unk = classify_request(&CompatRequest::Selector {
        axis: "nonexistent".to_owned(), value: "x".to_owned(), mode: ProfileMode::FixedLegacy,
    });
    assert!(!unk.ok && unk.refusal.unwrap().code == RefusalCode::UnknownSelector);
}
