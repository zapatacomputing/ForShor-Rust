use forshor_legacy_compat::{
    classify_json_bytes, classify_request, find_group, sha256_hex, BehaviorVersion,
    CompatDisposition, CompatRequest, ProfileMode, RefusalCode, MENU_SELECTORS_123,
    PARITY_GROUPS_33,
};

#[test]
fn parity_groups_33_complete() {
    assert_eq!(PARITY_GROUPS_33.len(), 33);
    for id in ["STR-01", "STR-14", "MET-01", "MET-13", "STG-01", "STG-02", "CON-01", "CON-04"] {
        assert!(find_group(id).is_some(), "missing group {id}");
    }
}

#[test]
fn menu_123_and_22_unsupported_selectors_explicitly_classified() {
    assert_eq!(MENU_SELECTORS_123.len(), 123);
    let mut unsup = 0usize;
    for row in MENU_SELECTORS_123 {
        let fixed = classify_request(&CompatRequest::Selector {
            axis: row.axis.to_owned(),
            value: row.value.to_owned(),
            mode: ProfileMode::FixedLegacy,
        });
        assert!(fixed.ok, "fixed legacy must classify {}", row.id);
        let compose = classify_request(&CompatRequest::Selector {
            axis: row.axis.to_owned(),
            value: row.value.to_owned(),
            mode: ProfileMode::ParameterizedCompose,
        });
        if row.route == "unsupported" {
            unsup += 1;
            assert!(!compose.ok);
            assert_eq!(compose.disposition, CompatDisposition::ExplicitUnsupportedWithCode);
            assert_eq!(compose.refusal.unwrap().code, RefusalCode::CapabilityUnsupported);
        } else {
            assert!(compose.ok);
        }
    }
    assert_eq!(unsup, 22);
}

#[test]
fn n1_at_least_two_adverse_inputs_per_refusal_class() {
    for prof in ["splitStep4Kicks", "splitStep2FallbackStep4Kicks", "quotientExact", "quotientCatalytic"] {
        let v = classify_request(&CompatRequest::Con04Profile { profile: prof.to_owned() });
        assert!(!v.ok && v.refusal.unwrap().code == RefusalCode::CapabilityUnsupported);
    }
    for (ax, val) in [("primitive", "catalyticB2"), ("leaf", "cma"), ("cut.t1", "truncated")] {
        let v = classify_request(&CompatRequest::Selector {
            axis: ax.to_owned(), value: val.to_owned(), mode: ProfileMode::ParameterizedCompose,
        });
        assert!(!v.ok && v.refusal.unwrap().code == RefusalCode::CapabilityUnsupported);
    }
    for feat in ["shave_expanded", "shave_tree", "shave_with_explicit_default", "windowed_submission"] {
        let v = classify_request(&CompatRequest::StagedFeature {
            feature: feat.to_owned(), plain_band_shave_only: true,
        });
        assert!(!v.ok && v.refusal.unwrap().code == RefusalCode::StagedDisabled);
    }
    for bad in ["1e-61", "5e-3", "0e-3", "01e-5"] {
        let v = classify_request(&CompatRequest::Ex06Pool {
            ceilings: vec![bad.to_owned()],
            behavior_version: BehaviorVersion::Legacy102Typed,
        });
        assert!(!v.ok && v.refusal.unwrap().code == RefusalCode::Ex06Bound, "failed for {bad}");
    }
    for (idx, claimed, ver) in [
        (121, true, BehaviorVersion::E1F1UncontrolledKicks),
        (131, true, BehaviorVersion::Legacy397_102),
        (121, false, BehaviorVersion::G1L1ControlledKicks),
        (131, false, BehaviorVersion::G1L1ControlledKicks),
    ] {
        let v = classify_request(&CompatRequest::Ex07PredictionCheck {
            source_index: idx, claimed_priced: claimed, behavior_version: ver,
        });
        assert!(!v.ok && v.refusal.unwrap().code == RefusalCode::Ex07VersionMismatch);
    }
    let c1 = classify_request(&CompatRequest::Con01Driver {
        route: "band".to_owned(), has_driver: true, overflow: "grow".to_owned(), parent_route_matched: true,
    });
    assert!(!c1.ok && c1.refusal.unwrap().code == RefusalCode::ConConflict);
    let c2 = classify_request(&CompatRequest::Con02Rule125 {
        scaled_route: "B-Y".to_owned(), comparator_backend: Some("catalytic".to_owned()),
        comparator_approx: true, has_comparator_method: false, approx_on_cut_family: false,
    });
    assert!(!c2.ok && c2.refusal.unwrap().code == RefusalCode::ConConflict);
    let c3 = classify_request(&CompatRequest::Con03Composed {
        readout: "semiclassical".to_owned(), hybrid: false, has_b2: true, has_rotations_leaf: false,
        has_cma: false, has_catalytic_step: true, has_step4_cat: false,
        method_on_driver_family: false, has_any_method: false, coherent_non_exp_design: false,
    });
    assert!(!c3.ok && c3.refusal.unwrap().code == RefusalCode::ConConflict);
    assert_eq!(classify_json_bytes(b"").refusal.unwrap().code, RefusalCode::Malformed);
    assert_eq!(classify_json_bytes(b"{not-json").refusal.unwrap().code, RefusalCode::Malformed);
    let bad_fmt = classify_request(&CompatRequest::Ex06Pool {
        ceilings: vec!["1.5e-6".to_owned()], behavior_version: BehaviorVersion::Legacy102Typed,
    });
    assert_eq!(bad_fmt.refusal.unwrap().code, RefusalCode::Malformed);
    let u1 = classify_request(&CompatRequest::Selector {
        axis: "primitive".to_owned(), value: "adaptiveB3".to_owned(), mode: ProfileMode::FixedLegacy,
    });
    assert_eq!(u1.refusal.unwrap().code, RefusalCode::UnknownSelector);
    let u2 = classify_request(&CompatRequest::Con04Profile { profile: "inventedProfile".to_owned() });
    assert_eq!(u2.refusal.unwrap().code, RefusalCode::UnknownSelector);
}

#[test]
fn ex06_and_ex07_versioned_positive_controls() {
    let ok60 = classify_request(&CompatRequest::Ex06Pool {
        ceilings: vec!["1e-60".to_owned(), "49e-4".to_owned()],
        behavior_version: BehaviorVersion::Legacy102Typed,
    });
    assert!(ok60.ok);
    let perm61 = classify_request(&CompatRequest::Ex06Pool {
        ceilings: vec!["1e-61".to_owned()],
        behavior_version: BehaviorVersion::Legacy397PythonPoolPermissive,
    });
    assert!(perm61.ok);
    let g1_121 = classify_request(&CompatRequest::Ex07Kick {
        step: 1, max_gradient_bits: 32, readout: "coherent".to_owned(),
        behavior_version: BehaviorVersion::G1L1ControlledKicks,
    });
    assert!(g1_121.ok && g1_121.detail.contains("G1:controlled_kick"));
    let e1_121 = classify_request(&CompatRequest::Ex07Kick {
        step: 1, max_gradient_bits: 32, readout: "coherent".to_owned(),
        behavior_version: BehaviorVersion::E1F1UncontrolledKicks,
    });
    assert!(!e1_121.ok && e1_121.refusal.unwrap().reason == "selective_kick_conflict");
    for idx in [121u16, 131u16] {
        assert!(classify_request(&CompatRequest::Ex07PredictionCheck {
            source_index: idx, claimed_priced: false, behavior_version: BehaviorVersion::E1F1UncontrolledKicks,
        }).ok);
        assert!(classify_request(&CompatRequest::Ex07PredictionCheck {
            source_index: idx, claimed_priced: true, behavior_version: BehaviorVersion::G1L1ControlledKicks,
        }).ok);
    }
}

#[test]
fn con01_con02_con03_positive_and_no_driver_controls() {
    assert!(classify_request(&CompatRequest::Con01Driver {
        route: "band".to_owned(), has_driver: false, overflow: "grow".to_owned(), parent_route_matched: false,
    }).ok);
    assert!(classify_request(&CompatRequest::Con01Driver {
        route: "tree_bands".to_owned(), has_driver: true, overflow: "grow".to_owned(), parent_route_matched: true,
    }).ok);
    let b_only = classify_request(&CompatRequest::Con02Rule125 {
        scaled_route: "B-Y".to_owned(), comparator_backend: None,
        comparator_approx: false, has_comparator_method: false, approx_on_cut_family: false,
    });
    assert!(b_only.ok && b_only.detail == "scaledMemberOnly");
    let c3_pos = classify_request(&CompatRequest::Con03Composed {
        readout: "semiclassical".to_owned(), hybrid: false, has_b2: true, has_rotations_leaf: false,
        has_cma: false, has_catalytic_step: false, has_step4_cat: false,
        method_on_driver_family: false, has_any_method: false, coherent_non_exp_design: false,
    });
    assert!(c3_pos.ok);
    assert!(classify_request(&CompatRequest::StagedFeature {
        feature: "shave_plain_band".to_owned(), plain_band_shave_only: true,
    }).ok);
    let raw = br#"  {"kind":"selector","axis":"primitive","value":"catalyticB2","mode":"fixed_legacy"}  "#;
    let v = classify_json_bytes(raw);
    assert!(v.ok && v.request_sha256 == sha256_hex(raw));
}
