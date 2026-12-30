//! Unit and integration tests for `native_synthesis::select_atlas` (`AtlasRequest::{Auto, Fixed}`).

use b3_atlas::AtlasId;
use forshor_schema::budget::BudgetRule;
use native_synthesis::{
    atlas_id_str, b3_phase_t, derive, parameter_ranges, select_atlas, AtlasRequest,
};
use num_bigint::BigUint;
use serde_json::{json, Value};

#[test]
fn auto_picks_first_fit() {
    let rule = BudgetRule::V111BLite;
    let pool = rule.pool();

    // S = 506,756,250 (step1) -> standalone
    let a_step1 = select_atlas(506_756_250, &pool, &rule, AtlasRequest::Auto).unwrap();
    assert_eq!(a_step1.id, AtlasId::Standalone);
    assert_eq!(b3_phase_t(506_756_250, a_step1).unwrap(), 577_707_192_563);

    // S = 1,017,476,460 (data, design A) -> standalone
    let a_data = select_atlas(1_017_476_460, &pool, &rule, AtlasRequest::Auto).unwrap();
    assert_eq!(a_data.id, AtlasId::Standalone);
    assert_eq!(b3_phase_t(1_017_476_460, a_data).unwrap(), 1_159_933_339_165);

    // S = 2,164,305,780 (data + work) -> standalone (<= 2,249,999,999)
    let a_dw = select_atlas(2_164_305_780, &pool, &rule, AtlasRequest::Auto).unwrap();
    assert_eq!(a_dw.id, AtlasId::Standalone);
    assert_eq!(b3_phase_t(2_164_305_780, a_dw).unwrap(), 2_467_330_232_258);

    // S = 3,547,293,750 (all four steps) -> 2^-40 (standalone caps at 2,249,999,999; 2^-40 caps at 10,995,116,277)
    let a_steps = select_atlas(3_547_293_750, &pool, &rule, AtlasRequest::Auto).unwrap();
    assert_eq!(a_steps.id, AtlasId::Pow2Neg40);
    assert_eq!(b3_phase_t(3_547_293_750, a_steps).unwrap(), 4_260_335_266_688);

    // S = 12,158,719,300 (whole grow run) -> 2^-41 (2^-40 caps at 10,995,116,277; 2^-41 caps at 21,990,232,555)
    let a_whole = select_atlas(12_158_719_300, &pool, &rule, AtlasRequest::Auto).unwrap();
    assert_eq!(a_whole.id, AtlasId::Pow2Neg41);
    assert_eq!(b3_phase_t(12_158_719_300, a_whole).unwrap(), 16_827_789_098_393);

    // S = 177,466,931,907 (whole shave run) -> 2^-45 (2^-45 caps at 351,843,720,888)
    let a_shave = select_atlas(177_466_931_907, &pool, &rule, AtlasRequest::Auto).unwrap();
    assert_eq!(a_shave.id, AtlasId::Pow2Neg45);
    assert_eq!(b3_phase_t(177_466_931_907, a_shave).unwrap(), 266_379_639_461_727);
}

#[test]
fn explicit_atlas_never_upgraded() {
    let rule = BudgetRule::V111BLite;
    let pool = rule.pool();

    // Whole grow run (12,158,719,300 sites) with fixed 2^-40 -> refused, even though 2^-41 fits.
    let err = match select_atlas(
        12_158_719_300,
        &pool,
        &rule,
        AtlasRequest::Fixed(AtlasId::Pow2Neg40),
    ) {
        Err(e) => e,
        Ok(a) => panic!("expected Err, got {:?}", a.id),
    };
    assert_eq!(err.sites, 12_158_719_300);
    assert_eq!(err.atlas.id, AtlasId::Pow2Neg40);
    assert_eq!(err.fits_with_atlas, Some("2^-41"));

    // Whole grow run with fixed 2^-45 -> uses 2^-45 (does not downgrade to 2^-41).
    let a_45 = select_atlas(
        12_158_719_300,
        &pool,
        &rule,
        AtlasRequest::Fixed(AtlasId::Pow2Neg45),
    )
    .unwrap();
    assert_eq!(a_45.id, AtlasId::Pow2Neg45);
    assert_eq!(b3_phase_t(12_158_719_300, a_45).unwrap(), 18_250_359_256_493);

    // Whole shave run (177,466,931,907 sites) with fixed 2^-41 -> refused, fits_with_atlas = Some("2^-45").
    let err_shave = match select_atlas(
        177_466_931_907,
        &pool,
        &rule,
        AtlasRequest::Fixed(AtlasId::Pow2Neg41),
    ) {
        Err(e) => e,
        Ok(a) => panic!("expected Err, got {:?}", a.id),
    };
    assert_eq!(err_shave.sites, 177_466_931_907);
    assert_eq!(err_shave.fits_with_atlas, Some("2^-45"));
}

#[test]
fn pp_b3_row_keeps_standalone_atlas() {
    // The PP b3 row (S = 63,750 on af_n2048.json) keeps `atlas.id == "standalone"`,
    // and parameter_ranges() exposes the 5 atlas options.
    let ranges = parameter_ranges();
    assert_eq!(
        ranges["adaptive_b3"]["atlas"],
        json!(["auto", "standalone", "2^-40", "2^-41", "2^-45"])
    );

    let rule = BudgetRule::V111BLite;
    let pool = rule.pool();
    let pp_atlas = select_atlas(63_750, &pool, &rule, AtlasRequest::Auto).unwrap();
    assert_eq!(atlas_id_str(pp_atlas.id), "standalone");

    let req = json!({
        "mode": "PhaseProduct",
        "bands": [{
            "threshold": 14,
            "k": 2,
            "points": [[false, 0], [false, -1], [false, 1]],
            "ops": [
                [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                [3, 0, 1, 1, 0]
            ]
        }],
        "exact_widths": true,
        "overflow": "grow",
        "sliced_add": false,
        "scratch_negation": false
    });
    let product = json!({
        "ok": true, "width": 2048, "mode": "PhaseProduct", "tree": false,
        "overflow": "grow", "sliced_add": false, "scratch_negation": false,
        "nodes": [[2048, -1, 0, 1]],
        "graph": [{"width": 2048, "band": null, "common": 0, "children": []}],
        "resources": {
            "Q": 4096,
            "base_T": "100000000",
            "rotations": "4096"
        }
    });
    let binding = json!({
        "board": "pp",
        "request": req,
        "submitted": {
            "submitted_primitive": {
                "schema": "forshor.primitive-selection/v1",
                "scope": "pp",
                "backend": "adaptive-b3"
            }
        }
    });
    let bill: Value = derive(&binding, &product, None).expect("pp b3 derive");
    assert_eq!(bill["primitive"]["atlas"]["id"], "standalone");
    assert_eq!(bill["attribution"]["atlas"]["id"], "standalone");

    // And for the standalone atlas, the full-row skip record figures (S = 12,158,719,300 against standalone)
    // are unchanged when standalone is requested.
    let err_skip = match select_atlas(
        12_158_719_300,
        &(BigUint::from(5u32) * BigUint::from(10u32).pow(57)),
        &BudgetRule::V111BLite,
        AtlasRequest::Fixed(AtlasId::Standalone),
    ) {
        Err(e) => e,
        Ok(a) => panic!("expected Err, got {:?}", a.id),
    };
    assert_eq!(err_skip.sites, 12_158_719_300);
    assert_eq!(err_skip.required_ppb, 54_038_753);
}
