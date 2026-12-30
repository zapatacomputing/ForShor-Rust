//! Unit tests for `native_borrow::kscopes` mirroring ForShor `AF.KickLower.KScopes.ofDecl`.

use native_borrow::kscopes::{
    family_form, form_of, kscopes_of_decl, of_decl, step_form, Board, Form, FullRunDesign, KScope,
    PhaseBackend, PhaseLeaf, PrimitiveSynthesis, QftBackend, ShaveKick,
};
use serde_json::json;

#[test]
fn b3_kicks_full_board() {
    assert_eq!(
        kscopes_of_decl(Board::Full, "adaptive-b3", None, None),
        ShaveKick::B3
    );
    assert_eq!(
        kscopes_of_decl(Board::Full, "adaptive-b3", None, Some("HRS-PP-hybrid")),
        ShaveKick::B3
    );
    assert_eq!(
        kscopes_of_decl(Board::Pp, "adaptive-b3", None, None),
        ShaveKick::B3
    );
    assert_eq!(
        kscopes_of_decl(Board::Ptp, "adaptive-b3", None, None),
        ShaveKick::B3
    );
}

#[test]
fn matches_lean_table() {
    let empty = FullRunDesign::default();
    let mut designed = FullRunDesign::default();
    designed.step1 = Some(PhaseBackend::Catalytic(None));
    designed.step2 = Some(PhaseBackend::Catalytic(Some(14)));
    designed.step4 = Some(PhaseBackend::RossSelinger);
    designed.step5 = Some(PhaseBackend::OtherMethod);
    designed.data = Some(QftBackend::Catalytic);
    designed.work = Some(QftBackend::RossSelinger);

    // 12-row table transcribed from ForShor `KickLower.lean:256-290` and `KickLowerB3.lean`:
    let rows: &[(bool, PrimitiveSynthesis, PhaseLeaf, &FullRunDesign, KScope, Option<Form>)] = &[
        // 1. Full board + adaptiveB3 + defaultLeaf on .product -> some .b3 (`ofDecl_b3_full`)
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &empty, KScope::Product, Some(Form::B3)),
        // 2. Standalone + adaptiveB3 + defaultLeaf on .product -> some .b3 (`ofDecl_standalone_irrelevant`)
        (true, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &empty, KScope::Product, Some(Form::B3)),
        // 3. Full board + adaptiveB3 + defaultLeaf on .qftData (unset) -> some .b3 (`#guard` in KickLowerB3.lean:29)
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &empty, KScope::QftData, Some(Form::B3)),
        // 4. Full board + adaptiveB3 + defaultLeaf on .hybridSite -> some .b3
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &empty, KScope::HybridSite, Some(Form::B3)),
        // 5. step1 catalytic without cutoff overrides adaptiveB3 default -> some (.b2r 0)
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &designed, KScope::Step1, Some(Form::B2r(0))),
        // 6. step2 catalytic with cutoff 14 overrides adaptiveB3 default -> some (.b2r 14)
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &designed, KScope::Step2, Some(Form::B2r(14))),
        // 7. step4 explicit Ross-Selinger overrides adaptiveB3 default -> none
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &designed, KScope::Step4, None),
        // 8. step5 explicit rotation method overrides adaptiveB3 default -> none
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &designed, KScope::Step5, None),
        // 9. data catalytic family overrides adaptiveB3 default -> some (.b2r 0)
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &designed, KScope::QftData, Some(Form::B2r(0))),
        // 10. work Ross-Selinger family keeps adaptiveB3 default -> some .b3
        (false, PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf, &designed, KScope::QftWork, Some(Form::B3)),
        // 11. RossSelinger primitive + uniform leaf -> effectivePrimitive .catalyticB2 -> some .b2u
        (false, PrimitiveSynthesis::RossSelinger, PhaseLeaf::Uniform, &empty, KScope::QftScratch, Some(Form::B2u)),
        // 12. RossSelinger primitive + cma(Some(12)) leaf -> some (.b2r 12)
        (false, PrimitiveSynthesis::RossSelinger, PhaseLeaf::Cma(Some(12)), &empty, KScope::Product, Some(Form::B2r(12))),
    ];

    for (idx, (standalone, p, l, d, s, expected)) in rows.iter().enumerate() {
        let got = of_decl(*standalone, *p, *l, d, *s);
        assert_eq!(got, *expected, "row {} mismatch", idx + 1);
        // Verify standalone flag irrelevance on every row (`ofDecl_standalone_irrelevant`).
        assert_eq!(
            of_decl(!*standalone, *p, *l, d, *s),
            *expected,
            "row {} standalone irrelevance",
            idx + 1
        );
    }

    // Also check form_of, step_form, family_form, and kscopes_of_decl for catalytic-b2 / uniform.
    assert_eq!(form_of(PrimitiveSynthesis::AdaptiveB3, PhaseLeaf::DefaultLeaf), Some(Form::B3));
    assert_eq!(step_form(Some(Form::B3), None), Some(Form::B3));
    assert_eq!(family_form(Some(Form::B3), None), Some(Form::B3));

    let uniform = json!({"schema": "forshor.phase-leaf/v1", "form": "uniform"});
    assert_eq!(
        kscopes_of_decl(Board::Pp, "", Some(&uniform), None),
        ShaveKick::B2uProduct
    );
    assert_eq!(
        kscopes_of_decl(Board::Full, "catalytic-b2", None, Some("HRS-PP-hybrid")),
        ShaveKick::B2uHybrid
    );
    assert_eq!(
        kscopes_of_decl(Board::Full, "catalytic-b2", None, None),
        ShaveKick::B2uJ5
    );
}
