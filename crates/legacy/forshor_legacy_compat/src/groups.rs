use serde::Serialize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum GroupCategory {
    Structural,
    Method,
    Staged,
    Conflict,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ParityGroup {
    pub id: &'static str,
    pub name: &'static str,
    pub category: GroupCategory,
    pub legacy_397_admitted: bool,
}

pub const PARITY_GROUPS_33: [ParityGroup; 33] = [
    ParityGroup { id: "STR-01", name: "source", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-02", name: "route", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-03", name: "data", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-04", name: "palette", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-05", name: "points", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-06", name: "program", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-07", name: "width", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-08", name: "tree", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-09", name: "site", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-10", name: "submittedPhaseLeaf", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-11", name: "negation", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-12", name: "slicedAdd", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-13", name: "phaseProductEntry", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "STR-14", name: "submittedOverflow", category: GroupCategory::Structural, legacy_397_admitted: true },
    ParityGroup { id: "MET-01", name: "phaseProductEntry", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-02", name: "submittedDesign.readout", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-03", name: "submittedPrimitive", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-04", name: "submittedPhaseLeaf", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-05", name: "submittedFullRunDesign", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-06", name: "submittedComparator", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-07", name: "submittedHybridStep3", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-08", name: "submittedScaledCatalyticRoute", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-09", name: "submittedHybridApproxCT", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-10", name: "submittedAqftDriver", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-11", name: "negation", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-12", name: "slicedAdd", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "MET-13", name: "submittedOverflow", category: GroupCategory::Method, legacy_397_admitted: true },
    ParityGroup { id: "STG-01", name: "shave", category: GroupCategory::Staged, legacy_397_admitted: false },
    ParityGroup { id: "STG-02", name: "WindowedSubmission.submittedWindows", category: GroupCategory::Staged, legacy_397_admitted: false },
    ParityGroup { id: "CON-01", name: "grow PP band, coherent driver only", category: GroupCategory::Conflict, legacy_397_admitted: false },
    ParityGroup { id: "CON-02", name: "RULE-125", category: GroupCategory::Conflict, legacy_397_admitted: true },
    ParityGroup { id: "CON-03", name: "RULE-112/113/115/130/138/139", category: GroupCategory::Conflict, legacy_397_admitted: true },
    ParityGroup { id: "CON-04", name: "typed splitStep4Kicks and splitStep2FallbackStep4Kicks plus quotient profiles", category: GroupCategory::Conflict, legacy_397_admitted: false },
];

pub fn find_group(id: &str) -> Option<&'static ParityGroup> {
    PARITY_GROUPS_33.iter().find(|g| g.id == id)
}
