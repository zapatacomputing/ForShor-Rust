//! Rust mirror of ForShor `Shor.AF.KickLower.KScopes.ofDecl` (`KickLower.lean`, `KickLowerB3.lean`).
//!
//! An `adaptive-b3` primitive kicks the ancilla-free run on every board (`Pp`, `Ptp`, `Full`),
//! giving `Form::B3` to every scope the design leaves unowned (`KScopes.ofDecl_b3_full`,
//! `KScopes.ofDecl_standalone_irrelevant`). `catalytic-b2` and the `uniform` leaf give
//! `Form::B2u`.

use serde_json::{json, Value};

/// The challenge board an ancilla-free request is evaluated on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Board {
    Pp,
    Ptp,
    Full,
}

impl Board {
    pub fn from_kind(kind: u8) -> Self {
        match kind {
            0 => Self::Pp,
            1 => Self::Ptp,
            _ => Self::Full,
        }
    }

    pub fn expected_scope(self) -> &'static str {
        match self {
            Self::Ptp => "ptp",
            Self::Pp | Self::Full => "pp",
        }
    }
}

/// How an ancilla-free walk realizes a declared primitive or `uniform` leaf.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShaveKick {
    None,
    /// `adaptive-b3`: B3 kick at every unowned tap site on `Pp`, `Ptp`, and `Full`.
    B3,
    /// `catalytic-b2` or `uniform` leaf on a product board (`Pp` or `Ptp`): B2u kick.
    B2uProduct,
    /// `catalytic-b2` on the full board's `HRS-PP-hybrid` comparator: B2u kick.
    B2uHybrid,
    /// `catalytic-b2` on the full board's J5 walk: the `uniform` leaf's B2u kick.
    B2uJ5,
}

/// Where a phase product sits in an ancilla-free run (`Shor.AF.KickLower.KScope`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KScope {
    Product,
    Step1,
    Step2,
    Step4,
    Step5,
    QftData,
    QftWork,
    QftScratch,
    QftExponent,
    QftComparator,
    HybridSite,
}

/// Kick form of a scope (`Shor.AF.KickForm.Form`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    B2u,
    B2r(u32),
    B3,
}

/// Declared primitive synthesis (`Shor.PrimitiveSynthesis`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrimitiveSynthesis {
    RossSelinger,
    CatalyticB2,
    AdaptiveB3,
}

/// Declared phase leaf (`Shor.PhaseLeaf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseLeaf {
    DefaultLeaf,
    Rotations,
    Uniform,
    SignedProduct,
    Cma(Option<u32>),
}

impl PhaseLeaf {
    pub fn effective_primitive(self, p: PrimitiveSynthesis) -> PrimitiveSynthesis {
        match self {
            Self::Uniform => PrimitiveSynthesis::CatalyticB2,
            _ => p,
        }
    }
}

/// Step backend declaration (`Shor.PhaseBackend`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseBackend {
    RossSelinger,
    OtherMethod,
    Catalytic(Option<u32>),
    SelectiveKick,
}

/// QFT family backend declaration (`Shor.QftBackend`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QftBackend {
    RossSelinger,
    Catalytic,
}

/// Full-run design declarations (`Shor.FullRunDesign`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FullRunDesign {
    pub step1: Option<PhaseBackend>,
    pub step2: Option<PhaseBackend>,
    pub step4: Option<PhaseBackend>,
    pub step5: Option<PhaseBackend>,
    pub data: Option<QftBackend>,
    pub work: Option<QftBackend>,
    pub scratch: Option<QftBackend>,
    pub exponent: Option<QftBackend>,
    pub comparator: Option<QftBackend>,
}

/// `Shor.AF.KickForm.formOf`: the default kick form of an effective primitive and leaf.
pub fn form_of(p: PrimitiveSynthesis, l: PhaseLeaf) -> Option<Form> {
    match l {
        PhaseLeaf::Cma(k) => Some(Form::B2r(k.unwrap_or(0))),
        PhaseLeaf::Uniform => Some(Form::B2u),
        PhaseLeaf::DefaultLeaf | PhaseLeaf::Rotations | PhaseLeaf::SignedProduct => match p {
            PrimitiveSynthesis::CatalyticB2 => Some(Form::B2u),
            PrimitiveSynthesis::AdaptiveB3 => Some(Form::B3),
            PrimitiveSynthesis::RossSelinger => None,
        },
    }
}

/// `Shor.AF.KickLower.stepForm`: a catalytic step is AF-B2r at its `maxLeafBits` (0 when absent);
/// any other set step overrides the default with `None`.
pub fn step_form(dflt: Option<Form>, step: Option<PhaseBackend>) -> Option<Form> {
    match step {
        None => dflt,
        Some(PhaseBackend::Catalytic(k)) => Some(Form::B2r(k.unwrap_or(0))),
        Some(_) => None,
    }
}

/// `Shor.AF.KickLower.familyForm`: a catalytic QFT family is AF-B2r(0); Ross-Selinger keeps the default.
pub fn family_form(dflt: Option<Form>, fam: Option<QftBackend>) -> Option<Form> {
    match fam {
        Some(QftBackend::Catalytic) => Some(Form::B2r(0)),
        _ => dflt,
    }
}

/// `Shor.AF.KickLower.KScopes.ofDecl`: the kick form of scope `s` under `(_standalone, p, l, d)`.
/// After `KickLowerB3.lean`, `_standalone` is irrelevant (`ofDecl_standalone_irrelevant`) and
/// `AdaptiveB3` gives `Some(Form::B3)` on both standalone and full boards (`ofDecl_b3_full`).
pub fn of_decl(
    _standalone: bool,
    p: PrimitiveSynthesis,
    l: PhaseLeaf,
    d: &FullRunDesign,
    s: KScope,
) -> Option<Form> {
    let dflt = form_of(l.effective_primitive(p), l);
    match s {
        KScope::Product | KScope::HybridSite => dflt,
        KScope::Step1 => step_form(dflt, d.step1),
        KScope::Step2 => step_form(dflt, d.step2),
        KScope::Step4 => step_form(dflt, d.step4),
        KScope::Step5 => step_form(dflt, d.step5),
        KScope::QftData => family_form(dflt, d.data),
        KScope::QftWork => family_form(dflt, d.work),
        KScope::QftScratch => family_form(dflt, d.scratch),
        KScope::QftExponent => family_form(dflt, d.exponent),
        KScope::QftComparator => family_form(dflt, d.comparator),
    }
}

/// Resolve the ancilla-free walk's kick routing from the submission's `(board, primitive, leaf, comparator)`.
pub fn kscopes_of_decl(
    board: Board,
    primitive: &str,
    leaf: Option<&Value>,
    comparator: Option<&str>,
) -> ShaveKick {
    let uniform_leaf = leaf.is_some_and(|l| {
        *l == json!({"schema": "forshor.phase-leaf/v1", "form": "uniform"})
    });
    match primitive {
        "adaptive-b3" => ShaveKick::B3,
        "catalytic-b2" => match board {
            Board::Pp | Board::Ptp => ShaveKick::B2uProduct,
            Board::Full if comparator == Some("HRS-PP-hybrid") => ShaveKick::B2uHybrid,
            Board::Full => ShaveKick::B2uJ5,
        },
        _ if uniform_leaf && matches!(board, Board::Pp | Board::Ptp) => ShaveKick::B2uProduct,
        _ => ShaveKick::None,
    }
}
