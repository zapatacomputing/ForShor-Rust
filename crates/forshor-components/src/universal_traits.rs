//! Layer-2 Universal Algebraic Trait Contracts (zero sibling-provider coupling).
//!
//! Defines the six orthogonal Layer-2 trait seams:
//!   1. `TypedSubroutineProvider` (universal leaf contract returning `SubroutineCert`)
//!   2. `ModExpSlotProvider` (modular exponentiation engine seam)
//!   3. `QromLookupProvider` & `UnlookupPhaseFixupProvider`
//!   4. `AdderProvider` (typed-encoding adder family seam)
//!   5. `QftReadoutProvider` (QFT/readout seam with float-free `RotationPricingMode`)
//!   6. `TraceVerifierProvider` (F2-Phase and Gadget-DAG verifiers)
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use forshor_schema::windowed::SiteRef;
use forshor_schema::{
    AncillaDiscipline, AssuranceCert, AssuranceGrade, CompPlanIR, ContextAlgebra, CostAlgebra,
    CostBasis, ErrorChannel, ErrorScope, ExactRat, ExponentSpec, MetricBasis, MetricBasisVec,
    Refusal, RegisterEncoding, RegisterPin, RegisterSig, RotationPriceResult, RotationPricingMode,
    ReadoutTopology, SubroutineCert, SubroutineTy, SymbolicResourceReport, WirePolarity,
};

pub const SUBROUTINE_CERT_SCHEMA: &str = "forshor.subroutine_cert/v1";

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

/// Lossless canonical lift from any `SymbolicResourceReport` into a validated 7-tuple `SubroutineCert`.
pub fn symbolic_report_to_cert(
    rep: &SymbolicResourceReport,
    implementation_rev: &str,
    kernel_crate: &str,
) -> Result<SubroutineCert, Refusal> {
    let domain = RegisterSig {
        pins: vec![RegisterPin {
            name: "in".to_string(),
            encoding: rep.input_encoding,
            width: rep.input_encoding.width(),
            polarity: WirePolarity::Input,
        }],
    };
    let codomain = RegisterSig {
        pins: vec![RegisterPin {
            name: "out".to_string(),
            encoding: rep.output_encoding,
            width: rep.output_encoding.width(),
            polarity: WirePolarity::Output,
        }],
    };
    let bases = MetricBasisVec {
        t_arith: MetricBasis::Basis(rep.term_bases.and_basis),
        t_rot: if rep.rotation_count == 0 {
            MetricBasis::Unpriced
        } else {
            MetricBasis::Basis(rep.cost_basis)
        },
        live_q: MetricBasis::Basis(rep.cost_basis),
        disjoint_q: MetricBasis::Basis(rep.cost_basis),
        clifford_2q: MetricBasis::Basis(rep.term_bases.clifford_2q_basis),
        err: MetricBasis::Basis(rep.cost_basis),
        p_keep: MetricBasis::Basis(rep.cost_basis),
        c_post: MetricBasis::Unpriced,
    };
    // SymbolicResourceReport stores AND units in `and_count` (with `toffoli_count` as
    // legacy alias and `t_exact_from_nonclifford = 4*and_count`). Map strictly to `and_pairs = rep.and_count`,
    // `toffoli_ccx = 0`, `t_single = 0` so `compile_comp_plan` charges exact `4 * and_count`.
    let cost = CostAlgebra {
        and_pairs: rep.and_count,
        toffoli_ccx: 0,
        t_single: 0,
        rotations: rep.rotation_count,
        t_rot_num: "0".to_string(),
        t_rot_den: "1".to_string(),
        clifford_1q: rep.cliffords.clifford_1q,
        clifford_2q: rep.cliffords.clifford_2q,
        meas_mx: if rep.context.uses_midcircuit_mx {
            rep.cliffords.meas_count
        } else {
            0
        },
        live_q: rep.live_q,
        disjoint_q: rep.disjoint_q,
        forward_extent_q: rep.live_q,
        c_post: rep.c_post.clone(),
        bases,
    };
    let ancilla = AncillaDiscipline {
        clean_peak: rep.ancilla_clean_q,
        clean_disjoint: rep.ancilla_clean_q,
        dirty_borrowed: rep.ancilla_borrowed_q,
        catalytic_resident: 0,
        measured_scratch: if rep.context.uses_midcircuit_mx {
            rep.ancilla_clean_q
        } else {
            0
        },
        restoration_verified: true,
    };
    let mut error = ErrorChannel::exact_zero();
    error.rot_count = rep.rotation_count;
    if rep.cost_basis == CostBasis::Model {
        error.scope = ErrorScope::GoodBranchUniformInput;
    }
    let ty = SubroutineTy {
        domain,
        codomain,
        context: rep.context,
        ancilla,
        error,
        cost,
        cert: AssuranceCert {
            grade: rep.assurance_grade,
            ceiling: rep.max_assurance,
            used_fallback: rep.used_fallback,
            kernel_crate: kernel_crate.to_string(),
            binding_sha256: rep.formula_sha256.clone(),
        },
    };
    ty.validate()?;
    let bytes = serde_json::to_vec(&ty).expect("SubroutineTy serialization is infallible");
    Ok(SubroutineCert {
        schema: SUBROUTINE_CERT_SCHEMA.to_string(),
        provider_id: rep.provider_id.clone(),
        implementation_rev: implementation_rev.to_string(),
        variant: rep.variant.clone(),
        ty,
        plan_sha256: sha256_hex(&bytes),
        notes: rep.notes.clone(),
    })
}

// ============================================================================
// 1. TypedSubroutineProvider (Universal Leaf Contract)
// ============================================================================

pub trait TypedSubroutineProvider: Send + Sync {
    type Request;
    fn provider_id(&self) -> &'static str;
    fn implementation_rev(&self) -> &'static str;
    fn context_algebra(&self, req: &Self::Request) -> ContextAlgebra;
    fn evaluate_typed(&self, req: &Self::Request) -> Result<SubroutineCert, Refusal>;
    fn lower_circuit(&self, _req: &Self::Request) -> Result<Option<CompPlanIR>, Refusal> {
        Ok(None)
    }
}

// ============================================================================
// 2. ModExpSlotProvider (Modular Exponentiation Engine Seam)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "group_kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum ModExpGroupDomain {
    ZModN {
        n_bits: u64,
        modulus_class: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModExpSlotRequest {
    pub group: ModExpGroupDomain,
    pub exponent: ExponentSpec,
    pub base_count: u64,
    pub require_coherent_control: bool,
    pub require_adjoint: bool,
    pub target_output_enc: RegisterEncoding,
    pub claimed_assurance: AssuranceGrade,
}

pub trait ModExpSlotProvider: Send + Sync {
    fn slot_id(&self) -> &'static str;
    fn evaluate_modexp_slot(
        &self,
        req: &ModExpSlotRequest,
    ) -> Result<SubroutineCert, Refusal>;
}

// ============================================================================
// 3. QromLookupProvider & UnlookupPhaseFixupProvider
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum QromLookupVariant {
    UnaryShared,
    SelectiveSkip,
    RollingAnf,
    BilinearAnf,
    PackedZeroTail,
    SelectSwap,
    /// One table whose address is the concatenation of disjoint bit slices taken from
    /// several registers, redefined once per window step (see `MergedWindowPlan`).
    MergedWindow,
    /// The table evaluated as a Boolean polynomial: a DAG of AND nodes of degree at most
    /// `degree` over the address bits, XORed into the output lanes.
    AnfMonomial { degree: u8 },
}

/// The refusal wording every provider that reads a `TableFamily` shares, so one concept
/// has one message and one fix wherever it is refused. Providers import these from this
/// layer; they never import each other.
pub const ANF_N_DEPENDENT_CODE: &str = "anf_n_dependent";
pub const ANF_N_DEPENDENT_MESSAGE: &str =
    "the cost of this table family follows the table contents, so it depends on the modulus, and an order-finding board prices no such table";
/// The fix text that names the families whose price does not depend on the modulus.
pub const N_INDEPENDENT_FAMILY_FIX: &str =
    "use one of the N-independent families: rolling_anf | bilinear_anf | packed_zero_tail | select_swap | unary_shared";

/// The same, for the digest a participant-supplied truth table carries.
pub const TABLE_DIGEST_CODE: &str = "table_digest_malformed";
pub const TABLE_DIGEST_MESSAGE: &str = "target_table_sha256 is not 64 lowercase hex characters";
pub const TABLE_DIGEST_FIX: &str =
    "send the table's SHA-256 as 64 lowercase hex characters, or leave the field out";

/// True when `digest` is exactly 64 lowercase hex characters. The digest is never priced;
/// it is only read well enough for a refusal to be honest about it.
pub fn table_digest_well_formed(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// The family a lookup table belongs to.
///
/// `n_independent()` is the property the order-finding boards depend on: the AND count of
/// the circuit is fixed by the window geometry alone, so the price is the same for every
/// modulus. A family whose cost depends on the table contents (hence on the modulus) is
/// never priced on an N-agnostic board.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TableFamily {
    UnaryShared,
    SelectSwap,
    /// A table read by skipping a known-constant prefix of the address: which prefixes
    /// are skippable follows the table contents, so the cost depends on the modulus.
    SelectiveSkip,
    RollingAnf,
    BilinearAnf,
    PackedZeroTail,
    /// The table is given as its full truth table (a participant `target_table_sha256`):
    /// the cost follows the contents, so it depends on the modulus.
    ExhaustiveTruthTable,
    /// Counts asserted by an external model that this binary cannot check.
    UnverifiedExternalModel,
}

impl TableFamily {
    /// True when the circuit, and therefore the price, is fixed by the window geometry
    /// alone and never by the modulus.
    pub fn n_independent(&self) -> bool {
        matches!(
            self,
            Self::UnaryShared
                | Self::SelectSwap
                | Self::RollingAnf
                | Self::BilinearAnf
                | Self::PackedZeroTail
        )
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::UnaryShared => "unary_shared",
            Self::SelectSwap => "select_swap",
            Self::SelectiveSkip => "selective_skip",
            Self::RollingAnf => "rolling_anf",
            Self::BilinearAnf => "bilinear_anf",
            Self::PackedZeroTail => "packed_zero_tail",
            Self::ExhaustiveTruthTable => "exhaustive_truth_table",
            Self::UnverifiedExternalModel => "unverified_external_model",
        }
    }

    /// The N-independent families, in the order a refusal names them as the fix.
    pub const N_INDEPENDENT: [Self; 5] = [
        Self::RollingAnf,
        Self::BilinearAnf,
        Self::PackedZeroTail,
        Self::SelectSwap,
        Self::UnaryShared,
    ];
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TableShape {
    pub addr_bits: u64,
    pub n1: Option<u64>,
    pub num_lanes: u64,
    pub lane_width: u64,
    pub skip_prefix_bits: u64,
    pub swap_c: Option<u64>,
    pub cross_nnz: Option<u64>,
    pub family: TableFamily,
    /// The digest of a participant-supplied truth table, when the family carries one.
    /// It is validated as 64 lowercase hex characters and never priced.
    #[serde(default)]
    pub target_table_sha256: Option<String>,
}

/// One half-open bit slice `[lo_bit, hi_bit)` of one register, contributing to the address
/// of a merged table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedSlice {
    pub register_id: u64,
    pub lo_bit: u64,
    pub hi_bit: u64,
}

/// How one merged window step redefines its table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MergedRedefinition {
    /// Unary table load and its coherent inverse: admissible under coherent control.
    CoherentQrom,
    /// Table load and a measured unlookup with a phase fixup: never under coherent control.
    MeasuredUnlookupPhaseFixup,
    /// The step's table is redefined by an ANF monomial DAG of `anf_and_nodes` AND nodes.
    AnfRedef,
}

/// One merged window step: one table redefinition into `target_register_id`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedStep {
    pub target_register_id: u64,
    pub slices: Vec<MergedSlice>,
    pub table_width_out: u64,
    pub requires_clean_target_before: bool,
    pub leaves_clean_after: bool,
    pub redefinition: MergedRedefinition,
    #[serde(default)]
    pub anf_and_nodes: u64,
    #[serde(default)]
    pub anf_clean_uncompute: bool,
}

/// The merged-window schedule a `QromLookupVariant::MergedWindow` request prices.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedWindowPlan {
    pub max_register_id: u64,
    pub persistent_q: u64,
    pub steps: Vec<MergedStep>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QromLookupRequest {
    pub variant: QromLookupVariant,
    pub shape: TableShape,
    pub require_coherent_control: bool,
    pub require_adjoint: bool,
    pub claimed_assurance: AssuranceGrade,
    /// The readout the lookup runs under. Coherent control is DERIVED from it
    /// (`under_coherent_control`), never declared by the caller.
    pub readout: ReadoutTopology,
    /// Required by `QromLookupVariant::MergedWindow`, unused by the other variants.
    #[serde(default)]
    pub merged: Option<MergedWindowPlan>,
}

impl QromLookupRequest {
    /// Coherent control, derived from the readout alone: a coherent readout keeps the
    /// exponent register live, so every lookup under it is controlled.
    pub fn under_coherent_control(&self) -> bool {
        matches!(self.readout, ReadoutTopology::Coherent)
    }
}

pub trait QromLookupProvider: Send + Sync {
    fn lookup_provider_id(&self) -> &'static str;
    fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnlookupVariant {
    CoherentUnaryAdjoint,
    MeasuredGeneralSplit,
    SplitAnf,
    HalfDfs,
    UniversalCz,
    BenchSqrtPhase,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnlookupRequest {
    pub variant: UnlookupVariant,
    pub addr_bits: u64,
    pub n1: Option<u64>,
    pub require_coherent_control: bool,
    pub handles_const_term_under_ctrl: bool,
    pub claimed_assurance: AssuranceGrade,
    /// The readout the unlookup runs under; coherent control is derived from it.
    pub readout: ReadoutTopology,
    /// True when the unlookup runs inside the adjoint of its lookup.
    #[serde(default)]
    pub under_adjoint: bool,
    /// Width of the table register the erase acts on. A measured erase measures that
    /// register out, so it must be declared; a coherent erase does not need it.
    #[serde(default)]
    pub table_width_out: Option<u64>,
}

impl UnlookupRequest {
    /// Coherent control, derived from the readout alone.
    pub fn under_coherent_control(&self) -> bool {
        matches!(self.readout, ReadoutTopology::Coherent)
    }
}

pub trait UnlookupPhaseFixupProvider: Send + Sync {
    fn unlookup_provider_id(&self) -> &'static str;
    fn evaluate_unlookup(&self, req: &UnlookupRequest) -> Result<SubroutineCert, Refusal>;
}

// ============================================================================
// 4. AdderProvider (Unifies All 7 Adder Families with Typed Encodings)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "family", rename_all = "snake_case", deny_unknown_fields)]
pub enum AdderFamily {
    Cuccaro,
    Ttk,
    Gidney,
    HybridPool { pool_q: u64 },
    NoSignExtSignedLane,
    CosetPiecewise { pieces: u64, c_pad: u64, guard_sep: u64 },
    FourierPhaseAdder,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdderRequest {
    pub family: AdderFamily,
    pub lhs_encoding: RegisterEncoding,
    pub rhs_encoding: RegisterEncoding,
    pub require_coherent_control: bool,
    pub claimed_assurance: AssuranceGrade,
}

pub trait AdderProvider: Send + Sync {
    fn adder_provider_id(&self) -> &'static str;
    fn evaluate_adder(&self, req: &AdderRequest) -> Result<SubroutineCert, Refusal>;
}

// ============================================================================
// 5. QftReadoutProvider (Unifies All 4 QFT / Readout Paths)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QftReadoutRequest {
    pub exponent: ExponentSpec,
    pub aqft_cutoff: Option<u64>,
    pub rotation_pricing: RotationPricingMode,
    pub eps_num: String,
    pub eps_den: String,
    pub claimed_assurance: AssuranceGrade,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QftReadoutReport {
    pub provider_id: String,
    pub readout_mode: String,
    pub exponent_wires: u64,
    pub feedback_rotations: u64,
    pub coherent_cphase_rotations: u64,
    pub exact_clifford_t_gates: u64,
    pub aqft_truncation_err: ExactRat,
    pub rotation_price: RotationPriceResult,
    pub cost_basis: CostBasis,
}

pub trait QftReadoutProvider: Send + Sync {
    fn qft_provider_id(&self) -> &'static str;
    fn evaluate_qft_readout(&self, req: &QftReadoutRequest) -> Result<QftReadoutReport, Refusal>;
}

// ============================================================================
// 6b. Window sites (a windowed modular exponentiation's U1, U2 and U5 slots)
// ============================================================================

/// Which of a window's three phase-product sites is asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WindowSiteRole {
    U1,
    U2,
    U5,
}

impl WindowSiteRole {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::U1 => "u1",
            Self::U2 => "u2",
            Self::U5 => "u5",
        }
    }
}

/// The operand widths one site is installed at: two for a phase product, three
/// for a phase triple product.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum WindowSiteDims {
    Pair([u64; 2]),
    Triple([u64; 3]),
}

impl WindowSiteDims {
    pub fn widths(&self) -> &[u64] {
        match self {
            Self::Pair(d) => d,
            Self::Triple(d) => d,
        }
    }

    pub fn max_width(&self) -> u64 {
        self.widths().iter().copied().max().unwrap_or(0)
    }
}

/// One window site, asked of a `TypedSubroutineProvider` that prices sites.
///
/// `source` says where the subroutine comes from, so one request type serves
/// every site provider: a built-in catalog prices the `Pinned` arm and refuses
/// the other; a session-backed provider does the reverse. The windowed design
/// never has to know which provider it is talking to.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WindowSiteRequest {
    pub role: WindowSiteRole,
    pub dims: WindowSiteDims,
    /// The participant-declared error this site may spend; never a split this
    /// binary invents.
    pub eps: ExactRat,
    /// True when the window installs this site's shifted-add form, which is a
    /// different circuit and so a different price.
    #[serde(default)]
    pub shifted_add: bool,
    pub source: SiteRef,
}

/// The refusal a site catalog raises when the asked-for widths are not the ones
/// its receipts were pinned at. One concept, one wording, wherever it is raised.
pub const WINDOWED_CATALOG_WIDTH_CODE: &str = "windowed_catalog_width";
pub const WINDOWED_CATALOG_WIDTH_MESSAGE: &str =
    "the built-in window-site catalog holds receipts for one pinned set of operand widths, and this design asks for others";
pub const WINDOWED_CATALOG_WIDTH_FIX: &str = "use a pp/ptp policy site";

// ============================================================================
// 6. TraceVerifierProvider (F2-Phase & Gadget-DAG Verifiers)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TraceVerifierKind {
    F2PhaseTrace,
    GadgetDag,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TraceVerificationCert {
    pub kind: TraceVerifierKind,
    pub provider_id: String,
    pub verified: bool,
    pub ops_sha256: String,
    pub coherent_control_compatible: bool,
    pub global_phase_exact: bool,
    pub assurance_grade: AssuranceGrade,
}

pub trait TraceVerifierProvider: Send + Sync {
    fn trace_kind(&self) -> TraceVerifierKind;
    fn verify_trace_cert(
        &self,
        data: &serde_json::Value,
    ) -> Result<TraceVerificationCert, Refusal>;
}

// ============================================================================
// 7. SubroutineIrEmit (Gate-level SubroutineIr v2 emitter from DesignTree)
// ============================================================================

pub trait SubroutineIrEmit: Send + Sync {
    fn emit_v2(
        &self,
        node: &forshor_schema::design_tree::Node,
        geom: &forshor_schema::OrderFindingGeometry,
    ) -> Result<Vec<forshor_schema::IrOp>, Refusal>;
}
