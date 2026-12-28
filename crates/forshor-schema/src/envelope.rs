//! Unified Layer-0 envelope, refusal, assurance, cost-basis, and declarative
//! Gadget-DAG IR types shared across all ForShor-Rust boards (`forshor.envelope/v2`).
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use serde_json::Value;

pub const ENVELOPE_V2_SCHEMA: &str = "forshor.envelope/v2";
pub const PROFILE_V2: &str = "ForShor-Rust/v1.1.0";
pub const GADGET_DAG_SCHEMA: &str = "forshor.gadget_dag/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum RefusalClass {
    Rejection,
    Unsupported,
    Limit,
    Stop,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Refusal {
    pub code: String,
    pub class: RefusalClass,
    pub reason: String,
}

impl Refusal {
    pub fn new(code: impl Into<String>, class: RefusalClass, reason: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            class,
            reason: reason.into(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum AssuranceGrade {
    S0,
    S1,
    S2,
    S3,
    S4,
    S5,
}

impl AssuranceGrade {
    pub fn rank(self) -> u8 {
        match self {
            Self::S0 => 0,
            Self::S1 => 1,
            Self::S2 => 2,
            Self::S3 => 3,
            Self::S4 => 4,
            Self::S5 => 5,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::S0 => "S0",
            Self::S1 => "S1",
            Self::S2 => "S2",
            Self::S3 => "S3",
            Self::S4 => "S4",
            Self::S5 => "S5",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum CostBasis {
    Exact,
    Convention,
    Bound,
    Fit,
    Model,
    Empirical,
    Heuristic,
}

impl CostBasis {
    pub fn rank(self) -> u8 {
        match self {
            Self::Exact => 6,
            Self::Convention => 5,
            Self::Bound => 4,
            Self::Fit => 3,
            Self::Model => 2,
            Self::Empirical => 1,
            Self::Heuristic => 0,
        }
    }

    pub fn weakest(self, other: Self) -> Self {
        if self.rank() <= other.rank() {
            self
        } else {
            other
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Exact => "EXACT",
            Self::Convention => "CONVENTION",
            Self::Bound => "BOUND",
            Self::Fit => "FIT",
            Self::Model => "MODEL",
            Self::Empirical => "EMPIRICAL",
            Self::Heuristic => "HEURISTIC",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum ProvenanceTag {
    Exact,
    Convention,
    Bound,
    Fit,
    Model,
    Conditional,
    Unpriced,
}

/// Who may act on a refusal: only `rule` is a participant verdict.
/// `wait` is never emitted by the binary; intake and the publisher use it for a pending entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerdictClass {
    Rule,
    Limit,
    Fault,
    Wait,
}

impl VerdictClass {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Rule => "rule",
            Self::Limit => "limit",
            Self::Fault => "fault",
            Self::Wait => "wait",
        }
    }

    /// The class an envelope refusal of `class` carries in the rule table.
    pub fn of_refusal(class: RefusalClass) -> Self {
        match class {
            RefusalClass::Rejection | RefusalClass::Unsupported => Self::Rule,
            RefusalClass::Limit => Self::Limit,
            RefusalClass::Stop => Self::Fault,
        }
    }
}

/// The machine-readable form of a refusal: its code, class, registered rule, message and fix.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RefusalObject {
    pub code: String,
    pub class: VerdictClass,
    pub rule_id: String,
    pub message: String,
    pub fix: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub facts: Option<Value>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EnvelopeRefusal {
    pub code: String,
    pub class: RefusalClass,
    pub reason: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Canonical unified response & refusal wrapper across all ForShor-Rust boards (`forshor.envelope/v2`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EnvelopeV2 {
    pub schema: String,
    pub ok: bool,
    pub status: String,
    pub board: String,
    pub edition: String,
    pub profile: String,
    pub input_sha256: String,
    pub assurance_grade: String,
    pub used_fallback: bool,
    pub cost_basis: String,
    pub c_post: String,
    pub result: Option<Value>,
    pub refusal: Option<EnvelopeRefusal>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refusal_object: Option<RefusalObject>,
}

impl EnvelopeV2 {
    /// Attach the machine-readable refusal object (a refusal only).
    pub fn with_refusal_object(mut self, object: Option<RefusalObject>) -> Self {
        self.refusal_object = object;
        self
    }

    #[allow(clippy::too_many_arguments)]
    pub fn accepted(
        board: impl Into<String>,
        status: impl Into<String>,
        edition: impl Into<String>,
        input_sha256: impl Into<String>,
        assurance_grade: impl Into<String>,
        used_fallback: bool,
        cost_basis: impl Into<String>,
        result: Value,
    ) -> Self {
        Self {
            schema: ENVELOPE_V2_SCHEMA.to_string(),
            ok: true,
            status: status.into(),
            board: board.into(),
            edition: edition.into(),
            profile: PROFILE_V2.to_string(),
            input_sha256: input_sha256.into(),
            assurance_grade: assurance_grade.into(),
            used_fallback,
            cost_basis: cost_basis.into(),
            c_post: "UNPRICED".to_string(),
            result: Some(result),
            refusal: None,
            refusal_object: None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn refused(
        board: impl Into<String>,
        edition: impl Into<String>,
        input_sha256: impl Into<String>,
        code: impl Into<String>,
        class: RefusalClass,
        reason: impl Into<String>,
        detail: Option<String>,
    ) -> Self {
        let status = match class {
            RefusalClass::Limit => "limit",
            RefusalClass::Stop => "error",
            RefusalClass::Unsupported => "unsupported",
            RefusalClass::Rejection => "refused",
        };
        Self {
            schema: ENVELOPE_V2_SCHEMA.to_string(),
            ok: false,
            status: status.to_string(),
            board: board.into(),
            edition: edition.into(),
            profile: PROFILE_V2.to_string(),
            input_sha256: input_sha256.into(),
            assurance_grade: "UNGRADED".to_string(),
            used_fallback: false,
            cost_basis: "UNPRICED".to_string(),
            c_post: "UNPRICED".to_string(),
            result: None,
            refusal: Some(EnvelopeRefusal {
                code: code.into(),
                class,
                reason: reason.into(),
                detail,
            }),
            refusal_object: None,
        }
    }
}

/// Static machine-readable metadata published by `BoardProvider` and `capabilities` v2.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoardMetadata {
    pub board: String,
    pub family: String,
    pub schema_id: String,
    pub required_fields: Vec<String>,
    pub optional_fields: Vec<String>,
    pub refusal_codes: Vec<String>,
    pub provenance_tags: Vec<String>,
    pub compiled_assurance_ceiling: AssuranceGrade,
    pub aggregate_cost_basis: String,
    pub c_post: String,
}

// ============================================================================
// Declarative Participant Gadget-DAG IR (`forshor.gadget_dag/v1`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WireRole {
    Data,
    Work,
    Control,
    CleanAncilla,
    DirtyAncilla,
    CatalyticAncilla,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireSpec {
    pub name: String,
    pub width: u64,
    pub role: WireRole,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GadgetOp {
    Toffoli,
    And,
    AndDagger,
    Cswap,
    ControlledAdd,
    QromLookup,
    QromUnlookup,
    RzRotation,
    PhaseProduct,
    MeasureReset,
    Clifford,
}

impl GadgetOp {
    pub fn op_code(self) -> u8 {
        match self {
            Self::Toffoli => 0,
            Self::And => 1,
            Self::AndDagger => 2,
            Self::Cswap => 3,
            Self::ControlledAdd => 4,
            Self::QromLookup => 5,
            Self::QromUnlookup => 6,
            Self::RzRotation => 7,
            Self::PhaseProduct => 8,
            Self::MeasureReset => 9,
            Self::Clifford => 10,
        }
    }
}

fn default_true() -> bool {
    true
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GadgetNodeSpec {
    pub id: String,
    pub op: GadgetOp,
    #[serde(default)]
    pub deps: Vec<String>,
    #[serde(default)]
    pub controls: Vec<String>,
    #[serde(default)]
    pub control_polarities: Option<Vec<bool>>,
    #[serde(default)]
    pub targets: Vec<String>,
    #[serde(default)]
    pub clean_ancillas: Vec<String>,
    #[serde(default)]
    pub dirty_ancillas: Vec<String>,
    #[serde(default)]
    pub under_control: bool,
    #[serde(default)]
    pub uses_mx: bool,
    #[serde(default = "default_true")]
    pub global_phase_exact: bool,
    #[serde(default)]
    pub toffoli_count: Option<u64>,
    #[serde(default)]
    pub rotation_count: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GadgetBudgetSpec {
    pub n_runs: u64,
    pub tau_sq: [u64; 2],
    #[serde(default)]
    pub d_err: Option<[u64; 2]>,
    #[serde(default)]
    pub s_err: Option<[u64; 2]>,
    #[serde(default)]
    pub k_calls: u64,
    #[serde(default)]
    pub theta: Option<[u64; 2]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GadgetDagRequest {
    pub board: String,
    #[serde(default)]
    pub schema: Option<String>,
    #[serde(default)]
    pub name: Option<String>,
    pub wires: Vec<WireSpec>,
    pub nodes: Vec<GadgetNodeSpec>,
    #[serde(default)]
    pub budget: Option<GadgetBudgetSpec>,
    #[serde(default)]
    pub claimed_assurance: Option<AssuranceGrade>,
}
