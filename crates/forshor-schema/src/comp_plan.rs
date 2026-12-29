//! Layer-0 Hierarchical 6-Combinator Compositional IR (`forshor.comp_plan/v1`).
//!
//! Unifies `PlanIR` + `GadgetDagRequest` into one canonical typed compositional IR:
//!   `CompNode ::= Leaf | Seq | Par | Repeat | Ctrl | Adj`
//! carrying declarative `SymExpr` cost ASTs, ordered control pins,
//! typed `RegisterEncoding` wire bindings, and full `SubroutineTy` 7-tuples.
//! Projects to Rust `compile_comp_plan`, Qualtran Bloqs, and Lean v4.36.0.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

use crate::envelope::{AssuranceGrade, CostBasis, Refusal, RefusalClass};
use crate::rns_types::RegisterEncoding;
use crate::rotation_pricing::{RotationPriceResult, RotationPricingMode};
use crate::subroutine_ty::{MetricBasisVec, SubroutineTy, WirePolarity};

pub const COMP_PLAN_SCHEMA: &str = "forshor.comp_plan/v1";

/// Deterministic JSON-serializable symbolic expression grammar (ZERO arbitrary code execution!).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum SymExpr {
    Const { value: i64 },
    Var { name: String },
    Add { lhs: Box<SymExpr>, rhs: Box<SymExpr> },
    Sub { lhs: Box<SymExpr>, rhs: Box<SymExpr> },
    Mul { lhs: Box<SymExpr>, rhs: Box<SymExpr> },
    Pow2 { exp: Box<SymExpr> },
    CeilDiv { num: Box<SymExpr>, den: Box<SymExpr> },
    FloorDiv { num: Box<SymExpr>, den: Box<SymExpr> },
    Max { lhs: Box<SymExpr>, rhs: Box<SymExpr> },
    /// Exact degree->=2 subset-product count `2^n - n - 1` (`BinomialGe2(n)`).
    BinomialGe2 { n: Box<SymExpr> },
}

impl SymExpr {
    pub fn c(value: i64) -> Self {
        Self::Const { value }
    }

    pub fn v(name: impl Into<String>) -> Self {
        Self::Var { name: name.into() }
    }

    pub fn add(lhs: Self, rhs: Self) -> Self {
        Self::Add {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    pub fn mul(lhs: Self, rhs: Self) -> Self {
        Self::Mul {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    pub fn max(lhs: Self, rhs: Self) -> Self {
        Self::Max {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    /// Checked integer evaluation in `env` with recursion depth cap (`<= 64`).
    pub fn eval(&self, env: &BTreeMap<String, i64>, depth: usize) -> Result<i128, Refusal> {
        if depth > 64 {
            return Err(Refusal::new(
                "E:sym-expr-depth",
                RefusalClass::Limit,
                "SymExpr nesting depth exceeds 64",
            ));
        }
        match self {
            Self::Const { value } => Ok(*value as i128),
            Self::Var { name } => env.get(name).map(|&v| v as i128).ok_or_else(|| {
                Refusal::new(
                    "E:sym-expr-unbound-var",
                    RefusalClass::Rejection,
                    format!("unbound symbolic variable {name:?}"),
                )
            }),
            Self::Add { lhs, rhs } => lhs
                .eval(env, depth + 1)?
                .checked_add(rhs.eval(env, depth + 1)?)
                .ok_or_else(|| Refusal::new("E:sym-expr-overflow", RefusalClass::Limit, "Add overflow")),
            Self::Sub { lhs, rhs } => lhs
                .eval(env, depth + 1)?
                .checked_sub(rhs.eval(env, depth + 1)?)
                .ok_or_else(|| Refusal::new("E:sym-expr-overflow", RefusalClass::Limit, "Sub overflow")),
            Self::Mul { lhs, rhs } => lhs
                .eval(env, depth + 1)?
                .checked_mul(rhs.eval(env, depth + 1)?)
                .ok_or_else(|| Refusal::new("E:sym-expr-overflow", RefusalClass::Limit, "Mul overflow")),
            Self::Pow2 { exp } => {
                let e = exp.eval(env, depth + 1)?;
                if !(0..=62).contains(&e) {
                    return Err(Refusal::new(
                        "E:sym-expr-pow2-range",
                        RefusalClass::Limit,
                        format!("Pow2 exponent {e} outside 0..=62"),
                    ));
                }
                Ok(1i128 << (e as u32))
            }
            Self::CeilDiv { num, den } => {
                let n = num.eval(env, depth + 1)?;
                let d = den.eval(env, depth + 1)?;
                if d <= 0 || n < 0 {
                    return Err(Refusal::new(
                        "E:sym-expr-div",
                        RefusalClass::Rejection,
                        "CeilDiv requires num >= 0 and den > 0",
                    ));
                }
                n.checked_add(d - 1)
                    .map(|v| v / d)
                    .ok_or_else(|| Refusal::new("E:sym-expr-overflow", RefusalClass::Limit, "CeilDiv overflow"))
            }
            Self::FloorDiv { num, den } => {
                let n = num.eval(env, depth + 1)?;
                let d = den.eval(env, depth + 1)?;
                if d <= 0 || n < 0 {
                    return Err(Refusal::new(
                        "E:sym-expr-div",
                        RefusalClass::Rejection,
                        "FloorDiv requires num >= 0 and den > 0",
                    ));
                }
                Ok(n / d)
            }
            Self::Max { lhs, rhs } => Ok(lhs.eval(env, depth + 1)?.max(rhs.eval(env, depth + 1)?)),
            Self::BinomialGe2 { n } => {
                let nv = n.eval(env, depth + 1)?;
                if !(0..=62).contains(&nv) {
                    return Err(Refusal::new(
                        "E:sym-expr-pow2-range",
                        RefusalClass::Limit,
                        format!("BinomialGe2 n={nv} outside 0..=62"),
                    ));
                }
                let p = 1i128 << (nv as u32);
                Ok(p - nv - 1)
            }
        }
    }

    pub fn eval_u128(&self, env: &BTreeMap<String, i64>) -> Result<u128, Refusal> {
        let v = self.eval(env, 0)?;
        if v < 0 {
            return Err(Refusal::new(
                "E:sym-expr-negative",
                RefusalClass::Limit,
                format!("SymExpr evaluated to negative count {v}"),
            ));
        }
        Ok(v as u128)
    }
}

/// Declarative symbolic cost AST attached to every `CompNode::Leaf` and folded structurally.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SymCostSpec {
    pub ands: SymExpr,
    pub toffoli: SymExpr,
    pub rotations: SymExpr,
    pub live_q: SymExpr,
    pub disjoint_q: SymExpr,
    #[serde(default)]
    pub clifford_1q: Option<SymExpr>,
    #[serde(default)]
    pub clifford_2q: Option<SymExpr>,
    #[serde(default)]
    pub meas_mx: Option<SymExpr>,
}

/// Typed wire binding connecting a `CompNode::Leaf` to named logical registers.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireBinding {
    pub wire: String,
    pub encoding: RegisterEncoding,
    pub width: u64,
    pub polarity: WirePolarity,
}

/// Optional checkpointed pebbling schedule attached to `CompNode::Repeat`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PebbleSpec {
    pub strategy: String,
    pub steps: u64,
    pub workspace_q: u64,
    pub roundtrip_uncompute: bool,
}

/// Ordered control pin for `CompNode::Ctrl` (polarity-preserving).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CtrlPin {
    pub wire: String,
    pub polarity: bool,
}

/// The kind of rotation gate a leaf's rotations are. Under a control each is rebuilt:
/// a controlled `Rz` is two synthesized words, a controlled phase is three. A leaf
/// that does not say is a phase: the conservative (larger) bill.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RotationGate {
    #[default]
    Phase,
    Rz,
}

impl RotationGate {
    pub fn is_default(&self) -> bool {
        *self == Self::Phase
    }
}

/// The 6 algebraic combinators of `CompPlanIR` (`forshor.comp_plan/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CompNode {
    Leaf {
        id: String,
        provider_id: String,
        variant: String,
        #[serde(default)]
        params: BTreeMap<String, i64>,
        wires: Vec<WireBinding>,
        ty: SubroutineTy,
        sym_cost: SymCostSpec,
        #[serde(default)]
        has_normalizer: bool,
        #[serde(default)]
        fixed_torus_unit: bool,
        /// Optional declared single-control T-gate delta charged when wrapped by `CompNode::Ctrl`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        controlled_t_delta: Option<u64>,
        /// Explicit attestation that this leaf's `ty.cost` already prices its controlled implementation.
        #[serde(default, skip_serializing_if = "core::ops::Not::not")]
        pre_controlled: bool,
        /// Gate kind of this leaf's rotations, priced as emitted when a `Ctrl` encloses the leaf.
        #[serde(default, skip_serializing_if = "RotationGate::is_default")]
        rotation_gate: RotationGate,
    },
    Seq {
        id: String,
        children: Vec<CompNode>,
    },
    Par {
        id: String,
        children: Vec<CompNode>,
    },
    Repeat {
        id: String,
        count: SymExpr,
        #[serde(default)]
        pebble: Option<PebbleSpec>,
        body: Box<CompNode>,
    },
    Ctrl {
        id: String,
        controls: Vec<CtrlPin>,
        body: Box<CompNode>,
    },
    Adj {
        id: String,
        body: Box<CompNode>,
    },
}

/// Top-level canonical `CompPlanIR` request (`forshor.comp_plan/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompPlanIR {
    pub schema: String,
    pub plan_id: String,
    pub algorithm: String,
    pub allow_torus_encoding: bool,
    pub toffoli_to_t: u64,
    pub rotation_pricing: RotationPricingMode,
    pub rot_eps_num: String,
    pub rot_eps_den: String,
    #[serde(default)]
    pub env: BTreeMap<String, i64>,
    pub claimed_assurance: AssuranceGrade,
    pub root: CompNode,
}

/// Provenance record for every inter-stage encoding coercion checked via Verus `coercion_edge_tier`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoercionEdgeRecord {
    pub seq_id: String,
    pub from_node: String,
    pub to_node: String,
    pub from_encoding_code: u8,
    pub to_encoding_code: u8,
    pub tier: u8,
}

/// Verified compiled output of `forshor_cost::comp_plan::compile_comp_plan(&CompPlanIR)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompPlanReport {
    pub schema: String,
    pub plan_id: String,
    pub algorithm: String,
    pub plan_sha256: String,
    pub ordered_control_digest: String,
    pub leaf_count: u64,
    pub max_coercion_tier: u8,
    pub coercion_edges: Vec<CoercionEdgeRecord>,
    pub compiled_ty: SubroutineTy,
    pub sym_cost_folded: SymCostSpec,
    pub toffoli_to_t: u64,
    pub t_arith: u128,
    pub rotation_price: RotationPriceResult,
    pub t_total_upper: u128,
    pub qt_arith: u128,
    pub qt_total_upper: u128,
    pub metric_bases: MetricBasisVec,
    pub aggregate_cost_basis: CostBasis,
    pub assurance_grade: AssuranceGrade,
    pub max_assurance: AssuranceGrade,
    pub used_fallback: bool,
    pub c_post: String,
}
