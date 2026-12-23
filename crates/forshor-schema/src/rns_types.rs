//! Layer-0 Algebraic Type-Compatibility & RNS / Lookup / Phase-Fixup / ModDiv / Torus
//! declarative schema types (`forshor.subroutine.*`, `forshor.task.rns_modexp/v1`,
//! `forshor.verify.f2_phase_trace/v1`) plus strict fail-closed JSON extraction helpers.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), zero floating-point arithmetic, strict
//! `#[serde(deny_unknown_fields)]` on every request type.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::envelope::{AssuranceGrade, CostBasis, Refusal, RefusalClass};

pub const LOOKUP_ANF_SCHEMA: &str = "forshor.subroutine.lookup_anf/v1";
pub const PHASE_FIXUP_SCHEMA: &str = "forshor.subroutine.phase_fixup/v1";
pub const INT_DIV_SCHEMA: &str = "forshor.subroutine.int_div/v1";
pub const DYADIC_TORUS_SCHEMA: &str = "forshor.subroutine.dyadic_torus/v1";
pub const F2_PHASE_TRACE_SCHEMA: &str = "forshor.verify.f2_phase_trace/v1";
pub const RNS_MODEXP_SCHEMA: &str = "forshor.task.rns_modexp/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TorusRandomizer {
    FixedUnit,
    FreshRandomUnit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OffsetBiasMode {
    CenteredUnsigned,
    MeanShiftedUnsigned,
}

impl OffsetBiasMode {
    pub fn parse_code(s: &str) -> Option<Self> {
        match s {
            "centered_unsigned" => Some(Self::CenteredUnsigned),
            "mean_shifted_unsigned" => Some(Self::MeanShiftedUnsigned),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum RegisterEncoding {
    Unsigned { width: u64 },
    Signed2C { width: u64 },
    CanonicalMod { modulus_bits: u64 },
    OffsetUnsigned { width: u64, modulus_bits: u64, bias_mode: OffsetBiasMode },
    LazyBounded { width: u64, modulus_bits: u64, max_multiple: u64 },
    CosetPadded { width: u64, pad_bits: u64 },
    DyadicTorus { frac_bits: u64, mask_bits: u64, randomizer: TorusRandomizer },
    TrimmedUnsigned { ell: u64, width: u64 },
}

impl RegisterEncoding {
    pub fn code(self) -> u8 {
        match self {
            Self::Unsigned { .. } => 0,
            Self::Signed2C { .. } => 1,
            Self::CanonicalMod { .. } => 2,
            Self::OffsetUnsigned { .. } => 3,
            Self::LazyBounded { .. } => 4,
            Self::CosetPadded { .. } => 5,
            Self::DyadicTorus { .. } => 6,
            Self::TrimmedUnsigned { .. } => 7,
        }
    }

    pub fn checked_width(self) -> Result<u64, Refusal> {
        let w = match self {
            Self::Unsigned { width } => Some(width),
            Self::Signed2C { width } => Some(width),
            Self::CanonicalMod { modulus_bits } => Some(modulus_bits),
            Self::OffsetUnsigned { width, .. } => Some(width),
            Self::LazyBounded { width, .. } => Some(width),
            Self::CosetPadded { width, pad_bits } => width.checked_add(pad_bits),
            Self::DyadicTorus { frac_bits, .. } => Some(frac_bits),
            Self::TrimmedUnsigned { width, .. } => Some(width),
        };
        w.ok_or_else(|| {
            Refusal::new(
                "E:rns-limit",
                RefusalClass::Limit,
                "RegisterEncoding bit-width overflow",
            )
        })
    }

    pub fn width(self) -> u64 {
        self.checked_width().unwrap_or(u64::MAX)
    }

    pub fn is_fixed_torus(self) -> bool {
        matches!(
            self,
            Self::DyadicTorus {
                randomizer: TorusRandomizer::FixedUnit,
                ..
            }
        )
    }

    pub fn is_dyadic_torus(self) -> bool {
        matches!(self, Self::DyadicTorus { .. })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PhaseVerifierKind {
    None,
    Gf2Linear,
    F2SymbolicAll2M,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContextAlgebra {
    pub supports_coherent_control: bool,
    pub global_phase_exact: bool,
    pub supports_adjoint: bool,
    pub uses_midcircuit_mx: bool,
    pub phase_verifier: PhaseVerifierKind,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CliffordCounts {
    pub clifford_1q: u128,
    pub clifford_2q: u128,
    pub meas_count: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TermCostBases {
    pub and_basis: CostBasis,
    pub clifford_2q_basis: CostBasis,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SymbolicResourceReport {
    pub schema: String,
    pub provider_id: String,
    pub variant: String,
    pub formula: String,
    pub formula_sha256: String,
    pub input_encoding: RegisterEncoding,
    pub output_encoding: RegisterEncoding,
    pub context: ContextAlgebra,
    pub and_count: u128,
    pub toffoli_count: u128,
    pub t_exact_from_nonclifford: u128,
    pub rotation_count: u128,
    pub cliffords: CliffordCounts,
    pub term_bases: TermCostBases,
    pub live_q: u64,
    pub disjoint_q: u64,
    pub ancilla_clean_q: u64,
    pub ancilla_borrowed_q: u64,
    pub cost_basis: CostBasis,
    pub max_assurance: AssuranceGrade,
    pub assurance_grade: AssuranceGrade,
    pub used_fallback: bool,
    pub c_post: String,
    pub notes: Vec<String>,
}

fn default_arith_err_num() -> String {
    "0".to_string()
}

fn default_arith_err_den() -> String {
    "1".to_string()
}

/// Strongly typed return contract for `RnsModExpProvider` (eliminating fragile
/// untyped JSON string-key lookups across modular-exponentiation providers).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RnsModExpReport {
    pub provider_id: String,
    pub mode: String,
    pub formula_sha256: String,
    pub n: u64,
    pub s: u64,
    pub m_e: u64,
    pub ell: u64,
    pub base_count: u64,
    pub live_q: u64,
    pub disjoint_q: u64,
    pub per_shot_toffolis: u128,
    pub per_shot_t_4t: u128,
    pub require_coherent_control: bool,
    pub uses_midcircuit_mx: bool,
    pub include_eq_a5: bool,
    pub used_fallback: bool,
    #[serde(default)]
    pub acc_variant: String,
    #[serde(default = "default_arith_err_num")]
    pub arith_err_num: String,
    #[serde(default = "default_arith_err_den")]
    pub arith_err_den: String,
    pub cost_basis: CostBasis,
    pub assurance_grade: AssuranceGrade,
    pub max_assurance: AssuranceGrade,
    pub raw_json: Value,
}

/// Opt-in lookup backend selector usable standalone or injected into modular arithmetic plans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LookupBackendChoice {
    Default,
    UnaryShared,
    RollingAnf,
    BilinearAnf,
    PackedZeroTail,
    SelectSwap,
}

impl LookupBackendChoice {
    pub fn parse_code(s: &str) -> Option<Self> {
        match s {
            "default" => Some(Self::Default),
            "unary_shared" => Some(Self::UnaryShared),
            "rolling_anf" => Some(Self::RollingAnf),
            "bilinear_anf" => Some(Self::BilinearAnf),
            "packed_zero_tail" => Some(Self::PackedZeroTail),
            "select_swap" => Some(Self::SelectSwap),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::UnaryShared => "unary_shared",
            Self::RollingAnf => "rolling_anf",
            Self::BilinearAnf => "bilinear_anf",
            Self::PackedZeroTail => "packed_zero_tail",
            Self::SelectSwap => "select_swap",
        }
    }
}

/// Opt-in Boolean phase-fixup selector usable standalone or injected into modular arithmetic plans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PhaseFixupChoice {
    Default,
    SplitAnf,
    HalfDfs,
    UniversalCz,
    BenchSqrtPhase,
}

impl PhaseFixupChoice {
    pub fn parse_code(s: &str) -> Option<Self> {
        match s {
            "default" => Some(Self::Default),
            "split_anf" => Some(Self::SplitAnf),
            "half_dfs" => Some(Self::HalfDfs),
            "universal_cz" => Some(Self::UniversalCz),
            "bench_sqrt_phase" => Some(Self::BenchSqrtPhase),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::SplitAnf => "split_anf",
            Self::HalfDfs => "half_dfs",
            Self::UniversalCz => "universal_cz",
            Self::BenchSqrtPhase => "bench_sqrt_phase",
        }
    }
}

/// Opt-in modular divider selector usable standalone or injected into modular arithmetic plans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ModDivChoice {
    Default,
    TrimmedBinaryLongDiv,
    NonRestoringCtz,
}

impl ModDivChoice {
    pub fn parse_code(s: &str) -> Option<Self> {
        match s {
            "default" => Some(Self::Default),
            "trimmed_binary_long_div" => Some(Self::TrimmedBinaryLongDiv),
            "non_restoring_ctz" => Some(Self::NonRestoringCtz),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::TrimmedBinaryLongDiv => "trimmed_binary_long_div",
            Self::NonRestoringCtz => "non_restoring_ctz",
        }
    }
}

/// Opt-in output accumulator selector usable standalone or injected into modular arithmetic plans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OutputAccChoice {
    CanonicalModN,
    TruncatedCrt,
    DyadicTorusFixed,
    DyadicTorusRandomUnit,
}

impl OutputAccChoice {
    pub fn parse_code(s: &str) -> Option<Self> {
        match s {
            "canonical_mod_n" => Some(Self::CanonicalModN),
            "truncated_crt" => Some(Self::TruncatedCrt),
            "dyadic_torus_fixed" => Some(Self::DyadicTorusFixed),
            "dyadic_torus_random_unit" => Some(Self::DyadicTorusRandomUnit),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::CanonicalModN => "canonical_mod_n",
            Self::TruncatedCrt => "truncated_crt",
            Self::DyadicTorusFixed => "dyadic_torus_fixed",
            Self::DyadicTorusRandomUnit => "dyadic_torus_random_unit",
        }
    }
}

// ============================================================================
// Strict Fail-Closed JSON Extraction Helpers (Zero Silent `.unwrap_or(...)`!)
// ============================================================================

pub fn strict_reject_unknown_keys(
    obj: &Map<String, Value>,
    allowed: &[&str],
    ctx: &str,
) -> Result<(), Refusal> {
    for k in obj.keys() {
        if !allowed.contains(&k.as_str()) {
            return Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!("unknown field `{k}` in {ctx}"),
            ));
        }
    }
    Ok(())
}

pub fn strict_opt_schema(
    obj: &Map<String, Value>,
    expected: &str,
    ctx: &str,
) -> Result<(), Refusal> {
    if let Some(sv) = obj.get("schema") {
        let s = sv.as_str().ok_or_else(|| {
            Refusal::new(
                "E:parse-type-error",
                RefusalClass::Rejection,
                format!("`schema` in {ctx} must be a string"),
            )
        })?;
        if s != expected {
            return Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!("unsupported `schema` in {ctx}: expected {expected:?}, got {s:?}"),
            ));
        }
    }
    Ok(())
}

pub fn strict_req_u64(obj: &Map<String, Value>, key: &str, ctx: &str) -> Result<u64, Refusal> {
    match obj.get(key) {
        None => Err(Refusal::new(
            "E:parse-missing-field",
            RefusalClass::Rejection,
            format!("missing required integer field `{key}` in {ctx}"),
        )),
        Some(v) => v.as_u64().ok_or_else(|| {
            Refusal::new(
                "E:parse-type-error",
                RefusalClass::Rejection,
                format!("field `{key}` in {ctx} must be an unsigned 64-bit integer"),
            )
        }),
    }
}

pub fn strict_opt_u64(
    obj: &Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<Option<u64>, Refusal> {
    match obj.get(key) {
        None => Ok(None),
        Some(v) => v.as_u64().map(Some).ok_or_else(|| {
            Refusal::new(
                "E:parse-type-error",
                RefusalClass::Rejection,
                format!("field `{key}` in {ctx} must be an unsigned 64-bit integer"),
            )
        }),
    }
}

pub fn strict_opt_u64_or(
    obj: &Map<String, Value>,
    key: &str,
    default: u64,
    ctx: &str,
) -> Result<u64, Refusal> {
    Ok(strict_opt_u64(obj, key, ctx)?.unwrap_or(default))
}

pub fn strict_opt_bool_or(
    obj: &Map<String, Value>,
    key: &str,
    default: bool,
    ctx: &str,
) -> Result<bool, Refusal> {
    match obj.get(key) {
        None => Ok(default),
        Some(v) => v.as_bool().ok_or_else(|| {
            Refusal::new(
                "E:parse-type-error",
                RefusalClass::Rejection,
                format!("field `{key}` in {ctx} must be a boolean"),
            )
        }),
    }
}

pub fn strict_opt_str<'a>(
    obj: &'a Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<Option<&'a str>, Refusal> {
    match obj.get(key) {
        None => Ok(None),
        Some(v) => v.as_str().map(Some).ok_or_else(|| {
            Refusal::new(
                "E:parse-type-error",
                RefusalClass::Rejection,
                format!("field `{key}` in {ctx} must be a string"),
            )
        }),
    }
}

pub fn strict_req_str<'a>(
    obj: &'a Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<&'a str, Refusal> {
    match obj.get(key) {
        None => Err(Refusal::new(
            "E:parse-missing-field",
            RefusalClass::Rejection,
            format!("missing required string field `{key}` in {ctx}"),
        )),
        Some(v) => v.as_str().ok_or_else(|| {
            Refusal::new(
                "E:parse-type-error",
                RefusalClass::Rejection,
                format!("field `{key}` in {ctx} must be a string"),
            )
        }),
    }
}

pub fn strict_opt_u64_vec(
    obj: &Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<Option<Vec<u64>>, Refusal> {
    match obj.get(key) {
        None => Ok(None),
        Some(v) => {
            let arr = v.as_array().ok_or_else(|| {
                Refusal::new(
                    "E:parse-type-error",
                    RefusalClass::Rejection,
                    format!("field `{key}` in {ctx} must be an array of unsigned integers"),
                )
            })?;
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                let n = item.as_u64().ok_or_else(|| {
                    Refusal::new(
                        "E:parse-type-error",
                        RefusalClass::Rejection,
                        format!("elements of `{key}` in {ctx} must be unsigned 64-bit integers"),
                    )
                })?;
                out.push(n);
            }
            Ok(Some(out))
        }
    }
}

pub fn strict_parse_assurance(
    obj: &Map<String, Value>,
    default: AssuranceGrade,
    ctx: &str,
) -> Result<AssuranceGrade, Refusal> {
    match strict_opt_str(obj, "claimed_assurance", ctx)? {
        None => Ok(default),
        Some("S0") => Ok(AssuranceGrade::S0),
        Some("S1") => Ok(AssuranceGrade::S1),
        Some("S2") => Ok(AssuranceGrade::S2),
        Some("S3") => Ok(AssuranceGrade::S3),
        Some("S4") => Ok(AssuranceGrade::S4),
        Some("S5") => Ok(AssuranceGrade::S5),
        Some(other) => Err(Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            format!("invalid claimed_assurance `{other}` in {ctx}"),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn rns_modexp_report_serde_backwards_compat() {
        let legacy = json!({
            "provider_id": "forshor/rns-modexp@1.0.0",
            "mode": "symbolic",
            "formula_sha256": "00",
            "n": 4,
            "s": 1,
            "m_e": 8,
            "ell": 20,
            "base_count": 2,
            "live_q": 100,
            "disjoint_q": 120,
            "per_shot_toffolis": 1000,
            "per_shot_t_4t": 4000,
            "require_coherent_control": false,
            "uses_midcircuit_mx": true,
            "include_eq_a5": false,
            "used_fallback": false,
            "cost_basis": "BOUND",
            "assurance_grade": "S5",
            "max_assurance": "S5",
            "raw_json": {}
        });
        let rep: RnsModExpReport = serde_json::from_value(legacy).expect("legacy receipt must deserialize");
        assert_eq!(rep.acc_variant, "");
        assert_eq!(rep.arith_err_num, "0");
        assert_eq!(rep.arith_err_den, "1");
    }
}
