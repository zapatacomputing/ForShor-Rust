//! Layer 0 canonical declarative search-space IR for the ForShor-Rust
//! order-finding, PhaseProduct, PhaseTripleProduct, and compositional-plan harness.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), zero floating-point arithmetic in
//! admissibility checks, fail-closed parsing rejecting unknown/conflicting keys.
#![forbid(unsafe_code)]

pub mod adder_choice;
pub mod anf_lookup;
pub mod budget;
pub mod circuit_ir;
pub mod comp_plan;
pub mod cost;
pub mod design_tree;
pub mod envelope;
pub mod expander_cert;
pub mod geometry;
pub mod ingress;
pub mod ip_modmul;
pub mod mb_linear_qft;
pub mod merged_window;
pub mod pebble;
pub mod rational;
pub mod rns_types;
pub mod rotation_pricing;
pub mod sampler;
pub mod subroutine_ir;
pub mod subroutine_ty;
pub mod toffoli;
pub mod windowed;

pub use adder_choice::{AdderChoice, PricedAdder};
pub use anf_lookup::*;
pub use budget::{BudgetRule, ErrorUnit, PrimitiveAtlas, Weight};
pub use expander_cert::*;
pub use ip_modmul::*;
pub use mb_linear_qft::*;
pub use merged_window::*;
pub use rational::Rational;
pub use circuit_ir::{
    compute_circuit_ir_sha256, CircuitIr, QuantumOpIr, QuantumOpKind, CIRCUIT_IR_SCHEMA,
};

pub use comp_plan::{
    CoercionEdgeRecord, CompNode, CompPlanIR, CompPlanReport, CtrlPin, PebbleSpec, RotationGate,
    SymCostSpec, SymExpr, WireBinding, COMP_PLAN_SCHEMA,
};
pub use envelope::{
    AssuranceGrade, BoardMetadata, CostBasis, EnvelopeRefusal, EnvelopeV2, GadgetBudgetSpec,
    GadgetDagRequest, GadgetNodeSpec, GadgetOp, ProvenanceTag, Refusal, RefusalClass, RefusalObject, VerdictClass, WireRole,
    WireSpec, ENVELOPE_V2_SCHEMA, GADGET_DAG_SCHEMA, PROFILE_V2,
};
pub use geometry::{
    board_base, board_modulus_for_n, GeometryError, OrderFindingGeometry, MAX_EXPONENT_BITS,
    MAX_FF_J, MAX_INT_TOKEN_DIGITS, MAX_N, MAX_RATIONAL_CHARS, MAX_ROOT_WIDTH, MAX_SHIFT_BITS,
    MIN_N, PRIMARY_N,
};
pub use ingress::{
    check_schema_version_value, pre_scan_json_object,
    pre_scan_json_object_allow_display_floats, MAX_FRAME_BYTES,
    SUPPORTED_SCHEMA_VERSION,
};
pub use rns_types::{
    strict_opt_bool_or, strict_opt_schema, strict_opt_str, strict_opt_u64, strict_opt_u64_or,
    strict_opt_u64_vec, strict_parse_assurance, strict_reject_unknown_keys, strict_req_str,
    strict_req_u64, CliffordCounts, ContextAlgebra, LookupBackendChoice, ModDivChoice,
    OffsetBiasMode, OutputAccChoice, PhaseFixupChoice, PhaseVerifierKind, RegisterEncoding,
    RnsModExpReport, SymbolicResourceReport, TermCostBases, TorusRandomizer, DYADIC_TORUS_SCHEMA,
    F2_PHASE_TRACE_SCHEMA, INT_DIV_SCHEMA, LOOKUP_ANF_SCHEMA, PHASE_FIXUP_SCHEMA,
    RNS_MODEXP_SCHEMA,
};
pub use rotation_pricing::{
    ceil_log2_inv, certified_pp_bundle_lower_bound_milli, constructive_bound_t_per_rot, log2_upper,
    lookup_approved_pp_class_bundle, lookup_sampled_mean, parse_sampled_mean_table, pi_upper,
    price_mixed_site, price_rotations, price_rotations_seeded, price_rotations_sited,
    rounding_bound_per_site, ross_selinger_t_per_rot, sampled_mean_t, ApprovedPpClassBundle,
    BigRat, RotationMode, RotationPriceResult, RotationPricingMode, SampledMean, SampledMeanRow,
    SeededSitePrice, APPROVED_PP_CLASS_BUNDLES, SAMPLED_MEAN_SCHEMA, SAMPLED_MEAN_TABLE_JSON,
};
pub use sampler::{
    draw_bits_for, klmpp_mixed_row, klmpp_mixed_rows, lookup_draw_bits, lookup_klmpp_mixed,
    parse_klmpp_mixed_table, try_draw_bits_for, KlmppMixedRow, SamplerDecl, SamplerKind,
    SeedPolicy, KLMPP_MIXED_SCHEMA, KLMPP_MIXED_TABLE_JSON,
};
pub use subroutine_ir::*;
pub use subroutine_ty::{
    AncillaDiscipline, AssuranceCert, CostAlgebra, ErrorChannel, ErrorScope, ExactRat,
    MetricBasis, MetricBasisVec, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy,
    WirePolarity,
};

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde_json::{json, Value};

pub const MAX_REGISTERS: usize = 64;
pub const MAX_TOTAL_ROUNDS: u64 = 1 << 20;
pub const MAX_CATALYTIC_ROUNDS: u64 = 65_536;

/// How an order-finding run ends after its last controlled multiplication.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tail {
    Split,
    Feedback,
    // A separate unconditional-word circuit uses the existing exponent bits.
    External,
}

/// Participant-selectable readout topology over `d >= 1` exponent registers.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "readout", rename_all = "snake_case", deny_unknown_fields)]
pub enum ReadoutTopology {
    /// Coherent tensor-product readout: `⊗_j IQFT_{m_j}`, `M` active exponent wires, `0` feedback.
    Coherent,
    /// Block-sequential semiclassical readout: `control_wires` recycled wires (`1..=d`, default `1`),
    /// descending intra-register order, `M - d` intra-register feedback rotations, zero cross-register feedback.
    SemiclassicalSequential { control_wires: u64 },
    /// Open challenger search space: participant-supplied interleaving schedule `round_order`
    /// of `(reg_id, bit_pos)` pairs, verified in Verus (`method_rules::verify_interleaved_schedule`)
    /// to be an exact bijection with strictly descending intra-register bit order.
    SemiclassicalInterleaved {
        control_wires: u64,
        round_order: Vec<(u32, u32)>,
    },
}

/// Multi-register exponent & readout specification replacing scalar `rounds: u64`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExponentSpec {
    pub widths: Vec<u64>,
    pub readout: ReadoutTopology,
}

impl ExponentSpec {
    /// Backwards-compatible 1-register constructor matching legacy `"rounds": m`.
    pub fn single(rounds: u64, measured: bool) -> Result<Self, String> {
        Self::new(
            vec![rounds],
            if measured {
                ReadoutTopology::SemiclassicalSequential { control_wires: 1 }
            } else {
                ReadoutTopology::Coherent
            },
        )
    }

    pub fn new(widths: Vec<u64>, readout: ReadoutTopology) -> Result<Self, String> {
        if widths.is_empty() || widths.len() > MAX_REGISTERS {
            return Err("invalid_exponents".into());
        }
        let mut total = 0u64;
        for &w in &widths {
            if w == 0 || w > MAX_TOTAL_ROUNDS {
                return Err("invalid_exponents".into());
            }
            total = total.checked_add(w).ok_or("invalid_exponents")?;
        }
        if total == 0 || total > MAX_TOTAL_ROUNDS {
            return Err("invalid_exponents".into());
        }
        let d = widths.len() as u64;
        match &readout {
            ReadoutTopology::Coherent => (),
            ReadoutTopology::SemiclassicalSequential { control_wires } => {
                if *control_wires == 0 || *control_wires > d {
                    return Err("invalid_control_wires".into());
                }
            }
            ReadoutTopology::SemiclassicalInterleaved {
                control_wires,
                round_order,
            } => {
                if *control_wires == 0 || *control_wires > d {
                    return Err("invalid_control_wires".into());
                }
                if round_order.len() as u64 != total {
                    return Err("noncausal_interleaving".into());
                }
            }
        }
        Ok(Self { widths, readout })
    }

    pub fn total_rounds(&self) -> u64 {
        self.widths.iter().copied().sum()
    }

    pub fn num_registers(&self) -> usize {
        self.widths.len()
    }

    pub fn max_width(&self) -> u64 {
        self.widths.iter().copied().max().unwrap_or(0)
    }

    pub fn is_measured(&self) -> bool {
        !matches!(self.readout, ReadoutTopology::Coherent)
    }

    pub fn control_wires(&self) -> u64 {
        match self.readout {
            ReadoutTopology::Coherent => self.total_rounds(),
            ReadoutTopology::SemiclassicalSequential { control_wires }
            | ReadoutTopology::SemiclassicalInterleaved { control_wires, .. } => control_wires,
        }
    }

    /// Exact intra-register causal feedback count: `M - d` when measured, `0` when coherent.
    /// Cross-register feedback is always zero across independent exponent registers.
    pub fn feedback_rotations(&self) -> u64 {
        if self.is_measured() {
            self.total_rounds() - (self.widths.len() as u64)
        } else {
            0
        }
    }

    pub fn readout_mode_name(&self) -> &'static str {
        match self.readout {
            ReadoutTopology::Coherent => "coherent",
            ReadoutTopology::SemiclassicalSequential { .. } => "semiclassical_sequential",
            ReadoutTopology::SemiclassicalInterleaved { .. } => "semiclassical_interleaved",
        }
    }

    /// Canonical flat round sequence `(reg_id, bit_pos)` for sequential or interleaved schedules.
    pub fn round_sequence(&self, descending: bool) -> Vec<(u32, u32)> {
        match &self.readout {
            ReadoutTopology::SemiclassicalInterleaved { round_order, .. } => round_order.clone(),
            ReadoutTopology::Coherent | ReadoutTopology::SemiclassicalSequential { .. } => {
                let mut out = Vec::with_capacity(self.total_rounds() as usize);
                for (r, &w) in self.widths.iter().enumerate() {
                    for p in 0..w {
                        let bit = if descending { w - 1 - p } else { p };
                        out.push((r as u32, bit as u32));
                    }
                }
                out
            }
        }
    }

    pub fn to_manifest(&self) -> Value {
        json!({
            "widths": self.widths,
            "num_registers": self.widths.len(),
            "total_rounds": self.total_rounds(),
            "readout_mode": self.readout_mode_name(),
            "control_wires": self.control_wires(),
            "feedback_rotations": self.feedback_rotations(),
            "cross_register_feedback": 0,
        })
    }
}

/// Parse an exact positive unsigned integer from JSON number or canonical decimal string.
pub fn parse_positive_u64(v: &Value) -> Result<u64, String> {
    if let Some(n) = v.as_u64() {
        if n > 0 {
            return Ok(n);
        }
        return Err("expected positive integer".into());
    }
    if let Some(s) = v.as_str() {
        if s.is_empty() || s.starts_with('0') || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err("expected canonical positive decimal".into());
        }
        let n = s.parse::<u64>().map_err(|_| "integer range")?;
        if n > 0 {
            return Ok(n);
        }
    }
    Err("expected positive integer".into())
}

/// Parse a non-negative `u32` strictly from a JSON integer.
pub fn parse_nonneg_u32(v: &Value) -> Result<u32, String> {
    v.as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| "expected unsigned 32-bit integer".into())
}

/// Parse an exact positive `BigUint` from JSON number or canonical decimal string.
pub fn parse_positive_biguint(v: &Value, max_digits: usize) -> Result<BigUint, String> {
    let text = if v.is_number() {
        v.to_string()
    } else if let Some(s) = v.as_str() {
        s.to_owned()
    } else {
        return Err("expected positive integer".into());
    };
    if text.is_empty()
        || text.len() > max_digits
        || text.starts_with('0')
        || !text.bytes().all(|b| b.is_ascii_digit())
    {
        return Err("invalid positive integer".into());
    }
    text.parse::<BigUint>()
        .map_err(|_| "invalid positive integer".into())
}

/// Parse `ExponentSpec` from an object that supplies either `"rounds"` OR `"exponents"`,
/// plus optional `"readout_mode"`, `"control_wires"`, and `"round_order"`.
pub fn parse_exponent_spec(
    obj: &serde_json::Map<String, Value>,
    measured: bool,
) -> Result<ExponentSpec, String> {
    let has_rounds = obj.contains_key("rounds");
    let has_exponents = obj.contains_key("exponents");
    if has_rounds && has_exponents {
        return Err("conflicting_exponents".into());
    }
    let widths = if has_exponents {
        let arr = obj["exponents"].as_array().ok_or("invalid_exponents")?;
        if arr.is_empty() || arr.len() > MAX_REGISTERS {
            return Err("invalid_exponents".into());
        }
        arr.iter()
            .map(|v| parse_positive_u64(v).map_err(|_| "invalid_exponents".to_string()))
            .collect::<Result<Vec<_>, _>>()?
    } else if has_rounds {
        vec![parse_positive_u64(&obj["rounds"]).map_err(|_| "invalid_exponents")?]
    } else {
        return Err("invalid_exponents".into());
    };

    let mut total = 0u64;
    for &w in &widths {
        if w == 0 || w > MAX_TOTAL_ROUNDS {
            return Err("invalid_exponents".into());
        }
        total = total.checked_add(w).ok_or("invalid_exponents")?;
    }
    if total == 0 || total > MAX_TOTAL_ROUNDS {
        return Err("invalid_exponents".into());
    }

    let mode = match obj.get("readout_mode") {
        None => {
            if measured {
                "semiclassical_sequential"
            } else {
                "coherent"
            }
        }
        Some(v) => v.as_str().ok_or("invalid_readout_mode")?,
    };
    if !measured && mode != "coherent" {
        return Err("invalid_readout_mode".into());
    }
    if measured && mode == "coherent" {
        return Err("invalid_readout_mode".into());
    }

    let readout = match mode {
        "coherent" => {
            if obj.contains_key("round_order") {
                return Err("noncausal_interleaving".into());
            }
            if let Some(cw) = obj.get("control_wires") {
                let wires = parse_positive_u64(cw).map_err(|_| "invalid_control_wires")?;
                if wires != total {
                    return Err("invalid_control_wires".into());
                }
            }
            ReadoutTopology::Coherent
        }
        "semiclassical_sequential" => {
            if obj.contains_key("round_order") {
                return Err("noncausal_interleaving".into());
            }
            let control_wires = match obj.get("control_wires") {
                Some(cw) => parse_positive_u64(cw).map_err(|_| "invalid_control_wires")?,
                None => 1,
            };
            ReadoutTopology::SemiclassicalSequential { control_wires }
        }
        "semiclassical_interleaved" => {
            let control_wires = match obj.get("control_wires") {
                Some(cw) => parse_positive_u64(cw).map_err(|_| "invalid_control_wires")?,
                None => 1,
            };
            let arr = obj
                .get("round_order")
                .and_then(Value::as_array)
                .ok_or("noncausal_interleaving")?;
            let mut round_order = Vec::with_capacity(arr.len());
            for item in arr {
                let pair = item
                    .as_array()
                    .filter(|p| p.len() == 2)
                    .ok_or("noncausal_interleaving")?;
                let r = parse_nonneg_u32(&pair[0]).map_err(|_| "noncausal_interleaving")?;
                let b = parse_nonneg_u32(&pair[1]).map_err(|_| "noncausal_interleaving")?;
                round_order.push((r, b));
            }
            ReadoutTopology::SemiclassicalInterleaved {
                control_wires,
                round_order,
            }
        }
        _ => return Err("invalid_readout_mode".into()),
    };

    ExponentSpec::new(widths, readout)
}

/// One generator term `base^{±x_j}` inside a multi-generator modular exponentiation schedule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratorTerm {
    pub base: BigUint,
    pub width: u64,
    pub invert: bool,
}

/// Multi-generator modular multiplication schedule `∏_j base_j^{±x_j} mod modulus`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratorSchedule {
    pub modulus: BigUint,
    pub terms: Vec<GeneratorTerm>,
}

impl GeneratorSchedule {
    pub fn new(modulus: BigUint, terms: Vec<GeneratorTerm>) -> Result<Self, String> {
        let bits = modulus.bits();
        let max_bits = crate::geometry::limits::MAX_MODULUS_BITS;
        if !(2..=max_bits).contains(&bits) || !modulus.bit(0) {
            return Err(format!("modulus must be odd, greater than 2, and at most {max_bits} bits"));
        }
        if terms.is_empty() || terms.len() > MAX_REGISTERS {
            return Err("invalid_bases".into());
        }
        let mut total = 0u64;
        for term in &terms {
            if term.width == 0 || term.width > MAX_TOTAL_ROUNDS {
                return Err("invalid_exponents".into());
            }
            total = total.checked_add(term.width).ok_or("invalid_exponents")?;
            if term.base <= BigUint::one() || term.base >= modulus {
                return Err("base must satisfy 1 < base < modulus".into());
            }
            if term.base.modinv(&modulus).is_none() {
                return Err("base must be a unit modulo modulus (gcd = 1)".into());
            }
        }
        if total == 0 || total > MAX_TOTAL_ROUNDS {
            return Err("invalid_exponents".into());
        }
        Ok(Self { modulus, terms })
    }

    pub fn widths(&self) -> Vec<u64> {
        self.terms.iter().map(|t| t.width).collect()
    }

    pub fn total_rounds(&self) -> u64 {
        self.terms.iter().map(|t| t.width).sum()
    }

    /// Stream effective per-round multipliers `(reg_id, bit, c, inv, k1, k5)` in O(1) RAM
    /// without materializing a `Vec` of `total_rounds` BigUints (prevents 2.1 GB heap DoS).
    pub fn stream_multipliers<F>(&self, mut visit: F) -> Result<(), String>
    where
        F: FnMut(usize, u64, &BigUint, &BigUint, &BigUint, &BigUint) -> Result<(), String>,
    {
        let unit = &self.modulus + 1u32;
        for (reg_id, term) in self.terms.iter().enumerate() {
            let inv0 = term
                .base
                .modinv(&self.modulus)
                .ok_or("noninvertible base")?;
            let (mut c, mut inv) = if term.invert {
                (inv0, term.base.clone())
            } else {
                (term.base.clone(), inv0)
            };
            for bit in 0..term.width {
                if c.is_zero()
                    || c >= self.modulus
                    || inv >= self.modulus
                    || !((&c * &inv) % &self.modulus).is_one()
                {
                    return Err(format!("invalid multiplier at reg {reg_id} bit {bit}"));
                }
                let k1 = &c - 1u32;
                let k5 = (&unit - &inv) % &self.modulus;
                visit(reg_id, bit, &c, &inv, &k1, &k5)?;
                if bit + 1 < term.width {
                    c = (&c * &c) % &self.modulus;
                    inv = (&inv * &inv) % &self.modulus;
                }
            }
        }
        Ok(())
    }

    pub fn round_multipliers(&self) -> Result<Vec<(usize, u64, BigUint, BigUint, BigUint, BigUint)>, String> {
        let total = self.total_rounds();
        if total > MAX_CATALYTIC_ROUNDS {
            return Err("schedule_round_materialization_limit".into());
        }
        let mut out = Vec::with_capacity(total as usize);
        self.stream_multipliers(|reg_id, bit, c, inv, k1, k5| {
            out.push((reg_id, bit, c.clone(), inv.clone(), k1.clone(), k5.clone()));
            Ok(())
        })?;
        Ok(out)
    }
}

/// Parse `"bases": [{"base": ..., "width": ..., "invert": bool}, ...]` strictly (unknown keys refused).
pub fn parse_bases(modulus: BigUint, value: &Value) -> Result<GeneratorSchedule, String> {
    let arr = value.as_array().ok_or("invalid_bases")?;
    if arr.is_empty() || arr.len() > MAX_REGISTERS {
        return Err("invalid_bases".into());
    }
    let mut terms = Vec::with_capacity(arr.len());
    for entry in arr {
        let obj = entry.as_object().ok_or("invalid_bases")?;
        for k in obj.keys() {
            if !matches!(k.as_str(), "base" | "width" | "invert") {
                return Err("unknown_base_field".into());
            }
        }
        let base = parse_positive_biguint(obj.get("base").ok_or("invalid_bases")?, 2500)?;
        let width = parse_positive_u64(obj.get("width").ok_or("invalid_bases")?)?;
        let invert = match obj.get("invert") {
            None => false,
            Some(Value::Bool(b)) => *b,
            Some(_) => return Err("invalid_base_invert".into()),
        };
        terms.push(GeneratorTerm {
            base,
            width,
            invert,
        });
    }
    GeneratorSchedule::new(modulus, terms)
}

pub use design_tree::{
    Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA, MAX_FOLD_DEPTH, MAX_TREE_NODES,
    MODULE_SLOTS, OVERLAY_FORMS, OVERLAY_SCOPES,
};

/// Resolve a Toom-Cook band's per-operand radices `(kx, ky, kz)` for `PhaseProduct` (`triple = false`)
/// or `PhaseTripleProduct` (`triple = true`).
///
/// Accepts:
///   - `k` alone (`kx = ky = kz = k`),
///   - `kx` and `kz` on `PhaseProduct` (with `k` omitted or equal to `kx = kz` or `max(kx, kz)`),
///   - `kx`, `ky`, and `kz` on `PhaseTripleProduct` (with `k` omitted or equal to `kx = ky = kz` or `max(kx, ky, kz)`).
/// Every radix must lie in `2..=64`.
pub fn resolve_band_radices(
    triple: bool,
    k: Option<u8>,
    kx: Option<u8>,
    ky: Option<u8>,
    kz: Option<u8>,
) -> Result<(u8, u8, u8), &'static str> {
    if !triple && ky.is_some() {
        return Err("radix");
    }
    let (rx, ry, rz) = match (k, kx, ky, kz) {
        (Some(k), None, None, None) => (k, k, k),
        (None, Some(rx), None, Some(rz)) if !triple => (rx, rx, rz),
        (Some(k), Some(rx), None, Some(rz))
            if !triple && ((rx == k && rz == k) || k == rx.max(rz)) =>
        {
            (rx, rx, rz)
        }
        (None, Some(rx), Some(ry), Some(rz)) if triple => (rx, ry, rz),
        (None, Some(rx), None, Some(rz)) if triple => (rx, rx, rz),
        (Some(k), Some(rx), Some(ry), Some(rz))
            if triple && ((rx == k && ry == k && rz == k) || k == rx.max(ry).max(rz)) =>
        {
            (rx, ry, rz)
        }
        (Some(k), Some(rx), None, Some(rz))
            if triple && ((rx == k && rz == k) || k == rx.max(rz)) =>
        {
            (rx, k, rz)
        }
        _ => return Err("radix"),
    };
    if !(2..=64).contains(&rx)
        || !(2..=64).contains(&rz)
        || (triple && !(2..=64).contains(&ry))
    {
        return Err("radix");
    }
    Ok((rx, ry, rz))
}

/// Number of evaluation points for a Toom-Cook band (`kx + kz - 1` on `PhaseProduct`,
/// `kx + ky + kz - 2` on `PhaseTripleProduct`).
pub fn band_expected_points(triple: bool, kx: u8, ky: u8, kz: u8) -> usize {
    if triple {
        usize::from(kx) + usize::from(ky) + usize::from(kz) - 2
    } else {
        usize::from(kx) + usize::from(kz) - 1
    }
}

/// True iff the band's radices are asymmetric (`kx != kz` on `PhaseProduct`, or not all equal on `PhaseTripleProduct`).
pub fn band_is_asymmetric(triple: bool, kx: u8, ky: u8, kz: u8) -> bool {
    if triple {
        !(kx == ky && ky == kz)
    } else {
        kx != kz
    }
}
