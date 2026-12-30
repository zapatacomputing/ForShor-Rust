//! Layer-0 Canonical Fine-Grained Hierarchical Subroutine & Gate-Level IR
//! (`forshor.subroutine_circuit_ir/v2`).
//!
//! Unlike `forshor.circuit_ir/v1` (which carries bill-level summary counters),
//! `SubroutineIr` stores **ZERO** pre-computed `toffoli_and_total`, `rotations_total`,
//! `t_total`, `live_qubits`, or `peak_ancilla_qubits` counters on ANY node or at
//! top-level. Instead, every resource count `(Q_live_peak, Toffoli+AND, T_literal,
//! Rot, T_total)` MUST be independently derived bottom-up from:
//!   - Structural recursion levels (`ToomCookLevel`, `ShaveLevel`) with exact
//!     operand bit-widths and linear evaluation/interpolation ops,
//!   - Order-finding round structure (`step1`–`step5`, `CuccaroAdd`, `GidneyAdd`,
//!     `InPlaceNegate`, `ComparatorStep`, `QftFamily`, `PhaseLeaf`,
//!     `OrderedTwoCtrlModStep`, `SemiclassicalReadout`),
//!   - Explicit matched register allocation / deallocation intervals
//!     (`RegisterAlloc` / `RegisterFree`) over persistent `registers`,
//!   - Exact primitive leaf ops (`Toffoli`, `AndCompute`, `AndUncompute`, `Cnot`,
//!     `TGate`, `RzRotation`, `MidCircuitMeasure`),
//!   - Canonical JSON SHA-256 over the full structural IR.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), 100% float-free integer arithmetic,
//! strict `#[serde(deny_unknown_fields)]`, zero extra crate dependencies.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::circuit_ir::{sha256_hex_pure, write_canonical_json};
pub use crate::circuit_ir::MAX_OP_WIDTH_BITS;
use crate::envelope::{Refusal, RefusalClass};

pub const SUBROUTINE_IR_SCHEMA: &str = "forshor.subroutine_ir/v2";
pub const SUBROUTINE_IR_LEGACY_SCHEMA: &str = "forshor.subroutine_circuit_ir/v2";
pub const MAX_SUBROUTINE_WIDTH_BITS: u64 = MAX_OP_WIDTH_BITS;
pub const MAX_SUBROUTINE_NODES: usize = 262_144;
pub const MAX_SUBROUTINE_LABEL_LEN: usize = 128;
pub const MAX_SUBROUTINE_DEPTH: usize = 128;

pub const ORDERED_CTRL_SENSE_NONE: u8 = 0;
pub const ORDERED_CTRL_SENSE_STANDARD_C0_C1: u8 = 1;
pub const ORDERED_CTRL_SENSE_SWAPPED_C1_C0: u8 = 2;

/// Gate-level operation emitted from a [`crate::design_tree::DesignTree`] (`forshor.subroutine_ir/v2`).
///
/// Generated strictly from the `DesignTree` (output only, never priced from).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum IrOp {
    Toffoli {
        width_bits: u64,
        count: u64,
        #[serde(default)]
        controls: u32,
    },
    AndPair {
        width_bits: u64,
        count: u64,
        #[serde(default)]
        under_coherent_control: bool,
    },
    Rotation {
        width_bits: u64,
        count: u64,
        #[serde(default)]
        group: String,
    },
    Workspace {
        live_q: u64,
        peak_q: u64,
    },
    Measure {
        width_bits: u64,
        count: u64,
        #[serde(default)]
        under_coherent_control: bool,
    },
    OrderedTwoCtrl {
        width_bits: u64,
        ctrl0: u32,
        ctrl1: u32,
        sense: u8,
        ops: Vec<IrOp>,
    },
    Seq {
        ops: Vec<IrOp>,
    },
    Ctrl {
        controls: u32,
        ops: Vec<IrOp>,
    },
    Adj {
        ops: Vec<IrOp>,
    },
    Repeat {
        repeat_count: u64,
        ops: Vec<IrOp>,
    },
    Par {
        branches: Vec<Vec<IrOp>>,
    },
    TreeNode {
        arity: u8,
        frame: u64,
        children: Vec<Vec<IrOp>>,
    },
    WindowStep {
        windows: u64,
        ops: Vec<IrOp>,
    },
    Module {
        slot: String,
        ops: Vec<IrOp>,
    },
    Overlay {
        scope: String,
        form: String,
        ops: Vec<IrOp>,
    },
}

/// Top-level `forshor.subroutine_ir/v2` document emitted from a `DesignTree`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubroutineIrV2 {
    pub schema: String,
    pub ops: Vec<IrOp>,
    pub subroutine_ir_v2_sha256: String,
}

#[derive(Serialize)]
struct SubroutineIrV2HashPayload<'a> {
    ops: &'a [IrOp],
    schema: &'a str,
}

/// Compute canonical SHA-256 over `(schema, ops)` of a [`SubroutineIrV2`].
pub fn compute_subroutine_ir_v2_sha256(ops: &[IrOp]) -> String {
    let payload = SubroutineIrV2HashPayload {
        ops,
        schema: SUBROUTINE_IR_SCHEMA,
    };
    let val = serde_json::to_value(&payload).expect("SubroutineIrV2HashPayload serializes");
    let mut buf = Vec::new();
    write_canonical_json(&val, &mut buf);
    sha256_hex_pure(&buf)
}

impl SubroutineIrV2 {
    pub fn build(ops: Vec<IrOp>) -> Result<Self, Refusal> {
        let sha = compute_subroutine_ir_v2_sha256(&ops);
        let ir = Self {
            schema: SUBROUTINE_IR_SCHEMA.to_string(),
            ops,
            subroutine_ir_v2_sha256: sha,
        };
        ir.validate()?;
        Ok(ir)
    }

    pub fn validate(&self) -> Result<(), Refusal> {
        if self.schema != SUBROUTINE_IR_SCHEMA {
            return Err(Refusal::new(
                "E:subroutine-ir-schema",
                RefusalClass::Rejection,
                format!("unexpected schema `{}` (expected `{SUBROUTINE_IR_SCHEMA}`)", self.schema),
            ));
        }
        if self.ops.is_empty() {
            return Err(Refusal::new(
                "E:subroutine-ir-invalid",
                RefusalClass::Rejection,
                "SubroutineIrV2 ops must be non-empty",
            ));
        }
        for op in &self.ops {
            Self::validate_op(op, false, 0)?;
        }
        let expected = compute_subroutine_ir_v2_sha256(&self.ops);
        if self.subroutine_ir_v2_sha256 != expected {
            return Err(Refusal::new(
                "E:subroutine-ir-sha256-mismatch",
                RefusalClass::Rejection,
                format!(
                    "subroutine_ir_v2_sha256 mismatch: declared={}, computed={expected}",
                    self.subroutine_ir_v2_sha256
                ),
            ));
        }
        Ok(())
    }

    fn check_width(w: u64) -> Result<(), Refusal> {
        if w == 0 || w > MAX_OP_WIDTH_BITS {
            return Err(Refusal::new(
                "E:op-width",
                RefusalClass::Limit,
                format!("operation width_bits={w} outside 1..={MAX_OP_WIDTH_BITS}"),
            ));
        }
        Ok(())
    }

    fn validate_op(op: &IrOp, in_ctrl: bool, depth: usize) -> Result<(), Refusal> {
        if depth > MAX_SUBROUTINE_DEPTH {
            return Err(Refusal::new(
                "E:subroutine-ir-depth",
                RefusalClass::Limit,
                "SubroutineIrV2 nesting depth exceeds limit",
            ));
        }
        match op {
            IrOp::Toffoli { width_bits, .. } | IrOp::Rotation { width_bits, .. } => {
                Self::check_width(*width_bits)
            }
            IrOp::AndPair {
                width_bits,
                count,
                under_coherent_control,
            } => {
                Self::check_width(*width_bits)?;
                if *count > 0 && (*under_coherent_control || in_ctrl) {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        "AndPair / gidney_add uses mid-circuit measurement and is forbidden under coherent control",
                    ));
                }
                Ok(())
            }
            IrOp::Measure {
                width_bits,
                count,
                under_coherent_control,
            } => {
                Self::check_width(*width_bits)?;
                if *count > 0 && (*under_coherent_control || in_ctrl) {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        "Measure is forbidden under coherent control",
                    ));
                }
                Ok(())
            }
            IrOp::Workspace { live_q, peak_q } => {
                if *peak_q > MAX_OP_WIDTH_BITS || *live_q > *peak_q {
                    return Err(Refusal::new(
                        "E:op-width",
                        RefusalClass::Limit,
                        format!("Workspace live_q={live_q}, peak_q={peak_q} invalid or exceeds MAX_OP_WIDTH_BITS"),
                    ));
                }
                Ok(())
            }
            IrOp::OrderedTwoCtrl {
                width_bits,
                ctrl0,
                ctrl1,
                sense,
                ops,
            } => {
                Self::check_width(*width_bits)?;
                if *ctrl0 == *ctrl1 || *sense != ORDERED_CTRL_SENSE_STANDARD_C0_C1 {
                    return Err(Refusal::new(
                        "E:circuit-ir-ordered-ctrl-swapped",
                        RefusalClass::Rejection,
                        format!("OrderedTwoCtrl invalid sense={sense} or aliased controls ({ctrl0}, {ctrl1})"),
                    ));
                }
                for child in ops {
                    Self::validate_op(child, true, depth + 1)?;
                }
                Ok(())
            }
            IrOp::Seq { ops }
            | IrOp::Adj { ops }
            | IrOp::WindowStep { ops, .. }
            | IrOp::Module { ops, .. } => {
                if ops.is_empty() {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        "composite IrOp must have non-empty ops",
                    ));
                }
                for child in ops {
                    Self::validate_op(child, in_ctrl, depth + 1)?;
                }
                Ok(())
            }
            IrOp::Ctrl { controls, ops } => {
                if *controls == 0 || ops.is_empty() {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        "Ctrl IrOp requires controls >= 1 and non-empty ops",
                    ));
                }
                for child in ops {
                    Self::validate_op(child, true, depth + 1)?;
                }
                Ok(())
            }
            IrOp::Repeat { repeat_count, ops } => {
                if *repeat_count == 0 || ops.is_empty() {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        "Repeat IrOp requires repeat_count >= 1 and non-empty ops",
                    ));
                }
                for child in ops {
                    Self::validate_op(child, in_ctrl, depth + 1)?;
                }
                Ok(())
            }
            IrOp::Par { branches } => {
                if branches.is_empty() || branches.iter().any(Vec::is_empty) {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        "Par IrOp requires non-empty branches",
                    ));
                }
                for b in branches {
                    for child in b {
                        Self::validate_op(child, in_ctrl, depth + 1)?;
                    }
                }
                Ok(())
            }
            IrOp::TreeNode {
                arity,
                frame,
                children,
            } => {
                if *arity < 2 || children.len() != usize::from(*arity) || *frame > MAX_OP_WIDTH_BITS {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        "TreeNode IrOp invalid arity/children/frame",
                    ));
                }
                for ch in children {
                    for child in ch {
                        Self::validate_op(child, in_ctrl, depth + 1)?;
                    }
                }
                Ok(())
            }
            IrOp::Overlay { scope, form, ops } => {
                if scope.is_empty() || form.is_empty() || ops.is_empty() {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        "Overlay IrOp requires non-empty scope, form, and ops",
                    ));
                }
                if in_ctrl && matches!(form.as_str(), "b3" | "kick") {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        "measured overlay cannot sit under coherent control",
                    ));
                }
                for child in ops {
                    Self::validate_op(child, in_ctrl, depth + 1)?;
                }
                Ok(())
            }
        }
    }
}

/// Semantic role of a declared persistent or dynamically allocated quantum register.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegisterRole {
    Data,
    Work,
    Scratch,
    Flag,
    Exponent,
    Control,
    Ancilla,
    Catalyst,
    SynthesisChannel,
}

/// Persistent top-level quantum register declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegisterDecl {
    pub id: u16,
    pub name: String,
    pub width_bits: u64,
    pub role: RegisterRole,
}

/// Product arity mode (`PhaseProduct`: 2 operands `(x, z)`, `PhaseTripleProduct`: 3 operands `(x, y, z)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProductMode {
    PhaseProduct,
    PhaseTripleProduct,
}

impl ProductMode {
    pub const fn sides(self) -> usize {
        match self {
            Self::PhaseProduct => 2,
            Self::PhaseTripleProduct => 3,
        }
    }
}

/// Single-qubit Z-rotation synthesis mode tag attached structurally to `RzRotation` / `PhaseLeaf` / `QftFamily`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SynthesisMode {
    ExactCliffordT,
    RossSelinger,
    Fallback,
    MixedFallback,
    Direct,
    CatalyticB2,
    Cma,
}

/// Measurement basis for `MidCircuitMeasure`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MeasureBasis {
    Z,
    X,
}

/// Comparator family for `ComparatorStep`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ComparatorKind {
    Scratch,
    HrsHybrid,
    QuotientStream,
    SplitStepCompare,
}

/// Fixed 2347-wire scaled catalytic route selector for HRS-PP-hybrid `cmpLowM`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ScaledCatalyticRoute {
    RouteA,
    RouteBY,
    RouteBExt,
    RouteBPp,
}

/// One exact Toom-Cook linear evaluation/interpolation stage operation inside `ToomCookLevel`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum LinearStageOp {
    /// Opcode 0: reversible in-place left shift (`0` non-Clifford gates).
    ShiftLeft { reg: u8, shift: u32 },
    /// Opcode 1: exact reversible right shift (`0` non-Clifford gates).
    ShiftRight { reg: u8, shift: u32 },
    /// Opcode 2: reversible in-place two's-complement negation (`InPlaceNegate`).
    Negate { reg: u8 },
    /// Opcode 3: shifted in-place addition/subtraction (`GidneyAdd`).
    AddScaled {
        dst: u8,
        src: u8,
        subtract: bool,
        shift: u32,
    },
    /// Opcode 4: recursive child `PhaseProduct` / `PhaseTripleProduct` checkpoint call.
    Checkpoint { reg: u8, child_node: u32 },
}

/// One internal-borrow (`shave`) point evaluation step inside `ShaveLevel`.
/// Stores purely structural bit-widths and block/partner dimensions — ZERO gate counters!
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShavePointStep {
    /// Exact active bit-widths `a >= 1` for each nonzero NAF term's departure+return Cuccaro adder.
    pub departure_adder_widths: Vec<u32>,
    /// Number of symmetric operand sides sharing `departure_adder_widths` (`2` for square PP,
    /// `3` for square PTP, `1` when rectangular PP lists both X and Z adders explicitly).
    pub adder_sides: u8,
    /// X-side overflow tap grid dimensions `(blocks, partners)` (`CP` or `CCP`).
    pub x_tap_blocks: u32,
    pub x_tap_partners: u32,
    /// Z-side overflow tap grid dimensions `(blocks, partners)` (`CP` or `CCP`).
    pub z_tap_blocks: u32,
    pub z_tap_partners: u32,
    /// Unsigned residue compensation widths `(comp_x_width, comp_z_width)` (`0` or signed -> zero taps).
    pub comp_x_width: u32,
    pub comp_z_width: u32,
    pub comp_signed: bool,
    /// Optional recursive primary child node (`None` when borrowed residue is empty `0`).
    pub child_node: Option<u32>,
    /// For `PhaseTripleProduct` shave only: optional controlled `PhaseProduct` slice child & calls.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slice_node: Option<u32>,
    #[serde(default, skip_serializing_if = "is_zero_u64")]
    pub slice_calls: u64,
}

fn is_zero_u64(v: &u64) -> bool {
    *v == 0
}

/// Weighted child edge `(child_node, copies)` used by recursive split-QFT twiddle decompositions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WeightedChild {
    pub child_node: u32,
    pub copies: u64,
}

/// Structural QFT decomposition mode inside `QftFamily`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum QftMode {
    /// Exact binary split-QFT: `F(u) = F(floor(u/2)) + F(ceil(u/2)) + twiddle(floor(u/2)+1, ceil(u/2)+1)`.
    SplitTwiddle { twiddle_calls: Vec<WeightedChild> },
    /// Truncated arithmetic Cooley-Tukey QFT with high-bit cutoff `cutoff_t`.
    ArithmeticCt {
        cutoff_t: u64,
        twiddle_calls: Vec<WeightedChild>,
    },
    /// Classic banded approximate QFT keeping controlled-phase distances `1..=band_depth-1`.
    ClassicBand { band_depth: u64 },
    /// Direct Cooley-Tukey approximate QFT with cutoff `cutoff_t`.
    DirectCt { cutoff_t: u64 },
    /// Catalytic banded QFT (`0` rotations, `k * (2*w - k - 1)` And/And† pairs).
    CatalyticBand { band_depth: u64 },
}

/// Structural leaf variant for `PhaseLeaf` (gate counts derived strictly from `widths` and `kind`!).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PhaseLeafKind {
    /// Standard unsigned digital product + sign-fold shell + adjoint (`PP(wx, wz)`).
    DigitalProductPp,
    /// Standard two-stage digital triple product + four sign-fold shells + adjoint (`PTP(wx, wy, wz)`).
    DigitalProductPtp,
    /// Two's-complement signed product leaf without external sign-fold shell (`4 * wx * wz` Tof/And).
    SignedProductPp,
    /// Two's-complement signed triple-product leaf (`4 * (wx*wy + (wx+wy)*wz)` Tof/And).
    SignedProductPtp,
    /// Symmetric `A^2 * Z` squarer leaf (`Square(wx) + CAdd + Product(2*wx-1, wz) + CAdd` + adjoint).
    SquarerA2zLeaf,
    /// Catalytic B2 phase-kick PP leaf (`catalyst_bits = b`, `slots = b - 3` kick adders + 1 T per bit).
    CatalyticB2Pp,
    /// Catalytic B2 phase-kick PTP leaf (`catalyst_bits = b`, `slots = b - 3` kick adders + 1 T per bit).
    CatalyticB2Ptp,
    /// Internal-borrow (`shave`) ancilla-free PP grid leaf (`wx * wz` CP/CCP taps).
    ShaveGridPp,
    /// Internal-borrow (`shave`) ancilla-free PTP grid leaf (`w^3 + 2*w^2` CP + `2*w^2` CNOT).
    ShaveGridPtp,
    /// Odd-modulus gradient phase-rotation bank (`1` literal T + `w - 1` Rz rotations).
    OddModulusGradient,
}

/// Typed hierarchical subroutine / primitive gate node inside `SubroutineIr`.
/// **INVARIANT:** ZERO pre-computed `toffoli_and`, `rotations`, `t_total`, or `live_qubits` fields!
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "node_kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum SubroutineNodeKind {
    /// Ordered sequential composition of child DAG nodes.
    Sequence {
        children: Vec<u32>,
        #[serde(default)]
        under_coherent_control: bool,
    },
    /// Exact repetition of a child DAG node (`count >= 1`).
    Repeat {
        count: u64,
        body_node: u32,
        #[serde(default)]
        under_coherent_control: bool,
    },
    /// Ordered non-commuting two-control modular step (`ctrl_a != ctrl_b != target_reg`, `sense == 1`).
    OrderedTwoCtrlModStep {
        ctrl_a: u16,
        ctrl_b: u16,
        target_reg: u16,
        width_bits: u64,
        sense: u8,
        body_node: u32,
        repeat_count: u64,
        #[serde(default)]
        under_coherent_control: bool,
    },
    /// One Toom-Cook recursion level (linear `eval`/`interp` schedule + recursive checkpoints).
    ToomCookLevel {
        mode: ProductMode,
        #[serde(default)]
        k: u8,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        kx: Option<u8>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        ky: Option<u8>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        kz: Option<u8>,
        input_widths: Vec<u32>,
        common_widths: Vec<u32>,
        scratch_negation: bool,
        sliced_add: bool,
        linear_ops: Vec<LinearStageOp>,
        target_regs: Vec<u16>,
    },
    /// One internal-borrow (`shave`) recursion level (departure/return Cuccaro adders + tap grids + children).
    ShaveLevel {
        mode: ProductMode,
        #[serde(default)]
        k: u8,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        kx: Option<u8>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        ky: Option<u8>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        kz: Option<u8>,
        input_widths: Vec<u32>,
        controlled: bool,
        points: Vec<ShavePointStep>,
        target_regs: Vec<u16>,
    },
    /// Explicit order-finding comparator step (`step3` / `step4` arithmetic or HRS-PP-hybrid skeleton).
    ComparatorStep {
        kind: ComparatorKind,
        data_width: u64,
        work_width: u64,
        scratch_width: u64,
        child_nodes: Vec<u32>,
    },
    /// Typed QFT / AQFT / CT / Catalytic family site (`data`, `work`, `scratch`, `exponent`, `comparator`).
    QftFamily {
        family: String,
        width: u64,
        band: Option<u64>,
        mode: QftMode,
        target_reg: u16,
        precision_bits: u32,
        synthesis_mode: SynthesisMode,
        count: u64,
    },
    /// Griffiths-Niu semiclassical QFT readout (`M - d` feedback rotations, `M` H + MeasureZ; FORBIDDEN under control).
    SemiclassicalReadout {
        exponent_widths: Vec<u64>,
        control_wires: u64,
        target_reg: u16,
        precision_bits: u32,
        synthesis_mode: SynthesisMode,
    },
    /// Clean reversible Cuccaro (2004) ripple-carry adder (cost derived strictly from `width_bits`).
    CuccaroAdd {
        width_bits: u64,
        with_carry_out: bool,
        bidirectional: bool,
        ctrl_reg: u16,
        target_reg: u16,
        count: u64,
    },
    /// Gidney (2018) `And`/`And†` ripple-carry adder (FORBIDDEN under coherent control!).
    GidneyAdd {
        width_bits: u64,
        shift_bits: u32,
        sliced: bool,
        ctrl_reg: u16,
        target_reg: u16,
        count: u64,
        #[serde(default)]
        under_coherent_control: bool,
    },
    /// In-place two's-complement negation (cost derived strictly from `width_bits` & `scratch_negation`).
    InPlaceNegate {
        width_bits: u64,
        scratch_negation: bool,
        target_reg: u16,
        count: u64,
    },
    /// Typed phase-product / triple-product / gradient leaf (cost derived strictly from `kind` & `widths`).
    PhaseLeaf {
        kind: PhaseLeafKind,
        widths: Vec<u32>,
        controlled: bool,
        precision_bits: u32,
        synthesis_mode: SynthesisMode,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        catalyst_bits: Option<u32>,
        target_regs: Vec<u16>,
        count: u64,
    },
    /// Controlled-phase (`CP` or `CCP`) tap grid of dimensions `(blocks, partners)`.
    PhaseTapGrid {
        blocks: u32,
        partners: u32,
        controlled: bool,
        precision_bits: u32,
        synthesis_mode: SynthesisMode,
        count: u64,
    },
    /// Fixed 2347-wire HRS scaled catalytic route (`A`, `B-Y`, `B-ext`, `B-pp`).
    ScaledCatalyticStep {
        route: ScaledCatalyticRoute,
        width_bits: u64,
        target_reg: u16,
        count: u64,
    },
    /// Explicit ancilla register allocation (begins a liveness interval; MUST be matched by `RegisterFree`).
    RegisterAlloc {
        reg_id: u16,
        name: String,
        width_bits: u64,
        role: RegisterRole,
    },
    /// Explicit ancilla register deallocation (closes a liveness interval).
    RegisterFree { reg_id: u16 },
    /// Exact primitive Toffoli gate (`count` repetitions).
    Toffoli {
        ctrl_a: u16,
        ctrl_b: u16,
        target: u16,
        count: u64,
    },
    /// Exact primitive temporary logical-AND computation (`And(cv_a, cv_b)`).
    AndCompute {
        ctrl_a: u16,
        ctrl_b: u16,
        target: u16,
        cv_a: u8,
        cv_b: u8,
        count: u64,
    },
    /// Exact primitive measurement-based logical-AND uncomputation (`And†`, FORBIDDEN under control).
    AndUncompute {
        ctrl_a: u16,
        ctrl_b: u16,
        target: u16,
        cv_a: u8,
        cv_b: u8,
        count: u64,
        #[serde(default)]
        under_coherent_control: bool,
    },
    /// Exact primitive CNOT gate (`0` non-Clifford cost).
    Cnot {
        ctrl: u16,
        target: u16,
        count: u64,
    },
    /// Exact primitive single-qubit `T` gate (`1` literal T, `0` synthesis rotations).
    TGate { target: u16, count: u64 },
    /// Exact primitive single-qubit `Rz` rotation (`precision_bits`, `synthesis_mode`).
    RzRotation {
        target: u16,
        precision_bits: u32,
        synthesis_mode: SynthesisMode,
        count: u64,
    },
    /// Exact primitive mid-circuit Z- or X-basis measurement (FORBIDDEN under coherent control!).
    MidCircuitMeasure {
        target: u16,
        basis: MeasureBasis,
        count: u64,
        #[serde(default)]
        under_coherent_control: bool,
    },
}

/// One uniquely identified node in the acyclic `SubroutineIr` DAG.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubroutineNode {
    pub id: u32,
    pub label: String,
    pub kind: SubroutineNodeKind,
}

/// Top-level `forshor.subroutine_circuit_ir/v2` wire payload.
/// Carries ZERO pre-computed bill counters (`live_qubits`, `total_toffoli_and`,
/// `total_rotations`, `total_t_per_shot` are intentionally absent!).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubroutineIr {
    pub schema_version: String,
    pub board: String,
    pub engine_id: String,
    pub entry_node: u32,
    pub toffoli_to_t: u64,
    pub synthesis_t_per_rot: u64,
    pub registers: Vec<RegisterDecl>,
    pub nodes: Vec<SubroutineNode>,
    pub subroutine_ir_sha256: String,
}

#[derive(Serialize)]
struct SubroutineIrHashPayload<'a> {
    board: &'a str,
    engine_id: &'a str,
    entry_node: u32,
    nodes: &'a [SubroutineNode],
    registers: &'a [RegisterDecl],
    schema_version: &'a str,
    synthesis_t_per_rot: u64,
    toffoli_to_t: u64,
}

/// Compute canonical sorted-key compact JSON SHA-256 over the full structural `SubroutineIr`
/// (excluding `subroutine_ir_sha256` itself). Matches Python's `hashlib.sha256(json.dumps(..., sort_keys=True, separators=(",", ":")))` byte-for-byte.
pub fn compute_subroutine_ir_sha256(
    board: &str,
    engine_id: &str,
    entry_node: u32,
    toffoli_to_t: u64,
    synthesis_t_per_rot: u64,
    registers: &[RegisterDecl],
    nodes: &[SubroutineNode],
) -> String {
    let payload = SubroutineIrHashPayload {
        board,
        engine_id,
        entry_node,
        nodes,
        registers,
        schema_version: SUBROUTINE_IR_SCHEMA,
        synthesis_t_per_rot,
        toffoli_to_t,
    };
    let val = serde_json::to_value(&payload).expect("SubroutineIrHashPayload serializes");
    let mut buf = Vec::new();
    write_canonical_json(&val, &mut buf);
    sha256_hex_pure(&buf)
}

impl SubroutineIr {
    /// Assemble, hash, and strictly validate a `forshor.subroutine_circuit_ir/v2` payload.
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        board: impl Into<String>,
        engine_id: impl Into<String>,
        entry_node: u32,
        toffoli_to_t: u64,
        synthesis_t_per_rot: u64,
        registers: Vec<RegisterDecl>,
        nodes: Vec<SubroutineNode>,
    ) -> Result<Self, Refusal> {
        let board = board.into();
        let engine_id = engine_id.into();
        let sha = compute_subroutine_ir_sha256(
            &board,
            &engine_id,
            entry_node,
            toffoli_to_t,
            synthesis_t_per_rot,
            &registers,
            &nodes,
        );
        let ir = Self {
            schema_version: SUBROUTINE_IR_SCHEMA.to_string(),
            board,
            engine_id,
            entry_node,
            toffoli_to_t,
            synthesis_t_per_rot,
            registers,
            nodes,
            subroutine_ir_sha256: sha,
        };
        ir.validate_structure()?;
        Ok(ir)
    }

    /// Fail-closed structural validation: schema, acyclicity, widths, register non-aliasing,
    /// matched `RegisterAlloc`/`RegisterFree` liveness balance, ordered two-control sense,
    /// recursive `E:measure-under-control` propagation, and canonical SHA-256 verification.
    pub fn validate_structure(&self) -> Result<(), Refusal> {
        if self.schema_version != SUBROUTINE_IR_SCHEMA && self.schema_version != SUBROUTINE_IR_LEGACY_SCHEMA {
            return Err(Refusal::new(
                "E:subroutine-ir-schema",
                RefusalClass::Rejection,
                format!("unexpected schema_version `{}`", self.schema_version),
            ));
        }
        if !matches!(self.board.as_str(), "pp" | "ptp" | "full" | "compose") {
            return Err(Refusal::new(
                "E:subroutine-ir-invalid",
                RefusalClass::Rejection,
                format!("unsupported board `{}`", self.board),
            ));
        }
        if self.engine_id.is_empty() || self.engine_id.len() > MAX_SUBROUTINE_LABEL_LEN {
            return Err(Refusal::new(
                "E:subroutine-ir-invalid",
                RefusalClass::Rejection,
                "engine_id must be non-empty and at most 128 chars",
            ));
        }
        if self.toffoli_to_t != 4 && self.toffoli_to_t != 7 {
            return Err(Refusal::new(
                "E:invalid-parameter",
                RefusalClass::Rejection,
                format!("toffoli_to_t={} must be 4 or 7", self.toffoli_to_t),
            ));
        }
        if self.registers.is_empty() {
            return Err(Refusal::new(
                "E:subroutine-ir-invalid",
                RefusalClass::Rejection,
                "registers must be non-empty",
            ));
        }
        let mut persistent_ids = BTreeSet::new();
        for reg in &self.registers {
            if reg.name.is_empty() || reg.name.len() > MAX_SUBROUTINE_LABEL_LEN {
                return Err(Refusal::new(
                    "E:subroutine-ir-invalid",
                    RefusalClass::Rejection,
                    "register name must be non-empty and <= 128 chars",
                ));
            }
            if reg.width_bits == 0 || reg.width_bits > MAX_SUBROUTINE_WIDTH_BITS {
                return Err(Refusal::new(
                    "E:subroutine-ir-invalid",
                    RefusalClass::Rejection,
                    format!("register `{}` width_bits={} out of range", reg.name, reg.width_bits),
                ));
            }
            if !persistent_ids.insert(reg.id) {
                return Err(Refusal::new(
                    "E:subroutine-ir-register-dup",
                    RefusalClass::Rejection,
                    format!("duplicate persistent register id {}", reg.id),
                ));
            }
        }
        if self.nodes.is_empty() || self.nodes.len() > MAX_SUBROUTINE_NODES {
            return Err(Refusal::new(
                "E:subroutine-ir-invalid",
                RefusalClass::Rejection,
                format!("nodes length {} outside 1..={MAX_SUBROUTINE_NODES}", self.nodes.len()),
            ));
        }
        if (self.entry_node as usize) >= self.nodes.len() {
            return Err(Refusal::new(
                "E:subroutine-ir-invalid",
                RefusalClass::Rejection,
                format!("entry_node {} out of bounds ({})", self.entry_node, self.nodes.len()),
            ));
        }

        // Validate contiguous node IDs, strict topological acyclicity (child < id), and per-node invariants.
        for (idx, node) in self.nodes.iter().enumerate() {
            if node.id as usize != idx {
                return Err(Refusal::new(
                    "E:subroutine-ir-invalid",
                    RefusalClass::Rejection,
                    format!("node at index {idx} has non-contiguous id {}", node.id),
                ));
            }
            if node.label.is_empty() || node.label.len() > MAX_SUBROUTINE_LABEL_LEN {
                return Err(Refusal::new(
                    "E:subroutine-ir-invalid",
                    RefusalClass::Rejection,
                    format!("node {idx} label invalid"),
                ));
            }
            self.validate_node_local(idx as u32, &node.kind, &persistent_ids)?;
        }

        // Verify matched RegisterAlloc / RegisterFree balance and recursive control-context safety
        // from entry_node downward (memoized over (node_id, in_controlled)).
        let mut ctrl_memo: BTreeMap<(u32, bool), ()> = BTreeMap::new();
        self.check_control_context(self.entry_node, false, 0, &mut ctrl_memo)?;

        // Also validate ALL nodes (including any reachable/unreachable nodes) for direct
        // self-contained control-context violations so dead nodes cannot smuggle illegal ops!
        for node in &self.nodes {
            self.check_control_context(node.id, false, 0, &mut ctrl_memo)?;
        }

        // Verify canonical SHA-256 last (fail-closed on any bit flip).
        let expected_sha = compute_subroutine_ir_sha256(
            &self.board,
            &self.engine_id,
            self.entry_node,
            self.toffoli_to_t,
            self.synthesis_t_per_rot,
            &self.registers,
            &self.nodes,
        );
        if self.subroutine_ir_sha256 != expected_sha {
            return Err(Refusal::new(
                "E:subroutine-ir-sha256-mismatch",
                RefusalClass::Rejection,
                format!(
                    "subroutine_ir_sha256 mismatch: declared={}, computed={}",
                    self.subroutine_ir_sha256, expected_sha
                ),
            ));
        }
        Ok(())
    }

    fn check_child_acyclic(parent_id: u32, child_id: u32) -> Result<(), Refusal> {
        if child_id >= parent_id {
            return Err(Refusal::new(
                "E:subroutine-ir-cycle",
                RefusalClass::Rejection,
                format!("node {parent_id} references non-preceding child {child_id} (DAG must be topologically ordered)"),
            ));
        }
        Ok(())
    }

    fn validate_node_local(
        &self,
        id: u32,
        kind: &SubroutineNodeKind,
        persistent_ids: &BTreeSet<u16>,
    ) -> Result<(), Refusal> {
        match kind {
            SubroutineNodeKind::Sequence { children, .. } => {
                if children.is_empty() {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("Sequence node {id} has empty children"),
                    ));
                }
                let mut open_allocs: BTreeSet<u16> = BTreeSet::new();
                for &ch in children {
                    Self::check_child_acyclic(id, ch)?;
                    match &self.nodes[ch as usize].kind {
                        SubroutineNodeKind::RegisterAlloc { reg_id, .. } => {
                            if persistent_ids.contains(reg_id) || !open_allocs.insert(*reg_id) {
                                return Err(Refusal::new(
                                    "E:subroutine-ir-liveness",
                                    RefusalClass::Rejection,
                                    format!("Sequence {id} duplicate/colliding RegisterAlloc({reg_id})"),
                                ));
                            }
                        }
                        SubroutineNodeKind::RegisterFree { reg_id } => {
                            if !open_allocs.remove(reg_id) {
                                return Err(Refusal::new(
                                    "E:subroutine-ir-liveness",
                                    RefusalClass::Rejection,
                                    format!("Sequence {id} unmatched RegisterFree({reg_id})"),
                                ));
                            }
                        }
                        _ => {}
                    }
                }
                if !open_allocs.is_empty() {
                    return Err(Refusal::new(
                        "E:subroutine-ir-liveness",
                        RefusalClass::Rejection,
                        format!("Sequence {id} leaked unfreed ancilla registers: {open_allocs:?}"),
                    ));
                }
            }
            SubroutineNodeKind::Repeat { count, body_node, .. } => {
                if *count == 0 {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("Repeat node {id} count must be >= 1"),
                    ));
                }
                Self::check_child_acyclic(id, *body_node)?;
                if matches!(
                    self.nodes[*body_node as usize].kind,
                    SubroutineNodeKind::RegisterAlloc { .. } | SubroutineNodeKind::RegisterFree { .. }
                ) {
                    return Err(Refusal::new(
                        "E:subroutine-ir-liveness",
                        RefusalClass::Rejection,
                        format!("Repeat node {id} cannot wrap bare RegisterAlloc/RegisterFree"),
                    ));
                }
            }
            SubroutineNodeKind::OrderedTwoCtrlModStep {
                ctrl_a,
                ctrl_b,
                target_reg,
                width_bits,
                sense,
                body_node,
                repeat_count,
                ..
            } => {
                if *width_bits == 0 || *width_bits > MAX_SUBROUTINE_WIDTH_BITS || *repeat_count == 0 {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("OrderedTwoCtrlModStep {id} invalid width/repeat"),
                    ));
                }
                if *sense != ORDERED_CTRL_SENSE_STANDARD_C0_C1
                    || ctrl_a == ctrl_b
                    || ctrl_a == target_reg
                    || ctrl_b == target_reg
                {
                    return Err(Refusal::new(
                        "E:circuit-ir-ordered-ctrl-swapped",
                        RefusalClass::Rejection,
                        format!(
                            "OrderedTwoCtrlModStep {id} invalid sense={sense} or aliased wires ({ctrl_a}, {ctrl_b}, {target_reg})"
                        ),
                    ));
                }
                Self::check_child_acyclic(id, *body_node)?;
            }
            SubroutineNodeKind::ToomCookLevel {
                mode,
                k,
                kx,
                ky,
                kz,
                input_widths,
                common_widths,
                linear_ops,
                target_regs,
                ..
            } => {
                let sides = mode.sides();
                let triple = *mode == ProductMode::PhaseTripleProduct;
                let (rx, ry, rz) = crate::resolve_band_radices(
                    triple,
                    (*k != 0).then_some(*k),
                    *kx,
                    *ky,
                    *kz,
                )
                .map_err(|_| {
                    Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("ToomCookLevel {id} invalid dimensions or empty linear_ops"),
                    )
                })?;
                let side_ks = if triple {
                    vec![rx, ry, rz]
                } else {
                    vec![rx, rz]
                };
                let k_max = side_ks.iter().copied().max().unwrap_or(rx);
                if input_widths.len() != sides
                    || common_widths.len() != sides
                    || target_regs.len() != sides
                    || linear_ops.is_empty()
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("ToomCookLevel {id} invalid dimensions or empty linear_ops"),
                    ));
                }
                for ((&iw, &cw), &ks) in input_widths.iter().zip(common_widths.iter()).zip(side_ks.iter()) {
                    if iw == 0
                        || cw == 0
                        || u64::from(iw) > MAX_SUBROUTINE_WIDTH_BITS
                        || u64::from(cw) > MAX_SUBROUTINE_WIDTH_BITS
                        || u64::from(ks) * u64::from(cw) < u64::from(iw)
                    {
                        return Err(Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            format!("ToomCookLevel {id} invalid input/common widths ({iw}, {cw}) for k={ks}"),
                        ));
                    }
                }
                let mut checkpoints = 0usize;
                for lop in linear_ops {
                    match lop {
                        LinearStageOp::ShiftLeft { reg, .. }
                        | LinearStageOp::ShiftRight { reg, .. }
                        | LinearStageOp::Negate { reg } => {
                            if *reg >= k_max {
                                return Err(Refusal::new(
                                    "E:subroutine-ir-invalid",
                                    RefusalClass::Rejection,
                                    format!("ToomCookLevel {id} register {reg} >= k={k_max}"),
                                ));
                            }
                        }
                        LinearStageOp::AddScaled { dst, src, .. } => {
                            if *dst >= k_max || *src >= k_max || dst == src {
                                return Err(Refusal::new(
                                    "E:subroutine-ir-invalid",
                                    RefusalClass::Rejection,
                                    format!("ToomCookLevel {id} invalid AddScaled ({dst}, {src})"),
                                ));
                            }
                        }
                        LinearStageOp::Checkpoint { reg, child_node } => {
                            if *reg >= k_max {
                                return Err(Refusal::new(
                                    "E:subroutine-ir-invalid",
                                    RefusalClass::Rejection,
                                    format!("ToomCookLevel {id} checkpoint reg {reg} >= k={k_max}"),
                                ));
                            }
                            Self::check_child_acyclic(id, *child_node)?;
                            checkpoints += 1;
                        }
                    }
                }
                let expected_pts = crate::band_expected_points(triple, rx, ry, rz);
                if checkpoints != expected_pts {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!(
                            "ToomCookLevel {id} has {checkpoints} checkpoints, expected {expected_pts}"
                        ),
                    ));
                }
            }
            SubroutineNodeKind::ShaveLevel {
                mode,
                k,
                kx,
                ky,
                kz,
                input_widths,
                points,
                target_regs,
                ..
            } => {
                let sides = mode.sides();
                let triple = *mode == ProductMode::PhaseTripleProduct;
                let (rx, ry, rz) = crate::resolve_band_radices(
                    triple,
                    (*k != 0).then_some(*k),
                    *kx,
                    *ky,
                    *kz,
                )
                .map_err(|_| {
                    Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("ShaveLevel {id} invalid radix/width/point count"),
                    )
                })?;
                let expected_pts = crate::band_expected_points(triple, rx, ry, rz);
                let max_w = input_widths.iter().copied().max().unwrap_or(0);
                if input_widths.len() != sides
                    || input_widths.iter().any(|&w| w == 0 || u64::from(w) > MAX_SUBROUTINE_WIDTH_BITS)
                    || target_regs.len() != sides
                    || points.len() != expected_pts
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("ShaveLevel {id} invalid radix/width/point count"),
                    ));
                }
                for pt in points {
                    if pt.adder_sides == 0 || pt.adder_sides > 3 {
                        return Err(Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            format!("ShaveLevel {id} invalid adder_sides {}", pt.adder_sides),
                        ));
                    }
                    for &aw in &pt.departure_adder_widths {
                        if aw == 0 || aw > max_w {
                            return Err(Refusal::new(
                                "E:subroutine-ir-invalid",
                                RefusalClass::Rejection,
                                format!("ShaveLevel {id} invalid departure_adder_width {aw}"),
                            ));
                        }
                    }
                    if let Some(ch) = pt.child_node {
                        Self::check_child_acyclic(id, ch)?;
                    }
                    if let Some(sl) = pt.slice_node {
                        Self::check_child_acyclic(id, sl)?;
                    }
                }
            }
            SubroutineNodeKind::ComparatorStep {
                data_width,
                work_width,
                child_nodes,
                ..
            } => {
                if *data_width < 2 || *work_width <= *data_width || child_nodes.is_empty() {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("ComparatorStep {id} invalid widths or empty children"),
                    ));
                }
                for &ch in child_nodes {
                    Self::check_child_acyclic(id, ch)?;
                }
            }
            SubroutineNodeKind::QftFamily {
                family,
                width,
                mode,
                count,
                ..
            } => {
                if family.is_empty()
                    || *width == 0
                    || *width > MAX_SUBROUTINE_WIDTH_BITS
                    || *count == 0
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("QftFamily {id} invalid family/width/count"),
                    ));
                }
                match mode {
                    QftMode::SplitTwiddle { twiddle_calls } => {
                        for wc in twiddle_calls {
                            if wc.copies == 0 {
                                return Err(Refusal::new(
                                    "E:subroutine-ir-invalid",
                                    RefusalClass::Rejection,
                                    format!("QftFamily {id} zero twiddle copies"),
                                ));
                            }
                            Self::check_child_acyclic(id, wc.child_node)?;
                        }
                    }
                    QftMode::ArithmeticCt {
                        cutoff_t,
                        twiddle_calls,
                    } => {
                        if *cutoff_t == 0 {
                            return Err(Refusal::new(
                                "E:subroutine-ir-invalid",
                                RefusalClass::Rejection,
                                format!("QftFamily {id} zero cutoff_t"),
                            ));
                        }
                        for wc in twiddle_calls {
                            if wc.copies == 0 {
                                return Err(Refusal::new(
                                    "E:subroutine-ir-invalid",
                                    RefusalClass::Rejection,
                                    format!("QftFamily {id} zero twiddle copies"),
                                ));
                            }
                            Self::check_child_acyclic(id, wc.child_node)?;
                        }
                    }
                    QftMode::ClassicBand { band_depth } | QftMode::CatalyticBand { band_depth } => {
                        if *band_depth < 2 || *band_depth > *width {
                            return Err(Refusal::new(
                                "E:subroutine-ir-invalid",
                                RefusalClass::Rejection,
                                format!("QftFamily {id} band_depth {band_depth} outside 2..={width}"),
                            ));
                        }
                    }
                    QftMode::DirectCt { cutoff_t } => {
                        if *cutoff_t == 0 || *cutoff_t > *width {
                            return Err(Refusal::new(
                                "E:subroutine-ir-invalid",
                                RefusalClass::Rejection,
                                format!("QftFamily {id} cutoff_t {cutoff_t} outside 1..={width}"),
                            ));
                        }
                    }
                }
            }
            SubroutineNodeKind::SemiclassicalReadout {
                exponent_widths,
                control_wires,
                ..
            } => {
                if exponent_widths.is_empty()
                    || *control_wires == 0
                    || *control_wires > exponent_widths.len() as u64
                    || exponent_widths.iter().any(|&w| w == 0 || w > MAX_SUBROUTINE_WIDTH_BITS)
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("SemiclassicalReadout {id} invalid exponent_widths or control_wires"),
                    ));
                }
            }
            SubroutineNodeKind::CuccaroAdd {
                width_bits,
                ctrl_reg,
                target_reg,
                count,
                ..
            } => {
                if *width_bits == 0
                    || *width_bits > MAX_SUBROUTINE_WIDTH_BITS
                    || *count == 0
                    || ctrl_reg == target_reg
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("CuccaroAdd {id} invalid width/count or aliased regs"),
                    ));
                }
            }
            SubroutineNodeKind::GidneyAdd {
                width_bits,
                ctrl_reg,
                target_reg,
                count,
                under_coherent_control,
                ..
            } => {
                if *under_coherent_control {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        format!("GidneyAdd {id} uses measurement-based And† and is forbidden under coherent control"),
                    ));
                }
                if *width_bits == 0
                    || *width_bits > MAX_SUBROUTINE_WIDTH_BITS
                    || *count == 0
                    || ctrl_reg == target_reg
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("GidneyAdd {id} invalid width/count or aliased regs"),
                    ));
                }
            }
            SubroutineNodeKind::InPlaceNegate {
                width_bits, count, ..
            } => {
                if *width_bits == 0 || *width_bits > MAX_SUBROUTINE_WIDTH_BITS || *count == 0 {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("InPlaceNegate {id} invalid width/count"),
                    ));
                }
            }
            SubroutineNodeKind::PhaseLeaf {
                kind: leaf_kind,
                widths,
                catalyst_bits,
                count,
                ..
            } => {
                let expected_w = match leaf_kind {
                    PhaseLeafKind::DigitalProductPtp
                    | PhaseLeafKind::SignedProductPtp
                    | PhaseLeafKind::CatalyticB2Ptp => 3,
                    PhaseLeafKind::ShaveGridPtp | PhaseLeafKind::OddModulusGradient => 1,
                    PhaseLeafKind::DigitalProductPp
                    | PhaseLeafKind::SignedProductPp
                    | PhaseLeafKind::SquarerA2zLeaf
                    | PhaseLeafKind::CatalyticB2Pp
                    | PhaseLeafKind::ShaveGridPp => 2,
                };
                if widths.len() != expected_w
                    || widths.iter().any(|&w| w == 0 || u64::from(w) > MAX_SUBROUTINE_WIDTH_BITS)
                    || *count == 0
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("PhaseLeaf {id} invalid widths {widths:?} or count {count}"),
                    ));
                }
                if matches!(
                    leaf_kind,
                    PhaseLeafKind::CatalyticB2Pp | PhaseLeafKind::CatalyticB2Ptp
                ) {
                    let Some(b) = catalyst_bits else {
                        return Err(Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            format!("CatalyticB2 PhaseLeaf {id} missing catalyst_bits"),
                        ));
                    };
                    if !(4..=512).contains(b) {
                        return Err(Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            format!("CatalyticB2 PhaseLeaf {id} catalyst_bits={b} outside 4..=512"),
                        ));
                    }
                }
            }
            SubroutineNodeKind::PhaseTapGrid { count, .. } => {
                if *count == 0 {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("PhaseTapGrid {id} count must be >= 1"),
                    ));
                }
            }
            SubroutineNodeKind::ScaledCatalyticStep {
                width_bits, count, ..
            } => {
                if *width_bits == 0 || *count == 0 {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("ScaledCatalyticStep {id} invalid width/count"),
                    ));
                }
            }
            SubroutineNodeKind::RegisterAlloc {
                reg_id,
                name,
                width_bits,
                ..
            } => {
                if name.is_empty()
                    || name.len() > MAX_SUBROUTINE_LABEL_LEN
                    || *width_bits == 0
                    || *width_bits > MAX_SUBROUTINE_WIDTH_BITS
                    || persistent_ids.contains(reg_id)
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-liveness",
                        RefusalClass::Rejection,
                        format!("RegisterAlloc {id} invalid name/width or collides with persistent reg {reg_id}"),
                    ));
                }
            }
            SubroutineNodeKind::RegisterFree { reg_id } => {
                if persistent_ids.contains(reg_id) {
                    return Err(Refusal::new(
                        "E:subroutine-ir-liveness",
                        RefusalClass::Rejection,
                        format!("RegisterFree {id} attempts to free persistent reg {reg_id}"),
                    ));
                }
            }
            SubroutineNodeKind::Toffoli {
                ctrl_a,
                ctrl_b,
                target,
                count,
            } => {
                if *count == 0 || ctrl_a == ctrl_b || ctrl_a == target || ctrl_b == target {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("Toffoli {id} zero count or aliased registers"),
                    ));
                }
            }
            SubroutineNodeKind::AndCompute {
                ctrl_a,
                ctrl_b,
                target,
                cv_a,
                cv_b,
                count,
            } => {
                if *count == 0
                    || *cv_a > 1
                    || *cv_b > 1
                    || ctrl_a == ctrl_b
                    || ctrl_a == target
                    || ctrl_b == target
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("AndCompute {id} invalid control values or aliased registers"),
                    ));
                }
            }
            SubroutineNodeKind::AndUncompute {
                ctrl_a,
                ctrl_b,
                target,
                cv_a,
                cv_b,
                count,
                under_coherent_control,
            } => {
                if *under_coherent_control {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        format!("AndUncompute {id} uses mid-circuit MX and is forbidden under coherent control"),
                    ));
                }
                if *count == 0
                    || *cv_a > 1
                    || *cv_b > 1
                    || ctrl_a == ctrl_b
                    || ctrl_a == target
                    || ctrl_b == target
                {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("AndUncompute {id} invalid control values or aliased registers"),
                    ));
                }
            }
            SubroutineNodeKind::Cnot {
                ctrl,
                target,
                count,
            } => {
                if *count == 0 || ctrl == target {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("Cnot {id} zero count or aliased registers"),
                    ));
                }
            }
            SubroutineNodeKind::TGate { count, .. }
            | SubroutineNodeKind::RzRotation { count, .. } => {
                if *count == 0 {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("primitive rotation/T node {id} zero count"),
                    ));
                }
            }
            SubroutineNodeKind::MidCircuitMeasure {
                count,
                under_coherent_control,
                ..
            } => {
                if *under_coherent_control {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        format!("MidCircuitMeasure {id} forbidden under coherent control"),
                    ));
                }
                if *count == 0 {
                    return Err(Refusal::new(
                        "E:subroutine-ir-invalid",
                        RefusalClass::Rejection,
                        format!("MidCircuitMeasure {id} zero count"),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Recursively propagate coherent control context (`in_controlled`) down the DAG.
    /// ANY `MidCircuitMeasure`, `SemiclassicalReadout`, `GidneyAdd`, or `AndUncompute`
    /// reachable under `in_controlled == true` fails closed with `E:measure-under-control`!
    fn check_control_context(
        &self,
        node_id: u32,
        in_controlled: bool,
        depth: usize,
        memo: &mut BTreeMap<(u32, bool), ()>,
    ) -> Result<(), Refusal> {
        if depth > MAX_SUBROUTINE_DEPTH {
            return Err(Refusal::new(
                "E:subroutine-ir-depth",
                RefusalClass::Limit,
                "SubroutineIr nesting depth exceeds 128",
            ));
        }
        if memo.contains_key(&(node_id, in_controlled)) {
            return Ok(());
        }
        let node = &self.nodes[node_id as usize];
        match &node.kind {
            SubroutineNodeKind::MidCircuitMeasure { .. }
            | SubroutineNodeKind::SemiclassicalReadout { .. }
            | SubroutineNodeKind::GidneyAdd { .. }
            | SubroutineNodeKind::AndUncompute { .. } => {
                if in_controlled {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        format!(
                            "node {node_id} (`{}`) uses mid-circuit measurement / And† and is forbidden inside a controlled composite bloq",
                            node.label
                        ),
                    ));
                }
            }
            SubroutineNodeKind::Sequence {
                children,
                under_coherent_control,
            } => {
                let next_ctrl = in_controlled || *under_coherent_control;
                for &ch in children {
                    self.check_control_context(ch, next_ctrl, depth + 1, memo)?;
                }
            }
            SubroutineNodeKind::Repeat {
                body_node,
                under_coherent_control,
                ..
            } => {
                let next_ctrl = in_controlled || *under_coherent_control;
                self.check_control_context(*body_node, next_ctrl, depth + 1, memo)?;
            }
            SubroutineNodeKind::OrderedTwoCtrlModStep {
                body_node,
                under_coherent_control,
                ..
            } => {
                let next_ctrl = in_controlled || *under_coherent_control;
                self.check_control_context(*body_node, next_ctrl, depth + 1, memo)?;
            }
            SubroutineNodeKind::ToomCookLevel { linear_ops, .. } => {
                if in_controlled
                    && linear_ops
                        .iter()
                        .any(|op| matches!(op, LinearStageOp::AddScaled { .. }))
                {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        format!(
                            "ToomCookLevel {node_id} (`{}`) uses GidneyAdd in linear stage and cannot be coherently controlled as a whole",
                            node.label
                        ),
                    ));
                }
                for op in linear_ops {
                    if let LinearStageOp::Checkpoint { child_node, .. } = op {
                        self.check_control_context(*child_node, in_controlled, depth + 1, memo)?;
                    }
                }
            }
            SubroutineNodeKind::ShaveLevel { points, .. } => {
                for pt in points {
                    if let Some(ch) = pt.child_node {
                        self.check_control_context(ch, in_controlled, depth + 1, memo)?;
                    }
                    if let Some(sl) = pt.slice_node {
                        self.check_control_context(sl, in_controlled, depth + 1, memo)?;
                    }
                }
            }
            SubroutineNodeKind::ComparatorStep { child_nodes, .. } => {
                for &ch in child_nodes {
                    self.check_control_context(ch, in_controlled, depth + 1, memo)?;
                }
            }
            SubroutineNodeKind::QftFamily { mode, .. } => match mode {
                QftMode::SplitTwiddle { twiddle_calls }
                | QftMode::ArithmeticCt { twiddle_calls, .. } => {
                    for wc in twiddle_calls {
                        self.check_control_context(wc.child_node, in_controlled, depth + 1, memo)?;
                    }
                }
                QftMode::ClassicBand { .. }
                | QftMode::DirectCt { .. }
                | QftMode::CatalyticBand { .. } => {
                    if in_controlled {
                        return Err(Refusal::new(
                            "E:measure-under-control",
                            RefusalClass::Rejection,
                            format!(
                                "QftFamily {node_id} (`{}`) uses measurement-based And† ladders and cannot execute under coherent control",
                                node.label
                            ),
                        ));
                    }
                }
            },
            _ => {}
        }
        memo.insert((node_id, in_controlled), ());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn basic_regs() -> Vec<RegisterDecl> {
        vec![
            RegisterDecl {
                id: 0,
                name: "x".into(),
                width_bits: 16,
                role: RegisterRole::Data,
            },
            RegisterDecl {
                id: 1,
                name: "z".into(),
                width_bits: 16,
                role: RegisterRole::Work,
            },
        ]
    }

    #[test]
    fn subroutine_ir_roundtrip_sha256_and_zero_cost_fields() {
        let nodes = vec![
            SubroutineNode {
                id: 0,
                label: "leaf_pp_16".into(),
                kind: SubroutineNodeKind::PhaseLeaf {
                    kind: PhaseLeafKind::DigitalProductPp,
                    widths: vec![16, 16],
                    controlled: false,
                    precision_bits: 32,
                    synthesis_mode: SynthesisMode::RossSelinger,
                    catalyst_bits: None,
                    target_regs: vec![0, 1],
                    count: 1,
                },
            },
        ];
        let ir = SubroutineIr::build("pp", "test_pp", 0, 4, 55, basic_regs(), nodes)
            .expect("valid SubroutineIr");
        assert_eq!(ir.schema_version, SUBROUTINE_IR_SCHEMA);
        assert_eq!(ir.subroutine_ir_sha256.len(), 64);

        let text = serde_json::to_string(&ir).unwrap();
        // Assert ZERO untrusted bill counter fields appear in serialized JSON!
        for banned_key in [
            "toffoli_and_each",
            "toffoli_and_total",
            "total_toffoli_and",
            "rotations_each",
            "rotations_total",
            "total_rotations",
            "t_total",
            "total_t_per_shot",
            "live_qubits",
            "peak_ancilla_qubits",
        ] {
            assert!(
                !text.contains(banned_key),
                "SubroutineIr must not contain pre-computed cost field `{banned_key}`"
            );
        }

        let parsed: SubroutineIr = serde_json::from_str(&text).unwrap();
        assert_eq!(parsed, ir);

        // Unknown field refused fail-closed!
        let bad_json = text.replacen('{', r#"{"toffoli_and_total":0,"#, 1);
        assert!(serde_json::from_str::<SubroutineIr>(&bad_json).is_err());
    }

    #[test]
    fn subroutine_ir_refuses_measure_or_gidney_under_controlled_composite() {
        let meas_under_ctrl = vec![
            SubroutineNode {
                id: 0,
                label: "mid_meas".into(),
                kind: SubroutineNodeKind::MidCircuitMeasure {
                    target: 0,
                    basis: MeasureBasis::Z,
                    count: 1,
                    under_coherent_control: false,
                },
            },
            SubroutineNode {
                id: 1,
                label: "ctrl_seq".into(),
                kind: SubroutineNodeKind::Sequence {
                    children: vec![0],
                    under_coherent_control: true,
                },
            },
        ];
        let err = SubroutineIr::build("full", "bad_ctrl", 1, 4, 0, basic_regs(), meas_under_ctrl)
            .unwrap_err();
        assert_eq!(err.code, "E:measure-under-control");

        let gidney_under_ctrl = vec![
            SubroutineNode {
                id: 0,
                label: "gidney_add".into(),
                kind: SubroutineNodeKind::GidneyAdd {
                    width_bits: 16,
                    shift_bits: 0,
                    sliced: false,
                    ctrl_reg: 0,
                    target_reg: 1,
                    count: 1,
                    under_coherent_control: false,
                },
            },
            SubroutineNode {
                id: 1,
                label: "ctrl_repeat".into(),
                kind: SubroutineNodeKind::Repeat {
                    count: 2,
                    body_node: 0,
                    under_coherent_control: true,
                },
            },
        ];
        let err2 =
            SubroutineIr::build("full", "bad_gidney", 1, 4, 0, basic_regs(), gidney_under_ctrl)
                .unwrap_err();
        assert_eq!(err2.code, "E:measure-under-control");
    }

    #[test]
    fn subroutine_ir_refuses_leaked_ancilla_and_swapped_two_ctrl() {
        // Leaked RegisterAlloc without RegisterFree -> E:subroutine-ir-liveness
        let leaked = vec![
            SubroutineNode {
                id: 0,
                label: "alloc".into(),
                kind: SubroutineNodeKind::RegisterAlloc {
                    reg_id: 10,
                    name: "anc".into(),
                    width_bits: 8,
                    role: RegisterRole::Ancilla,
                },
            },
            SubroutineNode {
                id: 1,
                label: "seq".into(),
                kind: SubroutineNodeKind::Sequence {
                    children: vec![0],
                    under_coherent_control: false,
                },
            },
        ];
        let err = SubroutineIr::build("pp", "bad_leak", 1, 4, 0, basic_regs(), leaked).unwrap_err();
        assert_eq!(err.code, "E:subroutine-ir-liveness");

        // Swapped sense == 2 on OrderedTwoCtrlModStep -> E:circuit-ir-ordered-ctrl-swapped
        let swapped = vec![
            SubroutineNode {
                id: 0,
                label: "leaf".into(),
                kind: SubroutineNodeKind::CuccaroAdd {
                    width_bits: 8,
                    with_carry_out: false,
                    bidirectional: false,
                    ctrl_reg: 0,
                    target_reg: 1,
                    count: 1,
                },
            },
            SubroutineNode {
                id: 1,
                label: "two_ctrl".into(),
                kind: SubroutineNodeKind::OrderedTwoCtrlModStep {
                    ctrl_a: 0,
                    ctrl_b: 1,
                    target_reg: 2,
                    width_bits: 8,
                    sense: ORDERED_CTRL_SENSE_SWAPPED_C1_C0,
                    body_node: 0,
                    repeat_count: 1,
                    under_coherent_control: false,
                },
            },
        ];
        let err2 = SubroutineIr::build("ptp", "bad_swap", 1, 4, 0, basic_regs(), swapped).unwrap_err();
        assert_eq!(err2.code, "E:circuit-ir-ordered-ctrl-swapped");
    }

    #[test]
    fn subroutine_ir_max_width_aligned_to_1048576() {
        assert_eq!(MAX_SUBROUTINE_WIDTH_BITS, 1_048_576);
        assert_eq!(
            MAX_SUBROUTINE_WIDTH_BITS,
            crate::circuit_ir::MAX_OP_WIDTH_BITS
        );

        let max_regs = vec![
            RegisterDecl {
                id: 0,
                name: "x".into(),
                width_bits: MAX_SUBROUTINE_WIDTH_BITS,
                role: RegisterRole::Data,
            },
            RegisterDecl {
                id: 1,
                name: "z".into(),
                width_bits: MAX_SUBROUTINE_WIDTH_BITS,
                role: RegisterRole::Work,
            },
        ];
        let ok_nodes = vec![SubroutineNode {
            id: 0,
            label: "wide_cuccaro".into(),
            kind: SubroutineNodeKind::CuccaroAdd {
                width_bits: MAX_SUBROUTINE_WIDTH_BITS,
                with_carry_out: false,
                bidirectional: false,
                ctrl_reg: 0,
                target_reg: 1,
                count: 1,
            },
        }];
        let ok = SubroutineIr::build("pp", "wide_ok", 0, 4, 0, max_regs.clone(), ok_nodes);
        assert!(ok.is_ok(), "width 1_048_576 must be accepted: {ok:?}");

        let over_regs = vec![RegisterDecl {
            id: 0,
            name: "x".into(),
            width_bits: MAX_SUBROUTINE_WIDTH_BITS + 1,
            role: RegisterRole::Data,
        }];
        let over_nodes = vec![SubroutineNode {
            id: 0,
            label: "too_wide".into(),
            kind: SubroutineNodeKind::InPlaceNegate {
                width_bits: MAX_SUBROUTINE_WIDTH_BITS + 1,
                scratch_negation: false,
                target_reg: 0,
                count: 1,
            },
        }];
        let err = SubroutineIr::build("pp", "wide_over", 0, 4, 0, over_regs, over_nodes)
            .unwrap_err();
        assert_eq!(err.code, "E:subroutine-ir-invalid");

        let over_op_nodes = vec![SubroutineNode {
            id: 0,
            label: "op_too_wide".into(),
            kind: SubroutineNodeKind::CuccaroAdd {
                width_bits: MAX_SUBROUTINE_WIDTH_BITS + 1,
                with_carry_out: false,
                bidirectional: false,
                ctrl_reg: 0,
                target_reg: 1,
                count: 1,
            },
        }];
        let err2 = SubroutineIr::build("pp", "op_wide_over", 0, 4, 0, max_regs, over_op_nodes)
            .unwrap_err();
        assert_eq!(err2.code, "E:subroutine-ir-invalid");
    }

    #[test]
    fn l2_07_catalytic_b2_catalyst_bits_4_to_512() {
        let regs = vec![
            RegisterDecl {
                id: 0,
                name: "x".into(),
                width_bits: 256,
                role: RegisterRole::Data,
            },
            RegisterDecl {
                id: 1,
                name: "z".into(),
                width_bits: 256,
                role: RegisterRole::Work,
            },
        ];
        let mk_node = |cat_bits: u32| {
            vec![SubroutineNode {
                id: 0,
                label: format!("cat_b2_{cat_bits}"),
                kind: SubroutineNodeKind::PhaseLeaf {
                    kind: PhaseLeafKind::CatalyticB2Pp,
                    widths: vec![256, 256],
                    controlled: false,
                    precision_bits: 24,
                    synthesis_mode: SynthesisMode::CatalyticB2,
                    catalyst_bits: Some(cat_bits),
                    target_regs: vec![0, 1],
                    count: 1,
                },
            }]
        };
        assert!(SubroutineIr::build("pp", "b2_ok_4", 0, 4, 0, regs.clone(), mk_node(4)).is_ok());
        assert!(SubroutineIr::build("pp", "b2_ok_512", 0, 4, 0, regs.clone(), mk_node(512)).is_ok());
        assert_eq!(
            SubroutineIr::build("pp", "b2_lo_3", 0, 4, 0, regs.clone(), mk_node(3))
                .unwrap_err()
                .code,
            "E:subroutine-ir-invalid"
        );
        assert_eq!(
            SubroutineIr::build("pp", "b2_hi_513", 0, 4, 0, regs, mk_node(513))
                .unwrap_err()
                .code,
            "E:subroutine-ir-invalid"
        );
    }
}
