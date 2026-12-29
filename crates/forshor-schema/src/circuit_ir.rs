//! Layer-0 Canonical Quantum Circuit Op-IR Wire Schema (`forshor.circuit_ir/v1`).
//!
//! Exact canonical JSON wire schema shared across:
//!   - Verus / Aeneas Lean 4 op-IR kernel seam (`op_code: 1..=12`)
//!   - Layer-3 `forshor-cost::circuit_ir` emitter & parity verifier
//!   - Independent Qualtran `CompiledCircuitIrBloq` verification
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), 100% float-free integer arithmetic,
//! strict `#[serde(deny_unknown_fields)]`, zero extra crate dependencies.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::envelope::{Refusal, RefusalClass};

pub const CIRCUIT_IR_SCHEMA: &str = "forshor.circuit_ir/v1";
pub const MAX_OP_WIDTH_BITS: u64 = 1_048_576;

/// Canonical 12-tag quantum circuit operation vocabulary matching Verus `u8` codes `1..=12`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum QuantumOpKind {
    DualBasisGaussianPrep,
    WindowedLookupAdd,
    CuccaroAdd,
    GidneyAdd,
    #[serde(rename = "stage1_window0_rns_mul")]
    Stage1Window0RnsMul,
    DyadicTorusAccum,
    TruncatedCrtAccum,
    SemiclassicalQft,
    PebbleStep,
    SpookyGhostMeasure,
    OrderedTwoCtrlModStep,
    InitCosetPrep,
}

impl QuantumOpKind {
    /// Exact 1..=12 `u8` opcode matching the Verus kernel constants.
    pub const fn op_code(self) -> u8 {
        match self {
            Self::DualBasisGaussianPrep => 1,
            Self::WindowedLookupAdd => 2,
            Self::CuccaroAdd => 3,
            Self::GidneyAdd => 4,
            Self::Stage1Window0RnsMul => 5,
            Self::DyadicTorusAccum => 6,
            Self::TruncatedCrtAccum => 7,
            Self::SemiclassicalQft => 8,
            Self::PebbleStep => 9,
            Self::SpookyGhostMeasure => 10,
            Self::OrderedTwoCtrlModStep => 11,
            Self::InitCosetPrep => 12,
        }
    }

    pub const fn from_op_code(code: u8) -> Option<Self> {
        match code {
            1 => Some(Self::DualBasisGaussianPrep),
            2 => Some(Self::WindowedLookupAdd),
            3 => Some(Self::CuccaroAdd),
            4 => Some(Self::GidneyAdd),
            5 => Some(Self::Stage1Window0RnsMul),
            6 => Some(Self::DyadicTorusAccum),
            7 => Some(Self::TruncatedCrtAccum),
            8 => Some(Self::SemiclassicalQft),
            9 => Some(Self::PebbleStep),
            10 => Some(Self::SpookyGhostMeasure),
            11 => Some(Self::OrderedTwoCtrlModStep),
            12 => Some(Self::InitCosetPrep),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DualBasisGaussianPrep => "dual_basis_gaussian_prep",
            Self::WindowedLookupAdd => "windowed_lookup_add",
            Self::CuccaroAdd => "cuccaro_add",
            Self::GidneyAdd => "gidney_add",
            Self::Stage1Window0RnsMul => "stage1_window0_rns_mul",
            Self::DyadicTorusAccum => "dyadic_torus_accum",
            Self::TruncatedCrtAccum => "truncated_crt_accum",
            Self::SemiclassicalQft => "semiclassical_qft",
            Self::PebbleStep => "pebble_step",
            Self::SpookyGhostMeasure => "spooky_ghost_measure",
            Self::OrderedTwoCtrlModStep => "ordered_two_ctrl_mod_step",
            Self::InitCosetPrep => "init_coset_prep",
        }
    }

    pub const ALL: [Self; 12] = [
        Self::DualBasisGaussianPrep,
        Self::WindowedLookupAdd,
        Self::CuccaroAdd,
        Self::GidneyAdd,
        Self::Stage1Window0RnsMul,
        Self::DyadicTorusAccum,
        Self::TruncatedCrtAccum,
        Self::SemiclassicalQft,
        Self::PebbleStep,
        Self::SpookyGhostMeasure,
        Self::OrderedTwoCtrlModStep,
        Self::InitCosetPrep,
    ];
}

/// One typed quantum subroutine operation inside `CircuitIr`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuantumOpIr {
    pub op_kind: QuantumOpKind,
    pub op_code: u8,
    pub label: String,
    pub width_bits: u64,
    pub ctrl0_reg: u8,
    pub ctrl1_reg: u8,
    pub target_reg: u8,
    pub repeat_count: u64,
    pub toffoli_and_each: u64,
    pub rotations_each: u64,
    pub live_ancilla_peak: u64,
    pub ordered_ctrl_sense: u8,
    pub under_coherent_control: bool,
}

impl QuantumOpIr {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        op_kind: QuantumOpKind,
        label: impl Into<String>,
        width_bits: u64,
        ctrl0_reg: u8,
        ctrl1_reg: u8,
        target_reg: u8,
        repeat_count: u64,
        toffoli_and_each: u64,
        rotations_each: u64,
        live_ancilla_peak: u64,
        ordered_ctrl_sense: u8,
        under_coherent_control: bool,
    ) -> Self {
        Self {
            op_kind,
            op_code: op_kind.op_code(),
            label: label.into(),
            width_bits,
            ctrl0_reg,
            ctrl1_reg,
            target_reg,
            repeat_count,
            toffoli_and_each,
            rotations_each,
            live_ancilla_peak,
            ordered_ctrl_sense,
            under_coherent_control,
        }
    }

    pub fn validate(&self) -> Result<(), Refusal> {
        if self.op_code != self.op_kind.op_code() {
            return Err(Refusal::new(
                "E:circuit-ir-invalid-op",
                RefusalClass::Rejection,
                format!(
                    "QuantumOpIr `{}` op_code={} mismatches op_kind `{}` (expected {})",
                    self.label,
                    self.op_code,
                    self.op_kind.as_str(),
                    self.op_kind.op_code()
                ),
            ));
        }
        if self.label.is_empty() || self.label.len() > 128 {
            return Err(Refusal::new(
                "E:circuit-ir-invalid-op",
                RefusalClass::Rejection,
                "QuantumOpIr label must be non-empty and at most 128 characters",
            ));
        }
        if self.width_bits == 0 || self.width_bits > MAX_OP_WIDTH_BITS {
            return Err(Refusal::new(
                "E:circuit-ir-invalid-op",
                RefusalClass::Rejection,
                format!(
                    "QuantumOpIr `{}` width_bits={} must be in 1..={MAX_OP_WIDTH_BITS}",
                    self.label, self.width_bits
                ),
            ));
        }
        if self.repeat_count == 0 {
            return Err(Refusal::new(
                "E:circuit-ir-invalid-op",
                RefusalClass::Rejection,
                format!("QuantumOpIr `{}` repeat_count must be >= 1", self.label),
            ));
        }
        if self.ordered_ctrl_sense > 2 {
            return Err(Refusal::new(
                "E:circuit-ir-invalid-op",
                RefusalClass::Rejection,
                format!(
                    "QuantumOpIr `{}` ordered_ctrl_sense={} must be in 0..=2",
                    self.label, self.ordered_ctrl_sense
                ),
            ));
        }
        if self.op_kind == QuantumOpKind::OrderedTwoCtrlModStep
            && (self.ordered_ctrl_sense == 0
                || self.ctrl0_reg == self.ctrl1_reg
                || self.ctrl0_reg == self.target_reg
                || self.ctrl1_reg == self.target_reg)
        {
            return Err(Refusal::new(
                "E:circuit-ir-invalid-op",
                RefusalClass::Rejection,
                format!(
                    "OrderedTwoCtrlModStep `{}` requires ordered_ctrl_sense in 1..=2 and distinct ctrl0_reg/ctrl1_reg/target_reg (got sense={}, {}, {}, {})",
                    self.label, self.ordered_ctrl_sense, self.ctrl0_reg, self.ctrl1_reg, self.target_reg
                ),
            ));
        }
        if matches!(
            self.op_kind,
            QuantumOpKind::SpookyGhostMeasure
                | QuantumOpKind::SemiclassicalQft
                | QuantumOpKind::GidneyAdd
        ) && self.under_coherent_control
        {
            return Err(Refusal::new(
                "E:measure-under-control",
                RefusalClass::Rejection,
                format!(
                    "{} `{}` cannot execute with under_coherent_control=true",
                    self.op_kind.as_str(),
                    self.label
                ),
            ));
        }
        Ok(())
    }

    pub fn total_toffoli_and(&self) -> Result<u128, Refusal> {
        (self.repeat_count as u128)
            .checked_mul(self.toffoli_and_each as u128)
            .ok_or_else(|| {
                Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    format!("QuantumOpIr `{}` toffoli_and overflow", self.label),
                )
            })
    }

    pub fn total_rotations(&self) -> Result<u128, Refusal> {
        (self.repeat_count as u128)
            .checked_mul(self.rotations_each as u128)
            .ok_or_else(|| {
                Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    format!("QuantumOpIr `{}` rotations overflow", self.label),
                )
            })
    }
}

fn default_toffoli_to_t() -> u64 {
    4
}

/// Canonical circuit-level operation IR emitted by every `ArithmeticEngineSlot` and
/// attached to every `DesignSpecSweepPoint`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CircuitIr {
    pub schema_version: String,
    pub engine_id: String,
    pub persistent_qubits: u64,
    pub peak_ancilla_qubits: u64,
    pub live_qubits: u64,
    pub t_per_rot: u64,
    #[serde(default = "default_toffoli_to_t")]
    pub toffoli_to_t: u64,
    pub total_toffoli_and: u128,
    pub total_rotations: u128,
    pub total_t_per_shot: u128,
    pub ops: Vec<QuantumOpIr>,
    pub circuit_ir_sha256: String,
}

#[derive(Serialize)]
struct CircuitIrHashPayload<'a> {
    ops: &'a [QuantumOpIr],
    persistent_qubits: u64,
    t_per_rot: u64,
    toffoli_to_t: u64,
}

pub(crate) fn write_canonical_json(v: &Value, out: &mut Vec<u8>) {
    match v {
        Value::Object(map) => {
            out.push(b'{');
            let mut sorted: BTreeMap<&str, &Value> = BTreeMap::new();
            for (k, val) in map {
                sorted.insert(k.as_str(), val);
            }
            for (idx, (k, val)) in sorted.into_iter().enumerate() {
                if idx > 0 {
                    out.push(b',');
                }
                let ks = serde_json::to_vec(k).expect("json key");
                out.extend_from_slice(&ks);
                out.push(b':');
                write_canonical_json(val, out);
            }
            out.push(b'}');
        }
        Value::Array(arr) => {
            out.push(b'[');
            for (idx, item) in arr.iter().enumerate() {
                if idx > 0 {
                    out.push(b',');
                }
                write_canonical_json(item, out);
            }
            out.push(b']');
        }
        _ => {
            let enc = serde_json::to_vec(v).expect("json primitive");
            out.extend_from_slice(&enc);
        }
    }
}

/// Pure safe Rust FIPS 180-4 SHA-256 (zero external crate dependency in `forshor-schema`).
pub(crate) fn sha256_hex_pure(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in padded.chunks_exact(64) {
        for i in 0..16 {
            let j = i * 4;
            w[i] = u32::from_be_bytes([chunk[j], chunk[j + 1], chunk[j + 2], chunk[j + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let mut a = h[0];
        let mut b = h[1];
        let mut c = h[2];
        let mut d = h[3];
        let mut e = h[4];
        let mut f = h[5];
        let mut g = h[6];
        let mut hh = h[7];

        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        for byte in word.to_be_bytes() {
            out.push_str(&format!("{:02x}", byte));
        }
    }
    out
}

/// Canonical JSON SHA-256 of `ops` + `persistent_qubits` + `t_per_rot` + `toffoli_to_t`.
/// Identical to Python `hashlib.sha256(json.dumps({"ops": ops, "persistent_qubits": p, "t_per_rot": t, "toffoli_to_t": m}, sort_keys=True, separators=(",", ":")).encode()).hexdigest()`.
pub fn compute_circuit_ir_sha256(
    ops: &[QuantumOpIr],
    persistent_qubits: u64,
    t_per_rot: u64,
    toffoli_to_t: u64,
) -> String {
    let payload = CircuitIrHashPayload {
        ops,
        persistent_qubits,
        t_per_rot,
        toffoli_to_t,
    };
    let val = serde_json::to_value(&payload).expect("CircuitIrHashPayload serializes");
    let mut buf = Vec::new();
    write_canonical_json(&val, &mut buf);
    sha256_hex_pure(&buf)
}

impl CircuitIr {
    /// Construct and validate a canonical `CircuitIr` under the default `and4` (`4 * tof + rot * t_per_rot`) tariff.
    pub fn from_ops(
        engine_id: impl Into<String>,
        persistent_qubits: u64,
        t_per_rot: u64,
        ops: Vec<QuantumOpIr>,
    ) -> Result<Self, Refusal> {
        Self::from_ops_with_toff_to_t(engine_id, persistent_qubits, t_per_rot, 4, ops)
    }

    /// Construct and validate a canonical `CircuitIr` with explicit `toff_to_t` (`4` for `and4`, `7` for `ccx7`).
    pub fn from_ops_with_toff_to_t(
        engine_id: impl Into<String>,
        persistent_qubits: u64,
        t_per_rot: u64,
        toff_to_t: u64,
        ops: Vec<QuantumOpIr>,
    ) -> Result<Self, Refusal> {
        let engine_id = engine_id.into();
        if engine_id.is_empty() || engine_id.len() > 128 {
            return Err(Refusal::new(
                "E:circuit-ir-invalid",
                RefusalClass::Rejection,
                "CircuitIr engine_id must be non-empty and at most 128 characters",
            ));
        }
        if ops.is_empty() {
            return Err(Refusal::new(
                "E:circuit-ir-empty-ops",
                RefusalClass::Rejection,
                "CircuitIr ops must be non-empty",
            ));
        }
        if toff_to_t != 4 && toff_to_t != 7 {
            return Err(Refusal::new(
                "E:invalid-parameter",
                RefusalClass::Rejection,
                format!("CircuitIr toff_to_t={toff_to_t} must be 4 or 7"),
            ));
        }

        let mut peak_ancilla_qubits = 0u64;
        let mut total_toffoli_and = 0u128;
        let mut total_rotations = 0u128;
        for op in &ops {
            op.validate()?;
            if op.live_ancilla_peak > peak_ancilla_qubits {
                peak_ancilla_qubits = op.live_ancilla_peak;
            }
            total_toffoli_and = total_toffoli_and
                .checked_add(op.total_toffoli_and()?)
                .ok_or_else(|| {
                    Refusal::new(
                        "E:arithmetic-overflow",
                        RefusalClass::Limit,
                        "CircuitIr total_toffoli_and overflow",
                    )
                })?;
            total_rotations = total_rotations
                .checked_add(op.total_rotations()?)
                .ok_or_else(|| {
                    Refusal::new(
                        "E:arithmetic-overflow",
                        RefusalClass::Limit,
                        "CircuitIr total_rotations overflow",
                    )
                })?;
        }
        if total_rotations > 0 && t_per_rot == 0 {
            return Err(Refusal::new(
                "E:rot-pricing-zero-t",
                RefusalClass::Rejection,
                "CircuitIr cannot assign t_per_rot=0 when total_rotations > 0",
            ));
        }

        let live_qubits = persistent_qubits
            .checked_add(peak_ancilla_qubits)
            .ok_or_else(|| {
                Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "CircuitIr live_qubits overflow",
                )
            })?;
        let t_arith = total_toffoli_and
            .checked_mul(toff_to_t as u128)
            .ok_or_else(|| {
                Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "CircuitIr t_arith overflow",
                )
            })?;
        let t_rot = total_rotations
            .checked_mul(t_per_rot as u128)
            .ok_or_else(|| {
                Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "CircuitIr t_rot overflow",
                )
            })?;
        let total_t_per_shot = t_arith.checked_add(t_rot).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "CircuitIr total_t_per_shot overflow",
            )
        })?;
        let circuit_ir_sha256 =
            compute_circuit_ir_sha256(&ops, persistent_qubits, t_per_rot, toff_to_t);

        Ok(Self {
            schema_version: CIRCUIT_IR_SCHEMA.to_string(),
            engine_id,
            persistent_qubits,
            peak_ancilla_qubits,
            live_qubits,
            t_per_rot,
            toffoli_to_t: toff_to_t,
            total_toffoli_and,
            total_rotations,
            total_t_per_shot,
            ops,
            circuit_ir_sha256,
        })
    }

    /// Verify all internal `CircuitIr` sum, peak, opcode, and SHA-256 invariants.
    pub fn verify_invariants(&self, toff_to_t: u64) -> Result<(), Refusal> {
        if self.schema_version != CIRCUIT_IR_SCHEMA {
            return Err(Refusal::new(
                "E:circuit-ir-invalid",
                RefusalClass::Rejection,
                format!("unexpected CircuitIr schema_version `{}`", self.schema_version),
            ));
        }
        let rebuilt = Self::from_ops_with_toff_to_t(
            self.engine_id.clone(),
            self.persistent_qubits,
            self.t_per_rot,
            toff_to_t,
            self.ops.clone(),
        )?;
        if &rebuilt != self {
            return Err(Refusal::new(
                "E:circuit-ir-parity-mismatch",
                RefusalClass::Rejection,
                "CircuitIr totals, peak ancilla, or circuit_ir_sha256 do not match ops",
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn circuit_ir_all_12_op_kinds_match_exact_wire_tags_and_codes() {
        let expected: [(QuantumOpKind, u8, &str); 12] = [
            (QuantumOpKind::DualBasisGaussianPrep, 1, "dual_basis_gaussian_prep"),
            (QuantumOpKind::WindowedLookupAdd, 2, "windowed_lookup_add"),
            (QuantumOpKind::CuccaroAdd, 3, "cuccaro_add"),
            (QuantumOpKind::GidneyAdd, 4, "gidney_add"),
            (QuantumOpKind::Stage1Window0RnsMul, 5, "stage1_window0_rns_mul"),
            (QuantumOpKind::DyadicTorusAccum, 6, "dyadic_torus_accum"),
            (QuantumOpKind::TruncatedCrtAccum, 7, "truncated_crt_accum"),
            (QuantumOpKind::SemiclassicalQft, 8, "semiclassical_qft"),
            (QuantumOpKind::PebbleStep, 9, "pebble_step"),
            (QuantumOpKind::SpookyGhostMeasure, 10, "spooky_ghost_measure"),
            (QuantumOpKind::OrderedTwoCtrlModStep, 11, "ordered_two_ctrl_mod_step"),
            (QuantumOpKind::InitCosetPrep, 12, "init_coset_prep"),
        ];
        assert_eq!(QuantumOpKind::ALL.len(), 12);
        for (kind, code, tag) in expected {
            assert_eq!(kind.op_code(), code);
            assert_eq!(QuantumOpKind::from_op_code(code), Some(kind));
            assert_eq!(kind.as_str(), tag);
            let quoted = format!("\"{tag}\"");
            assert_eq!(serde_json::to_string(&kind).unwrap(), quoted);
            assert_eq!(serde_json::from_str::<QuantumOpKind>(&quoted).unwrap(), kind);
        }
        assert_eq!(QuantumOpKind::from_op_code(0), None);
        assert_eq!(QuantumOpKind::from_op_code(13), None);
    }

    #[test]
    fn circuit_ir_pure_sha256_matches_nist_fips_180_4_vectors() {
        assert_eq!(
            sha256_hex_pure(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex_pure(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex_pure(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        assert_eq!(
            sha256_hex_pure(
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            ),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
        );
    }

    #[test]
    fn circuit_ir_exact_sums_roundtrip_and_deny_unknown_fields() {
        let ops = vec![
            QuantumOpIr::new(
                QuantumOpKind::InitCosetPrep,
                "init_coset",
                2048,
                0,
                0,
                1,
                44,
                12822,
                0,
                2,
                0,
                false,
            ),
            QuantumOpIr::new(
                QuantumOpKind::GidneyAdd,
                "gidney_piece_add",
                1068,
                0,
                1,
                2,
                100,
                2136,
                0,
                3116,
                0,
                false,
            ),
            QuantumOpIr::new(
                QuantumOpKind::SemiclassicalQft,
                "qft_readout",
                3029,
                0,
                0,
                0,
                1,
                0,
                3028,
                0,
                0,
                false,
            ),
        ];
        let ir = CircuitIr::from_ops("test_engine", 4277, 64, ops).expect("valid CircuitIr");
        assert_eq!(ir.schema_version, CIRCUIT_IR_SCHEMA);
        assert_eq!(ir.peak_ancilla_qubits, 3116);
        assert_eq!(ir.live_qubits, 7393);
        assert_eq!(ir.total_toffoli_and, 44 * 12822 + 100 * 2136);
        assert_eq!(ir.total_rotations, 3028);
        assert_eq!(ir.total_t_per_shot, 4 * ir.total_toffoli_and + 3028 * 64);
        assert_eq!(ir.circuit_ir_sha256.len(), 64);
        ir.verify_invariants(4).expect("invariants hold");

        let json_s = serde_json::to_string(&ir).unwrap();
        let parsed: CircuitIr = serde_json::from_str(&json_s).unwrap();
        assert_eq!(parsed, ir);

        // Unknown field refused fail-closed on CircuitIr and QuantumOpIr!
        let bad_ir = json_s.replacen('{', r#"{"evil":1,"#, 1);
        assert!(serde_json::from_str::<CircuitIr>(&bad_ir).is_err());

        let op_json = serde_json::to_string(&ir.ops[0]).unwrap();
        let bad_op = op_json.replacen('{', r#"{"evil":1,"#, 1);
        assert!(serde_json::from_str::<QuantumOpIr>(&bad_op).is_err());

        // Regression: GidneyAdd under coherent control MUST refuse with E:measure-under-control!
        let bad_gidney = QuantumOpIr::new(
            QuantumOpKind::GidneyAdd,
            "gidney_under_ctrl",
            64,
            0,
            1,
            2,
            1,
            63,
            0,
            63,
            0,
            true,
        );
        assert_eq!(bad_gidney.validate().unwrap_err().code, "E:measure-under-control");
        assert_eq!(
            CircuitIr::from_ops("test_gidney_ctrl", 128, 0, vec![bad_gidney])
                .unwrap_err()
                .code,
            "E:measure-under-control"
        );
    }
}
