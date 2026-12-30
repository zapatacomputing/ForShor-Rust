//! Layer-2 Minimal Internal Adder & QROM Trait Contracts (`#![forbid(unsafe_code)]`).
//!
//! Pure safe Rust, 100% float-free integer arithmetic, zero sibling-provider deps.
#![forbid(unsafe_code)]

use forshor_schema::toffoli::ToffoliVariant;
use forshor_schema::{QuantumOpKind, Refusal};

/// Adder resource & opcode report emitted by `AdderSlot`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdderSlotOutput {
    pub op_kind: QuantumOpKind,
    pub toffoli_and_per_add: u64,
    pub ancilla_qubits: u64,
    /// Borrowed dirty qubits (restored after addition, 0 live).
    pub borrowed_dirty_qubits: u64,
    /// Declared dirty-target Toffoli variant (`None` for clean-target adders).
    pub toffoli_variant: Option<ToffoliVariant>,
    /// Pure single-qubit Z-rotations per addition (`0` for Toffoli/AND adders).
    pub rotations_per_add: u64,
    /// Certified T-gates per rotation for this adder (`0` when `rotations_per_add == 0`).
    pub rot_t_per_rot: u64,
}

/// Pluggable quantum integer adder contract (Cuccaro, Gidney, TTK, HybridPiece, or custom).
pub trait AdderSlot: Send + Sync {
    fn slot_id(&self) -> &'static str;
    fn label(&self) -> String {
        self.slot_id().to_string()
    }
    fn evaluate_adder(
        &self,
        width_bits: u64,
        is_controlled: bool,
    ) -> Result<AdderSlotOutput, Refusal>;
}

/// Classical-table QROM lookup report emitted by `QromSlot`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QromSlotOutput {
    pub toffoli_and: u64,
    pub ancilla_qubits: u64,
}

/// Pluggable classical-table QROM lookup contract.
pub trait QromSlot: Send + Sync {
    fn slot_id(&self) -> &'static str;
    fn evaluate_qrom(
        &self,
        table_entries: u64,
        word_bits: u64,
    ) -> Result<QromSlotOutput, Refusal>;
}

#[cfg(test)]
mod tests {
    use super::*;

    struct CuccaroInternalSlot;
    impl AdderSlot for CuccaroInternalSlot {
        fn slot_id(&self) -> &'static str {
            "cuccaro_internal"
        }
        fn evaluate_adder(
            &self,
            width_bits: u64,
            is_controlled: bool,
        ) -> Result<AdderSlotOutput, Refusal> {
            Ok(AdderSlotOutput {
                op_kind: QuantumOpKind::CuccaroAdd,
                toffoli_and_per_add: width_bits.saturating_mul(if is_controlled { 3 } else { 2 }),
                ancilla_qubits: 1,
                borrowed_dirty_qubits: 0,
                toffoli_variant: None,
                rotations_per_add: 0,
                rot_t_per_rot: 0,
            })
        }
    }

    #[test]
    fn internal_adder_slot_contract_works() {
        let slot: &dyn AdderSlot = &CuccaroInternalSlot;
        assert_eq!(slot.slot_id(), "cuccaro_internal");
        assert_eq!(slot.label(), "cuccaro_internal");
        let out = slot.evaluate_adder(16, false).unwrap();
        assert_eq!(out.op_kind, QuantumOpKind::CuccaroAdd);
        assert_eq!(out.toffoli_and_per_add, 32);
        assert_eq!(out.ancilla_qubits, 1);
    }
}
