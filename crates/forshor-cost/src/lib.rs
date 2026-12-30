//! Layer 3: Hierarchical `CompPlanIR` Compiler, Verus-Checked `CircuitIr` Emitter
//! (`forshor-kernel-op-ir`, 11/11 live), & Float-Free Shared Rotation Pricing.
//! Zero silent saturation (`checked_mul` -> `RefusalClass::Limit`), zero hardcoded `S5`.
#![forbid(unsafe_code)]

pub mod circuit_ir;
pub mod comp_plan;
pub mod cost;
pub mod decode_comp_plan;
pub mod design;
pub mod exact_ledger;
pub mod legacy_fit;
pub mod subroutine_ir;
pub mod toffoli;

#[cfg(test)]
extern crate self as forshor_cost;

pub use circuit_ir::{
    ceil_div_u128_to_u64, emit_board_circuit_ir, emit_circuit_ir_from_bill,
    verify_circuit_ir_with_verus, BoardCircuitIrSpec,
};
pub use comp_plan::compile_comp_plan;
pub use cost::{Cost, ErrorItem, LeafItem};
pub use decode_comp_plan::decode_comp_plan;
pub use forshor_schema::rotation_pricing;
pub use subroutine_ir::{emit_subroutine_ir_v2, DefaultSubroutineIrEmitter};
