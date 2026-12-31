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

// Compile-time link tying the Verus arithmetic width and shift bounds to the shared geometry limits.
const _: () = assert!(
    forshor_schema::geometry::limits::MAX_ROOT_WIDTH == tariffs::ARITH_WIDTH_BOUND
        && forshor_schema::geometry::limits::MAX_SHIFT == forshor_schema::geometry::MAX_SHIFT_BITS
        && forshor_kernel_op_ir::MAX_OP_WIDTH_BITS >= forshor_schema::geometry::limits::MAX_ROOT_WIDTH
);

#[cfg(test)]
mod width_bound_tests {
    #[test]
    fn kernel_bounds_match_geometry_limits() {
        assert_eq!(
            forshor_schema::geometry::limits::MAX_ROOT_WIDTH,
            tariffs::ARITH_WIDTH_BOUND
        );
        assert_eq!(
            forshor_schema::geometry::limits::MAX_SHIFT,
            forshor_schema::geometry::MAX_SHIFT_BITS
        );
        assert!(
            forshor_kernel_op_ir::MAX_OP_WIDTH_BITS
                >= forshor_schema::geometry::limits::MAX_ROOT_WIDTH
        );
    }
}
