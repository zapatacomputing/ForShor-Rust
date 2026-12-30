//! Shared Layer-4 leaf helpers for legacy #397 parity crates.
//!
//! Eliminates all cross-crate `include!()` / `#[path = "../../..."]` escapes
//! (`S2-ADV-13`) while preserving 100% numerical and structural parity.
#![forbid(unsafe_code)]

pub mod borrow_row;
pub mod census_product;
pub mod census_table;
pub mod classify;
pub mod dims;
pub mod precision;
pub mod scaled_member;
pub mod selection;
pub mod synthesis_data;
pub mod unsigned;

// Tests of the direct bound and rotation price (compiled by the verified build's unit-test mode).
#[cfg(test)]
extern crate self as legacy_shared;
#[cfg(test)]
mod direct_ext_tests;

pub type HybridResult<T, E = &'static str> = std::result::Result<T, E>;

#[derive(Default, Clone, Copy)]
pub struct HybridCost {
    pub base: u64,
    pub rot: u64,
}

impl HybridCost {
    pub fn add(&mut self, other: HybridCost, copies: u64) -> HybridResult<()> {
        let sum = |a: u64, b: u64| {
            b.checked_mul(copies)
                .and_then(|v| a.checked_add(v))
                .ok_or("AF hybrid count overflow")
        };
        self.base = sum(self.base, other.base)?;
        self.rot = sum(self.rot, other.rot)?;
        Ok(())
    }
}
