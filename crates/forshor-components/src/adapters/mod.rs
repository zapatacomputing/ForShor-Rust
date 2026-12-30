//! Generic Layer-2 adapters wrapping existing slot traits (`QromLookupProvider`, `ModMulSlot`).
//! Zero sibling-provider coupling, zero floats, `#![forbid(unsafe_code)]`.

pub mod anf_uncompute;
pub mod disjoint_reserve;
pub mod window_trim;

pub use anf_uncompute::{AnfUncompute, AnfUncomputeWrap};
pub use disjoint_reserve::{DisjointReserve, RegisterSet};
pub use window_trim::{TrimAdapter, TrimReceipt};
