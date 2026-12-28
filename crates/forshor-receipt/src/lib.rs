//! Reconciled Layer-4 Receipt & Live Dependency-DAG Cache Crate.
//!
//! Unifies two disjoint, non-colliding modules:
//!   - `memory_dag`: In-process content-addressed dependency-DAG cache backed by Verus
//!     `guard::{identical, seal, matches}` (`InMemoryDagCache`, plus `memory_dag::DagCache` alias).
//!   - `fs5`: Persistent FS5 SHA-256 atomic directory cache (`Fs5CacheEntry`, `Fs5DagCache`),
//!     re-exported at root with `pub use fs5::Fs5DagCache as DagCache` for `--cache-dir`.
#![forbid(unsafe_code)]

pub mod fs5;
pub mod memory_dag;
pub mod windowed;

pub use windowed::{block_is_complete as windowed_block_is_complete, WINDOWED_BLOCK};

pub use fs5::{
    read_regular_file_checked, sha256_hex, Fs5CacheEntry, Fs5DagCache, Fs5DagCache as DagCache,
    FS5_CACHE_SCHEMA, KERNEL_CACHE_EPOCH,
};

pub fn receipt_frame_bounds_ok(len: u64, max_len: u64) -> bool {
    order_finding_s5::codec_frame_bounds_ok(len, max_len, 0, 64)
}

pub fn receipt_sha256_hex_ok(hex: &str) -> bool {
    hex.len() == 64 && hex.bytes().all(|b| order_finding_s5::codec_is_lower_hex(b))
}
