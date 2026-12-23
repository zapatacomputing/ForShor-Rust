#![forbid(unsafe_code)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Remaining slots in a bounded window, clamped to zero when overfilled.
#[cfg_attr(verus_keep_ghost, verus_builtin_macros::verus_spec(result =>
    ensures result == (if used < capacity { capacity - used } else { 0 })
))]
pub fn headroom(capacity: u8, used: u8) -> u8 {
    if used >= capacity {
        0
    } else {
        capacity - used
    }
}
