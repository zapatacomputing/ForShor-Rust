//! Error-budget unit types.

use serde::{Deserialize, Serialize};

/// The norm in which an error item's bound is stated.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ErrorUnit {
    OperatorNorm,
    HalfDiamond,
}
