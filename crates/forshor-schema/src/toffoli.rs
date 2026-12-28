//! Dirty-target Toffoli construction choice, declared per submission.
use serde::{Deserialize, Serialize};

/// Which circuit builds each Toffoli. There is no default: it is declared.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum ToffoliVariant {
    /// 4 T plus one clean helper qubit live during the gate.
    #[serde(rename = "clean_helper_4t")]
    CleanHelper4T,
    /// 7 T, no helper qubit.
    #[serde(rename = "ancilla_free_7t")]
    AncillaFree7T,
}
