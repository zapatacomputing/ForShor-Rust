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

/// Price of a batch of Toffoli gates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ToffoliCost {
    /// Total T gates.
    pub t: u128,
    /// Clean helper qubits live during one Toffoli.
    pub helper_clean: u64,
}

/// T count for `count` Toffoli gates under variant `v`; `None` on overflow.
pub fn toffoli_cost(count: u128, v: ToffoliVariant) -> Option<ToffoliCost> {
    let (per, helper_clean) = match v {
        ToffoliVariant::CleanHelper4T => (4u128, if count == 0 { 0 } else { 1 }),
        ToffoliVariant::AncillaFree7T => (7u128, 0),
    };
    Some(ToffoliCost {
        t: count.checked_mul(per)?,
        helper_clean,
    })
}
