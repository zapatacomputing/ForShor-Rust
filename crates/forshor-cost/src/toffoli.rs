//! The one T-per-Toffoli pricer.

pub use forshor_schema::toffoli::ToffoliVariant;

/// Price of a batch of Toffoli gates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ToffoliCost {
    /// Total T gates.
    pub t: u128,
    /// Clean helper qubits live during one Toffoli. This is a lifetime, not a
    /// peak add: the peak fold absorbs it when a clean qubit is already idle,
    /// and callers must not add it to a peak directly.
    pub helper_clean: u64,
}

/// T count for `count` Toffoli gates under variant `v`; `None` on overflow.
pub fn toffoli_cost(count: u128, v: ToffoliVariant) -> Option<ToffoliCost> {
    let (per, helper_clean) = match v {
        ToffoliVariant::CleanHelper4T => (4u128, if count == 0 { 0 } else { 1 }),
        ToffoliVariant::AncillaFree7T => (7u128, 0),
    };
    Some(ToffoliCost { t: count.checked_mul(per)?, helper_clean })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn toffoli_variants_priced() {
        assert_eq!(toffoli_cost(356_354, ToffoliVariant::AncillaFree7T), Some(ToffoliCost{t: 2_494_478, helper_clean: 0}));
        assert_eq!(toffoli_cost(356_354, ToffoliVariant::CleanHelper4T), Some(ToffoliCost{t: 1_425_416, helper_clean: 1}));
        assert_eq!(toffoli_cost(0, ToffoliVariant::CleanHelper4T), Some(ToffoliCost{t: 0, helper_clean: 0}));
    }
    #[test]
    fn overflow_is_none() {
        assert_eq!(toffoli_cost(u128::MAX, ToffoliVariant::AncillaFree7T), None);
    }
    #[test]
    fn unknown_variant_refused() {
        assert!(serde_json::from_str::<ToffoliVariant>("\"relative_phase\"").is_err());
        assert_eq!(serde_json::from_str::<ToffoliVariant>("\"clean_helper_4t\"").unwrap(), ToffoliVariant::CleanHelper4T);
        assert_eq!(serde_json::from_str::<ToffoliVariant>("\"ancilla_free_7t\"").unwrap(), ToffoliVariant::AncillaFree7T);
    }
}
