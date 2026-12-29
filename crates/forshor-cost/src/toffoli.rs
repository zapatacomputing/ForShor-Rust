//! The one T-per-Toffoli pricer.

pub use forshor_schema::toffoli::{toffoli_cost, ToffoliCost, ToffoliVariant};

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
