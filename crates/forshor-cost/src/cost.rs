//! Exact cost types shared by every pricer.

use forshor_schema::budget::ErrorUnit;
use forshor_schema::rational::Rational;
use num_bigint::BigUint;
use serde::{Deserialize, Serialize};

mod biguint_dec {
    use num_bigint::BigUint;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(v: &BigUint, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(v)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<BigUint, D::Error> {
        let t = String::deserialize(d)?;
        if t.is_empty() || !t.bytes().all(|b| b.is_ascii_digit()) || (t.len() > 1 && t.starts_with('0')) {
            return Err(serde::de::Error::custom("units60_malformed"));
        }
        t.parse().map_err(serde::de::Error::custom)
    }
}

/// One error-budget item. `node` and `occurrences` are storage fields:
/// semantically one item per occurrence, stored compressed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ErrorItem {
    pub name: String,
    pub unit: ErrorUnit,
    /// The item's bound in 10^-60 units, rounded up at item creation.
    #[serde(with = "biguint_dec")]
    pub units60: BigUint,
    pub weight: Rational,
    pub node: u32,
    pub occurrences: u128,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeafItem {
    /// Length 2 or 3.
    pub shape: Vec<u32>,
    pub form: String,
    pub count: u64,
    pub t_exact: Rational,
    pub peak: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cost {
    pub t_exact: Rational,
    pub toffoli: u128,
    pub peak_qubits: u64,
    pub error_items: Vec<ErrorItem>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub leaf_items: Vec<LeafItem>,
}

impl Cost {
    pub fn t_ceil(&self) -> BigUint {
        self.t_exact.ceil()
    }

    /// Σ occurrences × weight × units60 / 10^60, computed exactly.
    pub fn ledger_total(&self) -> Rational {
        let mut acc = Rational::from_int(0);
        for it in &self.error_items {
            let units = &it.units60 * BigUint::from(it.occurrences);
            let term = it.weight.mul(&Rational::from_units_1e60(&units));
            acc = acc.add(&term);
        }
        acc
    }
}
