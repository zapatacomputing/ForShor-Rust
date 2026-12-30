//! Error-budget unit types.

use num_bigint::BigUint;
use serde::{Deserialize, Serialize};

/// The norm in which an error item's bound is stated.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ErrorUnit {
    OperatorNorm,
    HalfDiamond,
}

/// Optional atlas selector on an `adaptive-b3` `submitted_primitive` declaration;
/// absent means `Auto` (coarsest pinned atlas whose weighted claim fits the share).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PrimitiveAtlas {
    #[default]
    #[serde(rename = "auto")]
    Auto,
    #[serde(rename = "standalone")]
    Standalone,
    #[serde(rename = "2^-40")]
    Pow2Neg40,
    #[serde(rename = "2^-41")]
    Pow2Neg41,
    #[serde(rename = "2^-45")]
    Pow2Neg45,
}

/// The rule that fixes the error pool and what each unit weighs in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BudgetRule {
    /// Half the board's delta: the pool every published board is priced in.
    V111BLite,
    /// The board's whole delta, with every unit at full weight.
    V120PoolDelta,
}

/// An item's weight in the pool, as an exact fraction. Never a float: an error
/// budget is decided on exact integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Weight {
    pub num: u32,
    pub den: u32,
}

impl BudgetRule {
    /// The rule every published board is priced under. Flipping it moves the
    /// pool and every half-diamond weight together; nothing else names them.
    pub const ACTIVE: BudgetRule = BudgetRule::V111BLite;

    /// The rule's stable identifier, recorded in every ledger it decides.
    pub fn id(self) -> &'static str {
        match self {
            BudgetRule::V111BLite => "pool-half-delta-hd-half/v1",
            BudgetRule::V120PoolDelta => "pool-delta-factor-one/v1",
        }
    }

    /// `units` of `unit`, weighted by this rule and rounded up, in the same
    /// scale as `units`.
    pub fn charge(self, unit: ErrorUnit, units: &BigUint) -> BigUint {
        let w = self.weight(unit);
        (units * w.num + (w.den - 1)) / w.den
    }

    /// The pool in units of 10^-60: delta/2 = 5 * 10^57 at delta = 1e-2, or
    /// the whole delta = 10^58.
    pub fn pool(self) -> BigUint {
        let ten = BigUint::from(10u32);
        match self {
            BudgetRule::V111BLite => BigUint::from(5u32) * ten.pow(57),
            BudgetRule::V120PoolDelta => ten.pow(58),
        }
    }

    /// What one item of `unit` weighs under this rule. A half-diamond distance
    /// bounds twice the operator-norm error it stands for, so it counts half
    /// under the half pool; the full pool charges every unit in full.
    pub fn weight(self, unit: ErrorUnit) -> Weight {
        match (self, unit) {
            (BudgetRule::V111BLite, ErrorUnit::HalfDiamond) => Weight { num: 1, den: 2 },
            _ => Weight { num: 1, den: 1 },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;

    #[test]
    fn budget_rule_pools_in_units_of_1e_minus_60() {
        let ten = BigUint::from(10u32);
        assert_eq!(BudgetRule::V111BLite.pool(), BigUint::from(5u32) * ten.pow(57));
        assert_eq!(BudgetRule::V120PoolDelta.pool(), ten.pow(58));
    }

    #[test]
    fn budget_rule_ids_and_charges() {
        assert_eq!(BudgetRule::V111BLite.id(), "pool-half-delta-hd-half/v1");
        assert_eq!(BudgetRule::V120PoolDelta.id(), "pool-delta-factor-one/v1");
        assert_eq!(BudgetRule::ACTIVE, BudgetRule::V111BLite);
        let three = BigUint::from(3u32);
        assert_eq!(BudgetRule::V111BLite.charge(ErrorUnit::HalfDiamond, &three), BigUint::from(2u32));
        assert_eq!(BudgetRule::V111BLite.charge(ErrorUnit::OperatorNorm, &three), three);
        assert_eq!(BudgetRule::V120PoolDelta.charge(ErrorUnit::HalfDiamond, &three), three);
    }

    #[test]
    fn budget_rule_weights_are_exact() {
        let half = Weight { num: 1, den: 2 };
        let one = Weight { num: 1, den: 1 };
        assert_eq!(BudgetRule::V111BLite.weight(ErrorUnit::HalfDiamond), half);
        assert_eq!(BudgetRule::V111BLite.weight(ErrorUnit::OperatorNorm), one);
        assert_eq!(BudgetRule::V120PoolDelta.weight(ErrorUnit::HalfDiamond), one);
        assert_eq!(BudgetRule::V120PoolDelta.weight(ErrorUnit::OperatorNorm), one);
    }
}
