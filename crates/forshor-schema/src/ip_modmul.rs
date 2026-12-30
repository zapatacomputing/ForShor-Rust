//! Layer-0 Declarative Schema for In-Place Modular Multiplication
//! `|x> -> |a * x mod N>` in `(Z/NZ)^*` (`forshor.ip_modmul/v1`).
//!
//! Enforces:
//!   - Operand modulus width `n in 128..=16_384` (`E:ip-modmul-width-range`).
//!   - Strict `ExtReg` reserve disjointness : `active ∩ reserve == ∅`
//!     and pairwise uniqueness within `active` and `reserve` (`E:reserve-register-alias`).
//!   - Exact rational error budget (`ExactRat` / `BigRat`, zero floats):
//!     `DialogExact` requires `0/1`; `DialogApprox` requires `0 < eps < 1` and
//!     honest assurance ceiling `<= S4/BOUND`.
//!   - Coherent-control & dirty-adder bridge checks (`E:measure-under-control`,
//!     `E:adjoint-of-measurement`, `E:global-phase-minus-i`, `E:dirty-garbage-leak`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), zero floats, strict
//! `#[serde(deny_unknown_fields)]`.
#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::envelope::{AssuranceGrade, CostBasis, Refusal, RefusalClass};
use crate::ingress::pre_scan_json_object;
use crate::rotation_pricing::BigRat;
use crate::subroutine_ty::ExactRat;

pub const IP_MODMUL_SCHEMA: &str = "forshor.ip_modmul/v1";
pub const MIN_IP_MODMUL_WIDTH: u64 = 128;
pub const MAX_IP_MODMUL_WIDTH: u64 = 16_384;
pub const MAX_EXT_REG_ID: u64 = 65_536;

/// In-place modular multiplication algorithm family in `(Z/NZ)^*`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IpModMulVariant {
    /// Pair of out-of-place/inverse steps (`|x>|0> -> |x>|ax mod N> -> |ax mod N>|0>`).
    BeauregardPair,
    /// Exact in-place modular multiplication with clean ancilla restoration (`S5/EXACT` target).
    DialogExact,
    /// Bounded approximate in-place modular multiplication (`<= S4/BOUND`).
    DialogApprox,
}

/// Disjoint active and reserve register allocation (`ExtReg`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtReg {
    pub active: Vec<u64>,
    pub reserve: Vec<u64>,
}

impl ExtReg {
    /// Enforce pairwise disjointness across `active`, `reserve`, and `active ∩ reserve == ∅`.
    pub fn validate(&self) -> Result<(), Refusal> {
        if self.active.is_empty() {
            return Err(Refusal::new(
                "E:reserve-register-alias",
                RefusalClass::Rejection,
                "ExtReg.active must declare at least one register",
            ));
        }
        let mut active_set: BTreeSet<u64> = BTreeSet::new();
        for &r in &self.active {
            if r == 0 || r > MAX_EXT_REG_ID {
                return Err(Refusal::new(
                    "E:reserve-register-alias",
                    RefusalClass::Rejection,
                    format!("ExtReg.active register_id {r} outside 1..={MAX_EXT_REG_ID}"),
                ));
            }
            if !active_set.insert(r) {
                return Err(Refusal::new(
                    "E:reserve-register-alias",
                    RefusalClass::Rejection,
                    format!("duplicate register_id {r} in ExtReg.active"),
                ));
            }
        }
        let mut reserve_set: BTreeSet<u64> = BTreeSet::new();
        for &r in &self.reserve {
            if r == 0 || r > MAX_EXT_REG_ID {
                return Err(Refusal::new(
                    "E:reserve-register-alias",
                    RefusalClass::Rejection,
                    format!("ExtReg.reserve register_id {r} outside 1..={MAX_EXT_REG_ID}"),
                ));
            }
            if !reserve_set.insert(r) {
                return Err(Refusal::new(
                    "E:reserve-register-alias",
                    RefusalClass::Rejection,
                    format!("duplicate register_id {r} in ExtReg.reserve"),
                ));
            }
            if active_set.contains(&r) {
                return Err(Refusal::new(
                    "E:reserve-register-alias",
                    RefusalClass::Rejection,
                    format!(
                        "reserve-disjointness violation: ExtReg.reserve register_id {r} aliases ExtReg.active"
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Complete declarative in-place modular multiplication request (`forshor.ip_modmul/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IpModMulSpec {
    pub schema: String,
    pub variant: IpModMulVariant,
    pub operand_width_n: u64,
    pub ext_reg: ExtReg,
    pub error_budget: ExactRat,
    pub under_coherent_control: bool,
    pub under_adjoint: bool,
    pub uses_midcircuit_mx: bool,
    pub global_phase_exact: bool,
    pub dirty_ancilla_restored: bool,
    pub cost_basis: CostBasis,
    pub claimed_assurance: AssuranceGrade,
}

impl IpModMulSpec {
    /// Strict RFC-8259 fail-closed JSON ingress followed by full validation.
    pub fn parse_json(raw: &str) -> Result<Self, Refusal> {
        pre_scan_json_object(raw.as_bytes())?;
        let spec: Self = serde_json::from_str(raw).map_err(|e| {
            let msg = e.to_string();
            let code = if msg.contains("unknown field") {
                "E:parse-unknown-field"
            } else if msg.contains("missing field") {
                "E:parse-missing-field"
            } else {
                "E:parse-type-error"
            };
            Refusal::new(code, RefusalClass::Rejection, format!("ip_modmul parse error: {msg}"))
        })?;
        spec.validate()?;
        Ok(spec)
    }

    /// Honest assurance ceiling determined by variant and cost basis.
    pub const fn honest_assurance_ceiling(&self) -> AssuranceGrade {
        match (self.variant, self.cost_basis) {
            (_, CostBasis::Model | CostBasis::Empirical | CostBasis::Heuristic) => {
                AssuranceGrade::S2
            }
            (IpModMulVariant::DialogApprox, _) => AssuranceGrade::S4,
            (IpModMulVariant::BeauregardPair, CostBasis::Fit) => AssuranceGrade::S3,
            (IpModMulVariant::BeauregardPair, _) => AssuranceGrade::S5,
            (IpModMulVariant::DialogExact, CostBasis::Exact | CostBasis::Bound | CostBasis::Convention) => {
                AssuranceGrade::S5
            }
            (IpModMulVariant::DialogExact, CostBasis::Fit) => AssuranceGrade::S4,
        }
    }

    /// Validate operand width, `ExtReg` disjointness, exact rational error budget,
    /// control/adjoint/dirty-adder bridge soundness, and anti-promotion bounds.
    pub fn validate(&self) -> Result<(), Refusal> {
        self.validate_with_small_witness(false)
    }

    /// Validate with optional small-witness width allowance (`2..=16_384`).
    pub fn validate_with_small_witness(&self, allow_small: bool) -> Result<(), Refusal> {
        if self.schema != IP_MODMUL_SCHEMA {
            return Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!(
                    "unsupported ip_modmul schema {:?}; expected {:?}",
                    self.schema, IP_MODMUL_SCHEMA
                ),
            ));
        }
        let min_w = if allow_small { 2 } else { MIN_IP_MODMUL_WIDTH };
        if !(min_w..=MAX_IP_MODMUL_WIDTH).contains(&self.operand_width_n) {
            return Err(Refusal::new(
                "E:ip-modmul-width-range",
                RefusalClass::Limit,
                format!(
                    "operand_width_n {} outside allowed range {}..={}",
                    self.operand_width_n, min_w, MAX_IP_MODMUL_WIDTH
                ),
            ));
        }

        // ExtReg active ∩ reserve == ∅.
        self.ext_reg.validate()?;

        // Control, adjoint, and dirty-adder global-phase / dirty-ancilla soundness checks.
        if self.uses_midcircuit_mx {
            if self.under_coherent_control {
                return Err(Refusal::new(
                    "E:measure-under-control",
                    RefusalClass::Rejection,
                    "ip_modmul with uses_midcircuit_mx=true cannot execute under coherent control",
                ));
            }
            if self.under_adjoint {
                return Err(Refusal::new(
                    "E:adjoint-of-measurement",
                    RefusalClass::Rejection,
                    "ip_modmul with uses_midcircuit_mx=true cannot execute under unitary adjoint",
                ));
            }
        }
        if self.under_coherent_control && !self.global_phase_exact {
            return Err(Refusal::new(
                "E:global-phase-minus-i",
                RefusalClass::Rejection,
                "dirty-adder bridge violation: global_phase_exact=false under coherent control requires the S = diag(1, i) phase fixup",
            ));
        }
        if (self.under_coherent_control || self.under_adjoint) && !self.dirty_ancilla_restored {
            return Err(Refusal::new(
                "E:dirty-garbage-leak",
                RefusalClass::Rejection,
                "dirty-adder bridge violation: dirty_ancilla_restored=false under coherent control or adjoint requires Bennett clean uncompute",
            ));
        }

        // Exact rational error-budget checks (zero floats!).
        let eps = self.error_budget.to_bigrat()?;
        let one = BigRat::one();
        if eps.is_negative() {
            return Err(Refusal::new(
                "E:ip-modmul-error-invalid",
                RefusalClass::Rejection,
                "ip_modmul error_budget must be >= 0",
            ));
        }
        if eps.cmp_rat(&one) != Ordering::Less {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Rejection,
                "ip_modmul error_budget must satisfy < 1",
            ));
        }
        match self.variant {
            IpModMulVariant::DialogExact => {
                if !eps.is_zero() {
                    return Err(Refusal::new(
                        "E:ip-modmul-error-invalid",
                        RefusalClass::Rejection,
                        "DialogExact variant requires exact error_budget == 0/1",
                    ));
                }
            }
            IpModMulVariant::DialogApprox => {
                if !eps.is_positive() {
                    return Err(Refusal::new(
                        "E:ip-modmul-error-invalid",
                        RefusalClass::Rejection,
                        "DialogApprox variant requires strictly positive rational error_budget > 0",
                    ));
                }
            }
            IpModMulVariant::BeauregardPair => {}
        }

        // Honest assurance anti-promotion.
        let ceiling = self.honest_assurance_ceiling();
        if self.claimed_assurance.rank() > ceiling.rank() {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                format!(
                    "claimed_assurance {} exceeds honest ceiling {} for ({:?}, {:?})",
                    self.claimed_assurance.as_str(),
                    ceiling.as_str(),
                    self.variant,
                    self.cost_basis
                ),
            ));
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_dialog_exact() -> IpModMulSpec {
        IpModMulSpec {
            schema: IP_MODMUL_SCHEMA.to_string(),
            variant: IpModMulVariant::DialogExact,
            operand_width_n: 2048,
            ext_reg: ExtReg {
                active: vec![1, 2, 3],
                reserve: vec![4, 5],
            },
            error_budget: ExactRat::zero(),
            under_coherent_control: true,
            under_adjoint: false,
            uses_midcircuit_mx: false,
            global_phase_exact: true,
            dirty_ancilla_restored: true,
            cost_basis: CostBasis::Exact,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn pc_a8_valid_dialog_exact_and_boundaries() {
        for n in [128u64, 2048, 16_384] {
            let mut spec = valid_dialog_exact();
            spec.operand_width_n = n;
            let raw = serde_json::to_string(&spec).unwrap();
            let parsed = IpModMulSpec::parse_json(&raw).unwrap();
            assert_eq!(parsed.operand_width_n, n);
        }
    }

    #[test]
    fn pc_a8_valid_dialog_approx_and_beauregard_pair() {
        let mut approx = valid_dialog_exact();
        approx.variant = IpModMulVariant::DialogApprox;
        approx.error_budget = ExactRat::from_u128(1, 100_000).unwrap();
        approx.cost_basis = CostBasis::Bound;
        approx.claimed_assurance = AssuranceGrade::S4;
        assert!(approx.validate().is_ok());

        let mut pair = valid_dialog_exact();
        pair.variant = IpModMulVariant::BeauregardPair;
        pair.cost_basis = CostBasis::Model;
        pair.claimed_assurance = AssuranceGrade::S2;
        assert!(pair.validate().is_ok());
    }

    #[test]
    fn nc_a8_refuses_width_out_of_range() {
        let mut lo = valid_dialog_exact();
        lo.operand_width_n = 127;
        assert_eq!(lo.validate().unwrap_err().code, "E:ip-modmul-width-range");

        let mut hi = valid_dialog_exact();
        hi.operand_width_n = 16_385;
        assert_eq!(hi.validate().unwrap_err().code, "E:ip-modmul-width-range");
    }

    #[test]
    fn nc_a8_b10_refuses_extreg_reserve_alias_and_duplicates() {
        let mut aliased = valid_dialog_exact();
        aliased.ext_reg.reserve.push(2);
        assert_eq!(
            aliased.validate().unwrap_err().code,
            "E:reserve-register-alias"
        );

        let mut dup = valid_dialog_exact();
        dup.ext_reg.reserve.push(4);
        assert_eq!(dup.validate().unwrap_err().code, "E:reserve-register-alias");
    }

    #[test]
    fn nc_a8_refuses_error_budget_and_assurance_overclaim() {
        let mut exact_err = valid_dialog_exact();
        exact_err.error_budget = ExactRat::from_u128(1, 1000).unwrap();
        assert_eq!(
            exact_err.validate().unwrap_err().code,
            "E:ip-modmul-error-invalid"
        );

        let mut approx_zero = valid_dialog_exact();
        approx_zero.variant = IpModMulVariant::DialogApprox;
        approx_zero.cost_basis = CostBasis::Bound;
        approx_zero.claimed_assurance = AssuranceGrade::S4;
        assert_eq!(
            approx_zero.validate().unwrap_err().code,
            "E:ip-modmul-error-invalid"
        );

        let mut approx_over = approx_zero.clone();
        approx_over.error_budget = ExactRat::one();
        assert_eq!(
            approx_over.validate().unwrap_err().code,
            "E:error-budget-exceeded"
        );

        let mut promo = valid_dialog_exact();
        promo.variant = IpModMulVariant::DialogApprox;
        promo.error_budget = ExactRat::from_u128(1, 10_000).unwrap();
        promo.cost_basis = CostBasis::Bound;
        promo.claimed_assurance = AssuranceGrade::S5;
        assert_eq!(promo.validate().unwrap_err().code, "E:assurance-promotion");
    }

    #[test]
    fn nc_a8_b2_refuses_unwrapped_phase_dirty_and_mx_under_control() {
        let mut minus_i = valid_dialog_exact();
        minus_i.global_phase_exact = false;
        assert_eq!(
            minus_i.validate().unwrap_err().code,
            "E:global-phase-minus-i"
        );

        let mut dirty = valid_dialog_exact();
        dirty.dirty_ancilla_restored = false;
        assert_eq!(dirty.validate().unwrap_err().code, "E:dirty-garbage-leak");

        let mut mx = valid_dialog_exact();
        mx.uses_midcircuit_mx = true;
        assert_eq!(mx.validate().unwrap_err().code, "E:measure-under-control");
    }
}
