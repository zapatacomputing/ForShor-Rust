//! The exact error ledger of one compose instance.
//!
//! The run's error is bounded by the triangle inequality over its items: the
//! rotation pool, the IQFT tail, verified preparations and every transform,
//! primitive and leaf reservation. Each item is carried as its own bound in
//! units of 10^-60, rounded up once (exact whenever the bound is a multiple of
//! the unit, e.g. any dyadic bound 2^-b with b <= 60). The total is the exact
//! sum of those item bounds, so it is an upper bound of the true sum and never
//! more than one unit per item above it, unlike a sum of per-item whole-ppb
//! ceilings.
//!
//! Every conversion, sum and comparison here is `forshor_cost::exact_ledger`,
//! which decides them in the Verus-verified kernel (sixty decimal digits, no
//! rounding, strict comparison with the pool).
use crate::json::Result;
use forshor_cost::exact_ledger as ledger;
use forshor_schema::budget::{BudgetRule, ErrorUnit};
use num_bigint::BigUint as Nat;
use num_traits::Zero;
use serde_json::{json, Value};

/// The rule every board prices under: the pool and each unit's weight.
const RULE: BudgetRule = BudgetRule::ACTIVE;

pub fn from_ppb(ppb: u64) -> Nat {
    ledger::units_of_ppb(ppb)
}

/// A bound held in units of 2^-128, re-expressed in units of 10^-60 (rounded up).
pub fn from_2neg128(units: &Nat) -> Nat {
    ledger::units_of_2neg128(units)
}

fn parse_units(v: &Value) -> Option<Nat> {
    v.as_str().and_then(|s| s.parse::<Nat>().ok())
}

struct Item {
    name: String,
    /// What the item takes from the pool, in whole ppb: its own ceiling
    /// weighted by the rule's weight for `unit`, rounded up.
    ppb: u64,
    /// The item's bound in `unit`, in units of 10^-60.
    units: Nat,
    unit: ErrorUnit,
}

/// The unit an evidence record states its bound in; operator norm unless it
/// says otherwise.
fn unit_of(ev: &Value) -> ErrorUnit {
    match ev["error_unit"].as_str() {
        Some("half_diamond") => ErrorUnit::HalfDiamond,
        _ => ErrorUnit::OperatorNorm,
    }
}

fn unit_label(unit: ErrorUnit) -> &'static str {
    match unit {
        ErrorUnit::OperatorNorm => "operator_norm",
        ErrorUnit::HalfDiamond => "half_diamond",
    }
}

/// The whole-ppb charge of a `ppb` ceiling stated in `unit`, rounded up.
pub fn charged_ppb(ppb: u64, unit: ErrorUnit) -> u64 {
    u64::try_from(RULE.charge(unit, &Nat::from(ppb))).unwrap_or(u64::MAX)
}

#[derive(Default)]
pub struct Ledger {
    items: Vec<Item>,
}

impl Ledger {
    /// Add an item with its whole-ppb ceiling and, when the producer reported
    /// it, its bound in units of 10^-60. Without one the ppb ceiling is used
    /// (an upper bound). A finer bound can never exceed its own ceiling; if a
    /// producer reports one that does, the larger is kept.
    fn push(&mut self, name: &str, ppb: u64, units: Option<Nat>) {
        self.push_unit(name, ppb, units, ErrorUnit::OperatorNorm);
    }

    fn push_unit(&mut self, name: &str, ppb: u64, units: Option<Nat>, unit: ErrorUnit) {
        let ceiling = from_ppb(ppb);
        let units = match units {
            Some(u) if u <= ceiling => u,
            _ => ceiling,
        };
        if ppb == 0 && units.is_zero() {
            return;
        }
        // The producer states the unit of its bound; the pool weights it.
        self.items.push(Item {
            name: name.to_owned(),
            ppb: charged_ppb(ppb, unit),
            units,
            unit,
        });
    }

    pub fn push_exact(&mut self, name: &str, ppb: u64, units: Nat) {
        self.push(name, ppb, Some(units));
    }

    /// The transform, primitive and leaf reservations of `receipt`, whose
    /// whole-ppb ceilings sum to `transform_ppb`. Anything the receipt does not
    /// itemize is kept at its ppb ceiling, so the ledger never under-counts.
    pub fn push_transforms(&mut self, receipt: &Value, transform_ppb: u64) -> Result<()> {
        let before = self.items.len();
        let ppb_of = |v: &Value| v.as_u64().unwrap_or(0);
        if let Some(h) = receipt.get("hrs") {
            self.push("hrs_comparator_cuts", ppb_of(&h["charged_ppb"]), parse_units(&h["charged_units60"]));
        }
        if let Some(k) = receipt.get("selective_kick") {
            let d = &k["details"];
            let upper = parse_units(&d["distance_upper_units_2neg96"])
                .or_else(|| parse_units(&d["budget"]["distance_upper_units_2neg96"]));
            // 2 sin(pi d) <= (710/113) d, d in units of 2^-96.
            let units = upper.map(|u| {
                ledger::ceil_div(&(u * 710u32 * ledger::one()), &(Nat::from(113u32) << 96usize))
            });
            self.push("selective_kick", ppb_of(&k["charged_ppb"]), units);
        }
        if let Some(c) = receipt.get("catalytic") {
            let d = &c["details"];
            let units = match (parse_units(&d["reserved_units"]), parse_units(&d["denominator"])) {
                (Some(r), Some(den)) if !den.is_zero() => Some(ledger::ceil_div(&(r * ledger::one()), &den)),
                _ => None,
            };
            self.push("catalytic_steps", ppb_of(&c["charged_ppb"]), units);
        }
        if let Some(f) = receipt.get("fourier") {
            self.push("fourier", ppb_of(&f["charged_ppb"]), parse_units(&f["details"]["reserved_units60"]));
        }
        if let Some(p) = receipt.get("primitive_leaf") {
            self.push_primitive(p);
        }
        let itemized: u64 = self.items[before..].iter().map(|i| i.ppb).sum();
        if itemized > transform_ppb {
            return Err("exact_ledger_mismatch");
        }
        if itemized < transform_ppb {
            self.push("unitemized_reservations", transform_ppb - itemized, None);
        }
        Ok(())
    }

    fn push_primitive(&mut self, ev: &Value) {
        let ppb_of = |v: &Value| v.as_u64().unwrap_or(0);
        match ev["kind"].as_str().unwrap_or("") {
            "catalytic_b2" => self.push("catalytic_b2_rounding", ppb_of(&ev["rounding_ppb_ceil"]), parse_units(&ev["rounding_units60"])),
            "load_free_leaf_p" => self.push("load_free_leaf_rounding", ppb_of(&ev["rounding_ppb_ceil"]), parse_units(&ev["rounding_units60"])),
            "adaptive_b3" => self.push_unit(
                "adaptive_b3_sites",
                ppb_of(&ev["site_allowance_ppb"]),
                parse_units(&ev["site_allowance_units60"]),
                unit_of(ev),
            ),
            "cma_leaf" | "cma_leaf_multi" => self.push("cma_leaf", ppb_of(&ev["claimed_ppb"]), parse_units(&ev["claimed_units60"])),
            "mixed_b2_cma" => {
                self.push_primitive(&ev["catalytic_b2"]);
                self.push_primitive(&ev["cma"]);
            }
            _ => {}
        }
    }

    /// The exact weighted total of the items, or one when it reaches one: such
    /// a ledger is refused whatever its value, since no pool reaches one.
    pub fn total(&self) -> Nat {
        let items: Vec<(Nat, ErrorUnit)> =
            self.items.iter().map(|i| (i.units.clone(), i.unit)).collect();
        ledger::total(&items, RULE).unwrap_or_else(ledger::one)
    }

    /// Whether the exact total is strictly below 0.005 = delta / 2 at delta = 1e-2.
    pub fn strictly_below_default_half_delta(&self) -> bool {
        strictly_below_half_delta(&self.total())
    }

    pub fn evidence(&self) -> Value {
        let items: Vec<Value> = self
            .items
            .iter()
            .map(|i| {
                json!({"item": i.name, "unit": unit_label(i.unit), "ceiling_ppb": i.ppb,
                       "units": i.units.to_string()})
            })
            .collect();
        json!({
            "unit": "10^-60",
            "budget_rule": RULE.id(),
            "rule": "triangle inequality over the items; each item's bound rounded up once to the unit; total = exact sum of the item bounds",
            "items": items,
            "total_units": self.total().to_string(),
            "strictly_below_5e-3": self.strictly_below_default_half_delta()
        })
    }
}

/// Whether an exact total (units of 10^-60) is strictly below 0.005 = delta / 2
/// at delta = 1e-2.
pub fn strictly_below_half_delta(total: &Nat) -> bool {
    ledger::fits(total, &ledger::pool(RULE))
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::One;

    #[test]
    fn sub_ppb_items_sum_exactly_and_compare_strictly() {
        // pool delta/2 - 1 ppb plus a 0.73 ppb rounding: whole-ppb ceilings reach delta/2, the exact sum does not.
        let mut l = Ledger::default();
        l.push_exact("pool", 4_999_999, from_ppb(4_999_999));
        l.push_exact("b2", 1, Nat::from(73u32) * Nat::from(10u32).pow(49));
        assert!(l.strictly_below_default_half_delta());
        assert_eq!(l.items.iter().map(|i| i.ppb).sum::<u64>(), 5_000_000);
        // exactly delta / 2 is refused
        let mut l = Ledger::default();
        l.push_exact("pool", 4_999_999, from_ppb(4_999_999));
        l.push_exact("b2", 1, from_ppb(1));
        assert!(!l.strictly_below_default_half_delta());
        // a missing exact bound falls back to the ceiling
        let mut l = Ledger::default();
        l.push("pool", 4_999_999, None);
        l.push("b2", 1, None);
        assert!(!l.strictly_below_default_half_delta());
        // a reported bound above its own ceiling is not trusted
        let mut l = Ledger::default();
        l.push("x", 1, Some(from_ppb(2)));
        assert_eq!(l.total(), from_ppb(1));
    }

    #[test]
    fn exact_total_against_half_delta() {
        assert!(strictly_below_half_delta(&Nat::zero()));
        assert!(strictly_below_half_delta(&(from_ppb(5_000_000) - 1u32)));
        assert!(!strictly_below_half_delta(&from_ppb(5_000_000)));
        assert!(!strictly_below_half_delta(&ledger::one()));
    }

    #[test]
    fn units_of_2neg128_round_up() {
        assert_eq!(from_2neg128(&Nat::zero()), Nat::zero());
        // 2^-128 = 2.938735877055718769921...e-39: rounded up once to the 10^-60 unit
        assert_eq!(from_2neg128(&Nat::one()), "2938735877055718769922".parse::<Nat>().unwrap());
        assert_eq!(from_2neg128(&(Nat::one() << 128usize)), ledger::one());
    }

    #[test]
    fn unitemized_reservations_are_kept_at_their_ceiling() {
        let mut l = Ledger::default();
        l.push_transforms(&json!({"fourier": {"charged_ppb": 10, "details": {"reserved_units60": "1"}}}), 15).unwrap();
        assert_eq!(l.total(), Nat::one() + from_ppb(5));
        assert!(Ledger::default().push_transforms(&json!({"fourier": {"charged_ppb": 10}}), 9).is_err());
    }

    /// A ledger whose exact total reaches one is refused, and is recorded at
    /// exactly one: no pool reaches one, so the decision cannot change.
    #[test]
    fn a_total_that_reaches_one_is_refused() {
        let mut l = Ledger::default();
        l.push_exact("a", 999_999_999, from_ppb(999_999_999));
        l.push_exact("b", 999_999_999, from_ppb(999_999_999));
        assert_eq!(l.total(), ledger::one());
        assert!(!l.strictly_below_default_half_delta());
    }
}
