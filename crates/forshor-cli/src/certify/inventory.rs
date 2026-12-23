//! A target is reduced modulo a turn only after all controls and halves
//! have been lowered. Retain every ordinal, even for repeated or zero turns.
use crate::json::Result;
use crate::{bytes, digest, refine};
use native_guards::{charge_occurrences, phase_key, rotation_uses};
use num_bigint::BigUint as Nat;
use num_traits::One;
use serde_json::{json, Value};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Angle {
    Rational(u64, u64),
    /// Overflow-free dyadic unit angle `(-1 or +1) * pi / 2^exp` for `exp in 63..=255`
    /// (`width in 64..=256`, matching `native_words::verify` `d = exp + 1 <= 256`).
    DyadicUnit { neg: bool, exp: u32 },
}

impl Angle {
    pub fn new(n: i128, d: u64) -> Result<Self> {
        let (num, den) = phase_key(n, d).ok_or("rational_phase_domain")?;
        let (mut a, mut b) = (num, den);
        while b > 0 {
            (a, b) = (b, a % b);
        }
        Ok(Self::Rational(num / a, den / a))
    }

    pub fn primitive(row: &Value) -> Result<Self> {
        let n = row[2]
            .as_number()
            .ok_or("phase_numerator")?
            .as_str()
            .parse()
            .map_err(|_| "phase_numerator")?;
        Self::new(n, integer(&row[3])?)
    }

    pub fn parse(row: &Value) -> Result<Self> {
        let v = row
            .as_array()
            .filter(|v| v.len() == 2)
            .ok_or("angle_pair")?;
        if let (Some(ns), Some(ds)) = (v[0].as_str(), v[1].as_str()) {
            let n = ns.parse::<Nat>().map_err(|_| "angle_pair")?;
            let d = ds.parse::<Nat>().map_err(|_| "angle_pair")?;
            if n.to_string() != ns || d.to_string() != ds || d < (Nat::one() << 63usize) {
                return Err("noncanonical_angle");
            }
            let exp_bits = d.bits();
            if exp_bits == 0 || exp_bits > 256 {
                return Err("rational_phase_domain");
            }
            let exp = (exp_bits - 1) as u32;
            if d != (Nat::one() << (exp as usize)) {
                return Err("rational_phase_domain");
            }
            let two_d_minus_1 = (&d << 1usize) - 1u32;
            if n == Nat::one() {
                return Ok(Self::DyadicUnit { neg: false, exp });
            }
            if n == two_d_minus_1 {
                return Ok(Self::DyadicUnit { neg: true, exp });
            }
            return Err("noncanonical_angle");
        }
        let (n, d) = (integer(&v[0])?, integer(&v[1])?);
        // Wider gradients have only the negative dyadic unit angle. Avoid
        // arbitrary-denominator arithmetic outside the proven residue domain.
        if d > 1 << 42 && d.is_power_of_two() && d <= 1 << 62 && (n == 1 || n == 2 * d - 1) {
            return Ok(Self::Rational(n, d));
        }
        let angle = Self::new(n.into(), d)?;
        match angle {
            Self::Rational(an, ad) if (n, d) == (an, ad) => Ok(angle),
            _ => Err("noncanonical_angle"),
        }
    }

    pub fn value(self) -> Value {
        match self {
            Self::Rational(n, d) => json!([n, d]),
            Self::DyadicUnit { neg, exp } => {
                let d = Nat::one() << (exp as usize);
                let n = if neg { (&d << 1usize) - 1u32 } else { Nat::one() };
                json!([n.to_string(), d.to_string()])
            }
        }
    }
}

pub(super) fn integer(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("expected_unsigned_integer")
}

pub(super) struct Inventory {
    pub targets: Vec<Angle>,
    pub multiplicities: Option<Vec<u64>>,
    pub omission: Nat,
    pub copies: u64,
    pub named: u64,
    pub ccx: u64,
    pub evidence: Value,
}

impl Inventory {
    /// Aggregate identical phases by layer, not by expanding the m² pairs.
    /// The chronological circuit is the same as the K1 IQFT board.
    pub fn fourier(m: u32, cut: u32, copies: u64) -> Result<Self> {
        let pairs = native_guards::iqft_pairs(m).ok_or("fourier_width")?;
        if cut == 0 || cut > 62 || cut > m {
            return Err("fourier_cutoff");
        }
        let mut targets = Vec::new();
        let mut multiplicities = Vec::new();
        let mut retained = 0;
        for d in 2..=cut {
            let (calls, half) = native_guards::iqft_layer(m, d).ok_or("fourier_layer")?;
            let den = 1u64 << (half - 1);
            let n = u64::from(calls);
            targets.extend([Angle::Rational(den * 2 - 1, den), Angle::Rational(1, den)]);
            multiplicities.extend([2 * n, n]);
            retained += n;
        }
        let omitted = crate::compose::fourier::drop_bound(m, cut);
        let evidence = json!({"kind":"compressed_inverse_fourier","rounds":m,"cutoff":cut,"retained_pairs":retained,
            "dropped_pairs":pairs-retained,"omission_per_pass_units":omitted.to_string(),
            "H_per_pass":m,"CX_per_pass":2*retained,"SWAP_per_pass":m/2,
            "order":"reverse by swaps, increasing t, H(t) then d=2..min(cutoff,m-t) with c=t+d-1",
            "pair":[["negative","c"],["negative","t"],["CX","c","t"],["positive","t"],["CX","c","t"]],
            "occurrences":"group index by ascending d, negative then positive; no individual overrides"});
        Ok(Self {
            targets,
            multiplicities: Some(multiplicities),
            omission: omitted * copies,
            copies,
            named: u64::from(m),
            ccx: 0,
            evidence,
        })
    }

    /// Tensor-product compressed IQFT `⊗_j IQFT_{m_j}` over `d` registers.
    /// Enforces `total_named <= MAX_TOTAL_ROUNDS`, merges identical angles by canonical
    /// ascending-`d` `(neg, pos)` order matching `Inventory::fourier`, and sums omitted-tail bounds.
    pub fn fourier_product(registers: &[(u32, u32)], copies: u64) -> Result<Self> {
        if registers.is_empty() || registers.len() > forshor_schema::MAX_REGISTERS {
            return Err("invalid_fourier_product");
        }
        let mut by_layer: BTreeMap<u32, (u64, u64)> = BTreeMap::new(); // d -> (neg_mult, pos_mult)
        let mut total_omitted = Nat::default();
        let mut total_named = 0u64;
        let mut total_retained = 0u64;
        let mut total_dropped = 0u64;
        let mut total_h = 0u64;
        let mut total_cx = 0u64;
        let mut total_swap = 0u64;
        let mut reg_evidence = Vec::with_capacity(registers.len());
        for &(m, cut) in registers {
            let pairs = native_guards::iqft_pairs(m).ok_or("invalid_fourier_product")?;
            if cut == 0 || cut > 62 || cut > m {
                return Err("invalid_fourier_product");
            }
            total_named = total_named.checked_add(u64::from(m)).ok_or("invalid_fourier_product")?;
            if total_named > forshor_schema::MAX_TOTAL_ROUNDS {
                return Err("invalid_fourier_product");
            }
            let mut retained = 0u64;
            for d in 2..=cut {
                let (calls, half) = native_guards::iqft_layer(m, d).ok_or("fourier_layer")?;
                let n = u64::from(calls);
                let entry = by_layer.entry(half).or_insert((0, 0));
                entry.0 = entry.0.checked_add(2 * n).ok_or("occurrence_overflow")?;
                entry.1 = entry.1.checked_add(n).ok_or("occurrence_overflow")?;
                retained += n;
            }
            let omitted = crate::compose::fourier::drop_bound(m, cut);
            total_omitted += &omitted;
            total_retained += retained;
            total_dropped += pairs - retained;
            total_h += u64::from(m);
            total_cx += 2 * retained;
            total_swap += u64::from(m / 2);
            reg_evidence.push(json!({
                "rounds": m, "cutoff": cut, "retained_pairs": retained,
                "dropped_pairs": pairs - retained, "omission_per_pass_units": omitted.to_string()
            }));
        }
        let mut targets = Vec::with_capacity(by_layer.len() * 2);
        let mut multiplicities = Vec::with_capacity(by_layer.len() * 2);
        for (half, (neg_m, pos_m)) in by_layer {
            let den = 1u64 << (half - 1);
            targets.extend([Angle::Rational(den * 2 - 1, den), Angle::Rational(1, den)]);
            multiplicities.extend([neg_m, pos_m]);
        }
        let evidence = json!({
            "kind": "compressed_inverse_fourier_product",
            "registers": reg_evidence,
            "num_registers": registers.len(),
            "total_rounds": total_named,
            "retained_pairs": total_retained,
            "dropped_pairs": total_dropped,
            "omission_per_pass_units": total_omitted.to_string(),
            "H_per_pass": total_h,
            "CX_per_pass": total_cx,
            "SWAP_per_pass": total_swap,
            "cross_register_couplings": 0,
            "occurrences": "tensor-product merged by ascending d, negative then positive; no individual overrides"
        });
        Ok(Self {
            targets,
            multiplicities: Some(multiplicities),
            omission: total_omitted * copies,
            copies,
            named: total_named,
            ccx: 0,
            evidence,
        })
    }

    pub fn count(&self, slot: usize) -> u64 {
        self.multiplicities.as_ref().map_or(1, |v| v[slot])
    }

    pub fn per_pass(&self) -> u64 {
        self.multiplicities
            .as_ref()
            .map_or(self.targets.len() as u64, |v| v.iter().sum())
    }
    pub fn gradient(width: u64, uses: u64, shared: bool) -> Result<Self> {
        if !(1..=256).contains(&width) || !(1..=1_000_000_000).contains(&uses) {
            return Err("gradient_domain");
        }
        let preparations = if shared { 1 } else { uses };
        let copies = rotation_uses(if shared { 1 } else { 2 }, uses, preparations)
            .ok_or("preparation_lifetime")?;
        let targets = (0..width)
            .rev()
            .map(|i| {
                if i <= 62 {
                    let denominator = 1u64 << i;
                    Angle::Rational(2 * denominator - 1, denominator)
                } else {
                    Angle::DyadicUnit {
                        neg: true,
                        exp: i as u32,
                    }
                }
            })
            .collect();
        let evidence = json!({"kind":"negative_phase_gradient","width":width,"uses":uses,"preparations":preparations,
            "lifetime":if shared{"shared"}else{"fresh"},"order":"LSB first; H then P(-pi / 2^(width-1-i)) on wire i",
            "scope":"preparation only; ignores shift and other consumer costs",
            "requires":if shared {"same encoding and ideal gradient restored at every boundary, clean auxiliaries and joint nonexpansion; local errors still paid per call"}else{"fresh clean register before each preparation and release or reset after use"}});
        Ok(Self {
            targets,
            copies,
            multiplicities: None,
            omission: Nat::default(),
            named: width,
            ccx: 0,
            evidence,
        })
    }
    pub fn trace(source: &Value, copies: u64) -> Result<Self> {
        let result = refine::evaluate(source)?;
        if result["ok"] != true {
            return Err("source_trace_rejected");
        }
        let trace = &result["trace"];
        let mut targets = Vec::new();
        for block in trace["blocks"].as_array().ok_or("trace_blocks")? {
            for op in block["operations"].as_array().ok_or("trace_operations")? {
                if op[0] == "P" {
                    targets.push(Angle::primitive(op)?);
                }
            }
        }
        if targets.len() as u64 != integer(&result["counts"]["Phase"])? {
            return Err("phase_coverage");
        }
        let ccx = integer(&result["counts"]["Toffoli"])?;
        let named = match result["geometry"].get("named_Q") {
            Some(v) => integer(v)?,
            None => integer(&result["checks"][0]["named_wires"])?,
        };
        let evidence = json!({"kind":"checked_phase_trace","implementation_sha256":result["implementation_sha256"],
            "source_sha256":result["binding_sha256"],"counts_per_pass":result["counts"],"scope":result["scope"],
            "occurrences":"all chronological P instructions across blocks; zero based; identical selector mapping on each repetition"});
        Ok(Self {
            targets,
            copies: rotation_uses(0, copies, 0).ok_or("gate_lifetime")?,
            multiplicities: None,
            omission: Nat::default(),
            named,
            ccx,
            evidence,
        })
    }

    pub fn manifest(&self) -> Result<Value> {
        let mut counts = BTreeMap::<Angle, u64>::new();
        for (i, &key) in self.targets.iter().enumerate() {
            *counts.entry(key).or_default() += self.count(i);
        }
        if counts.len() > 4096 {
            return Err("distinct_phase_limit");
        }
        let mut table = Vec::with_capacity(counts.len());
        for (angle, count) in counts {
            let charged = charge_occurrences(0, count, self.copies).ok_or("occurrence_overflow")?;
            table.push(json!({"angle":angle.value(),"per_pass":count,"charged":charged}));
        }
        let order: Vec<_> = self.targets.iter().map(|a| a.value()).collect();
        Ok(
            json!({"source":self.evidence,"ordered_targets_sha256":digest(&bytes(&json!(order))),
            "targets":table,"phase_count_per_pass":self.per_pass(),"charged_passes":self.copies,
            "named_Q_before_synthesis":self.named,"angle_unit":"pi; reduced rational in [0,2)"}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gradient_inventory_supports_width_up_to_256_without_u64_overflow() {
        let inv128 = Inventory::gradient(128, 1, true).expect("width 128 gradient");
        assert_eq!(inv128.targets.len(), 128);
        let inv256 = Inventory::gradient(256, 1, true).expect("width 256 gradient");
        assert_eq!(inv256.targets.len(), 256);
        assert!(Inventory::gradient(257, 1, true).is_err());

        // Round-trip DyadicUnit JSON formatting and parsing for wire exponent 255 (width 256)!
        let top = inv256.targets[0];
        let val = top.value();
        let parsed = Angle::parse(&val).expect("parse 2^255 dyadic angle");
        assert_eq!(parsed, top);
    }
}
