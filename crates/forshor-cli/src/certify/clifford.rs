//! Physical Clifford census. Mean endpoints are rounded outwards after
//! weighting each component. Maxima are per gate, not a joint worst path.
use super::inventory::{integer, Inventory};
use crate::json::Result;
use crate::size::algebra::nat;
use num_bigint::BigUint as Nat;
use num_traits::One;
use serde_json::{json, Value};

const NAMES: [&str; 7] = ["H", "S_or_Sdg", "X", "Y", "Z", "CX", "SWAP"];

#[derive(Default)]
struct Count {
    upper: Nat,
    mean_lo: Nat,
    mean_hi: Nat,
}

#[derive(Default)]
pub(super) struct Ledger([Count; 7]);

fn letters(word: &str) -> [u64; 7] {
    let mut counts = [0; 7];
    for letter in word.bytes() {
        match letter {
            b'H' => counts[0] += 1,
            b'S' | b's' => counts[1] += 1,
            b'X' => counts[2] += 1,
            b'Z' => counts[4] += 1,
            _ => (), // already validated: T/t are priced separately and W is global
        }
    }
    counts
}

impl Ledger {
    fn fixed(&mut self, counts: [u64; 7], times: u64) {
        for (slot, n) in self.0.iter_mut().zip(counts) {
            let total = Nat::from(n) * times;
            slot.mean_lo += &total << 128usize;
            slot.mean_hi += &total << 128usize;
            slot.upper += total;
        }
    }

    pub fn add(&mut self, spec: &Value, evidence: &Value, uses: u64) -> Result<()> {
        if let Some(word) = spec["word"].as_str() {
            self.fixed(letters(word), uses);
            return Ok(());
        }
        let components = spec["components"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or(std::slice::from_ref(spec));
        let probs = evidence["component_probabilities"]
            .as_array()
            .filter(|p| p.len() == components.len())
            .ok_or("branch_count")?;
        let mut worst = [0u64; 7];
        for (part, p) in components.iter().zip(probs) {
            let (n, d) = if let Some(weight) = part.get("weight") {
                (integer(&weight[0])?, integer(&weight[1])?)
            } else {
                (1, 1)
            };
            let mut always = letters(part["projective"].as_str().ok_or("projective_word")?);
            always[5] += 2;
            let mut failure = letters(part["correction"].as_str().ok_or("correction_word")?);
            failure[3] += 1; // Y on data before the correction word
            failure[2] += 1; // active X reset of the measured ancilla on outcome 1
            let low = nat(&p["failure_lower_units"])?;
            let high = nat(&p["failure_upper_units"])?;
            for i in 0..NAMES.len() {
                let conditional = if p["failure_reachable"] == true {
                    failure[i]
                } else {
                    0
                };
                worst[i] = worst[i].max(always[i] + conditional);
                let fixed = Nat::from(always[i]) << 128usize;
                self.0[i].mean_lo += ((&fixed + &low * conditional) * n * uses) / d;
                self.0[i].mean_hi += ((fixed + &high * conditional) * n * uses + (d - 1)) / d;
            }
        }
        for (slot, value) in self.0.iter_mut().zip(worst) {
            slot.upper += Nat::from(value) * uses;
        }
        Ok(())
    }

    pub fn finish(mut self, inventory: &Inventory, lowered_ccx: u64) -> Result<Value> {
        let source = &inventory.evidence;
        let mut shell = [0; 7];
        match source["kind"].as_str() {
            Some("negative_phase_gradient") => shell[0] = integer(&source["width"])?,
            Some("checked_phase_trace") => shell[5] = integer(&source["counts_per_pass"]["CNOT"])?,
            Some("compressed_inverse_fourier" | "compressed_inverse_fourier_product") => {
                shell[0] = integer(&source["H_per_pass"])?;
                shell[5] = integer(&source["CX_per_pass"])?;
                shell[6] = integer(&source["SWAP_per_pass"])?;
            }
            _ => return Err("clifford_source"),
        }
        self.fixed(shell, inventory.copies);
        self.fixed([2, 0, 0, 0, 0, 6, 0], lowered_ccx);
        let mut result = json!({});
        for (name, c) in NAMES.into_iter().zip(self.0) {
            let exact = (c.mean_lo == c.mean_hi && c.mean_lo == (&c.upper << 128usize))
                .then(|| c.upper.to_string());
            let scale = Nat::one() << 128usize;
            let high = c.mean_hi.min(&c.upper * scale);
            if c.mean_lo > high {
                return Err("clifford_interval");
            }
            result[name] = json!({"exact":exact,"upper":c.upper.to_string(),"mean_units":[c.mean_lo.to_string(),high.to_string()]});
        }
        Ok(result)
    }
}
