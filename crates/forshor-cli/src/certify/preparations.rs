//! Bind each distinct resident gradient to its own verified preparation.
//! Only a deterministic word table can replace an integer charge in compose.
use super::{
    inventory::{integer, Inventory},
    settle,
};
use crate::json::{object, Result};
use crate::size::algebra::{nat, small};
use crate::{bytes, digest};
use num_bigint::BigUint as Nat;
use num_traits::Zero;
use serde_json::{json, Value};
use std::collections::BTreeMap;

struct Preparation {
    width: u64,
    t: u64,
    error: Nat,
    evidence: Value,
}

#[derive(Default)]
pub struct Programs(BTreeMap<String, Preparation>);

impl Programs {
    pub fn parse(msg: &crate::json::Object, sites: &mut Vec<&str>) -> Result<Self> {
        let Some(raw) = msg.get("preparations") else {
            return Ok(Self::default());
        };
        let table = object(raw, &["fourier_prep", "preparation", "catalyst"])?;
        if table.is_empty() || bytes(raw).len() > 1_048_576 {
            return Err("preparation_table");
        }
        let mut result = BTreeMap::new();
        for (role, spec) in table {
            if !sites.contains(&role.as_str()) {
                return Err("inactive_preparation");
            }
            object(spec, &["width", "implementations"])?;
            let width = integer(&spec["width"])?;
            let possible = match role.as_str() {
                "preparation" => {
                    let cap = msg["transforms"]["selective_kick"]
                        .as_object()
                        .ok_or("kick_choices")?
                        .values()
                        .filter_map(|v| v["max_gradient_bits"].as_u64())
                        .max()
                        .ok_or("kick_width")?;
                    (3..=cap).contains(&width)
                }
                "catalyst" => (33..=256).contains(&width),
                "fourier_prep" => (4..=256).contains(&width),
                _ => false,
            };
            if !possible {
                return Err("preparation_width");
            }
            let inventory = Inventory::gradient(width, 1, true)?;
            let items = &spec["implementations"];
            if items.as_array().is_none_or(|v| {
                v.iter()
                    .any(|item| item["implementation"]["kind"] != "word")
            }) {
                return Err("deterministic_preparation_required");
            }
            let certificate = match settle::settle(&inventory, items, None, false, None)? {
                settle::SettleOutcome::Checked(cert) => cert,
                settle::SettleOutcome::RefusedBudget { .. } => return Err("synthesis_error_limit"),
            };
            let t = integer(&certificate["T_exact"])?;
            let error = nat(&certificate["error_units"])?;
            let evidence = json!({"width":width,"program_sha256":digest(&bytes(spec)),"certificate":certificate,
                "lifetime":"one distinct preparation per shot; common ideal gradient restored after every use",
                "convention":"H then phase -2pi/2^(width-i) at little-endian bit i; positive translation"});
            result.insert(
                role.clone(),
                Preparation {
                    width,
                    t,
                    error,
                    evidence,
                },
            );
        }
        // Resolved word sites no longer participate in the residual-rate pool.
        sites.retain(|role| !result.contains_key(*role));
        Ok(Self(result))
    }

    pub fn contains(&self, name: &str) -> bool {
        self.0.contains_key(name)
    }

    pub fn manifest(&self) -> Value {
        let mut result = json!({});
        for (role, p) in &self.0 {
            result[role] = p.evidence.clone();
        }
        result
    }

    pub fn assign(&self, ledger: &mut Value, fourier: bool) -> Result<()> {
        for (role, prep) in &self.0 {
            if (role == "fourier_prep") != fourier {
                continue;
            }
            let parts = ledger["parts"].as_array_mut().ok_or("missing_parts")?;
            let part = parts
                .iter_mut()
                .find(|part| part["role"] == role.as_str())
                .ok_or("inactive_preparation")?;
            let (kernel, key) = match role.as_str() {
                "fourier_prep" => ("phase_gradient_prep", "width"),
                "preparation" => ("fresh_gradient", "gradient_bits"),
                "catalyst" => ("shared_gradient_preparation", "W"),
                _ => return Err("preparation_role"),
            };
            let r = &part["reference"];
            if r["kernel"] != kernel
                || r[key] != prep.width
                || part["count"] != 1
                || small(&nat(&part["base_T"])?)? != 1
                || small(&nat(&part["rotations"])?)? != prep.width - 3
            {
                return Err("preparation_signature");
            }
            part["reference"]["logical_input"] = part["per_call"].clone();
            part["reference"]["word_table_sha256"] = prep.evidence["program_sha256"].clone();
            part["per_call"] = json!({"base_T":prep.t.to_string(),"rotations":"0"});
            part["base_T"] = json!(prep.t.to_string());
            part["rotations"] = json!("0");
        }
        Ok(())
    }

    pub fn error(&self) -> Nat {
        self.0.values().fold(Nat::zero(), |sum, p| sum + &p.error)
    }
}
