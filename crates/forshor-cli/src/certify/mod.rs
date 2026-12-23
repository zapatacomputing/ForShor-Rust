//! Synthesis settlement for an independently checked phase inventory.
#![allow(dead_code)]
mod clifford;
mod inventory;
pub mod preparations;
pub(crate) mod settle;

use crate::json::{object, Result};
use crate::{bytes, digest};
use inventory::{integer, Inventory};

use serde_json::{json, Value};

fn source(data: &Value) -> Result<Inventory> {
    let input = &data["source"];
    match input["board"].as_str() {
        Some("refine" | "fourier" | "fourier_product") => {
            let copies = data
                .get("repetitions")
                .map(integer)
                .transpose()?
                .unwrap_or(1);
            if !(1..=1_000_000_000).contains(&copies) {
                return Err("repetitions");
            }
            if input["board"] == "fourier" {
                object(input, &["board", "rounds", "cutoff"])?;
                let m = u32::try_from(integer(&input["rounds"])?).map_err(|_| "fourier_width")?;
                let k = u32::try_from(integer(&input["cutoff"])?).map_err(|_| "fourier_cutoff")?;
                Inventory::fourier(m, k, copies)
            } else if input["board"] == "fourier_product" {
                object(input, &["board", "registers"])?;
                let arr = input["registers"]
                    .as_array()
                    .filter(|v| !v.is_empty() && v.len() <= forshor_schema::MAX_REGISTERS)
                    .ok_or("invalid_fourier_product")?;
                let mut regs = Vec::with_capacity(arr.len());
                for item in arr {
                    object(item, &["rounds", "cutoff"])?;
                    let m = u32::try_from(integer(&item["rounds"])?)
                        .map_err(|_| "invalid_fourier_product")?;
                    let k = u32::try_from(integer(&item["cutoff"])?)
                        .map_err(|_| "invalid_fourier_product")?;
                    regs.push((m, k));
                }
                Inventory::fourier_product(&regs, copies)
            } else {
                Inventory::trace(input, copies)
            }
        }
        Some("gradient") => {
            object(input, &["board", "width", "uses", "lifetime"])?;
            if data.get("repetitions").is_some() {
                return Err("use_gradient_lifetime");
            }
            let shared = match input["lifetime"].as_str() {
                Some("shared") => true,
                Some("fresh") => false,
                _ => return Err("gradient_lifetime"),
            };
            Inventory::gradient(integer(&input["width"])?, integer(&input["uses"])?, shared)
        }
        _ => Err("certificate_source"),
    }
}

pub fn evaluate(data: &Value) -> Result<Value> {
    object(
        data,
        &[
            "board",
            "version",
            "source",
            "repetitions",
            "inventory_sha256",
            "implementations",
            "ccx",
            "metric",
            "limit_ppb",
            "certificate_sha256",
        ],
    )?;
    if data["version"] != 1 {
        return Err("certificate_version");
    }
    let inventory = source(data)?;
    let manifest = inventory.manifest()?;
    let id = digest(&bytes(&manifest));
    if data.get("inventory_sha256").is_some_and(|v| v != &id) {
        return Err("inventory_mismatch");
    }
    let mut result = json!({"ok":true,"board":"certify","state":"phase_inventory","inventory":manifest,
        "inventory_sha256":id,"binding":data,"binding_sha256":digest(&bytes(data)),"qualified":false,"hosted_verdict":false});
    let Some(table) = data.get("implementations") else {
        if ["ccx", "metric", "limit_ppb", "certificate_sha256"]
            .iter()
            .any(|k| data.get(*k).is_some())
        {
            return Err("implementation_table_required");
        }
        return Ok(result);
    };
    let averaged_metric = match data.get("metric").and_then(Value::as_str) {
        None if data.get("metric").is_none() => false,
        Some("trajectory") => false,
        Some("averaged_channel") => true,
        _ => return Err("error_metric"),
    };
    let limit_ppb = match data.get("limit_ppb") {
        None => None,
        Some(v) => {
            let limit = integer(v)?;
            if limit > 1_000_000_000 {
                return Err("limit_ppb");
            }
            Some(limit)
        }
    };
    let mut certificate = match settle::settle(
        &inventory,
        table,
        data.get("ccx"),
        averaged_metric,
        limit_ppb,
    )? {
        settle::SettleOutcome::Checked(cert) => cert,
        settle::SettleOutcome::RefusedBudget {
            required_ppb,
            limit_ppb,
        } => {
            return Ok(
                json!({"ok":false,"state":"refused","stage":"budget","reason":"synthesis_error_limit",
                "required_ppb":required_ppb,"limit_ppb":limit_ppb,"inventory_sha256":id}),
            );
        }
    };
    if averaged_metric {
        certificate["metric"] = json!("averaged_channel_event");
        // An event difference never exceeds one. Retain the uncapped
        // additive sum separately; it is not a trajectory estimate.
        certificate["error_units"] = certificate["event_loss_upper_units"].clone();
        let event = crate::size::algebra::nat(&certificate["error_units"])?;
        certificate["error_ppb_ceil"] = json!(settle::ppb(&event).to_string());
    }
    let hash = digest(&bytes(&json!(["L1/synthesis-v1", id, certificate])));
    if data.get("certificate_sha256").is_some_and(|v| v != &hash) {
        return Err("certificate_mismatch");
    }
    result["state"] = json!("synthesis_checked");
    result["certificate"] = certificate;
    result["certificate_sha256"] = json!(hash);
    Ok(result)
}
