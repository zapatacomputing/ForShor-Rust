//! Swap a single binding. Expand defaults first so editing a shared provider
//! does not implicitly edit every consumer. Both sides are independently priced.
use super::contract;
use crate::json::{object, Result};
use crate::{bytes, digest};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn index(instance: &Value) -> Result<BTreeMap<&str, &Value>> {
    let mut roles = BTreeMap::new();
    for part in instance["ledger"]["parts"]
        .as_array()
        .ok_or("missing_ledger")?
    {
        let name = part["role"].as_str().ok_or("missing_role")?;
        if roles.insert(name, part).is_some() {
            return Err("duplicate_role");
        }
    }
    Ok(roles)
}

fn matches_site(site: &str, role: &str) -> bool {
    role == site
        || (site == "exponent"
            && role
                .strip_prefix("exponent_")
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())))
}

fn capacity_change(before: &Value, after: &Value, site: &str) -> Result<Value> {
    let mut changes = json!({});
    for name in before["contracts"]["base_capacity"]
        .as_object()
        .ok_or("capacity_map")?
        .keys()
    {
        let left = &before["contracts"]["reserve_claims"][name];
        let right = &after["contracts"]["reserve_claims"][name];
        let mut other = 0;
        let mut old = 0;
        let mut new = 0;
        for (key, value) in left.as_object().ok_or("reserve_map")? {
            if matches_site(site, key) {
                old = old.max(value.as_u64().ok_or("reserve_claim")?);
                new = new.max(right[key].as_u64().unwrap_or(0));
                continue;
            }
            if value != &right[key] {
                return Err("unrelated_claim_changed");
            }
            other = other.max(value.as_u64().ok_or("reserve_claim")?);
        }
        if let Some(rmap) = right.as_object() {
            for (key, value) in rmap {
                if matches_site(site, key) && left.get(key).is_none() {
                    new = new.max(value.as_u64().ok_or("reserve_claim")?);
                }
            }
        }
        let (a, b) = native_guards::replace_capacity(other, old, new);
        if before["contracts"]["base_capacity"][name] != a
            || after["contracts"]["base_capacity"][name] != b
        {
            return Err("replacement_capacity");
        }
        changes[name] = json!({"other_max":other,"site_demand":[old,new],"capacity":[a,b]});
    }
    Ok(changes)
}

fn product_placement(instance: &Value, role: &str, part: &Value) -> Value {
    if let Some(slots) = instance["ledger"]["evidence"]["sites"].as_array() {
        return Value::Array(
            slots
                .iter()
                .filter(|s| s["role"] == role)
                .map(|s| {
                    let candidate = &s["balanced_candidate"];
                    json!([
                        s["slot"],
                        candidate["split_taken"],
                        candidate["side"],
                        candidate["copies"],
                        s["af_unsigned"]
                    ])
                })
                .collect(),
        );
    }
    let r = &part["reference"];
    if let Some(expand) = r["expansion"].as_array() {
        let shapes = expand
            .iter()
            .map(|item| json!([item["xw"], item["zw"], item["count"]]))
            .collect::<Vec<_>>();
        // A rejected balancing proposal is not an executed placement. The
        // same single rectangle can be spelled as a terminal or a grow leaf.
        if r["placement"] == "balanced" {
            json!([
                "balanced",
                r["candidate"]["wide_first"],
                r["candidate"]["padding_wide_narrow"],
                shapes
            ])
        } else {
            json!(["rectangle", shapes])
        }
    } else if r["kernel"] == "unbalanced_terminal" {
        json!(["rectangle", [[r["xw"], r["zw"], 1]]])
    } else {
        json!([
            r["kernel"],
            r["unsigned_strip"],
            r["signed"],
            r["hrs_slots"]
        ])
    }
}

fn delta(before: &Value, after: &Value, site: &str) -> Result<Value> {
    if before["dimensions"] != after["dimensions"] {
        return Err("changed_geometry");
    }
    let old = index(before)?;
    let new = index(after)?;
    let mut charges = Vec::new();
    let mut placement = Vec::new();
    let mut implementation = Vec::new();
    let mut prices = Vec::new();
    let mut role_names = old.keys().chain(new.keys()).copied().collect::<Vec<_>>();
    role_names.sort_unstable();
    role_names.dedup();
    for key in role_names {
        let a = old.get(key).copied().unwrap_or(&Value::Null);
        let b = new.get(key).copied().unwrap_or(&Value::Null);
        if let (Some(first), Some(second)) = (
            a["reference"]["reached_sha256"].as_str(),
            b["reference"]["reached_sha256"].as_str(),
        ) {
            if first != second {
                implementation.push(key);
            }
        }
        if ["base_T", "rotations", "count"]
            .iter()
            .any(|&k| a[k] != b[k])
        {
            charges.push(key);
        }
        if contract::PRODUCTS.contains(&key)
            && product_placement(before, key, a) != product_placement(after, key, b)
        {
            placement.push(key);
        }
        if before["price"]["role_prices"][key] != after["price"]["role_prices"][key] {
            prices.push(key);
        }
    }
    let matched_roles: Vec<&str> = old
        .keys()
        .copied()
        .filter(|&k| matches_site(site, k))
        .collect();
    let exp_nontrivial = site != "exponent"
        || (before["dimensions"]["rounds"] != 1
            && before["dimensions"]["rounds"] != "1"
            && before["exponent_spec"]["widths"]
                .as_array()
                .map_or(true, |ws| ws.iter().any(|w| w.as_u64().unwrap_or(0) > 1)));
    let active = !matched_roles.is_empty()
        && matched_roles.iter().all(|&r| {
            old.get(r)
                .zip(new.get(r))
                .is_some_and(|(a, b)| a["count"] != 0 && b["count"] != 0)
        })
        && exp_nontrivial;
    if !active {
        return Err("inactive_substitution");
    }
    let trace = capacity_change(before, after, site)?;
    let owners = trace
        .as_object()
        .ok_or("capacity_map")?
        .keys()
        .filter(|&k| trace[k]["capacity"][0] != trace[k]["capacity"][1])
        .collect::<Vec<_>>();
    let effect = if charges.iter().any(|&r| matches_site(site, r)) {
        "reached_charge_change"
    } else if implementation.iter().any(|&r| matches_site(site, r)) {
        "reached_program_change"
    } else if placement.iter().any(|&r| matches_site(site, r)) {
        "placement_change"
    } else {
        "binding_only_no_execution_change_established"
    };
    Ok(
        json!({"dimensions":before["dimensions"],"effect":effect,"changed_charges":charges,
        "changed_placement":placement,"changed_implementation":implementation,"implementation_scope":"bindings with reached-program evidence on both sides; absence does not prove equality",
        "changed_prices":prices,"changed_reserve_owners":owners,"capacity_derivation":trace,
        "disjoint_Q":[before["Q"],after["Q"]],"live_Q":[before["Q_live"],after["Q_live"]],
        "charges":[before["charges"],after["charges"]],"loss_ceiling_ppb":[before["error"]["combined_ceiling_ppb"],after["error"]["combined_ceiling_ppb"]]}),
    )
}

pub fn evaluate(data: &Value, validator: &mut forshor_product::Session) -> Result<Value> {
    object(
        data,
        &[
            "board",
            "contract_version",
            "before",
            "site",
            "replacement",
            "name",
        ],
    )?;
    contract::version(&data["contract_version"])?;
    let parent = &data["before"];
    if parent["board"] != "compose" {
        return Err("compose_parent_required");
    }
    contract::version(&parent["contract_version"])?;
    let site = data["site"].as_str().ok_or("substitution_site")?;
    let name = data["name"].as_str().ok_or("replacement_name")?;
    let before = super::evaluate(parent, validator)?;
    if before["ok"] != true {
        return Ok(before);
    }
    let entries = before["evaluations"]
        .as_array()
        .filter(|v| !v.is_empty())
        .ok_or("substitution_needs_sizes")?;
    let mut owners = before["plan"]["owners"].clone();
    let old = owners[site]
        .as_str()
        .ok_or("inactive_substitution")?
        .to_owned();
    let driver = &parent["fourier"][site];
    if !driver.is_null()
        && driver["choice"] != "arithmeticCT"
        && driver["choice"] != "exact"
        && !(driver["target"] == "exact" && driver["backend"] == "ross_selinger")
    {
        return Err("inactive_substitution");
    }
    if parent["modules"].get(name).is_some() {
        return Err("replacement_name_in_use");
    }
    owners[site] = json!(name);
    let mut next = parent.clone();
    next.as_object_mut()
        .ok_or("parent_object")?
        .remove("plan_sha256");
    let modules = next["modules"].as_object_mut().ok_or("modules")?;
    if !owners
        .as_object()
        .ok_or("owners")?
        .values()
        .any(|id| id == &old)
    {
        modules.remove(&old);
    }
    modules.insert(name.to_owned(), data["replacement"].clone());
    next["use"] = owners;
    let after = super::evaluate(&next, validator)?;
    if after["ok"] != true {
        return Ok(after);
    }
    if before["plan"]["contracts"][site]["provider"] == after["plan"]["contracts"][site]["provider"]
    {
        return Err("identical_provider");
    }
    let mut changes = Vec::new();
    // An arithmetic switch can be declared without changing any executed
    // operation. Check activity on both sides, including removal of a switch.
    let mut switches = Vec::new();
    if parent["modules"][&old].is_object() && data["replacement"].is_object() {
        let (mut a, _) = contract::resolve(&parent["modules"][&old])?;
        let (mut b, _) = contract::resolve(&data["replacement"])?;
        for field in ["sliced_add", "scratch_negation", "leaf_method"] {
            if a[field] != b[field] {
                switches.push(if field == "leaf_method" {
                    "signed"
                } else {
                    field
                });
            }
            a.as_object_mut().ok_or("module_object")?.remove(field);
            b.as_object_mut().ok_or("module_object")?.remove(field);
        }
        if a != b {
            switches.clear();
        }
    }
    for (idx, entry) in entries.iter().enumerate() {
        let left = entry["instances"].as_array().ok_or("missing_branch")?;
        let right = after["evaluations"][idx]["instances"]
            .as_array()
            .filter(|v| v.len() == left.len())
            .ok_or("branch_count")?;
        for (a, b) in left.iter().zip(right) {
            if !switches.is_empty() {
                let old_parts = index(a)?;
                let new_parts = index(b)?;
                let target_roles: Vec<&str> = old_parts
                    .keys()
                    .copied()
                    .filter(|&k| matches_site(site, k))
                    .collect();
                if target_roles.is_empty()
                    || !switches.iter().any(|key| {
                        target_roles.iter().any(|&r| {
                            old_parts
                                .get(r)
                                .is_some_and(|p| p["reference"]["active"][*key] == true)
                                || new_parts
                                    .get(r)
                                    .is_some_and(|p| p["reference"]["active"][*key] == true)
                        })
                    })
                {
                    return Err("inactive_substitution");
                }
            }
            changes.push(delta(a, b, site)?);
        }
    }
    Ok(
        json!({"ok":true,"board":"substitute","state":"replacement_checked","qualified":false,"hosted_verdict":false,
        "binding":data,"binding_sha256":digest(&bytes(data)),"site":site,"changes":changes,
        "before":before,"after":after,"scope":"full recalculation on identical inputs; no cache savings, equivalence or winner inferred"}),
    )
}
