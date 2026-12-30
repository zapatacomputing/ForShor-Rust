//! Versioned consumer interfaces. A descriptor is a requirement on a provider,
//! never a way for submitted JSON to assert its own proof or compatibility.
use crate::json::{object, Result};
use crate::{by_id, bytes, digest, normalized_request};
use serde_json::{json, Value};
use std::sync::OnceLock;

pub const VERSION: u32 = 1;

/// Separate capability limits from malformed data and actual conflicts. No
/// unsupported backend is evidence that a mathematical composition is illegal.
pub fn decision(reason: &str) -> Value {
    let (state, class) = match reason {
        "unsupported_contract_version"
        | "hrs_kernel_not_implemented"
        | "hrs_fourier_not_implemented"
        | "driver_kernel_not_implemented"
        | "hrs_overlay_not_implemented"
        | "transform_kernel_not_implemented" => ("unsupported", "implementation_gap"),
        "component_width_limit"
        | "module_volume"
        | "composition_batch"
        | "assembly_geometry_or_count_limit"
        | "fourier_geometry_or_limit"
        | "kick_census_or_limit"
        | "catalyst_census_or_limit"
        | "hrs_geometry_or_limit" => ("unsupported", "domain_or_resource_limit"),
        "census_budget_exceeded" => ("resource_limit", "domain_or_resource_limit"),
        "module_node_option_ignored" | "ancilla_free_census_mismatch" => {
            ("execution_error", "fault")
        }
        "unfunded_rotations"
        | "oversubscribed_pool"
        | "unused_share"
        | "error_limit"
        | "catalyst_reservation" => ("refused", "budget"),
        "plan_mismatch"
        | "table_binding"
        | "transform_instance_mismatch"
        | "transform_instance_width"
        | "transform_bases_width_mismatch" => ("refused", "binding_mismatch"),
        "noncausal_feedback_order"
        | "noncausal_interleaving"
        | "measured_has_no_iqft"
        | "duplicate_transform_owner"
        | "inactive_role"
        | "inactive_substitution"
        | "fourier_synthesis_conflict"
        | "fourier_preparation_method"
        | "classic_depth_exceeds_width"
        | "stacked_cut"
        | "stacked_driver"
        | "exclusive_primitive_leaf"
        | "cma_rest_without_cutoff"
        | "no_catalytic_shape"
        | "provider_disabled"
        | "comparator_multiplier_conflict"
        | "quotient_has_no_scratch"
        | "measure_under_control"
        | "seed_not_fresh"
        | "multi_register_transform_requires_bases"
        | "multi_register_fourier_requires_per_register_budget" => ("refused", "contract_conflict"),
        _ => ("refused", "input_or_validation"),
    };
    json!({"ok":false,"state":state,"class":class,"stage":"component_contract","reason":reason,
        "qualified":false,"historical_eligibility":"not_inferred"})
}
pub const PRODUCTS: [&str; 4] = ["step1", "step5", "step2", "step4"];
pub const BODY: [&str; 7] = [
    "step1", "step5", "step2", "step4", "data", "work", "scratch",
];
pub const SITES: [&str; 8] = [
    "step1", "step5", "step2", "step4", "data", "work", "scratch", "exponent",
];

pub fn version(value: &Value) -> Result<()> {
    if value != VERSION {
        return Err("unsupported_contract_version");
    }
    Ok(())
}

pub fn describe(site: &str) -> Result<Value> {
    let (operands, widths, control, directions, times) = match site {
        "step1" => (
            vec!["data", "work"],
            vec!["n+1", "w+1"],
            true,
            "forward",
            "m",
        ),
        "step5" => (
            vec!["data", "work"],
            vec!["n+2", "w+1"],
            true,
            "adjoint",
            "m",
        ),
        "step2" => (
            vec!["work", "data"],
            vec!["w+1", "n+2"],
            false,
            "forward",
            "m",
        ),
        "step4" => (
            vec!["work", "scratch"],
            vec!["w+1", "n+w+4"],
            false,
            "forward_and_adjoint",
            "2m",
        ),
        "data" => (
            vec!["data"],
            vec!["n+1"],
            false,
            "forward_and_adjoint",
            "2m",
        ),
        "work" => (vec!["work"], vec!["w"], false, "forward_and_adjoint", "2m"),
        "scratch" => (
            vec!["scratch"],
            vec!["n+w+3"],
            false,
            "forward_and_adjoint",
            "4m",
        ),
        "exponent" => (vec!["exponent"], vec!["m"], false, "adjoint", "1"),
        _ => return Err("unknown_component_site"),
    };
    Ok(
        json!({"version":VERSION,"site":site,"family":if PRODUCTS.contains(&site){"phase_product"}else{"split_fourier"},
        "operands":operands,"widths":widths,"control":control,"directions":directions,"multiplicity":times,
        "requires":{"restoration":"restore borrowed operands and release clean temporaries",
            "phase":"preserve relative phase on the joint state, including controls",
            "workspace":"disjoint simultaneous owners; reuse only after last use and restoration"}}),
    )
}

pub fn catalogue(data: &Value) -> Result<Value> {
    object(data, &["board", "contract_version", "site", "selectors"])?;
    if data.get("contract_version").and_then(Value::as_u64) == Some(2) {
        return Ok(crate::modular_boards::capabilities_v2_inventory());
    }
    version(&data["contract_version"])?;
    let requested = match data.get("site") {
        Some(v) => vec![v.as_str().ok_or("site")?],
        None => SITES.to_vec(),
    };
    let mut sites = json!({});
    for name in requested {
        sites[name] = describe(name)?;
    }
    let selectors = match data.get("selectors") {
        None | Some(Value::Bool(false)) => Value::Null,
        Some(Value::Bool(true)) => {
            static MATRIX: OnceLock<Value> = OnceLock::new();
            MATRIX
                .get_or_init(|| {
                    serde_json::from_slice(include_bytes!("selectors.json"))
                        .expect("release matrix")
                })
                .clone()
        }
        _ => return Err("selectors_flag"),
    };
    Ok(
        json!({"ok":true,"board":"capabilities","state":"capability_inventory","contract_version":VERSION,
        "binding":data,"binding_sha256":digest(&bytes(data)),"qualified":false,"hosted_verdict":false,
        "sites":sites,"selectors":selectors,"semantics":"role contracts describe required effects, not proof of every binding",
        "units":{"base_T":"logical T before residual synthesis","rotations":"occurrences, including inverses",
            "ppb":"1/1000000000","workspace":"logical qubits"},
        "synthesis":["ross_selinger","fallback","mixed_fallback","direct"],
        "fourier":{"roles":["data","work","scratch","comparator","exponent"],"drivers":["classic","directCT","arithmeticCT"],"backends":["ross_selinger","catalytic"],
           "targets":["exact","approximate"],"limitation":"active roles including HRS comparator; parity IQFT replaces exponent only. Shared Fourier catalyst width >=4, preparation supports global synthesis methods or verified words, exact means no omission."},
        "preparations":{"preparation":"3 through largest requested kick cap","catalyst":"33..63","fourier_prep":"4..63",
            "method":"deterministic signed-gradient words. Charge once per distinct restored state, outside residual pool; actual width checked at binding."},
        "readout":{"coherent":["ascending","descending"],"semiclassical":["descending"]},
        "providers":{"terminal":["ordinary","signed"],"grow_bands_or_tree":["ordinary","signed","scratch_negation","sliced_add","uniform","cma"],
          "internal_borrow":["unsigned_macro_signed_twiddle"],"phase_triple_product":["ordinary","signed","scratch_negation","sliced_add","uniform","cma"],
          "subroutine_providers":["baseline_phase_arith","ext_phase_arith"],
          "table_from":"ordered request plus exact digest; no synthesis or design inheritance"},
        "primitive":["catalytic-b2","adaptive-b3"],
        "leaf":{"forms":["rotations","signed_product","uniform","cma"],"cma_rest":["ross_selinger","fallback","mixed_fallback","direct"]},
        "comparator":{"hrs":{"requires":"odd modulus", "step3":["borrowed_helper","flag_carry"],
            "scaled_routes":["A","B-Y","B-ext","B-pp"],
            "cuts":["t1","t2","t5","wide","carry","accum","low"],
            "cut_kinds":["truncated","leading_bit","classic"]}},
        "phase_transforms":{"selective_kick":"grow/signed/sliced/scratch_negation/shave/terminal/ptp sites on Scratch or HRS, cap 4..32",
           "catalytic":"grow/signed/sliced/scratch_negation/shave/terminal/ptp sites on Scratch or HRS, max_error and optional max_leaf_bits",
           "sharing":"disjoint target sets; one preparation per active family","instance":"explicit odd modulus and, for controlled sites, a unit base"},
        "limitations":["same-kernel scratch_negation plus sliced_add unavailable","nonstandard transforms require independent operator and error transfer"]}),
    )
}

pub fn family(kernel: &Value) -> &'static str {
    if kernel == "leaf" || kernel["terminal"] == true {
        "terminal"
    } else if super::extended::is_ptp(kernel) {
        "phase_triple_product"
    } else if kernel["overflow"] == "shave" {
        "internal_borrow"
    } else if kernel.get("tree").is_some() {
        "explicit_tree"
    } else {
        "grow_bands"
    }
}

pub fn resolve(value: &Value) -> Result<(Value, Value)> {
    // A named import is deliberately a projection of the arithmetic program.
    // In particular a historical full-design method cannot silently override
    // this participant's per-site method, error split, readout or transforms.
    if let Some(key) = value.get("table_from") {
        object(value, &["table_from", "request_sha256"])?;
        let row = by_id(key.as_str().ok_or("table_entry")?)?;
        if row["prices"].get("pp").is_none() || row["request"]["mode"] != "PhaseProduct" {
            return Err("not_phase_product_entry");
        }
        let hash = digest(&bytes(&row["request"]));
        if value["request_sha256"] != hash || row["request_sha256"] != hash {
            return Err("table_binding");
        }
        return Ok((
            normalized_request(row["request"].clone())?,
            json!({"entry":key,"request_sha256":hash,
            "projection":"ordered request only, no board methods or prices"}),
        ));
    }
    if value.get("terminal").is_some() {
        return Ok((value.clone(), json!("inline")));
    }
    Ok((normalized_request(value.clone())?, json!("inline")))
}

pub fn bind(roles: &Value, owners: &Value, msg: &crate::json::Object) -> Result<Value> {
    let hrs = msg.contains_key("comparator");
    let mut bindings = json!({});
    for (site, kernel) in roles.as_object().ok_or("role_map")? {
        let mut descriptor = describe(site)?;
        if hrs && site == "step4" {
            descriptor["widths"] = json!(["w+1", "n+2"]);
            descriptor["operands"] = json!(["work", "data"]);
            descriptor["multiplicity"] = json!("4m");
            descriptor["family"] = json!("hrs_p4ab");
        }
        if hrs && site == "scratch" {
            descriptor["family"] = json!("hrs_p3_and_comparator_transforms");
            descriptor["widths"] = json!(["n+2", "n+1", "w", "P3(2,n+2)"]);
            descriptor["operands"] = json!(["data", "work", "flag", "step4_helper"]);
            descriptor["variant"] = msg["comparator"].clone();
            descriptor["multiplicity"] = json!("m bundles");
        }
        for family in ["selective_kick", "catalytic"] {
            if let Some(choice) = msg.get("transforms").and_then(|v| v[family].get(site)) {
                let t = &msg["transforms"];
                let mut tr = json!({"family":family,"choice":choice,"modulus":t["modulus"],"base":t["base"]});
                if let Some(bs) = t.get("bases") {
                    tr["bases"] = bs.clone();
                }
                descriptor["transform"] = tr;
            }
        }
        let fourier_choice = msg.get("fourier").and_then(|v| {
            v.get(site)
                .or_else(|| (hrs && site == "scratch").then(|| v.get("comparator")).flatten())
        });
        if let Some(choice) = fourier_choice {
            descriptor["fourier"] = choice.clone();
            if choice["choice"] != "exact"
                && !(choice["backend"] == "ross_selinger" && choice["target"] == "exact")
            {
                descriptor["family"] = json!("selected_fourier");
                descriptor["product_binding"] = json!(if choice["choice"] == "arithmeticCT" {
                    "retained arithmetic middles only"
                } else {
                    "structural only; no product constructor"
                });
            }
        }
        if let Some(p) = msg.get("provider") {
            if matches!(site.as_str(), "step1" | "step5") {
                descriptor["subroutine_provider"] = p.clone();
            }
        }
        if let Some(pr) = msg.get("primitive") {
            descriptor["primitive"] = pr.clone();
        }
        if let Some(lf) = msg.get("leaf") {
            descriptor["leaf"] = lf.clone();
        }
        let mut product = json!({"family":family(kernel),"leaf_method":kernel.get("leaf_method").cloned().unwrap_or(json!("ordinary")),
            "scratch_negation":kernel["scratch_negation"]==true,"sliced_add":kernel["sliced_add"]==true});
        product["program_sha256"] = json!(digest(&bytes(kernel)));
        bindings[site] = json!({"consumer":descriptor,"provider":product,"owner":owners[site],
            "binding_sha256":digest(&bytes(&json!([descriptor,owners[site],kernel]))),
            "structural":"checked","geometry":"at_substitution","formal":"local implementation and restoration obligations remain",
            "historical_eligibility":"not_inferred"});
    }
    Ok(bindings)
}

pub const REGISTERS: [&str; 4] = ["data", "work", "scratch", "exponent"];

/// Preserve the contribution from each selected initial kernel, before any
/// extra provider windows. This witnesses the per-owner replacement identity.
/// Supports both single-register `"exponent"` and multi-register `"exponent_0..exponent_{d-1}"`.
pub fn reserve_claims(ledger: &Value) -> Result<Value> {
    let mut demands = json!({"data":{},"work":{},"scratch":{}});
    let need_map = ledger["reserve_need"].as_object().ok_or("reserve_map")?;
    for key in need_map.keys() {
        demands[key] = json!({});
    }
    let is_exp_role = |r: &str| {
        r == "exponent"
            || r.strip_prefix("exponent_")
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
    };
    for part in ledger["parts"].as_array().ok_or("ledger_parts")? {
        let role = part["role"].as_str().ok_or("ledger_role")?;
        let r = &part["reference"];
        if PRODUCTS.contains(&role) {
            for j in 0..2 {
                let owner = r["owners"][j]
                    .as_str()
                    .filter(|s| REGISTERS.contains(s))
                    .ok_or("reserve_owner")?;
                let extra = if matches!(r["kernel"].as_str(), Some("grow" | "phase_triple_product")) {
                    r["plain_reserve"][j].as_u64().ok_or("reserve_claim")?
                } else {
                    0
                };
                demands[owner][role] = json!(extra.checked_add(1).ok_or("reserve_overflow")?);
            }
        } else if (REGISTERS.contains(&role) || is_exp_role(role)) && part.get("parity_iqft").is_none() {
            demands[role][role] = json!(r["workspace"].as_u64().ok_or("fourier_reserve")?);
        }
    }
    for (name, expected) in need_map {
        let cap = demands[name]
            .as_object()
            .ok_or("reserve_map")?
            .values()
            .filter_map(Value::as_u64)
            .max()
            .unwrap_or(0);
        if expected != &json!(cap) {
            return Err("owner_maximum");
        }
    }
    Ok(demands)
}
