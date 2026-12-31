use crate::json::{number, object, tag, version, Object, Result};
use serde_json::{json, Value};
use std::collections::BTreeMap;

const SYNTH: [&str; 5] = ["", "ross_selinger", "fallback", "mixed_fallback", "direct"];
const FAMILIES: [&str; 5] = ["data", "work", "scratch", "comparator", "exponent"];
const STEPS: [&str; 4] = ["step1", "step2", "step4", "step5"];
const CUTS: [&str; 7] = ["t1", "t2", "t5", "wide", "carry", "accum", "low"];
const ROLES: [&str; 3] = ["work", "dataCarry", "scratch"];
pub const KEYS: [&str; 8] = [
    "submitted_readout",
    "submitted_primitive",
    "submitted_phase_leaf",
    "submitted_full_run",
    "submitted_comparator",
    "submitted_hybrid_step3",
    "submitted_hybrid_approx_ct",
    "submitted_aqft_driver",
];

fn synthesis(text: &str) -> Result<u8> {
    SYNTH
        .iter()
        .position(|name| *name == text)
        .map(|i| i as u8)
        .ok_or("unknown_synthesis")
}

fn backend(code: u8) -> &'static str {
    match code {
        5 => "catalytic",
        6 => "selective_kick",
        7 => "signed_product",
        8 => "cma",
        9 => "catalytic-b2",
        10 => "adaptive-b3",
        _ => SYNTH[code as usize],
    }
}

fn option_method(obj: &Object, k: &str) -> Result<u8> {
    let text = tag(obj, k, "")?;
    if obj.contains_key(k) && text.is_empty() {
        return Err("empty_synthesis");
    }
    synthesis(text)
}

// Canonical text is checked here. Arithmetic belongs to the verified allocator.
#[derive(Default)]
struct Budget {
    terms: Vec<Vec<u8>>,
    reservations: BTreeMap<String, String>,
}

impl Budget {
    fn reserve(&mut self, site: &str, obj: &Object) -> Result<()> {
        let text = tag(obj, "max_error", "")?;
        let (coefficient, scale) = text.split_once("e-").ok_or("expected_exact_decimal")?;
        let n = scale.parse::<u32>().map_err(|_| "error_scale")?;
        if scale != n.to_string()
            || !method_rules::ceiling(coefficient.as_bytes(), n)
            || coefficient.ends_with('0')
        {
            return Err("noncanonical_ceiling");
        }
        let mut term = vec![0; 60];
        for (digit, byte) in term[n as usize - coefficient.len()..]
            .iter_mut()
            .zip(coefficient.bytes())
        {
            *digit = byte - b'0';
        }
        self.terms.push(term);
        self.reservations.insert(site.to_owned(), text.to_owned());
        Ok(())
    }
}

fn leaf(obj: &Object, triple: bool, fixed: bool, budget: &mut Budget) -> Result<u8> {
    if obj.contains_key("submitted_phase_leaf") && obj.contains_key("submitted_primitive") {
        return Err("exclusive_primitive_leaf");
    }
    if let Some(v) = obj.get("submitted_primitive") {
        let p = object(v, &["schema", "backend", "scope", "atlas"])?;
        version(p, "forshor.primitive-selection/v1")?;
        if tag(p, "scope", "")? != if triple { "ptp" } else { "pp" } {
            return Err("primitive_scope");
        }
        return match tag(p, "backend", "")? {
            "catalytic-b2" if !p.contains_key("atlas") => Ok(9),
            "adaptive-b3" => {
                if !matches!(
                    tag(p, "atlas", "auto")?,
                    "auto" | "standalone" | "2^-40" | "2^-41" | "2^-45"
                ) {
                    return Err("primitive_scope");
                }
                Ok(10)
            }
            _ => Err("primitive_scope"),
        };
    }
    let Some(v) = obj.get("submitted_phase_leaf") else {
        return Ok(0);
    };
    let p = v.as_object().ok_or("leaf_object")?;
    version(p, "forshor.phase-leaf/v1")?;
    match tag(p, "form", "")? {
        "rotations" => {
            object(v, &["schema", "form", "method"])?;
            let m = option_method(p, "method")?;
            if m <= 1 {
                return Err("omit_default_leaf");
            }
            Ok(m)
        }
        "uniform" => {
            object(v, &["schema", "form"])?;
            Ok(9)
        }
        "signed_product" => {
            object(v, &["schema", "form"])?;
            Ok(7)
        }
        "cma" => {
            object(v, &["schema", "form", "max_error", "max_leaf_bits", "rest"])?;
            if p.contains_key("max_leaf_bits") {
                number(p, "max_leaf_bits", 1)?;
            } else if option_method(p, "rest")? > 1 {
                return Err("cma_rest_without_cutoff");
            }
            option_method(p, "rest")?;
            budget.reserve("leaf", p)?;
            Ok(8)
        }
        // Compose-overlay leaves, priced on the standalone product by
        // `compose::standalone_leaf` (fixed product boards only).
        "hwp" | "load_free_leaf_p" if fixed => {
            crate::compose::standalone_leaf::parse(v)?;
            Ok(if tag(p, "form", "")? == "hwp" { 11 } else { 12 })
        }
        _ => Err("leaf_not_offered"),
    }
}

fn readout(obj: &Object, board: u8) -> Result<bool> {
    match tag(obj, "submitted_readout", "coherent")? {
        "coherent" => Ok(false),
        "semiclassical" if board == 2 => Ok(true),
        _ => Err("readout_route"),
    }
}

fn cuts(obj: &Object, hybrid: bool) -> Result<Object> {
    let Some(value) = obj.get("submitted_hybrid_approx_ct") else {
        return Ok(Object::new());
    };
    if !hybrid {
        return Err("hybrid_required");
    }
    let mut slots = CUTS.to_vec();
    slots.push("schema");
    let mut out = object(value, &slots)?.clone();
    version(&out, "forshor.hybrid-approx-ct/v2")?;
    out.remove("schema");
    if out.is_empty() {
        return Err("empty_hybrid_cuts");
    }
    for (slot, cut) in &out {
        let _ = slot;
        let entry = object(cut, &["cut", "t", "m"])?;
        let name = tag(entry, "cut", "")?;
        if !matches!(name, "truncated" | "leading_bit" | "classic") {
            return Err("cut_kind");
        }
        if entry.len() != 2 {
            return Err("cut_shape");
        }
        // Reference schema uses `t` even for a classic cut; keep the alias `m`.
        number(
            entry,
            if name == "classic" && entry.contains_key("m") {
                "m"
            } else {
                "t"
            },
            0,
        )?;
    }
    Ok(out)
}

fn driver(obj: &Object, hybrid: bool, slots: &mut Object) -> Result<Object> {
    let Some(value) = obj.get("submitted_aqft_driver") else {
        return Ok(Object::new());
    };
    let mut entries = object(value, &["schema", "work", "dataCarry", "scratch"])?.clone();
    version(&entries, "forshor.aqft-driver/v1")?;
    entries.remove("schema");
    if entries.is_empty() {
        return Err("empty_driver");
    }
    for role in ROLES {
        let Some(setting) = entries.get(role) else {
            continue;
        };
        let d = object(setting, &["choice", "m", "t"])?;
        let kind = match tag(d, "choice", "")? {
            "classic" => "classic",
            "arithmeticCT" => "truncated",
            "directCT" => "leading_bit",
            _ => return Err("driver_choice"),
        };
        if d.len() != 2 {
            return Err("driver_shape");
        }
        let parameter = if kind == "classic" { "m" } else { "t" };
        let size = number(d, parameter, 1)?;
        if hybrid {
            let affected: &[&str] = match role {
                "work" => &["t1", "t5"],
                "dataCarry" => &["t2"],
                _ => return Err("inactive_driver"),
            };
            for &slot in affected {
                if slots
                    .insert(slot.into(), json!({"cut":kind,"t":size}))
                    .is_some()
                {
                    return Err("stacked_driver");
                }
            }
        }
    }
    Ok(entries)
}

pub fn resolve(selected: &Value, board: u8, product: &Value, shave: bool) -> Result<Value> {
    let obj = selected.as_object().ok_or("methods_object")?;
    if obj
        .keys()
        .any(|name| !KEYS.contains(&name.as_str()) && name != "submitted_scaled_catalytic_route")
    {
        return Err("unknown_method_field");
    }
    let triple = product["mode"] == "PhaseTripleProduct";
    let tree = product["tree"] == true;
    let (scratch, sliced) = method_rules::canonical_shave_fields(
        shave,
        product["scratch_negation"] == true,
        product["sliced_add"] == true,
    );
    if !method_rules::board_ok(board, triple, tree, scratch, sliced, shave) {
        return Err("board_product_mismatch");
    }
    if board != 2
        && obj.keys().any(|s| {
            !matches!(
                s.as_str(),
                "submitted_readout" | "submitted_primitive" | "submitted_phase_leaf"
            )
        })
    {
        return Err("full_only_fields");
    }
    let measured = readout(obj, board)?;
    let mut budget = Budget::default();
    let leaf = leaf(obj, triple, board != 2, &mut budget)?;
    // `hwp` / `load_free_leaf_p` replace the product's leaf rotations only; every method rule
    // below sees the default leaf. The full board offers them in compose designs only.
    let (leaf, leaf_method) = match leaf {
        11 => (0, "hwp"),
        12 => (0, "load_free_leaf_p"),
        0 => (0, "ross_selinger"),
        code => (code, backend(code)),
    };
    let hybrid = match tag(obj, "submitted_comparator", "scratch")? {
        "scratch" => false,
        "HRS-PP-hybrid" => true,
        _ => return Err("comparator"),
    };
    let helper = tag(obj, "submitted_hybrid_step3", "borrowed_helper")?;
    if obj.contains_key("submitted_hybrid_step3") && helper == "borrowed_helper" {
        return Err("omit_default_helper");
    }
    if !matches!(helper, "borrowed_helper" | "flag_carry") {
        return Err("hybrid_step3");
    }
    let scaled = tag(obj, "submitted_scaled_catalytic_route", "A")?;
    if obj.contains_key("submitted_scaled_catalytic_route") && scaled == "A" {
        return Err("omit_default_route");
    }
    if !matches!(scaled, "A" | "B-Y" | "B-ext" | "B-pp") {
        return Err("scaled_route");
    }
    let mut slots = cuts(obj, hybrid)?;
    let drivers = driver(obj, hybrid, &mut slots)?;
    let none = Object::new();
    let design = if let Some(v) = obj
        .get("submitted_full_run")
        .filter(|v| v.get("profile").is_none())
    {
        let wrapper = object(v, &["schema", "design"])?;
        version(wrapper, "forshor.full-run-selection/v1")?;
        let d = object(
            &v["design"],
            &["schema", "qft", "synthesis", "phase_product"],
        )?;
        version(d, "forshor.design-local/v1")?;
        if !d.contains_key("qft") {
            return Err("missing_qft");
        }
        d
    } else {
        if let Some(v) = obj.get("submitted_full_run") {
            let descriptor = object(v, &["schema", "profile"])?;
            version(descriptor, "forshor.full-run-selection/v1")?;
            if tag(descriptor, "profile", "")? != "reference" {
                return Err("unsupported_profile");
            }
        }
        &none
    };
    let families = match design.get("qft") {
        Some(v) => object(v, &FAMILIES)?,
        None => &none,
    };
    let phases = match design.get("phase_product") {
        Some(v) => object(v, &STEPS)?,
        None => &none,
    };
    let global = match design.get("synthesis") {
        None => 0,
        Some(v) => {
            let g = option_method(object(v, &["global"])?, "global")?;
            if g == 0 {
                return Err("missing_global");
            }
            g
        }
    };
    let mut roles = Object::new();
    let mut admission_limits = Vec::new();
    if shave && !obj.is_empty() {
        admission_limits.push("legacy:plain_shave_only");
    }
    if scratch && !obj.is_empty() {
        admission_limits.push("legacy:plain_scratch_only");
    }
    let mut has_method = global != 0;
    let mut comparator_method = false;
    for (id, name) in FAMILIES.iter().enumerate() {
        let live = method_rules::active(id as u8, measured, hybrid);
        if !live && !families.contains_key(*name) {
            continue;
        }
        let q = match families.get(*name) {
            None => &none,
            Some(v) => {
                let q = object(v, &["target", "backend", "max_error", "rotation_backend", "expander_cert"])?;
                if q.is_empty() || q.contains_key("backend") != q.contains_key("target") {
                    return Err("family_shape");
                }
                q
            }
        };
        let backend_name = tag(q, "backend", "ross_selinger")?;
        let cat = match backend_name {
            "ross_selinger" | "mb_linear_a" | "mb_linear_b" => false,
            "catalytic" => true,
            _ => return Err("qft_backend"),
        };
        if q.contains_key("expander_cert") && backend_name != "mb_linear_b" {
            return Err("family_shape");
        }
        if let Some(cert_v) = q.get("expander_cert") {
            let cert: forshor_schema::ExpanderCert =
                serde_json::from_value(cert_v.clone()).map_err(|_| "E:mb-qft-no-certificate")?;
            forshor_provider_mb_linear_qft::verify_expander_cert(&cert)
                .map_err(|_| "E:mb-qft-no-certificate")?;
        }
        let approx = match tag(q, "target", "exact")? {
            "exact" => false,
            "approximate" => true,
            _ => return Err("qft_target"),
        };
        if approx {
            budget.reserve(name, q)?;
        } else if q.contains_key("max_error") {
            return Err("exact_with_error");
        }
        let method = option_method(q, "rotation_backend")?;
        if *name == "exponent" && !hybrid && !measured && (1..=8).contains(&leaf) && method != 0 {
            admission_limits.push("legacy:leaf_exponent_method");
        }
        if !method_rules::family_ok(id as u8, measured, hybrid, cat, method) {
            return Err("inactive_or_conflicting_family");
        }
        if *name == "comparator" {
            comparator_method = method > 1;
            if approx && (!cat || scaled != "A") {
                admission_limits.push("legacy:approximate_comparator");
            }
        }
        let driver_name = if *name == "data" { "dataCarry" } else { name };
        if drivers.contains_key(driver_name) && (approx || cat || matches!(backend_name, "mb_linear_a" | "mb_linear_b")) {
            return Err("stacked_driver");
        }
        if drivers.contains_key(driver_name) && !hybrid && method > 1 {
            admission_limits.push("legacy:driver_family_synthesis");
        }
        let cut = match *name {
            "work" => slots.contains_key("t1") || slots.contains_key("t5"),
            "data" => slots.contains_key("t2"),
            "comparator" => ["wide", "carry", "accum", "low"]
                .iter()
                .any(|k| slots.contains_key(*k)),
            _ => false,
        };
        if approx && cut {
            return Err("stacked_cut");
        }
        has_method |= method != 0;
        let replacement = drivers.get(driver_name);
        let folded = match *name {
            "work" => vec!["t1", "t5"],
            "data" => vec!["t2"],
            "comparator" => vec!["wide", "carry", "accum", "low"],
            _ => vec![],
        };
        let members: Object = folded
            .into_iter()
            .filter_map(|k| slots.get(k).map(|v| (k.to_owned(), v.clone())))
            .collect();
        let native = !cat && !matches!(backend_name, "mb_linear_a" | "mb_linear_b") && !approx && replacement.is_none();
        let twiddle = if *name == "exponent" {
            method_rules::exponent_owner(measured, method, leaf, global)
                .ok_or("inactive_or_conflicting_family")?
        } else {
            method_rules::twiddle(method, leaf, global)
        };
        let origin = if twiddle == 9 {
            "B2"
        } else if twiddle == 10 {
            "B3"
        } else if method != 0 {
            "site"
        } else if leaf != 0 && (*name != "exponent" || leaf >= 5) {
            "leaf"
        } else if global != 0 {
            "global"
        } else {
            "reference"
        };
        roles.insert(name.to_string(),json!({"family_backend":backend_name,
            "family_target":if approx {"approximate"} else {"exact"},
            "effective":if replacement.is_some() {"driver"} else if cut || (*name=="comparator" && scaled!="A") {"per_member"}
                else if cat {"catalytic"} else if matches!(backend_name, "mb_linear_a" | "mb_linear_b") {backend_name}
                else if approx {"banded"} else {"native"},
            "driver":replacement,"overridden_slots":members,
            "scaled_member":if *name=="comparator" && scaled!="A" {Some(scaled)}else{None},
            "approximation_scope":if *name=="comparator" && approx {Some("unscaled_members_only")}else{None},
            "native_twiddles_if_present":if native {Some(backend(twiddle))}else{None},
            "twiddle_source":if native {Some(origin)}else{None},
            "non_leaf_rotations_if_present":if cat {None}else{Some(backend(method_rules::resolve(method,0,global)))}}));
    }
    if !method_rules::hybrid_ok(
        hybrid,
        helper != "borrowed_helper",
        !slots.is_empty(),
        scaled != "A",
    ) {
        return Err("hybrid_conflict");
    }
    if comparator_method && scaled != "A" {
        admission_limits.push("legacy:scaled_comparator_method");
    }
    let mut steps = Object::new();
    let mut kicks = Vec::new();
    let mut catalytic = false;
    for (&site, num) in STEPS.iter().zip([1u8, 2, 4, 5]) {
        let mut method = 0;
        if let Some(v) = phases.get(site) {
            let step = v.as_object().ok_or("step_object")?;
            method = match tag(step, "backend", "")? {
                "catalytic" => {
                    object(v, &["backend", "max_error", "max_leaf_bits"])?;
                    if step.contains_key("max_leaf_bits") {
                        number(step, "max_leaf_bits", 1)?;
                    }
                    if hybrid && num == 4 {
                        return Err("hybrid_step4");
                    }
                    budget.reserve(site, step)?;
                    catalytic = true;
                    5
                }
                "selective_kick" => {
                    object(v, &["backend", "max_gradient_bits"])?;
                    kicks.push((num, number(step, "max_gradient_bits", 4)?));
                    6
                }
                _ => {
                    object(v, &["backend"])?;
                    let m = option_method(step, "backend")?;
                    if m == 0 {
                        return Err("step_backend");
                    }
                    has_method |= m > 1;
                    m
                }
            };
        }
        steps.insert(site.to_owned(),json!({"selection":backend(method_rules::resolve(method,leaf,global)),
            "source":if method!=0 {"step"} else if leaf!=0 {"leaf"} else if global!=0 {"global"} else {"reference"}}));
    }
    for (num, bits) in kicks {
        if !method_rules::kick_ok(num, bits) {
            return Err("selective_kick_conflict");
        }
        if num == 1 || num == 5 {
            admission_limits.push("G1:controlled_kick");
        }
        if !measured
            || num == 1
            || num == 5
            || hybrid
            || !families.is_empty()
            || has_method
            || catalytic
            || !drivers.is_empty()
            || leaf != 0
            || sliced
            || shave
        {
            admission_limits.push("legacy:selective_kick_scope");
        }
    }
    if leaf == 7 && (catalytic || !drivers.is_empty()) {
        admission_limits.push("legacy:signed_product_conflict");
    }
    if !hybrid && !drivers.is_empty() {
        let exponent_only = design.len() == 2
            && families.len() == 1
            && families
                .get("exponent")
                .is_some_and(|v| v.get("rotation_backend").is_none());
        if !measured && obj.contains_key("submitted_full_run") && !exponent_only {
            admission_limits.push("legacy:coherent_driver_exponent_only");
        }
        if !measured && !tree && !obj.contains_key("submitted_full_run") {
            admission_limits.push("model_only:coherent_band_driver_dispatch");
        }
        let constructed = catalytic || families.values().any(|v| v.get("target").is_some());
        if leaf == 8 || ((1..=4).contains(&leaf) && (!measured || constructed)) {
            admission_limits.push("legacy:leaf_aqft");
        }
        if leaf == 9 && (!measured || constructed) {
            admission_limits.push("legacy:driver_primitive_exclusive");
        }
        if leaf == 9 && has_method {
            admission_limits.push("legacy:driver_primitive_synthesis");
        }
    }
    if hybrid && catalytic && (!measured || leaf != 0) {
        admission_limits.push("legacy:hybrid_step_conflict");
    }
    if sliced
        && (leaf != 0 && (!matches!(leaf, 9 | 10) || triple || tree)
            || catalytic
            || has_method
            || tree && (hybrid || !drivers.is_empty()))
    {
        admission_limits.push("legacy:sliced_conflict");
    }
    if !measured
        && !families.is_empty()
        && !families.contains_key("exponent")
        && (!has_method
            || hybrid
                && families
                    .values()
                    .any(|family| family.get("target").is_some()))
    {
        admission_limits.push("legacy:coherent_anchor");
    }
    if !measured && catalytic && (!families.contains_key("exponent") || has_method) {
        admission_limits.push("legacy:coherent_step_conflict");
    }
    let remaining = exact_budget::allocate(&budget.terms).ok_or("error_pool_exhausted")?;
    let digits: String = remaining.iter().map(|d| char::from(b'0' + d)).collect();
    let mut result = json!({"phase_leaf":leaf_method,"declared_ceilings":budget.reservations,
                            "admission_limits":admission_limits,
                            "remaining_after_declarations":format!("0.{digits}"),
                            "pool_scope":"input ceilings only; effective precision and coverage require pricing"});
    if board == 2 {
        result["order_finding"] = json!({"readout":if measured {"semiclassical"}else{"coherent"},
            "comparator":if hybrid {"HRS-PP-hybrid"}else{"scratch"},
            "step3":if hybrid {Some(helper)}else{None},"scaled_route":if hybrid {Some(scaled)}else{None},
            "qft":roles,"phase_product":steps,"driver":drivers,"hybrid_cuts":slots,
            "residual_rotations":backend(method_rules::resolve(0,0,global))});
    }
    Ok(result)
}
