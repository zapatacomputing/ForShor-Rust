//! Validate the emitted ledger independently of the allocator's cursor.
//! #102 uses the data carry as the first reserve, not an active data bit.
use crate::json::Result;
use crate::size::algebra::nat;
use crate::{bytes, digest};
use native_assembly::Tail;
use serde_json::{json, Value};

fn integer(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("refinement_integer")
}

fn interval(value: &Value) -> Result<(u64, u64)> {
    let pair = value
        .as_array()
        .filter(|v| v.len() == 2)
        .ok_or("wire_interval")?;
    let (lo, hi) = (integer(&pair[0])?, integer(&pair[1])?);
    if hi < lo {
        return Err("wire_direction");
    }
    Ok((lo, hi))
}

fn layout(ledger: &Value, n: u64, w: u64, m: u64) -> Result<Value> {
    let windows = &ledger["disjoint_half_open"];
    let need = &ledger["reserve_need"];
    let s = n + w + 3;
    let mut spans = Vec::new();
    let mut ext = json!({});
    for (name, size) in [("exponent", m), ("data", n), ("work", w), ("scratch", s)] {
        let active = interval(&windows[name])?;
        let reserve = interval(&windows[format!("{name}_reserve")])?;
        let carry = u64::from(name == "data");
        if active.1 - active.0 != size + carry || reserve.1 - reserve.0 != integer(&need[name])? {
            return Err("register_signature");
        }
        spans.extend([active, reserve]);
        let mut spare = Vec::new();
        if carry == 1 {
            spare.push((active.1 - 1, active.1));
        }
        spare.push(reserve);
        ext[name] = json!({"active":[active.0,active.1-carry],"reserve_segments":spare,"capacity":reserve.1-reserve.0+carry});
    }
    let flag = interval(&windows["flag"])?;
    let tmp = interval(&windows["serial_temporaries"])?;
    if flag.1 - flag.0 != 1 || tmp.1 == tmp.0 {
        return Err("flag_or_clean_temporary");
    }
    ext["flag"] = json!(flag.0);
    spans.extend([flag, tmp]);
    if let Some(window) = windows.get("fourier") {
        let (lo, hi) = interval(window)?;
        if hi - lo != integer(&ledger["fourier_effects"]["catalyst"])? || lo != tmp.1 {
            return Err("fourier_window");
        }
        spans.push((lo, hi));
    }
    spans.sort_unstable();
    let mut end = 0;
    for (a, b) in spans {
        if a != end {
            return Err("overlap_or_gap");
        }
        end = b;
    }
    if end != integer(&ledger["Q_disjoint"])?
        || ledger["scratch"] != s
        || ledger["registers"] != n + w + s + 2 + m
    {
        return Err("workspace_binding");
    }
    Ok(ext)
}

fn placement(reference: &Value, capacity: [u64; 2]) -> Result<()> {
    let plain = &reference["plain_reserve"];
    for i in 0..2 {
        if !native_guards::owner_fits(capacity[i], 0, integer(&plain[i])?)
            || integer(&reference["available"][i])? != capacity[i] - 1
        {
            return Err("rectangular_reserve");
        }
    }
    let candidate = &reference["candidate"];
    let mut capacity = capacity;
    let wide_x = integer(&reference["xw"])? > integer(&reference["zw"])?;
    if !wide_x {
        capacity.swap(0, 1);
    }
    let mut fits = !candidate.is_null();
    if fits {
        if candidate["wide_first"] != if wide_x { "x" } else { "z" } {
            return Err("operand_order");
        }
        for (i, cap) in capacity.into_iter().enumerate() {
            let padding = integer(&candidate["padding_wide_narrow"][i])?;
            let required = integer(&candidate["reserve_wide_narrow"][i])?;
            fits &= native_guards::owner_fits(cap, padding, required);
        }
    }
    if reference["placement"] != if fits { "balanced" } else { "rectangle" } {
        return Err("placement_guard");
    }
    Ok(())
}

pub fn check(
    roles: &Value,
    n: u32,
    w: u32,
    m: u32,
    order: &str,
    tail: Tail,
    h: Option<u32>,
    ledger: &Value,
) -> Result<Value> {
    let (n, w, m) = (u64::from(n), u64::from(w), u64::from(m));
    let s = n + w + 3;
    let ext = layout(ledger, n, w, if tail == Tail::Feedback { 1 } else { m })?;
    let gradient = ledger["fourier_effects"]["catalyst"].as_u64().unwrap_or(0);
    let parts = ledger["parts"]
        .as_array()
        .filter(|v| v.len() == 9 + usize::from(gradient > 0))
        .ok_or("role_count")?;
    let part = |site: &str| {
        parts
            .iter()
            .find(|p| p["role"] == site)
            .ok_or("missing_site")
    };
    let capacity = |name: &str| integer(&ledger["reserve_need"][name]);
    if gradient > 0 {
        let prep = part("fourier_prep")?;
        if gradient < 4
            || prep["count"] != 1
            || prep["reference"]["width"] != gradient
            || nat(&prep["rotations"])? != (gradient - 3).into()
        {
            return Err("fourier_preparation");
        }
    }
    for (role, x, z, control, copies) in [
        ("step1", n + 1, w + 1, true, m),
        ("step5", n + 2, w + 1, true, m),
        ("step2", w + 1, n + 2, false, m),
        ("step4", w + 1, s + 1, false, 2 * m),
        ("data", n + 1, 0, false, 2 * m),
        ("work", w, 0, false, 2 * m),
        ("scratch", s, 0, false, 4 * m),
        ("exponent", m, 0, false, 1),
    ] {
        if role == "exponent" && tail != Tail::Split {
            continue;
        }
        let row = part(role)?;
        let r = &row["reference"];
        if r["xw"] != x || r["zw"] != z || r["controlled"] != control || row["count"] != copies {
            return Err("site_signature");
        }
        let kernel = &roles[role];
        if r["kernel"] == "driver12" {
            let change = &ledger["fourier_effects"]["changes"][role];
            if z != 0
                || r["selection"] != change["choice"]
                || change["calls"] != copies
                || change["width"] != x
            {
                return Err("driver_binding");
            }
            if kernel != "leaf" && r["request_sha256"] != digest(&bytes(kernel)) {
                return Err("driver_identity");
            }
        } else if kernel == "leaf" {
            if r["kernel"] != "unbalanced_terminal" {
                return Err("leaf_identity");
            }
        } else if r["request_sha256"] != digest(&bytes(kernel)) {
            return Err("program_identity");
        }
        if z == 0 {
            if integer(&r["workspace"])? > capacity(role)? {
                return Err("transform_capacity");
            }
        } else {
            // This cost projection has no primitive direction to observe.
            // Only the separate `refine` trace may establish that fact.
            let owners = match role {
                "step1" | "step5" => ["data", "work"],
                "step2" => ["work", "data"],
                _ => ["work", "scratch"],
            };
            if r["owners"] != json!(owners) {
                return Err("register_order");
            }
            let caps = [capacity(owners[0])?, capacity(owners[1])?];
            if caps.contains(&0) {
                return Err("missing_extension");
            }
            if r["kernel"] == "grow" {
                placement(r, caps)?;
            }
        }
    }
    if part("own")?["count"] != m {
        return Err("own_multiplicity");
    }
    match tail {
        Tail::Feedback => {
            if order != "descending" || part("feedback")?["count"] != m - 1 {
                return Err("feedback_contract");
            }
        }
        Tail::External => {
            let p = part("exponent")?;
            if p["parity_iqft"]["width"] != m || p["base_T"] != p["parity_iqft"]["T"] {
                return Err("external_tail");
            }
        }
        Tail::Split => (),
    }
    for row in parts {
        if let Some(unit) = row.get("per_call") {
            for k in ["base_T", "rotations"] {
                if nat(&unit[k])? * nat(&row["count"])? != nat(&row[k])? {
                    return Err("term_multiplicity");
                }
            }
        }
    }
    let terminal = roles
        .as_object()
        .ok_or("role_map")?
        .values()
        .all(|v| v == "leaf");
    let core = terminal
        && tail == Tail::Split
        && order == "ascending"
        && m >= 2
        && ledger.get("fourier_effects").is_none();
    if core
        && [
            capacity("exponent")?,
            capacity("data")? + 1,
            capacity("work")?,
            capacity("scratch")?,
        ] != [2, 3, 2, 2]
    {
        return Err("leaf_workspace");
    }
    Ok(
        json!({"registers":ext,"active_end_exclusive":true,"owner_intervals":"partition_checked",
        "checked":["ordered_site_widths","control_and_owner_binding","kernel_identity","multiplicity","reserve_capacity","readout_dependency"],
        "dyadic_precision_guard":h.is_some(),"leaf_core_geometry":core,
        "power_index":if order=="ascending"{"e=i"}else{"e=m-1-i"},
        "power_rule":"a^(2^e) mod N, 0<=i<m",
        "open":["clean initialized quantum basis and spare wires","operator identity, restoration and ancilla cleanup of each selected arithmetic lowerer",
           "selected schedule and decoder realize the reference order event","aligned per-occurrence synthesis errors and full-state norm premises"],
        "application":"conditional","whole_lowering_verified":false}),
    )
}

/// Multi-register independent ledger verifier with full parity to `check`:
/// verifies Verus `feedback_rotations_multi`, `verify_interleaved_schedule`, `live_width_multi`,
/// `multi_power_index`, disjoint register intervals, body/exponent widths, kernel/program identity,
/// owner order, placement guards (`native_guards::owner_fits`), driver bindings, and `fourier_prep`.
pub fn check_multi(
    roles: &Value,
    n: u32,
    w: u32,
    spec: &forshor_schema::ExponentSpec,
    order: &str,
    tail: Tail,
    h: Option<u32>,
    ledger: &Value,
) -> Result<Value> {
    let (n, w) = (u64::from(n), u64::from(w));
    let s = n + w + 3;
    let m = spec.total_rounds();
    let d = spec.num_registers();
    let measured = spec.is_measured();
    let (ver_total, ver_fb) =
        method_rules::feedback_rotations_multi(&spec.widths, measured).ok_or("invalid_exponents")?;
    if ver_total != m || ver_fb != spec.feedback_rotations() {
        return Err("feedback_contract");
    }
    let widths_u32: Vec<u32> = spec
        .widths
        .iter()
        .map(|&v| u32::try_from(v).map_err(|_| "invalid_exponents"))
        .collect::<Result<Vec<_>>>()?;
    let seq = spec.round_sequence(order == "descending");
    let regs_u32: Vec<u32> = seq.iter().map(|&(r, _)| r).collect();
    let bits_u32: Vec<u32> = seq.iter().map(|&(_, b)| b).collect();
    if !method_rules::verify_interleaved_schedule(&widths_u32, &regs_u32, &bits_u32, measured) {
        return Err("noncausal_interleaving");
    }
    // Check per-register indexing via Verus `multi_power_index` on first & last positions of each register
    for r_id in 0..d {
        method_rules::multi_power_index(&widths_u32, r_id, 0, order == "descending", measured)
            .ok_or("noncausal_interleaving")?;
        method_rules::multi_power_index(
            &widths_u32,
            r_id,
            widths_u32[r_id] - 1,
            order == "descending",
            measured,
        )
        .ok_or("noncausal_interleaving")?;
    }
    let index_sha256 = digest(&bytes(&json!(seq)));

    let windows = &ledger["disjoint_half_open"];
    let need = &ledger["reserve_need"];
    let mut spans = Vec::new();
    let mut ext = json!({});
    for (name, size) in [("data", n), ("work", w), ("scratch", s)] {
        let active = interval(&windows[name])?;
        let reserve = interval(&windows[format!("{name}_reserve")])?;
        let carry = u64::from(name == "data");
        if active.1 - active.0 != size + carry || reserve.1 - reserve.0 != integer(&need[name])? {
            return Err("register_signature");
        }
        spans.extend([active, reserve]);
        let mut spare = Vec::new();
        if carry == 1 {
            spare.push((active.1 - 1, active.1));
        }
        spare.push(reserve);
        ext[name] = json!({"active": [active.0, active.1 - carry], "reserve_segments": spare, "capacity": reserve.1 - reserve.0 + carry});
    }
    if measured || d == 1 {
        let active = interval(&windows["exponent"])?;
        let reserve = interval(&windows["exponent_reserve"])?;
        if active.1 - active.0 != spec.control_wires() || reserve.1 - reserve.0 != integer(&need["exponent"])? {
            return Err("register_signature");
        }
        spans.extend([active, reserve]);
        ext["exponent"] = json!({"active": [active.0, active.1], "reserve_segments": [reserve], "capacity": reserve.1 - reserve.0});
    } else {
        for (j, &m_j) in spec.widths.iter().enumerate() {
            let k = format!("exponent_{j}");
            let active = interval(&windows[&k])?;
            let reserve = interval(&windows[format!("{k}_reserve")])?;
            if active.1 - active.0 != m_j || reserve.1 - reserve.0 != integer(&need[&k])? {
                return Err("register_signature");
            }
            spans.extend([active, reserve]);
            ext[&k] = json!({"active": [active.0, active.1], "reserve_segments": [reserve], "capacity": reserve.1 - reserve.0});
        }
    }
    let flag = interval(&windows["flag"])?;
    let tmp = interval(&windows["serial_temporaries"])?;
    if flag.1 - flag.0 != 1 || tmp.1 == tmp.0 {
        return Err("flag_or_clean_temporary");
    }
    ext["flag"] = json!(flag.0);
    spans.extend([flag, tmp]);
    if let Some(window) = windows.get("fourier") {
        let (lo, hi) = interval(window)?;
        if hi - lo != integer(&ledger["fourier_effects"]["catalyst"])? || lo != tmp.1 {
            return Err("fourier_window");
        }
        spans.push((lo, hi));
    }
    spans.sort_unstable();
    let mut end = 0u64;
    for (a, b) in spans {
        if a != end {
            return Err("overlap_or_gap");
        }
        end = b;
    }
    let body_wires = n + w + s + 2;
    let gradient = ledger["fourier_effects"]["catalyst"].as_u64().unwrap_or(0);
    let expected_parts = 8 + if measured { 1 } else { d } + usize::from(gradient > 0);
    let parts = ledger["parts"]
        .as_array()
        .filter(|v| v.len() == expected_parts)
        .ok_or("role_count")?;
    let part = |site: &str| parts.iter().find(|p| p["role"] == site).ok_or("missing_site");
    let capacity = |name: &str| integer(&ledger["reserve_need"][name]);

    // Verify Verus live_width_multi against ledger registers & live_extra
    let mut body_peak = 0u64;
    let mut iqft_peak = 0u64;
    for row in parts {
        let role_name = row["role"].as_str().unwrap_or("");
        let px = row["phase_extra"].as_u64().unwrap_or(0);
        if role_name == "exponent" || role_name.starts_with("exponent_") {
            iqft_peak = iqft_peak.max(px);
        } else if role_name != "fourier_prep" {
            body_peak = body_peak.max(px);
        }
    }
    let (ver_regs, ver_live) = method_rules::live_width_multi(
        body_wires,
        m,
        d as u64,
        spec.control_wires(),
        body_peak,
        iqft_peak,
        measured,
    )
    .ok_or("workspace_binding")?;
    if end != integer(&ledger["Q_disjoint"])?
        || ledger["scratch"] != s
        || ledger["registers"] != ver_regs
        || integer(&ledger["live_extra"])? != ver_live + gradient
    {
        return Err("workspace_binding");
    }

    if gradient > 0 {
        let prep = part("fourier_prep")?;
        if gradient < 4
            || prep["count"] != 1
            || prep["reference"]["width"] != gradient
            || nat(&prep["rotations"])? != (gradient - 3).into()
        {
            return Err("fourier_preparation");
        }
    }

    // Full body-site signature, kernel identity, owner order, transform capacity & placement checks
    for (role, x, z, control, copies) in [
        ("step1", n + 1, w + 1, true, m),
        ("step5", n + 2, w + 1, true, m),
        ("step2", w + 1, n + 2, false, m),
        ("step4", w + 1, s + 1, false, 2 * m),
        ("data", n + 1, 0, false, 2 * m),
        ("work", w, 0, false, 2 * m),
        ("scratch", s, 0, false, 4 * m),
    ] {
        let row = part(role)?;
        let r = &row["reference"];
        if r["xw"] != x || r["zw"] != z || r["controlled"] != control || row["count"] != copies {
            return Err("site_signature");
        }
        let kernel = &roles[role];
        if r["kernel"] == "driver12" {
            let change = &ledger["fourier_effects"]["changes"][role];
            if z != 0
                || r["selection"] != change["choice"]
                || change["calls"] != copies
                || change["width"] != x
            {
                return Err("driver_binding");
            }
            if kernel != "leaf" && r["request_sha256"] != digest(&bytes(kernel)) {
                return Err("driver_identity");
            }
        } else if kernel == "leaf" {
            if r["kernel"] != "unbalanced_terminal" {
                return Err("leaf_identity");
            }
        } else if r["request_sha256"] != digest(&bytes(kernel)) {
            return Err("program_identity");
        }
        if z == 0 {
            if integer(&r["workspace"])? > capacity(role)? {
                return Err("transform_capacity");
            }
        } else {
            let owners = match role {
                "step1" | "step5" => ["data", "work"],
                "step2" => ["work", "data"],
                _ => ["work", "scratch"],
            };
            if r["owners"] != json!(owners) {
                return Err("register_order");
            }
            let caps = [capacity(owners[0])?, capacity(owners[1])?];
            if caps.contains(&0) {
                return Err("missing_extension");
            }
            if r["kernel"] == "grow" {
                placement(r, caps)?;
            }
        }
    }
    if part("own")?["count"] != m {
        return Err("own_multiplicity");
    }
    match tail {
        Tail::Feedback => {
            if order != "descending" || part("feedback")?["count"] != ver_fb {
                return Err("feedback_contract");
            }
        }
        Tail::Split => {
            for (j, &m_j) in spec.widths.iter().enumerate() {
                let role_key = if d == 1 {
                    "exponent".to_string()
                } else {
                    format!("exponent_{j}")
                };
                let row = part(&role_key)?;
                let r = &row["reference"];
                if r["xw"] != m_j || r["zw"] != 0 || r["controlled"] != false || row["count"] != 1 {
                    return Err("site_signature");
                }
                let kernel = roles.get(&role_key).unwrap_or(&roles["exponent"]);
                if r["kernel"] == "driver12" {
                    let change = &ledger["fourier_effects"]["changes"][&role_key];
                    if r["selection"] != change["choice"]
                        || change["calls"] != 1
                        || change["width"] != m_j
                    {
                        return Err("driver_binding");
                    }
                    if kernel != "leaf" && r["request_sha256"] != digest(&bytes(kernel)) {
                        return Err("driver_identity");
                    }
                } else if kernel == "leaf" {
                    if r["kernel"] != "unbalanced_terminal" {
                        return Err("leaf_identity");
                    }
                } else if r["request_sha256"] != digest(&bytes(kernel)) {
                    return Err("program_identity");
                }
                if integer(&r["workspace"])? > capacity(&role_key)? {
                    return Err("transform_capacity");
                }
            }
        }
        Tail::External => {
            for (j, &m_j) in spec.widths.iter().enumerate() {
                let role_key = if d == 1 {
                    "exponent".to_string()
                } else {
                    format!("exponent_{j}")
                };
                let p = part(&role_key)?;
                if p["parity_iqft"]["width"] != m_j || p["base_T"] != p["parity_iqft"]["T"] {
                    return Err("external_tail");
                }
            }
        }
    }
    for row in parts {
        if let Some(unit) = row.get("per_call") {
            for k in ["base_T", "rotations"] {
                if nat(&unit[k])? * nat(&row["count"])? != nat(&row[k])? {
                    return Err("term_multiplicity");
                }
            }
        }
    }
    Ok(json!({
        "registers": ext,
        "active_end_exclusive": true,
        "owner_intervals": "partition_checked_multi",
        "checked": [
            "verus_feedback_rotations_multi",
            "verus_verify_interleaved_schedule",
            "verus_live_width_multi",
            "verus_multi_power_index",
            "multi_register_partition",
            "ordered_site_widths",
            "control_and_owner_binding",
            "kernel_identity",
            "placement_guard",
            "multiplicity",
            "reserve_capacity"
        ],
        "exponent_spec": spec.to_manifest(),
        "index_sha256": index_sha256,
        "dyadic_precision_guard": h.is_some(),
        "application": "conditional",
        "whole_lowering_verified": false
    }))
}

/// Keep the historical policy floor and selected site peak separate. A
/// transformed product or HRS has other windows; do not infer a tight peak.
pub fn peaks(ledger: &Value, live: u64, ancilla: bool) -> Result<Value> {
    let mut selected = 0;
    let mut applicable = ledger["scratch"] != 0;
    let mut excluded = vec![];
    for row in ledger["parts"].as_array().ok_or("parts")? {
        let r = &row["reference"];
        let mut peak = integer(&row["phase_extra"])?;
        if r.get("overlay").is_some()
            || r.get("signed_workspace").is_some()
            || r.get("serial_workspace").is_some() && r["kernel"] != "driver12"
        {
            applicable = false;
        }
        if let Some(p) = r["selected_extra"].as_u64() {
            if p < peak {
                excluded.push(row["role"].clone());
            }
            peak = p;
        }
        selected = selected.max(peak);
    }
    let windows = &ledger["disjoint_half_open"];
    if windows.get("selective_kick").is_some() || windows.get("catalytic").is_some() {
        applicable = false;
    }
    let resident = ledger["fourier_effects"]["catalyst"].as_u64().unwrap_or(0);
    let selected_q = integer(&ledger["registers"])? + selected + resident + u64::from(ancilla);
    Ok(
        json!({"convention":"Q_live retains the conservative candidate floor; selected_site_Q excludes rejected product proposals only where separable",
        "policy_floor_Q":live+u64::from(ancilla),"selected_site_Q":applicable.then_some(selected_q),
        "rejected_larger_candidates":if applicable{Some(excluded)}else{None}}),
    )
}
