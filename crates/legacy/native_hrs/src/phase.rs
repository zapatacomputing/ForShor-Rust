//! #397 steps_compose.project_hybrid. Only R1, R2 and R5 can share a
//! reference step. P4ab has its own angle even when it costs the same as R2.
use super::{
    int, per_call, selection::PhaseStep, split, Cost, Result as HrsResult, Run, Selection,
};
use forshor_schema::geometry::OrderFindingGeometry;
use legacy_shared::dims::Dims;
use num_bigint::BigUint;
use serde_json::{json, Map, Value};

// The public hybrid census supplies the pool caps and selected costs, but
// not the reserve guard. Reuse its exact product interpreter for that guard:
// equal rotation counts alone cannot establish equal interpolation weights.
use legacy_shared::census_product as product;
use legacy_shared::census_table as table;
type Result<T> = std::result::Result<T, String>;

fn square_reserve(request: &Value, d: &Dims) -> Result<(u64, u64)> {
    let bands = serde_json::from_value(request["bands"].clone()).map_err(|_| "phase bands")?;
    let tables = table::compile(bands)?;
    let root = if let Some(tree) = request.get("tree") {
        let words: Vec<usize> = serde_json::from_value(tree.clone()).map_err(|_| "phase tree")?;
        let mut rest = words.as_slice();
        let root = product::Route::parse(&mut rest, &tables, 0)?;
        if !rest.is_empty() {
            return Err("trailing phase tree data".into());
        }
        root
    } else {
        product::Route::Bands
    };
    let square = product::Engine::for_request(request).map_err(String::from)?.product(&tables, &root, d.side, d.side)?;
    Ok((square.rx, square.rz))
}

fn check_placement(
    step: u8,
    part: &Value,
    native: Cost,
    caps: &Value,
    reserve: (u64, u64),
    d: &Dims,
) -> HrsResult<()> {
    let (x, z) = match step {
        1 => (d.data + 1, d.side),
        2 => (d.side, d.data + 2),
        5 => (d.data + 2, d.side),
        _ => return Err("hybrid catalytic step conflict"),
    };
    let fits = |cap: u64, need: u64, width: u64| {
        cap.checked_sub(d.side - width)
            .is_some_and(|room| need <= room)
    };
    let square = fits(int(&caps[0])?, reserve.0, x) && fits(int(&caps[1])?, reserve.1, z);
    let (a, b) = if square { (d.side, d.side) } else { (x, z) };
    let sub = &part["expansion"][0];
    let reference = per_call(part)?;
    if part["count"] != d.x
        || sub["xw"] != a
        || sub["zw"] != b
        || (native.base, native.rot) != (reference.base, reference.rot)
    {
        return Err("hybrid_phase_placement");
    }
    // leaves/factors also check the original widths, template and multiplicity.
    Ok(())
}

fn grid(
    request: &Value,
    geo: &OrderFindingGeometry,
    part: &Value,
    step: u8,
    choice: &PhaseStep,
    signed_wide: bool,
) -> HrsResult<(Value, u64, u64)> {
    let d = &Dims::new(geo);
    let census_error = |e: String| {
        if e.starts_with(census_budget::EXCEEDED) {
            "census_budget_exceeded"
        } else if step == 2 {
            "grow_leaf_scope"
        } else {
            "round_factor_scope"
        }
    };
    let (leaves, change) = if step == 2 {
        let leaves = native_grow::leaves(request, geo, part, step).map_err(census_error)?;
        let out = native_catalytic::choose_at(&leaves, d.x, choice.text, choice.cutoff, geo.scratch_w);
        (leaves, out)
    } else {
        let (paths, rounds) = native_rounds::factors(request, geo, part, step).map_err(census_error)?;
        if rounds.len() as u64 != d.x {
            return Err("wrong_round_count");
        }
        let out = native_catalytic::controlled_at(&paths, &rounds, choice.text, choice.cutoff, geo.scratch_w);
        (paths, out)
    };
    let change = change.map_err(|e| match e.as_str() {
        "phase_grid_unavailable" => "phase_grid_unavailable",
        "phase_grid_boundary" => "phase_grid_boundary",
        "no_catalytic_shape" => "no_catalytic_shape",
        "phase_round_worker" => "component_worker_error",
        e if e.contains("time limit") => "component_timeout",
        _ => "phase_grid_limit",
    })?;
    let mut wide_saving = 0u64;
    let mut wide_extra = 0u64;
    if signed_wide {
        if let Some(limit) = choice.cutoff {
            for &(_, _, x, z, mult) in &leaves {
                let n = x + z;
                if n > limit {
                    let s = 8 * (2 * n - 2 - x.max(z));
                    wide_saving = wide_saving
                        .checked_add(
                            s.checked_mul(mult)
                                .and_then(|v| v.checked_mul(d.x))
                                .ok_or("step_overflow")?,
                        )
                        .ok_or("step_overflow")?;
                    let extra = (2 * n + 2 * z + 1).saturating_sub(4 * x.max(z));
                    wide_extra = wide_extra.max(extra);
                }
            }
        }
    }
    Ok((change, wide_saving, wide_extra))
}

pub(super) fn products(
    run: &mut Run,
    geo: &OrderFindingGeometry,
    options: &Selection,
    request: &Value,
    parts: &Value,
    sites: &Value,
) -> HrsResult<(Map<String, Value>, u64)> {
    let d = &Dims::new(geo);
    let mut changes = Map::new();
    let mut wide_signed_total = 0u64;
    let caps = &sites["pool_caps"];
    let reserve = if options.phases.is_empty() {
        None
    } else {
        Some(square_reserve(request, d).map_err(|_| "hybrid_phase_placement")?)
    };
    for (slot, role, step, index, repeats) in [
        ("load", "step1", 1, 0, 1),
        ("subtract", "step2", 2, 2, 1),
        ("site4Low", "step4", 4, 3, 4),
        ("unload", "step5", 5, 1, 1),
    ] {
        let native = split(&sites["extra"][slot])?;
        let peak = int(&sites["peak"][slot])?;
        let mut source = json!({"hybrid_pool_caps":caps});
        let Some(choice) = options.phases.get(role) else {
            run.charge(slot, d.x * repeats, native, peak, source);
            continue;
        };
        let part = &parts[index];
        check_placement(
            step,
            part,
            native,
            caps,
            reserve.ok_or("hybrid_phase_placement")?,
            d,
        )?;
        let (mut change, wide_saving, wide_extra) =
            grid(request, geo, part, step, choice, options.signed)?;

        let bound: BigUint = change["bound_units"]
            .as_str()
            .ok_or("phase bound")?
            .parse()
            .map_err(|_| "phase bound")?;
        if change["reserved_units"] != choice.allowance.to_string() || bound > choice.allowance {
            return Err("phase_budget");
        }
        let shell = change["shell_delta"].as_i64().ok_or("shell_delta")?;
        let rows = int(&change["ands"])?
            .checked_mul(4)
            .ok_or("step_overflow")?;
        let base = int(&part["base"])?
            .checked_add_signed(shell)
            .and_then(|n| n.checked_add(rows))
            .and_then(|n| n.checked_sub(wide_saving))
            .ok_or("step_overflow")?;
        let rot = int(&part["rotations"])?
            .checked_sub(int(&change["rotations_removed"])?)
            .ok_or("step_overflow")?;
        if rot % d.x != 0
            || choice.cutoff.is_none() && rot != 0
            || step == 2 && base % d.x != 0
        {
            return Err("hybrid phase residual");
        }
        let leaf_q = int(&change["leaf_qubits"])?.max(wide_extra);
        let workspace = peak.checked_add(leaf_q).ok_or("phase_workspace")?;
        run.catalyst = run.catalyst.max(int(&change["W"])? as usize);
        // Controlled steps have round-dependent AND counts, so the aggregate
        // must be charged once, without rounding a fictitious per-call base.
        run.accumulate(1, Cost { base, rot }, workspace);
        change["phase"] = json!(slot);
        change["phase_extra"] = json!(peak);
        change["expansion"] = part["expansion"].clone();
        change["old_base"] = part["base"].clone();
        change["new_base"] = json!(base);
        change["workspace"] = json!(workspace);
        change["calculation"] = json!("dynamic_rational_grid");
        if wide_saving > 0 {
            change["wide_signed_saving"] = json!(wide_saving);
            wide_signed_total += wide_saving;
        }
        changes.insert(role.to_string(), change);
        source["catalytic_step"] = json!(role);
        run.attribution
            .push(json!({"slot":slot,"calls":d.x,"total_base":base,
            "per_call_base":(step == 2).then_some(base / d.x),"per_call_rotations":rot / d.x,
            "workspace":workspace,"source":source}));
    }
    Ok((changes, wide_signed_total))
}

#[test]
fn reserve_boundary_is_not_a_rotation_count_test() {
    let d = &Dims::new(&OrderFindingGeometry::for_n(2048).unwrap());
    // Hold both prices fixed while crossing the guard by one wire.
    let cost = Cost { base: 32, rot: 2 };
    for (step, x, z) in [(1, 2049, d.side), (2, d.side, 2050), (5, 2050, d.side)] {
        let reserve = (10, 11);
        let caps = [reserve.0 + d.side - x, reserve.1 + d.side - z];
        let mut short = caps;
        short[usize::from(step == 2)] -= 1;
        let mut part = json!({"base":cost.base*d.x,"rotations":cost.rot*d.x,
            "count":d.x,"expansion":[{"xw":d.side,"zw":d.side}]});
        let check = |row: &Value, space| check_placement(step, row, cost, &json!(space), reserve, d);
        assert!(check(&part, caps).is_ok());
        assert_eq!(check(&part, short), Err("hybrid_phase_placement"));
        part["expansion"][0] = json!({"xw":x,"zw":z});
        assert!(check(&part, short).is_ok());
        assert_eq!(check(&part, caps), Err("hybrid_phase_placement"));
    }
}
