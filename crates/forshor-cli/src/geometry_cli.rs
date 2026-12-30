//! The `geometry` request, the shared width range check, and the
//! `geometry_instance` flag.
//!
//! `{"board":"geometry","n":N}` replies the register sizes of an `N`-bit order
//! finding run. Every pricing board refuses an out-of-range `n` before it
//! prices anything, with the code `width_out_of_range`.
use crate::json::{object, strict_u64_value, Object, Result};
use forshor_schema::geometry::{OrderFindingGeometry, MAX_N, MIN_N, PRIMARY_N};
use serde_json::{json, Value};

/// Refusal code for an `n` outside `[MIN_N, MAX_N]`.
pub const WIDTH_OUT_OF_RANGE: &str = "width_out_of_range";

/// Reply for `{"board":"geometry","n":N}` (`n` defaults to the board width).
pub fn evaluate(data: &Object) -> Result<Value> {
    let n = match data.get("n") {
        None => u64::from(PRIMARY_N),
        Some(v) => strict_u64_value(v).map_err(|_| WIDTH_OUT_OF_RANGE)?,
    };
    let g = geometry_for(n)?;
    Ok(json!({
        "n": g.n,
        "data": g.n,
        "work": g.work_w,
        "scratch": g.scratch_w,
        "exponent_bits": g.exponent_bits,
        "rounds": g.x_w,
        "geometry_instance": true,
    }))
}

/// Entry point used by the request dispatcher.
pub fn evaluate_request(data: &Value) -> Result<Value> {
    let msg = object(data, &["board", "n"])?;
    evaluate(msg)
}

fn geometry_for(n: u64) -> Result<OrderFindingGeometry> {
    let n = u32::try_from(n).map_err(|_| WIDTH_OUT_OF_RANGE)?;
    OrderFindingGeometry::for_n(n).map_err(|_| WIDTH_OUT_OF_RANGE)
}

fn in_range(n: u64) -> bool {
    (u64::from(MIN_N)..=u64::from(MAX_N)).contains(&n)
}

/// Every width a request declares: `n` on a geometry request, `widths` /
/// `operand_widths` (at the top level and inside `request`), and each
/// `sizes[].n` of a composition. An entry that is not a non-negative integer
/// that fits `u64` is reported as `None` (it can never be in range).
fn declared_widths(data: &Value) -> Vec<Option<u64>> {
    let mut out = declared_in(data);
    if data["board"] == "geometry" {
        out.extend(data.get("n").map(Value::as_u64));
    }
    // A substitution embeds the composition it rewrites (`before`) and may carry a
    // replacement request with its own sizes or widths.
    if data["board"] == "substitute" {
        for key in ["before", "replacement"] {
            if let Some(inner) = data.get(key) {
                out.extend(declared_in(inner));
            }
        }
    }
    out
}

fn declared_in(data: &Value) -> Vec<Option<u64>> {
    let mut out = Vec::new();
    let mut scan = |obj: &Value| {
        for key in ["widths", "operand_widths"] {
            if let Some(items) = obj.get(key).and_then(Value::as_array) {
                out.extend(items.iter().map(Value::as_u64));
            }
        }
    };
    scan(data);
    if let Some(request) = data.get("request") {
        scan(request);
    }
    if let Some(sizes) = data.get("sizes").and_then(Value::as_array) {
        out.extend(sizes.iter().filter_map(|s| s.get("n")).map(Value::as_u64));
    }
    out
}

/// Refuse a request whose declared width is outside `[MIN_N, MAX_N]` (or is
/// not an integer), before any pricing. Boards that do not carry an operand
/// width are not checked.
pub fn check_range(data: &Value) -> Result<()> {
    if !matches!(
        data["board"].as_str(),
        Some("geometry" | "pp" | "ptp" | "full" | "compose" | "substitute")
    ) {
        return Ok(());
    }
    if declared_widths(data).into_iter().all(|w| w.is_some_and(in_range)) {
        Ok(())
    } else {
        Err(WIDTH_OUT_OF_RANGE)
    }
}

/// True iff a product-board request's operand widths are all one in-range `n`
/// (or absent, which means the board width).
pub fn widths_are_instance(widths: Option<&Value>) -> bool {
    let Some(items) = widths.and_then(Value::as_array) else {
        return widths.is_none();
    };
    let mut it = items.iter().map(Value::as_u64);
    match it.next() {
        None => true,
        Some(Some(n)) => in_range(n) && it.all(|w| w == Some(n)),
        Some(None) => false,
    }
}

/// True iff a composition size `{n, work, rounds}` is exactly `for_n(n)`.
pub fn size_is_instance(input: &Value) -> bool {
    let (Some(n), Some(work), Some(rounds)) = (
        input["n"].as_u64(),
        input["work"].as_u64(),
        input["rounds"].as_u64(),
    ) else {
        return false;
    };
    geometry_for(n).is_ok_and(|g| g.work_w == work && g.x_w == rounds)
}
