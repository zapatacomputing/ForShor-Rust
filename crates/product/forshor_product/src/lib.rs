//! B1 input, B1.5 evidence. No participant code is loaded.
#![forbid(unsafe_code)]

mod extended;
mod fast_check;
mod plan;
mod table;
mod wire;

pub use extended::{b3_max_sites, take_refusal_facts, B3_SITE_ALLOWANCE_DEN};
pub use extended::{build_product_tree, leaf_need_rect, leaf_tariff_rect, tree_valid_for_mode, ProductTree};
pub use extended::rs_t_per_rotation;
pub use fast_check::{
    build_vandermonde_flat, certify_points_by_inv, prune_row_summary_frontier,
    summary_exact_width, verify_flat_add_step, verify_flat_identity, verify_flat_shift_r_step,
};
/// Toffoli of one oneQubit negation (`tariffs::negation`), at any width.
/// From w = 7 the closed form; below, the generated circuit's own count.
pub fn negation_toffoli(w: u64) -> u64 {
    match u32::try_from(w) {
        Ok(w) => tariffs::negation(w, false),
        Err(_) if w % 2 == 0 => 12 * w - 28,
        Err(_) => 10 * w - 18,
    }
}

pub use forshor_schema::{AdderChoice, PricedAdder};
pub use tariffs::{signed_shell, triple_leaf_need};
pub use wire::{AfNodeCfg, InvCert, KickForm, Overflow, OverflowSpec, SlicePolicy};

const _: () = assert!(
    forshor_schema::geometry::limits::MAX_ROOT_WIDTH == tariffs::ARITH_WIDTH_BOUND
        && forshor_schema::geometry::limits::MAX_SHIFT == product_kernel::ARITH_SHIFT_BOUND
);

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::rc::Rc;
use table::{Budget, Table};
use wire::Request;

pub const MAX_RECORD: usize = 16 * 1024 * 1024;

/// Refusal code for an `A^2 * Z` squarer request (`ptp_squarer_a2z: true`).
/// Such a circuit squares one register instead of multiplying three, so it is
/// not a PhaseTripleProduct and is refused on every board.
pub const A2Z_REFUSAL: &str = "a2z_not_phase_triple_product";
const PROFILE: &str = "forshor.product/B1.5@2ed81b01:183ae1ce:2048";
type Outcome<T> = Result<T, Error>;

#[derive(Debug)]
pub enum Error {
    Refused(&'static str),
    Limit(&'static str),
    Unsupported(&'static str),
    Disagreement,
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// `num/den` reduced into 128 bits, rounding delta down when it does not fit
/// (num down, den up: the run is priced against a smaller budget).
pub fn delta_u128(num: &BigUint, den: &BigUint) -> Option<(u128, u128)> {
    if num.is_zero() || num >= den {
        return None;
    }
    let mut n = num.clone();
    let mut d = den.clone();
    let shift = d.bits().saturating_sub(127);
    if shift > 0 {
        n >>= shift as usize;
        d = (d + ((BigUint::one() << shift as usize) - 1u32)) >> shift as usize;
    }
    if n.is_zero() {
        // delta below 2^-127: no kick budget is representable here.
        d = BigUint::one();
    }
    let to = |x: &BigUint| -> Option<u128> {
        let digits = x.to_u64_digits();
        match digits.len() {
            0 => Some(0),
            1 => Some(u128::from(digits[0])),
            2 => Some(u128::from(digits[0]) | (u128::from(digits[1]) << 64)),
            _ => None,
        }
    };
    Some((to(&n)?, to(&d)?))
}

pub fn limited(reason: &str) -> Value {
    json!({"ok":false,"profile":PROFILE,"state":"resource_limit","reason":reason})
}

// Cache only the last successful palette. The entire typed table key, not its
// digest, authorizes reuse. A threshold edit always rebuilds the whole schedule.
#[derive(Default)]
pub struct Session {
    cache: BTreeMap<Vec<u8>, Rc<CheckedTable>>,
    delta: Option<(u128, u128)>,
    /// Set while the PhaseProduct board's own entry checks a request (see
    /// [`Session::check_pp_board`]).
    pp_board: bool,
}

/// Entry hook of the census pricing a board has left for the design pricer.
/// Under the `trap-legacy-fold` feature it panics, so a test run proves that
/// no request of that board still reaches it.
#[cfg(feature = "trap-legacy-fold")]
fn trap_legacy_fold(site: &str) -> ! {
    panic!("LEGACY_FOLD_REACHED(forshor_product): {}", site);
}

#[cfg(not(feature = "trap-legacy-fold"))]
#[inline]
fn trap_legacy_fold(_site: &str) {}

///Why a request is not priced by the design pricer in this release: an option
/// whose design-tree decoder has not landed. `None` for a design it prices: an
/// uncontrolled, unmasked grow design without a forest, a slice
/// policy or a modular-multiplier score.
fn fold_gap(req: &Request) -> Option<&'static str> {
    Some(if req.has_forest() {
        "a product forest has no design tree yet"
    } else if req.slice_policy.is_some() {
        "a slice policy has no design tree yet"
    } else if req.controlled || req.control.is_some() || req.masked {
        "a controlled or masked product has no design tree yet"
    } else if !matches!(req.overflow, wire::OverflowSpec::Uniform(wire::Overflow::Grow)) {
        "only a grow design has a design tree so far"
    } else if req.pp_modmul_score {
        "a product scored as a modular multiplier has no design tree yet"
    } else {
        return None;
    })
}

enum PlanDoc {
    Standard(plan::Plan),
    Extended(extended::ExtendedParts),
}

/// A validated design before pricing: everything of its reply except the
/// priced fields of its bill and the digest taken over them.
pub struct Structure {
    plan: PlanDoc,
    /// Standard designs: the reply without the plan's fields and digest.
    reply: Value,
    normalized: Vec<u8>,
    raw_sha256: String,
}

/// What [`Session::structure`] makes of a request.
pub enum Structured {
    /// A design the design pricer prices.
    Design(Structure),
    /// An option the design pricer does not price yet; the reason.
    OptionGap(&'static str),
    /// The validator's refusal, exactly as [`Session::check`] gives it.
    Reply(Value),
}

impl Structure {
    /// The validated design as a decoder reads it: the reply with the plan's
    /// graph, widths and labels, before pricing.
    pub fn view(&self) -> Value {
        let mut view = match &self.plan {
            PlanDoc::Standard(plan) => {
                let mut v = self.reply.clone();
                if let (Value::Object(doc), Ok(Value::Object(fields))) = (&mut v, serde_json::to_value(plan)) {
                    doc.extend(fields);
                }
                v
            }
            PlanDoc::Extended(parts) => {
                let mut v = parts.reply.clone();
                if let (Value::Object(doc), Value::Object(fields)) = (&mut v, parts.plan_doc.clone()) {
                    doc.extend(fields);
                }
                v
            }
        };
        view["raw_sha256"] = Value::String(self.raw_sha256.clone());
        view["profile"] = Value::String(PROFILE.to_owned());
        view
    }

    /// Completes the reply with the priced fields of the bill (`T`, `T_label`,
    /// `Q`, `base_T`, `toffoli`, `and`, `rotations`, `leaves`) and digests the
    /// finished plan. The same bill gives the same bytes as [`Session::check`].
    pub fn finish(self, priced: serde_json::Map<String, Value>) -> Value {
        let raw_sha256 = self.raw_sha256;
        let result = match self.plan {
            PlanDoc::Standard(mut plan) => {
                if let Value::Object(bill) = &mut plan.resources {
                    bill.extend(priced);
                }
                standard_reply(self.reply, &self.normalized, plan)
            }
            PlanDoc::Extended(mut parts) => {
                if let Value::Object(bill) = &mut parts.plan_doc["resources"] {
                    bill.extend(priced);
                }
                extended::finish_parts(parts)
            }
        };
        let mut reply = match result {
            Ok(reply) => reply,
            Err(e) => refusal_reply(e),
        };
        reply["raw_sha256"] = Value::String(raw_sha256);
        reply["profile"] = Value::String(PROFILE.to_owned());
        reply
    }
}

/// The digest of a plan and the standard reply around it.
fn standard_reply(mut reply: Value, normalized: &[u8], plan: plan::Plan) -> Outcome<Value> {
    let mut hasher = Sha256::new();
    hasher.update(PROFILE.as_bytes());
    hasher.update([0]);
    hasher.update(normalized);
    hasher.update([0]);
    serde_json::to_writer(&mut hasher, &plan).map_err(|_| Error::Limit("plan_encoding"))?;
    reply["plan_sha256"] = Value::String(format!("{:x}", hasher.finalize()));
    let projection = serde_json::to_value(&plan).map_err(|_| Error::Limit("plan_encoding"))?;
    if let (Value::Object(doc), Value::Object(fields)) = (&mut reply, projection) {
        doc.extend(fields);
    } else {
        return Err(Error::Disagreement);
    }
    Ok(reply)
}

fn stamp(mut reply: Value, raw_sha256: String) -> Value {
    reply["raw_sha256"] = Value::String(raw_sha256);
    reply["profile"] = Value::String(PROFILE.to_owned());
    reply
}

fn refusal_reply(e: Error) -> Value {
    match e {
        Error::Refused(reason) => json!({"ok":false,"state":"refused","reason":reason}),
        Error::Unsupported(reason) => json!({"ok":false,"state":"unsupported","reason":reason}),
        Error::Limit(reason) => limited(reason),
        Error::Disagreement => json!({"ok":false,"state":"execution_error","reason":"independent_replay"}),
    }
}

/// How far `evaluate` takes a request.
enum Evaluated {
    Reply(Value),
    Gap(&'static str),
    Design(PlanDoc, Value, Vec<u8>),
}

struct CheckedTable {
    table: Rc<Table>,
    work: Budget,
    evidence: Option<guard::Certificate>,
}

fn signed_points(band: &wire::Band) -> Outcome<Vec<(bool, bool, Vec<u8>)>> {
    use num_bigint::{BigUint, Sign};
    band.points
        .iter()
        .map(|(frac, raw)| {
            let n = raw.point().ok_or(Error::Refused("point_size"))?;
            let (negative, bytes) = guard::point(raw.bytes()).ok_or(Error::Disagreement)?;
            if negative != (n.sign() == Sign::Minus)
                || BigUint::from_bytes_le(&bytes) != *n.magnitude()
            {
                return Err(Error::Disagreement);
            }
            Ok((*frac, negative, bytes))
        })
        .collect()
}

/// Dispatch key of a band: its threshold when a call can reach it, otherwise a
/// distinct rank above the run's root width (`rank_from_end` counts from the
/// last band). Keyed by the root, so bands above 2048 stay distinguishable at
/// wider roots.
pub(crate) fn band_key(threshold: u64, root: u64, rank_from_end: u64) -> u64 {
    if threshold <= root {
        threshold
    } else {
        root + rank_from_end
    }
}

/// The run's root width: the widest root operand, `PRIMARY_N` when unspecified.
pub(crate) fn root_width(req: &Request) -> Outcome<u64> {
    match &req.widths {
        None => Ok(u64::from(forshor_schema::geometry::PRIMARY_N)),
        Some(ws) => {
            let root = ws.iter().copied().max().map_or(0, u64::from);
            if root > forshor_schema::geometry::MAX_ROOT_WIDTH {
                return Err(Error::Refused("widths"));
            }
            Ok(root)
        }
    }
}

fn thresholds(req: &Request) -> Outcome<Vec<u64>> {
    let root = root_width(req)?;
    let mut previous = None;
    let mut keys = Vec::with_capacity(req.bands.len());
    for (i, band) in req.bands.iter().enumerate() {
        let raw = band
            .threshold
            .threshold()
            .ok_or(Error::Refused("threshold"))?;
        // JSON integer spelling is canonical for nonnegative values. Compare
        // length first, so even unbounded Nat thresholds can be ordered exactly.
        let key = (raw.len(), raw);
        if previous.is_some_and(|p| p <= key) {
            return Err(Error::Refused("order"));
        }
        previous = Some(key);
        // No call exceeds the root width. Keep distinct ranks above it.
        let n = guard::threshold(raw.as_bytes(), root).ok_or(Error::Refused("threshold"))?;
        keys.push(band_key(n, root, (req.bands.len() - i) as u64));
    }
    if !dispatch::descending(&keys) {
        return Err(Error::Refused("order"));
    }
    Ok(keys)
}

/// Check every `inv_cert` on a list of bands with the same predicate the
/// standalone `pp` / `ptp` boards use. Returns one flag per band (`true` when the
/// band carried a certificate that passed). A wrong certificate is refused with
/// `inv_cert`; a band that does not parse is refused with `schema`.
pub fn check_band_inv_certs(bands: &Value) -> Result<Vec<bool>, &'static str> {
    let items = bands.as_array().ok_or("schema")?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let band: wire::Band = serde_json::from_value(item.clone()).map_err(|_| "schema")?;
        let Some(cert) = &band.inv_cert else {
            out.push(false);
            continue;
        };
        let mut raw_points = Vec::with_capacity(band.points.len());
        for (reciprocal, raw) in &band.points {
            raw_points.push((*reciprocal, raw.point().ok_or("point_size")?));
        }
        let check_res = if band.ky.is_some() {
            let (kx, ky, kz) = band.resolve_radices(true)?;
            if forshor_schema::band_is_asymmetric(true, kx, ky, kz) {
                table::check_inv_cert_rect(cert, &raw_points, kx, ky, kz, true)
            } else {
                table::check_inv_cert(cert, &raw_points)
            }
        } else if band.kx.is_some() || band.kz.is_some() {
            let (kx, ky, kz) = band.resolve_radices(false)?;
            if forshor_schema::band_is_asymmetric(false, kx, ky, kz) {
                table::check_inv_cert_rect(cert, &raw_points, kx, ky, kz, false)
            } else {
                table::check_inv_cert(cert, &raw_points)
            }
        } else {
            table::check_inv_cert(cert, &raw_points)
        };
        match check_res {
            Ok(()) => out.push(true),
            Err(Error::Refused(reason)) => return Err(reason),
            Err(_) => return Err("inv_cert"),
        }
    }
    Ok(out)
}

/// Return the operation stream for side `side` of `band` (generating the
/// canonical NAF side program when `band` is asymmetric and side `side` uses
/// a radix without an explicit `ops` stream).
pub fn band_side_ops(band_val: &Value, triple: bool, side: usize) -> Result<Vec<Vec<u32>>, &'static str> {
    let band: wire::Band = serde_json::from_value(band_val.clone()).map_err(|_| "schema")?;
    let mut budget = Budget::default();
    let checked = table::validate(&band, triple, false, false, String::new(), &mut budget)
        .map_err(|e| match e {
            Error::Refused(r) => r,
            _ => "table",
        })?;
    Ok(checked.side_ops(side, triple).to_vec())
}

/// Collapse any non-shrinking node (`common_width >= width`) in `request["tree"]`
/// (or forest equivalents) into a leaf (`0`) at the request's canonical operand widths.
/// Leaves invalid or non-product objects untouched so downstream validators emit their
/// expected refusal codes.
pub fn normalize_tree_in_value(request: &mut Value) {
    let Some(obj) = request.as_object() else {
        return;
    };
    if !obj.contains_key("tree") && !obj.contains_key("forest") && !obj.contains_key("trees") {
        return;
    }
    let mut probe = request.clone();
    if let Some(p) = probe.as_object_mut() {
        for key in [
            "leaf_method",
            "max_error",
            "max_leaf_bits",
            "rest",
            "form",
            "schema",
            "r_cap",
            "measured_uncompute",
            "catalyst_bits",
            "mixed_rounding",
            "fresh_rng",
            "rng_stream_id",
        ] {
            p.remove(key);
        }
    }
    let Ok(probe_bytes) = serde_json::to_vec(&probe) else {
        return;
    };
    let Ok(mut req) = serde_json::from_slice::<Request>(&probe_bytes) else {
        return;
    };
    if req.ptp_squarer_a2z {
        return;
    }
    let triple = req.triple();
    for band in &mut req.bands {
        if band.canonicalize(triple).is_err() {
            return;
        }
    }
    let needs_shave_rows = req.shave() || req.has_mixed_overflow();
    let mut tables = Vec::with_capacity(req.bands.len());
    let mut total = Budget::default();
    for band in &req.bands {
        let mut budget = Budget::default();
        let Ok(checked) = table::validate(
            band,
            req.triple(),
            needs_shave_rows,
            req.has_any_tree(),
            String::new(),
            &mut budget,
        ) else {
            return;
        };
        if total.include(&budget).is_err() {
            return;
        }
        tables.push(Rc::new(checked));
    }
    if extended::normalize_request_trees(&mut req, &tables).is_err() {
        return;
    }
    let Some(out) = request.as_object_mut() else {
        return;
    };
    if let Some(tree) = &req.tree {
        if let Ok(v) = serde_json::to_value(tree) {
            out.insert("tree".into(), v);
        }
    }
    if let Some(forest) = &req.forest {
        if let Ok(v) = serde_json::to_value(forest) {
            out.insert("forest".into(), v);
        }
    }
    if let Some(trees) = &req.trees {
        if let Ok(v) = serde_json::to_value(trees) {
            out.insert("trees".into(), v);
        }
    }
}

/// A census count, written either as a JSON number or as a decimal string.
fn census_count(value: &Value) -> Option<BigUint> {
    match value {
        Value::Number(n) => n.as_u64().map(BigUint::from),
        Value::String(s) => s.parse().ok(),
        _ => None,
    }
}

fn gcd_big(mut a: BigUint, mut b: BigUint) -> BigUint {
    while !b.is_zero() {
        let r = a % &b;
        a = b;
        b = r;
    }
    a
}

fn reduce_rat_str(num: BigUint, den: BigUint) -> String {
    if den.is_zero() {
        return format!("{num}/1");
    }
    let g = gcd_big(num.clone(), den.clone());
    if g.is_zero() {
        format!("{num}/{den}")
    } else {
        format!("{}/{}", &num / &g, &den / &g)
    }
}

/// Attaches the exact T of the census as the reduced rational `"p/q"`, beside
/// the f64 `T` fit it rounds (which is left untouched).
fn attach_t_exact_at(reply: &mut Value, delta_num: &BigUint, delta_den: &BigUint) {
    if reply.get("ok") != Some(&Value::Bool(true)) {
        return;
    }
    let resources = &reply["resources"];
    if let Some(kick) = resources.get("kick") {
        let Some(base) = census_count(&resources["base"]) else {
            return;
        };
        if kick.get("form").and_then(Value::as_str) == Some("b3") {
            let Some(sites) = census_count(&kick["sites"]) else {
                return;
            };
            if let Some(per) = kick.get("per_site_expected_T_exact").and_then(Value::as_str) {
                if let Some((n_str, d_str)) = per.split_once('/') {
                    if let (Ok(tn), Ok(td)) = (n_str.parse::<BigUint>(), d_str.parse::<BigUint>()) {
                        let tot_num = base * &td + sites * tn;
                        reply["t_exact"] = Value::String(reduce_rat_str(tot_num, td));
                        return;
                    }
                }
            }
        }
        if let Some(phase_t) = census_count(&kick["phase_T"]) {
            let tot = base + phase_t;
            reply["t_exact"] = Value::String(format!("{tot}/1"));
            return;
        }
    }
    let base_opt = census_count(&resources["base_T"]).or_else(|| census_count(&resources["base"]));
    let rot_opt = census_count(&resources["rotations"])
        .or_else(|| census_count(&resources["counts"]["rotation"]));
    let (Some(base), Some(rotations)) = (base_opt, rot_opt) else {
        return;
    };
    if rotations.is_zero() || delta_num.is_zero() || delta_den.is_zero() {
        reply["t_exact"] = Value::String(format!("{base}/1"));
        return;
    }
    let inv_eps_num = BigUint::from(2u8) * &rotations * delta_den;
    let inv_eps = (&inv_eps_num + delta_num - 1u8) / delta_num;
    let (eff_num, eff_den) = extended::rs_t_per_rotation(&inv_eps);
    let tot_num = base * &eff_den + rotations * &eff_num;
    reply["t_exact"] = Value::String(reduce_rat_str(tot_num, eff_den));
}

impl Session {
    /// `check` at an explicit failure budget `delta = num/den`: kick forms
    /// size their catalyst and B3 site count against it. A fraction wider
    /// than 128 bits is rounded down to one that fits (a smaller delta, so
    /// a wider catalyst: never a cheaper circuit).
    pub fn check_at(&mut self, input: &[u8], num: &BigUint, den: &BigUint) -> Value {
        self.delta = delta_u128(num, den);
        let mut reply = self.check(input);
        self.delta = None;
        attach_t_exact_at(&mut reply, num, den);
        reply
    }

    /// `check` for the PhaseProduct board's own entry, at `delta` when given.
    /// The board prices its designs with the design pricer; this census path
    /// remains for the options that pricer does not cover yet, and it is
    /// trapped (`trap-legacy-fold`) for every design it does cover.
    pub fn check_pp_board(&mut self, input: &[u8], delta: Option<(&BigUint, &BigUint)>) -> Value {
        self.pp_board = true;
        let reply = match delta {
            None => self.check(input),
            Some((num, den)) => self.check_at(input, num, den),
        };
        self.pp_board = false;
        reply
    }

    /// Validates a request up to its bill: a design the design pricer prices
    /// comes back unpriced ([`Structure::finish`] completes it); an option it
    /// does not price yet, or a refusal, says so.
    pub fn structure(&mut self, input: &[u8]) -> Structured {
        if input.len() > MAX_RECORD {
            return Structured::Reply(limited("record_bytes"));
        }
        let raw_sha256 = digest(input);
        match self.evaluate(input, false) {
            Ok(Evaluated::Design(plan, reply, normalized)) => {
                Structured::Design(Structure { plan, reply, normalized, raw_sha256 })
            }
            Ok(Evaluated::Gap(reason)) => Structured::OptionGap(reason),
            Ok(Evaluated::Reply(_)) | Err(Error::Disagreement) => {
                Structured::Reply(stamp(refusal_reply(Error::Disagreement), raw_sha256))
            }
            Err(e) => Structured::Reply(stamp(refusal_reply(e), raw_sha256)),
        }
    }

    pub fn check(&mut self, input: &[u8]) -> Value {
        if input.len() > MAX_RECORD {
            return limited("record_bytes");
        }
        let reply = match self.evaluate(input, true) {
            Ok(Evaluated::Reply(result)) => result,
            Ok(_) => refusal_reply(Error::Disagreement),
            Err(e) => refusal_reply(e),
        };
        stamp(reply, digest(input))
    }

    fn evaluate(&mut self, input: &[u8], census: bool) -> Outcome<Evaluated> {
        if input.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'{') {
            return Err(Error::Refused("json_object"));
        }
        let mut req: Request = serde_json::from_slice(input).map_err(|_| Error::Refused("schema"))?;
        if req.ptp_squarer_a2z {
            return Err(Error::Refused(A2Z_REFUSAL));
        }
        let triple = req.triple();
        let mut radices_tuples = Vec::with_capacity(req.bands.len());
        for band in &mut req.bands {
            let r = band.canonicalize(triple).map_err(Error::Refused)?;
            radices_tuples.push(r);
        }
        if !census {
            if let Some(reason) = fold_gap(&req) {
                return Ok(Evaluated::Gap(reason));
            }
        }
        let standard = req.is_standard_b15();
        if standard {
            match guard::compatible(
                req.exact_widths,
                req.triple(),
                req.single_tree().is_some(),
                req.scratch_negation,
                req.sliced_add,
                req.shave(),
            ) {
                0 => (),
                1 => return Err(Error::Unsupported("scan_profile")),
                2 => return Err(Error::Refused("ptp_tree")),
                _ => return Err(Error::Refused("shave_options")),
            }
        }
        let thresholds = thresholds(&req)?;
        if standard {
            let radices: Vec<u8> = req.bands.iter().map(|b| b.k.unwrap_or(2)).collect();
            if let Some(tree) = req.single_tree() {
                if tree.len() > 1_000_000 {
                    return Err(Error::Limit("tree_tokens"));
                }
                if !dispatch::tree_valid(&radices, tree) {
                    return Err(Error::Refused("tree"));
                }
            }
        } else if let Some(tree) = req.single_tree() {
            if tree.len() > 1_000_000 {
                return Err(Error::Limit("tree_tokens"));
            }
            if !extended::tree_valid_for_radices(&radices_tuples, tree, req.triple()) {
                return Err(Error::Refused("tree"));
            }
        }
        let needs_shave_rows = req.shave() || req.has_mixed_overflow();
        let mut next_cache: BTreeMap<Vec<u8>, Rc<CheckedTable>> = BTreeMap::new();
        let mut tables = Vec::new();
        let mut keys = Vec::new();
        let mut total = Budget::default();
        let mut built = 0;
        for band in &req.bands {
            let mut key = if band.is_asymmetric(triple) {
                serde_json::to_vec(&(
                    req.mode,
                    needs_shave_rows,
                    band.k,
                    band.kx,
                    band.ky,
                    band.kz,
                    &band.points,
                    &band.ops,
                ))
            } else {
                serde_json::to_vec(&(
                    req.mode,
                    needs_shave_rows,
                    band.k.unwrap_or(2),
                    &band.points,
                    &band.ops,
                ))
            }
            .map_err(|_| Error::Limit("table_encoding"))?;
            // The ordinary PP mirror additionally validates a canonical NAF
            // program. Tree calls use the submitted rows, even for shave.
            if needs_shave_rows && req.has_any_tree() {
                key.extend_from_slice(b"\0explicit-tree");
            }
            if let Some(cert) = &band.inv_cert {
                key.extend_from_slice(b"\0inv-cert");
                let cert_bytes =
                    serde_json::to_vec(cert).map_err(|_| Error::Limit("table_encoding"))?;
                key.extend_from_slice(&cert_bytes);
            }
            let entry = match next_cache.get(&key).or_else(|| self.cache.get(&key)) {
                Some(prior) => prior.clone(),
                None => {
                    built += 1;
                    let mut budget = Budget::default();
                    let checked = table::validate(
                        band,
                        req.triple(),
                        needs_shave_rows,
                        req.has_any_tree(),
                        digest(&key),
                        &mut budget,
                    )?;
                    let evidence = if checked.asymmetric {
                        None
                    } else {
                        Some(
                            guard::Certificate::new(
                                checked.k,
                                req.triple(),
                                signed_points(band)?,
                                band.ops.clone(),
                                key.clone(),
                            )
                            .ok_or(Error::Disagreement)?,
                        )
                    };
                    Rc::new(CheckedTable {
                        table: Rc::new(checked),
                        work: budget,
                        evidence,
                    })
                }
            };
            total.include(&entry.work)?;
            tables.push(entry.table.clone());
            keys.push(key.clone());
            next_cache.insert(key, entry);
        }
        extended::normalize_request_trees(&mut req, &tables)?;
        if census && self.pp_board && fold_gap(&req).is_none() {
            trap_legacy_fold("forshor_product::Session::evaluate census branch of a design the design pricer prices");
        }
        if !standard {
            let parts = extended::evaluate_parts(&req, &tables, &thresholds, built, &total, self.delta, census)?;
            if census {
                let reply = extended::finish_parts(parts)?;
                self.cache = next_cache;
                return Ok(Evaluated::Reply(reply));
            }
            self.cache = next_cache;
            let normalized = parts.normalized.clone();
            return Ok(Evaluated::Design(PlanDoc::Extended(parts), Value::Null, normalized));
        }
        // Do not trust a hit or a claimed digest. The same final verifier sees
        // every band, including unreachable and repeated definitions.
        let evidence = req
            .bands
            .iter()
            .zip(keys)
            .map(|(band, key)| {
                let entry = next_cache.get(&key).ok_or(Error::Disagreement)?;
                if Some(entry.table.k) != band.k {
                    return Err(Error::Disagreement);
                }
                Ok(guard::InputBand {
                    proof: entry.evidence.as_ref().ok_or(Error::Disagreement)?,
                    key,
                    points: signed_points(band)?,
                    ops: &band.ops,
                })
            })
            .collect::<Outcome<Vec<_>>>()?;
        let root = root_width(&req)? as u32;
        let plan = plan::plan_for(&req, &tables, &thresholds, &evidence, root, census)?;
        let normalized = serde_json::to_vec(&req).map_err(|_| Error::Limit("request_encoding"))?;
        let table_ids: Vec<_> = tables.iter().map(|t| &t.tag).collect();
        let general: Vec<_> = tables.iter().map(|t| t.general).collect();
        let certificates: Vec<_> = tables.iter().map(|t| t.certified).collect();
        let reply = json!({
            "ok":true, "state":"structural", "mode":req.mode, "overflow":req.overflow,
            "route_scope":if req.shave() && req.single_tree().is_some() { "internal_tree_shave_only" } else { "product_structure" },
            "tree":req.single_tree().is_some(), "scratch_negation":req.scratch_negation, "sliced_add":req.sliced_add,
            "width":root, "tables":table_ids, "general_points":general,
            "column_proofs":certificates,
            "table_evidence":if certificates.iter().all(|v| *v) { "verified_matrix_and_columns" } else { "verified_matrix" },
            "matrix_proofs":tables.len(),
            "design_sha256":digest(&normalized),
            "metrics":{"tables_built":built,"tables_reused":tables.len()-built,
                       "word_cells":total.small,"bigint_cells":total.wide}
        });
        if census {
            let reply = standard_reply(reply, &normalized, plan)?;
            self.cache = next_cache;
            return Ok(Evaluated::Reply(reply));
        }
        self.cache = next_cache;
        Ok(Evaluated::Design(PlanDoc::Standard(plan), reply, normalized))
    }
}

/// Whether a request's single tree spells the band walk itself: `[1]` (the root
/// delegates to the bands), or a root node on the band the band walk selects at
/// the root width with every child delegating to the bands. A shave walk prices
/// both spellings as the walk without a tree (each shave child takes its limb
/// widths, whatever its route); a growing explicit node hands its children their
/// points' exact widths, which is a different circuit.
pub fn tree_spells_band_walk(input: &[u8]) -> bool {
    let Ok(req) = serde_json::from_slice::<Request>(input) else {
        return false;
    };
    let Some(tree) = req.single_tree() else {
        return false;
    };
    if tree == [1] {
        return true;
    }
    let (Ok(keys), Ok(widths)) = (thresholds(&req), extended::resolve_widths(&req)) else {
        return false;
    };
    let width = widths.iter().copied().max().unwrap_or(0);
    let Some(band) = dispatch::select(&keys, u64::from(width)) else {
        return false;
    };
    let Ok(expected) = req.bands[band].expected_points(req.triple()) else {
        return false;
    };
    let arity = expected as u32;
    tree.len() == 3 + arity as usize
        && tree[..3] == [2, band as u32, arity]
        && tree[3..].iter().all(|&t| t == 1)
}

// A receipt never authorizes a cache hit. Replay takes a separately supplied
// original request; no byte of the candidate is used to decide or re-price it.
pub fn replay_bytes(input: &[u8], candidate: Option<&[u8]>) -> std::io::Result<Vec<u8>> {
    use std::io::{Error as IoError, ErrorKind};
    let output = Session::default().check(input);
    if matches!(
        output["state"].as_str(),
        Some("execution_error" | "resource_limit")
    ) {
        return Err(IoError::new(
            ErrorKind::InvalidData,
            "execution or resource failure",
        ));
    }
    let encoded = serde_json::to_vec(&output)?;
    match candidate {
        None => guard::seal(input, &encoded)
            .ok_or_else(|| IoError::new(ErrorKind::InvalidInput, "invalid receipt framing")),
        Some(bytes) if guard::matches(input, &encoded, bytes) => Ok(b"MATCH\n".to_vec()),
        Some(_) => Err(IoError::new(ErrorKind::InvalidData, "receipt mismatch")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn delta_fraction_rounds_down_into_128_bits() {
        let d = |n: u128, den: u128| delta_u128(&BigUint::from(n), &BigUint::from(den));
        assert_eq!(d(1, 100), Some((1, 100)));
        assert_eq!(d(3, 10_000), Some((3, 10_000)));
        assert_eq!(d(0, 1), None);
        assert_eq!(d(2, 1), None);
        // 10^-60 does not fit: the stored fraction is never above it.
        let den = BigUint::from(10u8).pow(60);
        let (n, dd) = delta_u128(&BigUint::from(7u8), &den).unwrap();
        assert!(BigUint::from(n) * &den <= BigUint::from(7u8) * BigUint::from(dd));
        assert!(dd < (1u128 << 127) + 1);
    }

    #[test]
    fn b3_site_bound_is_strictly_below_delta_over_the_site_allowance() {
        let m = |n: u32, d: u32| b3_max_sites(&BigUint::from(n), &BigUint::from(d));
        assert_eq!(m(1, 100), BigUint::from(2_249_999_999u64));
        assert_eq!(m(1, 1_000_000), BigUint::from(224_999u64));
        assert_eq!(m(3, 10_000), BigUint::from(67_499_999u64));
    }

    fn keys_for(thresholds: &[u64], root: u64) -> Vec<u64> {
        let len = thresholds.len();
        thresholds
            .iter()
            .enumerate()
            .map(|(i, &t)| band_key(t, root, (len - i) as u64))
            .collect()
    }

    #[test]
    fn band_keys_unchanged_at_2048() {
        assert_eq!(keys_for(&[5000, 3000, 1024], 2048), vec![2048 + 3, 2048 + 2, 1024]);
    }

    #[test]
    fn band_keys_follow_the_root_width() {
        // Thresholds up to the root keep their value; only those above it are ranked.
        assert_eq!(keys_for(&[5000, 3000], 4096), vec![4096 + 2, 3000]);
        assert_eq!(keys_for(&[5000, 3000], 8192), vec![5000, 3000]);
    }

    /// The band the root call dispatches to, read from the reply's call graph.
    fn root_band(thresholds: &[u64], root: u64) -> Value {
        let bands: Vec<Value> = thresholds
            .iter()
            .map(|&t| {
                let mut b = pp_k2_band();
                b["threshold"] = json!(t);
                b
            })
            .collect();
        let req = json!({
            "mode": "PhaseProduct",
            "bands": bands,
            "exact_widths": true,
            "widths": [root, root]
        });
        let r = Session::default().check(&serde_json::to_vec(&req).unwrap());
        assert_eq!(r["ok"], true, "refused: {r}");
        r["graph"][0]["band"].clone()
    }

    #[test]
    fn band_select_above_2048_matches_lean() {
        // Lean `chooseIdxFrom` over thresholds [5000, 3000]: 4096 -> index 1, 8192 -> index 0.
        assert_eq!(root_band(&[5000, 3000], 4096), json!(1));
        assert_eq!(root_band(&[5000, 3000], 8192), json!(0));
    }

    fn pp_k2_band() -> Value {
        json!({
            "threshold": 14,
            "k": 2,
            "points": [[false, 0], [false, -1], [false, 1]],
            "ops": [
                [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                [3, 0, 1, 1, 0]
            ]
        })
    }

    fn ptp_k2_band() -> Value {
        json!({
            "threshold": 14,
            "k": 2,
            "points": [[false, 0], [true, 0], [false, 1], [false, -1]],
            "ops": [
                [4, 0], [4, 1],
                [3, 0, 1, 0, 0], [4, 0],
                [3, 0, 1, 1, 0], [3, 0, 1, 1, 0], [4, 0],
                [3, 0, 1, 0, 0]
            ]
        })
    }

    #[test]
    fn ptp_shave_custom_slice_policy_and_parity() {
        let mut s = Session::default();
        let base_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "overflow": "shave",
            "exact_widths": true
        });
        let base = s.check(&serde_json::to_vec(&base_req).unwrap());
        assert_eq!(base["ok"], true, "base ptp shave failed: {base}");

        // Custom slice policy via `phase_product` alias (PP k=2 band).
        let custom_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "overflow": "shave",
            "exact_widths": true,
            "phase_product": {
                "name": "CustomK2",
                "mode": "PhaseProduct",
                "bands": [pp_k2_band()]
            }
        });
        let custom = s.check(&serde_json::to_vec(&custom_req).unwrap());
        assert_eq!(custom["ok"], true, "custom slice failed: {custom}");
        assert_eq!(custom["resources"]["slices"]["policy"], "CustomK2");
        assert_eq!(custom["resources"]["Q"], 6145);
        assert_ne!(custom["resources"]["base"], base["resources"]["base"]);

        // Custom slice policy with explicit PP tree via `child` alias.
        let tree_slice_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "overflow": "shave",
            "exact_widths": true,
            "child": {
                "bands": [pp_k2_band()],
                "tree": [2, 0, 3, 0, 1, 1]
            }
        });
        let ts = s.check(&serde_json::to_vec(&tree_slice_req).unwrap());
        assert_eq!(ts["ok"], true, "tree slice failed: {ts}");
        assert_eq!(ts["resources"]["slices"]["slice_tree"], true);
    }

    #[test]
    fn ptp_controlled_and_unequal_widths() {
        let mut s = Session::default();
        // Unequal-width grow PTP.
        let rect_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "widths": [2048, 1024, 512]
        });
        let r = s.check(&serde_json::to_vec(&rect_req).unwrap());
        assert_eq!(r["ok"], true, "unequal grow ptp failed: {r}");
        assert_eq!(r["resources"]["widths"], json!([2048, 1024, 512]));
        assert!(r["resources"]["T"].as_f64().is_some_and(|t| t.is_finite() && t > 0.0));
        assert!(r["resources"]["Q"].as_u64().unwrap() < 100_000);

        // Controlled grow PTP.
        let ctrl_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "controlled": true,
            "operand_widths": [512, 256, 128]
        });
        let rc = s.check(&serde_json::to_vec(&ctrl_req).unwrap());
        assert_eq!(rc["ok"], true, "controlled ptp failed: {rc}");
        assert_eq!(rc["resources"]["controlled"], true);
        assert_eq!(rc["resources"]["control_wires"], 1);

        // Masked shave unequal-width PTP.
        let mask_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "overflow": "shave",
            "masked": true,
            "widths": [256, 128, 64]
        });
        let rm = s.check(&serde_json::to_vec(&mask_req).unwrap());
        assert_eq!(rm["ok"], true, "masked shave ptp failed: {rm}");
        assert_eq!(rm["resources"]["masked"], true);

        // Zero width refused.
        let bad_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "widths": [2048, 0, 512]
        });
        let bad = s.check(&serde_json::to_vec(&bad_req).unwrap());
        assert_eq!(bad["ok"], false);
        assert_eq!(bad["reason"], "widths");
    }

    #[test]
    fn ptp_recursion_tree_lowering_checks_and_census() {
        let mut s = Session::default();
        // Band-only PTP baseline.
        let bands_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()]
        });
        let base = s.check(&serde_json::to_vec(&bands_req).unwrap());
        assert_eq!(base["ok"], true);

        // Tree [1] delegates to bands -> exact parity with band-only PTP!
        let del_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "tree": [1]
        });
        let del = s.check(&serde_json::to_vec(&del_req).unwrap());
        assert_eq!(del["ok"], true, "ptp tree [1] failed: {del}");
        assert_eq!(del["calls"], base["calls"]);
        assert_eq!(del["resources"]["base_T"], base["resources"]["base_T"]);
        assert_eq!(del["resources"]["rotations"], base["resources"]["rotations"]);

        // Explicit 4-child PTP split tree (3*2 - 2 = 4 checkpoints) in grow and shave!
        let split_req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "tree": [2, 0, 4, 0, 1, 1, 1]
        });
        let sp = s.check(&serde_json::to_vec(&split_req).unwrap());
        assert_eq!(sp["ok"], true, "ptp split tree failed: {sp}");
        assert_eq!(sp["tree"], true);

        let parsed = build_product_tree(&[2], &[2, 0, 4, 0, 1, 1, 1], true).expect("parse PtpTree");
        assert!(matches!(parsed, ProductTree::Node { band: 0, .. }));

        let shave_split = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "overflow": "shave",
            "tree": [2, 0, 4, 0, 1, 1, 1]
        });
        let ss = s.check(&serde_json::to_vec(&shave_split).unwrap());
        assert_eq!(ss["ok"], true, "ptp shave tree failed: {ss}");

        // Wrong arity (3 instead of 4 for PTP k=2) MUST be refused!
        let bad_arity = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "tree": [2, 0, 3, 0, 1, 1]
        });
        let ba = s.check(&serde_json::to_vec(&bad_arity).unwrap());
        assert_eq!(ba["ok"], false);
        assert_eq!(ba["reason"], "tree");
    }

    #[test]
    fn forest_and_per_node_overflow() {
        let mut s = Session::default();
        // Forest via `request.forest`.
        let forest_req = json!({
            "mode": "PhaseProduct",
            "bands": [pp_k2_band()],
            "forest": [[2, 0, 3, 0, 1, 1], [1]]
        });
        let fr = s.check(&serde_json::to_vec(&forest_req).unwrap());
        assert_eq!(fr["ok"], true, "forest failed: {fr}");
        assert_eq!(fr["resources"]["member_count"], 2);
        assert_eq!(fr["forest"].as_array().unwrap().len(), 2);

        // Named forest via `request.trees`.
        let named_req = json!({
            "mode": "PhaseProduct",
            "bands": [pp_k2_band()],
            "trees": {"step2": [2, 0, 3, 0, 1, 1], "step4": [1]}
        });
        let nr = s.check(&serde_json::to_vec(&named_req).unwrap());
        assert_eq!(nr["ok"], true, "named trees failed: {nr}");
        assert_eq!(nr["resources"]["member_count"], 2);

        // Mixed per-node/per-depth overflow `["grow", "shave"]`.
        let mixed_req = json!({
            "mode": "PhaseProduct",
            "bands": [pp_k2_band()],
            "tree": [2, 0, 3, 0, 1, 1],
            "overflow": ["grow", "shave"]
        });
        let mr = s.check(&serde_json::to_vec(&mixed_req).unwrap());
        assert_eq!(mr["ok"], true, "mixed overflow failed: {mr}");
        assert_eq!(mr["resources"]["basis"], "mixed_overflow_product");
        assert!(mr["resources"]["grow_nodes"].as_u64().unwrap() >= 1);
        assert!(mr["resources"]["shave_nodes"].as_u64().unwrap() >= 1);
    }

    #[test]
    fn product_stage_shave_node_options() {
        let mut s = Session::default();
        let base_req = json!({
            "mode": "PhaseProduct",
            "bands": [pp_k2_band()],
            "overflow": "shave"
        });
        let base = s.check(&serde_json::to_vec(&base_req).unwrap());
        assert_eq!(base["ok"], true);

        for (field, val) in [
            ("tap_merge", json!(true)),
            ("u4_merge", json!(true)),
            ("cnot_taps", json!(true)),
            ("external_borrow", json!(true)),
            ("kick_form", json!(true)),
            ("kick_form", json!("b2r")),
            ("kick_form", json!("b3")),
        ] {
            let mut req = base_req.clone();
            req[field] = val.clone();
            let res = s.check(&serde_json::to_vec(&req).unwrap());
            assert_eq!(res["ok"], true, "option {field}={val} failed: {res}");
        }
    }

    #[test]
    fn regression_b2r_matches_reference_ground_truth() {
        let mut s = Session::default();
        // PP_K2 at threshold = 512 and threshold = 2049 with mstar = 14 matches reference ground truth.
        for (threshold, exp_w, exp_g, exp_q, min_t) in [
            (512u64, 32u64, 4u64, 4158u64, 140_000_000.0f64),
            (2049u64, 33u64, 4u64, 4160u64, 250_000_000.0f64),
        ] {
            let mut band = pp_k2_band();
            band["threshold"] = json!(threshold);
            let req = json!({
                "mode": "PhaseProduct",
                "bands": [band],
                "overflow": "shave",
                "kick_form": {"form": "b2r", "mstar": 14}
            });
            let res = s.check(&serde_json::to_vec(&req).unwrap());
            assert_eq!(res["ok"], true, "b2r th={threshold} failed: {res}");
            assert_eq!(res["resources"]["kick"]["W"], exp_w, "th={threshold}: {res}");
            assert_eq!(res["resources"]["kick"]["g"], exp_g, "th={threshold}: {res}");
            assert_eq!(res["resources"]["Q"], exp_q, "th={threshold}: {res}");
            let t = res["resources"]["T"].as_f64().unwrap();
            assert!(t >= min_t, "th={threshold} undercount: T={t} < {min_t}");
        }
    }

    #[test]
    fn ptp_kick_forms_hold_the_slices_transient() {
        // The PTP walk's slices are controlled products in the `and` form: one
        // fresh transient beside the catalyst and its carries, under every kick
        // form; an uncontrolled PP walk has no controlled block and none.
        let mut s = Session::default();
        for form in ["b2u", "b2r", "b3"] {
            let res = s.check(&serde_json::to_vec(&json!({
                "mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "overflow": "shave",
                "widths": [64, 64, 64], "kick_form": form
            })).unwrap());
            assert_eq!(res["ok"], true, "{form}: {res}");
            let k = &res["resources"]["kick"];
            assert_eq!(k["transient"], 1, "{form}: {res}");
            assert!(k["kick_ands"].as_u64().unwrap() > 0, "{form}: {res}");
            let own = match form {
                "b2u" => 2 * (k["W"].as_u64().unwrap() - 3),
                "b2r" => k["W"].as_u64().unwrap() + k["carries"].as_u64().unwrap(),
                _ => 1,
            };
            assert_eq!(res["resources"]["Q"], 3 * 64 + 1 + own, "{form}: {res}");
        }
        let pp = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseProduct", "bands": [pp_k2_band()], "overflow": "shave", "kick_form": "b2u"
        })).unwrap());
        assert_eq!(pp["resources"]["kick"]["transient"], 0, "{pp}");
        assert_eq!(pp["resources"]["kick"]["kick_ands"], 0, "{pp}");
    }

    #[test]
    fn regression_b3_atlas_limit_refused() {
        let mut s = Session::default();
        // Standalone PTP [8192, 8192, 8192] has > 1.125B sites (atlas err > 0.005) -> MUST refuse.
        let req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "overflow": "shave",
            "widths": [8192, 8192, 8192],
            "kick_form": "b3"
        });
        let res = s.check(&serde_json::to_vec(&req).unwrap());
        assert_eq!(res["ok"], false, "oversized B3 should be refused: {res}");
        assert_eq!(res["reason"], "kick_b3_atlas");
    }

    #[test]
    fn regression_mixed_overflow_parity_and_guards() {
        let mut s = Session::default();
        // PP overflow = ["shave"] matches uniform overflow = "shave" exactly.
        let u_pp = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseProduct", "bands": [pp_k2_band()], "overflow": "shave"
        })).unwrap());
        let m_pp = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseProduct", "bands": [pp_k2_band()], "overflow": ["shave"]
        })).unwrap());
        assert_eq!(u_pp["ok"], true);
        assert_eq!(m_pp["ok"], true);
        assert_eq!(m_pp["resources"]["base_T"], u_pp["resources"]["base"].to_string());
        assert_eq!(m_pp["resources"]["rotations"], u_pp["resources"]["counts"]["rotation"].to_string());
        assert_eq!(m_pp["resources"]["Q"], u_pp["resources"]["Q"]);

        // PTP overflow = ["shave"] matches uniform overflow = "shave" exactly.
        let u_ptp = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "overflow": "shave"
        })).unwrap());
        let m_ptp = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "overflow": ["shave"]
        })).unwrap());
        assert_eq!(u_ptp["ok"], true);
        assert_eq!(m_ptp["ok"], true);
        assert_eq!(m_ptp["resources"]["base_T"], u_ptp["resources"]["base"].to_string());
        assert_eq!(m_ptp["resources"]["rotations"], u_ptp["resources"]["counts"]["rotation"].to_string());
        assert_eq!(m_ptp["resources"]["Q"], u_ptp["resources"]["Q"]);

        // shave_options enforced when PerNode contains Shave, and kick_form rejected on PerNode.
        for bad in [
            json!({"mode": "PhaseProduct", "bands": [pp_k2_band()], "overflow": ["shave"], "sliced_add": true}),
            json!({"mode": "PhaseProduct", "bands": [pp_k2_band()], "overflow": ["shave"], "scratch_negation": true}),
            json!({"mode": "PhaseProduct", "bands": [pp_k2_band()], "overflow": ["shave"], "exact_widths": false}),
            json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "overflow": ["grow", "shave"], "kick_form": "b2u"}),
        ] {
            let res = s.check(&serde_json::to_vec(&bad).unwrap());
            assert_eq!(res["ok"], false, "mixed overflow bypass accepted: {bad} -> {res}");
        }

        // per_node preserves Bands child pos (`[2, 0, 3, 0, 1, 1]` has 4 nodes: root, leaf, bands, bands).
        let pn = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseProduct",
            "bands": [pp_k2_band()],
            "tree": [2, 0, 3, 0, 1, 1],
            "overflow": ["grow", "grow", "grow", "shave"]
        })).unwrap());
        assert_eq!(pn["ok"], true, "per_node bands failed: {pn}");
        assert_eq!(pn["resources"]["overflow_assignment"], "per_node");
        assert!(pn["resources"]["grow_nodes"].as_u64().unwrap() > 0);
        assert!(pn["resources"]["shave_nodes"].as_u64().unwrap() > 0);
    }

    #[test]
    fn regression_ptp_shave_tap_merge_matches_reference_ground_truth() {
        let mut s = Session::default();
        // PTP [256, 256, 256], overflow = "shave", tap_merge = true, phase_product = PP_K2
        // matches reference ground truth to the exact gate.
        let req = json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "overflow": "shave",
            "widths": [256, 256, 256],
            "tap_merge": true,
            "phase_product": {"mode": "PhaseProduct", "bands": [pp_k2_band()]}
        });
        let res = s.check(&serde_json::to_vec(&req).unwrap());
        assert_eq!(res["ok"], true, "ptp tap_merge failed: {res}");
        let pc = &res["resources"]["primitive_census"];
        assert_eq!(pc["TOF"], 888_912);
        assert_eq!(pc["CP"], 437_194);
        assert_eq!(pc["CCP"], 1_898_590);
        assert_eq!(pc["LIN"], 906_988);
    }

    #[test]
    fn regression_unequal_nonshrinking_and_strict_kick_form() {
        let mut s = Session::default();
        // Unequal-width nonshrinking band refused.
        let huge_shift_ptp = json!({
            "threshold": 14,
            "k": 2,
            "points": [[false, 0], [true, 0], [false, 1], [false, -1]],
            "ops": [
                [0, 0, 200], [1, 0, 200],
                [4, 0], [4, 1],
                [3, 0, 1, 0, 0], [4, 0],
                [3, 0, 1, 1, 0], [3, 0, 1, 1, 0], [4, 0],
                [3, 0, 1, 0, 0]
            ]
        });
        let nonshrink = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseTripleProduct",
            "bands": [huge_shift_ptp],
            "widths": [100, 90, 80]
        })).unwrap());
        assert_eq!(nonshrink["ok"], false, "unequal nonshrinking accepted: {nonshrink}");
        assert_eq!(nonshrink["reason"], "nonshrinking_band");

        // Unknown key or non-b2r mstar in kick_form object rejected.
        for bad_kf in [
            json!({"form": "b2r", "mstar": 14, "bogus": 999}),
            json!({"form": "b2u", "mstar": 14}),
            json!({"form": "b3", "mstar": 0}),
            json!({"form": "none", "mstar": 5}),
        ] {
            let res = s.check(&serde_json::to_vec(&json!({
                "mode": "PhaseProduct",
                "bands": [pp_k2_band()],
                "overflow": "shave",
                "kick_form": bad_kf
            })).unwrap());
            assert_eq!(res["ok"], false, "malformed kick_form accepted: {bad_kf} -> {res}");
        }
    }

    #[test]
    fn scanned_widths_pp_and_ptp() {
        let mut s = Session::default();
        for (mode, band) in [("PhaseProduct", pp_k2_band()), ("PhaseTripleProduct", ptp_k2_band())] {
            let exact_req = json!({"mode": mode, "bands": [band], "exact_widths": true});
            let scan_req = json!({"mode": mode, "bands": [band], "exact_widths": false});
            let ex = s.check(&serde_json::to_vec(&exact_req).unwrap());
            let sc = s.check(&serde_json::to_vec(&scan_req).unwrap());
            assert_eq!(ex["ok"], true);
            assert_eq!(sc["ok"], true, "scan {mode} failed: {sc}");
            assert_eq!(sc["width_rule"], "scan");
            assert_eq!(sc["exact_widths"], false);
            // Lean theorem tightWidth_le_childWidth: scanned working width >= exact working width => T_scan >= T_exact!
            assert!(
                sc["resources"]["T"].as_f64().unwrap() >= ex["resources"]["T"].as_f64().unwrap(),
                "scan T < exact T for {mode}"
            );
        }
    }

    #[test]
    fn pp_modmul_score_additive_and_controls() {
        let mut s = Session::default();
        // Default PP output has NO pp_modmul_score field (unchanged default schema).
        let base_req = json!({
            "mode": "PhaseProduct",
            "bands": [pp_k2_band()],
            "exact_widths": true
        });
        let base = s.check(&serde_json::to_vec(&base_req).unwrap());
        assert_eq!(base["ok"], true);
        assert!(base["resources"].get("pp_modmul_score").is_none());

        // Additive pp_modmul_score computes exact T_pp = T1 + T2 + 2*T4 + T5 alongside PP score.
        let mm_req = json!({
            "mode": "PhaseProduct",
            "bands": [pp_k2_band()],
            "exact_widths": true,
            "pp_modmul_score": true
        });
        let mm = s.check(&serde_json::to_vec(&mm_req).unwrap());
        assert_eq!(mm["ok"], true, "pp_modmul_score failed: {mm}");
        // Single-product standalone PP metrics preserved identically
        assert_eq!(mm["resources"]["base_T"], base["resources"]["base_T"]);
        assert_eq!(mm["resources"]["rotations"], base["resources"]["rotations"]);
        assert_eq!(mm["resources"]["Q"], base["resources"]["Q"]);

        let score = &mm["resources"]["pp_modmul_score"];
        assert_eq!(score["schema"], "forshor.pp-modmul-score/v1");
        assert_eq!(score["formula"], "T_pp = T1 + T2 + 2*T4 + T5");
        assert_eq!(score["n_bits"], 2048);
        assert_eq!(score["work_bits"], 2347);
        assert_eq!(score["scratch_bits"], 4398);
        assert_eq!(score["steps"]["step4"]["calls"], 2);
        let b1: u128 = score["steps"]["step1"]["base_T_per_call"].as_str().unwrap().parse().unwrap();
        let b2: u128 = score["steps"]["step2"]["base_T_per_call"].as_str().unwrap().parse().unwrap();
        let b4: u128 = score["steps"]["step4"]["base_T_per_call"].as_str().unwrap().parse().unwrap();
        let b5: u128 = score["steps"]["step5"]["base_T_per_call"].as_str().unwrap().parse().unwrap();
        let b_tot: u128 = score["base_T_modmul"].as_str().unwrap().parse().unwrap();
        assert_eq!(b_tot, b1 + b2 + 2 * b4 + b5);
        let q_mm = score["Q_modmul"].as_u64().unwrap();
        let t_ceil: u128 = score["T_modmul_ceil"].as_str().unwrap().parse().unwrap();
        let qt_ceil: u128 = score["QT_modmul_ceil"].as_str().unwrap().parse().unwrap();
        assert_eq!(qt_ceil, u128::from(q_mm) * t_ceil);
        assert!(t_ceil > b_tot);

        // Negative control: pp_modmul_score refused on PhaseTripleProduct!
        let bad_ptp = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseTripleProduct",
            "bands": [ptp_k2_band()],
            "pp_modmul_score": true
        })).unwrap());
        assert_eq!(bad_ptp["ok"], false);
        assert_eq!(bad_ptp["reason"], "pp_modmul_requires_pp");
    }

    #[test]
    fn a2z_squarer_refused_on_every_mode_and_overflow() {
        let mut s = Session::default();
        let cases = [
            json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "ptp_squarer_a2z": true}),
            json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "widths": [80, 80, 66], "ptp_squarer_a2z": true}),
            json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "overflow": "shave",
                   "widths": [128, 128, 128], "ptp_squarer_a2z": true}),
            json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "widths": [128, 64, 128], "ptp_squarer_a2z": true}),
            json!({"mode": "PhaseProduct", "bands": [pp_k2_band()], "ptp_squarer_a2z": true}),
        ];
        for case in cases {
            let r = s.check(&serde_json::to_vec(&case).unwrap());
            assert_eq!(r["ok"], false, "A^2 Z must be refused: {case}");
            assert_eq!(r["state"], "refused");
            assert_eq!(r["reason"], A2Z_REFUSAL);
        }
        // Positive control: the same PTP request without the squarer is still priced,
        // and an explicit `false` is the default.
        for case in [
            json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()]}),
            json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()], "ptp_squarer_a2z": false}),
        ] {
            let r = s.check(&serde_json::to_vec(&case).unwrap());
            assert_eq!(r["ok"], true, "{r}");
            assert!(r["resources"]["Q"].as_u64().is_some_and(|q| q > 0));
            assert!(r["resources"].get("squarer_a2z").is_none());
        }
    }

    /// Exact float-free rational Gauss-Jordan inverse returning `(inv_t_flat, scale_d)`
    /// over `i128` (`M * inv_t^T = scale_d * I`, `scale_d > 0`).
    fn exact_scaled_inv_transpose_i128(m_flat: &[i128], dim: usize) -> (Vec<i128>, i128) {
        use num_bigint::BigInt;
        use num_traits::{One, Signed, ToPrimitive, Zero};

        fn bgcd(mut a: BigInt, mut b: BigInt) -> BigInt {
            a = a.abs();
            b = b.abs();
            while !b.is_zero() {
                let r = &a % &b;
                a = b;
                b = r;
            }
            a
        }

        fn red(mut num: BigInt, mut den: BigInt) -> (BigInt, BigInt) {
            if den.is_negative() {
                num = -num;
                den = -den;
            }
            if num.is_zero() {
                return (BigInt::zero(), BigInt::one());
            }
            let g = bgcd(num.clone(), den.clone());
            (num / &g, den / g)
        }

        fn rsub(a: &(BigInt, BigInt), b: &(BigInt, BigInt)) -> (BigInt, BigInt) {
            red(&a.0 * &b.1 - &b.0 * &a.1, &a.1 * &b.1)
        }

        fn rmul(a: &(BigInt, BigInt), b: &(BigInt, BigInt)) -> (BigInt, BigInt) {
            red(&a.0 * &b.0, &a.1 * &b.1)
        }

        fn rdiv(a: &(BigInt, BigInt), b: &(BigInt, BigInt)) -> (BigInt, BigInt) {
            red(&a.0 * &b.1, &a.1 * &b.0)
        }

        let mut aug: Vec<Vec<(BigInt, BigInt)>> = (0..dim)
            .map(|i| {
                let mut row = Vec::with_capacity(2 * dim);
                for j in 0..dim {
                    row.push((BigInt::from(m_flat[i * dim + j]), BigInt::one()));
                }
                for j in 0..dim {
                    row.push((BigInt::from(u8::from(i == j)), BigInt::one()));
                }
                row
            })
            .collect();

        for col in 0..dim {
            let piv = (col..dim)
                .find(|&r| !aug[r][col].0.is_zero())
                .expect("nonsingular matrix");
            aug.swap(col, piv);
            let pv = aug[col][col].clone();
            for c in 0..(2 * dim) {
                aug[col][c] = rdiv(&aug[col][c], &pv);
            }
            for r in 0..dim {
                if r != col && !aug[r][col].0.is_zero() {
                    let f = aug[r][col].clone();
                    for c in 0..(2 * dim) {
                        let prod = rmul(&f, &aug[col][c]);
                        aug[r][c] = rsub(&aug[r][c], &prod);
                    }
                }
            }
        }

        let mut scale = BigInt::one();
        for row in &aug {
            for (_, den) in &row[dim..] {
                let g = bgcd(scale.clone(), den.clone());
                scale = (&scale / g) * den;
            }
        }
        let scale_d = scale.to_i128().expect("scale_d fits i128");
        // inv_t_flat[j * dim + t] = (M_inv)_{t, j} * scale_d
        let mut inv_t_flat = Vec::with_capacity(dim * dim);
        for j in 0..dim {
            for t in 0..dim {
                let (ref num, ref den) = aug[t][dim + j];
                let val = (num * (&scale / den)).to_i128().expect("entry fits i128");
                inv_t_flat.push(val);
            }
        }
        (inv_t_flat, scale_d)
    }

    /// Build a valid exact reversible Toom-`k` op schedule emitting all target rows via
    /// NAF accumulation + exact undo (restoring identity `I_k`).
    fn build_reversible_toom_ops(k: usize, points: &[(bool, i64)]) -> Vec<Vec<u32>> {
        use num_bigint::{BigInt, Sign};
        use num_traits::{One, Zero};

        let mut ops: Vec<Vec<u32>> = Vec::new();
        for &(recip, z) in points {
            let bz = BigInt::from(z);
            let mut row = Vec::with_capacity(k);
            let mut pow = BigInt::one();
            for i in 0..k {
                row.push(pow.clone());
                if i + 1 < k {
                    pow *= &bz;
                }
            }
            if recip {
                row.reverse();
            }
            let dest = if recip { k - 1 } else { 0 };
            let mut undo: Vec<Vec<u32>> = Vec::new();
            for (j, c) in row.iter().enumerate() {
                if j == dest || c.is_zero() {
                    continue;
                }
                let mut mag = c.magnitude().clone();
                let mut shift = 0u32;
                while !mag.is_zero() {
                    if mag.bit(0) {
                        let naf_neg = mag.bit(1);
                        if naf_neg {
                            mag += 1u32;
                        } else {
                            mag -= 1u32;
                        }
                        let is_sub = naf_neg ^ (c.sign() == Sign::Minus);
                        let fwd = vec![3, dest as u32, j as u32, u32::from(is_sub), shift];
                        let rev = vec![3, dest as u32, j as u32, u32::from(!is_sub), shift];
                        ops.push(fwd);
                        undo.push(rev);
                    }
                    mag >>= 1usize;
                    shift += 1;
                }
            }
            ops.push(vec![4, dest as u32]);
            while let Some(rev) = undo.pop() {
                ops.push(rev);
            }
        }
        ops
    }

    #[test]
    fn toomcook_fast_k9_17x17_non_dyadic_inv_cert_and_controls() {
        use num_bigint::BigInt;
        use std::time::Instant;

        // k = 9 (D = 2*9 - 1 = 17) non-dyadic Toom-Cook evaluation points (includes ±3, ±1/3, 5, ∞)!
        let pts_k9: [(bool, i64); 17] = [
            (false, 0),
            (true, 0),
            (false, 1),
            (false, -1),
            (false, 2),
            (false, -2),
            (true, 2),
            (true, -2),
            (false, 3),
            (false, -3),
            (true, 3),
            (true, -3),
            (false, 4),
            (false, -4),
            (true, 4),
            (true, -4),
            (false, 5),
        ];
        let big_pts: Vec<(bool, BigInt)> =
            pts_k9.iter().map(|&(r, v)| (r, BigInt::from(v))).collect();
        let m_flat = build_vandermonde_flat(&big_pts, 17).expect("17x17 Vandermonde fits i128");
        let (inv_t_flat, scale_d) = exact_scaled_inv_transpose_i128(&m_flat, 17);
        assert_ne!(scale_d, 0);

        // Live timing of k = 9 (17x17) non-dyadic Vandermonde inverse certification (microseconds!)
        let t0 = Instant::now();
        let ok = certify_points_by_inv(&m_flat, &inv_t_flat, 17, scale_d);
        let elapsed_us = t0.elapsed().as_micros();
        assert!(ok, "valid k=9 17x17 non-dyadic inverse certificate failed");
        eprintln!(
            "toomcook_fast k=9 (17x17) non-dyadic goodPointsByInv certified in {} us (scale_d={})",
            elapsed_us, scale_d
        );

        // Negative controls on direct C2 verifier: perturbed inverse & zero scale MUST be refused!
        let mut bad_inv = inv_t_flat.clone();
        bad_inv[0] += 1;
        assert!(!certify_points_by_inv(&m_flat, &bad_inv, 17, scale_d));
        assert!(!certify_points_by_inv(&m_flat, &inv_t_flat, 17, 0));
        assert!(!certify_points_by_inv(&m_flat, &inv_t_flat[..16], 17, scale_d));

        // End-to-end Session::check with k = 9 band + optional inv_cert!
        let ops_k9 = build_reversible_toom_ops(9, &pts_k9);
        let pts_json: Vec<Value> = pts_k9.iter().map(|&(r, v)| json!([r, v])).collect();
        let inv_json: Vec<Value> = inv_t_flat
            .iter()
            .map(|&v| serde_json::from_str::<Value>(&v.to_string()).unwrap())
            .collect();
        let scale_json: Value = serde_json::from_str(&scale_d.to_string()).unwrap();

        let mut s = Session::default();
        let k9_req = json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 64,
                "k": 9,
                "points": pts_json,
                "ops": ops_k9,
                "inv_cert": {
                    "inv_t_flat": inv_json,
                    "scale_d": scale_json
                }
            }]
        });
        let res = s.check(&serde_json::to_vec(&k9_req).unwrap());
        assert_eq!(res["ok"], true, "k=9 live inv_cert failed: {res}");
        assert_eq!(res["inv_cert_proofs"], json!([true]));

        // End-to-end negative control: wrong inverse MUST be refused with reason = "inv_cert"!
        let bad_inv_json: Vec<Value> = bad_inv
            .iter()
            .map(|&v| serde_json::from_str::<Value>(&v.to_string()).unwrap())
            .collect();
        let bad_k9_req = json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 64,
                "k": 9,
                "points": pts_json,
                "ops": ops_k9,
                "inv_cert": {
                    "inv_t_flat": bad_inv_json,
                    "scale_d": scale_json
                }
            }]
        });
        let bad_res = s.check(&serde_json::to_vec(&bad_k9_req).unwrap());
        assert_eq!(bad_res["ok"], false, "corrupted k=9 inv_cert accepted: {bad_res}");
        assert_eq!(bad_res["reason"], "inv_cert");

        // End-to-end negative control: scale_d = 0 MUST be refused with reason = "inv_cert"!
        let zero_d_req = json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 64,
                "k": 9,
                "points": pts_json,
                "ops": ops_k9,
                "inv_cert": {
                    "inv_t_flat": inv_json,
                    "scale_d": 0
                }
            }]
        });
        let zero_res = s.check(&serde_json::to_vec(&zero_d_req).unwrap());
        assert_eq!(zero_res["ok"], false);
        assert_eq!(zero_res["reason"], "inv_cert");
    }

    #[test]
    fn toomcook_fast_all_9_live_checks_and_standard_pp_ptp_unchanged() {
        // PeakWitness summary_exact_width + RowSummary dominance frontier
        assert_eq!(summary_exact_width(0, 0, 0, 32, 32), Some(1));
        assert_eq!(summary_exact_width(5, 3, 2, 32, 32), Some(36));
        assert_eq!(summary_exact_width(4, 2, 1, 32, 32), Some(36));
        assert_eq!(summary_exact_width(1, 0, 0, 128, 128), None); // wx > 127 cleanly returns None

        let frontier = prune_row_summary_frontier(&[
            (5, 3, 2),
            (4, 2, 1), // dominated by (5, 3, 2)
            (4, 2, 1), // duplicate
            (2, 6, 1), // incomparable maximal
        ]);
        assert_eq!(frontier.len(), 2);
        assert!(frontier.contains(&(5, 3, 2)));
        assert!(frontier.contains(&(2, 6, 1)));

        // Flat-row add/sub, right-shift, and C4 identity checks + negative controls
        assert!(verify_flat_add_step(&[4, -6, 2], &[1, 3, -2], &[5, -3, 0], false));
        assert!(verify_flat_add_step(&[4, -6, 2], &[1, 3, -2], &[3, -9, 4], true));
        assert!(!verify_flat_add_step(&[4, -6, 2], &[1, 3, -2], &[3, -9, 5], true));
        assert!(verify_flat_shift_r_step(&[4, -6, 2], &[2, -3, 1], 1));
        assert!(!verify_flat_shift_r_step(&[3, 2], &[1, 1], 1));
        assert!(!verify_flat_shift_r_step(&[4, -6, 2], &[2, -3, 1], 127));
        assert!(verify_flat_identity(&[1, 0, 0, 0, 1, 0, 0, 0, 1], 3));
        assert!(!verify_flat_identity(&[1, 0, 0, 1, 1, 1, 1, -1, 1], 3));

        // Live exact right-shift op (op 1) inside Session::check exercises verify_flat_shift_r_step!
        let mut s = Session::default();
        let shift_band = json!({
            "threshold": 14,
            "k": 2,
            "points": [[false, 0], [false, -1], [false, 1]],
            "ops": [
                [0, 0, 1], [1, 0, 1],
                [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                [3, 0, 1, 1, 0]
            ]
        });
        let sr = s.check(&serde_json::to_vec(&json!({
            "mode": "PhaseProduct",
            "bands": [shift_band]
        })).unwrap());
        assert_eq!(sr["ok"], true, "live exact right-shift band failed: {sr}");
        assert!(sr.get("inv_cert_proofs").is_none());

        // Standard PP / PTP without inv_cert MUST have NO inv_cert_proofs key!
        for (mode, band) in [("PhaseProduct", pp_k2_band()), ("PhaseTripleProduct", ptp_k2_band())] {
            let r = s.check(&serde_json::to_vec(&json!({"mode": mode, "bands": [band]})).unwrap());
            assert_eq!(r["ok"], true);
            assert!(r.get("inv_cert_proofs").is_none());
        }
    }

    #[test]
    fn nonshrinking_tree_nodes_collapse_to_leaf_on_product_boards() {
        let mut s = Session::default();
        // Band 0 shrinks at 2048; Band 1 has a +1024 shift so its common width >= 2048 (non-shrinking).
        let shrink_k2 = pp_k2_band();
        let nonshrink_k2 = json!({
            "threshold": 12,
            "k": 2,
            "points": [[false, 0], [false, -1], [false, 1]],
            "ops": [
                [0, 0, 1024], [1, 0, 1024],
                [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                [3, 0, 1, 1, 0]
            ]
        });
        let collapsed_req = json!({
            "mode": "PhaseProduct",
            "bands": [shrink_k2, nonshrink_k2],
            "tree": [2, 0, 3, 0, 0, 0]
        });
        let nonshrink_req = json!({
            "mode": "PhaseProduct",
            "bands": [shrink_k2, nonshrink_k2],
            "tree": [2, 0, 3, 0, 0, 2, 1, 3, 0, 0, 0]
        });
        let c = s.check(&serde_json::to_vec(&collapsed_req).unwrap());
        let ns = s.check(&serde_json::to_vec(&nonshrink_req).unwrap());
        assert_eq!(c["ok"], true, "{c}");
        assert_eq!(ns["ok"], true, "{ns}");
        assert_eq!(ns["resources"], c["resources"]);
        assert_eq!(ns["nodes"], c["nodes"]);
        assert_eq!(ns["calls"], c["calls"]);
        assert_eq!(ns["design_sha256"], c["design_sha256"]);
        assert_eq!(ns["plan_sha256"], c["plan_sha256"]);
    }

    // The starter PhaseProduct band (k = 3): five of its adds carry a shift
    // of one, so a sliced add is a different circuit from the plain one.
    fn pp_starter_band() -> Value {
        json!({
            "k": 3, "threshold": 81,
            "points": [[false, 0], [false, 1], [true, 0], [false, -1], [false, -2]],
            "ops": [[3, 1, 2, 0, 0], [3, 1, 0, 0, 0], [4, 0], [4, 1], [4, 2], [2, 1],
                    [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [3, 0, 1, 0, 0], [3, 1, 0, 0, 0],
                    [3, 1, 2, 0, 1], [4, 0], [4, 1], [2, 1], [3, 1, 2, 0, 1], [0, 0, 1],
                    [3, 0, 1, 0, 0], [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [1, 1, 1]]
        })
    }

    fn check(s: &mut Session, req: Value) -> Value {
        s.check(&serde_json::to_vec(&req).unwrap())
    }

    fn big(v: &Value) -> BigUint {
        match v {
            Value::String(t) => t.parse().unwrap(),
            other => BigUint::from(other.as_u64().unwrap()),
        }
    }

    #[test]
    fn ptp_tree_split_prices() {
        let mut s = Session::default();
        let r = check(&mut s, json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()],
                                     "tree": [2, 0, 4, 0, 1, 1, 1]}));
        assert_eq!(r["ok"], true, "{r}");
        assert_eq!(r["tree"], true);
    }

    #[test]
    fn ptp_shave_tree_prices() {
        let mut s = Session::default();
        let r = check(&mut s, json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()],
                                     "overflow": "shave", "tree": [2, 0, 4, 0, 1, 1, 1]}));
        assert_eq!(r["ok"], true, "{r}");
        assert_eq!(r["tree"], true);
    }

    #[test]
    fn pp_shave_tree_prices() {
        // Every node shaved: the uniform walk and the walk naming each node
        // "shave" are one circuit.
        let mut s = Session::default();
        let tree = json!([2, 0, 3, 0, 1, 1]);
        let uniform = check(&mut s, json!({"mode": "PhaseProduct", "bands": [pp_k2_band()],
                                           "overflow": "shave", "tree": tree}));
        assert_eq!(uniform["ok"], true, "{uniform}");
        let named = check(&mut s, json!({"mode": "PhaseProduct", "bands": [pp_k2_band()],
                                         "overflow": ["shave", "shave", "shave", "shave"],
                                         "tree": tree, "widths": [2048, 2048]}));
        assert_eq!(named["ok"], true, "{named}");
        assert_eq!(named["resources"]["grow_nodes"], 0);
        assert!(named["resources"]["shave_nodes"].as_u64().unwrap() > 0);
        assert_eq!(named["resources"]["base_T"], uniform["resources"]["base"].to_string());
        assert_eq!(named["resources"]["rotations"], uniform["resources"]["counts"]["rotation"].to_string());
        assert_eq!(named["resources"]["Q"], uniform["resources"]["Q"]);
    }

    #[test]
    fn sliced_scratch_prices_both_boards() {
        // Side operations run one after another: the add's carries are never
        // live beside the scratch register, so the node holds the larger of
        // the two (`tariffs::sliced_scratch_peak(.., false)`) and the two
        // options' Toffoli/AND counts add.
        let mut s = Session::default();
        for (mode, band) in [("PhaseProduct", pp_starter_band()), ("PhaseTripleProduct", ptp_k2_band())] {
            let mut res = Vec::new();
            for (sliced, scratch) in [(false, false), (true, false), (false, true), (true, true)] {
                let mut req = json!({"mode": mode, "bands": [band.clone()], "scratch_negation": scratch});
                if sliced {
                    req["sliced_add"] = json!(true);
                }
                let r = check(&mut s, req);
                assert_eq!(r["ok"], true, "{mode} sliced={sliced} scratch={scratch}: {r}");
                res.push(r["resources"].clone());
            }
            for field in ["toffoli", "and", "base_T"] {
                let f = |i: usize| big(&res[i][field]);
                assert_eq!(f(3) + f(0), f(1) + f(2), "{mode} {field}");
            }
            assert_eq!(res[3]["rotations"], res[2]["rotations"]);
            assert_eq!(res[3]["Q"], res[2]["Q"], "{mode}");
        }
    }

    #[test]
    fn per_node_mixed_overflow_keeps_sliced_on_grow_nodes() {
        // A growing root over shaved leaves: the root's adds are sliced. Each
        // of the two operand sides saves the Cuccaro difference
        // (`tariffs::add_circuit`) of every shifted add at the root's width.
        let mut s = Session::default();
        let req = json!({"mode": "PhaseProduct", "bands": [pp_starter_band()], "widths": [64, 64],
                         "tree": [2, 0, 5, 0, 0, 0, 0, 0],
                         "overflow": ["grow", "shave", "shave", "shave", "shave", "shave"]});
        let plain = check(&mut s, req.clone());
        let mut sreq = req.clone();
        sreq["sliced_add"] = json!(true);
        let sliced = check(&mut s, sreq);
        assert_eq!(plain["ok"], true, "{plain}");
        assert_eq!(sliced["ok"], true, "{sliced}");
        assert_eq!(sliced["resources"]["grow_nodes"], 1);
        assert_eq!(sliced["resources"]["shave_nodes"], 5);
        let shifted: u64 = pp_starter_band()["ops"].as_array().unwrap().iter()
            .filter(|op| op[0] == 3)
            .map(|op| {
                let shift = op[4].as_u64().unwrap() as u32;
                tariffs::add_circuit(22, shift, false, false).0 - tariffs::add_circuit(22, shift, true, false).0
            })
            .sum();
        assert_eq!(shifted, 8);
        let saved = big(&plain["resources"]["and"]) - big(&sliced["resources"]["and"]);
        assert_eq!(saved, BigUint::from(2 * shifted));
        assert_eq!(plain["resources"]["rotations"], sliced["resources"]["rotations"]);
    }

    #[test]
    fn shave_exact_widths_false_still_refused() {
        let mut s = Session::default();
        for (mode, band) in [("PhaseProduct", pp_k2_band()), ("PhaseTripleProduct", ptp_k2_band())] {
            for overflow in [json!("shave"), json!(["grow", "shave"])] {
                let r = check(&mut s, json!({"mode": mode, "bands": [band.clone()],
                                             "overflow": overflow, "exact_widths": false}));
                assert_eq!(r["ok"], false, "{mode} {overflow}: {r}");
                assert_eq!(r["reason"], "shave_options");
            }
        }
    }

    #[test]
    fn shave_walk_takes_one_spelling() {
        // A walk with no growing node arrives with `sliced_add` and
        // `scratch_negation` already dropped; the product never prices a
        // second spelling of it.
        let mut s = Session::default();
        for field in ["sliced_add", "scratch_negation"] {
            for overflow in [json!("shave"), json!(["shave"])] {
                let mut req = json!({"mode": "PhaseProduct", "bands": [pp_k2_band()], "overflow": overflow});
                req[field] = json!(true);
                let r = check(&mut s, req);
                assert_eq!(r["reason"], "shave_options", "{field} {overflow}: {r}");
            }
        }
    }

    #[test]
    fn ptp_bad_arity_refused() {
        let mut s = Session::default();
        for overflow in ["grow", "shave"] {
            let r = check(&mut s, json!({"mode": "PhaseTripleProduct", "bands": [ptp_k2_band()],
                                         "overflow": overflow, "tree": [2, 0, 3, 0, 1, 1]}));
            assert_eq!(r["ok"], false);
            assert_eq!(r["reason"], "tree");
        }
    }

    #[test]
    fn shave_tree_spelling_the_band_walk_prices_as_no_tree() {
        // `[1]` and a root on the selected band with every child a band node are
        // the band walk itself on a shave walk: same counts, both boards.
        let mut s = Session::default();
        for (mode, band, arity) in [("PhaseProduct", pp_starter_band(), 5u32),
                                    ("PhaseTripleProduct", ptp_k2_band(), 4u32)] {
            let base = json!({"mode": mode, "bands": [band.clone()], "overflow": "shave"});
            let plain = check(&mut s, base.clone());
            assert_eq!(plain["ok"], true, "{plain}");
            let mut spelled = vec![2u32, 0, arity];
            spelled.extend(std::iter::repeat(1).take(arity as usize));
            for tree in [json!([1]), json!(spelled)] {
                let mut req = base.clone();
                req["tree"] = tree.clone();
                assert!(tree_spells_band_walk(&serde_json::to_vec(&req).unwrap()), "{mode} {tree}");
                let r = check(&mut s, req);
                assert_eq!(r["ok"], true, "{mode} {tree}: {r}");
                for field in ["base", "Q"] {
                    assert_eq!(r["resources"][field], plain["resources"][field], "{mode} {tree} {field}");
                }
                assert_eq!(r["resources"]["counts"]["rotation"], plain["resources"]["counts"]["rotation"]);
            }
        }
    }

    #[test]
    fn tree_spelling_is_the_selected_band_with_band_children_only() {
        let req = |tree: Value, bands: Value| {
            serde_json::to_vec(&json!({"mode": "PhaseProduct", "bands": bands, "overflow": "shave",
                                       "tree": tree})).unwrap()
        };
        let one = json!([pp_starter_band()]);
        assert!(tree_spells_band_walk(&req(json!([2, 0, 5, 1, 1, 1, 1, 1]), one.clone())));
        // a leaf child, a nested node, the wrong arity: other circuits
        assert!(!tree_spells_band_walk(&req(json!([2, 0, 5, 0, 1, 1, 1, 1]), one.clone())));
        assert!(!tree_spells_band_walk(&req(json!([2, 0, 5, 2, 0, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]), one.clone())));
        assert!(!tree_spells_band_walk(&req(json!([2, 0, 4, 1, 1, 1, 1]), one)));
        // Two bands: at width 2048 the walk selects band 0 (threshold 81), never band 1.
        let mut low = pp_k2_band();
        low["threshold"] = json!(14);
        let two = json!([pp_starter_band(), low]);
        assert!(tree_spells_band_walk(&req(json!([2, 0, 5, 1, 1, 1, 1, 1]), two.clone())));
        assert!(!tree_spells_band_walk(&req(json!([2, 1, 3, 1, 1, 1]), two)));
    }

    #[test]
    fn asym_toom_equal_k_is_byte_identical() {
        let mut s1 = Session::default();
        let mut s2 = Session::default();
        let base_band = pp_starter_band();
        let mut asym_eq_band = base_band.clone();
        asym_eq_band["kx"] = json!(3);
        asym_eq_band["kz"] = json!(3);
        let req_k = json!({"mode": "PhaseProduct", "bands": [base_band]});
        let req_kx_kz = json!({"mode": "PhaseProduct", "bands": [asym_eq_band]});
        let mut r_k = check(&mut s1, req_k);
        let mut r_kx_kz = check(&mut s2, req_kx_kz);
        assert_eq!(r_k["ok"], true);
        assert_eq!(r_kx_kz["ok"], true);
        assert_eq!(r_k["design_sha256"], r_kx_kz["design_sha256"]);
        assert_eq!(r_k["plan_sha256"], r_kx_kz["plan_sha256"]);
        assert_eq!(r_k["resources"], r_kx_kz["resources"]);
        r_k["raw_sha256"] = json!("");
        r_kx_kz["raw_sha256"] = json!("");
        assert_eq!(serde_json::to_vec(&r_k).unwrap(), serde_json::to_vec(&r_kx_kz).unwrap());

        let ptp_base = ptp_k2_band();
        let mut ptp_eq = ptp_base.clone();
        ptp_eq["kx"] = json!(2);
        ptp_eq["ky"] = json!(2);
        ptp_eq["kz"] = json!(2);
        let mut p1 = check(&mut s1, json!({"mode": "PhaseTripleProduct", "bands": [ptp_base]}));
        let mut p2 = check(&mut s2, json!({"mode": "PhaseTripleProduct", "bands": [ptp_eq]}));
        assert_eq!(p1["ok"], true);
        assert_eq!(p2["ok"], true);
        p1["raw_sha256"] = json!("");
        p2["raw_sha256"] = json!("");
        assert_eq!(serde_json::to_vec(&p1).unwrap(), serde_json::to_vec(&p2).unwrap());
    }

    #[test]
    fn asym_toom_k2_k3_prices_at_rect_widths() {
        let mut s = Session::default();
        let asym_pp = json!({
            "threshold": 64,
            "kx": 2,
            "kz": 3,
            "points": [[false, 0], [true, 0], [false, 1], [false, -1]]
        });
        for overflow in ["grow", "shave"] {
            let r = check(&mut s, json!({
                "mode": "PhaseProduct",
                "bands": [asym_pp.clone()],
                "overflow": overflow,
                "widths": [2048, 3072]
            }));
            assert_eq!(r["ok"], true, "PP asym {overflow}: {r}");
            if overflow == "grow" {
                assert_eq!(r["graph"][0]["children"].as_array().unwrap().len(), 4);
                assert_eq!(r["graph"][0]["widths"], json!([2048, 3072]));
            }
            assert!(r["resources"]["T"].as_f64().unwrap() > 0.0);
        }

        let asym_ptp = json!({
            "threshold": 64,
            "kx": 2,
            "ky": 2,
            "kz": 3,
            "points": [[false, 0], [true, 0], [false, 1], [false, -1], [false, 2]]
        });
        for overflow in ["grow", "shave"] {
            let r = check(&mut s, json!({
                "mode": "PhaseTripleProduct",
                "bands": [asym_ptp.clone()],
                "overflow": overflow,
                "widths": [2048, 2048, 3072]
            }));
            assert_eq!(r["ok"], true, "PTP asym {overflow}: {r}");
            if overflow == "grow" {
                assert_eq!(r["graph"][0]["children"].as_array().unwrap().len(), 5);
                assert_eq!(r["graph"][0]["widths"], json!([2048, 2048, 3072]));
            }
            assert!(r["resources"]["T"].as_f64().unwrap() > 0.0);
        }
    }

    #[test]
    fn asym_toom_bad_points_refused() {
        let mut s = Session::default();
        // Wrong point count (3 instead of kx + kz - 1 = 4) -> point_count
        let bad_count = check(&mut s, json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 64,
                "kx": 2,
                "kz": 3,
                "points": [[false, 0], [true, 0], [false, 1]]
            }]
        }));
        assert_eq!(bad_count["ok"], false);
        assert_eq!(bad_count["reason"], "point_count");

        // Duplicate evaluation point -> duplicate_point
        let dup_pts = check(&mut s, json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 64,
                "kx": 2,
                "kz": 3,
                "points": [[false, 0], [true, 0], [false, 1], [false, 1]]
            }]
        }));
        assert_eq!(dup_pts["ok"], false);
        assert_eq!(dup_pts["reason"], "duplicate_point");

        // Singular / bad inv_cert -> inv_cert
        let bad_cert = check(&mut s, json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 64,
                "kx": 2,
                "kz": 3,
                "points": [[false, 0], [true, 0], [false, 1], [false, -1]],
                "inv_cert": {
                    "scale_d": 2,
                    "inv_t_flat": [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
                }
            }]
        }));
        assert_eq!(bad_cert["ok"], false);
        assert_eq!(bad_cert["reason"], "inv_cert");

        // Out-of-bounds radix -> radix
        let bad_radix = check(&mut s, json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 64,
                "kx": 1,
                "kz": 3,
                "points": [[false, 0], [true, 0], [false, 1]]
            }]
        }));
        assert_eq!(bad_radix["ok"], false);
        assert_eq!(bad_radix["reason"], "radix");
    }
}
