//! #397 shave_provider._shave_coherent, J5 only, plus ancilla-free node options
//! (`tap_merge`, `cnot_taps`, `external_borrow`, `kick_form`).
//! The B1.5 caller checks the submitted matrices. The AF program uses their ordered points, not their ops.
#![forbid(unsafe_code)]

mod options;

pub use forshor_product::{AfNodeCfg as NodeCfg, KickForm};
use legacy_shared::unsigned::{Band, Counts, Walk};
use options::{choose_b2r, kick_b2_width, node_cfg_json, CfgWalk, OptBand, OptCounts};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, String>;

// #397 PolicyShorCore at HERO_N. All sites are repeated per exponent bit
// except the final inverse transform. Only the comparator needs +3 qubits.
const X: u32 = 4095;
const DATA: u32 = 2048;
const WORK: u32 = 2347;
const SCRATCH: u32 = 4398;

fn parse_bool_or_name(v: &Value, true_name: &str, false_name: &str) -> Result<bool> {
    if let Some(b) = v.as_bool() {
        return Ok(b);
    }
    match v.as_str() {
        Some(s) if s == true_name => Ok(true),
        Some(s) if s == false_name => Ok(false),
        _ => Err(format!("invalid node option value: {v}")),
    }
}

/// Parse the 4 ancilla-free node options (`tap_merge`/`u4_merge`, `cnot_taps`/`cnot_mode`,
/// `external_borrow`, `kick_form`) from a `request` or `submitted` JSON object.
pub fn parse_node_cfg(obj: &Value) -> Result<NodeCfg> {
    let tap_merge = match (
        obj.get("tap_merge").or_else(|| obj.get("submitted_tap_merge")),
        obj.get("u4_merge").or_else(|| obj.get("submitted_u4_merge")),
    ) {
        (Some(a), Some(b)) => {
            let av = a.as_bool().ok_or("tap_merge must be boolean")?;
            let bv = b.as_bool().ok_or("u4_merge must be boolean")?;
            if av != bv {
                return Err("conflicting tap_merge and u4_merge".into());
            }
            av
        }
        (Some(a), None) | (None, Some(a)) => a.as_bool().ok_or("tap_merge must be boolean")?,
        (None, None) => false,
    };
    let cnot_taps = match (
        obj.get("cnot_taps").or_else(|| obj.get("submitted_cnot_taps")),
        obj.get("cnot_mode").or_else(|| obj.get("submitted_cnot_mode")),
    ) {
        (Some(a), Some(b)) => {
            let av = a.as_bool().ok_or("cnot_taps must be boolean")?;
            let bv = parse_bool_or_name(b, "cnot", "ccp")?;
            if av != bv {
                return Err("conflicting cnot_taps and cnot_mode".into());
            }
            av
        }
        (Some(a), None) => a.as_bool().ok_or("cnot_taps must be boolean")?,
        (None, Some(b)) => parse_bool_or_name(b, "cnot", "ccp")?,
        (None, None) => false,
    };
    let external_borrow = match obj
        .get("external_borrow")
        .or_else(|| obj.get("submitted_external_borrow"))
    {
        Some(v) => parse_bool_or_name(v, "external", "internal")?,
        None => false,
    };
    let kick_form = match obj
        .get("kick_form")
        .or_else(|| obj.get("submitted_kick_form"))
    {
        None => KickForm::None,
        Some(v) if v == false => KickForm::None,
        Some(v) if v == true => KickForm::B2u,
        Some(v) => {
            if let Some(s) = v.as_str() {
                match s {
                    "none" | "off" => KickForm::None,
                    "b2u" | "cnot_kick" | "uniform" => KickForm::B2u,
                    "b2r" => KickForm::B2r(0),
                    "b3" => KickForm::B3,
                    _ => return Err(format!("invalid kick_form: {s}")),
                }
            } else if let Some(map) = v.as_object() {
                if map.keys().any(|k| k != "form" && k != "mstar") {
                    return Err(format!("unknown key in kick_form object: {v}"));
                }
                let form = map
                    .get("form")
                    .and_then(Value::as_str)
                    .ok_or_else(|| format!("missing form in kick_form object: {v}"))?;
                if form != "b2r" && map.contains_key("mstar") {
                    return Err(format!("mstar is only valid for b2r kick_form: {v}"));
                }
                match form {
                    "none" => KickForm::None,
                    "b2u" => KickForm::B2u,
                    "b2r" => {
                        let mstar = map
                            .get("mstar")
                            .map(|x| {
                                x.as_u64()
                                    .and_then(|n| u32::try_from(n).ok())
                                    .ok_or("invalid mstar")
                            })
                            .transpose()?
                            .unwrap_or(0);
                        KickForm::B2r(mstar)
                    }
                    "b3" => KickForm::B3,
                    _ => return Err(format!("invalid kick_form object: {v}")),
                }
            } else {
                return Err(format!("invalid kick_form: {v}"));
            }
        }
    };
    let gidney = match obj.get("adder").map(Value::as_str) {
        None | Some(Some("cuccaro")) => false,
        Some(Some("gidney")) => true,
        _ => return Err("invalid adder".into()),
    };
    Ok(NodeCfg {
        tap_merge,
        cnot_taps,
        external_borrow,
        kick_form,
        gidney,
        delta: None,
    })
}

/// Expected T of one adaptive-B3 kick site (`standalone-b3-certified-digits/v1`): 114001/100.
pub const B3_SITE_T_NUM: u64 = 114_001;
pub const B3_SITE_T_DEN: u64 = 100;
/// The B3 atlas certifies 1/225_000_000_000 per site, so a run's sites must
/// stay at or below 1_125_000_000 for its allowance to fit delta/2 = 0.005
/// (at delta = 1e-2; `b3_max_sites` gives the bound at any delta).
pub const B3_MAX_SITES: u64 = 1_125_000_000;

/// The most adaptive-B3 kick sites whose certified losses fit delta/2.
pub fn b3_max_sites(delta: Option<(u128, u128)>) -> u128 {
    let (dn, dd) = delta.unwrap_or((1, 100));
    forshor_product::b3_max_sites(&dn.into(), &dd.into())
        .try_into()
        .unwrap_or(u128::MAX)
}

/// The B2r rounding claim: the leaf's own claim, tightened to delta/4 when
/// that is smaller (1/400 at delta = 1e-2).
fn b2r_claim(leaf: LeafCfg, cfg: NodeCfg) -> (u128, u128) {
    let (dn, dd) = cfg.delta.unwrap_or((1, 100));
    let quarter = (dn, dd.saturating_mul(4));
    let (ln, ld) = (u128::from(leaf.claim.0), u128::from(leaf.claim.1));
    // ln/ld <= dn/(4 dd)  <=>  ln * 4dd <= dn * ld (exact in 256 bits)
    let lhs = num_bigint::BigUint::from(ln) * num_bigint::BigUint::from(quarter.1);
    let rhs = num_bigint::BigUint::from(quarter.0) * num_bigint::BigUint::from(ld);
    if lhs <= rhs {
        (ln, ld)
    } else {
        quarter
    }
}

/// The phase leaf a full-board design selects for its ancilla-free walk
/// (`submitted_phase_leaf`, carried on the request as `phase_leaf`):
///  * `uniform`: every tap rotation becomes a B2 kick site (`kick_form: b2u`);
///  * `cma`: catalytic register kicks (`kick_form: b2r`), `max_leaf_bits`
///    as the register cutoff, the rounding claim at most `max_error`;
///  * `signed_product`: every grid leaf is the signed-product shell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeafCfg {
    pub signed: bool,
    /// B2r rounding claim `num/den`.
    pub claim: (u64, u64),
}

impl Default for LeafCfg {
    fn default() -> Self {
        Self { signed: false, claim: (1, 400) }
    }
}

impl LeafCfg {
    fn is_default(self) -> bool {
        self == Self::default()
    }
}

/// `max_error` as an exact decimal fraction `num/den` (`d.ddde-k` or `0.000d`).
fn decimal_fraction(text: &str) -> Result<(u64, u64)> {
    let (mantissa, exp) = match text.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i32>().map_err(|_| "max_error exponent")?),
        None => (text, 0),
    };
    let (int, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    if int.is_empty() && frac.is_empty()
        || !int.bytes().chain(frac.bytes()).all(|b| b.is_ascii_digit())
    {
        return Err("max_error decimal".into());
    }
    let digits: String = format!("{int}{frac}");
    let num: u64 = digits.trim_start_matches('0').parse().unwrap_or(0);
    let scale = i64::from(exp) - frac.len() as i64;
    let (num, den) = if scale >= 0 {
        let up = 10u64.checked_pow(scale as u32).ok_or("max_error range")?;
        (num.checked_mul(up).ok_or("max_error range")?, 1)
    } else {
        (num, 10u64.checked_pow((-scale) as u32).ok_or("max_error range")?)
    };
    if num == 0 || num >= den {
        return Err("max_error range".into());
    }
    Ok((num, den))
}

/// Node options plus the design's phase leaf. A leaf that rewrites the taps'
/// rotations (`uniform`, `cma`) is a kick form, so it cannot sit beside an
/// explicit `kick_form`: the two would be two different circuits.
pub fn resolve_cfg(request: &Value) -> Result<(NodeCfg, LeafCfg)> {
    let mut cfg = parse_node_cfg(request)?;
    let mut leaf = LeafCfg::default();
    let Some(choice) = request.get("phase_leaf") else {
        return Ok((cfg, leaf));
    };
    let kicked = cfg.kick_form != KickForm::None;
    match choice["form"].as_str() {
        Some("uniform") if !kicked => cfg.kick_form = KickForm::B2u,
        Some("cma") if !kicked => {
            let mstar = match choice.get("max_leaf_bits") {
                None => 0,
                Some(v) => v
                    .as_u64()
                    .filter(|&m| m > 0)
                    .and_then(|m| u32::try_from(m).ok())
                    .ok_or("cma max_leaf_bits")?,
            };
            match choice.get("rest").and_then(Value::as_str) {
                Some("ross_selinger") => return Err("cma rest without a distinct method".into()),
                Some(_) if mstar == 0 => return Err("cma rest without a cutoff".into()),
                _ => {}
            }
            let text = choice["max_error"].as_str().ok_or("cma max_error")?;
            let (num, den) = decimal_fraction(text)?;
            // The walk's B2r accounting reserves 1/400 for rounding; a smaller
            // claim tightens it, a larger one is honoured by the 1/400 bound.
            if u128::from(num) * 400 < u128::from(den) {
                leaf.claim = (num, den);
            }
            cfg.kick_form = KickForm::B2r(mstar);
        }
        Some("signed_product") => leaf.signed = true,
        Some("uniform" | "cma") => return Err("phase leaf beside kick_form".into()),
        _ => return Err("unsupported full-board shave phase leaf".into()),
    }
    Ok((cfg, leaf))
}

/// For an already verified J5 request, cost unextended, unsigned AF rectangles
/// without the J5 strip decomposition. Honors node options on `request`.
pub fn unsigned(request: &Value, calls: &[(u32, u32, bool)]) -> Result<Vec<(u64, u64)>> {
    let (cfg, leaf) = resolve_cfg(request)?;
    if cfg.is_default() && leaf.is_default() {
        return legacy_shared::unsigned::unsigned(request, calls);
    }
    unsigned_with_leaf(request, calls, cfg, leaf)
}

/// Cost unextended, unsigned AF rectangles under an explicit `NodeCfg`.
pub fn unsigned_with_cfg(
    request: &Value,
    calls: &[(u32, u32, bool)],
    cfg: NodeCfg,
) -> Result<Vec<(u64, u64)>> {
    unsigned_with_leaf(request, calls, cfg, LeafCfg::default())
}

fn unsigned_with_leaf(
    request: &Value,
    calls: &[(u32, u32, bool)],
    cfg: NodeCfg,
    leaf: LeafCfg,
) -> Result<Vec<(u64, u64)>> {
    if cfg.is_default() && leaf.is_default() {
        return legacy_shared::unsigned::unsigned(request, calls);
    }
    if request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
    {
        return Err("unsigned AF requires shave bands".into());
    }
    if cfg.kick_form == KickForm::B3 {
        return Err("R:exclusive: adaptiveB3 is a standalone-board primitive".into());
    }
    let bands = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid band count")?
        .iter()
        .map(OptBand::parse)
        .collect::<Result<Vec<_>>>()?;
    match cfg.kick_form {
        KickForm::B2r(declared) => calls
            .iter()
            .map(|&(x, z, controlled)| {
                if x.min(z) == 0 || x.max(z) > WORK {
                    return Err("unsigned hybrid rectangle out of range".into());
                }
                let (w, g, _, counts, _) = choose_b2r(declared, b2r_claim(leaf, cfg).0, b2r_claim(leaf, cfg).1, |ms| {
                    let mut wlk = CfgWalk::new(
                        bands.clone(),
                        NodeCfg {
                            kick_form: KickForm::B2r(ms),
                            ..cfg
                        },
                    )
                    .with_signed_leaf(leaf.signed);
                    Ok((wlk.call_child(x, z, false, false, controlled, None)?, ()))
                })?;
                Ok((counts.kick_charge_b2r(w, g)?, 0))
            })
            .collect(),
        _ => {
            let mut walk = CfgWalk::new(bands, cfg).with_signed_leaf(leaf.signed);
            calls
                .iter()
                .map(|&(x, z, controlled)| {
                    if x.min(z) == 0 || x.max(z) > WORK {
                        return Err("unsigned hybrid rectangle out of range".into());
                    }
                    let counts = walk.call_child(x, z, false, false, controlled, None)?;
                    match cfg.kick_form {
                        KickForm::None => counts.charge(),
                        KickForm::B2u => {
                            let b = kick_b2_width(counts.kick_sites, cfg.delta)?;
                            Ok((counts.kick_charge_b2u(b)?, 0))
                        }
                        KickForm::B2r(_) | KickForm::B3 => unreachable!(),
                    }
                })
                .collect()
        }
    }
}

/// Clean qubits the widest adder of these unextended AF rectangles holds while
/// it runs: 0 for Cuccaro (the carry chain lives in the borrowed source bit),
/// the widest term's carries for Gidney (`borrow_primitive::term_adders`).
pub fn unsigned_need(request: &Value, calls: &[(u32, u32, bool)]) -> Result<u64> {
    let (cfg, leaf) = resolve_cfg(request)?;
    if !cfg.gidney && !leaf.signed {
        return Ok(0);
    }
    let bands = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid band count")?
        .iter()
        .map(OptBand::parse)
        .collect::<Result<Vec<_>>>()?;
    // The adders and leaf shells do not depend on how the taps are kicked.
    let mut walk = CfgWalk::new(bands, NodeCfg { kick_form: KickForm::None, ..cfg })
        .with_signed_leaf(leaf.signed);
    let mut need = 0u32;
    for &(x, z, controlled) in calls {
        if x.min(z) == 0 || x.max(z) > WORK {
            return Err("unsigned hybrid rectangle out of range".into());
        }
        let counts = walk.call_child(x, z, false, false, controlled, None)?;
        need = need.max(counts.adder_need.max(counts.leaf_need));
    }
    Ok(u64::from(need))
}

/// Arithmetic CT at a data, work or scratch site. Retain only the high t
/// bits, then grow the sign limb exactly as in the uncut J5 transform.
pub fn arithmetic_ct(request: &Value, width: u64, t: u64) -> Result<(u64, u64, u64)> {
    let (cfg, leaf) = resolve_cfg(request)?;
    if cfg.is_default() && leaf.is_default() {
        return arithmetic_ct_default(request, width, t);
    }
    arithmetic_ct_with_leaf(request, width, t, cfg, leaf)
}

fn arithmetic_ct_default(request: &Value, width: u64, t: u64) -> Result<(u64, u64, u64)> {
    if request["overflow"] != "shave" || !(2..=u64::from(SCRATCH)).contains(&width) || t == 0 {
        return Err("invalid J5 CT".into());
    }
    let bands = request["bands"]
        .as_array()
        .ok_or("bands")?
        .iter()
        .map(Band::parse)
        .collect::<Result<Vec<_>>>()?;
    let mut walk = Walk::new(bands);
    let mut levels = BTreeMap::from([(width as u32, 1u32)]);
    let mut total = Counts::default();
    let cutoff = t.min(width) as u32;
    while let Some((size, multiplicity)) = levels.pop_last() {
        if size < 2 {
            continue;
        }
        let (l, r) = (size / 2, size - size / 2);
        for child in [l, r] {
            *levels.entry(child).or_default() += multiplicity;
        }
        total.include(
            walk.product(l.min(cutoff) + 1, r.min(cutoff) + 1)?,
            multiplicity,
        )?;
    }
    let (base, rotations) = total.charge()?;
    Ok((base, rotations, 2))
}

/// Arithmetic CT under an explicit `NodeCfg`.
pub fn arithmetic_ct_with_cfg(
    request: &Value,
    width: u64,
    t: u64,
    cfg: NodeCfg,
) -> Result<(u64, u64, u64)> {
    arithmetic_ct_with_leaf(request, width, t, cfg, LeafCfg::default())
}

fn arithmetic_ct_with_leaf(
    request: &Value,
    width: u64,
    t: u64,
    cfg: NodeCfg,
    leaf: LeafCfg,
) -> Result<(u64, u64, u64)> {
    if cfg.is_default() && leaf.is_default() {
        return arithmetic_ct_default(request, width, t);
    }
    if request["overflow"] != "shave" || !(2..=u64::from(SCRATCH)).contains(&width) || t == 0 {
        return Err("invalid J5 CT".into());
    }
    if cfg.kick_form == KickForm::B3 {
        return Err("R:exclusive: adaptiveB3 is a standalone-board primitive".into());
    }
    let bands = request["bands"]
        .as_array()
        .ok_or("bands")?
        .iter()
        .map(OptBand::parse)
        .collect::<Result<Vec<_>>>()?;
    let eval_ct = |run_cfg: NodeCfg| -> Result<OptCounts> {
        let mut walk = CfgWalk::new(bands.clone(), run_cfg).with_signed_leaf(leaf.signed);
        let mut levels = BTreeMap::from([(width as u32, 1u32)]);
        let mut total = OptCounts::default();
        let cutoff = t.min(width) as u32;
        while let Some((size, multiplicity)) = levels.pop_last() {
            if size < 2 {
                continue;
            }
            let (l, r) = (size / 2, size - size / 2);
            for child in [l, r] {
                *levels.entry(child).or_default() += multiplicity;
            }
            let part = walk.product(l.min(cutoff) + 1, r.min(cutoff) + 1, true, true, false)?;
            total.include(&part, multiplicity)?;
        }
        Ok(total)
    };
    let workspace = 2 + u64::from(cfg.external_borrow);
    match cfg.kick_form {
        KickForm::None => {
            let total = eval_ct(cfg)?;
            let (base, rotations) = total.charge()?;
            let need = total.adder_need.max(total.leaf_need);
            Ok((base, rotations, workspace + u64::from(need)))
        }
        KickForm::B2u => {
            let total = eval_ct(cfg)?;
            let b = kick_b2_width(total.kick_sites, cfg.delta)?;
            let adder = u64::from(total.adder_need.max(total.leaf_need));
            Ok((total.kick_charge_b2u(b)?, 0, (workspace + adder).max(b - 3)))
        }
        KickForm::B2r(declared) => {
            let (w, g, _, total, _) = choose_b2r(declared, b2r_claim(leaf, cfg).0, b2r_claim(leaf, cfg).1, |ms| {
                Ok((
                    eval_ct(NodeCfg {
                        kick_form: KickForm::B2r(ms),
                        ..cfg
                    })?,
                    (),
                ))
            })?;
            let adder = u64::from(total.adder_need.max(total.leaf_need));
            Ok((total.kick_charge_b2r(w, g)?, 0, (workspace + adder).max(w - 2)))
        }
        KickForm::B3 => unreachable!(),
    }
}

/// The template's own arithmetic per exponent bit, by the adder law: one
/// (n+1)-bit and four scratch-width adds plus six scratch-width one-qubit
/// negations. Returns (base T over all rounds, the step's peak): Cuccaro's adds
/// fit under `unit + max(2, negation)` = 3; Gidney's widest add holds e-1 carries.
fn template(gidney: bool) -> (u64, u32) {
    use legacy_shared::census_product::{add_circuit, negate};
    let (data, data_anc) = add_circuit(u64::from(DATA) + 1, gidney);
    let (scratch, scratch_anc) = add_circuit(u64::from(SCRATCH), gidney);
    let units = data + 4 * scratch + 6 * negate(u64::from(SCRATCH));
    let peak = if gidney { 3.max(data_anc).max(scratch_anc) as u32 } else { 3 };
    (4 * u64::from(X) * units, peak)
}

/// Generate components before choosing a readout or any rotation methods.
/// `product` is the trusted B1.5 response bound to these exact request bytes.
/// Automatically applies any ancilla-free node options declared on `request`.
pub fn ledger(request: &Value, product: &Value) -> Result<Value> {
    ledger_at(request, product, None)
}

/// `ledger` at an explicit failure budget `delta = num/den` (`None` = 1e-2):
/// kick forms size their catalyst and B3 sites against it.
pub fn ledger_at(request: &Value, product: &Value, delta: Option<(u128, u128)>) -> Result<Value> {
    let (mut cfg, leaf) = resolve_cfg(request)?;
    if cfg.is_default() && leaf.is_default() {
        return ledger_default(request, product);
    }
    cfg.delta = delta;
    ledger_with_leaf(request, product, cfg, leaf)
}

fn verify_product_evidence(request: &Value, product: &Value) -> Result<()> {
    if request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
        || request.get("exact_widths").is_some_and(|v| v != true)
        || request.get("scratch_negation").is_some_and(|v| v != false)
        || request.get("sliced_add").is_some_and(|v| v != false)
    {
        return Err("requires J5 exact internal-borrow PP bands".into());
    }
    let mut evidence = request.clone();
    // The phase leaf is the design's selection, not part of the checked tables.
    if let Some(obj) = evidence.as_object_mut() {
        obj.remove("phase_leaf");
    }
    if product["overflow"] == "grow"
        && request["bands"].as_array().is_some_and(|bands| {
            !bands.is_empty()
                && bands
                    .iter()
                    .all(|b| b["threshold"].as_u64().is_some_and(|t| t > u64::from(DATA)))
        })
    {
        evidence["overflow"] = json!("grow");
    }
    let raw = serde_json::to_vec(&evidence).map_err(|e| e.to_string())?;
    if product["ok"] != true
        || product["state"] != "structural"
        || product["width"] != DATA
        || product["mode"] != "PhaseProduct"
        || product["overflow"] != evidence["overflow"]
        || product["tree"] != false
        || product["raw_sha256"] != format!("{:x}", Sha256::digest(raw))
    {
        return Err("missing or mismatched B1.5 product evidence".into());
    }
    Ok(())
}

fn ledger_default(request: &Value, product: &Value) -> Result<Value> {
    verify_product_evidence(request, product)?;
    let bands = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid band count")?
        .iter()
        .map(Band::parse)
        .collect::<Result<Vec<_>>>()?;
    let mut walk = Walk::new(bands);
    let mut body = Counts::default();
    let mut iqft = Counts::default();
    let mut parts = Vec::new();
    for (x, z, count, controlled) in [
        (DATA + 1, WORK + 1, X, true),
        (DATA + 2, WORK + 1, X, true),
        (WORK + 1, DATA + 2, X, false),
        (WORK + 1, SCRATCH + 1, 2 * X, false),
        (DATA + 1, 0, 2 * X, false),
        (WORK, 0, 2 * X, false),
        (X, 0, 1, false),
        (SCRATCH, 0, 4 * X, false),
    ] {
        let (site, cost) = if z == 0 {
            ("qft", walk.qft(x)?)
        } else {
            let squares = walk.strip(x - 1, z - 1)?;
            if controlled {
                ("balanced_cphase_product", squares.controlled()?)
            } else {
                ("balanced_phase_product", squares)
            }
        };
        let mut part = Counts::default();
        part.include(cost, count)?;
        if x == X && z == 0 {
            iqft = part;
        } else {
            body.include(part, 1)?;
        }
        let (base, rotations) = part.charge()?;
        parts.push(
            json!({"site":site,"xw":x,"zw":z,"count":count,"base":base,"rotations":rotations}),
        );
    }
    // Step 3/4 template arithmetic, as in 11D census: a data adder, four
    // scratch adders and six even-width one-qubit negations per exponent bit.
    let (own, _) = template(false);
    parts.push(json!({"site":"own","xw":null,"zw":null,"count":1,"base":own,"rotations":0}));
    let peaks = [0u32, 2, 2, 0, 3, 2, 0, 0];
    let extra = *peaks.iter().max().unwrap();
    let mut coherent = body;
    coherent.include(iqft, 1)?;
    let counters = |c: Counts| json!({"TOF":c.tof,"CNOT":c.cnot,"CP":c.cp,"CCP":c.ccp,"LIN":c.lin,"NL":c.leaves});
    Ok(json!({
        "base_registers":X + DATA + 1 + WORK + SCRATCH + 1,"phasePeaks":peaks,"iqft":6,
        "measured_extra":extra,"coherent_extra":extra.max(2),"iqft_extra":2,
        "widths":{"xW":X,"yW":DATA,"workW":WORK,"scratchW":SCRATCH},
        "circuit":"j5","borrow":"internal","currency":"lean","parts":parts,
        "body_counts":counters(body),"coherent_counts":counters(coherent),"iqft_counts":counters(iqft)
    }))
}

/// Generate a J5 component ledger with explicit ancilla-free node configuration:
/// supports `tap_merge` (U-4), `cnot_taps`, `external_borrow`, and `kick_form` (`b2u`/`b2r`/`b3`).
pub fn ledger_with_cfg(request: &Value, product: &Value, cfg: NodeCfg) -> Result<Value> {
    ledger_with_leaf(request, product, cfg, LeafCfg::default())
}

fn ledger_with_leaf(request: &Value, product: &Value, cfg: NodeCfg, leaf: LeafCfg) -> Result<Value> {
    if cfg.is_default() && leaf.is_default() {
        return ledger_default(request, product);
    }
    verify_product_evidence(request, product)?;
    let bands = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid band count")?
        .iter()
        .map(OptBand::parse)
        .collect::<Result<Vec<_>>>()?;

    type FullParts = Vec<(&'static str, u32, u32, u32, OptCounts)>;
    let eval_full = |run_cfg: NodeCfg| -> Result<(OptCounts, (OptCounts, OptCounts, FullParts))> {
        let mut walk = CfgWalk::new(bands.clone(), run_cfg).with_signed_leaf(leaf.signed);
        let mut body = OptCounts::default();
        let mut iqft = OptCounts::default();
        let mut raw_parts: FullParts = Vec::with_capacity(8);
        for (x, z, count, controlled) in [
            (DATA + 1, WORK + 1, X, true),
            (DATA + 2, WORK + 1, X, true),
            (WORK + 1, DATA + 2, X, false),
            (WORK + 1, SCRATCH + 1, 2 * X, false),
            (DATA + 1, 0, 2 * X, false),
            (WORK, 0, 2 * X, false),
            (X, 0, 1, false),
            (SCRATCH, 0, 4 * X, false),
        ] {
            let (site, cost) = if z == 0 {
                ("qft", walk.qft(x)?)
            } else {
                let squares = walk.strip(x - 1, z - 1, controlled)?;
                if controlled {
                    ("balanced_cphase_product", squares)
                } else {
                    ("balanced_phase_product", squares)
                }
            };
            let mut part = OptCounts::default();
            part.include(&cost, count)?;
            if x == X && z == 0 {
                iqft = part.clone();
            } else {
                body.include(&part, 1)?;
            }
            raw_parts.push((site, x, z, count, part));
        }
        let mut coherent = body.clone();
        coherent.include(&iqft, 1)?;
        Ok((coherent, (body, iqft, raw_parts)))
    };

    // Choose a single shared catalyst width if `kick_form` is active (exact choose_b2r).
    let (coherent, body, iqft, raw_parts, kick_meta, kick_carries, kick_catalyst, kick_b, kick_w, kick_g) =
        match cfg.kick_form {
            KickForm::None => {
                let (coherent, (body, iqft, raw_parts)) = eval_full(cfg)?;
                (coherent, body, iqft, raw_parts, Value::Null, 0u32, 0u32, 0u64, 0u64, 0u64)
            }
            KickForm::B2u => {
                let (coherent, (body, iqft, raw_parts)) = eval_full(cfg)?;
                let b = kick_b2_width(coherent.kick_sites, cfg.delta)?;
                let slots = (b - 3) as u32;
                let meta = json!({
                    "form": "b2u", "W": b, "catalyst": slots, "carries": slots,
                    "sites": coherent.kick_sites, "kick_ands": coherent.kick_ands
                });
                (coherent, body, iqft, raw_parts, meta, slots, slots, b, 0, 0)
            }
            KickForm::B2r(declared) => {
                // Full-board B2r share: 9/2000 (pool 1/200 minus prep 1/2000) when 0 RS rotations remain;
                // use conservative 1/400 (pool / 2) matching `choose_b2r`!
                let (w, g, ms, coherent, (body, iqft, raw_parts)) =
                    choose_b2r(declared, b2r_claim(leaf, cfg).0, b2r_claim(leaf, cfg).1, |ms| {
                        eval_full(NodeCfg {
                            kick_form: KickForm::B2r(ms),
                            ..cfg
                        })
                    })?;
                let carries = (w - 2) as u32;
                let reg_kicks: u128 = coherent.kick_regs.values().map(|&v| u128::from(v)).sum();
                let meta = json!({
                    "form": "b2r", "mstar": ms, "W": w, "g": g,
                    "catalyst": w, "carries": carries,
                    "sites": coherent.kick_sites,
                    "reg_kicks": reg_kicks.to_string(),
                    "distinct_reg_shapes": coherent.kick_regs.len()
                });
                (coherent, body, iqft, raw_parts, meta, carries, w as u32, 0, w, g)
            }
            KickForm::B3 => {
                // Adaptive B3: each kick site measures one probe qubit and resets it.
                // Its certified per-site loss bounds the run's sites (`B3_MAX_SITES`).
                let (coherent, (body, iqft, raw_parts)) = eval_full(cfg)?;
                let sites = coherent.kick_sites;
                let max_sites = b3_max_sites(cfg.delta);
                if u128::from(sites) > max_sites {
                    return Err(format!(
                        "kick_b3_atlas: {sites} kick sites; the B3 atlas certifies at most {max_sites} per run \
                         (1/225000000000 each, total within delta/2); required_ppb={}",
                        sites.div_ceil(225)
                    ));
                }
                let meta = json!({
                    "form": "b3", "sites": sites, "probe_qubits": 1,
                    "per_site_expected_T": format!("{B3_SITE_T_NUM}/{B3_SITE_T_DEN}"),
                    "t_kind": "expected_adaptive", "atlas_max_sites": max_sites.to_string(),
                    "site_allowance_ppb": sites.div_ceil(225)
                });
                (coherent, body, iqft, raw_parts, meta, 1, 0, 0, 0, 0)
            }
        };

    let mut parts = Vec::with_capacity(9);
    for (site, x, z, count, part) in &raw_parts {
        let (base, rotations) = match cfg.kick_form {
            KickForm::None => part.charge()?,
            KickForm::B2u => (part.kick_charge_b2u(kick_b)?, 0),
            KickForm::B2r(_) => (part.kick_charge_b2r(kick_w, kick_g)?, 0),
            KickForm::B3 => (part.kick_charge_b3()?, 0),
        };
        parts.push(json!({"site":site,"xw":x,"zw":z,"count":count,"base":base,"rotations":rotations}));
    }
    let (own, own_peak) = template(cfg.gidney);
    parts.push(json!({"site":"own","xw":null,"zw":null,"count":1,"base":own,"rotations":0}));

    let dirty = u32::from(cfg.external_borrow);
    // A Gidney adder's carries are live only while it runs; each product or
    // Fourier phase holds at most the widest one (0 for Cuccaro).
    // A signed-product leaf shell holds its own clean ancillas while it runs.
    let adder = raw_parts
        .iter()
        .map(|p| p.4.adder_need.max(p.4.leaf_need))
        .max()
        .unwrap_or(0);
    let peaks = [
        kick_carries + dirty + adder,
        2 + kick_carries + dirty + adder,
        2 + kick_carries + dirty + adder,
        kick_carries + dirty + adder,
        own_peak,
        2 + kick_carries + dirty + adder,
        kick_carries + dirty + adder,
        kick_carries + dirty + adder,
    ];
    let extra = *peaks.iter().max().unwrap();
    let iqft_extra = 2 + kick_carries + dirty + iqft.adder_need.max(iqft.leaf_need);
    let counters = |c: &OptCounts| {
        json!({
            "TOF": c.tof, "CNOT": c.cnot, "CP": c.cp, "CCP": c.ccp,
            "LIN": c.lin, "NL": c.leaves,
            "SITE": c.kick_sites, "KICK_AND": c.kick_ands
        })
    };
    let mut out = json!({
        "base_registers": X + DATA + 1 + WORK + SCRATCH + 1,
        "phasePeaks": peaks,
        "iqft": 6,
        "measured_extra": extra + kick_catalyst,
        "coherent_extra": extra.max(iqft_extra) + kick_catalyst,
        "iqft_extra": iqft_extra,
        "widths": {"xW": X, "yW": DATA, "workW": WORK, "scratchW": SCRATCH},
        "circuit": "j5",
        "borrow": if cfg.external_borrow { "external" } else { "internal" },
        "currency": "lean",
        "node_options": node_cfg_json(cfg),
        "parts": parts,
        "body_counts": counters(&body),
        "coherent_counts": counters(&coherent),
        "iqft_counts": counters(&iqft)
    });
    if !kick_meta.is_null() {
        out["kick"] = kick_meta;
    }
    if let Some(choice) = request.get("phase_leaf") {
        out["phase_leaf"] = json!({"selection": choice, "signed_leaf": leaf.signed,
            "b2r_claim": format!("{}/{}", leaf.claim.0, leaf.claim.1)});
    }
    Ok(out)
}

/// Price a standalone PP or PTP ancilla-free request under explicit `NodeCfg`.
pub fn price_product_with_cfg(request: &Value, cfg: NodeCfg) -> Result<Value> {
    let mut patched = request.clone();
    let obj = patched
        .as_object_mut()
        .ok_or("request must be a JSON object")?;
    obj.insert("overflow".into(), json!("shave"));
    if cfg.tap_merge {
        obj.insert("tap_merge".into(), json!(true));
    }
    if cfg.cnot_taps {
        obj.insert("cnot_taps".into(), json!(true));
    }
    if cfg.external_borrow {
        obj.insert("external_borrow".into(), json!(true));
    }
    match cfg.kick_form {
        KickForm::None => {}
        KickForm::B2u => {
            obj.insert("kick_form".into(), json!("b2u"));
        }
        KickForm::B2r(m) => {
            obj.insert(
                "kick_form".into(),
                json!({"form": "b2r", "mstar": m}),
            );
        }
        KickForm::B3 => {
            obj.insert("kick_form".into(), json!("b3"));
        }
    }
    if cfg.gidney {
        obj.insert("adder".into(), json!("gidney"));
    }
    let bytes = serde_json::to_vec(&patched).map_err(|e| e.to_string())?;
    let reply = forshor_product::Session::default().check(&bytes);
    if reply["ok"] != true {
        return Err(format!("product rejected: {}", reply["reason"]));
    }
    Ok(reply)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pp_k2_request() -> Value {
        json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 14,
                "k": 2,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [
                    [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                    [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                    [3, 0, 1, 1, 0]
                ]
            }],
            "exact_widths": true,
            "overflow": "shave",
            "scratch_negation": false
        })
    }

    #[test]
    fn all_four_node_options_on_ledger_ct_and_unsigned() {
        let base_req = pp_k2_request();
        let base_bytes = serde_json::to_vec(&base_req).unwrap();
        let base_prod = forshor_product::Session::default().check(&base_bytes);
        assert_eq!(base_prod["ok"], true);

        let default_ledger = ledger(&base_req, &base_prod).expect("default ledger");
        assert_eq!(default_ledger["borrow"], "internal");
        let default_cp = default_ledger["coherent_counts"]["CP"].as_u64().unwrap();
        let default_ccp = default_ledger["coherent_counts"]["CCP"].as_u64().unwrap();
        let default_lin = default_ledger["coherent_counts"]["LIN"].as_u64().unwrap();
        assert!(default_ccp > 0);

        // 1. tap_merge (U-4) strictly reduces CP + CCP + LIN compared to unmerged!
        let cfg_merge = NodeCfg {
            tap_merge: true,
            ..NodeCfg::default()
        };
        let merged = ledger_with_cfg(&base_req, &base_prod, cfg_merge).expect("tap_merge");
        assert_eq!(merged["node_options"]["tap_merge"], true);
        let merged_cp = merged["coherent_counts"]["CP"].as_u64().unwrap();
        assert!(merged_cp < default_cp, "U-4 merge should reduce CP ({merged_cp} vs {default_cp})");

        // 2. cnot_taps eliminates ALL CCP gates!
        let cfg_cnot = NodeCfg {
            cnot_taps: true,
            ..NodeCfg::default()
        };
        let cnot = ledger_with_cfg(&base_req, &base_prod, cfg_cnot).expect("cnot_taps");
        assert_eq!(cnot["node_options"]["cnot_taps"], true);
        assert_eq!(cnot["coherent_counts"]["CCP"], 0, "cnot_taps must eliminate all CCP");
        assert!(cnot["coherent_counts"]["CP"].as_u64().unwrap() > default_cp);

        // 3. external_borrow switches borrow mode and avoids losing destination top bit.
        let cfg_ext = NodeCfg {
            external_borrow: true,
            ..NodeCfg::default()
        };
        let ext = ledger_with_cfg(&base_req, &base_prod, cfg_ext).expect("external_borrow");
        assert_eq!(ext["borrow"], "external");
        assert_eq!(ext["node_options"]["external_borrow"], true);

        // 4. kick_form (b2u / b2r / b3) replaces tap blocks with CNOT-conjugated kicks.
        let cfg_b2u = NodeCfg {
            kick_form: KickForm::B2u,
            ..NodeCfg::default()
        };
        let b2u = ledger_with_cfg(&base_req, &base_prod, cfg_b2u).expect("kick_form b2u");
        assert_eq!(b2u["node_options"]["kick_form"], "b2u");
        assert_eq!(b2u["kick"]["form"], "b2u");
        assert!(b2u["kick"]["W"].as_u64().unwrap() >= 4);

        // Fundamental AF-B2u invariant: for uncontrolled B2u, SITE == CP + LIN.
        let bands: Vec<OptBand> = base_req["bands"]
            .as_array()
            .unwrap()
            .iter()
            .map(OptBand::parse)
            .collect::<Result<Vec<_>>>()
            .unwrap();
        let mut w_plain = CfgWalk::new(bands.clone(), NodeCfg::default());
        let plain_sq = w_plain.product(64, 64, true, true, false).unwrap();
        let mut w_kick = CfgWalk::new(bands, cfg_b2u);
        let kick_sq = w_kick.product(64, 64, true, true, false).unwrap();
        assert_eq!(
            kick_sq.kick_sites,
            plain_sq.cp + plain_sq.lin,
            "AF-B2u identity SITE == CP + LIN violated"
        );
        // Verify B2r uses exact choose_b2r + G_of(m, signed, g),
        // and B3 is refused on full board (R:exclusive).
        assert!(default_lin > 0);
        let b2r = ledger_with_cfg(
            &base_req,
            &base_prod,
            NodeCfg {
                kick_form: KickForm::B2r(14),
                ..NodeCfg::default()
            },
        )
        .expect("b2r");
        assert!(b2r["kick"]["W"].as_u64().unwrap() >= 40);
        assert!(b2r["kick"]["g"].as_u64().unwrap() <= 4);
        let b2r_sum_base: u64 = b2r["parts"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| p["base"].as_u64().unwrap())
            .sum();
        assert!(
            b2r_sum_base > 10_000_000_000_000,
            "B2r full-board undercount: {b2r_sum_base}"
        );

        // Full-board B3 MUST be refused (R:exclusive standalone-board primitive).
        assert!(ledger_with_cfg(
            &base_req,
            &base_prod,
            NodeCfg {
                kick_form: KickForm::B3,
                ..NodeCfg::default()
            },
        )
        .is_err());
        assert!(arithmetic_ct_with_cfg(
            &base_req,
            2347,
            40,
            NodeCfg {
                kick_form: KickForm::B3,
                ..NodeCfg::default()
            },
        )
        .is_err());
        assert!(unsigned_with_cfg(
            &base_req,
            &[(64, 64, false)],
            NodeCfg {
                kick_form: KickForm::B3,
                ..NodeCfg::default()
            },
        )
        .is_err());

        // Standalone B3 via price_product_with_cfg succeeds when SITE <= 1_125_000_000.
        let prod_b3 = price_product_with_cfg(
            &base_req,
            NodeCfg {
                kick_form: KickForm::B3,
                ..NodeCfg::default()
            },
        )
        .expect("standalone B3");
        assert_eq!(prod_b3["resources"]["Q"], 4097);
        assert_eq!(prod_b3["resources"]["T_kind"], "EXPECTED");

        let ct_ext = arithmetic_ct_with_cfg(&base_req, 2347, 40, cfg_ext).expect("ct external");
        assert_eq!(ct_ext.2, 3);
        let uns = unsigned_with_cfg(&base_req, &[(64, 64, true), (64, 32, false)], cfg_cnot)
            .expect("unsigned cnot");
        assert_eq!(uns.len(), 2);

        // Verify kick_b2_width and choose_b2r lift cleanly beyond 64 bits (to <= 256) with zero shift overflow.
        let b_big = kick_b2_width(u64::MAX, None).expect("kick_b2_width > 64");
        assert!(b_big > 64 && b_big <= 256, "expected 64 < b <= 256, got b={b_big}");
        let mut big_counts = OptCounts::default();
        big_counts.kick_sites = 1u64 << 50;
        let (w_big, _, _, _, _) = choose_b2r(8, 1, 1_000_000_000_000, |_| Ok((big_counts.clone(), ())))
            .expect("choose_b2r > 64");
        assert!(w_big > 64 && w_big <= 256, "expected 64 < w <= 256, got w={w_big}");

        // Request-field parsing (`tap_merge`, `cnot_taps`, `external_borrow`, `kick_form`) works automatically!
        let mut req_with_opts = base_req.clone();
        req_with_opts["tap_merge"] = json!(true);
        req_with_opts["cnot_taps"] = json!(true);
        let prod_opts = forshor_product::Session::default()
            .check(&serde_json::to_vec(&req_with_opts).unwrap());
        assert_eq!(prod_opts["ok"], true);
        let auto_ledger = ledger(&req_with_opts, &prod_opts).expect("auto-parsed node opts");
        assert_eq!(auto_ledger["node_options"]["tap_merge"], true);
        assert_eq!(auto_ledger["node_options"]["cnot_taps"], true);

        let prod_via_api = price_product_with_cfg(&base_req, cfg_b2u).expect("price_product_with_cfg");
        assert_eq!(prod_via_api["ok"], true);
        assert_eq!(prod_via_api["resources"]["kick"]["form"], "b2u");

        // Strict kick_form object validation rejects unknown keys and mstar on non-b2r.
        for bad in [
            json!({"kick_form": {"form": "b2r", "mstar": 14, "bogus": 999}}),
            json!({"kick_form": {"form": "b2u", "mstar": "garbage"}}),
            json!({"kick_form": {"form": "b2u", "mstar": 14}}),
            json!({"kick_form": {"form": "b3", "mstar": 0}}),
            json!({"kick_form": {"form": "none", "mstar": 1}}),
        ] {
            assert!(
                parse_node_cfg(&bad).is_err(),
                "fail-open kick_form accepted: {bad}"
            );
        }
    }
}
