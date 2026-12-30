//! #397 shave_provider._shave_coherent, J5 only, plus ancilla-free node options
//! (`tap_merge`, `cnot_taps`, `external_borrow`, `kick_form`).
//! The B1.5 caller checks the submitted matrices. The AF program uses their ordered points, not their ops.
#![forbid(unsafe_code)]

pub mod kscopes;
mod options;

pub use forshor_product::{AfNodeCfg as NodeCfg, KickForm};
use forshor_schema::geometry::OrderFindingGeometry;
use forshor_schema::PricedAdder;
pub use kscopes::{kscopes_of_decl, Board, ShaveKick};
use legacy_shared::unsigned::{Band, Counts, Walk};
use num_traits::Zero;
use options::{choose_b2r, kick_b2_width, kick_b2_width_share, node_cfg_json, CfgWalk, OptBand, OptCounts};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, String>;

// #397 PolicyShorCore at HERO_N. All sites are repeated per exponent bit
// except the final inverse transform. Only the comparator needs +3 qubits.
/// The template's register widths at modulus width `n`.
struct Dims32 {
    x: u32,
    data: u32,
    work: u32,
    scratch: u32,
}

impl Dims32 {
    fn new(geo: &OrderFindingGeometry) -> Self {
        let narrow = |v: u64| u32::try_from(v).expect("register width within the supported range");
        Self {
            x: narrow(geo.x_w),
            data: geo.n,
            work: narrow(geo.work_w),
            scratch: narrow(geo.scratch_w),
        }
    }
}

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
    let adder = PricedAdder::priced(obj.get("adder")).ok_or("invalid adder")?;
    Ok(NodeCfg {
        tap_merge,
        cnot_taps,
        external_borrow,
        kick_form,
        adder,
        delta: None,
        claim: None,
    })
}

// The adaptive-B3 kick sites' expected T and certified loss are the standalone
// atlas descriptor's (`native_synthesis::b3_standalone`); a run's sites must
// keep their summed loss within delta/2 (`b3_max_sites` gives the bound at any delta).

/// The most adaptive-B3 kick sites whose certified losses fit delta/2 under `atlas`.
pub fn b3_max_sites_for(delta: Option<(u128, u128)>, atlas: &b3_atlas::Atlas) -> u128 {
    let (dn, dd) = delta.unwrap_or((1, 100));
    let w = native_synthesis::BudgetRule::ACTIVE
        .weight(native_synthesis::ErrorUnit::HalfDiamond);
    let num = num_bigint::BigUint::from(atlas.allowance_den) * dn * w.den;
    let den = num_bigint::BigUint::from(dd) * 2u32 * w.num;
    if num.is_zero() {
        return 0;
    }
    let max_big = (&num + &den - 1u32) / &den - 1u32;
    max_big.try_into().unwrap_or(u128::MAX)
}

/// The most adaptive-B3 kick sites whose certified losses fit delta/2 on the standalone atlas.
pub fn b3_max_sites(delta: Option<(u128, u128)>) -> u128 {
    b3_max_sites_for(delta, native_synthesis::b3_standalone())
}

/// Select the adaptive-B3 atlas for `sites` kick sites at `delta` under `requested`.
pub fn select_run_b3_atlas(
    sites: u64,
    delta: Option<(u128, u128)>,
    requested: native_synthesis::AtlasRequest,
) -> Result<&'static b3_atlas::Atlas> {
    let fits = |a: &b3_atlas::Atlas| -> bool { u128::from(sites) <= b3_max_sites_for(delta, a) };
    match requested {
        native_synthesis::AtlasRequest::Auto => {
            for a in &b3_atlas::ATLASES {
                if fits(a) {
                    return Ok(a);
                }
            }
            let a = native_synthesis::b3_standalone();
            let max_sites = b3_max_sites_for(delta, a);
            Err(native_synthesis::b3_refusal_text(sites, &max_sites, a))
        }
        native_synthesis::AtlasRequest::Fixed(id) => {
            let a = native_synthesis::atlas_by_id(id);
            if fits(a) {
                return Ok(a);
            }
            let max_sites = b3_max_sites_for(delta, a);
            Err(native_synthesis::b3_refusal_text(sites, &max_sites, a))
        }
    }
}

/// The two shares of the run's failure budget a kick form spends: the
/// gradient's rounding loss, and the loss of the rotations that prepare the
/// catalyst. A design with nothing else declared splits its rotation pool
/// (delta/2) in half, as the product boards do (delta/4 each); a design that
/// has already claimed part of the pool, or that still has rotations to
/// synthesise, passes what is actually left instead.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KickShares {
    pub rounding: (num_bigint::BigUint, num_bigint::BigUint),
    pub prep: (num_bigint::BigUint, num_bigint::BigUint),
}

impl KickShares {
    /// delta/4 for rounding and delta/4 for preparation.
    pub fn quarters(delta: Option<(u128, u128)>) -> Self {
        let (dn, dd) = delta.unwrap_or((1, 100));
        let quarter = (
            num_bigint::BigUint::from(dn),
            num_bigint::BigUint::from(dd) * 4u32,
        );
        Self { rounding: quarter.clone(), prep: quarter }
    }
}

/// The largest binary64 at or below `num / den` for arbitrary magnitudes.
fn ratio_f64(num: &num_bigint::BigUint, den: &num_bigint::BigUint) -> Result<f64> {
    use num_traits::ToPrimitive;
    if num.is_zero() || den.is_zero() || num >= den {
        return Err("invalid kick share".into());
    }
    let mut exponent = den.bits() - num.bits();
    if (num << exponent) < *den {
        exponent += 1;
    }
    if exponent > 1022 {
        return Err("kick share below binary64 range".into());
    }
    let significand = ((num << (exponent + 52)) / den)
        .to_u64()
        .ok_or("kick share range")?;
    Ok(f64::from_bits(
        ((1023 - exponent) << 52) | (significand - (1u64 << 52)),
    ))
}

/// One shared kick catalyst for a whole design. Every path that kicks
/// (the J5 walk, an arithmeticCT driver, the hybrid's unsigned rectangles)
/// charges its sites at this one gradient, chosen once from the design-wide
/// census, so all their rounding losses together fit the one delta/4 share
/// instead of each path claiming delta/4 for itself.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum KickWidth {
    /// No kick form: ordinary rotations.
    #[default]
    None,
    /// Uniform B2 kicks on a `b`-bit gradient (`b - 3` catalyst slots).
    B2u { b: u64 },
    /// Catalytic register kicks on a `w`-bit gradient, `g` guard bits,
    /// register cutoff `mstar`.
    B2r { w: u64, g: u64, mstar: u32 },
    /// Adaptive B3 probes: no gradient, one probe qubit.
    B3,
}

impl KickWidth {
    /// The catalyst qubits this gradient keeps resident, and the clean
    /// carries its gradient add holds: `(catalyst, carries)`.
    pub fn resident(self) -> (u32, u32) {
        match self {
            KickWidth::None => b2u_kick::b2u_resident(0, false),
            KickWidth::B2u { b } => b2u_kick::b2u_resident(b as u32, true),
            KickWidth::B2r { w, .. } => (w as u32, (w - 2) as u32),
            KickWidth::B3 => (0, 1),
        }
    }

    /// Ross-Selinger T to prepare the catalyst once, rounded up: its
    /// `slots` gradient rotations share the preparation budget, exactly as
    /// the product boards charge the same catalyst
    /// (`forshor_product::kick_prep_rate`).
    pub fn prep_t(self, shares: &KickShares) -> Result<u64> {
        let slots = match self {
            KickWidth::None | KickWidth::B3 => return Ok(0),
            KickWidth::B2u { b } => b.saturating_sub(3),
            KickWidth::B2r { w, .. } => w.saturating_sub(3),
        };
        if slots == 0 {
            return Ok(1);
        }
        let share = ratio_f64(&shares.prep.0, &shares.prep.1)?;
        let rate = (3.075 * ((slots as f64) / share).log2() + 0.86).max(1.0);
        let t = (slots as f64) * rate + 1.0;
        if !t.is_finite() || t < 0.0 || t > 9e15 {
            return Err("kick preparation range".into());
        }
        Ok(t.ceil() as u64)
    }

}

/// A share of the run's failure budget as an exact fraction.
fn share_text(share: &(num_bigint::BigUint, num_bigint::BigUint)) -> String {
    format!("{}/{}", share.0, share.1)
}

/// Charge one part's census at the design's shared catalyst.
fn charge_shared(counts: &OptCounts, width: KickWidth) -> Result<(u64, u64)> {
    charge_shared_with(counts, width, &b3_atlas::ATLASES[0])
}

fn charge_shared_with(
    counts: &OptCounts,
    width: KickWidth,
    b3_atlas: &b3_atlas::Atlas,
) -> Result<(u64, u64)> {
    match width {
        KickWidth::None => counts.charge(),
        KickWidth::B2u { b } => Ok((counts.kick_charge_b2u(b)?, 0)),
        KickWidth::B2r { w, g, .. } => Ok((counts.kick_charge_b2r(w, g)?, 0)),
        KickWidth::B3 => Ok((counts.kick_charge_b3_with(b3_atlas)?, 0)),
    }
}

/// Choose the one gradient a whole design kicks on. `census` returns the
/// design-wide census (every path's sites and registers, with multiplicity)
/// under a given node configuration, so the width that is chosen bounds the
/// rounding of all of them together.
pub fn shared_width(
    cfg: NodeCfg,
    leaf: LeafCfg,
    shares: &KickShares,
    mut census: impl FnMut(NodeCfg) -> Result<OptCounts>,
) -> Result<KickWidth> {
    match cfg.kick_form {
        KickForm::None => Ok(KickWidth::None),
        KickForm::B2u => {
            let total = census(cfg)?;
            Ok(KickWidth::B2u {
                b: kick_b2_width_share(total.kick_sites, &shares.rounding.0, &shares.rounding.1)?,
            })
        }
        KickForm::B2r(declared) => {
            let (claim_n, claim_d) = b2r_claim(leaf, shares);
            let (w, g, mstar, _, ()) = choose_b2r(declared, claim_n, claim_d, |ms| {
                Ok((census(NodeCfg { kick_form: KickForm::B2r(ms), ..cfg })?, ()))
            })?;
            Ok(KickWidth::B2r { w, g, mstar })
        }
        KickForm::B3 => {
            let total = census(cfg)?;
            let sites = total.kick_sites;
            let _ = select_run_b3_atlas(sites, cfg.delta, leaf.b3_atlas)?;
            Ok(KickWidth::B3)
        }
    }
}

/// The B2r rounding claim: the leaf's own claim, tightened to the design's
/// rounding share when that is smaller (1/400 at delta = 1e-2 with nothing
/// else declared).
fn b2r_claim(leaf: LeafCfg, shares: &KickShares) -> (num_bigint::BigUint, num_bigint::BigUint) {
    let (rn, rd) = (shares.rounding.0.clone(), shares.rounding.1.clone());
    let (ln, ld) = (
        num_bigint::BigUint::from(leaf.claim.0),
        num_bigint::BigUint::from(leaf.claim.1),
    );
    // ln/ld <= rn/rd  <=>  ln * rd <= rn * ld (exact)
    if &ln * &rd <= &rn * &ld {
        (ln, ld)
    } else {
        (rn, rd)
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
    /// Catalytic phase steps of the design (`phase_steps`), in the walk's
    /// part order (Step 1, Step 5, Step 2, Step 4): each one's products are
    /// AF-B2r register kicks at its `max_leaf_bits` (0: the automatic
    /// threshold `mstar_for(W, g)`), on the run's one gradient.
    pub steps: [Option<u32>; 4],
    /// Requested B3 atlas (`Fixed(Standalone)` when raw `kick_form: "b3"`,
    /// `Auto` or explicit `Fixed(...)` when `submitted_primitive` is `adaptive-b3`).
    pub b3_atlas: native_synthesis::AtlasRequest,
}

impl Default for LeafCfg {
    fn default() -> Self {
        Self {
            signed: false,
            claim: (1, 400),
            steps: [None; 4],
            b3_atlas: native_synthesis::AtlasRequest::Fixed(b3_atlas::AtlasId::Standalone),
        }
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
/// The form a part no catalytic step sets keeps beside one: no form stays
/// plain, B2u is B2r with its cutoff above every register (the same sites
/// on the run's one B2r gradient), and an automatic B2r cutoff is the
/// gradient's (`auto`).
fn form_beside_steps(declared: KickForm, auto: u32) -> KickForm {
    match declared {
        KickForm::B2u => KickForm::B2r(u32::MAX),
        KickForm::B2r(0) => KickForm::B2r(auto),
        other => other,
    }
}

/// The walk parts a catalytic phase step sets, in `LeafCfg::steps` order.
pub const STEP_PARTS: [&str; 4] = ["step1", "step5", "step2", "step4"];

/// Read the design's catalytic phase steps (`phase_steps`: `{"stepN":
/// {"max_error", "max_leaf_bits"?}}`) into `leaf`: each step's register
/// cutoff, and its ceiling as a bound on the one B2r rounding claim.
fn resolve_steps(request: &Value, leaf: &mut LeafCfg) -> Result<()> {
    let Some(steps) = request.get("phase_steps") else {
        return Ok(());
    };
    let steps = steps.as_object().filter(|m| !m.is_empty()).ok_or("phase_steps")?;
    for (key, step) in steps {
        let index = STEP_PARTS
            .iter()
            .position(|s| s == key)
            .ok_or_else(|| format!("unknown phase step {key}"))?;
        if step
            .as_object()
            .is_none_or(|m| m.keys().any(|k| k != "max_error" && k != "max_leaf_bits"))
        {
            return Err(format!("phase step {key} fields"));
        }
        let mstar = match step.get("max_leaf_bits") {
            None => 0,
            Some(v) => v
                .as_u64()
                .filter(|&m| m > 0)
                .and_then(|m| u32::try_from(m).ok())
                .ok_or("phase step max_leaf_bits")?,
        };
        let text = step["max_error"].as_str().ok_or("phase step max_error")?;
        let (num, den) = decimal_fraction(text)?;
        if num == 0 {
            return Err("phase step max_error".into());
        }
        // The smaller of the declared ceilings bounds the rounding claim.
        if u128::from(num) * u128::from(leaf.claim.1) < u128::from(leaf.claim.0) * u128::from(den) {
            leaf.claim = (num, den);
        }
        leaf.steps[index] = Some(mstar);
    }
    Ok(())
}

pub fn resolve_cfg(request: &Value) -> Result<(NodeCfg, LeafCfg)> {
    let mut cfg = parse_node_cfg(request)?;
    let mut leaf = LeafCfg::default();
    if let Some(atlas_val) = request.get("b3_atlas") {
        leaf.b3_atlas = native_synthesis::AtlasRequest::parse_opt(Some(atlas_val))?;
    }
    resolve_steps(request, &mut leaf)?;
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
            if u128::from(num) * u128::from(leaf.claim.1) < u128::from(leaf.claim.0) * u128::from(den) {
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

/// The census of unextended, unsigned AF rectangles, each weighted by how
/// many times the design calls it, for a design-wide kick budget.
pub fn unsigned_census(
    request: &Value, geo: &OrderFindingGeometry,
    calls: &[(u32, u32, bool, u32)],
    cfg: NodeCfg,
    leaf: LeafCfg) -> Result<OptCounts> {
    let d = &Dims32::new(geo);
    let bands = opt_bands(request)?;
    let mut walk = CfgWalk::new(bands, cfg).with_signed_leaf(leaf.signed);
    let mut total = OptCounts::default();
    for &(x, z, controlled, copies) in calls {
        if x.min(z) == 0 || x.max(z) > d.work {
            return Err("unsigned hybrid rectangle out of range".into());
        }
        let part = walk.call_child(x, z, false, false, controlled, None)?;
        total.include(&part, copies)?;
    }
    Ok(total)
}

/// Cost unextended, unsigned AF rectangles on the design's shared catalyst
/// (`shared_width`), at the run's delta.
pub fn unsigned_shared(
    request: &Value, geo: &OrderFindingGeometry,
    calls: &[(u32, u32, bool)],
    delta: Option<(u128, u128)>,
    shared: KickWidth) -> Result<Vec<(u64, u64)>> {
    let d = &Dims32::new(geo);
    let (mut cfg, leaf) = resolve_cfg(request)?;
    cfg.delta = delta;
    if cfg.is_default() && leaf.is_default() {
        return legacy_shared::unsigned::unsigned(request, geo, calls);
    }
    if request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
    {
        return Err("unsigned AF requires shave bands".into());
    }
    if cfg.kick_form == KickForm::B3 && shared != KickWidth::B3 {
        return Err("adaptive B3 kicks need the shared B3 width".into());
    }
    let run_cfg = match shared {
        KickWidth::B2r { mstar, .. } => NodeCfg { kick_form: KickForm::B2r(mstar), ..cfg },
        _ => cfg,
    };
    let bands = opt_bands(request)?;
    let mut walk = CfgWalk::new(bands, run_cfg).with_signed_leaf(leaf.signed);
    let raw_counts = calls
        .iter()
        .map(|&(x, z, controlled)| {
            if x.min(z) == 0 || x.max(z) > d.work {
                return Err("unsigned hybrid rectangle out of range".into());
            }
            walk.call_child(x, z, false, false, controlled, None)
        })
        .collect::<Result<Vec<_>>>()?;
    let b3_atlas_ref = match leaf.b3_atlas {
        native_synthesis::AtlasRequest::Fixed(id) => native_synthesis::atlas_by_id(id),
        native_synthesis::AtlasRequest::Auto => {
            let sites: u64 = raw_counts
                .iter()
                .map(|c| c.kick_sites.saturating_mul(u64::from(d.x)))
                .sum();
            select_run_b3_atlas(sites, delta, leaf.b3_atlas)?
        }
    };
    raw_counts
        .iter()
        .map(|counts| charge_shared_with(counts, shared, b3_atlas_ref))
        .collect()
}

/// For an already verified J5 request, cost unextended, unsigned AF rectangles
/// without the J5 strip decomposition. Honors node options on `request`.
pub fn unsigned(request: &Value, geo: &OrderFindingGeometry, calls: &[(u32, u32, bool)]) -> Result<Vec<(u64, u64)>> {
    let (cfg, leaf) = resolve_cfg(request)?;
    if cfg.is_default() && leaf.is_default() {
        return legacy_shared::unsigned::unsigned(request, geo, calls);
    }
    unsigned_with_leaf(request, geo, calls, cfg, leaf)
}

/// Cost unextended, unsigned AF rectangles under an explicit `NodeCfg`.
pub fn unsigned_with_cfg(
    request: &Value, geo: &OrderFindingGeometry,
    calls: &[(u32, u32, bool)],
    cfg: NodeCfg) -> Result<Vec<(u64, u64)>> {
    unsigned_with_leaf(request, geo, calls, cfg, LeafCfg::default())
}

fn unsigned_with_leaf(
    request: &Value, geo: &OrderFindingGeometry,
    calls: &[(u32, u32, bool)],
    cfg: NodeCfg,
    leaf: LeafCfg) -> Result<Vec<(u64, u64)>> {
    let d = &Dims32::new(geo);
    if cfg.is_default() && leaf.is_default() {
        return legacy_shared::unsigned::unsigned(request, geo, calls);
    }
    if request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
    {
        return Err("unsigned AF requires shave bands".into());
    }
    if cfg.kick_form == KickForm::B3 {
        return Err("adaptive B3 kicks need the shared B3 width".into());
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
                if x.min(z) == 0 || x.max(z) > d.work {
                    return Err("unsigned hybrid rectangle out of range".into());
                }
                let claim = b2r_claim(leaf, &KickShares::quarters(cfg.delta));
                let (w, g, _, counts, _) = choose_b2r(declared, claim.0, claim.1, |ms| {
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
                    if x.min(z) == 0 || x.max(z) > d.work {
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
/// it runs: 1 for Cuccaro when any term adder runs (the 4 T dirty-target
/// Toffoli clean helper), the widest term's carries for Gidney
/// (`borrow_primitive::term_adders`).
pub fn unsigned_need(request: &Value, geo: &OrderFindingGeometry, calls: &[(u32, u32, bool)]) -> Result<u64> {
    let d = &Dims32::new(geo);
    let (cfg, leaf) = resolve_cfg(request)?;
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
        if x.min(z) == 0 || x.max(z) > d.work {
            return Err("unsigned hybrid rectangle out of range".into());
        }
        let counts = walk.call_child(x, z, false, false, controlled, None)?;
        need = need.max(counts.adder_need.max(counts.leaf_need));
    }
    Ok(u64::from(need))
}

/// Arithmetic CT at a data, work or scratch site. Retain only the high t
/// bits, then grow the sign limb exactly as in the uncut J5 transform.
pub fn arithmetic_ct(request: &Value, geo: &OrderFindingGeometry, width: u64, t: u64) -> Result<(u64, u64, u64)> {
    let (cfg, leaf) = resolve_cfg(request)?;
    if cfg.is_default() && leaf.is_default() {
        return arithmetic_ct_default(request, geo, width, t);
    }
    arithmetic_ct_with_leaf(request, geo, width, t, cfg, leaf)
}

fn arithmetic_ct_default(request: &Value, geo: &OrderFindingGeometry, width: u64, t: u64) -> Result<(u64, u64, u64)> {
    let d = &Dims32::new(geo);
    if request["overflow"] != "shave" || !(2..=u64::from(d.scratch)).contains(&width) || t == 0 {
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
    Ok((base, rotations, 2 + u64::from(total.tof > 0)))
}

/// Arithmetic CT under an explicit `NodeCfg`.
pub fn arithmetic_ct_with_cfg(
    request: &Value, geo: &OrderFindingGeometry,
    width: u64,
    t: u64,
    cfg: NodeCfg) -> Result<(u64, u64, u64)> {
    arithmetic_ct_with_leaf(request, geo, width, t, cfg, LeafCfg::default())
}

/// The census of one arithmeticCT component: the Cooley-Tukey recursion's
/// retained middle products at `width`, keeping the high `t` bits.
fn ct_census(
    bands: &[OptBand],
    cfg: NodeCfg,
    leaf: LeafCfg,
    width: u64,
    t: u64,
) -> Result<OptCounts> {
    let mut walk = CfgWalk::new(bands.to_vec(), cfg).with_signed_leaf(leaf.signed);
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
}

/// An arithmeticCT driver component of `width` keeping `t` bits, used
/// `calls` times in the design. Its kick sites count towards the design's
/// one shared catalyst beside the walk's own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CtTerm {
    pub width: u64,
    pub t: u64,
    pub calls: u32,
}

/// Parse the request's ancilla-free bands once.
fn opt_bands(request: &Value) -> Result<Vec<OptBand>> {
    request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid band count")?
        .iter()
        .map(OptBand::parse)
        .collect()
}

/// `arithmetic_ct` charged on a design's shared catalyst (`shared_width`),
/// at the run's delta. `KickWidth::None` means no kick form is active.
pub fn arithmetic_ct_shared(
    request: &Value, geo: &OrderFindingGeometry,
    width: u64,
    t: u64,
    delta: Option<(u128, u128)>,
    shared: KickWidth) -> Result<(u64, u64, u64)> {
    let d = &Dims32::new(geo);
    let (mut cfg, mut leaf) = resolve_cfg(request)?;
    cfg.delta = delta;
    // A driver is no catalytic step: beside steps it keeps the run's form
    // (`ledger_with_ext` counts its sites into the gradient the same way).
    let mut shared = shared;
    let beside_steps = leaf.steps.iter().any(Option::is_some);
    if beside_steps {
        let auto = match shared {
            KickWidth::B2r { mstar, .. } => mstar,
            _ => 0,
        };
        cfg.kick_form = form_beside_steps(cfg.kick_form, auto);
        leaf.steps = [None; 4];
        if cfg.kick_form == KickForm::None {
            leaf.claim = LeafCfg::default().claim;
            shared = KickWidth::None;
        }
    }
    if cfg.is_default() && leaf.is_default() {
        return arithmetic_ct_default(request, geo, width, t);
    }
    if request["overflow"] != "shave" || !(2..=u64::from(d.scratch)).contains(&width) || t == 0 {
        return Err("invalid J5 CT".into());
    }
    if cfg.kick_form == KickForm::B3 && shared != KickWidth::B3 {
        return Err("adaptive B3 kicks need the shared B3 width".into());
    }
    let bands = opt_bands(request)?;
    let run_cfg = match shared {
        KickWidth::B2r { mstar, .. } if !beside_steps => NodeCfg { kick_form: KickForm::B2r(mstar), ..cfg },
        _ => cfg,
    };
    let total = ct_census(&bands, run_cfg, leaf, width, t)?;
    let b3_atlas_ref = match leaf.b3_atlas {
        native_synthesis::AtlasRequest::Fixed(id) => native_synthesis::atlas_by_id(id),
        native_synthesis::AtlasRequest::Auto => {
            let mut walk = CfgWalk::new(bands.clone(), run_cfg).with_signed_leaf(leaf.signed);
            let mut run_sites = total.kick_sites;
            for (x, z, count, controlled) in [
                (d.data + 1, d.work + 1, d.x, true),
                (d.data + 2, d.work + 1, d.x, true),
                (d.work + 1, d.data + 2, d.x, false),
                (d.work + 1, d.scratch + 1, 2 * d.x, false),
                (d.data + 1, 0, 2 * d.x, false),
                (d.work, 0, 2 * d.x, false),
                (d.scratch, 0, 4 * d.x, false),
            ] {
                let c = if z == 0 {
                    walk.qft(x)?
                } else {
                    walk.call_child(x, z, false, false, controlled, None)?
                };
                run_sites = run_sites.saturating_add(c.kick_sites.saturating_mul(u64::from(count)));
            }
            select_run_b3_atlas(run_sites, delta, leaf.b3_atlas)?
        }
    };
    let (base, rotations) = charge_shared_with(&total, shared, b3_atlas_ref)?;
    let workspace = 2 + u64::from(cfg.external_borrow);
    let adder = u64::from(total.adder_need.max(total.leaf_need));
    let (_, carries) = shared.resident();
    Ok((base, rotations, (workspace + adder).max(u64::from(carries))))
}

/// The census of one arithmeticCT component for a design-wide kick budget.
pub fn ct_term_census(request: &Value, term: CtTerm, cfg: NodeCfg, leaf: LeafCfg) -> Result<OptCounts> {
    let bands = opt_bands(request)?;
    let part = ct_census(&bands, cfg, leaf, term.width, term.t)?;
    let mut total = OptCounts::default();
    total.include(&part, term.calls)?;
    Ok(total)
}

fn arithmetic_ct_with_leaf(
    request: &Value, geo: &OrderFindingGeometry,
    width: u64,
    t: u64,
    cfg: NodeCfg,
    leaf: LeafCfg) -> Result<(u64, u64, u64)> {
    let d = &Dims32::new(geo);
    if cfg.is_default() && leaf.is_default() {
        return arithmetic_ct_default(request, geo, width, t);
    }
    if request["overflow"] != "shave" || !(2..=u64::from(d.scratch)).contains(&width) || t == 0 {
        return Err("invalid J5 CT".into());
    }
    if cfg.kick_form == KickForm::B3 {
        return Err("adaptive B3 kicks need the shared B3 width".into());
    }
    let bands = opt_bands(request)?;
    let eval_ct = |run_cfg: NodeCfg| -> Result<OptCounts> { ct_census(&bands, run_cfg, leaf, width, t) };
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
            let claim = b2r_claim(leaf, &KickShares::quarters(cfg.delta));
            let (w, g, _, total, _) = choose_b2r(declared, claim.0, claim.1, |ms| {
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
fn template(geo: &OrderFindingGeometry, adder: PricedAdder) -> (u64, u32) {
    let d = &Dims32::new(geo);
    use legacy_shared::census_product::{add_circuit, negate};
    let (data, data_anc) = add_circuit(u64::from(d.data) + 1, adder);
    let (scratch, scratch_anc) = add_circuit(u64::from(d.scratch), adder);
    let units = data + 4 * scratch + 6 * negate(u64::from(d.scratch));
    let peak = if adder.is_gidney() { 3.max(data_anc).max(scratch_anc) as u32 } else { 3 };
    (4 * u64::from(d.x) * units, peak)
}

/// Generate components before choosing a readout or any rotation methods.
/// `product` is the trusted B1.5 response bound to these exact request bytes.
/// Automatically applies any ancilla-free node options declared on `request`.
pub fn ledger(request: &Value, geo: &OrderFindingGeometry, product: &Value) -> Result<Value> {
    ledger_at(request, geo, product, None)
}

/// `ledger` at an explicit failure budget `delta = num/den` (`None` = 1e-2):
/// kick forms size their catalyst and B3 sites against it.
pub fn ledger_at(request: &Value, geo: &OrderFindingGeometry, product: &Value, delta: Option<(u128, u128)>) -> Result<Value> {
    ledger_shared(request, geo, product, delta, &[])
}

/// `ledger_at`, with the design's other kicking parts (`ext`, the
/// arithmeticCT driver components it also builds) counted into the one
/// shared catalyst, so the walk and those parts round against one delta/4
/// share instead of claiming it each.
pub fn ledger_shared(
    request: &Value, geo: &OrderFindingGeometry,
    product: &Value,
    delta: Option<(u128, u128)>,
    ext: &[CtTerm]) -> Result<Value> {
    ledger_shared_at(request, geo, product, delta, ext, &KickShares::quarters(delta))
}

/// `ledger_shared` with explicit kick shares: a design that has already
/// claimed part of its rotation pool passes what is left.
pub fn ledger_shared_at(
    request: &Value, geo: &OrderFindingGeometry,
    product: &Value,
    delta: Option<(u128, u128)>,
    ext: &[CtTerm],
    shares: &KickShares) -> Result<Value> {
    let (mut cfg, leaf) = resolve_cfg(request)?;
    if cfg.is_default() && leaf.is_default() && ext.is_empty() {
        return ledger_default(request, geo, product);
    }
    cfg.delta = delta;
    ledger_with_ext(request, geo, product, cfg, leaf, ext, shares)
}

fn verify_product_evidence(request: &Value, geo: &OrderFindingGeometry, product: &Value) -> Result<()> {
    let d = &Dims32::new(geo);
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
    // The phase leaf, catalytic phase steps, and B3 atlas selector are the
    // design's selections, not part of the checked tables.
    if let Some(obj) = evidence.as_object_mut() {
        obj.remove("phase_leaf");
        obj.remove("phase_steps");
        obj.remove("b3_atlas");
    }
    if product["overflow"] == "grow"
        && request["bands"].as_array().is_some_and(|bands| {
            !bands.is_empty()
                && bands
                    .iter()
                    .all(|b| b["threshold"].as_u64().is_some_and(|t| t > u64::from(d.data)))
        })
    {
        evidence["overflow"] = json!("grow");
    }
    let raw = serde_json::to_vec(&evidence).map_err(|e| e.to_string())?;
    let mut sha_ok = product["raw_sha256"] == format!("{:x}", Sha256::digest(&raw));
    if !sha_ok
        && d.data != forshor_schema::geometry::PRIMARY_N
        && evidence.get("widths").is_none()
        && evidence.get("operand_widths").is_none()
    {
        let mut sized_evidence = evidence.clone();
        sized_evidence["widths"] = json!([d.data, d.data]);
        let sized_raw = serde_json::to_vec(&sized_evidence).map_err(|e| e.to_string())?;
        sha_ok = product["raw_sha256"] == format!("{:x}", Sha256::digest(&sized_raw));
    }
    if product["ok"] != true
        || product["state"] != "structural"
        || product["width"] != d.data
        || product["mode"] != "PhaseProduct"
        || product["overflow"] != evidence["overflow"]
        || product["tree"] != false
        || !sha_ok
    {
        return Err("missing or mismatched B1.5 product evidence".into());
    }
    Ok(())
}

fn ledger_default(request: &Value, geo: &OrderFindingGeometry, product: &Value) -> Result<Value> {
    let d = &Dims32::new(geo);
    verify_product_evidence(request, geo, product)?;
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
        (d.data + 1, d.work + 1, d.x, true),
        (d.data + 2, d.work + 1, d.x, true),
        (d.work + 1, d.data + 2, d.x, false),
        (d.work + 1, d.scratch + 1, 2 * d.x, false),
        (d.data + 1, 0, 2 * d.x, false),
        (d.work, 0, 2 * d.x, false),
        (d.x, 0, 1, false),
        (d.scratch, 0, 4 * d.x, false),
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
        if x == d.x && z == 0 {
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
    let (own, _) = template(geo, PricedAdder::Cuccaro);
    parts.push(json!({"site":"own","xw":null,"zw":null,"count":1,"base":own,"rotations":0}));
    let mut coherent = body;
    coherent.include(iqft, 1)?;
    // Every product or Fourier phase whose shave nodes build Cuccaro term
    // adders holds 1 clean helper qubit during its dirty-target Toffolis; the
    // template phase (index 4) runs its own adders under `own_peak = 3`.
    let adder = u32::from(coherent.tof > 0);
    let peaks = [
        adder,
        2 + adder,
        2 + adder,
        adder,
        3,
        2 + adder,
        adder,
        adder,
    ];
    let extra = *peaks.iter().max().unwrap();
    let iqft_extra = 2 + u32::from(iqft.tof > 0);
    let counters = |c: Counts| json!({"TOF":c.tof,"CNOT":c.cnot,"CP":c.cp,"CCP":c.ccp,"LIN":c.lin,"NL":c.leaves});
    Ok(json!({
        "base_registers":d.x + d.data + 1 + d.work + d.scratch + 1,"phasePeaks":peaks,"iqft":6,
        "measured_extra":extra,"coherent_extra":extra.max(iqft_extra),"iqft_extra":iqft_extra,
        "widths":{"xW":d.x,"yW":d.data,"workW":d.work,"scratchW":d.scratch},
        "circuit":"j5","borrow":"internal","currency":"lean","parts":parts,
        "body_counts":counters(body),"coherent_counts":counters(coherent),"iqft_counts":counters(iqft)
    }))
}

/// Generate a J5 component ledger with explicit ancilla-free node configuration:
/// supports `tap_merge` (U-4), `cnot_taps`, `external_borrow`, and `kick_form` (`b2u`/`b2r`/`b3`).
pub fn ledger_with_cfg(request: &Value, geo: &OrderFindingGeometry, product: &Value, cfg: NodeCfg) -> Result<Value> {
    ledger_with_leaf(request, geo, product, cfg, LeafCfg::default())
}

fn ledger_with_leaf(request: &Value, geo: &OrderFindingGeometry, product: &Value, cfg: NodeCfg, leaf: LeafCfg) -> Result<Value> {
    ledger_with_ext(request, geo, product, cfg, leaf, &[], &KickShares::quarters(cfg.delta))
}

fn ledger_with_ext(
    request: &Value, geo: &OrderFindingGeometry,
    product: &Value,
    cfg: NodeCfg,
    leaf: LeafCfg,
    ext: &[CtTerm],
    shares: &KickShares) -> Result<Value> {
    let d = &Dims32::new(geo);
    if cfg.is_default() && leaf.is_default() && ext.is_empty() {
        return ledger_default(request, geo, product);
    }
    verify_product_evidence(request, geo, product)?;
    let bands = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid band count")?
        .iter()
        .map(OptBand::parse)
        .collect::<Result<Vec<_>>>()?;

    type FullParts = Vec<(&'static str, u32, u32, u32, OptCounts, bool)>;
    // Catalytic phase steps kick their own parts (AF-B2r at their cutoff);
    // every other part keeps the run's form. Under a step the run's form is
    // read on the same B2r gradient: a uniform (B2u) part is a B2r part
    // whose cutoff is above every register, and no form leaves the part
    // plain (`KScopes.ofDecl`'s `stepForm` / default).
    let has_steps = leaf.steps.iter().any(Option::is_some);
    let part_cfg = |index: usize, run_cfg: NodeCfg| -> NodeCfg {
        if !has_steps {
            return run_cfg;
        }
        let auto = match run_cfg.kick_form {
            KickForm::B2r(ms) => ms,
            _ => 0,
        };
        let form = match leaf.steps.get(index).copied().flatten() {
            Some(0) => KickForm::B2r(auto),
            Some(m) => KickForm::B2r(m),
            None => form_beside_steps(cfg.kick_form, auto),
        };
        NodeCfg { kick_form: form, ..run_cfg }
    };
    let eval_full = |run_cfg: NodeCfg| -> Result<(OptCounts, (OptCounts, OptCounts, FullParts))> {
        let mut walks: Vec<(NodeCfg, CfgWalk)> = Vec::with_capacity(2);
        let mut body = OptCounts::default();
        let mut iqft = OptCounts::default();
        let mut raw_parts: FullParts = Vec::with_capacity(8);
        for (index, (x, z, count, controlled)) in [
            (d.data + 1, d.work + 1, d.x, true),
            (d.data + 2, d.work + 1, d.x, true),
            (d.work + 1, d.data + 2, d.x, false),
            (d.work + 1, d.scratch + 1, 2 * d.x, false),
            (d.data + 1, 0, 2 * d.x, false),
            (d.work, 0, 2 * d.x, false),
            (d.x, 0, 1, false),
            (d.scratch, 0, 4 * d.x, false),
        ]
        .into_iter()
        .enumerate()
        {
            let this_cfg = part_cfg(index, run_cfg);
            let slot = match walks.iter().position(|(c, _)| *c == this_cfg) {
                Some(i) => i,
                None => {
                    walks.push((this_cfg, CfgWalk::new(bands.clone(), this_cfg).with_signed_leaf(leaf.signed)));
                    walks.len() - 1
                }
            };
            let walk = &mut walks[slot].1;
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
            if x == d.x && z == 0 {
                iqft = part.clone();
            } else {
                body.include(&part, 1)?;
            }
            raw_parts.push((site, x, z, count, part, this_cfg.kick_form != KickForm::None));
        }
        let mut coherent = body.clone();
        coherent.include(&iqft, 1)?;
        Ok((coherent, (body, iqft, raw_parts)))
    };

    // One shared catalyst for the whole design: the walk's own kick sites
    // and those of every arithmeticCT component it builds (`ext`) pick one
    // gradient together, so their rounding losses share the one delta/4.
    let ext_census = |run_cfg: NodeCfg| -> Result<OptCounts> {
        let mut total = OptCounts::default();
        let run_cfg = part_cfg(usize::MAX, run_cfg);
        for &term in ext {
            let part = ct_census(&bands, run_cfg, leaf, term.width, term.t)?;
            total.include(&part, term.calls)?;
        }
        Ok(total)
    };
    // B3 on every scope but the steps': the B3 sites alone must fit the
    // selected atlas. When the requested atlas does not fit, refuse with
    // `kick_b3_atlas`; when it fits (e.g. `2^-45`), kick the step parts in B2r
    // and the remaining parts in B3.
    let mut b3_beside_steps_atlas: Option<&'static b3_atlas::Atlas> = None;
    if has_steps && cfg.kick_form == KickForm::B3 {
        let (_, (_, _, raw)) = eval_full(NodeCfg { kick_form: KickForm::B2r(14), ..cfg })?;
        let mut sites: u64 = ext_census(cfg)?.kick_sites;
        for (index, part) in raw.iter().enumerate() {
            if leaf.steps.get(index).copied().flatten().is_none() {
                sites = sites.checked_add(part.4.kick_sites).ok_or("kick site overflow")?;
            }
        }
        let atlas = select_run_b3_atlas(sites, cfg.delta, leaf.b3_atlas)?;
        b3_beside_steps_atlas = Some(atlas);
    }
    // With a catalytic step the run's gradient is B2r (the automatic
    // threshold unless the run's own form declares one).
    let gradient_cfg = if has_steps {
        let declared = match cfg.kick_form {
            KickForm::B2r(m) => m,
            _ => 0,
        };
        NodeCfg { kick_form: KickForm::B2r(declared), ..cfg }
    } else {
        cfg
    };
    let width = shared_width(gradient_cfg, leaf, shares, |run_cfg| {
        let (mut total, (_, _, raw)) = eval_full(run_cfg)?;
        if b3_beside_steps_atlas.is_some() {
            let mut step_only = OptCounts::default();
            for (index, part) in raw.iter().enumerate() {
                if leaf.steps.get(index).copied().flatten().is_some() {
                    step_only.include(&part.4, 1)?;
                }
            }
            return Ok(step_only);
        }
        total.include(&ext_census(run_cfg)?, 1)?;
        Ok(total)
    })?;
    let run_cfg = match width {
        KickWidth::B2r { mstar, .. } => NodeCfg { kick_form: KickForm::B2r(mstar), ..cfg },
        _ => cfg,
    };
    let (coherent, (body, iqft, raw_parts)) = eval_full(run_cfg)?;
    let ext_sites = ext_census(run_cfg)?.kick_sites;
    let (kick_catalyst, kick_carries) = width.resident();
    let kick_prep_t = width.prep_t(shares)?;
    let selected_b3_atlas = if width == KickWidth::B3 {
        Some(select_run_b3_atlas(
            coherent.kick_sites + ext_sites,
            cfg.delta,
            leaf.b3_atlas,
        )?)
    } else {
        b3_beside_steps_atlas
    };
    let kick_meta = match width {
        KickWidth::None => Value::Null,
        KickWidth::B2u { b } => json!({
            "form": "b2u", "W": b, "catalyst": kick_catalyst, "carries": kick_carries,
            "sites": coherent.kick_sites, "kick_ands": coherent.kick_ands,
            "external_sites": ext_sites, "prep_T": kick_prep_t,
            "rounding_share": share_text(&shares.rounding), "prep_share": share_text(&shares.prep)
        }),
        KickWidth::B2r { w, g, mstar } => {
            let reg_kicks: u128 = coherent.kick_regs.values().map(|&v| u128::from(v)).sum();
            let (cn, cd) = b2r_claim(leaf, shares);
            json!({
                "form": "b2r", "mstar": mstar, "W": w, "g": g,
                "catalyst": kick_catalyst, "carries": kick_carries,
                "sites": coherent.kick_sites,
                "reg_kicks": reg_kicks.to_string(),
                "distinct_reg_shapes": coherent.kick_regs.len(),
                "external_sites": ext_sites, "prep_T": kick_prep_t,
                "rounding_share": format!("{cn}/{cd}"), "prep_share": share_text(&shares.prep)
            })
        }
        KickWidth::B3 => {
            let atlas = selected_b3_atlas.unwrap_or_else(native_synthesis::b3_standalone);
            let sites = coherent.kick_sites + ext_sites;
            let body_sites = body.kick_sites + ext_sites;
            let phase_t = u64::try_from(b3_atlas::phase_t(sites, atlas)).map_err(|_| "kick B3 charge overflow")?;
            let body_phase_t = u64::try_from(b3_atlas::phase_t(body_sites, atlas)).map_err(|_| "kick B3 charge overflow")?;
            let w_hd = native_synthesis::BudgetRule::ACTIVE
                .weight(native_synthesis::ErrorUnit::HalfDiamond);
            json!({
                "form": "b3",
                "sites": coherent.kick_sites,
                "body_sites": body.kick_sites,
                "kick_sites": sites,
                "external_sites": ext_sites,
                "phase_T": phase_t,
                "body_phase_T": body_phase_t,
                "atlas": native_synthesis::atlas_descriptor_json(atlas),
                "probe_qubits": 1,
                "per_site_expected_T": native_synthesis::b3_per_site_t(atlas),
                "site_allowance": native_synthesis::b3_site_allowance(atlas),
                "rounding_share": format!("{}/{}", u128::from(sites) * u128::from(w_hd.num), atlas.allowance_den * u128::from(w_hd.den)),
                "error_unit": "half_diamond",
                "t_kind": "expected_adaptive",
                "atlas_max_sites": b3_max_sites_for(cfg.delta, atlas).to_string(),
                "site_allowance_ppb": native_synthesis::b3_required_ppb(sites, atlas)
            })
        }
    };

    let mut kick_meta = kick_meta;
    if has_steps && kick_meta.is_object() {
        let mut steps = serde_json::Map::new();
        for (name, step) in STEP_PARTS.iter().zip(leaf.steps) {
            if let Some(m) = step {
                steps.insert((*name).into(), if m == 0 { json!("auto") } else { json!(m) });
            }
        }
        kick_meta["phase_steps"] = Value::Object(steps);
        kick_meta["unkicked_parts_keep_rotations"] = json!(cfg.kick_form == KickForm::None);
        if let Some(b3_a) = b3_beside_steps_atlas {
            kick_meta["atlas"] = native_synthesis::atlas_descriptor_json(b3_a);
        }
    }

    let part_kind = |kicked: bool| -> &'static str {
        if leaf.signed {
            "signed_shell"
        } else if kicked {
            match width {
                KickWidth::B2u { .. } => "kick_b2u",
                KickWidth::B2r { .. } => "kick_b2r",
                _ => "internal_borrow",
            }
        } else {
            "internal_borrow"
        }
    };
    let mut parts = Vec::with_capacity(10);
    if width == KickWidth::B3 {
        let atlas = selected_b3_atlas.unwrap_or_else(native_synthesis::b3_standalone);
        let body_phase_total = b3_atlas::phase_t(body.kick_sites, atlas);
        let coh_phase_total = b3_atlas::phase_t(coherent.kick_sites, atlas);
        let iqft_phase_part = coh_phase_total.saturating_sub(body_phase_total);
        let mut body_floors_sum = 0u128;
        let mut first_body_idx = None;
        for (idx, (_site, x, z, _count, part, kicked)) in raw_parts.iter().enumerate() {
            if *kicked && !(*x == d.x && *z == 0) {
                if first_body_idx.is_none() {
                    first_body_idx = Some(idx);
                }
                body_floors_sum += (u128::from(part.kick_sites) * u128::from(atlas.t_num))
                    / u128::from(atlas.t_den);
            }
        }
        let body_rem = body_phase_total.saturating_sub(body_floors_sum);
        for (idx, (site, x, z, count, part, kicked)) in raw_parts.iter().enumerate() {
            let (base, rotations) = if *kicked {
                let arith = u128::from(part.kick_arith_base_t()?);
                let phase_part = if *x == d.x && *z == 0 {
                    iqft_phase_part
                } else {
                    let fl = (u128::from(part.kick_sites) * u128::from(atlas.t_num))
                        / u128::from(atlas.t_den);
                    if Some(idx) == first_body_idx {
                        fl + body_rem
                    } else {
                        fl
                    }
                };
                let b64: u64 = (arith + phase_part)
                    .try_into()
                    .map_err(|_| "kick B3 charge overflow")?;
                (b64, 0)
            } else {
                part.charge()?
            };
            let kind = part_kind(*kicked);
            parts.push(json!({"site":site,"kind":kind,"xw":x,"zw":z,"count":count,"base":base,"rotations":rotations}));
        }
    } else {
        for (index, (site, x, z, count, part, kicked)) in raw_parts.iter().enumerate() {
            let (base, rotations) = if let Some(b3_a) = b3_beside_steps_atlas.filter(|_| leaf.steps.get(index).copied().flatten().is_none()) {
                (part.kick_charge_b3_with(b3_a)?, 0)
            } else if *kicked {
                charge_shared(part, width)?
            } else {
                part.charge()?
            };
            let kind = part_kind(*kicked);
            parts.push(json!({"site":site,"kind":kind,"xw":x,"zw":z,"count":count,"base":base,"rotations":rotations}));
        }
    }
    let (own, own_peak) = template(geo, cfg.adder);
    parts.push(json!({"site":"own","kind":"internal_borrow","xw":null,"zw":null,"count":1,"base":own,"rotations":0}));
    // The shared catalyst is prepared once per run; charge its gradient
    // rotations' Ross-Selinger T, as the product boards do.
    if kick_prep_t > 0 {
        let kind = match width {
            KickWidth::B2u { .. } => "kick_b2u",
            KickWidth::B2r { .. } => "kick_b2r",
            _ => "internal_borrow",
        };
        parts.push(json!({"site":"kick_prep","kind":kind,"xw":null,"zw":null,"count":1,
                          "base":kick_prep_t,"rotations":0}));
    }

    let dirty = u32::from(cfg.external_borrow);
    // A Gidney adder's carries are live only while it runs; each product or
    // Fourier phase holds at most the widest one (0 for Cuccaro).
    // A signed-product leaf shell holds its own clean ancillas while it runs.
    let adder = raw_parts
        .iter()
        .map(|p| p.4.adder_need.max(p.4.leaf_need))
        .max()
        .unwrap_or(0);
    // The kick's carries are live only inside a kick (ForShor
    // `AF.KickLower.inWindow`), so a phase holds them only when one of its
    // scopes is kicked (`SF17p.j5_semiclassical_partial`): the step phases
    // when a step part is, the Fourier phases when a data, work or scratch
    // QFT is (or an arithmeticCT component replacing one kicks), the
    // exponent transform when it is. Parts: steps 1, 5, 2, 4; QFTs data,
    // work, exponent, scratch.
    let kicked = |indices: &[usize]| indices.iter().any(|&i| raw_parts.get(i).is_some_and(|p| p.5));
    let step_car = if kicked(&[0, 1, 2, 3]) { kick_carries } else { 0 };
    let qft_car = if kicked(&[4, 5, 7]) || ext_sites > 0 { kick_carries } else { 0 };
    let iqft_car = if kicked(&[6]) { kick_carries } else { 0 };
    let peaks = [
        dirty + step_car.max(adder),
        2 + dirty + qft_car.max(adder),
        2 + dirty + qft_car.max(adder),
        dirty + step_car.max(adder),
        own_peak,
        2 + dirty + qft_car.max(adder),
        dirty + step_car.max(adder),
        dirty + step_car.max(adder),
    ];
    let extra = *peaks.iter().max().unwrap();
    let iqft_extra = 2 + dirty + iqft_car.max(iqft.adder_need.max(iqft.leaf_need));
    let counters = |c: &OptCounts| {
        json!({
            "TOF": c.tof, "CNOT": c.cnot, "CP": c.cp, "CCP": c.ccp,
            "LIN": c.lin, "NL": c.leaves,
            "SITE": c.kick_sites, "KICK_AND": c.kick_ands
        })
    };
    let mut out = json!({
        "base_registers": d.x + d.data + 1 + d.work + d.scratch + 1,
        "phasePeaks": peaks,
        "iqft": 6,
        "measured_extra": extra + kick_catalyst,
        "coherent_extra": extra.max(iqft_extra) + kick_catalyst,
        "iqft_extra": iqft_extra,
        "widths": {"xW": d.x, "yW": d.data, "workW": d.work, "scratchW": d.scratch},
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

/// The leaf census of a walk, as `{"<wx>x<wz>": calls}` (controlled leaves
/// marked `c`): evidence for the shells the one law was charged on.
fn census_json(counts: &OptCounts) -> Value {
    counts
        .leaf_census
        .iter()
        .map(|(&(x, z, ctrl), &calls)| {
            (
                format!("{x}x{z}{}", if ctrl { "c" } else { "" }),
                Value::from(calls),
            )
        })
        .collect::<serde_json::Map<_, _>>()
        .into()
}

/// One ancilla-free (shave) PhaseProduct walk at an `x`-by-`z` signed product,
/// charged in the walk's own currency.
pub struct ShaveWalkCharge {
    /// `4 * (Toffoli-class units)`, every leaf and adder included.
    pub base: u64,
    pub rotations: u64,
    /// Clean qubits the widest adder holds while it runs (0 for Cuccaro).
    pub adder_need: u32,
    /// Clean qubits the widest signed-product shell holds (0 for tap leaves).
    pub leaf_need: u32,
    pub leaf_calls: u64,
    /// `{"<wx>x<wz>": calls}`, controlled leaves marked `c`.
    pub leaf_census: Value,
}

impl ShaveWalkCharge {
    /// Clean qubits beyond the operands: a shell and an adder never run at the
    /// same time, so the walk holds the larger of the two, never their sum.
    pub fn workspace(&self) -> u64 {
        u64::from(self.adder_need.max(self.leaf_need))
    }
}

/// The ONE shave walk (`CfgWalk`, under the request's own node options from
/// `resolve_cfg`) at `x`-by-`z`, with or without the `signed_product` shell
/// (`tariffs::signed_shell`) at every grid leaf. The full board's ledger runs
/// the same walk; the product board prices its signed-leaf choice through here.
pub fn shave_walk_charge(
    request: &Value,
    x: u32,
    z: u32,
    controlled: bool,
    signed_leaf: bool,
) -> Result<ShaveWalkCharge> {
    let (cfg, _) = resolve_cfg(request)?;
    if cfg.kick_form != KickForm::None {
        // A kick form already decides how the walk's rotations are made; the
        // shell under a kick form is a different circuit and is not offered here.
        return Err("phase leaf beside kick_form".into());
    }
    if request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
    {
        return Err("signed shell requires exact shave PP bands".into());
    }
    let counts = CfgWalk::new(opt_bands(request)?, cfg)
        .with_signed_leaf(signed_leaf)
        .product(x, z, true, true, controlled)?;
    let (base, rotations) = counts.charge()?;
    Ok(ShaveWalkCharge {
        base,
        rotations,
        adder_need: counts.adder_need,
        leaf_need: counts.leaf_need,
        leaf_calls: counts.leaves,
        leaf_census: census_json(&counts),
    })
}

/// Prefix of the error `signed_shave_product` returns when the product engine
/// and the shave walk disagree on the plain product: a fault, never a price.
pub const WALK_DISAGREEMENT: &str = "shave walk disagrees with the product engine";

fn natural(v: &Value) -> Option<u64> {
    v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok()))
}

/// A standalone PhaseProduct board's `signed_product` leaf on an ancilla-free
/// (shave) request: the product's `resources` recharged as the ONE shave walk
/// with every grid leaf replaced by the shell.
///
/// T and rotations are the walk's own signed charge plus one named surcharge
/// the board adds beside the walk, the control reduction (`2 * (c - 1)`
/// Toffolis for `c` control wires, plus `2 * min(widths)` when masked). Q is the
/// operand registers, the external borrow, the control register (`c + (c - 1)`,
/// plus `min(widths)` when masked) and the walk's workspace
/// `max(adder_need, leaf_need)`.
///
/// Before charging, the same walk without the shell must reproduce the product
/// engine's plain base, rotations and Q under that same decomposition; any
/// difference is returned as `WALK_DISAGREEMENT` instead of a price.
pub fn signed_shave_product(request: &Value, product: &Value) -> Result<Value> {
    let res = &product["resources"];
    let fault = |what: &str| format!("{WALK_DISAGREEMENT}: {what}");
    let widths: Vec<u32> = match res.get("widths").and_then(Value::as_array) {
        Some(ws) => ws
            .iter()
            .map(|w| w.as_u64().and_then(|w| u32::try_from(w).ok()))
            .collect::<Option<_>>()
            .ok_or("product widths")?,
        None => {
            let w = product["width"]
                .as_u64()
                .and_then(|w| u32::try_from(w).ok())
                .ok_or("product width")?;
            vec![w, w]
        }
    };
    let &[x, z] = widths.as_slice() else {
        return Err("signed shell requires two PhaseProduct operands".into());
    };
    let control_wires = match res.get("control_wires") {
        None | Some(Value::Null) => 0,
        Some(v) => v.as_u64().ok_or("control wires")?,
    };
    if (control_wires > 0) != (res["controlled"] == true) {
        return Err(fault("control wires"));
    }
    let masked = res["masked"] == true;
    let (cfg, _) = resolve_cfg(request)?;
    // A masked control gates the product, not the walk's grid leaves.
    let ctrl = control_wires > 0 && !masked;
    let min_w = u64::from(x.min(z));

    // Named surcharges the board charges beside the walk.
    let control_tof = if control_wires > 0 {
        2 * (control_wires - 1 + if masked { min_w } else { 0 })
    } else {
        0
    };
    let surcharge_base = 4 * control_tof;
    let control_q = if control_wires > 0 {
        control_wires + (control_wires - 1) + if masked { min_w } else { 0 }
    } else {
        0
    };
    let registers = u64::from(x) + u64::from(z) + u64::from(cfg.external_borrow) + control_q;

    // Guard: the walk without the shell IS the product engine's plain product.
    let plain = shave_walk_charge(request, x, z, ctrl, false)?;
    let got = |key: &str, v: &Value| natural(v).ok_or_else(|| format!("product {key}"));
    let product_base = got("base", &res["base"])?;
    let product_rotations = got("rotations", &res["counts"]["rotation"])?;
    let product_q = got("Q", &res["Q"])?;
    if plain.base.checked_add(surcharge_base) != Some(product_base) {
        return Err(fault(&format!(
            "base {} + control {surcharge_base} != {product_base}",
            plain.base
        )));
    }
    if plain.rotations != product_rotations {
        return Err(fault(&format!(
            "rotations {} != {product_rotations}",
            plain.rotations
        )));
    }
    if registers + plain.workspace() != product_q {
        return Err(fault(&format!(
            "Q {registers} + {} != {product_q}",
            plain.workspace()
        )));
    }

    let signed = shave_walk_charge(request, x, z, ctrl, true)?;
    if signed.leaf_census != plain.leaf_census {
        return Err(fault("leaf census"));
    }
    let mut out = res.clone();
    let obj = out.as_object_mut().ok_or("product resources")?;
    obj.insert("base".into(), json!(signed.base + surcharge_base));
    obj.insert("Q".into(), json!(registers + signed.workspace()));
    obj.get_mut("counts")
        .and_then(Value::as_object_mut)
        .ok_or("product counts")?
        .insert("rotation".into(), json!(signed.rotations));
    obj.insert(
        "signed_shell".into(),
        json!({
            "walk": "one_shave_walk",
            "walk_base_T": signed.base,
            "walk_rotations": signed.rotations,
            "surcharges": {"control_base_T": surcharge_base, "control_Q": control_q},
            "registers": registers,
            "workspace": signed.workspace(),
            "extra_Q": signed.workspace().saturating_sub(plain.workspace()),
            "leaf_need": signed.leaf_need,
            "adder_need": signed.adder_need,
            "leaf_calls": signed.leaf_calls,
            "leaf_census": signed.leaf_census
        }),
    );
    Ok(out)
}

pub fn shave_triple_walk_charge(
    request: &Value,
    x: u32,
    y: u32,
    z: u32,
    controlled: bool,
    signed_leaf: bool,
) -> Result<ShaveWalkCharge> {
    let (cfg, _) = resolve_cfg(request)?;
    if cfg.kick_form != KickForm::None {
        return Err("phase leaf beside kick_form".into());
    }
    if request["mode"] != "PhaseTripleProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
    {
        return Err("signed shell requires exact shave PP bands".into());
    }
    let bands = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()))
        .ok_or("invalid band count")?
        .iter()
        .map(|b| OptBand::parse_mode(b, true))
        .collect::<Result<Vec<_>>>()?;
    let counts = CfgWalk::new(bands, cfg)
        .with_signed_leaf(signed_leaf)
        .triple_product(x, y, z, controlled)?;
    let (base, rotations) = counts.charge()?;
    Ok(ShaveWalkCharge {
        base,
        rotations,
        adder_need: counts.adder_need,
        leaf_need: counts.leaf_need,
        leaf_calls: counts.leaves,
        leaf_census: census_json(&counts),
    })
}

pub fn signed_shave_triple_product(request: &Value, product: &Value) -> Result<Value> {
    let res = &product["resources"];
    let fault = |what: &str| format!("{WALK_DISAGREEMENT}: {what}");
    let widths: Vec<u32> = match res.get("widths").and_then(Value::as_array) {
        Some(ws) => ws
            .iter()
            .map(|w| w.as_u64().and_then(|w| u32::try_from(w).ok()))
            .collect::<Option<_>>()
            .ok_or("product widths")?,
        None => {
            let w = product["width"]
                .as_u64()
                .and_then(|w| u32::try_from(w).ok())
                .ok_or("product width")?;
            vec![w, w, w]
        }
    };
    let &[x, y, z] = widths.as_slice() else {
        return Err("signed shell requires two PhaseProduct operands".into());
    };
    let control_wires = match res.get("control_wires") {
        None | Some(Value::Null) => 0,
        Some(v) => v.as_u64().ok_or("control wires")?,
    };
    if (control_wires > 0) != (res["controlled"] == true) {
        return Err(fault("control wires"));
    }
    let masked = res["masked"] == true;
    let (cfg, _) = resolve_cfg(request)?;
    let ctrl = control_wires > 0 && !masked;
    let min_w = u64::from(x.min(y).min(z));
    let control_tof = if control_wires > 0 {
        2 * (control_wires - 1 + if masked { min_w } else { 0 })
    } else {
        0
    };
    let surcharge_base = 4 * control_tof;
    let control_q = if control_wires > 0 {
        control_wires + (control_wires - 1) + if masked { min_w } else { 1 }
    } else {
        0
    };
    let registers =
        u64::from(x) + u64::from(y) + u64::from(z) + u64::from(cfg.external_borrow) + control_q;

    let plain = shave_triple_walk_charge(request, x, y, z, ctrl, false)?;
    let got = |key: &str, v: &Value| natural(v).ok_or_else(|| format!("product {key}"));
    let product_base = got("base", &res["base"])?;
    let product_rotations = got("rotations", &res["counts"]["rotation"])?;
    let product_q = got("Q", &res["Q"])?;
    if plain.base.checked_add(surcharge_base) != Some(product_base) {
        return Err(fault(&format!(
            "base {} + control {surcharge_base} != {product_base}",
            plain.base
        )));
    }
    if plain.rotations != product_rotations {
        return Err(fault(&format!(
            "rotations {} != {product_rotations}",
            plain.rotations
        )));
    }
    if registers + plain.workspace() != product_q {
        return Err(fault(&format!(
            "Q {registers} + {} != {product_q}",
            plain.workspace()
        )));
    }

    let signed = shave_triple_walk_charge(request, x, y, z, ctrl, true)?;
    if signed.leaf_census != plain.leaf_census {
        return Err(fault("leaf census"));
    }
    let mut out = res.clone();
    let obj = out.as_object_mut().ok_or("product resources")?;
    obj.insert("base".into(), json!(signed.base + surcharge_base));
    obj.insert("Q".into(), json!(registers + signed.workspace()));
    obj.get_mut("counts")
        .and_then(Value::as_object_mut)
        .ok_or("product counts")?
        .insert("rotation".into(), json!(signed.rotations));
    obj.insert(
        "signed_shell".into(),
        json!({
            "walk": "one_shave_walk",
            "walk_base_T": signed.base,
            "walk_rotations": signed.rotations,
            "surcharges": {"control_base_T": surcharge_base, "control_Q": control_q},
            "registers": registers,
            "workspace": signed.workspace(),
            "extra_Q": signed.workspace().saturating_sub(plain.workspace()),
            "leaf_need": signed.leaf_need,
            "adder_need": signed.adder_need,
            "leaf_calls": signed.leaf_calls,
            "leaf_census": signed.leaf_census
        }),
    );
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
    if cfg.adder.is_gidney() {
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

    fn geo2048() -> OrderFindingGeometry {
        OrderFindingGeometry::for_n(2048).unwrap()
    }

    fn checked(req: &Value) -> Value {
        let prod = forshor_product::Session::default().check(&serde_json::to_vec(req).unwrap());
        assert_eq!(prod["ok"], true, "product engine refused {req}: {prod}");
        prod
    }

    /// The full board's real ledger and the product board's real signed-leaf
    /// entry charge the same shells: the full board's exponent Fourier
    /// transform is a sum of signed products (`qft(w)` = the product at
    /// `(w/2 + 1, w - w/2 + 1)` plus the two halves), and pricing each of those
    /// products on the product board, through the product engine and
    /// `signed_shave_product`, adds up to the full board's part exactly.
    #[test]
    fn both_boards_price_the_signed_shell_through_one_walk() {
        let req = pp_k2_request();
        let mut design = req.clone();
        design["phase_leaf"] = json!({"form": "signed_product"});
        let g = geo2048();
        let x_w = g.x_w as u32;
        let full = ledger(&design, &g, &checked(&req)).expect("full board ledger");
        let part = full["parts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|p| p["site"] == "qft" && p["xw"] == x_w && p["count"] == 1)
            .expect("exponent transform part")
            .clone();

        let mut levels = BTreeMap::from([(x_w, 1u64)]);
        let (mut base, mut rotations, mut need) = (0u64, 0u64, 0u64);
        while let Some((w, copies)) = levels.pop_last() {
            if w < 2 {
                continue;
            }
            let (l, r) = (w / 2, w - w / 2);
            for half in [l, r] {
                *levels.entry(half).or_default() += copies;
            }
            let mut pp = req.clone();
            pp["widths"] = json!([l + 1, r + 1]);
            let board = signed_shave_product(&pp, &checked(&pp)).expect("product board entry");
            assert_eq!(board["signed_shell"]["surcharges"]["control_base_T"], 0);
            base += copies * board["base"].as_u64().unwrap();
            rotations += copies * board["counts"]["rotation"].as_u64().unwrap();
            need = need.max(board["signed_shell"]["leaf_need"].as_u64().unwrap());
        }
        assert_eq!(part["base"], json!(base), "full board vs product board base");
        assert_eq!(part["rotations"], json!(rotations), "full board vs product board rotations");
        // The full board holds the widest shell of the whole run while it runs.
        let peak = full["phasePeaks"][6].as_u64().unwrap();
        assert!(need > 0 && peak >= need, "peak {peak} holds the shell need {need}");
    }

    /// The product board charges the walk's own signed numbers, plus only the
    /// named control surcharge, and refuses as a fault whenever the same walk
    /// without the shell does not reproduce the product engine's plain charge.
    #[test]
    fn signed_shell_is_the_walk_charge_and_refuses_a_disagreeing_engine() {
        let options = [
            json!({}),
            json!({"controlled": true}),
            json!({"controlled": true, "masked": true}),
            json!({"controlled": true, "control": 3}),
            json!({"adder": "gidney"}),
            json!({"external_borrow": true}),
            json!({"tap_merge": true}),
            json!({"controlled": true, "cnot_taps": true}),
            json!({"widths": [300, 257]}),
            json!({"widths": [257, 300], "adder": "gidney", "controlled": true}),
        ];
        for extra in options {
            let mut req = pp_k2_request();
            for (k, v) in extra.as_object().unwrap() {
                req[k] = v.clone();
            }
            let prod = checked(&req);
            let res = &prod["resources"];
            let got = signed_shave_product(&req, &prod).unwrap_or_else(|e| panic!("{extra}: {e}"));
            let shell = &got["signed_shell"];
            let ws: Vec<u32> = res["widths"]
                .as_array()
                .map(|w| w.iter().map(|v| v.as_u64().unwrap() as u32).collect())
                .unwrap_or(vec![2048, 2048]);
            let cw = res["control_wires"].as_u64().unwrap_or(0);
            let masked = res["masked"] == true;
            let walk = shave_walk_charge(&req, ws[0], ws[1], cw > 0 && !masked, true).unwrap();
            let min_w = u64::from(ws[0].min(ws[1]));
            let control_base = if cw > 0 { 8 * (cw - 1 + if masked { min_w } else { 0 }) } else { 0 };
            assert_eq!(got["base"], json!(walk.base + control_base), "{extra}");
            assert_eq!(got["counts"]["rotation"], json!(walk.rotations), "{extra}");
            assert_eq!(shell["surcharges"]["control_base_T"], json!(control_base), "{extra}");
            let plain_q = res["Q"].as_u64().unwrap();
            let plain = shave_walk_charge(&req, ws[0], ws[1], cw > 0 && !masked, false).unwrap();
            assert_eq!(got["Q"], json!(plain_q - plain.workspace() + walk.workspace()), "{extra}");
            assert!(walk.base > plain.base && walk.rotations < plain.rotations, "{extra}: a no-op");

            for (path, bump) in [("base", 4i64), ("rotation", 1), ("Q", 1)] {
                let mut bad = prod.clone();
                let slot = if path == "rotation" {
                    &mut bad["resources"]["counts"]["rotation"]
                } else {
                    &mut bad["resources"][path]
                };
                let v = natural(slot).unwrap() as i64 + bump;
                *slot = json!(v);
                let err = signed_shave_product(&req, &bad).unwrap_err();
                assert!(err.starts_with(WALK_DISAGREEMENT), "{extra} {path}: {err}");
            }
        }
    }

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
    fn legacy_borrow_ledger_prices_at_other_widths() {
        let req = pp_k2_request();
        let raw = serde_json::to_vec(&req).unwrap();
        for n in [128u32, 2048, 4096] {
            let geo = OrderFindingGeometry::for_n(n).unwrap();
            // The product evidence the full board attaches at width `n`.
            let product = json!({
                "ok": true, "state": "structural", "width": n, "mode": "PhaseProduct",
                "overflow": "shave", "tree": false,
                "raw_sha256": format!("{:x}", Sha256::digest(&raw))
            });
            let row = ledger(&req, &geo, &product).unwrap_or_else(|e| panic!("n = {n}: {e}"));
            assert_eq!(row["widths"]["yW"], n);
            assert_eq!(row["widths"]["xW"], geo.x_w);
            assert_eq!(row["widths"]["workW"], geo.work_w);
            assert_eq!(row["widths"]["scratchW"], geo.scratch_w);
            let (base, rotations, _) = arithmetic_ct_with_cfg(&req, &geo, geo.work_w, 40, NodeCfg::default())
                .unwrap_or_else(|e| panic!("n = {n}: {e}"));
            assert!(base > 0 && rotations > 0);
        }
    }

    #[test]
    fn a_catalytic_step_kicks_only_its_own_part() {
        // Gidney adders keep the plain run off the default ledger, so both
        // ledgers come from the same configurable walk.
        let mut plain_req = pp_k2_request();
        plain_req["adder"] = json!("gidney");
        let prod = forshor_product::Session::default().check(&serde_json::to_vec(&plain_req).unwrap());
        assert_eq!(prod["ok"], true);
        let plain = ledger(&plain_req, &geo2048(), &prod).expect("plain ledger");
        let mut req = plain_req.clone();
        req["phase_steps"] = json!({"step2": {"max_error": "1e-4"}});
        let stepped = ledger(&req, &geo2048(), &prod).expect("stepped ledger");
        let parts = |l: &Value| l["parts"].as_array().unwrap().clone();
        let (p, s) = (parts(&plain), parts(&stepped));
        // Step 2 is the third part; every other phase part is unchanged.
        for i in [0usize, 1, 3, 4, 5, 6, 7] {
            assert_eq!(p[i], s[i], "part {i} changed");
        }
        assert_eq!(s[2]["rotations"], 0);
        assert!(p[2]["rotations"].as_u64().unwrap() > 0);
        assert_eq!(stepped["kick"]["form"], "b2r");
        assert_eq!(stepped["kick"]["phase_steps"], json!({"step2": "auto"}));
        assert_eq!(stepped["kick"]["rounding_share"], "1/10000");
        // B3 on every other scope: its sites alone exceed the atlas.
        let mut b3 = plain_req.clone();
        b3["kick_form"] = json!("b3");
        let b3_prod = forshor_product::Session::default().check(&serde_json::to_vec(&b3).unwrap());
        b3["phase_steps"] = req["phase_steps"].clone();
        let refusal = ledger(&b3, &geo2048(), &b3_prod).unwrap_err();
        assert!(refusal.starts_with("kick_b3_atlas: "), "{refusal}");
        // A step with an unknown field is refused, not ignored.
        let mut bad = plain_req.clone();
        bad["phase_steps"] = json!({"step2": {"max_error": "1e-4", "target": "exact"}});
        assert!(ledger(&bad, &geo2048(), &prod).is_err());
    }

    #[test]
    fn all_four_node_options_on_ledger_ct_and_unsigned() {
        let base_req = pp_k2_request();
        let base_bytes = serde_json::to_vec(&base_req).unwrap();
        let base_prod = forshor_product::Session::default().check(&base_bytes);
        assert_eq!(base_prod["ok"], true);

        let default_ledger = ledger(&base_req, &geo2048(), &base_prod).expect("default ledger");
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
        let merged = ledger_with_cfg(&base_req, &geo2048(), &base_prod, cfg_merge).expect("tap_merge");
        assert_eq!(merged["node_options"]["tap_merge"], true);
        let merged_cp = merged["coherent_counts"]["CP"].as_u64().unwrap();
        assert!(merged_cp < default_cp, "U-4 merge should reduce CP ({merged_cp} vs {default_cp})");

        // 2. cnot_taps eliminates ALL CCP gates!
        let cfg_cnot = NodeCfg {
            cnot_taps: true,
            ..NodeCfg::default()
        };
        let cnot = ledger_with_cfg(&base_req, &geo2048(), &base_prod, cfg_cnot).expect("cnot_taps");
        assert_eq!(cnot["node_options"]["cnot_taps"], true);
        assert_eq!(cnot["coherent_counts"]["CCP"], 0, "cnot_taps must eliminate all CCP");
        assert!(cnot["coherent_counts"]["CP"].as_u64().unwrap() > default_cp);

        // 3. external_borrow switches borrow mode and avoids losing destination top bit.
        let cfg_ext = NodeCfg {
            external_borrow: true,
            ..NodeCfg::default()
        };
        let ext = ledger_with_cfg(&base_req, &geo2048(), &base_prod, cfg_ext).expect("external_borrow");
        assert_eq!(ext["borrow"], "external");
        assert_eq!(ext["node_options"]["external_borrow"], true);

        // 4. kick_form (b2u / b2r / b3) replaces tap blocks with CNOT-conjugated kicks.
        let cfg_b2u = NodeCfg {
            kick_form: KickForm::B2u,
            ..NodeCfg::default()
        };
        let b2u = ledger_with_cfg(&base_req, &geo2048(), &base_prod, cfg_b2u).expect("kick_form b2u");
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
        // and B3 needs the shared B3 width.
        assert!(default_lin > 0);
        let b2r = ledger_with_cfg(
            &base_req, &geo2048(),
            &base_prod,
            NodeCfg {
                kick_form: KickForm::B2r(14),
                ..NodeCfg::default()
            })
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

        // B3 without the shared B3 width is refused.
        assert!(ledger_with_cfg(
            &base_req, &geo2048(),
            &base_prod,
            NodeCfg {
                kick_form: KickForm::B3,
                ..NodeCfg::default()
            })
        .is_err());
        assert!(arithmetic_ct_with_cfg(
            &base_req, &geo2048(),
            2347,
            40,
            NodeCfg {
                kick_form: KickForm::B3,
                ..NodeCfg::default()
            })
        .is_err());
        assert!(unsigned_with_cfg(
            &base_req, &geo2048(),
            &[(64, 64, false)],
            NodeCfg {
                kick_form: KickForm::B3,
                ..NodeCfg::default()
            })
        .is_err());

        // Standalone B3 via price_product_with_cfg succeeds when SITE <= 2_249_999_999.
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

        let ct_ext = arithmetic_ct_with_cfg(&base_req, &geo2048(), 2347, 40, cfg_ext).expect("ct external");
        assert_eq!(ct_ext.2, 4);
        let uns = unsigned_with_cfg(&base_req, &geo2048(), &[(64, 64, true), (64, 32, false)], cfg_cnot)
            .expect("unsigned cnot");
        assert_eq!(uns.len(), 2);

        // Verify kick_b2_width and choose_b2r lift cleanly beyond 64 bits (to <= 256) with zero shift overflow.
        let b_big = kick_b2_width(u64::MAX, None).expect("kick_b2_width > 64");
        assert!(b_big > 64 && b_big <= 256, "expected 64 < b <= 256, got b={b_big}");
        let mut big_counts = OptCounts::default();
        big_counts.kick_sites = 1u64 << 50;
        let (w_big, _, _, _, _) = choose_b2r(
            8,
            num_bigint::BigUint::from(1u32),
            num_bigint::BigUint::from(1_000_000_000_000u64),
            |_| Ok((big_counts.clone(), ())),
        )
            .expect("choose_b2r > 64");
        assert!(w_big > 64 && w_big <= 256, "expected 64 < w <= 256, got w={w_big}");

        // Request-field parsing (`tap_merge`, `cnot_taps`, `external_borrow`, `kick_form`) works automatically!
        let mut req_with_opts = base_req.clone();
        req_with_opts["tap_merge"] = json!(true);
        req_with_opts["cnot_taps"] = json!(true);
        let prod_opts = forshor_product::Session::default()
            .check(&serde_json::to_vec(&req_with_opts).unwrap());
        assert_eq!(prod_opts["ok"], true);
        let auto_ledger = ledger(&req_with_opts, &geo2048(), &prod_opts).expect("auto-parsed node opts");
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
