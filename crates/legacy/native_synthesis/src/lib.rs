//! Dynamic overlays on checked B1.5 products / 11C coherent component ledgers.
//! Input validation and binding to the checked request are the caller's job.
#![forbid(unsafe_code)]
mod cma;
mod full;
mod single;
mod walk;
pub use forshor_schema::budget::{BudgetRule, ErrorUnit};
use forshor_schema::{sampled_mean_t, BigRat, RotationMode};
use legacy_shared::synthesis_data as data;
pub use data::{
    direct_rotation_price, is_finer_than_56_bits, rotation_price_receipt_json,
    sampled_rotation_price, DirectRefusal, RotationBasis, RotationPrice,
};
use num_bigint::BigUint as N;
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value as V};

type Result<T> = std::result::Result<T, String>;
const RS: &str = "ross_selinger";
const B2: &str = "catalytic-b2";
const B3: &str = "adaptive-b3";
const SIGNED: &str = "signed_product";

/// Adaptive B3: each phase site is one repeat-until-success probe against the
/// pinned word atlas, with the expected T and certified loss the `b3_atlas`
/// descriptor records; the probe is measured and reset, so no catalyst stays
/// resident. Every figure below is read from the descriptor.
pub use b3_atlas::{Atlas, AtlasId, ATLASES};

/// Requested adaptive-B3 atlas: `Auto` selects the coarsest atlas in `ATLASES`
/// whose weighted claim fits the available pool share; `Fixed` never upgrades.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AtlasRequest {
    #[default]
    Auto,
    Fixed(AtlasId),
}

impl AtlasRequest {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "auto" => Some(Self::Auto),
            "standalone" => Some(Self::Fixed(AtlasId::Standalone)),
            "2^-40" => Some(Self::Fixed(AtlasId::Pow2Neg40)),
            "2^-41" => Some(Self::Fixed(AtlasId::Pow2Neg41)),
            "2^-45" => Some(Self::Fixed(AtlasId::Pow2Neg45)),
            _ => None,
        }
    }

    pub fn parse_opt(val: Option<&V>) -> Result<Self> {
        match val {
            None => Ok(Self::Auto),
            Some(v) => v
                .as_str()
                .and_then(Self::from_name)
                .ok_or_else(|| "unsupported primitive or scope".into()),
        }
    }
}

/// Public identifier of a pinned adaptive-B3 atlas.
pub fn atlas_id_str(id: AtlasId) -> &'static str {
    match id {
        AtlasId::Standalone => "standalone",
        AtlasId::Pow2Neg40 => "2^-40",
        AtlasId::Pow2Neg41 => "2^-41",
        AtlasId::Pow2Neg45 => "2^-45",
    }
}

/// Look up a pinned atlas descriptor by its `AtlasId`.
pub fn atlas_by_id(id: AtlasId) -> &'static Atlas {
    match id {
        AtlasId::Standalone => &ATLASES[0],
        AtlasId::Pow2Neg40 => &ATLASES[1],
        AtlasId::Pow2Neg41 => &ATLASES[2],
        AtlasId::Pow2Neg45 => &ATLASES[3],
    }
}

/// Canonical JSON descriptor of an atlas as emitted in `primitive.atlas` / `B3.atlas`.
pub fn atlas_descriptor_json(atlas: &Atlas) -> V {
    json!({
        "id": atlas_id_str(atlas.id),
        "rule": atlas.rule,
        "sha256": atlas.sha256,
        "siteAllowance": b3_site_allowance(atlas),
        "siteExpectedT": b3_per_site_t(atlas),
    })
}

/// Typed refusal returned when `sites` B3 probes exceed the requested atlas's
/// certified share of the pool.
#[derive(Clone)]
pub struct AtlasRefusal {
    pub sites: u64,
    pub max_sites: N,
    pub required_ppb: u128,
    pub atlas: &'static Atlas,
    pub fits_with_atlas: Option<&'static str>,
}

impl std::fmt::Debug for AtlasRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AtlasRefusal")
            .field("sites", &self.sites)
            .field("max_sites", &self.max_sites)
            .field("required_ppb", &self.required_ppb)
            .field("atlas", &self.atlas.id)
            .field("fits_with_atlas", &self.fits_with_atlas)
            .finish()
    }
}

impl PartialEq for AtlasRefusal {
    fn eq(&self, other: &Self) -> bool {
        self.sites == other.sites
            && self.max_sites == other.max_sites
            && self.required_ppb == other.required_ppb
            && self.atlas.id == other.atlas.id
            && self.fits_with_atlas == other.fits_with_atlas
    }
}

impl Eq for AtlasRefusal {}

impl AtlasRefusal {
    pub fn refusal_text(&self) -> String {
        b3_refusal_text(self.sites, &self.max_sites, self.atlas)
    }
}

thread_local! {
    static LAST_B3_FACTS: std::cell::RefCell<Option<V>> = const { std::cell::RefCell::new(None) };
}

/// Record typed `kick_b3_atlas` facts for the current thread's refusal.
pub fn record_b3_refusal_facts(facts: V) {
    LAST_B3_FACTS.with(|c| *c.borrow_mut() = Some(facts));
}

/// Take the last typed `kick_b3_atlas` facts recorded on this thread.
pub fn take_b3_refusal_facts() -> Option<V> {
    LAST_B3_FACTS.with(|c| c.borrow_mut().take())
}

/// The standalone certified-digit atlas (`ATLASES[0]`).
pub fn b3_standalone() -> &'static Atlas {
    &ATLASES[0]
}

/// The atlas's per-site expected T as printed in a record, `num/den`.
pub fn b3_per_site_t(atlas: &Atlas) -> String {
    format!("{}/{}", atlas.t_num, atlas.t_den)
}

/// The atlas's per-site certified loss as printed in a record, `1/den`.
pub fn b3_site_allowance(atlas: &Atlas) -> String {
    format!("1/{}", atlas.allowance_den)
}

/// `required_ppb`: the half-diamond loss `sites` sites add up to, in parts per
/// billion of one. Each site's loss is `1/allowance_den` in half-diamond
/// distance, and the pool counts it at the rule's half-diamond weight.
pub fn b3_required_ppb(sites: u64, atlas: &Atlas) -> u128 {
    (u128::from(sites) * 1_000_000_000).div_ceil(atlas.allowance_den)
}

/// The `kick_b3_atlas` refusal text for `sites` sites against a pool that
/// fits `max_sites`.
pub fn b3_refusal_text(sites: u64, max_sites: &dyn std::fmt::Display, atlas: &Atlas) -> String {
    format!(
        "kick_b3_atlas: {sites} kick sites; the B3 atlas certifies at most {max_sites} per run \
         ({} each in half-diamond distance, counted at half weight, total below delta/2); required_ppb={}",
        b3_site_allowance(atlas),
        b3_required_ppb(sites, atlas)
    )
}

/// The B3 sites' certified loss in `unit`-sized pool units, rounded up: the
/// half-diamond bound itself, before the pool's weight.
pub fn b3_units(unit: &N, sites: u64, atlas: &Atlas) -> N {
    let den = N::from(atlas.allowance_den);
    (unit * sites + (&den - 1u32)) / den
}

/// What the B3 sites' loss takes from the pool under `rule`: the half-diamond
/// bound weighted by the rule, rounded up.
pub fn b3_charge(unit: &N, sites: u64, atlas: &Atlas, rule: &BudgetRule) -> N {
    rule.charge(ErrorUnit::HalfDiamond, &b3_units(unit, sites, atlas))
}

/// The most B3 sites a share of `share` units (of size `unit`) certifies under
/// `rule`: the largest count whose charge is strictly below the share.
pub fn b3_max_sites_in(share: &N, unit: &N, atlas: &Atlas, rule: &BudgetRule) -> N {
    if share.is_zero() {
        return N::zero();
    }
    let w = rule.weight(ErrorUnit::HalfDiamond);
    // charge(S) < share  <=>  ceil(S*unit/den) <= floor((share - 1) * w.den / w.num)
    let cap = (share - 1u32) * w.den / w.num;
    cap * N::from(atlas.allowance_den) / unit
}

/// Select the adaptive-B3 atlas for `sites` probes against a `share` of `unit`-sized
/// pool units under `rule`.
pub fn select_atlas_in(
    sites: u64,
    share: &N,
    unit: &N,
    rule: &BudgetRule,
    requested: AtlasRequest,
) -> std::result::Result<&'static Atlas, AtlasRefusal> {
    let fits = |a: &Atlas| -> bool { !share.is_zero() && b3_charge(unit, sites, a, rule) < *share };
    match requested {
        AtlasRequest::Auto => {
            for a in &ATLASES {
                if fits(a) {
                    return Ok(a);
                }
            }
            let a = b3_standalone();
            let max_sites = b3_max_sites_in(share, unit, a, rule);
            Err(AtlasRefusal {
                sites,
                max_sites,
                required_ppb: b3_required_ppb(sites, a),
                atlas: a,
                fits_with_atlas: None,
            })
        }
        AtlasRequest::Fixed(id) => {
            let a = atlas_by_id(id);
            if fits(a) {
                return Ok(a);
            }
            let fits_with = ATLASES.iter().find(|cand| fits(cand)).map(|c| atlas_id_str(c.id));
            let max_sites = b3_max_sites_in(share, unit, a, rule);
            Err(AtlasRefusal {
                sites,
                max_sites,
                required_ppb: b3_required_ppb(sites, a),
                atlas: a,
                fits_with_atlas: fits_with,
            })
        }
    }
}

/// Select the adaptive-B3 atlas for `sites` probes against `share` in `10^-60` units
/// (matching `BudgetRule::pool()`).
pub fn select_atlas(
    sites: u64,
    share: &N,
    rule: &BudgetRule,
    requested: AtlasRequest,
) -> std::result::Result<&'static Atlas, AtlasRefusal> {
    let unit = N::from(10u8).pow(60);
    select_atlas_in(sites, share, &unit, rule, requested)
}

/// Select the adaptive-B3 atlas and compute its 62-place pool allowance in `cfg` units.
fn b3_allowance_select(
    cfg: &PoolCfg,
    sites: u64,
    share: &N,
    rule: &BudgetRule,
    requested: AtlasRequest,
) -> std::result::Result<(&'static Atlas, N), AtlasRefusal> {
    let fits = |a: &Atlas| -> Option<N> {
        b3_allowance(cfg, sites, share, a, rule).ok()
    };
    match requested {
        AtlasRequest::Auto => {
            for a in &ATLASES {
                if let Some(allowance) = fits(a) {
                    return Ok((a, allowance));
                }
            }
            let a = b3_standalone();
            let max_sites = b3_max_sites_in(share, &cfg.scale, a, rule);
            Err(AtlasRefusal {
                sites,
                max_sites,
                required_ppb: b3_required_ppb(sites, a),
                atlas: a,
                fits_with_atlas: None,
            })
        }
        AtlasRequest::Fixed(id) => {
            let a = atlas_by_id(id);
            if let Some(allowance) = fits(a) {
                return Ok((a, allowance));
            }
            let fits_with = ATLASES
                .iter()
                .find(|cand| fits(cand).is_some())
                .map(|c| atlas_id_str(c.id));
            let max_sites = b3_max_sites_in(share, &cfg.scale, a, rule);
            Err(AtlasRefusal {
                sites,
                max_sites,
                required_ppb: b3_required_ppb(sites, a),
                atlas: a,
                fits_with_atlas: fits_with,
            })
        }
    }
}

/// The B3 sites' pool charge in pool units, rounded up, or the `kick_b3_atlas`
/// refusal when it does not stay strictly below `share`.
fn b3_allowance(cfg: &PoolCfg, sites: u64, share: &N, atlas: &Atlas, rule: &BudgetRule) -> Result<N> {
    // In pool units (scale = 10^62 * driver_factor), rounded up to 62
    // decimal places so the reservation prints as an exact decimal.
    let places = N::from(10u8).pow(62);
    let allowance = b3_charge(&places, sites, atlas, rule) * &cfg.driver_factor;
    if allowance >= *share {
        // The most sites that fit, from the share.
        let max_sites = b3_max_sites_in(share, &cfg.scale, atlas, rule);
        return Err(b3_refusal_text(sites, &max_sites, atlas));
    }
    Ok(allowance)
}

/// Expected T of `sites` B3 probes, rounded up once.
pub fn b3_phase_t(sites: u64, atlas: &Atlas) -> Result<u64> {
    u64::try_from(b3_atlas::phase_t(sites, atlas)).map_err(|_| "B3 range".into())
}

/// Accepted numeric parameter ranges for synthesis, CMA, B2, B3, QFT, and AQFT overlays.
pub fn parameter_ranges() -> V {
    json!({
        "schema": "forshor.synthesis-parameter-ranges/v1",
        "delta": "1e-2",
        "error_pool": "1/200",
        "max_error": {
            "format": "<digits>e-<scale>",
            "min_scale": 1,
            "max_scale": 60,
            "min_value": "1e-60",
            "exclusive_upper_bound": "5e-3"
        },
        "cma": {
            "gradient_width_W": { "stock": [4, 64], "extended": [4, 256] },
            "max_leaf_bits": { "min": 1, "empty_cutoff_behavior": "zero_catalytic_leaves" },
            "rest_methods": ["ross_selinger", "direct", "fallback", "mixed_fallback"]
        },
        "catalytic_b2": {
            "gradient_width_b": [4, 64]
        },
        "adaptive_b3": {
            "atlas": ["auto", "standalone", "2^-40", "2^-41", "2^-45"]
        },
        "qft_approximate": {
            "min_depth": 4,
            "max_error_exclusive_upper": "5e-3"
        },
        "aqft_driver": {
            "classic_m_min": 4,
            "ct_t_min": 1
        },
        "direct_table": {
            "base_bits": [12, 56],
            "extended_bits": [56.25, 72],
            "extended_basis": data::TABLE_EXT_72_BASIS,
            "extended_schema": data::TABLE_EXT_72_SCHEMA
        },
        "rotation_methods": ["ross_selinger", "direct", "fallback", "mixed_fallback"],
        "feeder_modes": [
            "pp_class_bundle_v1",
            "mixed_rounding_b1",
            "per_turn_exact_angle"
        ]
    })
}

/// 100% float-free exact integer `ceil(log2(eps_den / eps_num))` for `0 < eps_num <= eps_den`, floored at `1`.
fn ceil_log2_inv_exact(eps_num: &N, eps_den: &N) -> Result<u64> {
    if eps_num.is_zero() || eps_den.is_zero() || eps_num > eps_den {
        return Err("E:rot-pricing-eps: rotation epsilon must satisfy 0 < eps_num <= eps_den".into());
    }
    if eps_num == eps_den {
        return Ok(1);
    }
    let mut k = eps_den.bits().saturating_sub(eps_num.bits()).max(1);
    while (eps_num << (k as usize)) < *eps_den {
        k = k.checked_add(1).ok_or("E:rot-pricing-overflow")?;
    }
    while k > 1 && (eps_num << ((k - 1) as usize)) >= *eps_den {
        k -= 1;
    }
    Ok(k)
}

/// The refusal text of a direct rotation finer than the `1e-60` floor (the CLI maps it to `direct_below_floor`).
pub const DIRECT_BELOW_FLOOR: &str = "R:synthesis-table: direct precision below the 1e-60 floor";

/// 100% float-free exact `(k, 4k + 10)` direct bound at `eps_num / eps_den`, down to the `1e-60` floor.
pub fn direct_ext72_bound_exact(eps_num: &N, eps_den: &N) -> Result<(u32, u64)> {
    data::direct_ext_bound(eps_num, eps_den).map_err(|e| match e {
        data::DirectRefusal::BelowFloor => DIRECT_BELOW_FLOOR.to_string(),
        data::DirectRefusal::Zero => "R:synthesis-table: empty direct precision".to_string(),
        data::DirectRefusal::Overflow => "E:cost-overflow".to_string(),
    })
}

/// 100% float-free exact `pp_class_bundle_v1` pricing (honest `S4/FIT` ceiling).
pub fn price_pp_class_bundle_v1_exact(
    rotations: u64,
    bundle_sha256: &str,
    angle_classes: u64,
    mean_t_per_rot_milli: u64,
) -> Result<V> {
    if bundle_sha256.len() != 64
        || !bundle_sha256
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err("E:rot-pricing-sha256".into());
    }
    if !(1..=65_536).contains(&angle_classes) {
        return Err("E:pp-bundle-classes".into());
    }
    if !(1_000..=10_000_000).contains(&mean_t_per_rot_milli) {
        return Err("E:pp-bundle-rate".into());
    }
    let total_milli = u128::from(rotations)
        .checked_mul(u128::from(mean_t_per_rot_milli))
        .ok_or("E:rot-pricing-overflow")?;
    let total_t_ceil = total_milli.div_ceil(1_000);
    Ok(json!({
        "mode": "pp_class_bundle_v1",
        "schema": "forshor.pp-class-bundle/v1",
        "bundle_sha256": bundle_sha256,
        "angle_classes": angle_classes,
        "mean_t_per_rot_milli": mean_t_per_rot_milli,
        "rotations": rotations,
        "total_t_milli": total_milli.to_string(),
        "total_t_ceil": total_t_ceil.to_string(),
        "cost_basis": "FIT",
        "max_assurance": "S4"
    }))
}

/// 100% float-free exact `mixed_rounding_b1` pricing (honest `S4/BOUND` ceiling).
/// Requires `fresh_rng == true` (stale RNG refused fail-closed with `E:seed-not-fresh`).
pub fn price_mixed_rounding_b1_exact(
    rotations: u64,
    precision_bits: u64,
    catalyst_bits: u64,
    fresh_rng: bool,
    eps_num: &N,
    eps_den: &N,
) -> Result<V> {
    if !fresh_rng {
        return Err("E:seed-not-fresh".into());
    }
    if !(4..=64).contains(&catalyst_bits) {
        return Err("E:mixed-rounding-catalyst".into());
    }
    if precision_bits < 2 || precision_bits > catalyst_bits {
        return Err("E:mixed-rounding-precision".into());
    }
    let k_bits = ceil_log2_inv_exact(eps_num, eps_den)?;
    if eps_den * 5u32 >= (eps_num << ((2 * precision_bits) as usize)) {
        return Err("E:mixed-rounding-eps".into());
    }
    // Every rotation is one catalytic site kick: the one site law prices it.
    let per_rot = u32::try_from(catalyst_bits)
        .ok()
        .and_then(|b| tariffs::load_free_site(b, true))
        .map(|(_, t, _, _)| u128::from(t))
        .ok_or("E:mixed-rounding-catalyst")?;
    let prep_t = u128::from(catalyst_bits - 3) * (4 * u128::from(k_bits) + 10) + 1;
    let total_t = per_rot
        .checked_mul(u128::from(rotations))
        .and_then(|v| v.checked_add(prep_t))
        .ok_or("E:rot-pricing-overflow")?;
    Ok(json!({
        "mode": "mixed_rounding_b1",
        "precision_bits": precision_bits,
        "catalyst_bits": catalyst_bits,
        "fresh_rng": fresh_rng,
        "rotations": rotations,
        "per_rot_t": per_rot.to_string(),
        "prep_t": prep_t.to_string(),
        "total_t_ceil": total_t.to_string(),
        "cost_basis": "BOUND",
        "max_assurance": "S4"
    }))
}

/// 100% float-free exact `per_turn_exact_angle` pricing (unified with `rotation_pricing.rs`:
/// exact 1-to-1 `turn_denominators.len() == rotations` coverage, non-zero T for non-Clifford rotations,
/// and honest `S2/MODEL` ceiling for caller-supplied uncertified turn denominators).
pub fn price_per_turn_exact_angle(
    rotations: u64,
    turn_denominators: &[u64],
    eps_num: &N,
    eps_den: &N,
) -> Result<V> {
    if turn_denominators.is_empty()
        || turn_denominators.len() > 64
        || turn_denominators.iter().any(|&d| d == 0)
    {
        return Err("E:rot-pricing-turn-den".into());
    }
    let k_bits = ceil_log2_inv_exact(eps_num, eps_den)?;
    if rotations > 0 && (turn_denominators.len() as u64) != rotations {
        return Err("E:rot-pricing-turn-coverage".into());
    }
    let mut clifford_cnt = 0u64;
    let mut exact_t_cnt = 0u64;
    let mut synth_cnt = 0u64;
    for &d in turn_denominators {
        if matches!(d, 1 | 2 | 4) {
            clifford_cnt += 1;
        } else if d == 8 {
            exact_t_cnt += 1;
        } else {
            synth_cnt += 1;
        }
    }
    if rotations > 0 && exact_t_cnt == 0 && synth_cnt == 0 {
        return Err("E:rot-pricing-zero-t".into());
    }
    if rotations == 0 {
        return Ok(json!({
            "mode": "per_turn_exact_angle",
            "turn_denominators": turn_denominators,
            "clifford_turns": clifford_cnt,
            "exact_t_turns": exact_t_cnt,
            "synthesized_turns": synth_cnt,
            "rotations": 0,
            "total_t_num": "0",
            "total_t_den": "1",
            "total_t_ceil": "0",
            "cost_basis": "EXACT",
            "max_assurance": "S5"
        }));
    }
    // Exact integer upper bound per synthesized turn: (3075 * k_bits + 860) / 1000 milli-T
    let synth_milli = 3_075u128 * u128::from(k_bits) + 860;
    let total_num = u128::from(exact_t_cnt)
        .checked_mul(1_000)
        .and_then(|v| {
            u128::from(synth_cnt)
                .checked_mul(synth_milli)
                .and_then(|s| v.checked_add(s))
        })
        .ok_or("E:rot-pricing-overflow")?;
    let total_den = 1_000u128;
    let total_t_ceil = total_num.div_ceil(total_den);
    Ok(json!({
        "mode": "per_turn_exact_angle",
        "turn_denominators": turn_denominators,
        "clifford_turns": clifford_cnt,
        "exact_t_turns": exact_t_cnt,
        "synthesized_turns": synth_cnt,
        "rotations": rotations,
        "total_t_num": total_num.to_string(),
        "total_t_den": total_den.to_string(),
        "total_t_ceil": total_t_ceil.to_string(),
        "cost_basis": "MODEL",
        "max_assurance": "S2"
    }))
}

fn fields(v: &V, allowed: &[&str]) -> Result<()> {
    for key in v.as_object().ok_or("expected object")?.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(format!("unsupported field: {key}"));
        }
    }
    Ok(())
}
fn nat(v: &V) -> Result<u64> {
    v.as_u64()
        .ok_or_else(|| "missing or out of range unsigned integer".into())
}
fn method(v: &V) -> Result<&str> {
    match v.as_str() {
        Some(m @ (RS | "direct" | "fallback" | "mixed_fallback")) => Ok(m),
        _ => Err(format!("unsupported rotation method: {v}")),
    }
}
fn channel(m: &str) -> bool {
    matches!(m, "fallback" | "mixed_fallback")
}

/// Mean for an uncarved reference rotation pool, shared by HRS.
pub fn reference_rate(rotations: u64, method: &str) -> Result<f64> {
    Rates::new(&pool(), rotations, Precision::Reference)?.rate(method)
}

/// Use the exact per-use share for direct-grid lookup, even when the fit
/// consumes a rounded rate from the reference model.
pub fn preparation_rate(
    numerator: N,
    denominator: N,
    model_input: f64,
    method: &str,
) -> Result<f64> {
    if numerator.is_zero() || numerator >= denominator || !(0.0 < model_input && model_input < 1.0)
    {
        return Err("invalid preparation share".into());
    }
    Rates::at(
        &numerator,
        &denominator,
        model_input,
        rs(model_input),
        method,
    )
}

// 60-place ceilings, two halvings, and driver tails through 4398 bits times 44/7.
fn driver_factor() -> N {
    N::from(7u8) << 4400usize
}
fn scale() -> N {
    N::from(10u8).pow(62) * driver_factor()
}
fn pool() -> N {
    scale() / 200u32
}
fn pi() -> N {
    N::from(314159265358979323846264338328u128) * N::from(10u8).pow(33) * driver_factor()
}
fn gcd_n(mut a: N, mut b: N) -> N {
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}
fn reduce_n(num: N, den: N) -> (N, N) {
    if num.is_zero() {
        return (N::zero(), N::from(1u8));
    }
    let g = gcd_n(num.clone(), den.clone());
    (num / &g, den / g)
}

/// Exact float-free error-pool scaling context for an arbitrary rational `0 < delta < 1`
/// (rotation pool `delta / 2`). When `delta == 1/100` (`"1e-2"`), `s_factor == 1`,
/// `scale == scale()`, `pool == pool()`, and every computation is bit-identical to default.
struct PoolCfg {
    delta_num: N,
    delta_den: N,
    delta_label: String,
    pool_str: String,
    half_pool_str: String,
    s_factor: N,
    driver_factor: N,
    scale: N,
    pool: N,
    pi: N,
}

impl PoolCfg {
    fn default_1e2() -> Self {
        let base_df = driver_factor();
        let base_scale = scale();
        let base_pool = &base_scale / 200u32;
        Self {
            delta_num: N::from(1u8),
            delta_den: N::from(100u8),
            delta_label: "1e-2".into(),
            pool_str: "1/200".into(),
            half_pool_str: "1/400".into(),
            s_factor: N::from(1u8),
            driver_factor: base_df,
            scale: base_scale,
            pool: base_pool,
            pi: pi(),
        }
    }

    fn from_delta(delta_num: &N, delta_den: &N, delta_label: &str) -> Result<Self> {
        if delta_num.is_zero() || delta_den.is_zero() || delta_num >= delta_den {
            return Err("invalid delta".into());
        }
        let (dn, dd) = reduce_n(delta_num.clone(), delta_den.clone());
        if dn == N::from(1u8) && dd == N::from(100u8) && delta_label == "1e-2" {
            return Ok(Self::default_1e2());
        }
        let (hn, hd) = reduce_n(dn.clone(), &dd * 2u32);
        let (qn, qd) = reduce_n(hn.clone(), &hd * 2u32);
        let base_scale = scale();
        let g = gcd_n(base_scale.clone(), hd.clone());
        let s_factor = &hd / &g;
        let eff_scale = &base_scale * &s_factor;
        let eff_pool = (&base_scale / &g) * &hn;
        let eff_df = driver_factor() * &s_factor;
        let eff_pi = pi() * &s_factor;
        Ok(Self {
            delta_num: dn,
            delta_den: dd,
            delta_label: delta_label.to_string(),
            pool_str: format!("{hn}/{hd}"),
            half_pool_str: format!("{qn}/{qd}"),
            s_factor,
            driver_factor: eff_df,
            scale: eff_scale,
            pool: eff_pool,
            pi: eff_pi,
        })
    }

    fn is_default_1e2(&self) -> bool {
        self.delta_num == N::from(1u8) && self.delta_den == N::from(100u8)
    }

    fn amount(&self, n: &N) -> String {
        if n.is_zero() {
            return "0".into();
        }
        if (n % &self.driver_factor).is_zero() {
            let value = (n / &self.driver_factor).to_string();
            let digits = value.trim_end_matches('0');
            let power = 62 - (value.len() - digits.len());
            format!("{digits}e-{power}")
        } else {
            format!("{n}/{}", self.scale)
        }
    }

    fn ceiling(&self, v: &V) -> Result<N> {
        let (digits, exp) = v
            .as_str()
            .and_then(|s| s.split_once("e-"))
            .ok_or("expected ceiling units e-scale")?;
        let power = exp.parse::<u32>().map_err(|_| "ceiling scale")?;
        if !(1..=60).contains(&power)
            || digits.len() > 60
            || digits.starts_with('0')
            || !digits.bytes().all(|b| b.is_ascii_digit())
            || exp != power.to_string()
        {
            return Err("unsupported ceiling".into());
        }
        let value = digits.parse::<N>().map_err(|_| "invalid ceiling")?
            * N::from(10u8).pow(62 - power)
            * &self.driver_factor;
        if value >= self.pool {
            return Err("error_pool_exhausted".into());
        }
        Ok(value)
    }

    fn preparation(&self, available: &N) -> N {
        (&self.pool / 10u32).min(available / 2u32)
    }

    fn b2_width(&self, sites: u64, share: &N) -> Result<u64> {
        let need = &self.pi * sites;
        (4..=64)
            .find(|b| need <= share << *b)
            .ok_or_else(|| "B2 rounding exceeds share".into())
    }
}

fn rs(eps: f64) -> f64 {
    (3.075 * (1.0 / eps).log2() + 0.86).max(1.0)
}

#[derive(Clone, Copy, PartialEq)]
enum Precision {
    // No construction has carved out an allowance. The base fit uses
    // floating 0.005 / R; overlays use the exact fraction 1/(200 R).
    Reference,
    // The fit rounds down. Direct and KLMPP still see the exact share.
    Allocated,
    // Standalone CMA passes the downward-rounded fit tolerance to all methods.
    Cma,
}
struct Rates {
    num: N,
    den: N,
    eps: f64,
    downward: f64,
    rs_input: f64,
    fit: f64,
}
impl Rates {
    // Match Fraction -> float, including the downward rounding of a carved pool.
    fn new(share: &N, r: u64, precision: Precision) -> Result<Self> {
        Self::new_in(&PoolCfg::default_1e2(), share, r, precision)
    }
    fn new_in(cfg: &PoolCfg, share: &N, r: u64, precision: Precision) -> Result<Self> {
        if r == 0 || share.is_zero() {
            return Err("empty synthesis share or census".into());
        }
        let den = &cfg.scale * r;
        let gap = den.bits() - share.bits();
        let unit = gap + 52 + u64::from((share << gap) < den);
        if unit > 1022 {
            return Err("synthesis precision outside normal float range".into());
        }
        let scaled = share << unit;
        let lower = &scaled / &den;
        let twice = (&scaled % &den) * 2u32;
        let floor = lower.to_u64().ok_or("precision range")?;
        let mut bits = floor;
        if twice > den || (twice == den && bits % 2 == 1) {
            bits += 1
        }
        let factor = 2f64.powi(-(unit as i32));
        let down = floor as f64 * factor;
        if precision == Precision::Cma {
            return Ok(Self {
                num: lower,
                den: N::from(1u8) << unit,
                eps: down,
                downward: down,
                rs_input: down,
                fit: rs(down),
            });
        }
        let nearest = bits as f64 * factor;
        let rs_input = if precision == Precision::Reference && cfg.is_default_1e2() {
            0.005 / r as f64
        } else if precision == Precision::Reference {
            nearest
        } else {
            down
        };
        Ok(Self {
            num: share.clone(),
            den,
            eps: nearest,
            downward: down,
            rs_input,
            fit: rs(rs_input),
        })
    }
    fn rate(&self, m: &str) -> Result<f64> {
        Self::at(&self.num, &self.den, self.eps, self.fit, m)
    }
    fn at(num: &N, den: &N, eps: f64, fit: f64, m: &str) -> Result<f64> {
        let x = (1.0 / (2.0 * eps)).log2();
        match m {
            RS => Ok(fit),
            "fallback" => sampled_rate(num, den, RotationMode::Fallback, 1.03 * x + 5.75),
            "mixed_fallback" => sampled_rate(num, den, RotationMode::Mixed, 0.53 * x + 4.86),
            // The pinned table up to 2^-72, then the computed `4k + 10` bound down to the 1e-60 floor.
            "direct" => match data::DIRECT.iter().find(|(d, _)| num * 2u32 * *d >= *den) {
                Some((_, t)) => Ok(*t),
                None => match data::direct_ext_bound(num, den) {
                    Ok((_, t)) => Ok(t as f64),
                    Err(data::DirectRefusal::BelowFloor) => Err(DIRECT_BELOW_FLOOR.into()),
                    Err(data::DirectRefusal::Zero) => Err("R:synthesis-table: empty direct precision".into()),
                    Err(data::DirectRefusal::Overflow) => Err("E:cost-overflow".into()),
                },
            },
            _ => Err("unsupported rotation method".into()),
        }
    }
}
/// T per rotation of a sampled-channel method at per-use share `num/den`: the pinned table's
/// sampled mean at diamond precision `2 * num/den` (the point the linear law's
/// `x = log2(1/(2 eps))` refers to). Floor: never below `legacy`, the earlier linear law, so no
/// price moves down. A site finer than every table row is charged the constructive direct bound
/// (priced, never refused).
fn sampled_rate(num: &N, den: &N, mode: RotationMode, legacy: f64) -> Result<f64> {
    let diamond = BigRat::from_biguints(num * 2u32, den.clone()).map_err(|e| e.reason)?;
    match sampled_mean_t(mode, &diamond) {
        Ok(mean) => Ok(rat_to_f64(&mean.mean_T).max(legacy)),
        // Past the 1e-60 floor of the direct bound, fallback/mixed still price at the legacy law
        // while the CLI marks the site unranked (`wait`).
        Err(ref e) if e.code == "E:direct-below-floor" => Ok(legacy),
        Err(e) => Err(e.reason),
    }
}
// Correctly rounded `num/den` for a positive rational: 62-bit quotient plus a sticky bit.
fn rat_to_f64(r: &BigRat) -> f64 {
    let n = r.num.magnitude();
    let d = &r.den;
    let shift = 62i64 + d.bits() as i64 - n.bits() as i64;
    let (a, b) = if shift >= 0 { (n << shift as usize, d.clone()) } else { (n.clone(), d << (-shift) as usize) };
    let mut q = (&a / &b).to_u64().unwrap_or(u64::MAX);
    if !(&a % &b).is_zero() {
        q |= 1;
    }
    q as f64 * 2f64.powi(-(shift as i32))
}
fn prep_t_in(cfg: &PoolCfg, bits: u64, share: &N, m: &str) -> Result<f64> {
    let count = bits
        .checked_sub(3)
        .filter(|r| *r > 0)
        .ok_or("gradient below 4 bits")?;
    let rate = if m == RS {
        rs(Rates::new_in(cfg, share, 1, Precision::Allocated)?.downward / count as f64)
    } else {
        Rates::new_in(cfg, share, count, Precision::Allocated)?.rate(m)?
    };
    Ok(count as f64 * rate + 1.0)
}
fn prep_precision_in(cfg: &PoolCfg, bits: u64, share: &N, method: &str) -> Result<V> {
    if bits == 0 {
        return Ok(V::Null);
    }
    let count = bits.checked_sub(3).ok_or("preparation width")?;
    let rates = Rates::new_in(cfg, share, count, Precision::Allocated)?;
    let fit = if method == RS {
        Rates::new_in(cfg, share, 1, Precision::Allocated)?.downward / count as f64
    } else {
        rates.eps
    };
    Ok(json!({"share":cfg.amount(share),"count":count,"per_use_down":rates.downward,"model_input":fit}))
}

fn answer_in(
    cfg: &PoolCfg,
    q: u64,
    t: f64,
    expected: bool,
    attribution: V,
    share: &N,
    rotations: u64,
) -> Result<V> {
    if !t.is_finite() || t <= 0.0 || q == 0 {
        return Err("invalid price".into());
    }
    let remaining = cfg.amount(share);
    let allocated = if rotations == 0 { "0" } else { &remaining };
    let unused = if rotations == 0 { &remaining } else { "0" };
    let per_use = if rotations == 0 {
        None
    } else {
        Some(Rates::new_in(cfg, share, rotations, Precision::Allocated)?.downward)
    };
    let reserved = if share > &cfg.pool {
        return Err("error_pool_exhausted".into());
    } else {
        &cfg.pool - share
    };
    let leaf_items = attribution.get("leaf_items").cloned();
    let mut out = json!({
        "Q": q, "T": t, "T_kind": if expected {"expected"} else {"deterministic"},
        "delta": cfg.delta_label, "attribution": attribution,
        "assumptions": {
            "epoch": "ab1f8887b1b50e56", "n": 2048,
            "scope": "one logical run, conditional on checked inputs",
            "rates": "Ross-Selinger FIT; fallback and mixed KLMPP means at diamond 2 eps; direct upper 95% next finer grid",
            "channel_qubits": "one shared clean measured ancilla if any fallback channel runs",
            "direct_file_sha256": data::TABLE
        },
        "remaining_error_budget": remaining,
        "error_budget": {
            "pool": cfg.pool_str, "for_rotations": allocated, "rotation_count": rotations,
            "per_use_down":per_use,
            "unallocated": unused, "reserved_before_rotations": cfg.amount(&reserved)
        }
    });
    if let Some(items) = leaf_items {
        out["leaf_items"] = items;
    }
    Ok(out)
}
fn leaf_method<'a>(sub: &'a V, triple: bool) -> Result<Option<&'a str>> {
    if let Some(p) = sub.get("submitted_primitive") {
        if sub.get("submitted_phase_leaf").is_some() {
            return Err("R:leaf-twice".into());
        }
        let scope = if triple { "ptp" } else { "pp" };
        if p["schema"] == "forshor.primitive-selection/v1" && p["scope"] == scope {
            if p["backend"] == B2 && fields(p, &["schema", "scope", "backend"]).is_ok() {
                return Ok(Some(B2));
            }
            if p["backend"] == B3 && fields(p, &["schema", "scope", "backend", "atlas"]).is_ok() {
                let _ = AtlasRequest::parse_opt(p.get("atlas"))?;
                return Ok(Some(B3));
            }
        }
        return Err("unsupported primitive or scope".into());
    }
    let Some(leaf) = sub.get("submitted_phase_leaf") else {
        return Ok(None);
    };
    if leaf["schema"] != "forshor.phase-leaf/v1" {
        return Err("phase leaf schema".into());
    }
    match leaf["form"].as_str() {
        Some("rotations") => {
            fields(leaf, &["schema", "form", "method"])?;
            let m = method(&leaf["method"])?;
            if m == RS {
                return Err("omit default RS phase leaf".into());
            }
            Ok(Some(m))
        }
        Some("uniform") => {
            fields(leaf, &["schema", "form"])?;
            Ok(Some(B2))
        }
        Some(SIGNED) => {
            fields(leaf, &["schema", "form"])?;
            Ok(Some(SIGNED))
        }
        Some("cma") => {
            fields(
                leaf,
                &["schema", "form", "max_error", "max_leaf_bits", "rest"],
            )?;
            Ok(Some("cma"))
        }
        _ => Err("unsupported leaf or scope".into()),
    }
}

/// Fast census pre-check for a full-board grow design with a leaf or primitive before
/// running catalytic step round factorizations (`step_changes`). When no catalytic step
/// declares `max_leaf_bits`, each catalytic step removes all of its rotations, so both
/// `R:leaf-no-site` and `kick_b3_atlas` can be decided in milliseconds from the component
/// census alone.
pub fn precheck_full_b3_and_leaf(
    binding: &V,
    row: &V,
    delta_num: &N,
    delta_den: &N,
    delta_label: &str,
) -> Result<()> {
    let req = &binding["request"];
    let sub = &binding["submitted"];
    if binding["board"] != "full" || req["overflow"] != "grow" {
        return Ok(());
    }
    let Ok(Some(leaf)) = leaf_method(sub, false) else {
        return Ok(());
    };
    let cfg = PoolCfg::from_delta(delta_num, delta_den, delta_label)?;
    full::precheck(req, sub, row, Some(leaf), &cfg)
}

/// `ledger` must be the caller's trusted coherent reference row for this request.
pub fn derive(binding: &V, product: &V, ledger: Option<&V>) -> Result<V> {
    derive_with_delta(binding, product, ledger, &N::from(1u8), &N::from(100u8), "1e-2")
}

/// Delta-parameterized variant of `derive`: exact float-free error pool `delta / 2`
/// (`delta = delta_num / delta_den`), enabling native multi-`delta` catalyst re-sizing
/// for `catalyticB2` (and consistent pool accounting across all synthesis routes).
pub fn derive_with_delta(
    binding: &V,
    product: &V,
    ledger: Option<&V>,
    delta_num: &N,
    delta_den: &N,
    delta_label: &str,
) -> Result<V> {
    let cfg = PoolCfg::from_delta(delta_num, delta_den, delta_label)?;
    let req = &binding["request"];
    let sub = &binding["submitted"];
    let triple = match binding["board"].as_str() {
        Some("ptp") => true,
        Some("pp" | "full") => false,
        _ => return Err("board".into()),
    };
    // The product boards score 2048-bit operands; a smaller `widths` request
    // (checked by the product validator) is priced by the same leaf census, so
    // leaf options can be checked at small sizes. The full board scores the
    // run's own operand width, the reference ledger's `yW` (2048 without one).
    let run_n = ledger
        .and_then(|l| l["widths"]["yW"].as_u64())
        .unwrap_or(u64::from(forshor_schema::geometry::PRIMARY_N));
    let declared = req
        .get("widths")
        .or_else(|| req.get("operand_widths"))
        .and_then(|w| w.get(0))
        .map_or(Some(if binding["board"] == "full" { run_n } else { 2048 }), V::as_u64);
    let width_ok = product["width"].as_u64().is_some_and(|w| {
        (1..=u64::from(forshor_schema::geometry::MAX_N)).contains(&w)
            && Some(w) == declared
            && (binding["board"] != "full" || w == run_n)
            && (binding["board"] == "full" || w <= 2048)
    });
    if product["ok"] != true
        || !width_ok
        || product["mode"] != req["mode"]
        || req["mode"]
            != if triple {
                "PhaseTripleProduct"
            } else {
                "PhaseProduct"
            }
        || product["tree"] != req.get("tree").is_some()
        || !req["exact_widths"].is_boolean()
        || (binding["board"] == "full" && req["exact_widths"] != true)
    {
        return Err("checked product mismatch".into());
    }
    let internal = req["overflow"] == "shave";
    let leaf = leaf_method(sub, triple)?;
    let sliced = req["sliced_add"] == true;
    let scratch_neg = req["scratch_negation"] == true;
    let product_board = binding["board"] != "full";
    if (!internal && req["overflow"] != "grow")
        || (sliced && scratch_neg)
        || (internal && (sliced || scratch_neg))
        || (!product_board && (scratch_neg || sliced))
        || (product["sliced_add"] == true) != sliced
        || (product["scratch_negation"] == true) != scratch_neg
        || product["overflow"] != req["overflow"]
    {
        return Err("unsupported synthesis route: shave, scratch negation or sliced add".into());
    }
    if binding["board"] == "full" {
        let row = ledger.ok_or("missing coherent component ledger")?;
        if internal != (row["borrow"] == "internal")
            // A B2 kick replaces each synthesised rotation of the walk, as on
            // the product board; signed and cma leaves change the walk's
            // own shells and are priced inside it (`phase_leaf`).
            || internal && matches!(leaf, Some(SIGNED | "cma" | B3))
        {
            return Err("different product shell required for J5".into());
        }
        if row.get("request").is_some_and(|request| request != req) {
            return Err("component ledger request mismatch".into());
        }
        full::price(req, sub, row, leaf, &cfg)
    } else {
        fields(
            sub,
            &[
                "submitted_phase_leaf",
                "submitted_primitive",
                "submitted_readout",
            ],
        )?;
        if sub
            .get("submitted_readout")
            .is_some_and(|v| triple || (v != "coherent" && v != "semiclassical"))
        {
            return Err("standalone readout".into());
        }
        single::price(
            req,
            product,
            sub,
            leaf.unwrap_or(RS),
            triple,
            &cfg,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Site eps = num/den; the sampled table is keyed at diamond 2*eps, so den = 2*10^k gives the row 10^-k.
    fn price(k: u32, m: &str) -> f64 {
        let den = N::from(2u8) * N::from(10u8).pow(k);
        let eps = 0.5 * 10f64.powi(-(k as i32));
        Rates::at(&N::from(1u8), &den, eps, 0.0, m).unwrap()
    }

    #[test]
    fn fallback_charges_the_sampled_mean_per_rotation() {
        assert_eq!(price(12, "fallback"), 47.96827707819494);
        assert_eq!(price(15, "fallback"), 58.31655493263014);
    }

    #[test]
    fn mixed_fallback_charges_the_sampled_mean_per_rotation() {
        assert_eq!(price(12, "mixed_fallback"), 26.117946707385506);
        assert_eq!(price(15, "mixed_fallback"), 31.341787685908045);
    }

    #[test]
    fn mixed_fallback_floor_keeps_the_linear_law_where_the_table_is_lower() {
        // k = 6: table 14.9985... is below the linear law 0.53*x+4.86 = 15.4237...; no price moves down.
        let x = (1.0f64 / 1e-6).log2();
        assert_eq!(price(6, "mixed_fallback"), 0.53 * x + 4.86);
        assert!(price(6, "mixed_fallback") > 14.998521694697235);
    }

    #[test]
    fn out_of_panel_site_is_priced_at_the_constructive_bound_not_refused() {
        // 2*eps = 1e-16 is finer than every row: 4*ceil(log2(1e16)) + 10 = 226.
        assert_eq!(price(16, "fallback"), 226.0);
        assert_eq!(price(16, "mixed_fallback"), 226.0);
    }

    fn k2_band() -> V {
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

    #[test]
    fn b3_allowance_is_the_union_bound_rounded_up() {
        let cfg = PoolCfg::default_1e2();
        let rule = BudgetRule::ACTIVE;
        let a = b3_allowance(&cfg, 63_750, &cfg.pool, b3_standalone(), &rule).unwrap();
        // 63750 / 225e9 = 2.8333...e-7 in half-diamond distance, charged at half
        // weight: 1.41666...e-7, up to 62 places.
        assert_eq!(cfg.amount(&a), "14166666666666666666666666666666666666666666666666666667e-62");
        // Strictly below delta/2 once halved: sites * 1/225e9 < 1/100.
        assert!(b3_allowance(&cfg, 2_249_999_999, &cfg.pool, b3_standalone(), &rule).is_ok());
        let e = b3_allowance(&cfg, 2_250_000_000, &cfg.pool, b3_standalone(), &rule).unwrap_err();
        assert!(e.starts_with("kick_b3_atlas: 2250000000 kick sites; the B3 atlas certifies at most 2249999999"), "{e}");
        assert_eq!(b3_phase_t(63_750, b3_standalone()).unwrap(), 72_675_638);
        assert_eq!(b3_phase_t(100, b3_standalone()).unwrap(), b3_standalone().t_num);
    }

    #[test]
    fn b3_charge_follows_the_rule() {
        let unit = N::from(10u8).pow(62);
        let raw = b3_units(&unit, 63_750, b3_standalone());
        assert_eq!(b3_charge(&unit, 63_750, b3_standalone(), &BudgetRule::V120PoolDelta), raw);
        assert_eq!(
            b3_charge(&unit, 63_750, b3_standalone(), &BudgetRule::V111BLite),
            (&raw + 1u32) / 2u32
        );
    }

    #[test]
    fn b3_max_sites_is_the_largest_strictly_fitting_count() {
        let unit = N::from(10u8).pow(62);
        let share = &unit / 200u32;
        let atlas = b3_standalone();
        for rule in [BudgetRule::V111BLite, BudgetRule::V120PoolDelta] {
            let m = b3_max_sites_in(&share, &unit, atlas, &rule);
            let m64 = u64::try_from(&m).unwrap();
            assert!(b3_charge(&unit, m64, atlas, &rule) < share);
            assert!(b3_charge(&unit, m64 + 1, atlas, &rule) >= share);
        }
    }

        fn ptp_k2_band() -> V {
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

    fn dummy_pp_product(overflow: &str, sliced: bool, scratch: bool) -> (V, V) {
        let req = json!({
            "mode": "PhaseProduct",
            "bands": [k2_band()],
            "exact_widths": true,
            "overflow": overflow,
            "sliced_add": sliced,
            "scratch_negation": scratch
        });
        let product = if overflow == "shave" {
            json!({
                "ok": true, "width": 2048, "mode": "PhaseProduct", "tree": false,
                "overflow": "shave", "sliced_add": false, "scratch_negation": false,
                "nodes": [[13, -1, 0, 6561]],
                "graph": [{"width": 2048, "band": null, "common": 0, "children": []}],
                "resources": {
                    "Q": 4096,
                    "base": 8000000,
                    "counts": {"rotation": 4000000}
                }
            })
        } else {
            json!({
                "ok": true, "width": 2048, "mode": "PhaseProduct", "tree": false,
                "overflow": "grow", "sliced_add": sliced, "scratch_negation": scratch,
                "nodes": [[2048, -1, 0, 1]],
                "graph": [{"width": 2048, "band": null, "common": 0, "children": []}],
                "resources": {
                    "Q": 4096,
                    "base_T": "100000000",
                    "rotations": "4096"
                }
            })
        };
        (req, product)
    }

    #[test]
    fn cma_tight_error_and_small_cutoff_and_ranges() {
        let (req, product) = dummy_pp_product("grow", false, false);
        // 1e-30 CMA extends W > 64 cleanly.
        let binding_tight = json!({
            "board": "pp",
            "request": req,
            "submitted": {
                "submitted_phase_leaf": {
                    "schema": "forshor.phase-leaf/v1",
                    "form": "cma",
                    "max_error": "1e-30"
                }
            }
        });
        let res = derive(&binding_tight, &product, None).expect("cma 1e-30");
        assert!(res["attribution"]["gradient"].as_u64().unwrap() > 64);

        // max_leaf_bits below smallest leaf (4096) returns clean zero-catalytic passthrough.
        let binding_small = json!({
            "board": "pp",
            "request": req,
            "submitted": {
                "submitted_phase_leaf": {
                    "schema": "forshor.phase-leaf/v1",
                    "form": "cma",
                    "max_error": "1e-6",
                    "max_leaf_bits": 8
                }
            }
        });
        let res_small = derive(&binding_small, &product, None).expect("cma cutoff 8");
        assert_eq!(res_small["attribution"]["gradient"], 0);
        assert_eq!(res_small["attribution"]["rest_rotations"], 4096);

        let ranges = parameter_ranges();
        assert_eq!(ranges["cma"]["gradient_width_W"]["extended"], json!([4, 256]));
    }

    #[test]
    fn regression_shave_cma_uses_honest_af_b2r_no_free_multiplication() {
        // Standalone shave PP CMA MUST NOT undercount digital multiplication.
        // At threshold = 512 and threshold = 1025, shave CMA uses AF-B2r and is >= grow CMA (~30.7M / ~39.2M).
        for (threshold, min_t) in [(512u64, 100_000_000.0f64), (1025u64, 150_000_000.0f64)] {
            let mut band = k2_band();
            band["threshold"] = json!(threshold);
            let req = json!({
                "mode": "PhaseProduct",
                "bands": [band],
                "exact_widths": true,
                "overflow": "shave",
                "sliced_add": false,
                "scratch_negation": false
            });
            let product = json!({
                "ok": true, "width": 2048, "mode": "PhaseProduct", "tree": false,
                "overflow": "shave", "sliced_add": false, "scratch_negation": false,
                "nodes": [[511, -1, 0, 9]],
                "graph": [{"width": 2048, "band": null, "common": 0, "children": []}],
                "resources": {"Q": 4096, "base": 8000000, "counts": {"rotation": 4000000}}
            });
            let binding = json!({
                "board": "pp",
                "request": req,
                "submitted": {
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "cma",
                        "max_error": "25e-5"
                    }
                }
            });
            let res = derive(&binding, &product, None)
                .unwrap_or_else(|e| panic!("shave cma th={threshold}: {e}"));
            let t = res["T"].as_f64().unwrap();
            assert!(t >= min_t, "shave CMA undercount at th={threshold}: T={t} < {min_t}");
            assert_eq!(res["attribution"]["kick_form"], "b2r");
            assert!(res["Q"].as_u64().unwrap() >= 4150);
        }
        // Also works cleanly when `tap_merge = true` on `req` (no `p["nodes"]` mismatch!).
        let mut req = json!({
            "mode": "PhaseProduct",
            "bands": [k2_band()],
            "exact_widths": true,
            "overflow": "shave",
            "sliced_add": false,
            "scratch_negation": false,
            "tap_merge": true
        });
        let product = json!({
            "ok": true, "width": 2048, "mode": "PhaseProduct", "tree": false,
            "overflow": "shave", "sliced_add": false, "scratch_negation": false,
            "nodes": [[13, -1, 0, 6561]],
            "graph": [{"width": 2048, "band": null, "common": 0, "children": []}],
            "resources": {"Q": 4096, "base": 8000000, "counts": {"rotation": 4000000}}
        });
        let binding = json!({
            "board": "pp",
            "request": req,
            "submitted": {
                "submitted_phase_leaf": {
                    "schema": "forshor.phase-leaf/v1",
                    "form": "cma",
                    "max_error": "25e-5"
                }
            }
        });
        let res = derive(&binding, &product, None).expect("shave tap_merge + cma");
        assert!(res["T"].as_f64().unwrap() > 10_000_000.0);
        // Tight error 1e-30 works on shave CMA too (extended W > 64).
        req.as_object_mut().unwrap().remove("tap_merge");
        let tight = json!({
            "board": "pp",
            "request": req,
            "submitted": {
                "submitted_phase_leaf": {
                    "schema": "forshor.phase-leaf/v1",
                    "form": "cma",
                    "max_error": "1e-30"
                }
            }
        });
        let rt = derive(&tight, &product, None).expect("shave cma 1e-30");
        assert!(rt["attribution"]["gradient"].as_u64().unwrap() > 64);
    }

    #[test]
    fn combined_product_shells_pp_and_ptp() {
        // PP: B2, signed_product, and cma with sliced_add, scratch_negation, and shave.
        for (overflow, sliced, scratch) in [
            ("grow", true, false),
            ("grow", false, true),
            ("shave", false, false),
        ] {
            let (req, product) = dummy_pp_product(overflow, sliced, scratch);
            for sub in [
                json!({"submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "pp", "backend": "catalytic-b2"}}),
                json!({"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "signed_product"}}),
                json!({"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "cma", "max_error": "25e-5"}}),
            ] {
                let binding = json!({"board": "pp", "request": req, "submitted": sub});
                let mut product = product.clone();
                // An ancilla-free signed leaf is priced by the one shave walk,
                // whose base, rotations and workspace the caller puts in
                // `resources`; without them there is nothing to report here.
                if overflow == "shave" && sub["submitted_phase_leaf"]["form"] == "signed_product" {
                    assert_eq!(
                        derive(&binding, &product, None).unwrap_err(),
                        "missing signed shell walk"
                    );
                    product["resources"]["base"] = json!(20_000_000);
                    product["resources"]["counts"]["rotation"] = json!(1_500_000);
                    product["resources"]["Q"] = json!(4096 + 53);
                    product["resources"]["signed_shell"] =
                        json!({"extra_Q": 53, "leaf_need": 53, "adder_need": 0,
                               "leaf_calls": 6561, "leaf_census": {"13x13": 6561},
                               "walk": "one_shave_walk"});
                }
                let res = derive(&binding, &product, None)
                    .unwrap_or_else(|e| panic!("pp ({overflow},{sliced},{scratch}) {sub}: {e}"));
                assert!(res["T"].as_f64().unwrap() > 0.0);
                assert!(res["Q"].as_u64().unwrap() >= 4096);
            }
        }
        // PTP: B2 with shave, sliced_add, scratch_negation.
        for (overflow, sliced, scratch) in [
            ("shave", false, false),
            ("grow", true, false),
            ("grow", false, true),
        ] {
            let req = json!({
                "mode": "PhaseTripleProduct",
                "bands": [ptp_k2_band()],
                "exact_widths": true,
                "overflow": overflow,
                "sliced_add": sliced,
                "scratch_negation": scratch
            });
            let product = if overflow == "shave" {
                json!({
                    "ok": true, "width": 2048, "mode": "PhaseTripleProduct", "tree": false,
                    "overflow": "shave", "sliced_add": false, "scratch_negation": false,
                    "nodes": [[13, -1, 0, 1000]],
                    "graph": [{"width": 2048, "band": null, "common": 0, "children": []}],
                    "resources": {"Q": 6144, "base": 9000000, "counts": {"rotation": 5000000}}
                })
            } else {
                json!({
                    "ok": true, "width": 2048, "mode": "PhaseTripleProduct", "tree": false,
                    "overflow": "grow", "sliced_add": sliced, "scratch_negation": scratch,
                    "nodes": [[2048, -1, 0, 1]],
                    "graph": [{"width": 2048, "band": null, "common": 0, "children": []}],
                    "resources": {"Q": 6146, "base_T": "200000000", "rotations": "6142"}
                })
            };
            let binding = json!({
                "board": "ptp",
                "request": req,
                "submitted": {"submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "ptp", "backend": "catalytic-b2"}}
            });
            let res = derive(&binding, &product, None)
                .unwrap_or_else(|e| panic!("ptp B2 ({overflow},{sliced},{scratch}): {e}"));
            assert!(res["T"].as_f64().unwrap() > 0.0);
            assert!(res["Q"].as_u64().unwrap() > 6144);
        }
    }

    #[test]
    fn full_cma_and_arithmetic_ct_middles() {
        // Use a high-threshold band so walk::layout reaches leaves immediately for fast exact census.
        let mut band = k2_band();
        band["threshold"] = json!(5000);
        let req = json!({
            "mode": "PhaseProduct",
            "bands": [band],
            "exact_widths": true,
            "overflow": "grow",
            "sliced_add": false,
            "scratch_negation": false
        });
        // Compute exact QFT leaf rotations for direct leaf-only policy (threshold 5000 > 4398).
        fn qft_rot(n: u64) -> u64 {
            if n < 2 {
                return 0;
            }
            let l = n / 2;
            let r = n - l;
            (l + 1 + r + 1) + qft_rot(l) + qft_rot(r)
        }
        fn ct_rot(n: u64, t: u64) -> u64 {
            if n < 2 {
                return 0;
            }
            let l = n / 2;
            let r = n - l;
            (l.min(t) + 1 + r.min(t) + 1) + ct_rot(l, t) + ct_rot(r, t)
        }
        let work_ct_rot = ct_rot(2347, 40);
        let row = json!({
            "widths": {"yW": 2048, "xW": 4096, "workW": 2347, "scratchW": 4398},
            "base_registers": 12891,
            "iqft": 6,
            "measured_extra": 301,
            "coherent_extra": 301,
            "borrow": "grow",
            "phase_changes": {},
            "arithmetic_ct": {
                "work": {"t": 40, "width": 2347, "base": 5000000, "rotations": work_ct_rot, "workspace": 2}
            },
            "parts": [
                {"site": "balanced_cphase_product", "xw": 2049, "zw": 2348, "count": 4096, "base": 4096u64 * 200_000_000, "rotations": 4096u64 * 4696, "expansion": [{"site": "cphase_product", "xw": 2348, "zw": 2348, "count": 1}]},
                {"site": "balanced_cphase_product", "xw": 2050, "zw": 2348, "count": 4096, "base": 4096u64 * 200_000_000, "rotations": 4096u64 * 4696, "expansion": [{"site": "cphase_product", "xw": 2348, "zw": 2348, "count": 1}]},
                {"site": "balanced_phase_product", "xw": 2348, "zw": 2050, "count": 4096, "base": 4096u64 * 200_000_000, "rotations": 4096u64 * 4696, "expansion": [{"site": "phase_product", "xw": 2348, "zw": 2348, "count": 1}]},
                {"site": "balanced_phase_product", "xw": 2348, "zw": 4399, "count": 8192, "base": 8192u64 * 400_000_000, "rotations": 8192u64 * 9392, "expansion": [{"site": "phase_product", "xw": 2348, "zw": 2348, "count": 2}]},
                {"site": "qft", "xw": 2049, "zw": 0, "count": 8192, "base": 8192u64 * 50_000_000, "rotations": 8192u64 * qft_rot(2049)},
                {"site": "qft", "xw": 2347, "zw": 0, "count": 8192, "base": 8192u64 * 50_000_000, "rotations": 8192u64 * qft_rot(2347)},
                {"site": "qft", "xw": 4096, "zw": 0, "count": 1, "base": 100_000_000, "rotations": qft_rot(4096)},
                {"site": "qft", "xw": 4398, "zw": 0, "count": 16384, "base": 16384u64 * 100_000_000, "rotations": 16384u64 * qft_rot(4398)},
                {"site": "own", "xw": null, "zw": null, "count": 1, "base": 10_000_000, "rotations": 0}
            ]
        });
        // v1.1.0: the census peak includes each leaf circuit's ancillas; take
        // it from the same layout walk the overlay checks against.
        let mut row = row;
        let layout = walk::layout(&req, &row).unwrap();
        let native = layout.sites.values().map(|p| p.peak).max().unwrap_or(0).max(3);
        row["measured_extra"] = json!(native);
        row["coherent_extra"] = json!(native);
        let product = json!({
            "ok": true, "width": 2048, "mode": "PhaseProduct", "tree": false,
            "overflow": "grow", "sliced_add": false, "scratch_negation": false
        });
        // arithmeticCT + signed_product
        let b_signed = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "signed_product"},
                "submitted_aqft_driver": {"schema": "forshor.aqft-driver/v1", "work": {"choice": "arithmeticCT", "t": 40}}
            }
        });
        let r_signed = derive(&b_signed, &product, Some(&row)).expect("arithmeticCT + signed_product");
        assert!(r_signed["attribution"]["shell_sites"].get("work").is_some());
        assert!(r_signed["attribution"]["shell_saving_T"].as_u64().unwrap() > 0);

        // arithmeticCT + catalyticB2
        let b_b2 = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "pp", "backend": "catalytic-b2"},
                "submitted_aqft_driver": {"schema": "forshor.aqft-driver/v1", "work": {"choice": "arithmeticCT", "t": 40}}
            }
        });
        let r_b2 = derive(&b_b2, &product, Some(&row)).expect("arithmeticCT + catalyticB2");
        assert!(r_b2["attribution"]["B2"]["sites"].as_u64().unwrap() > 0);

        // full-run CMA with arithmeticCT driver and max_leaf_bits
        let b_cma = json!({
            "board": "full",
            "request": req,
            "submitted": {
                "submitted_readout": "semiclassical",
                "submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "cma", "max_error": "25e-5", "max_leaf_bits": 82},
                "submitted_aqft_driver": {"schema": "forshor.aqft-driver/v1", "work": {"choice": "arithmeticCT", "t": 40}}
            }
        });
        let r_cma = derive(&b_cma, &product, Some(&row)).expect("full CMA + arithmeticCT");
        assert!(r_cma["attribution"]["CMA"]["removed_rotations"].as_u64().unwrap() > 0);
        assert!(r_cma["attribution"]["CMA"]["gradient"].as_u64().unwrap() >= 4);
    }

    #[test]
    fn direct_ext72_and_feeder_modes() {
        let one = N::from(1u32);
        // Slot 1: (56, 72] DIRECT lookups succeed through Rates::at and direct_ext72_bound_exact,
        // while <= 56 remains byte-identical and > 72 fails closed!
        let r56 = Rates::at(&one, &(N::from(1u32) << 57usize), 2f64.powi(-57), 173.0, "direct")
            .expect("direct 56-bit");
        assert_eq!(r56, 171.31528179206234);
        let r64 = Rates::at(&one, &(N::from(1u32) << 65usize), 2f64.powi(-65), 200.0, "direct")
            .expect("direct 64-bit ext");
        assert_eq!(r64, 266.0);
        let r72 = Rates::at(&one, &(N::from(1u32) << 73usize), 2f64.powi(-73), 225.0, "direct")
            .expect("direct 72-bit ext");
        assert_eq!(r72, 298.0);
        // Finer than 2^-72 prices at the computed 4k + 10 bound, down to the 1e-60 floor.
        assert_eq!(
            Rates::at(&one, &(N::from(1u32) << 150usize), 2f64.powi(-150), 230.0, "direct").unwrap(),
            606.0
        );
        let below = Rates::at(&one, &N::from(10u32).pow(61), 1e-61, 230.0, "direct");
        assert_eq!(below.unwrap_err(), DIRECT_BELOW_FLOOR);
        assert_eq!(
            direct_ext72_bound_exact(&one, &(N::from(1u32) << 73usize)).unwrap(),
            (72, 298)
        );
        assert_eq!(
            direct_ext72_bound_exact(&one, &N::from(10u32).pow(61)).unwrap_err(),
            DIRECT_BELOW_FLOOR
        );

        // Slot 2: Float-free feeder modes + negative controls
        let eps_1e12 = N::from(1_000_000_000_000u64);

        let sha = "a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4";
        let ppb = price_pp_class_bundle_v1_exact(1_000, sha, 22, 24_332).unwrap();
        assert_eq!(ppb["cost_basis"], "FIT");
        assert_eq!(ppb["max_assurance"], "S4");
        assert_eq!(ppb["total_t_ceil"], "24332");
        assert!(price_pp_class_bundle_v1_exact(100, "BAD", 22, 24_332).is_err());

        let mr = price_mixed_rounding_b1_exact(1_000, 24, 24, true, &one, &eps_1e12).unwrap();
        assert_eq!(mr["cost_basis"], "BOUND");
        assert_eq!(mr["max_assurance"], "S4");
        assert_eq!(mr["per_rot_t"], tariffs::load_free_site(24, true).unwrap().1.to_string());
        assert_eq!(
            price_mixed_rounding_b1_exact(1_000, 24, 24, false, &one, &eps_1e12).unwrap_err(),
            "E:seed-not-fresh"
        );
        assert!(price_mixed_rounding_b1_exact(1_000, 18, 18, true, &one, &eps_1e12).is_err());

        // Strict bound: eps = 5/2^(2p) exactly is refused; one unit above is accepted.
        let five = N::from(5u32);
        let den_2_20 = N::from(1u32) << 20usize;
        assert_eq!(
            price_mixed_rounding_b1_exact(1_000, 10, 64, true, &five, &den_2_20).unwrap_err(),
            "E:mixed-rounding-eps"
        );
        let above = N::from(5u32 * 1024 + 1);
        let den_2_30 = N::from(1u32) << 30usize;
        price_mixed_rounding_b1_exact(1_000, 10, 64, true, &above, &den_2_30)
            .expect("eps strictly above 5/2^(2p) accepted");

        // per_turn_exact_angle unified with rotation_pricing.rs (1-to-1 coverage + S2/MODEL ceiling)
        let pt = price_per_turn_exact_angle(4, &[1, 2, 4, 8], &one, &eps_1e12).unwrap();
        assert_eq!(pt["cost_basis"], "MODEL");
        assert_eq!(pt["max_assurance"], "S2");
        assert_eq!(pt["total_t_ceil"], "1");
        let pt_mix = price_per_turn_exact_angle(4, &[2, 8, 16, 4096], &one, &eps_1e12).unwrap();
        assert_eq!(pt_mix["cost_basis"], "MODEL");
        assert_eq!(pt_mix["max_assurance"], "S2");
        assert_eq!(
            price_per_turn_exact_angle(400, &[1, 2, 4, 8], &one, &eps_1e12).unwrap_err(),
            "E:rot-pricing-turn-coverage"
        );
        assert_eq!(
            price_per_turn_exact_angle(3, &[1, 2, 4], &one, &eps_1e12).unwrap_err(),
            "E:rot-pricing-zero-t"
        );
        assert!(price_per_turn_exact_angle(2, &[0, 8], &one, &eps_1e12).is_err());
    }

    #[test]
    fn catalytic_b2_multi_delta_widens_catalyst_and_uses_pinned_prep_words() {
        // Standalone PP catalyticB2 with r = 112_500 sites (matching archived entry 9331f8d3):
        // b(delta) must widen 28 -> 33 -> 34 -> 41 with exact pinned prep_T 512 -> 1092 -> 1238 -> 2289!
        let (req, mut product) = dummy_pp_product("grow", false, false);
        // Set up single leaf width 15 with count 3750 => r = 2*15*3750 = 112_500 sites
        let mut band = k2_band();
        band["threshold"] = json!(5000);
        let req_b2 = json!({
            "mode": "PhaseProduct",
            "bands": [band],
            "exact_widths": true,
            "overflow": "grow",
            "sliced_add": false,
            "scratch_negation": false
        });
        product["nodes"] = json!([[15, -1, 0, 3750]]);
        product["graph"] = json!([{"width": 15, "band": null, "common": 0, "children": []}]);
        product["resources"] = json!({
            "Q": 4157,
            "base_T": "16390488",
            "rotations": "112500"
        });
        let binding = json!({
            "board": "pp",
            "request": req_b2,
            "submitted": {
                "submitted_primitive": {
                    "schema": "forshor.primitive-selection/v1",
                    "scope": "pp",
                    "backend": "catalytic-b2"
                }
            }
        });
        let mut prev_q = 0u64;
        for (dn, dd, lbl, exp_b, exp_prep, exp_pool) in [
            (1u64, 100u64, "1e-2", 28u64, 512u64, "1/200"),
            (3u64, 10_000u64, "3e-4", 33u64, 1092u64, "3/20000"),
            (1u64, 10_000u64, "1e-4", 34u64, 1238u64, "1/20000"),
            (1u64, 1_000_000u64, "1e-6", 41u64, 2289u64, "1/2000000"),
        ] {
            let res = derive_with_delta(
                &binding,
                &product,
                None,
                &N::from(dn),
                &N::from(dd),
                lbl,
            )
            .unwrap_or_else(|e| panic!("B2 pp delta={lbl}: {e}"));
            assert_eq!(res["delta"], lbl);
            assert_eq!(res["attribution"]["bits"], exp_b);
            assert_eq!(res["attribution"]["prep_T"], exp_prep);
            assert_eq!(res["error_budget"]["pool"], exp_pool);
            assert_eq!(res["error_budget"]["for_rotations"], "0");
            assert_eq!(res["error_budget"]["unallocated"], "0");
            let q = res["Q"].as_u64().unwrap();
            assert!(q > prev_q, "Q must strictly widen as delta tightens: {q} <= {prev_q}");
            prev_q = q;
        }

        // Also check shave PP catalyticB2 widens across all 4 deltas cleanly!
        let (shave_req, shave_prod) = dummy_pp_product("shave", false, false);
        let shave_bind = json!({
            "board": "pp",
            "request": shave_req,
            "submitted": {
                "submitted_primitive": {
                    "schema": "forshor.primitive-selection/v1",
                    "scope": "pp",
                    "backend": "catalytic-b2"
                }
            }
        });
        let r_s1 = derive_with_delta(&shave_bind, &shave_prod, None, &N::from(1u64), &N::from(100u64), "1e-2").unwrap();
        let r_s4 = derive_with_delta(&shave_bind, &shave_prod, None, &N::from(1u64), &N::from(1_000_000u64), "1e-6").unwrap();
        assert!(r_s4["attribution"]["bits"].as_u64().unwrap() > r_s1["attribution"]["bits"].as_u64().unwrap());
        assert!(r_s4["Q"].as_u64().unwrap() > r_s1["Q"].as_u64().unwrap());
        let _ = req;
    }

    #[test]
    fn single_q_model_matches_tariffs() {
        for (board, triple, w, count, base_q, base_t, rots) in [
            ("pp", false, 30u64, 625u64, 4300u64, "12051200", "37500"),
            ("ptp", true, 138u64, 100u64, 7578u64, "95563180", "41200"),
        ] {
            let mode = if triple { "PhaseTripleProduct" } else { "PhaseProduct" };
            let (mut req, mut product) = dummy_pp_product("grow", false, false);
            req["mode"] = json!(mode);
            product["mode"] = json!(mode);
            product["nodes"] = json!([[w, -1, 0, count]]);
            product["graph"] = json!([{"width": w, "band": null, "common": 0, "children": []}]);
            product["resources"] = json!({
                "Q": base_q,
                "base_T": base_t,
                "rotations": rots
            });
            let binding = json!({
                "board": board,
                "request": req,
                "submitted": {
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "signed_product"
                    }
                }
            });
            let bill = derive(&binding, &product, None).unwrap();
            let items = bill["leaf_items"].as_array().unwrap();
            assert_eq!(items.len(), 1);
            let want_peak = if triple {
                tariffs::triple_leaf_need(w as u32, w as u32, w as u32, true)
            } else {
                tariffs::leaf_need(w as u32, w as u32, true)
            };
            let plain_peak = if triple {
                tariffs::triple_leaf_need(w as u32, w as u32, w as u32, false)
            } else {
                tariffs::leaf_need(w as u32, w as u32, false)
            };
            assert_eq!(items[0]["peak"], want_peak);
            assert_eq!(
                bill["Q"].as_u64().unwrap(),
                base_q + want_peak - plain_peak
            );
        }
    }
}
