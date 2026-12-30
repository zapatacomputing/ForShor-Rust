//! #397 ShavedProvider.hybrid, odd n-bit modulus: route A and scaled B
//! routes, QFT family designs, and selective kicks on
//! Steps 1/2/4/5 including carved pools. The caller supplies
//! `native_borrow::ledger` from this exact verified product request.
#![forbid(unsafe_code)]

mod kick;

use legacy_shared::precision::{self, Scale};
use legacy_shared::selection::{self, Cut, Selection};
use legacy_shared::synthesis_data as synth_data;
use legacy_shared::{HybridCost as Cost, HybridResult as Result};
use num_bigint::BigUint;
use forshor_schema::geometry::OrderFindingGeometry;
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// The template's register widths at modulus width `n`.
pub(crate) struct J5Dims {
    pub(crate) data: u32,
    pub(crate) work: u32,
    pub(crate) rounds: u64,
}

impl J5Dims {
    pub(crate) fn new(geo: &OrderFindingGeometry) -> Self {
        Self {
            data: geo.n,
            work: u32::try_from(geo.work_w).expect("register width within the supported range"),
            rounds: geo.x_w,
        }
    }
}

fn validate(binding: &Value, geo: &OrderFindingGeometry, ledger: &Value) -> Result<()> {
    let d = &J5Dims::new(geo);
    let request = &binding["request"];
    if binding["board"] != "full"
        || binding.as_object().ok_or("binding")?.keys().any(|k| {
            !matches!(
                k.as_str(),
                "board" | "request" | "submitted" | "experiment" | "phaseProductEntry" | "sizes"
            )
        })
        || request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.as_object().ok_or("request")?.keys().any(|k| {
            !matches!(
                k.as_str(),
                "mode"
                    | "overflow"
                    | "bands"
                    | "exact_widths"
                    | "scratch_negation"
                    | "sliced_add"
                    // Ancilla-free node options and the design's phase leaf.
                    // They change the rectangles the hybrid builds, and
                    // `native_borrow` prices those changes.
                    | "adder"
                    | "tap_merge"
                    | "cnot_taps"
                    | "external_borrow"
                    | "kick_form"
                    | "phase_leaf"
                    | "b3_atlas"
            )
        })
        || request.get("exact_widths").is_some_and(|v| v != true)
        || request.get("scratch_negation").is_some_and(|v| v != false)
        || request.get("sliced_add").is_some_and(|v| v != false)
    {
        return Err("requires full-board internal-borrow PhaseProduct bands");
    }
    let iq = &ledger["parts"][6];
    if ledger["circuit"] != "j5"
        // `external_borrow` lends the walk one dirty qubit from outside; the
        // circuit is the same J5 walk, and the ledger prices the difference.
        || !matches!(ledger["borrow"].as_str(), Some("internal" | "external"))
        || ledger["currency"] != "lean"
        || ledger.get("request").is_some_and(|v| v != request)
        || ledger["widths"]["xW"] != d.rounds
        || ledger["widths"]["yW"] != d.data
        || ledger["widths"]["workW"] != d.work
        || ledger["widths"]["scratchW"] != geo.scratch_w
        || ledger["iqft"] != 6
        // 2 on the plain walk; a Gidney adder, a signed leaf shell, a kick
        // gradient or a borrowed outside qubit each hold more while they run,
        // and the exponent's own CT below must agree with the figure.
        || ledger["iqft_extra"].as_u64().is_none_or(|e| e < 2)
        || iq["site"] != "qft"
        || iq["xw"] != d.rounds
        || iq["zw"] != 0
        || iq["count"] != 1
    {
        return Err("expected E1 J5 ledger");
    }
    Ok(())
}

// Ordered unextended operand widths and external control. Each CT node
// halves the *full* width, then optionally truncates just the middle product.
type Rectangle = (u32, u32, bool);

fn twiddles(width: u32, limit: usize) -> BTreeMap<Rectangle, u64> {
    let t = limit.min(width as usize) as u32;
    let mut levels = BTreeMap::from([(width, 1)]);
    let mut terms = BTreeMap::new();
    while let Some((n, copies)) = levels.pop_last() {
        if n < 2 {
            continue;
        }
        let (lo, hi) = (n / 2, n - n / 2);
        *levels.entry(lo).or_default() += copies;
        *levels.entry(hi).or_default() += copies;
        *terms.entry((lo.min(t), hi.min(t), false)).or_default() += copies;
    }
    terms
}

// AF-B-Y: kick-form CPhase-grid leaf sites across all CT nodes.
fn b_y_sites(width: u32) -> u64 {
    twiddles(width, width as usize)
        .iter()
        .map(|(&(lo, hi, _), &m)| (u64::from(lo) * (1 + u64::from(hi)) + u64::from(hi)) * m)
        .sum()
}

fn b_pp_pairs(width: u32) -> u64 {
    u64::from(width) * u64::from(width - 1) / 2
}

fn binary64(a: &BigUint, b: &BigUint, nearest: bool) -> Result<f64> {
    if a.is_zero() || a >= b {
        return Err("invalid tolerance");
    }
    let mut shift = b.bits() - a.bits();
    if (a << shift) < *b {
        shift += 1;
    }
    if shift > 1022 {
        return Err("subnormal tolerance");
    }
    let scaled = a << (shift + 52);
    let mut sig = (&scaled / b).to_u64().ok_or("tolerance significand")?;
    if nearest {
        let twice = (scaled % b) << 1usize;
        if twice > *b || (twice == *b && sig % 2 == 1) {
            sig += 1;
        }
    }
    Ok(f64::from_bits(((1022 - shift) << 52) + sig))
}

fn direct_rate(share: &BigUint, denominator: &BigUint) -> Option<f64> {
    let twice = share * 2u32;
    synth_data::DIRECT
        .iter()
        .find(|(d, _)| &twice * *d >= *denominator)
        .map(|(_, rate)| *rate)
}

fn price_method(method: &str, eps: f64, nearest: f64, direct: Option<f64>) -> Result<(f64, f64)> {
    let input = if method == "ross_selinger" {
        eps
    } else {
        nearest
    };
    let rate = match method {
        "ross_selinger" => (3.075 * (1.0 / input).log2() + 0.86).max(1.0),
        "fallback" => 1.03 * (1.0 / (2.0 * input)).log2() + 5.75,
        "mixed_fallback" => 0.53 * (1.0 / (2.0 * input)).log2() + 4.86,
        "direct" => direct.ok_or("hybrid direct precision outside grid")?,
        _ => return Err("unsupported hybrid rate"),
    };
    Ok((rate, input))
}

struct Member {
    slot: &'static str,
    role: &'static str,
    calls: u64,
    cost: Cost,
    workspace: u64,
    source: Value,
    terms: BTreeMap<Rectangle, u64>,
    cut_units: BigUint,
}

impl Member {
    fn new(slot: &'static str, role: &'static str, calls: u64, source: Value) -> Self {
        Self {
            slot,
            role,
            calls,
            source,
            cost: Cost::default(),
            workspace: 0,
            terms: BTreeMap::new(),
            cut_units: BigUint::default(),
        }
    }

    fn transform(&mut self, width: u32, cut: Option<&Cut>, scale: &Scale) {
        let n = width as usize;
        // #397 hybrid_row_census: leading/classic are literal CPhase grids,
        // *not* the grow CT charges. Reuse only the cut error law.
        match cut {
            None => self.terms = twiddles(width, n),
            Some(&Cut::Arithmetic(t)) => {
                self.terms = twiddles(width, t);
                self.cut_units = scale.direct(n, t).1 * self.calls;
                self.source = json!({"arithmeticCT": t, "width": n});
            }
            Some(&Cut::Direct(t)) => {
                let pairs: u64 = twiddles(width, t)
                    .iter()
                    .map(|(&(x, z, _), m)| u64::from(x * z) * m)
                    .sum();
                self.cost.rot = 3 * pairs;
                self.cut_units = scale.direct(n, t).1 * self.calls;
                self.source = json!({"directCT": t, "width": n});
            }
            Some(&Cut::Classic(m)) => {
                let k = m.min(n) - 1;
                self.cost.rot = 3 * (k * (2 * n - k - 1) / 2) as u64;
                self.cut_units = scale.classic(n, m).1 * self.calls;
                self.source = json!({"classic": m, "width": n});
            }
        }
    }
}

/// The shared kick catalyst's part of the hybrid's one rotation pool.
struct KickPlan {
    /// The run's rotation pool, delta / 2, in `scale.unit` units (rounded down).
    pool: BigUint,
    /// What the declared losses claim before the catalyst.
    claims: BigUint,
    shares: native_borrow::KickShares,
    /// Units the catalyst reserves: its gradient's rounding (or B3's certified
    /// loss), and its preparation's rotations.
    rounding_units: BigUint,
    prep_units: BigUint,
    prep_t: u64,
    width: native_borrow::KickWidth,
    /// The design-wide kick sites the width was chosen for.
    sites: u64,
    b3_atlas: Option<&'static native_synthesis::Atlas>,
}

impl KickPlan {
    fn reserved(&self) -> BigUint {
        &self.rounding_units + &self.prep_units
    }

    /// Adaptive B3: the atlas's certified loss over `sites` probes, rounded up,
    /// claimed from what the declared losses leave; no gradient to prepare.
    fn b3_reserve(
        &mut self,
        scale: &Scale,
        sites: u64,
        requested: native_synthesis::AtlasRequest,
    ) -> Result<&'static native_synthesis::Atlas> {
        let rule = forshor_schema::budget::BudgetRule::ACTIVE;
        let left = &self.pool - &self.claims;
        let atlas = match native_synthesis::select_atlas_in(sites, &left, &scale.unit, &rule, requested) {
            Ok(a) => a,
            Err(refusal) => {
                record_b3_refusal(refusal.refusal_text());
                return Err("kick_b3_atlas");
            }
        };
        let allowance = native_synthesis::b3_charge(&scale.unit, sites, atlas, &rule);
        self.rounding_units = allowance;
        self.prep_units = BigUint::zero();
        self.prep_t = 0;
        self.b3_atlas = Some(atlas);
        Ok(atlas)
    }
}

thread_local! {
    static LAST_B3: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

fn record_b3_refusal(text: String) {
    LAST_B3.with(|c| *c.borrow_mut() = Some(text));
}

/// The figures behind this thread's last `kick_b3_atlas` refusal.
pub fn last_kick_b3_refusal() -> Option<String> {
    LAST_B3.with(|c| c.borrow_mut().take())
}

/// The run's pool (delta / 2) less the declared losses `claims`, split for a
/// kick catalyst: a quarter for its rounding, a quarter for its preparation,
/// half left to the rotations the hybrid still synthesises.
fn kick_settlement(scale: &Scale, delta: Option<(u128, u128)>, claims: &BigUint) -> Result<KickPlan> {
    let (dn, dd) = delta.unwrap_or((1, 100));
    let pool = &scale.unit * BigUint::from(dn) / (BigUint::from(dd) * 2u32);
    if *claims >= pool {
        return Err("hybrid synthesis pool exhausted");
    }
    let quarter = (&pool - claims) / 4u32;
    if quarter.is_zero() {
        return Err("hybrid synthesis pool exhausted");
    }
    let share = (quarter.clone(), scale.unit.clone());
    Ok(KickPlan {
        pool,
        claims: claims.clone(),
        shares: native_borrow::KickShares { rounding: share.clone(), prep: share },
        rounding_units: quarter.clone(),
        prep_units: quarter,
        prep_t: 0,
        width: native_borrow::KickWidth::None,
        sites: 0,
        b3_atlas: None,
    })
}

fn lower(
    request: &Value, geo: &OrderFindingGeometry,
    ledger: &Value,
    options: &Selection,
    scale: &Scale,
    delta: Option<(u128, u128)>) -> Result<(Vec<Member>, usize, Option<KickPlan>)> {
    let d = &J5Dims::new(geo);
    if options.signed || !options.phases.is_empty() {
        return Err("AF hybrid does not support grow signed shells or grow catalytic steps");
    }
    let mut rows = Vec::new();
    let mut catalyst: usize = 0;

    // hybrid_census.expected_sites(..., balanced=False), grouped including
    // adjoints. Unload is controlled even though it runs backwards.
    for (slot, role, copies, x, z, ctrl) in [
        ("load", "step1", 1, d.data, d.work, true),
        ("subtract", "step2", 1, d.work, d.data + 1, false),
        ("site3", "site3", 1, 1, d.data + 1, false),
        ("site4Low", "step4", 4, d.work, d.data + 1, false),
        ("unload", "step5", 1, d.data + 1, d.work, true),
    ] {
        let mut row = Member::new(
            slot,
            role,
            copies * d.rounds,
            json!({"af_unsigned": [x, z], "controlled": ctrl}),
        );
        row.terms.insert((x, z, ctrl), 1);
        rows.push(row);
    }

    let gradients = if options.flag { 1 } else { 2 };
    let qft_specs: [(&'static str, &'static str, &'static str, u32, u64); 8] = [
        ("qft1", "work", "t1", d.work, 1),
        ("qft2", "data", "t2", d.data + 1, 2),
        ("cmpWide", "comparator", "wide", d.data + 2, 2 * gradients),
        ("cmpCarry", "comparator", "carry", d.data + 1, 2),
        ("cmpAccum", "comparator", "accum", d.data + 1, 4),
        ("cmpLowM", "comparator", "", d.work, 2),
        ("cmpLow", "comparator", "low", d.work, 2),
        ("qft5", "work", "t5", d.work, 1),
    ];

    // Total calls per family over uncut, non-scaled members (cmpLowM is always exact).
    let mut fam_calls = BTreeMap::<&'static str, u64>::new();
    for &(_slot, role, key, _width, copies) in &qft_specs {
        if key.is_empty() && role == "comparator" {
            continue;
        }
        if !options.cuts.contains_key(key) {
            *fam_calls.entry(role).or_default() += copies * d.rounds;
        }
    }
    if !options.measured {
        fam_calls.insert("exponent", 1);
    }

    let cmp_catalytic = options
        .families
        .get("comparator")
        .is_some_and(|f| f.catalytic);

    for &(slot, role, key, width, copies) in &qft_specs {
        let calls = copies * d.rounds;
        if slot == "cmpLowM" {
            if options.route == "A" && !cmp_catalytic {
                let mut row = Member::new(
                    slot,
                    role,
                    calls,
                    json!({"af_ct": width, "scaled": true}),
                );
                row.transform(width, None, scale);
                rows.push(row);
            } else {
                // Scaled a = -M member (exact on shared gradient).
                let (per_call_base, ws, cat_w, src) = match options.route {
                    "A" | "B-ext" => {
                        let adder = legacy_shared::scaled_member::declared_adder(request)?;
                        let (tof, ws) = legacy_shared::scaled_member::cost(options.route, u64::from(d.work), adder)
                            .ok_or("unknown scaled member")?;
                        (
                            4 * tof,
                            ws,
                            d.work as usize,
                            json!({"scaled": options.route, "width": width,
                                   "adder": adder.id()}),
                        )
                    }
                    "B-Y" => {
                        let w = u64::from(d.work) + 1;
                        let sites = b_y_sites(d.work);
                        let (kick_t, kick_q) = b2u_kick::b2u_kick(sites, w as u32, true);
                        (
                            kick_t as u64,
                            kick_q,
                            w as usize,
                            json!({
                                "scaled": "B-Y",
                                "rule": "shave-scaled-route/v1",
                                "width": width,
                                "sites": sites,
                                "gradient": w
                            }),
                        )
                    }
                    "B-pp" => {
                        let pairs = b_pp_pairs(d.work);
                        (
                            4 * (2_157_458_627u64 + pairs),
                            4694u64,
                            d.work as usize,
                            json!({"scaled": "B-pp", "width": width, "pairs": pairs}),
                        )
                    }
                    _ => return Err("unknown scaled member"),
                };
                let mut row = Member::new(slot, role, calls, src);
                row.cost = Cost {
                    base: per_call_base,
                    rot: 0,
                };
                row.workspace = ws;
                catalyst = catalyst.max(cat_w);
                rows.push(row);
            }
            continue;
        }

        let family = options.families.get(role);
        if let Some(cut) = options.cuts.get(key) {
            if family.is_some_and(|f| !f.allowance.is_zero()) {
                return Err("stacked approximate family");
            }
            let mut row = Member::new(
                slot,
                role,
                calls,
                json!({"af_ct": width, "scaled": false}),
            );
            row.transform(width, Some(cut), scale);
            rows.push(row);
        } else if let Some(family) = family {
            let n = width as usize;
            let total_fam_calls = *fam_calls.get(role).unwrap_or(&calls);
            let (depth, error) = scale.band_depth(n, total_fam_calls, &family.allowance);
            if depth < 2 || &error * total_fam_calls > family.allowance {
                return Err("family error ceiling");
            }
            let k = depth - 1;
            let bound = (error * calls).to_string();
            let mut row = if family.catalytic {
                let ands = (k * (2 * n - k - 1)) as u64;
                catalyst = catalyst.max(depth);
                let mut r = Member::new(
                    slot,
                    role,
                    calls,
                    json!({"merged_depth": depth, "error_units": bound}),
                );
                r.cost = Cost {
                    base: 4 * ands,
                    rot: 0,
                };
                r.workspace = (2 * k) as u64;
                r
            } else {
                let mut r = Member::new(
                    slot,
                    role,
                    calls,
                    json!({"band_depth": depth, "error_units": bound}),
                );
                r.cost = precision::ladder(n, k);
                r.workspace = 1;
                r
            };
            // Ensure no AF unsigned lookup is performed for designed QFT rows.
            row.terms.clear();
            rows.push(row);
        } else {
            let mut row = Member::new(
                slot,
                role,
                calls,
                json!({"af_ct": width, "scaled": false}),
            );
            row.transform(width, None, scale);
            rows.push(row);
        }
    }

    let rectangles: Vec<_> = rows.iter().flat_map(|r| r.terms.keys().copied()).collect();
    // One shared kick catalyst for the whole hybrid: every rectangle, with
    // the multiplicity the design calls it at, and the exponent's own CT,
    // choose one gradient together at the run's delta, so their rounding
    // losses share one budget instead of each claiming it.
    let (mut cfg, leaf_cfg) =
        native_borrow::resolve_cfg(request).map_err(|_| "unsigned AF census")?;
    cfg.delta = delta;
    let weighted: Vec<(u32, u32, bool, u32)> = rows
        .iter()
        .flat_map(|r| {
            r.terms.iter().map(move |(&(x, z, c), &copies)| {
                (x, z, c, u32::try_from(copies * r.calls).unwrap_or(u32::MAX))
            })
        })
        .collect();
    let own_iqft = !options.measured && options.families.get("exponent").is_none();
    let census = |run_cfg: native_borrow::NodeCfg| {
        let mut total = native_borrow::unsigned_census(request, geo, &weighted, run_cfg, leaf_cfg)?;
        if own_iqft {
            let term = native_borrow::CtTerm { width: d.rounds, t: d.rounds, calls: 1 };
            total.include(&native_borrow::ct_term_census(request, term, run_cfg, leaf_cfg)?, 1)?;
        }
        Ok(total)
    };
    // The three-way settlement of one rotation pool (delta / 2): the declared
    // losses (the cuts' and the designed families' allowances) are claimed
    // first; of what they leave, the shared kick catalyst takes a quarter for
    // its gradient's rounding and a quarter for its preparation, and the
    // rotations the hybrid still synthesises keep the other half. Adaptive B3
    // keeps no gradient: it claims its atlas's certified loss over its sites.
    let kicked = cfg.kick_form != native_borrow::KickForm::None;
    let plan = if kicked {
        let pre_cuts: BigUint = rows.iter().map(|r| &r.cut_units).sum();
        let family_units: BigUint = options.families.values().map(|f| &f.allowance).sum();
        Some(kick_settlement(scale, delta, &(&pre_cuts + &family_units))?)
    } else {
        None
    };
    let shares = match &plan {
        Some(p) => p.shares.clone(),
        None => native_borrow::KickShares::quarters(delta),
    };
    let kick = native_borrow::shared_width(cfg, leaf_cfg, &shares, &census).map_err(|e| {
        if e.starts_with("kick_b3_atlas: ") {
            record_b3_refusal(e);
            "kick_b3_atlas"
        } else {
            "unsigned AF census"
        }
    })?;
    let plan = match plan {
        None => None,
        Some(mut p) => {
            let run_cfg = match kick {
                native_borrow::KickWidth::B2r { mstar, .. } => {
                    native_borrow::NodeCfg { kick_form: native_borrow::KickForm::B2r(mstar), ..cfg }
                }
                _ => cfg,
            };
            p.sites = census(run_cfg).map_err(|_| "unsigned AF census")?.kick_sites;
            if kick == native_borrow::KickWidth::B3 {
                let _ = p.b3_reserve(scale, p.sites, leaf_cfg.b3_atlas)?;
            } else {
                p.prep_t = kick.prep_t(&p.shares).map_err(|_| "kick preparation")?;
            }
            p.width = kick;
            Some(p)
        }
    };
    let mut shared_req;
    let shared_request = if let Some(atlas) = plan.as_ref().and_then(|p| p.b3_atlas) {
        shared_req = request.clone();
        shared_req["b3_atlas"] = json!(native_synthesis::atlas_id_str(atlas.id));
        &shared_req
    } else {
        request
    };
    let costs = native_borrow::unsigned_shared(shared_request, geo, &rectangles, delta, kick)
        .map_err(|_| "unsigned AF census")?;
    if costs.len() != rectangles.len() {
        return Err("incomplete AF census");
    }
    let mut costs = costs.into_iter();
    for row in &mut rows {
        for &copies in row.terms.values() {
            let (base, rot) = costs.next().ok_or("missing rectangle")?;
            row.cost.add(Cost { base, rot }, copies)?;
        }
        // Each rectangle's Gidney adders hold their carries while they run.
        if !row.terms.is_empty() {
            let calls: Vec<_> = row.terms.keys().copied().collect();
            row.workspace += native_borrow::unsigned_need(request, geo, &calls)
                .map_err(|_| "unsigned AF census")?;
        }
    }

    let mut tof = Member::new("toffoli", "rest", 2 * d.rounds, json!("skeleton"));
    tof.cost.base = 4;
    rows.push(tof);

    // Odd N: two Clifford orders and one T order on a d.data+2 gradient.
    let mut gradient = Member::new(
        "gradient",
        "rest",
        gradients * d.rounds,
        json!({"odd_gradient": d.data + 2}),
    );
    gradient.cost = Cost {
        base: 1,
        rot: u64::from(d.data - 1),
    };
    rows.push(gradient);

    if options.measured {
        let mut feedback = Member::new("feedback", "rest", d.rounds - 1, json!("semiclassical"));
        feedback.cost.rot = 1;
        rows.push(feedback);
    } else if let Some(family) = options.families.get("exponent") {
        let n = d.rounds as usize;
        let (depth, error) = scale.band_depth(n, 1, &family.allowance);
        if depth < 2 || error > family.allowance {
            return Err("family error ceiling");
        }
        let k = depth - 1;
        let bound = error.to_string();
        let iqft = if family.catalytic {
            let ands = (k * (2 * n - k - 1)) as u64;
            catalyst = catalyst.max(depth);
            let mut r = Member::new(
                "exponent",
                "exponent",
                1,
                json!({"merged_depth": depth, "error_units": bound}),
            );
            r.cost = Cost {
                base: 4 * ands,
                rot: 0,
            };
            r.workspace = (2 * k) as u64;
            r
        } else {
            let mut r = Member::new(
                "exponent",
                "exponent",
                1,
                json!({"band_depth": depth, "error_units": bound}),
            );
            r.cost = precision::ladder(n, k);
            r.workspace = 1;
            r
        };
        rows.push(iqft);
    } else {
        let iq = &ledger["parts"][6];
        let mut iqft = Member::new(
            "exponent",
            "exponent",
            1,
            json!({"signed_extended_iqft": d.rounds}),
        );
        let (base, rot, peak) =
            native_borrow::arithmetic_ct_shared(shared_request, geo, d.rounds, d.rounds, delta, kick)
                .map_err(|_| "IQFT census")?;
        // The walk's ledger kicks on its own catalyst; beside the hybrid's
        // rectangles the exponent's CT kicks on the hybrid's shared one.
        if kick == native_borrow::KickWidth::None
            && (iq["base"] != base || iq["rotations"] != rot || ledger["iqft_extra"] != peak)
        {
            return Err("E1 exponent transform mismatch");
        }
        iqft.cost = Cost { base, rot };
        iqft.workspace = peak;
        rows.push(iqft);
    }
    Ok((rows, catalyst, plan))
}

fn resolve<'a>(row: &Member, options: &Selection<'a>) -> (&'a str, &'static str) {
    if let Some(&method) = options.methods.get(row.role) {
        let owner = if row.role.starts_with("step") {
            "step"
        } else {
            "site"
        };
        return (method, owner);
    }
    if let Some(method) = options
        .leaf
        .filter(|_| !row.terms.is_empty() && row.slot != "exponent")
    {
        return (method, "leaf");
    }
    match options.global {
        Some(method) => (method, "global"),
        None => ("ross_selinger", "reference"),
    }
}

fn compose(
    binding: &Value, geo: &OrderFindingGeometry,
    ledger: &Value,
    price: bool,
    delta: Option<(u128, u128)>) -> Result<Value> {
    let d = &J5Dims::new(geo);
    validate(binding, geo, ledger)?;
    let scale = Scale::new(geo);
    let mut submitted = binding["submitted"].clone();
    let caps = kick::take_caps(&mut submitted)?;
    let options = selection::parse(&submitted, &scale)?;
    let request = &binding["request"];
    let (mut rows, route_catalyst, kick_plan) = lower(request, geo, ledger, &options, &scale, delta)?;
    if kick_plan.is_some() && !caps.is_empty() {
        // A selective kick screens a step's rotations; under a kick form the
        // step has none left to screen (every one is already a kick site).
        return Err("AF hybrid selective kick beside kick form");
    }

    let pre_cuts: BigUint = rows.iter().map(|r| &r.cut_units).sum();
    let family_units: BigUint = options.families.values().map(|f| &f.allowance).sum();
    let carved = !pre_cuts.is_zero() || !options.families.is_empty() || route_catalyst > 0;

    let kicks = if caps.is_empty() {
        None
    } else {
        if !price {
            return Err("AF selective kicks require final pricing");
        }
        if carved {
            let mut pre_total = Cost::default();
            for row in &rows {
                pre_total.add(row.cost, row.calls)?;
            }
            let pool = &scale.unit / 200u32;
            let claimed = &pre_cuts + &family_units;
            if claimed >= pool || pre_total.rot == 0 {
                return Err("hybrid synthesis pool exhausted");
            }
            let avail = &pool - &claimed;
            let ratio_ceil = (&pool + &avail - 1u32) / &avail;
            let factor = ratio_ceil.to_u64().ok_or("hybrid kick range")?.max(1);
            let eff_rot = pre_total
                .rot
                .checked_mul(factor)
                .ok_or("hybrid kick range")?;
            let eps_elig = binary64(&avail, &(&scale.unit * pre_total.rot), false)?;
            let rate_elig = (3.075 * (1.0 / eps_elig).log2() + 0.86).max(1.0);
            Some(kick::replace(
                request,
                geo,
                &mut rows,
                caps,
                &options,
                Some(eff_rot),
                Some(rate_elig),
            )?)
        } else {
            Some(kick::replace(request, geo, &mut rows, caps, &options, None, None)?)
        }
    };

    let mut total = Cost::default();
    let mut counts = BTreeMap::<&str, u64>::new();
    let mut peak = 0;
    let mut body_peak = 0;
    let mut iqft_peak = 0;
    let mut ancilla = 0;
    let mut cuts = BigUint::default();
    let mut attribution = Vec::new();
    let mut pending = options.methods.clone();
    for row in rows {
        total.add(row.cost, row.calls)?;
        cuts += &row.cut_units;
        let (method, owner) = resolve(&row, &options);
        let rotations = row.cost.rot * row.calls;
        let extra = u64::from(rotations > 0 && matches!(method, "fallback" | "mixed_fallback"));
        // One protocol-local ancilla, released before the next window. A
        // channel on the core alone does not enlarge a coherent IQFT peak.
        ancilla = ancilla.max(extra);
        peak = peak.max(row.workspace + extra);
        if row.role == "exponent" {
            iqft_peak = iqft_peak.max(row.workspace + extra);
        } else {
            body_peak = body_peak.max(row.workspace + extra);
        }
        let mut charge = json!({
            "slot": row.slot,
            "role": row.role,
            "source": row.source,
            "calls": row.calls,
            "per_call_base": row.cost.base,
            "per_call_rotations": row.cost.rot,
            "rotations": rotations,
            "workspace": row.workspace,
            "measured_ancilla": extra,
            "cut_units": row.cut_units.to_string()
        });
        if rotations > 0 {
            *counts.entry(method).or_default() += rotations;
            pending.remove(row.role);
            charge["owner"] = json!(owner);
            charge["method"] = json!(method);
        } else if options
            .methods
            .get(row.role)
            .is_some_and(|&m| m == "ross_selinger")
        {
            pending.remove(row.role);
        }
        attribution.push(charge);
    }
    if !pending.is_empty() || counts.values().sum::<u64>() != total.rot {
        return Err("unresolved AF hybrid rotation ownership");
    }

    let exponent = if options.measured { 1 } else { d.rounds };
    let body = u64::from(d.data + d.work + 3);
    let registers = body + exponent;
    let readout = if options.measured {
        "semiclassical"
    } else {
        "coherent"
    };
    let step3 = if options.flag {
        "flag_carry"
    } else {
        "borrowed_helper"
    };
    let bytes = serde_json::to_vec(request).map_err(|_| "request encoding")?;

    let mut output = json!({
        "circuit": "hybrid",
        "borrow": "internal",
        "currency": "lean",
        "readout": readout,
        "step3": step3,
        "scaled_route": options.route,
        "rounds": d.rounds,
        "base_T": total.base,
        "rotations": total.rot,
        "request_sha256": format!("{:x}", Sha256::digest(bytes)),
        "method_counts": counts,
        "registers": registers,
        "peak_extra": peak,
        "catalyst": route_catalyst,
        "measured_ancilla": ancilla,
        "Q": registers + peak + route_catalyst as u64,
        "workspace": {
            "data": d.data,
            "work": d.work,
            "carry": 1,
            "flag": 1,
            "step4_helper": 1,
            "exponent": exponent,
            "core_extra": body_peak,
            "iqft_extra": iqft_peak,
            "catalyst": route_catalyst,
            "peak_extra_including_synthesis": peak
        },
        "readout_ledger": {
            "body_registers": body,
            "exponent_wires": exponent,
            "body_extra": body_peak,
            "active_iqft_extra": iqft_peak,
            "catalyst": route_catalyst,
            "feedback": if options.measured { d.rounds - 1 } else { 0 }
        },
        "attribution": attribution,
        "cut_units": cuts.to_string(),
        "denominator": scale.unit.to_string()
    });
    if !price {
        return Ok(output);
    }

    // Carved pool + selective kick settlement (beside cuts, QFT design, or scaled route).
    if carved {
        if let Some(kicks) = kicks {
        let pool = &scale.unit / 200u32;
        let claimed = &cuts + &family_units;
        if claimed >= pool || total.rot == 0 {
            return Err("hybrid synthesis pool exhausted");
        }
        let avail = &pool - &claimed;
        let removed = kicks
            .original
            .rot
            .checked_sub(total.rot)
            .ok_or("hybrid residual count")?;
        let kick_units = if removed == 0 {
            BigUint::zero()
        } else {
            let denom = BigUint::from(400u64) * BigUint::from(kicks.eff_rotations);
            let numer = BigUint::from(removed) * &scale.unit;
            (&numer + (&denom - 1u32)) / denom
        };
        if kick_units >= avail {
            return Err("hybrid synthesis pool exhausted");
        }
        let after_kick = &avail - &kick_units;
        let g_kick = kicks.gradient;
        let g_total = route_catalyst.max(g_kick as usize);
        let prep_units = if g_total >= 4 {
            (&pool / 10u32).min(&after_kick / 2u32)
        } else {
            BigUint::zero()
        };
        let synth_units = &after_kick - &prep_units;
        if synth_units.is_zero() {
            return Err("hybrid synthesis pool exhausted");
        }
        let synth_den = &scale.unit * total.rot;
        let eps_down = binary64(&synth_units, &synth_den, false)?;
        let nearest = binary64(&synth_units, &synth_den, true)?;
        let dir_opt = direct_rate(&synth_units, &synth_den);

        let prep_method = kicks.prep_method.as_str();
        let mut prep_t = if g_total >= 3 { 1.0 } else { 0.0 };
        let mut prep_precision = Value::Null;
        let mut channel = ancilla;
        let mut expected = ancilla != 0 || counts.contains_key("direct");
        if g_total >= 4 {
            let count = (g_total - 3) as u64;
            let prep_den = &scale.unit * count;
            let per_use = binary64(&prep_units, &prep_den, false)?;
            let fit = if prep_method == "ross_selinger" {
                binary64(&prep_units, &scale.unit, true)? / count as f64
            } else {
                binary64(&prep_units, &prep_den, true)?
            };
            let p_rate = native_synthesis::preparation_rate(
                prep_units.clone(),
                prep_den,
                fit,
                prep_method,
            )
            .map_err(|_| "hybrid preparation rate")?;
            prep_t += count as f64 * p_rate;
            if prep_method != "ross_selinger" {
                expected = true;
            }
            if matches!(prep_method, "fallback" | "mixed_fallback") {
                channel = 1;
            }
            prep_precision = json!({
                "count": count,
                "per_use_down": per_use,
                "model_input": fit,
                "rate": p_rate,
                "method": prep_method
            });
        }

        let mut t = total.base as f64 + prep_t;
        output["synthesis"] = json!("per_site");
        output["rate"] = Value::Null;
        for (&method, &rotations) in &counts {
            let (rate, input) = price_method(method, eps_down, nearest, dir_opt)?;
            if counts.len() == 1 {
                output["synthesis"] = json!(method);
                output["rate"] = json!(rate);
            }
            t += rotations as f64 * rate;
            for row in output["attribution"]
                .as_array_mut()
                .ok_or("missing rows")?
            {
                if row["method"] == method {
                    row["rate"] = json!(rate);
                    row["model_input"] = json!(input);
                }
            }
        }
        if !t.is_finite() || t <= 0.0 {
            return Err("AF hybrid price range");
        }
        let carries = g_kick.saturating_sub(1);
        let peak = peak.max(carries).max(channel);
        output["Q"] = json!(registers + peak + g_total as u64);
        output["T"] = json!(t);
        output["T_kind"] = json!(if expected { "expected" } else { "deterministic" });
        output["eps"] = json!(eps_down);
        output["catalyst"] = json!(g_total);
        output["prep_T"] = json!(prep_t);
        output["peak_extra"] = json!(peak);
        output["measured_ancilla"] = json!(channel);
        output["workspace"]["catalyst"] = json!(g_total);
        output["workspace"]["core_extra"] = json!(body_peak.max(carries).max(channel));
        output["workspace"]["peak_extra_including_synthesis"] = json!(peak);
        output["readout_ledger"]["body_extra"] = json!(body_peak.max(carries).max(channel));
        output["readout_ledger"]["catalyst"] = json!(g_total);
        output["selective_kick"] = json!({
            "sites": kicks.sites,
            "eligibility_rate": kicks.rate,
            "rotationsSaved": removed,
            "rotationsKept": total.rot,
            "kickT": total.base - kicks.original.base,
            "kickGradientBits": g_kick,
            "gradientBits": g_total,
            "prepRotations": g_total.saturating_sub(3),
            "deviation": kicks.deviation
        });
        output["budget"] = json!({
            "delta": "1e-2",
            "reserved": "1/200",
            "pool": "1/200",
            "direct_file_sha256": synth_data::TABLE,
            "denominator": scale.unit.to_string(),
            "cut_units": cuts.to_string(),
            "family_units": family_units.to_string(),
            "phase_units": kick_units.to_string(),
            "prep_units": prep_units.to_string(),
            "synthesis_units": synth_units.to_string(),
            "per_use_down": eps_down,
            "prep_precision": prep_precision
        });
        output["limitations"] = json!([
            format!("Logical model only: one odd {}-bit order-finding run at delta 1e-2, no classical recovery or physical costs", geo.n),
            "AF internal-borrow hybrid with scaled routes, QFT designs, and selective kicks on one shared gradient and one 1/200 pool",
            "Board convention: 4 T per Toffoli, zero transient qubits. Borrow restoration and synthesis fidelity assumed, not proved here",
            "Expected costs assume protocol-local feed-forward and independent mixtures where selected; direct uses the fitted grid"
        ]);
        return Ok(output);
        }
    }

    // Eligibility and all surviving rotations retain the pre-kick precision on uncarved kicks.
    let original = kicks.as_ref().map_or(total, |k| k.original);
    let bill = match &kick_plan {
        None => scale.settle(&cuts, route_catalyst, original, &options)?,
        Some(plan) => {
            scale.settle_reserving(&cuts, route_catalyst, original, &options, &plan.pool, &plan.reserved())?
        }
    };
    let prep_method = options.global.unwrap_or("ross_selinger");
    let prep_channel = u64::from(
        route_catalyst > 0 && matches!(prep_method, "fallback" | "mixed_fallback"),
    );
    let kick_prep_t = kick_plan.as_ref().map_or(0, |p| p.prep_t) as f64;
    let mut t = total.base as f64 + bill.prep_t + kick_prep_t;
    output["synthesis"] = json!("per_site");
    output["rate"] = Value::Null;
    for (&method, &rotations) in &counts {
        let (rate, input) = bill.rate(method)?;
        if counts.len() == 1 {
            output["synthesis"] = json!(method);
            output["rate"] = json!(rate);
        }
        t += rotations as f64 * rate;
        for row in output["attribution"]
            .as_array_mut()
            .ok_or("missing rows")?
        {
            if row["method"] == method {
                row["rate"] = json!(rate);
                row["model_input"] = json!(input);
            }
        }
    }
    if !t.is_finite() || t <= 0.0 {
        return Err("AF hybrid price range");
    }
    let final_ancilla = ancilla.max(prep_channel);
    let (kick_catalyst, kick_carries) = kick_plan.as_ref().map_or((0, 0), |p| p.width.resident());
    // The kick's gradient add holds its carries (B3: its probe) while it runs.
    let final_peak = peak.max(final_ancilla).max(u64::from(kick_carries));
    let kick_catalyst = u64::from(kick_catalyst);
    let expected = final_ancilla != 0
        || counts.contains_key("direct")
        || (route_catalyst > 0 && prep_method != "ross_selinger");
    let b3 = kick_plan.as_ref().is_some_and(|p| p.width == native_borrow::KickWidth::B3);
    let expected = expected || b3;
    output["T"] = json!(t);
    output["T_kind"] = json!(if expected { "expected" } else { "deterministic" });
    output["eps"] = bill.budget["per_use_down"].clone();
    output["budget"] = bill.budget;
    output["prep_T"] = json!(bill.prep_t + kick_prep_t);
    output["measured_ancilla"] = json!(final_ancilla);
    output["peak_extra"] = json!(final_peak);
    output["Q"] = json!(registers + final_peak + route_catalyst as u64 + kick_catalyst);
    if let Some(plan) = &kick_plan {
        // The ledger's partition names: the kick's rounding (B3: its atlas
        // loss) is a phase claim, its preparation joins the route's.
        let budget = &mut output["budget"];
        let num = |v: &Value| v.as_str().and_then(|s| s.parse::<BigUint>().ok()).unwrap_or_default();
        let route_prep = num(&budget["prep_units"]);
        budget["phase_units"] = json!(plan.rounding_units.to_string());
        budget["prep_units"] = json!((&route_prep + &plan.prep_units).to_string());
        // Self-contained fractions of the whole budget (a delta rescale keeps
        // them exact without restating them in its own denominator).
        let frac = |u: &BigUint| format!("{u}/{}", scale.unit);
        budget["route_prep"] = json!(frac(&route_prep));
        budget["kick_rounding"] = json!(frac(&plan.rounding_units));
        budget["kick_prep"] = json!(frac(&plan.prep_units));
        if let Some((dn, dd)) = delta {
            budget["delta"] = json!(format!("{dn}/{dd}"));
            budget["pool"] = json!(format!("{dn}/{}", dd * 2));
            budget["reserved"] = json!(format!("{dn}/{}", dd * 2));
        }
        let (form, bits) = match plan.width {
            native_borrow::KickWidth::B2u { b } => ("b2u", b),
            native_borrow::KickWidth::B2r { w, .. } => ("b2r", w),
            native_borrow::KickWidth::B3 => ("b3", 0),
            native_borrow::KickWidth::None => ("none", 0),
        };
        output["kick"] = json!({
            "form": form, "gradient_bits": bits, "catalyst": kick_catalyst, "carries": kick_carries,
            "sites": plan.sites,
            "prep_T": plan.prep_t, "rounding_share": format!("{}/{}", plan.shares.rounding.0, plan.shares.rounding.1),
            "prep_share": format!("{}/{}", plan.shares.prep.0, plan.shares.prep.1),
            "settlement": "declared losses first; of what they leave, a quarter for the kick's rounding, a quarter for its preparation, half for the hybrid's own rotations (B3: its certified atlas loss, no preparation)"
        });
        if let Some(atlas) = plan.b3_atlas {
            if let Ok(phase_t) = native_synthesis::b3_phase_t(plan.sites, atlas) {
                output["kick"]["phase_T"] = json!(phase_t);
            }
            output["kick"]["atlas"] = native_synthesis::atlas_descriptor_json(atlas);
            output["kick"]["error_unit"] = json!("half_diamond");
        }
        // Two resident gradients: the scaled route's (if any) and the kick's.
        output["catalyst"] = json!(route_catalyst as u64 + kick_catalyst);
        output["workspace"]["catalyst"] = json!(route_catalyst as u64 + kick_catalyst);
        output["workspace"]["kick_catalyst"] = json!(kick_catalyst);
        output["readout_ledger"]["kick_catalyst"] = json!(kick_catalyst);
    }
    output["workspace"]["peak_extra_including_synthesis"] = json!(final_peak);
    output["readout_ledger"]["body_extra"] = json!(body_peak.max(final_ancilla));
    output["limitations"] = json!([
        format!("Logical model only: one odd {}-bit order-finding run at delta 1e-2, no classical recovery or physical costs", geo.n),
        "AF internal-borrow hybrid (route A and scaled B routes, QFT designs); no grow signed shells or grow catalytic steps",
        "Board convention: 4 T per Toffoli, zero transient qubits. Borrow restoration and synthesis fidelity assumed, not proved here",
        "Expected costs assume protocol-local feed-forward and independent mixtures where selected; direct uses the fitted grid"
    ]);
    if let Some(kicks) = kicks {
        kicks.finish(&mut output, total, t, registers, final_peak, final_ancilla)?;
    }
    Ok(output)
}

/// Pre-price member ledger. A caller replacing members must still settle the
/// error budget and recompute the peak for the resulting windows.
pub fn members(binding: &Value, geo: &OrderFindingGeometry, ledger: &Value) -> Result<Value, String> {
    compose(binding, geo, ledger, false, None).map_err(str::to_owned)
}

pub fn derive(binding: &Value, geo: &OrderFindingGeometry, ledger: &Value) -> Result<Value, String> {
    derive_at(binding, geo, ledger, None)
}

/// `derive` at the run's failure budget: the rectangles' kick forms and the
/// exponent's own CT size their catalyst against it.
pub fn derive_at(
    binding: &Value, geo: &OrderFindingGeometry,
    ledger: &Value,
    delta: Option<(u128, u128)>) -> Result<Value, String> {
    compose(binding, geo, ledger, true, delta).map_err(str::to_owned)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn geo2048() -> OrderFindingGeometry {
        OrderFindingGeometry::for_n(2048).unwrap()
    }
    use sha2::{Digest, Sha256};

    fn k14_shave_request() -> Value {
        json!({
            "mode": "PhaseProduct",
            "overflow": "shave",
            "exact_widths": true,
            "scratch_negation": false,
            "bands": [{
                "k": 2,
                "threshold": 14,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [[4,0],[2,1],[3,0,1,0,0],[4,0],[2,1],[3,0,1,0,0],[3,0,1,0,0],[4,0],[3,0,1,1,0]]
            }]
        })
    }

    fn shave_ledger(req: &Value) -> Value {
        shave_ledger_at(req, &geo2048())
    }

    // The product evidence the full board attaches at width `geo.n`.
    fn shave_ledger_at(req: &Value, geo: &OrderFindingGeometry) -> Value {
        let raw = serde_json::to_vec(req).unwrap();
        let product = json!({
            "ok": true,
            "state": "structural",
            "width": geo.n,
            "mode": "PhaseProduct",
            "overflow": "shave",
            "tree": false,
            "raw_sha256": format!("{:x}", Sha256::digest(&raw))
        });
        native_borrow::ledger(req, geo, &product).unwrap()
    }

    fn assert_budget_exact(bill: &Value) {
        let b = &bill["budget"];
        if b.get("residual_units").is_some() {
            let den = b["denominator"].as_u64().unwrap();
            let sum = b["rounding_units"].as_u64().unwrap()
                + b["preparation_units"].as_u64().unwrap()
                + b["unused_units"].as_u64().unwrap()
                + b["residual_units"].as_u64().unwrap();
            assert_eq!(sum * 200, den);
        } else {
            let den: BigUint = b["denominator"].as_str().unwrap().parse().unwrap();
            let keys: &[&str] = if b.get("phase_units").is_some() {
                &["cut_units", "family_units", "phase_units", "prep_units", "synthesis_units"]
            } else {
                &["cut_units", "family_units", "prep_units", "synthesis_units"]
            };
            let sum: BigUint = keys
                .iter()
                .map(|k| b[k].as_str().unwrap().parse::<BigUint>().unwrap())
                .sum();
            assert_eq!(sum * 200u32, den);
        }
        assert_eq!(
            bill["Q"].as_u64().unwrap(),
            bill["registers"].as_u64().unwrap()
                + bill["peak_extra"].as_u64().unwrap()
                + bill["catalyst"].as_u64().unwrap()
        );
    }

    #[test]
    fn legacy_j5hybrid_prices_at_other_widths() {
        let req = k14_shave_request();
        let mut t = Vec::new();
        for n in [128u32, 2048, 4096] {
            let geo = OrderFindingGeometry::for_n(n).unwrap();
            let ledger = shave_ledger_at(&req, &geo);
            let binding = json!({
                "board": "full",
                "request": req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_scaled_catalytic_route": "B-Y",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {"schema": "forshor.design-local/v1", "qft": {}}
                    }
                }
            });
            let bill = derive(&binding, &geo, &ledger).unwrap_or_else(|e| panic!("n = {n}: {e}"));
            assert_budget_exact(&bill);
            assert!(bill["catalyst"].as_u64().unwrap() >= geo.work_w);
            t.push(bill["T"].as_f64().unwrap());
        }
        assert!(t.windows(2).all(|w| w[0] < w[1]), "{t:?}");
    }

    #[test]
    fn scaled_routes_on_internal_borrow_hybrid() {
        let req = k14_shave_request();
        let ledger = shave_ledger(&req);
        for route in ["B-Y", "B-ext", "B-pp"] {
            for cmp_qft in [
                json!({}),
                json!({"comparator": {"backend": "catalytic", "target": "exact"}}),
                json!({"comparator": {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}}),
            ] {
                for ro in ["coherent", "semiclassical"] {
                    let binding = json!({
                        "board": "full",
                        "request": req,
                        "submitted": {
                            "submitted_readout": ro,
                            "submitted_comparator": "HRS-PP-hybrid",
                            "submitted_scaled_catalytic_route": route,
                            "submitted_full_run": {
                                "schema": "forshor.full-run-selection/v1",
                                "design": {
                                    "schema": "forshor.design-local/v1",
                                    "qft": cmp_qft
                                }
                            }
                        }
                    });
                    let bill = derive(&binding, &geo2048(), &ledger).expect("scaled route must price");
                    assert_budget_exact(&bill);
                    assert!(bill["catalyst"].as_u64().unwrap() >= 2347);
                    assert!(bill["T"].as_f64().unwrap() > 0.0);
                }
            }
        }
    }

    #[test]
    fn qft_designs_on_internal_borrow_hybrid() {
        let req = k14_shave_request();
        let ledger = shave_ledger(&req);
        for (fam, choice, ro) in [
            ("data", json!({"backend": "catalytic", "target": "exact"}), "semiclassical"),
            ("data", json!({"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}), "coherent"),
            ("data", json!({"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}), "semiclassical"),
            ("work", json!({"backend": "catalytic", "target": "exact"}), "semiclassical"),
            ("work", json!({"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}), "semiclassical"),
            ("comparator", json!({"backend": "catalytic", "target": "exact"}), "coherent"),
            ("comparator", json!({"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}), "semiclassical"),
            ("exponent", json!({"backend": "catalytic", "target": "exact"}), "coherent"),
            ("exponent", json!({"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}), "coherent"),
        ] {
            let binding = json!({
                "board": "full",
                "request": req,
                "submitted": {
                    "submitted_readout": ro,
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": { fam: choice }
                        }
                    }
                }
            });
            let bill = derive(&binding, &geo2048(), &ledger).expect("qft design must price");
            assert_budget_exact(&bill);
            assert!(bill["T"].as_f64().unwrap() > 0.0);
        }
    }

    #[test]
    fn internal_borrow_hybrid_kicks_step1_step5_and_carved_step4() {
        let req = k14_shave_request();
        let ledger = shave_ledger(&req);

        // 1. Controlled Step 1 and Step 5 kicks on internal-borrow hybrid
        for step_name in ["step1", "step5"] {
            let binding = json!({
                "board": "full",
                "request": req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {
                                step_name: {"backend": "selective_kick", "max_gradient_bits": 32}
                            }
                        }
                    }
                }
            });
            let bill = derive(&binding, &geo2048(), &ledger).expect("step1/step5 must price");
            assert_budget_exact(&bill);
            assert!(bill["selective_kick"]["rotationsSaved"].as_u64().unwrap() > 0);
        }

        // 2. Step 4 kick beside scaled=B-Y, cut.wide=truncated, and qft.comparator=catalytic.exact
        for extra_sub in [
            json!({"submitted_scaled_catalytic_route": "B-Y"}),
            json!({"submitted_hybrid_approx_ct": {"schema": "forshor.hybrid-approx-ct/v2", "wide": {"cut": "truncated", "t": 85}}}),
            json!({"submitted_full_run": {"schema": "forshor.full-run-selection/v1", "design": {"schema": "forshor.design-local/v1", "qft": {"comparator": {"backend": "catalytic", "target": "exact"}}, "phase_product": {"step4": {"backend": "selective_kick", "max_gradient_bits": 32}}}}}),
        ] {
            let mut sub = json!({
                "submitted_readout": "semiclassical",
                "submitted_comparator": "HRS-PP-hybrid",
                "submitted_full_run": {
                    "schema": "forshor.full-run-selection/v1",
                    "design": {
                        "schema": "forshor.design-local/v1",
                        "qft": {},
                        "phase_product": {
                            "step4": {"backend": "selective_kick", "max_gradient_bits": 32}
                        }
                    }
                }
            });
            for (k, v) in extra_sub.as_object().unwrap() {
                sub[k] = v.clone();
            }
            let binding = json!({"board": "full", "request": req, "submitted": sub});
            let bill = derive(&binding, &geo2048(), &ledger).expect("carved step4 must price");
            assert_budget_exact(&bill);
            assert!(bill["T"].as_f64().unwrap() > 0.0);
        }
    }
}
