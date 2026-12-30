//! Extended compose overlays:
//!   - selective_kick and catalytic steps on signed/sliced/scratch_neg/shave/leaf/PTP
//!     modules and on HRS-PP-hybrid ledgers (exact Lagrange PTP weights, exact variable-width AF shave
//!     tap enumeration, ceiling catalytic bounds).
//!   - primitive (`catalytic-b2`, `adaptive-b3`) and leaf (`uniform`, `cma`+`rest`,
//!     `signed_product`, `rotations`) overlays on arbitrary compose sizes, including mixed uniform+cma
//!     and multi-cma modules, HRS scratch sub-site coverage, and exact disjoint partition accounting.
//!   - live QuantumSubroutineRegistry resolution (`ext_phase_arith`, `baseline_phase_arith`)
//!     on compose controlled steps (step1 Forward, step5 Adjoint) with exact `x + z <= 60` gate streams
//!     and continuous certified scaling for `x + z > 60` (consistent 7T/Toffoli tariff, 0 error).
use super::extended::{
    eval_ptp, is_ptp, module_leaf_overlay, signed_leaf_delta, signed_terminal, strip_leaf_overlay,
    twiddles, GrowCensus,
};
use crate::json::{object, tag, Object, Result};
use crate::size::algebra::{nat, small};
use crate::subroutine_cli::{build_registry, resolve_provider};
use borrow_primitive::{residue as af_residue, split as af_split, term as af_term};
use forshor_components::{
    ControlMode, SubroutineDirection, SubroutineKind, SubroutineRefusal, SubroutineRequest,
};
use forshor_schema::{rounding_bound_per_site, GeneratorSchedule, SeedPolicy};
use native_kick12::instance::{
    multipliers as kick_multipliers, multipliers_schedule as kick_multipliers_schedule,
};
use native_param::{
    product::Route,
    table::{self, Table},
};
use num_bigint::{BigInt, BigUint as Nat, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{btree_map::Entry, BTreeMap, BTreeSet, HashMap};
use std::f64::consts::PI;

type LeafRow = (BigInt, Nat, u64, u64, u64);

const BILLION: u64 = 1_000_000_000;
const MAX_SHAVE_CP: u64 = 20_000_000;

fn pi_up_num() -> Nat {
    // pi < 314159265358979323846264338328 / 10^29
    Nat::from(314_159_265_358_979_323_846_264_338_328u128)
}

fn pi_up_den() -> Nat {
    Nat::from(10u32).pow(29)
}

/// 10^60: error bounds are also reported in units of 10^-60 (rounded up once).
fn units60_scale() -> Nat {
    Nat::from(10u32).pow(60)
}

fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a % &b;
        a = b;
        b = r;
    }
    a
}

fn big_dec(v: &Value) -> Result<Nat> {
    v.as_str()
        .ok_or("catalyst_units")?
        .parse()
        .map_err(|_| "catalyst_units")
}

fn integer(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("transform_integer")
}

// ============================================================================
// Primitive / Leaf / Provider Spec Parsing
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrimitiveSpec {
    CatalyticB2,
    AdaptiveB3,
}

impl PrimitiveSpec {
    pub fn parse(v: &Value) -> Result<Self> {
        let obj = object(v, &["schema", "backend", "scope"]).map_err(|_| "primitive_selector")?;
        if let Some(s) = obj.get("schema") {
            if s != "forshor.primitive-selection/v1" {
                return Err("primitive_selector");
            }
        }
        if let Some(sc) = obj.get("scope") {
            if !matches!(sc.as_str(), Some("pp" | "ptp" | "full")) {
                return Err("primitive_selector");
            }
        }
        match tag(obj, "backend", "").map_err(|_| "primitive_selector")? {
            "catalytic-b2" | "catalyticB2" => Ok(Self::CatalyticB2),
            "adaptive-b3" | "adaptiveB3" => Ok(Self::AdaptiveB3),
            _ => Err("primitive_selector"),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::CatalyticB2 => "catalytic-b2",
            Self::AdaptiveB3 => "adaptive-b3",
        }
    }
}

#[derive(Clone)]
pub enum LeafSpec {
    Uniform,
    SignedProduct,
    Rotations(String),
    Cma {
        max_error: String,
        max_leaf_bits: Option<u64>,
        rest: String,
    },
    /// Hamming-weight phasing leaf `hwp(r)` (`m - popcount(m)` Toffolis, `floor(log2 m) + 1` rotations).
    Hwp {
        r_cap: Option<u64>,
        measured_uncompute: bool,
    },
    /// Merged / Load-Free `LoadFreeLeafP` replacing loaded `CtrlAddConstIntoCatalyst`
    /// with B1 `ConstKickback(b, k)` (saving `2*b - 1` transient ancillas; enforces `seed_not_fresh`
    /// and an honest `"MODEL"` cap when `mixed_rounding == true` with fresh draws; an
    /// `rng_stream_id` alone is a label, not a committed transcript, and never earns `"BOUND"`).
    /// `seed_policy` (default fresh per site and shot): a fixed seed prices the rounding at its
    /// linear deterministic bound.
    LoadFreeLeafP {
        catalyst_bits: u64,
        mixed_rounding: bool,
        fresh_rng: bool,
        rng_stream_id: Option<String>,
        seed_policy: SeedPolicy,
    },
}

impl LeafSpec {
    pub fn parse(v: &Value) -> Result<Self> {
        let obj = object(
            v,
            &[
                "schema",
                "form",
                "method",
                "max_error",
                "max_leaf_bits",
                "rest",
                "r_cap",
                "measured_uncompute",
                "catalyst_bits",
                "mixed_rounding",
                "fresh_rng",
                "rng_stream_id",
                "seed_policy",
            ],
        )
        .map_err(|_| "leaf_selector")?;
        if let Some(s) = obj.get("schema") {
            if s != "forshor.phase-leaf/v1" {
                return Err("leaf_selector");
            }
        }
        let check_only = |allowed: &[&str]| -> Result<()> {
            if obj.keys().any(|k| !allowed.contains(&k.as_str())) {
                return Err("leaf_selector");
            }
            Ok(())
        };
        match tag(obj, "form", "").map_err(|_| "leaf_selector")? {
            "uniform" => {
                check_only(&["schema", "form"])?;
                Ok(Self::Uniform)
            }
            "signed_product" => {
                check_only(&["schema", "form"])?;
                Ok(Self::SignedProduct)
            }
            "rotations" => {
                check_only(&["schema", "form", "method"])?;
                let m = tag(obj, "method", "").map_err(|_| "leaf_selector")?;
                if !matches!(m, "ross_selinger" | "fallback" | "mixed_fallback" | "direct") {
                    return Err("synthesis_method");
                }
                Ok(Self::Rotations(m.to_owned()))
            }
            "cma" => {
                check_only(&["schema", "form", "max_error", "max_leaf_bits", "rest"])?;
                let allowance = tag(obj, "max_error", "").map_err(|_| "leaf_selector")?;
                if allowance.is_empty() {
                    return Err("leaf_selector");
                }
                native_catalytic::reserve(allowance).map_err(|_| "leaf_selector")?;
                let cutoff = match obj.get("max_leaf_bits") {
                    None => None,
                    Some(c) => Some(c.as_u64().filter(|&n| n > 0).ok_or("leaf_selector")?),
                };
                let rest = tag(obj, "rest", "ross_selinger").map_err(|_| "leaf_selector")?;
                if !matches!(rest, "ross_selinger" | "fallback" | "mixed_fallback" | "direct") {
                    return Err("synthesis_method");
                }
                if cutoff.is_none() && rest != "ross_selinger" {
                    return Err("cma_rest_without_cutoff");
                }
                Ok(Self::Cma {
                    max_error: allowance.to_owned(),
                    max_leaf_bits: cutoff,
                    rest: rest.to_owned(),
                })
            }
            "hwp" => {
                check_only(&["schema", "form", "r_cap", "measured_uncompute"])?;
                let r_cap = match obj.get("r_cap") {
                    None => None,
                    Some(rv) => Some(
                        rv.as_u64()
                            .filter(|&r| (1..=forshor_schema::geometry::limits::R_CAP).contains(&r))
                            .ok_or("leaf_selector")?,
                    ),
                };
                let measured_uncompute = match obj.get("measured_uncompute") {
                    None => false,
                    Some(Value::Bool(b)) => *b,
                    _ => return Err("leaf_selector"),
                };
                Ok(Self::Hwp {
                    r_cap,
                    measured_uncompute,
                })
            }
            "load_free_leaf_p" => {
                check_only(&[
                    "schema",
                    "form",
                    "catalyst_bits",
                    "mixed_rounding",
                    "fresh_rng",
                    "rng_stream_id",
                    "seed_policy",
                ])?;
                let catalyst_bits = obj
                    .get("catalyst_bits")
                    .and_then(Value::as_u64)
                    .filter(|&b| (4..=64).contains(&b))
                    .ok_or("leaf_selector")?;
                let mixed_rounding = match obj.get("mixed_rounding") {
                    None => false,
                    Some(Value::Bool(b)) => *b,
                    _ => return Err("leaf_selector"),
                };
                let seed_policy = match obj.get("seed_policy") {
                    None => SeedPolicy::FreshPerSiteShot,
                    Some(v) => SeedPolicy::from_json(v).map_err(|_| "leaf_selector")?,
                };
                let fresh_rng = match obj.get("fresh_rng") {
                    None => !mixed_rounding && seed_policy.is_fresh(),
                    Some(Value::Bool(b)) => *b,
                    _ => return Err("leaf_selector"),
                };
                // A fixed seed is not a fresh draw: declaring both is a contradiction.
                if fresh_rng && !seed_policy.is_fresh() {
                    return Err("leaf_selector");
                }
                let rng_stream_id = match obj.get("rng_stream_id") {
                    None => None,
                    Some(v) => {
                        let s = v.as_str().ok_or("leaf_selector")?;
                        if s.is_empty()
                            || s.len() > 128
                            || !s.bytes().all(|b| b.is_ascii_graphic())
                        {
                            return Err("leaf_selector");
                        }
                        Some(s.to_owned())
                    }
                };
                if mixed_rounding && !fresh_rng && seed_policy.is_fresh() {
                    return Err("seed_not_fresh");
                }
                Ok(Self::LoadFreeLeafP {
                    catalyst_bits,
                    mixed_rounding,
                    fresh_rng,
                    rng_stream_id,
                    seed_policy,
                })
            }
            _ => Err("leaf_selector"),
        }
    }

    pub fn describe(&self) -> Value {
        match self {
            Self::Uniform => json!({"form": "uniform"}),
            Self::SignedProduct => json!({"form": "signed_product"}),
            Self::Rotations(m) => json!({"form": "rotations", "method": m}),
            Self::Cma {
                max_error,
                max_leaf_bits,
                rest,
            } => json!({
                "form": "cma",
                "max_error": max_error,
                "max_leaf_bits": max_leaf_bits,
                "rest": rest
            }),
            Self::Hwp {
                r_cap,
                measured_uncompute,
            } => json!({
                "form": "hwp",
                "r_cap": r_cap,
                "measured_uncompute": measured_uncompute
            }),
            Self::LoadFreeLeafP {
                catalyst_bits,
                mixed_rounding,
                fresh_rng,
                rng_stream_id,
                seed_policy,
            } => {
                let mut d = json!({
                    "form": "load_free_leaf_p",
                    "catalyst_bits": catalyst_bits,
                    "mixed_rounding": mixed_rounding,
                    "fresh_rng": fresh_rng,
                    "rng_stream_id": rng_stream_id
                });
                // The default policy adds nothing, so default designs describe byte-identically.
                if !seed_policy.is_fresh() {
                    d["seed_policy"] = seed_policy.to_json();
                }
                d
            }
        }
    }
}

#[derive(Clone)]
pub struct ProviderSpec {
    pub key: String,
    pub provider_id: &'static str,
    pub implementation_rev: &'static str,
    pub disabled: Vec<String>,
}

impl ProviderSpec {
    pub fn parse(msg: &Object) -> Result<Option<Self>> {
        let disabled = match msg.get("disabled_providers") {
            None => Vec::new(),
            Some(Value::Array(items)) => {
                let mut out = Vec::with_capacity(items.len());
                for it in items {
                    out.push(it.as_str().ok_or("provider_selector")?.to_owned());
                }
                out
            }
            _ => return Err("provider_selector"),
        };
        let Some(pv) = msg.get("provider") else {
            if !disabled.is_empty() {
                return Err("provider_selector");
            }
            return Ok(None);
        };
        let key = pv.as_str().ok_or("provider_selector")?;
        let reg = build_registry(&disabled);
        let p = resolve_provider(&reg, key).map_err(|e| match e {
            SubroutineRefusal::Unknown { .. } => "unknown_provider",
            SubroutineRefusal::Disabled { .. } => "provider_disabled",
            _ => "provider_refused",
        })?;
        if !p.supports(SubroutineKind::ControlledModMulStep) {
            return Err("provider_refused");
        }
        Ok(Some(Self {
            key: key.to_owned(),
            provider_id: p.provider_id(),
            implementation_rev: p.implementation_rev(),
            disabled,
        }))
    }

    pub fn describe(&self) -> Value {
        json!({
            "provider_key": self.key,
            "provider_id": self.provider_id,
            "implementation_rev": self.implementation_rev,
            "supports_qft": true,
            "supports_modmul": true
        })
    }
}

/// Detect all distinct module-level `uniform` and `cma` overlays across `roles`.
/// Distinct `(max_error, max_leaf_bits, rest)` configs each contribute one allowance
/// to `fixed_reservation` and receive their own CMA optimization pass.
pub fn detect_module_overlays(roles: &Value) -> (bool, Vec<String>) {
    let mut has_b2 = false;
    let mut cma_configs: BTreeSet<(String, Option<u64>, String)> = BTreeSet::new();
    if let Some(map) = roles.as_object() {
        for req in map.values() {
            if let Some(ov) = module_leaf_overlay(req) {
                if ov == "cma" {
                    if let Some(e) = req.get("max_error").and_then(Value::as_str) {
                        let cut = req.get("max_leaf_bits").and_then(Value::as_u64);
                        let rest = req
                            .get("rest")
                            .and_then(Value::as_str)
                            .unwrap_or("ross_selinger")
                            .to_owned();
                        cma_configs.insert((e.to_owned(), cut, rest));
                    }
                } else {
                    has_b2 = true;
                }
            }
        }
    }
    let allowances = cma_configs.into_iter().map(|(e, _, _)| e).collect();
    (has_b2, allowances)
}

// ============================================================================
// Exact Rational Weight & Grow / PTP Leaf Enumeration
// ============================================================================

struct Weight {
    num: BigInt,
    den: Nat,
}

impl Weight {
    fn times(&self, other: &Self) -> Result<Self> {
        let num = &self.num * &other.num;
        let den = &self.den * &other.den;
        if num.bits().max(den.bits()) > 65_536 {
            return Err("kick_census_or_limit");
        }
        Ok(Self { num, den })
    }

    fn reduced(&self) -> (BigInt, Nat) {
        if self.den.is_one() {
            return (self.num.clone(), Nat::one());
        }
        let g = gcd_nat(self.den.clone(), self.num.magnitude() % &self.den);
        (&self.num / BigInt::from(g.clone()), &self.den / g)
    }

    fn turn(&self, scale: u64) -> (BigInt, Nat) {
        let Some(zeros) = self.num.trailing_zeros() else {
            return (BigInt::zero(), Nat::one());
        };
        let twos = self.den.trailing_zeros().unwrap_or(0);
        let mut odd = &self.den >> twos;
        let cancel = zeros.min(scale + twos);
        let mut n = self.num.magnitude() >> cancel;
        if !odd.is_one() {
            let g = gcd_nat(odd.clone(), &n % &odd);
            n /= &g;
            odd /= g;
        }
        let shift = scale + twos - cancel;
        let d = &odd << shift;
        if odd.is_one() {
            n &= &d - 1u32;
        } else {
            n %= &d;
        }
        if self.num.sign() == Sign::Minus && !n.is_zero() {
            n = &d - n;
        }
        (BigInt::from(n), d)
    }
}

fn lagrange_weights(nodes: &[(BigInt, BigInt)], limb: u64) -> Result<Vec<Weight>> {
    let mut out = Vec::with_capacity(nodes.len());
    for (i, (x, y)) in nodes.iter().enumerate() {
        let mut num = BigInt::one();
        let mut den = BigInt::one();
        for (j, (u, v)) in nodes.iter().enumerate() {
            if i != j {
                num *= (v << limb) - u;
                den *= x * v - y * u;
            }
        }
        if den.is_zero() {
            return Err("kick_census_or_limit");
        }
        if den.sign() == Sign::Minus {
            num = -num;
        }
        let mut den_u = den.into_parts().1;
        let g = gcd_nat(den_u.clone(), num.magnitude() % &den_u);
        num /= BigInt::from(g.clone());
        den_u /= g;
        out.push(Weight { num, den: den_u });
    }
    Ok(out)
}

fn parse_band_nodes(req: &Value) -> Result<Vec<Vec<(BigInt, BigInt)>>> {
    let bands = req["bands"].as_array().ok_or("kick_census_or_limit")?;
    let mut all = Vec::with_capacity(bands.len());
    for b in bands {
        let pts = b["points"].as_array().ok_or("kick_census_or_limit")?;
        let mut row = Vec::with_capacity(pts.len());
        for pt in pts {
            let recip = pt[0].as_bool().ok_or("kick_census_or_limit")?;
            let val: BigInt = pt[1]
                .to_string()
                .parse()
                .map_err(|_| "kick_census_or_limit")?;
            if recip {
                row.push((BigInt::one(), val));
            } else {
                row.push((val, BigInt::one()));
            }
        }
        all.push(row);
    }
    Ok(all)
}

fn enumerate_grow_leaves(
    req: &Value,
    x: u64,
    z: u64,
    shifts: &[u64],
    scale: Option<u64>,
    modulus: &Nat,
) -> Result<Vec<LeafRow>> {
    let mut clean = strip_leaf_overlay(req);
    if let Some(o) = clean.as_object_mut() {
        o.remove("leaf_method");
    }
    clean["scratch_negation"] = json!(false);
    clean["sliced_add"] = json!(false);
    let bands = Vec::<table::Band>::deserialize(&clean["bands"])
        .map_err(|_| "kick_census_or_limit")?;
    let tables = table::compile(bands).map_err(|_| "kick_census_or_limit")?;
    let node_pts = parse_band_nodes(&clean)?;
    let root = if let Some(tree) = clean.get("tree") {
        let words = Vec::<usize>::deserialize(tree).map_err(|_| "kick_census_or_limit")?;
        Route::parse(&mut words.as_slice(), &tables, 0).map_err(|_| "kick_census_or_limit")?
    } else {
        Route::Bands
    };

    let mut rows: BTreeMap<(BigInt, Nat, u64, u64), u64> = BTreeMap::new();
    let mut level_cache: HashMap<(usize, u64, u64), (u64, Vec<u64>, Vec<Weight>)> = HashMap::new();

    #[allow(clippy::too_many_arguments)]
    fn visit(
        tables: &[Table],
        node_pts: &[Vec<(BigInt, BigInt)>],
        route: &Route,
        x: u64,
        z: u64,
        path: &Weight,
        depth: usize,
        shifts: &[u64],
        scale: Option<u64>,
        level_cache: &mut HashMap<(usize, u64, u64), (u64, Vec<u64>, Vec<Weight>)>,
        rows: &mut BTreeMap<(BigInt, Nat, u64, u64), u64>,
    ) -> Result<()> {
        if depth > 64 {
            return Err("kick_census_or_limit");
        }
        let width = x.max(z);
        let idx = match route {
            Route::Leaf => None,
            Route::Bands => tables.iter().position(|t| t.threshold <= width),
            Route::Node(i, _) => Some(*i),
        };
        if let Some(i) = idx {
            let key = (i, x, z);
            if !level_cache.contains_key(&key) {
                let (common, narrow) = tables[i].widths(x, z);
                let weights = if common < width {
                    lagrange_weights(&node_pts[i], x.min(z) / tables[i].k)?
                } else {
                    Vec::new()
                };
                level_cache.insert(key, (common, narrow, weights));
            }
            let common = level_cache[&key].0;
            if common < width {
                let narrow = level_cache[&key].1.clone();
                let w_len = level_cache[&key].2.len();
                for j in 0..w_len {
                    let next_path = path.times(&level_cache[&key].2[j])?;
                    let (sub, side) = match route {
                        Route::Node(_, children) => (&children[j], narrow[j]),
                        _ => (route, common),
                    };
                    visit(
                        tables,
                        node_pts,
                        sub,
                        side,
                        side,
                        &next_path,
                        depth + 1,
                        shifts,
                        scale,
                        level_cache,
                        rows,
                    )?;
                }
                return Ok(());
            }
        }
        for &offset in shifts {
            let (n, d) = if let Some(sc) = scale {
                path.turn(sc.checked_sub(offset).ok_or("kick_census_or_limit")?)
            } else {
                Weight {
                    num: &path.num << offset,
                    den: path.den.clone(),
                }
                .reduced()
            };
            *rows.entry((n, d, x, z)).or_insert(0) += 1;
            if rows.len() > 100_000 {
                return Err("kick_census_or_limit");
            }
        }
        Ok(())
    }

    let root_weight = Weight {
        num: if scale.is_none() {
            BigInt::one()
        } else {
            BigInt::from(modulus.clone())
        },
        den: Nat::one(),
    };
    visit(
        &tables,
        &node_pts,
        &root,
        x,
        z,
        &root_weight,
        0,
        shifts,
        scale,
        &mut level_cache,
        &mut rows,
    )?;
    Ok(rows
        .into_iter()
        .map(|((n, d, lx, lz), m)| (n, d, lx, lz, m))
        .collect())
}

/// Exact Toom-Cook Lagrange weight enumeration for `PhaseTripleProduct` bands.
/// Preserves every interpolation denominator across all `3*k - 2` evaluation points.
fn enumerate_ptp_leaves(
    req: &Value,
    side: u64,
    scale: Option<u64>,
    modulus: &Nat,
) -> Result<Vec<LeafRow>> {
    let clean = strip_leaf_overlay(req);
    let raw_bands = clean["bands"].as_array().ok_or("kick_census_or_limit")?;
    let node_pts = parse_band_nodes(&clean)?;
    // Project each band's 2*k - 1 markers (matching native_triple/src/lib.rs:51-75) to get exact child widths.
    let mut projected = Vec::with_capacity(raw_bands.len());
    for band in raw_bands {
        let k = band["k"].as_u64().ok_or("kick_census_or_limit")? as usize;
        let pts = band["points"].as_array().ok_or("kick_census_or_limit")?;
        let mut prog = band.clone();
        prog["points"] = json!(&pts[..2 * k - 1]);
        let mut markers = 0usize;
        if let Some(ops) = prog["ops"].as_array_mut() {
            ops.retain(|op| {
                if op[0] == 4 {
                    markers += 1;
                    return markers <= 2 * k - 1;
                }
                true
            });
        }
        projected.push(
            table::Band::deserialize(&prog).map_err(|_| "kick_census_or_limit")?,
        );
    }
    let tables = table::compile(projected).map_err(|_| "kick_census_or_limit")?;

    let mut rows: BTreeMap<(BigInt, Nat, u64, u64), u64> = BTreeMap::new();
    let mut level_cache: HashMap<(usize, u64), (u64, Vec<Weight>)> = HashMap::new();

    #[allow(clippy::too_many_arguments)]
    fn visit_ptp(
        tables: &[Table],
        node_pts: &[Vec<(BigInt, BigInt)>],
        w: u64,
        path: &Weight,
        depth: usize,
        scale: Option<u64>,
        level_cache: &mut HashMap<(usize, u64), (u64, Vec<Weight>)>,
        rows: &mut BTreeMap<(BigInt, Nat, u64, u64), u64>,
    ) -> Result<()> {
        if depth > 64 {
            return Err("kick_census_or_limit");
        }
        if let Some(i) = tables.iter().position(|t| t.threshold <= w) {
            let key = (i, w);
            if !level_cache.contains_key(&key) {
                let child = tables[i].widths(w, w).0;
                let weights = if child < w {
                    lagrange_weights(&node_pts[i], w / tables[i].k)?
                } else {
                    Vec::new()
                };
                level_cache.insert(key, (child, weights));
            }
            let child = level_cache[&key].0;
            if child < w {
                let len = level_cache[&key].1.len();
                for j in 0..len {
                    let next_path = path.times(&level_cache[&key].1[j])?;
                    visit_ptp(
                        tables,
                        node_pts,
                        child,
                        &next_path,
                        depth + 1,
                        scale,
                        level_cache,
                        rows,
                    )?;
                }
                return Ok(());
            }
        }
        let (n, d) = if let Some(sc) = scale {
            path.turn(sc)
        } else {
            path.reduced()
        };
        // Digital triple leaf has 3*w - 2 rotation sites -> represent with lx + lz = 3*w - 2.
        let lx = (2 * w).saturating_sub(1).max(1);
        let lz = w.saturating_sub(1).max(1);
        *rows.entry((n, d, lx, lz)).or_insert(0) += 1;
        if rows.len() > 100_000 {
            return Err("kick_census_or_limit");
        }
        Ok(())
    }

    let root_weight = Weight {
        num: if scale.is_none() {
            BigInt::one()
        } else {
            BigInt::from(modulus.clone())
        },
        den: Nat::one(),
    };
    visit_ptp(
        &tables,
        &node_pts,
        side.max(2),
        &root_weight,
        0,
        scale,
        &mut level_cache,
        &mut rows,
    )?;
    Ok(rows
        .into_iter()
        .map(|((n, d, lx, lz), m)| (n, d, lx, lz, m))
        .collect())
}

// ============================================================================
// Exact Variable-Width AF Shave Tap Enumeration (mirrors native_taps)
// ============================================================================

struct AfAngle {
    num: BigInt,
    den: Nat,
    shift: i32,
}

impl AfAngle {
    fn new(mut num: BigInt, mut den: Nat, mut shift: i32) -> Result<Self> {
        if den.is_zero() || num.bits() + den.bits() > forshor_schema::geometry::limits::MAX_AF_ANGLE_BITS {
            return Err("kick_census_or_limit");
        }
        if num.is_zero() {
            return Ok(Self {
                num,
                den: Nat::one(),
                shift: 0,
            });
        }
        let a = num.trailing_zeros().unwrap_or(0);
        let b = den.trailing_zeros().unwrap_or(0);
        num >>= a;
        den >>= b;
        shift += a as i32 - b as i32;
        if !den.is_one() {
            let g = gcd_nat(den.clone(), num.magnitude() % &den);
            if !g.is_one() {
                num /= BigInt::from(g.clone());
                den /= g;
            }
        }
        Ok(Self { num, den, shift })
    }

    fn times(&self, weight: &BigInt) -> Result<Self> {
        if let Some(h) = weight.trailing_zeros().filter(|h| h + 1 == weight.bits()) {
            let num = if weight.sign() == Sign::Minus {
                -&self.num
            } else {
                self.num.clone()
            };
            return Ok(Self {
                num,
                den: self.den.clone(),
                shift: self.shift + h as i32,
            });
        }
        Self::new(&self.num * weight, self.den.clone(), self.shift)
    }
}

struct AfBand {
    threshold: u64,
    k: u32,
    points: Vec<(BigInt, BigInt)>,
}

impl AfBand {
    fn parse(band: &Value) -> Result<Self> {
        let threshold = band["threshold"].as_u64().unwrap_or(u64::MAX);
        let k = band["k"]
            .as_u64()
            .filter(|k| (2..=64).contains(k))
            .ok_or("kick_census_or_limit")? as u32;
        let raw = band["points"].as_array().ok_or("kick_census_or_limit")?;
        let mut points = Vec::with_capacity(raw.len());
        for pt in raw {
            let recip = pt[0].as_bool().ok_or("kick_census_or_limit")?;
            let v: BigInt = pt[1]
                .to_string()
                .parse()
                .map_err(|_| "kick_census_or_limit")?;
            points.push(if recip {
                (BigInt::one(), v)
            } else {
                (v, BigInt::one())
            });
        }
        Ok(Self {
            threshold,
            k,
            points,
        })
    }

    fn angle(&self, parent: &AfAngle, i: usize, low: u32) -> Result<AfAngle> {
        let (a, b) = &self.points[i];
        let mut num = parent.num.clone();
        let mut den = BigInt::from(parent.den.clone());
        for (j, (c, d)) in self.points.iter().enumerate() {
            if i != j {
                num *= (d << low) - c;
                den *= a * d - b * c;
            }
        }
        if den.is_negative() {
            num = -num;
        }
        AfAngle::new(num, den.into_parts().1, parent.shift)
    }

    fn node(
        &self,
        out: &mut AfTapCensus,
        bands: &[AfBand],
        x: u32,
        z: u32,
        parent: &AfAngle,
    ) -> Result<()> {
        let (low, _) = af_split(x.min(z), self.k);
        let limbs = |width: u32| {
            let mut widths = vec![low; self.k as usize];
            *widths.last_mut().unwrap() = width - (self.k - 1) * low;
            widths
        };
        let (left, right) = (limbs(x), limbs(z));
        for (i, (a, b)) in self.points.iter().enumerate() {
            let angle = self.angle(parent, i, low)?;
            let single = a.is_zero() || b.is_zero();
            let mut row: Vec<_> = (0..self.k)
                .map(|j| a.pow(j) * b.pow(self.k - 1 - j))
                .collect();
            let dst = row
                .iter()
                .position(|r| r.magnitude().is_one())
                .ok_or("kick_census_or_limit")?;
            let signed_top = dst + 1 == row.len();
            let (cx, signed, _) = af_residue(left[dst], signed_top, single);
            let (cz, _, _) = af_residue(right[dst], signed_top, single);
            if !single {
                if row[dst].is_negative() {
                    for r in &mut row {
                        *r = -&*r;
                    }
                }
                let blocks = af_departure(&row, &left, dst, cx);
                for (gamma, &copies) in &blocks {
                    let tap = angle.times(gamma)?;
                    for (j, r) in row.iter().enumerate() {
                        let end = right[j];
                        let is_s = j + 1 == row.len();
                        let pos = end - u32::from(is_s);
                        if pos > 0 {
                            out.add(&tap.times(r)?, (0..pos).map(|bit| (bit, copies)))?;
                        }
                        if is_s {
                            out.add(&tap.times(&-r)?, std::iter::once((end - 1, copies)))?;
                        }
                    }
                }
                if cx > 0 {
                    let z_blocks = if x == z {
                        blocks
                    } else {
                        af_departure(&row, &right, dst, cz)
                    };
                    for (gamma, copies) in z_blocks {
                        out.add(&angle.times(&gamma)?, (0..cx).map(|bit| (bit, copies)))?;
                    }
                }
            }
            out.child(bands, cx, cz, signed, &angle)?;
        }
        Ok(())
    }
}

fn af_departure(row: &[BigInt], widths: &[u32], dst: usize, md: u32) -> BTreeMap<BigInt, u64> {
    let mut blocks = BTreeMap::new();
    let mut borrowed = BigInt::one() << md;
    if dst + 1 == row.len() {
        borrowed = -borrowed;
    }
    for (j, value) in row.iter().enumerate() {
        if j == dst {
            continue;
        }
        let width = widths[j];
        let signed = j + 1 == row.len();
        let mut starts = BTreeMap::<u32, BigInt>::new();
        let mut carry = false;
        let mag = value.magnitude();
        for h in 0..=mag.bits() {
            if mag.bit(h) == carry {
                continue;
            }
            carry = mag.bit(h + 1);
            let negative = carry ^ value.is_negative();
            let digit = BigInt::from(if negative { -1 } else { 1 }) << h;
            let (active, mask, _, _) = af_term(width, signed, md, h as u32);
            if active > 0 {
                borrowed -= &digit;
                *blocks.entry(&digit << active).or_default() += 1;
            }
            if mask > 0 {
                let correction = signed && active == width;
                *starts.entry(width - mask).or_default() += digit << u32::from(correction);
            }
        }
        let mut coeff = BigInt::zero();
        let first = starts.keys().next().copied().unwrap_or(width);
        for bit in first..width {
            if let Some(delta) = starts.get(&bit) {
                coeff += delta;
            }
            let mut gamma = &coeff << bit;
            if signed && bit + 1 == width {
                gamma = -gamma;
            }
            *blocks.entry(gamma).or_default() += 1;
        }
    }
    *blocks.entry(borrowed).or_default() += 1;
    blocks
}

#[derive(Default)]
struct AfTapCensus {
    groups: BTreeMap<(BigInt, Nat), BTreeMap<i32, u64>>,
    total: u64,
    distinct: usize,
}

impl AfTapCensus {
    fn add(&mut self, angle: &AfAngle, shifts: impl Iterator<Item = (u32, u64)>) -> Result<()> {
        let key = (angle.num.clone(), angle.den.clone());
        let bins = self.groups.entry(key).or_default();
        for (bit, copies) in shifts {
            self.total = self
                .total
                .checked_add(copies)
                .filter(|&t| t <= MAX_SHAVE_CP)
                .ok_or("kick_census_or_limit")?;
            let shift = if angle.num.is_zero() {
                0
            } else {
                angle.shift + bit as i32
            };
            match bins.entry(shift) {
                Entry::Occupied(mut slot) => *slot.get_mut() += copies,
                Entry::Vacant(slot) => {
                    self.distinct += 1;
                    if self.distinct > 500_000 {
                        return Err("kick_census_or_limit");
                    }
                    slot.insert(copies);
                }
            }
        }
        Ok(())
    }

    fn child(
        &mut self,
        bands: &[AfBand],
        x: u32,
        z: u32,
        signed: bool,
        angle: &AfAngle,
    ) -> Result<()> {
        if x == 0 || z == 0 {
            return Ok(());
        }
        if !signed {
            self.add(angle, (x..x + z - 1).map(|i| (i, 1)))?;
            self.add(angle, (z..x + z - 1).map(|i| (i, 1)))?;
        }
        let chosen = bands.iter().find(|b| b.threshold <= u64::from(x.max(z)));
        if let Some(band) = chosen.filter(|b| b.k <= x.min(z)) {
            return band.node(self, bands, x, z, angle);
        }
        let (a, b) = (x - 1, z - 1);
        if a.min(b) > 0 {
            let low = (0..a + b - 1).map(|i| {
                let pairs = (i + 1).min(a).min(b).min(a + b - 1 - i);
                (i, u64::from(pairs))
            });
            self.add(angle, low)?;
        }
        self.add(angle, [(a + b, 1)].into_iter())?;
        let negative = angle.times(&BigInt::from(-1))?;
        self.add(&negative, (a..a + b).chain(b..a + b).map(|i| (i, 1)))?;
        Ok(())
    }

    fn strip(&mut self, bands: &[AfBand], x: u32, z: u32, mut angle: AfAngle) -> Result<()> {
        let (mut long, mut short) = (x.max(z), x.min(z));
        while short != 0 {
            for _ in 0..long / short {
                self.child(bands, short, short, false, &angle)?;
                angle.shift += short as i32;
            }
            (long, short) = (short, long % short);
        }
        Ok(())
    }

    fn materialize(self) -> Vec<(BigInt, Nat, u64)> {
        let mut out = Vec::with_capacity(self.distinct);
        for ((num, den), bins) in self.groups {
            for (shift, copies) in bins {
                let n = &num << (shift.max(0) as u32);
                let d = &den << ((-shift).max(0) as u32);
                out.push((n, d, copies));
            }
        }
        out
    }
}

/// Enumerate the EXACT AF internal-borrow tap angles `(num, den, copies)` for one call
/// of `shave` on `(x, z)` (Scratch strip or HRS single unsigned rectangle).
fn enumerate_shave_taps(
    req: &Value,
    x: u64,
    z: u64,
    scale: Option<u64>,
    modulus: &Nat,
    hrs: bool,
    expected_taps: u64,
) -> Result<Vec<(BigInt, Nat, u64)>> {
    let raw_bands = req["bands"].as_array().ok_or("kick_census_or_limit")?;
    let bands: Vec<AfBand> = raw_bands
        .iter()
        .map(AfBand::parse)
        .collect::<Result<_>>()?;
    let (ax, az) = (
        u32::try_from(x - 1).map_err(|_| "kick_census_or_limit")?,
        u32::try_from(z - 1).map_err(|_| "kick_census_or_limit")?,
    );
    let root = if let Some(sc) = scale {
        let sc32 = i32::try_from(sc).map_err(|_| "kick_census_or_limit")?;
        AfAngle::new(BigInt::from(modulus.clone()), Nat::one(), -sc32)?
    } else {
        AfAngle::new(BigInt::one(), Nat::one(), 0)?
    };
    let mut census = AfTapCensus::default();
    if hrs {
        census.child(&bands, ax, az, false, &root)?;
    } else {
        census.strip(&bands, ax, az, root)?;
    }
    if census.total != expected_taps {
        return Err("kick_census_or_limit");
    }
    Ok(census.materialize())
}

// ============================================================================
// Extended Selective Kick Overlay
// ============================================================================

#[derive(Default, Clone, Copy)]
struct KickCounts {
    identities: u64,
    exact: u64,
    kicks: u64,
    kicking_leaves: u64,
    charge: u64,
    saving: u64,
    gradient: u32,
    widest: (u64, u64),
    upper: u128,
    deviation: f64,
}

impl KickCounts {
    fn add(&mut self, other: &Self, mult: u64) {
        self.identities += other.identities * mult;
        self.exact += other.exact * mult;
        self.kicks += other.kicks * mult;
        self.kicking_leaves += other.kicking_leaves * mult;
        self.charge += other.charge * mult;
        self.saving += other.saving * mult;
        self.gradient = self.gradient.max(other.gradient);
        if other.widest.0 > self.widest.0
            || (other.widest.0 == self.widest.0 && other.widest.1 > self.widest.1)
        {
            self.widest = other.widest;
        }
        self.upper = self
            .upper
            .saturating_add(other.upper.saturating_mul(u128::from(mult)));
        self.deviation += other.deviation * mult as f64;
    }
}

fn residue_mod(num: &BigInt, den: &Nat) -> Nat {
    let mut rem = num.magnitude() % den;
    if num.sign() == Sign::Minus && !rem.is_zero() {
        rem = den - rem;
    }
    rem
}

/// Screen a single rational turn `rem / den` in `[0, 1)` against the `cap`-bit kick grid.
/// Returns `Some((is_identity, is_exact, width, charge_t, err_f64, upper_2neg96))`.
fn screen_turn(
    rem: &Nat,
    den: &Nat,
    cap: u32,
    eps: f64,
    rate: f64,
) -> Option<(bool, bool, u32, u64, f64, u128)> {
    if rem.is_zero() {
        return Some((true, true, 0, 0, 0.0, 0));
    }
    let scaled = rem << cap;
    let q = &scaled / den;
    let r = &scaled - &q * den;
    let round_up = (&r << 1usize) >= *den;
    let k = if round_up { q + 1u32 } else { q };
    let dist_num = if round_up { den - &r } else { r };
    let dist_den = den << cap;
    let k_u64 = k.to_u64().unwrap_or(0);
    let mask = (1u64 << cap) - 1;
    let k_mod = k_u64 & mask;
    let width = if k_mod == 0 {
        1u32
    } else {
        cap.saturating_sub(k_mod.trailing_zeros()).max(1)
    };
    let charge = method_rules::kick_charge(width);
    if (charge as f64) >= rate {
        return None;
    }
    if dist_num.is_zero() {
        return Some((false, true, width, charge, 0.0, 0));
    }
    let upper_big = ((&dist_num << 96usize) + &dist_den - 1u32) / &dist_den;
    let upper = upper_big.to_u128()?;
    let dist_f = upper as f64 / (1u128 << 96) as f64;
    let err = 2.0 * (PI * dist_f).sin();
    if err <= eps {
        Some((false, false, width, charge, err, upper))
    } else {
        None
    }
}

/// The binary expansion of `w / d` used to screen every site of one leaf for
/// every round factor with one multiplication.
///
/// `prefix = floor(w * 2^bits / d)`, so for a factor `r` with at most
/// `r_bits` bits, `w*r*2^bits/d` lies in `[prefix*r, prefix*r + r)`. Site `b`
/// needs `frac(2^(b+cap) * w*r/d)`: the low `s = bits - b - cap` bits of
/// `prefix*r` over `2^s`, plus less than `r / 2^s <= 2^-128`. The top 64 of
/// those bits, `f`, place the fraction in `[f, f+2) / 2^64` (mod 1).
struct Expansion {
    w: Nat,
    d: Nat,
    prefix: Nat,
    bits: u64,
}

impl Expansion {
    fn new(num: &BigInt, d: Nat, sites: u64, cap: u32, r_bits: u64) -> Self {
        let w = residue_mod(num, &d);
        let bits = r_bits + sites + u64::from(cap) + 128;
        let prefix = (&w << bits) / &d;
        Self { w, d, prefix, bits }
    }
}

/// 64 bits of `digits` (little-endian limbs) starting at bit `lo`.
fn bits64(digits: &[u64], lo: u64) -> u64 {
    let limb = (lo / 64) as usize;
    let shift = lo % 64;
    let at = |i: usize| digits.get(i).copied().unwrap_or(0);
    if shift == 0 {
        at(limb)
    } else {
        (at(limb) >> shift) | (at(limb + 1) << (64 - shift))
    }
}

/// A site whose turn lies farther than `eps/4` (with a 1e-6 relative margin)
/// from every point of the `cap`-bit grid cannot be kicked: `screen_turn`
/// prices `err = 2 sin(pi d) >= 4d > eps` for it. `far` is that distance in
/// units of `2^-(64+cap)` turns; `None` means no site can be skipped.
fn far_threshold(eps: f64, cap: u32) -> Option<u128> {
    let x = eps / 4.0 * (1.0 + 1e-6) * 2f64.powi(64 + cap as i32);
    (x.is_finite() && x < 2f64.powi(62)).then(|| x.ceil() as u128)
}

/// True when the fraction in `[f, f+2) / 2^64` (mod 1) is farther than
/// `far / 2^64` from both 0 and 1.
fn surely_far(f: u64, far: u128) -> bool {
    let f = u128::from(f);
    f > far && f + 2 + far <= 1u128 << 64
}

fn screen_leaves_kick(
    leaves: &[LeafRow],
    multipliers: &[Nat],
    mod_n: &Nat,
    cap: u32,
    eps: f64,
    rate: f64,
    already_signed: bool,
) -> Vec<KickCounts> {
    let r_bits = multipliers.iter().map(Nat::bits).max().unwrap_or(0);
    let far = far_threshold(eps, cap);
    let expansions: Vec<Expansion> = leaves
        .iter()
        .map(|(num, den, lx, lz, _)| Expansion::new(num, den * mod_n, lx + lz, cap, r_bits))
        .collect();
    par_rows(multipliers, |r| {
        let mut kc = KickCounts::default();
        for ((_, _, lx, lz, mult), ex) in leaves.iter().zip(&expansions) {
            let eff_den = &ex.d;
            let n_sites = lx + lz;
            let mut leaf_kicked = false;
            let rem0 = (&ex.w * r) % eff_den;
            let digits = if far.is_some() && !rem0.is_zero() {
                (&ex.prefix * r).to_u64_digits()
            } else {
                Vec::new()
            };
            for bit in 0..n_sites {
                if let Some(far) = far {
                    if !rem0.is_zero() {
                        let s = ex.bits - bit - u64::from(cap);
                        if surely_far(bits64(&digits, s - 64), far) {
                            continue;
                        }
                    }
                }
                let cur_rem = (&rem0 << bit) % eff_den;
                if let Some((is_id, is_ex, w, ch, err, up)) =
                    screen_turn(&cur_rem, eff_den, cap, eps, rate)
                {
                    if is_id {
                        kc.identities += *mult;
                    } else {
                        kc.kicks += *mult;
                        if is_ex {
                            kc.exact += *mult;
                        }
                        kc.charge += ch * *mult;
                        kc.gradient = kc.gradient.max(w);
                        kc.upper = kc
                            .upper
                            .saturating_add(up.saturating_mul(u128::from(*mult)));
                        kc.deviation += err * *mult as f64;
                        leaf_kicked = true;
                    }
                }
            }
            if leaf_kicked {
                kc.kicking_leaves += *mult;
                if !already_signed {
                    let save = 8 * (2 * n_sites - 2 - (*lx).max(*lz));
                    kc.saving += save * *mult;
                }
                if n_sites > kc.widest.0 || (n_sites == kc.widest.0 && *lz > kc.widest.1) {
                    kc.widest = (n_sites, *lz);
                }
            }
        }
        kc
    })
}

/// Screen every round factor independently and keep the rows in order. A
/// row depends only on its own factor, so the threads change no number; they
/// make cold pricing of the controlled steps (4095 factors) tractable.
fn par_rows<F>(multipliers: &[Nat], row: F) -> Vec<KickCounts>
where
    F: Fn(&Nat) -> KickCounts + Sync,
{
    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .clamp(1, 16);
    if threads == 1 || multipliers.len() < 2 * threads {
        return multipliers.iter().map(&row).collect();
    }
    let chunk = multipliers.len().div_ceil(threads);
    std::thread::scope(|scope| {
        let handles: Vec<_> = multipliers
            .chunks(chunk)
            .map(|part| {
                let row = &row;
                scope.spawn(move || part.iter().map(row).collect::<Vec<_>>())
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap_or_default())
            .collect()
    })
}

/// Screen exact AF shave taps (uncontrolled CP = 3 half-angle rotations,
/// controlled CCP = 2 half-angle + 3 quarter-angle rotations with 2 Toffolis retained).
/// Every kicked single-qubit rotation pays its own `method_rules::kick_charge(w)`.
fn screen_shave_taps_kick(
    taps: &[(BigInt, Nat, u64)],
    multipliers: &[Nat],
    mod_n: &Nat,
    controlled: bool,
    cap: u32,
    eps: f64,
    rate: f64,
) -> Vec<KickCounts> {
    par_rows(multipliers, |r| {
        let mut kc = KickCounts::default();
        for (num, den, copies) in taps {
            let eff_num = num * BigInt::from(r.clone());
            let eff_den = den * mod_n;
            if !controlled {
                // CP(theta) = 3 half-angle single-qubit rotations at ±theta/2 (matches classify.rs:240-285)
                let d_half = &eff_den << 1usize;
                let rem_half = residue_mod(&eff_num, &d_half);
                if let Some((is_id, is_ex, w, ch, err, up)) =
                    screen_turn(&rem_half, &d_half, cap, eps, rate)
                {
                    let sites = 3 * *copies;
                    if is_id {
                        kc.identities += sites;
                    } else {
                        kc.kicks += sites;
                        if is_ex {
                            kc.exact += sites;
                        }
                        kc.charge += ch * sites;
                        kc.gradient = kc.gradient.max(w);
                        kc.upper = kc
                            .upper
                            .saturating_add(up.saturating_mul(u128::from(sites)));
                        kc.deviation += err * sites as f64;
                        kc.kicking_leaves += *copies;
                        if 2 > kc.widest.0 {
                            kc.widest = (2, 1);
                        }
                    }
                }
            } else {
                // CCP(theta) = 2 Ccx (retained in base_T) + 2 half-angle (±theta/2) + 3 quarter-angle (±theta/4)
                let mut tap_kicked = false;
                // One division: X mod 2D follows from X mod 4D.
                let d_quarter = &eff_den << 2usize;
                let rem_quarter = residue_mod(&eff_num, &d_quarter);
                let d_half = &eff_den << 1usize;
                let rem_half = if rem_quarter >= d_half {
                    &rem_quarter - &d_half
                } else {
                    rem_quarter.clone()
                };
                for (d_sub, rem_sub, mult_r) in [(d_half, rem_half, 2u64), (d_quarter, rem_quarter, 3u64)] {
                    if let Some((is_id, is_ex, w, ch, err, up)) =
                        screen_turn(&rem_sub, &d_sub, cap, eps, rate)
                    {
                        let sites = mult_r * *copies;
                        if is_id {
                            kc.identities += sites;
                        } else {
                            kc.kicks += sites;
                            if is_ex {
                                kc.exact += sites;
                            }
                            kc.charge += ch * sites;
                            kc.gradient = kc.gradient.max(w);
                            kc.upper = kc
                                .upper
                                .saturating_add(up.saturating_mul(u128::from(sites)));
                            kc.deviation += err * sites as f64;
                            tap_kicked = true;
                        }
                    }
                }
                if tap_kicked {
                    kc.kicking_leaves += *copies;
                    if 2 > kc.widest.0 {
                        kc.widest = (2, 1);
                    }
                }
            }
        }
        kc
    })
}

fn site_geometry_from_ledger(
    ledger: &Value,
    role: &str,
    part: &Value,
    hrs: bool,
    n_bits: u64,
) -> Result<(u64, u64, bool, u64, Option<u64>, Vec<u64>, u64, u64)> {
    let r = &part["reference"];
    let work_win = &ledger["disjoint_half_open"]["work"];
    let w = integer(&work_win[1])? - integer(&work_win[0])?;
    let x = integer(&r["xw"])?;
    let z = integer(&r["zw"])?;
    let controlled = r["controlled"].as_bool().ok_or("kick_census_or_limit")?;
    let calls = integer(&part["count"])?;
    let scale = match role {
        "step1" | "step5" => None,
        "step2" => Some(n_bits + w + 1),
        "step4" => Some(if hrs { n_bits + w + 1 } else { n_bits + w + 3 }),
        _ => return Err("transform_site"),
    };
    let (sx, sz, shifts) = if r["kernel"] == "grow" && r.get("expansion").is_some() {
        let sub = &r["expansion"][0];
        let sx = integer(&sub["xw"])?;
        let sz = integer(&sub["zw"])?;
        let copies = integer(&sub["count"])?;
        let narrow = x.min(z);
        let shifts = (0..copies).map(|i| i * (narrow - 1)).collect();
        (sx, sz, shifts)
    } else if r["kernel"] == "grow" {
        let slot_name = match role {
            "step1" => "load",
            "step5" => "unload",
            "step2" => "subtract",
            "step4" => "site4Low",
            _ => "",
        };
        if let Some(site_ev) = ledger["evidence"]["sites"]
            .as_array()
            .and_then(|arr| arr.iter().find(|s| s["slot"] == slot_name))
        {
            let cand = &site_ev["balanced_candidate"];
            if cand["split_taken"] == true {
                let side = integer(&cand["side"])?;
                let copies = integer(&cand["copies"])?;
                let narrow = x.min(z);
                let shifts = (0..copies).map(|i| i * (narrow - 1)).collect();
                (side, side, shifts)
            } else {
                (x, z, vec![0])
            }
        } else {
            (x, z, vec![0])
        }
    } else {
        (x, z, vec![0])
    };
    Ok((x, z, controlled, calls, scale, shifts, sx, sz))
}

fn build_step_leaves(
    req: &Value,
    sx: u64,
    sz: u64,
    shifts: &[u64],
    scale: Option<u64>,
    modulus: &Nat,
) -> Result<(Vec<LeafRow>, bool, bool)> {
    let already_signed = req.get("leaf_method").and_then(Value::as_str) == Some("signed");
    if req == "leaf" || signed_terminal(req) {
        let (n, d) = if let Some(sc) = scale {
            Weight {
                num: BigInt::from(modulus.clone()),
                den: Nat::one(),
            }
            .turn(sc)
        } else {
            (BigInt::one(), Nat::one())
        };
        return Ok((vec![(n, d, sx, sz, 1)], already_signed, false));
    }
    let clean = strip_leaf_overlay(req);
    if is_ptp(&clean) {
        let leaves = enumerate_ptp_leaves(req, sx.max(sz), scale, modulus)?;
        return Ok((leaves, true, true));
    }
    if clean["overflow"] == "shave" {
        return Ok((Vec::new(), true, true));
    }
    let leaves = enumerate_grow_leaves(req, sx, sz, shifts, scale, modulus)?;
    Ok((leaves, already_signed, false))
}

/// Apply `selective_kick` to ANY module form (`grow`/`signed`/`sliced`/`scratch_neg`/`shave`/`leaf`/`PTP`)
/// on either Scratch or HRS ledgers.
pub fn apply_kick_ext(
    roles: &Value,
    baseline: &Value,
    selection: &Value,
    original_rotations: u64,
    modulus: &Nat,
    base_opt: Option<&Nat>,
    bases_opt: Option<&GeneratorSchedule>,
    hrs: bool,
) -> Result<Value> {
    let choices = selection
        .as_object()
        .filter(|m| !m.is_empty())
        .ok_or("empty_transform")?;
    let mut parts = baseline["parts"]
        .as_array()
        .ok_or("assembly_parts")?
        .clone();
    if original_rotations == 0 || original_rotations > (1u64 << 53) / 400 {
        return Err("kick_census_or_limit");
    }
    let eps = 0.005 / original_rotations as f64;
    let rate = (3.075 * (1.0 / eps).log2() + 0.86).max(1.0);
    let n_bits = modulus.bits();

    let mut steps_ev = json!({});
    let mut sum = KickCounts::default();
    let mut windows = Vec::new();

    for (step_num, role) in [(1u8, "step1"), (5, "step5"), (2, "step2"), (4, "step4")] {
        let Some(choice) = choices.get(role) else {
            continue;
        };
        let cap =
            u32::try_from(integer(&choice["max_gradient_bits"])?).map_err(|_| "kick_width")?;
        if !(4..=32).contains(&cap) {
            return Err("kick_width");
        }
        let idx = parts
            .iter()
            .position(|p| p["role"] == role)
            .ok_or("missing_target")?;
        let part = &mut parts[idx];
        let req = &roles[role];
        let (x, z, controlled, calls, scale, shifts, sx, sz) =
            site_geometry_from_ledger(baseline, role, part, hrs, n_bits)?;
        let unit_base = small(&nat(&part["per_call"]["base_T"])?)?;
        let unit_sites = small(&nat(&part["per_call"]["rotations"])?)?;
        let total_base = small(&nat(&part["base_T"])?)?;
        let total_sites = small(&nat(&part["rotations"])?)?;

        let mults = if controlled {
            if let Some(sched) = bases_opt {
                kick_multipliers_schedule(sched, step_num).map_err(|_| "kick_census_or_limit")?
            } else {
                let a = base_opt.ok_or("transform_base_required")?;
                kick_multipliers(a, modulus, step_num, calls as usize)
                    .map_err(|_| "kick_census_or_limit")?
            }
        } else {
            vec![Nat::one()]
        };
        let mod_n = if controlled {
            modulus.clone()
        } else {
            Nat::one()
        };

        // The census of this step: the sites of one call, screened at every
        // round multiplier (one for an uncontrolled product), at the step's
        // widest register. Each distinct tap or leaf is one operation to
        // enumerate and one more at every round, paid before screening.
        let rounds = mults.len() as u64;
        let mut budget = census_budget::Budget::new(
            census_budget::census_cap(unit_sites, rounds, x.max(z)).unwrap_or(u128::MAX),
        );
        let mut pay = |units: usize| -> Result<()> {
            budget
                .charge_product(units as u64, rounds + 1)
                .map_err(|()| "census_budget_exceeded")
        };
        let is_shave = req["overflow"] == "shave";
        let rows = if is_shave {
            let rot_per_tap = if controlled { 5u64 } else { 3u64 };
            let expected_taps = unit_sites / rot_per_tap;
            let taps = enumerate_shave_taps(req, x, z, scale, modulus, hrs, expected_taps)?;
            pay(taps.len())?;
            screen_shave_taps_kick(&taps, &mults, &mod_n, controlled, cap, eps, rate)
        } else {
            let (leaves, already_signed, _) =
                build_step_leaves(req, sx, sz, &shifts, scale, modulus)?;
            pay(leaves.len())?;
            screen_leaves_kick(&leaves, &mults, &mod_n, cap, eps, rate, already_signed)
        };

        let repeat = if controlled { 1 } else { calls };
        let mut step_sum = KickCounts::default();
        let mut round_costs = Vec::with_capacity(rows.len());
        for row in &rows {
            let save = take(row.saving, unit_base)?;
            let adj_base = unit_base
                .checked_sub(save)
                .and_then(|v| v.checked_add(row.charge))
                .ok_or("kick_census_or_limit")?;
            let removed_r = take(row.identities + row.kicks, unit_sites)?;
            let adj_rot = unit_sites - removed_r;
            round_costs.push((adj_base, adj_rot));
            step_sum.add(row, repeat);
        }
        let tot_save = take(step_sum.saving, total_base)?;
        let new_base = total_base
            .checked_sub(tot_save)
            .and_then(|v| v.checked_add(step_sum.charge))
            .ok_or("kick_census_or_limit")?;
        let tot_removed = take(step_sum.identities + step_sum.kicks, total_sites)?;
        let new_rot = total_sites - tot_removed;

        part["base_T"] = json!(new_base.to_string());
        part["rotations"] = json!(new_rot.to_string());
        if round_costs.iter().all(|c| *c == round_costs[0]) {
            part["per_call"] = json!({
                "base_T": round_costs[0].0.to_string(),
                "rotations": round_costs[0].1.to_string()
            });
        } else {
            part["count"] = json!(1);
            part["per_call"] = json!({
                "base_T": new_base.to_string(),
                "rotations": new_rot.to_string()
            });
            part["reference"]["calls_per_batch"] = json!(calls);
        }
        steps_ev[role] = json!({
            "calls": calls,
            "controlled": controlled,
            "bitsPerCall": unit_sites,
            "maxGradientBits": cap,
            "identityTurns": step_sum.identities,
            "exactShortTurns": step_sum.exact,
            "kicks": step_sum.kicks,
            "keptRotations": new_rot,
            "kickingLeaves": step_sum.kicking_leaves,
            "widestKickBits": step_sum.gradient,
            "kickT": step_sum.charge,
            "shellDeltaT": -(tot_save as i64),
            "deviation": step_sum.deviation,
            "hrs": hrs
        });
        sum.add(&step_sum, 1);
        windows.push((idx, role, controlled, step_sum));
    }

    let g = u64::from(sum.gradient);
    let original_live = integer(&baseline["live_extra"])?;
    let mut live = original_live;
    let disjoint = integer(&baseline["disjoint_extra"])?;
    let mut serial = 0u64;
    for (i, role, controlled, terms) in windows {
        let floor = integer(&parts[i]["phase_extra"])?;
        let extra = if terms.kicks == 0 {
            0
        } else {
            let (bits, right) = terms.widest;
            let shift = if controlled {
                bits + g.saturating_sub(1)
            } else {
                g.saturating_sub(2)
            };
            bits + (2 * right + 1).max(shift)
        };
        let peak = floor.checked_add(extra).ok_or("transform_workspace")?;
        steps_ev[role]["phase_floor"] = json!(floor);
        steps_ev[role]["workspace"] = json!(extra);
        parts[i]["phase_extra"] = json!(peak);
        live = live.max(peak);
        serial = serial.max(extra);
    }
    let extra_q = serial + g;
    let total_live_extra = live.checked_add(g).ok_or("transform_workspace")?;
    let prep = g.saturating_sub(3);
    let prep_t = u64::from(g >= 3);
    if prep_t != 0 {
        parts.push(json!({
            "role": "preparation",
            "count": 1,
            "base_T": "1",
            "rotations": prep.to_string(),
            "per_call": {"base_T": "1", "rotations": prep.to_string()},
            "phase_extra": 0,
            "reference": {"kernel": "fresh_gradient", "gradient_bits": g}
        }));
    }
    let removed = take(sum.identities + sum.kicks, original_rotations)?;
    let kept = original_rotations - removed;
    let ppb = sum
        .upper
        .checked_mul(710_000_000_000)
        .ok_or("deviation_overflow")?
        .div_ceil(113u128 << 96);
    Ok(json!({
        "parts": parts,
        "extra_q": extra_q,
        "total_live_extra": total_live_extra,
        "evidence": {
            "rule": "extended selective phase kicks (exact Lagrange PTP, exact AF shave taps, HRS & grow)",
            "instance": {"modulus": modulus.to_string(), "base": base_opt.map(ToString::to_string)},
            "steps": steps_ev,
            "original_rotations": original_rotations,
            "residual_rotations": kept,
            "priced_rotations": kept + prep,
            "eligibility_method": "ross_selinger",
            "eligibility_rate": rate,
            "eligibility_epsilon": eps,
            "gradient_bits": g,
            "preparation_rotations": prep,
            "preparation_base_T": prep_t,
            "serial_extra": serial,
            "disjoint_floor": disjoint,
            "kicks": sum.kicks,
            "identities": sum.identities,
            "kick_T": sum.charge,
            "shell_credit_T": sum.saving,
            "deviation": sum.deviation,
            "deviation_ppb_ceil": ppb as u64,
            "distance_upper_units_2neg96": sum.upper.to_string()
        }
    }))
}

// ============================================================================
// Extended Catalytic Step Overlay
// ============================================================================

fn catalytic_factors_single(
    step: &str,
    a: &Nat,
    n: &Nat,
    calls: u64,
) -> Result<Vec<(BigInt, Nat)>> {
    let inv = a.modinv(n).ok_or("transform_base")?;
    let mut c = if step == "step1" { a.clone() } else { inv };
    let mut out = Vec::with_capacity(calls as usize);
    for _ in 0..calls {
        let r = if step == "step1" {
            &c - 1u32
        } else {
            (n + 1u32 - &c) % n
        };
        out.push((BigInt::from(r), n.clone()));
        c = (&c * &c) % n;
    }
    Ok(out)
}

/// Exact ceiling worst-case catalytic grid (`W in 33..=256`, BigUint overflow-free) with full
/// per-rotation AND + control AND charges (never undercharging multi-rotation CP/CCP taps or rounding downward!).
fn catalytic_worst_case_grid(
    rotations_removed: u64,
    allowance: &str,
    controlled: bool,
    already_unfolded_single_qubit: bool,
) -> Result<(u64, u64, Nat, Nat, u64)> {
    let reserved = native_catalytic::reserve(allowance).map_err(|_| "catalytic_allowance")?;
    let pi_twice = (Nat::from(628_318_530_717_958_647_692_528_676_656u128)
        * 7u32
        * Nat::from(10u32).pow(31))
        << 4398usize;
    let ctrl_and = u64::from(controlled && !already_unfolded_single_qubit);
    for w in 33..=256u64 {
        let shift = w as usize + 1;
        let mask = (Nat::one() << shift) - 1u32;
        let prod = &pi_twice * rotations_removed;
        // Exact ceiling division by 2^(W + 1) — never rounds downward!
        let bound = (&prod + &mask) >> shift;
        if bound <= reserved {
            let per_rot_ands = (w - 2) + ctrl_and;
            let ands = rotations_removed
                .checked_mul(per_rot_ands)
                .ok_or("catalyst_census_or_limit")?;
            let leaf_q = if controlled { 2 + w } else { 1 + w };
            return Ok((w, ands, bound, reserved, leaf_q));
        }
    }
    Err("catalyst_reservation")
}

/// Apply `catalytic` step overlay to ANY module form (`grow`/`signed`/`sliced`/`scratch_neg`/`shave`/`leaf`/`PTP`)
/// on either Scratch or HRS ledgers.
pub fn apply_catalytic_ext(
    roles: &Value,
    baseline: &Value,
    selection: &Value,
    modulus: &Nat,
    base_opt: Option<&Nat>,
    bases_opt: Option<&GeneratorSchedule>,
    hrs: bool,
) -> Result<Value> {
    let selectors = selection
        .as_object()
        .filter(|m| !m.is_empty())
        .ok_or("empty_transform")?;
    let mut parts = baseline["parts"]
        .as_array()
        .ok_or("assembly_parts")?
        .clone();
    let n_bits = modulus.bits();
    let disjoint = integer(&baseline["disjoint_extra"])?;
    let mut live = integer(&baseline["live_extra"])?;
    let mut max_w = 0u64;
    let mut reserved_sum = Nat::zero();
    let mut bound_sum = Nat::zero();
    let mut steps_ev = json!({});

    for (role, choice) in selectors {
        let allowance = choice["max_error"]
            .as_str()
            .ok_or("catalytic_allowance")?;
        let cutoff = choice.get("max_leaf_bits").map(integer).transpose()?;
        let idx = parts
            .iter()
            .position(|p| p["role"] == role.as_str())
            .ok_or("missing_target")?;
        let part = &mut parts[idx];
        let req = &roles[role];
        let (_x, _z, controlled, calls, scale, shifts, sx, sz) =
            site_geometry_from_ledger(baseline, role, part, hrs, n_bits)?;
        let old_base = nat(&part["base_T"])?;
        let old_rot = nat(&part["rotations"])?;
        let old_rot_u64 = small(&old_rot)?;

        let is_shave = req["overflow"] == "shave";
        let (w_bits, ands, shell_credit, removed, leaf_q, bound_u, res_u, grid_ev) = if is_shave {
            // Shave CP/CCP already paid CX/CCX in base_T and unfolded into 3*cp or 5*ccp single-qubit rotations.
            // Every rotation pays (W - 2) ANDs (zero undercharge) with exact ceiling rounding!
            let (w, ands, bound, res, lq) =
                catalytic_worst_case_grid(old_rot_u64, allowance, controlled, true)?;
            let ev = json!({
                "kind": "catalytic_step_shave",
                "W": w,
                "ands": ands,
                "controlled": controlled,
                "allowance": allowance,
                "shell_delta": 0,
                "rotations_removed": old_rot_u64,
                "leaf_qubits": lq,
                "bound_units": bound.to_string(),
                "reserved_units": res.to_string()
            });
            (w, ands, 0u64, old_rot_u64, lq, bound, res, ev)
        } else {
            let (leaves, already_signed, no_grow_shell) =
                build_step_leaves(req, sx, sz, &shifts, scale, modulus)?;
            let grid_res = if controlled {
                let factors = if let Some(sched) = bases_opt {
                    native_catalyst12::rounds::factors_schedule(role, sched)
                        .map_err(|_| "catalyst_census_or_limit")?
                } else {
                    let a = base_opt.ok_or("transform_base_required")?;
                    catalytic_factors_single(role, a, modulus, calls)?
                };
                native_catalytic::controlled(&leaves, &factors, allowance, cutoff)
            } else {
                native_catalytic::choose(&leaves, calls, allowance, cutoff)
            };
            match grid_res {
                Ok(grid) => {
                    let w = integer(&grid["W"])?;
                    let ands = integer(&grid["ands"])?;
                    let raw_save = grid["shell_delta"]
                        .as_i64()
                        .unwrap_or(0)
                        .unsigned_abs();
                    let eff_save = if already_signed || no_grow_shell {
                        0
                    } else {
                        raw_save
                    };
                    let rem = take(integer(&grid["rotations_removed"])?, old_rot_u64)?;
                    let lq = integer(&grid["leaf_qubits"])?;
                    let bnd = big_dec(&grid["bound_units"])?;
                    let rsv = big_dec(&grid["reserved_units"])?;
                    (w, ands, eff_save, rem, lq, bnd, rsv, grid)
                }
                Err(_) if cutoff.is_none() => {
                    let (w, ands, bnd, rsv, lq) =
                        catalytic_worst_case_grid(old_rot_u64, allowance, controlled, false)?;
                    let ev = json!({
                        "kind": "catalytic_step_bound",
                        "W": w,
                        "ands": ands,
                        "controlled": controlled,
                        "allowance": allowance,
                        "shell_delta": 0,
                        "rotations_removed": old_rot_u64,
                        "leaf_qubits": lq,
                        "bound_units": bnd.to_string(),
                        "reserved_units": rsv.to_string()
                    });
                    (w, ands, 0, old_rot_u64, lq, bnd, rsv, ev)
                }
                Err(_) => return Err("catalyst_census_or_limit"),
            }
        };

        let eff_save_nat = take_nat(Nat::from(shell_credit), &old_base)?;
        let new_base = (&old_base - &eff_save_nat) + Nat::from(ands) * 4u32;
        let new_rot = &old_rot - Nat::from(removed);
        let ws = integer(&part["phase_extra"])?
            .checked_add(leaf_q)
            .ok_or("transform_workspace")?;

        part["base_T"] = json!(new_base.to_string());
        part["rotations"] = json!(new_rot.to_string());
        if (&new_base % calls).is_zero() && (&new_rot % calls).is_zero() {
            part["per_call"] = json!({
                "base_T": (&new_base / calls).to_string(),
                "rotations": (&new_rot / calls).to_string()
            });
        } else {
            part["count"] = json!(1);
            part["per_call"] = json!({
                "base_T": new_base.to_string(),
                "rotations": new_rot.to_string()
            });
            part["reference"]["calls_per_batch"] = json!(calls);
        }
        part["phase_extra"] = json!(ws);
        part["reference"]["overlay"] = json!("catalytic");

        max_w = max_w.max(w_bits);
        live = live.max(ws);
        reserved_sum += res_u;
        bound_sum += bound_u;
        steps_ev[role] = grid_ev;
    }

    // A max_leaf_bits cutoff can leave no step on the catalytic route: then
    // there is no gradient to prepare (and none is held). A w-bit gradient
    // needs w-3 rotations (its low bits are Clifford+T) and one T.
    if max_w > 0 {
        let prep = json!({"base_T": "1", "rotations": max_w.saturating_sub(3).to_string()});
        parts.push(json!({
            "role": "catalyst",
            "count": 1,
            "phase_extra": 0,
            "base_T": prep["base_T"],
            "rotations": prep["rotations"],
            "per_call": prep,
            "reference": {"kernel": "shared_gradient_preparation", "W": max_w}
        }));
    }
    let total_live = live.checked_add(max_w).ok_or("transform_workspace")?;
    let extra = live
        .saturating_sub(disjoint)
        .checked_add(max_w)
        .ok_or("transform_workspace")?;
    let denominator = (Nat::from(10u32).pow(60) * 7u32) << 4398usize;
    Ok(json!({
        "parts": parts,
        "extra_q": extra,
        "total_live_extra": total_live,
        "evidence": {
            "model": "extended phase-step-cma-v1 (exact ceiling bounds & control ANDs)",
            "conditional": true,
            "choices": selection,
            "steps": steps_ev,
            "W": max_w,
            "preparations": 1,
            "denominator": denominator.to_string(),
            "bound_units": bound_sum.to_string(),
            "reserved_units": reserved_sum.to_string()
        }
    }))
}

// ============================================================================
// Primitive (B2 / B3) & Leaf (uniform / CMA+rest / signed / rotations) Overlays
// ============================================================================

fn b2_width(sites: &Nat, max_ppb: u64) -> Result<(u64, u64)> {
    let pi_n = pi_up_num();
    let pi_d = pi_up_den();
    for b in 4..=256u64 {
        let den = &pi_d << (b as usize);
        let num = &pi_n * sites * BILLION;
        let ppb_big = (num + &den - 1u32) / &den;
        if let Some(ppb) = ppb_big.to_u64() {
            if ppb <= max_ppb {
                return Ok((b, ppb));
            }
        }
    }
    Err("error_limit")
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct CmaPlan {
    ands: u64,
    width: u64,
    guards: Vec<u64>,
    units: Nat,
}

fn cma_pareto(mut plans: Vec<CmaPlan>) -> Vec<CmaPlan> {
    plans.sort_unstable_by(|a, b| a.units.cmp(&b.units).then_with(|| a.cmp(b)));
    let mut front: Vec<CmaPlan> = Vec::new();
    for p in plans {
        if front.last().is_none_or(|old| p < *old) {
            front.push(p);
        }
    }
    front
}

/// One census row of the catalytic leaf: the operand widths of a leaf shape
/// (two on a PhaseProduct leaf, three on a PhaseTripleProduct leaf) and how
/// many of them the design calls. The full board carries pair leaves only, so
/// its call site builds `pair` shapes; the three-operand bound is scaffolding
/// pinned by the unit test `cma_shape_triple_bound`.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub struct CmaShape {
    pub widths: [u32; 3],
    pub operands: u8,
    pub count: u64,
}

impl CmaShape {
    pub fn pair(lx: u64, lz: u64, count: u64) -> Result<Self> {
        Ok(Self {
            widths: [small32(lx)?, small32(lz)?, 0],
            operands: 2,
            count,
        })
    }

    /// The product's bit width: every operand's bits.
    fn bits(&self) -> u64 {
        self.widths[..self.operands as usize]
            .iter()
            .map(|&w| u64::from(w))
            .sum()
    }

    /// The exact shift bound on the product: each operand spends one bit on
    /// its sign, so |P| <= 2^(bits - operands); `drop = operands - 2`.
    fn drop(&self) -> u64 {
        u64::from(self.operands) - 2
    }
}

fn small32(v: u64) -> Result<u32> {
    u32::try_from(v).map_err(|_| "leaf_selector")
}

fn optimize_cma_shapes(
    shapes: &[CmaShape],
    per_shape: bool,
    claim_str: &str,
) -> Result<(CmaPlan, u64, Vec<u64>)> {
    let mut by_n: BTreeMap<u64, u64> = BTreeMap::new();
    let mut drop_by_n: BTreeMap<u64, u64> = BTreeMap::new();
    for shape in shapes {
        *by_n.entry(shape.bits()).or_insert(0) += shape.count;
        let drop = drop_by_n.entry(shape.bits()).or_insert(shape.drop());
        if *drop != shape.drop() {
            // One n, two operand counts: the bound would not be exact.
            return Err("leaf_selector");
        }
    }
    let max_n = *by_n.keys().next_back().ok_or("no_catalytic_shape")?;
    let drop_of = |n: u64| -> u64 { drop_by_n.get(&n).copied().unwrap_or(0) };
    let shift = max_n + 66;
    let pi_n = pi_up_num();
    let pi_d = pi_up_den();
    let claim_scaled = native_catalytic::reserve(claim_str).map_err(|_| "leaf_selector")?;
    let claim_den = (Nat::from(10u32).pow(60) * 7u32) << 4398usize;

    let mut groups: Vec<(u64, u64, Nat)> = Vec::new();
    let mut group_ns: Vec<u64> = Vec::new();
    if per_shape {
        for (&n, &count) in &by_n {
            let w_shift = shift + n - 2 - drop_of(n);
            groups.push((n, count, Nat::from(count) << (w_shift as usize)));
            group_ns.push(n);
        }
    } else {
        let mut weighted = Nat::zero();
        let mut total_cnt = 0u64;
        for (&n, &count) in &by_n {
            weighted += Nat::from(count) << ((shift + n - 2 - drop_of(n)) as usize);
            total_cnt = total_cnt
                .checked_add(count)
                .ok_or("catalyst_census_or_limit")?;
        }
        groups.push((max_n, total_cnt, weighted));
        group_ns.push(max_n);
    }

    let total_group_cnt: u64 = groups
        .iter()
        .fold(0u64, |acc, &(_, cnt, _)| acc.saturating_add(cnt));
    let mut best: Option<CmaPlan> = None;
    let mut effort = 0usize;
    for width in 4..=256u64 {
        if best
            .as_ref()
            .is_some_and(|old| total_group_cnt.saturating_mul(tariffs::cma_rows(width, 0)) >= old.ands)
        {
            break;
        }
        let cap = ((&claim_scaled << ((shift + width) as usize)) * &pi_d)
            / (&claim_den * &pi_n * 2u32);
        let mut front = vec![CmaPlan {
            ands: 0,
            width,
            guards: Vec::new(),
            units: Nat::zero(),
        }];
        for &(n, count, ref weighted) in &groups {
            let mut next = Vec::new();
            let drop = drop_of(n);
            let lo_g = n.saturating_sub(2 + drop + width);
            let mut min_u: Option<Nat> = None;
            let mut dominated_streak = 0u32;
            for g in lo_g..=n + 63 - drop {
                let units = (weighted >> (g as usize))
                    + (Nat::from(g.div_ceil(2).saturating_mul(count)) << (shift as usize));
                if let Some(ref best_u) = min_u {
                    if units >= *best_u {
                        dominated_streak += 1;
                        if dominated_streak >= 2 {
                            break;
                        }
                        continue;
                    }
                }
                dominated_streak = 0;
                min_u = Some(units.clone());
                if units > cap {
                    continue;
                }
                let Some(ands) = tariffs::cma_rows(width, g).checked_mul(count) else {
                    continue;
                };
                effort += front.len();
                if effort > 20_000_000 || next.len() + front.len() > 200_000 {
                    return Err("catalyst_census_or_limit");
                }
                for prev in &front {
                    let total = &prev.units + &units;
                    if total > cap {
                        continue;
                    }
                    let mut guards = prev.guards.clone();
                    guards.push(g);
                    next.push(CmaPlan {
                        ands: prev.ands.saturating_add(ands),
                        width,
                        guards,
                        units: total,
                    });
                }
            }
            front = cma_pareto(next);
            if front.is_empty() {
                break;
            }
        }
        if let Some(plan) = front.pop() {
            if best.as_ref().is_none_or(|old| plan < *old) {
                best = Some(plan);
            }
        }
    }
    let plan = best.ok_or("catalyst_reservation")?;
    Ok((plan, shift, group_ns))
}

fn collect_truncated_twiddles(
    width: u64,
    t: u64,
    mut visit: impl FnMut(u64, u64, u64) -> Result<()>,
) -> Result<()> {
    let mut nodes = BTreeMap::from([(width, 1u64)]);
    while let Some((n, copies)) = nodes.pop_last() {
        if n < 2 {
            continue;
        }
        let l = n / 2;
        let r = n - l;
        *nodes.entry(l).or_default() += copies;
        *nodes.entry(r).or_default() += copies;
        visit(l.min(t) + 1, r.min(t) + 1, copies)?;
    }
    Ok(())
}

fn collect_rect_shapes(
    req: &Value,
    x: u64,
    z: u64,
    mult: u64,
    controlled: bool,
    out: &mut BTreeMap<(u64, u64, bool), u64>,
) -> Result<()> {
    let add_s = |map: &mut BTreeMap<(u64, u64, bool), u64>, lx: u64, lz: u64, c: u64| {
        *map.entry((lx, lz, controlled)).or_insert(0) += c;
    };
    if req == "leaf" || signed_terminal(req) {
        add_s(out, x, z, mult);
        return Ok(());
    }
    let clean = strip_leaf_overlay(req);
    if is_ptp(&clean) {
        let ev = eval_ptp(&clean, x.max(z), controlled)?;
        let lw = ev.leaf_width;
        let lx = (2 * lw).saturating_sub(1).max(1);
        let lz = lw.saturating_sub(1).max(1);
        add_s(out, lx, lz, ev.leaves * mult);
        return Ok(());
    }
    let census = GrowCensus::new(req)?;
    for ((lx, lz), c) in census.leaf_shapes(x, z)? {
        add_s(out, lx, lz, c * mult);
    }
    Ok(())
}

/// Collect leaf shapes keyed by `(lx, lz, controlled)` for ANY part, including controlled `shave`
/// (5 rot/tap -> `(3, 2, true)`) and folded HRS `scratch` sub-sites from `ledger["evidence"]["sites"]`,
/// preserving per-sub-site `controlled: bool` so `Hwp` cannot bypass `measure_under_control` or skip
/// controlled `4 * hwp_rot_call` charges on folded HRS sub-sites!
pub(super) fn collect_part_leaf_shapes(
    req: &Value,
    part: &Value,
    hrs_sites: Option<&[Value]>,
) -> Result<BTreeMap<(u64, u64, bool), u64>> {
    let r = &part["reference"];
    let mut shapes = BTreeMap::new();
    let clean = strip_leaf_overlay(req);

    // Shave: every phase tap of the ancilla-free walk is one CP (3 rotations, no Toffoli),
    // keyed (2, 1, false), or one CCP (5 rotations, 2 Toffolis), keyed (3, 2, true). The
    // walk's own counters give the exact tap census; a signed-shell leaf of a signed shave
    // module is not a tap and is never re-priced as one.
    if clean["overflow"] == "shave" {
        let counters = &r["counters"];
        let (cp, ccp) = if counters.is_object() {
            (integer(&counters["CP"])?, integer(&counters["CCP"])?)
        } else {
            let rot = small(&nat(&part["per_call"]["rotations"])?)?;
            if r["controlled"] == true {
                (0, rot / 5)
            } else {
                (rot / 3, 0)
            }
        };
        if cp > 0 {
            shapes.insert((2, 1, false), cp);
        }
        if ccp > 0 {
            shapes.insert((3, 2, true), ccp);
        }
        return Ok(shapes);
    }

    // HRS folded `scratch` part: enumerate all active sub-sites from `evidence.sites` preserving per-sub-site `ctrl`
    if part["role"] == "scratch" && r.get("xw").is_none() {
        let Some(sites) = hrs_sites else {
            return Ok(shapes);
        };
        for s in sites.iter().filter(|s| s["role"] == "scratch") {
            let s_rot = nat(&s["per_call"]["rotations"])?;
            if s_rot.is_zero() {
                continue;
            }
            // Skip sub-sites replaced by non-arithmetic direct/classic cuts or non-arithmetic Fourier drivers
            if let Some(cut_name) = s.get("cut").and_then(Value::as_str) {
                if cut_name != "truncated" {
                    continue;
                }
            }
            if s.get("fourier").is_some() {
                continue;
            }
            let sx = s["xw"].as_u64().unwrap_or(0);
            let sz = s["zw"].as_u64().unwrap_or(0);
            let per_r = s["per_round"].as_u64().unwrap_or(1);
            let ctrl = s["controlled"] == true;
            if sz > 0 {
                collect_rect_shapes(req, sx, sz, per_r, ctrl, &mut shapes)?;
            } else if s.get("cut").and_then(Value::as_str) == Some("truncated") {
                let t = s["t"].as_u64().unwrap_or(sx);
                collect_truncated_twiddles(sx, t, |a, b, copies| {
                    collect_rect_shapes(req, a, b, copies * per_r, ctrl, &mut shapes)
                })?;
            } else {
                twiddles(sx, |a, b, copies| {
                    collect_rect_shapes(req, a, b, copies * per_r, ctrl, &mut shapes)
                })?;
            }
        }
        return Ok(shapes);
    }

    let x = r["xw"].as_u64().unwrap_or(0);
    let z = r["zw"].as_u64().unwrap_or(0);
    if x == 0 {
        return Ok(shapes);
    }
    let ctrl = r["controlled"] == true;
    if z == 0 {
        twiddles(x, |a, b, copies| {
            collect_rect_shapes(req, a, b, copies, ctrl, &mut shapes)
        })?;
    } else if let Some(exp) = r.get("expansion").and_then(Value::as_array) {
        for sub in exp {
            let sx = integer(&sub["xw"])?;
            let sz = integer(&sub["zw"])?;
            let copies = integer(&sub["count"])?;
            collect_rect_shapes(req, sx, sz, copies, ctrl, &mut shapes)?;
        }
    } else {
        collect_rect_shapes(req, x, z, 1, ctrl, &mut shapes)?;
    }
    Ok(shapes)
}

/// What a part was actually charged for one leaf of the census
/// `collect_part_leaf_shapes` returns: `(base_T, rotations)`. A leaf overlay
/// removes exactly this before adding its own leaf, so a census key is never
/// priced as a circuit the part did not run.
///  * shave tap: CP = 0 T and 3 rotations; CCP = 2 Toffolis (8 T) and 5 rotations;
///  * product leaf: the unsigned product with two sign folds (`terminal_cost`),
///    less the signed shell's saving when the part's leaves are signed shells.
pub(super) fn charged_leaf_cost(req: &Value, part: &Value, lx: u64, lz: u64, ctrl: bool) -> Result<(Nat, Nat)> {
    let clean = strip_leaf_overlay(req);
    if clean["overflow"] == "shave" {
        return match (lx, lz) {
            (2, 1) => Ok((Nat::zero(), Nat::from(3u32))),
            (3, 2) => Ok((Nat::from(8u32), Nat::from(5u32))),
            _ => Err("overlay_census_exceeds_charge"),
        };
    }
    let (mut base, rot) = super::extended::terminal_cost(lx, lz, ctrl);
    let signed = part["reference"]["leaf_method"] == "signed"
        || req.get("leaf_method").and_then(Value::as_str) == Some("signed")
        || signed_terminal(req);
    if signed && !is_ptp(&clean) {
        let (save, _) = signed_leaf_delta(lx, lz)?;
        base = take_nat(save, &base).map(|s| base.clone() - s)?;
    }
    Ok((base, rot))
}

/// An overlay may remove at most what the part was charged for the leaves or
/// sites it replaces. More means its census does not describe the circuit that
/// was priced; that is an error, never a clamp.
fn take<T: PartialOrd>(amount: T, charged: T) -> Result<T> {
    if amount > charged {
        return Err("overlay_census_exceeds_charge");
    }
    Ok(amount)
}

fn take_nat(amount: Nat, charged: &Nat) -> Result<Nat> {
    if &amount > charged {
        return Err("overlay_census_exceeds_charge");
    }
    Ok(amount)
}

fn is_native_product_or_qft_part(part: &Value) -> bool {
    let role = part["role"].as_str().unwrap_or("");
    if matches!(
        role,
        "own"
            | "feedback"
            | "preparation"
            | "catalyst"
            | "fourier_prep"
            | "primitive_prep"
            | "cma_prep"
            | "load_free_prep"
    ) {
        return false;
    }
    if part.get("parity_iqft").is_some() {
        return false;
    }
    let k = part["reference"]["kernel"].as_str().unwrap_or("");
    if k == "quotient_stream_eliminated" {
        return false;
    }
    if k == "driver12" {
        return part["reference"]["selection"]["choice"] == "arithmeticCT";
    }
    part["reference"].get("overlay").is_none()
}

/// Exact integer Hamming-weight phasing (`hwp(r)`) leaf cost `(cell_ands, hw_toffolis, rotations, peak_scratch)`
/// for a signed leaf `(lx, lz)` with antidiagonal group cap `r_cap` (100% float-free).
/// Uses the exact Gidney (2018) / Kivlichan et al. (2020) weight-reduction tree law:
///   - `m - popcount(m)` Toffolis per `m`-site equal-angle chunk,
///   - `floor(log2(m)) + 1` rotations per `m`-site chunk,
///   - `m + (m - popcount(m))` scratch qubits per `m`-site chunk (1 when `m == 1`).
pub fn hwp_leaf_cost(lx: u64, lz: u64, r_cap: Option<u64>) -> (u64, u64, u64, u64) {
    if lx == 0 || lz == 0 {
        return (0, 0, 0, 0);
    }
    let cell_ands = lx.saturating_mul(lz);
    let cap = r_cap.unwrap_or(lx.min(lz)).max(1);
    let mut hw_tof = 0u64;
    let mut rots = 0u64;
    let mut peak_sc = 1u64;
    let diag_count = lx + lz - 1;
    for s in 0..diag_count {
        let mut rem = (s + 1).min(lx).min(lz).min(diag_count - s);
        while rem > 0 {
            let chunk = rem.min(cap);
            rem -= chunk;
            let tof = chunk.saturating_sub(u64::from(chunk.count_ones()));
            let r = 64 - u64::from(chunk.leading_zeros());
            let sc = if chunk <= 1 { 1 } else { chunk + tof };
            hw_tof = hw_tof.saturating_add(tof);
            rots = rots.saturating_add(r);
            peak_sc = peak_sc.max(sc);
        }
    }
    (cell_ands, hw_tof, rots, peak_sc)
}

/// Commit resident catalyst + transient workspace updates while strictly preserving
/// `max(disjoint_half_open) == Q_disjoint >= Q_live` and never dropping earlier resident catalysts!
fn commit_workspace(
    ledger: &mut Value,
    transient: u64,
    resident: u64,
    added_cat_name: Option<(&str, u64)>,
    ws_pad_name: &str,
) -> Result<()> {
    let regs = integer(&ledger["registers"])?;
    let mut cursor = integer(&ledger["Q_disjoint"])?;
    if let Some((cat_key, width)) = added_cat_name {
        if width > 0 {
            let end = cursor.checked_add(width).ok_or("transform_workspace")?;
            ledger["disjoint_half_open"][cat_key] = json!([cursor, end]);
            cursor = end;
        }
    }
    let new_live = transient
        .checked_add(resident)
        .ok_or("transform_workspace")?;
    let new_q_live = regs.checked_add(new_live).ok_or("transform_workspace")?;
    if new_q_live > cursor {
        ledger["disjoint_half_open"][ws_pad_name] = json!([cursor, new_q_live]);
        cursor = new_q_live;
    }
    ledger["live_extra"] = json!(new_live);
    ledger["Q_live"] = json!(new_q_live);
    ledger["Q_disjoint"] = json!(cursor);
    ledger["disjoint_extra"] = json!(cursor - regs);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub fn apply_primitive_and_leaf(
    roles: &Value,
    ledger: &mut Value,
    primitive: Option<PrimitiveSpec>,
    leaf: Option<&LeafSpec>,
    pool_ppb: u64,
    used_fixed_ppb: u64,
    resident_before: u64,
    reservable_ppb: u64,
) -> Result<(Option<Value>, u64)> {
    let (mod_b2, mod_cma) = detect_module_overlays(roles);
    if primitive.is_none() && leaf.is_none() && !mod_b2 && mod_cma.is_empty() {
        return Ok((None, 0));
    }

    let mut resident = resident_before;
    let mut transient = integer(&ledger["live_extra"])?.saturating_sub(resident_before);
    let hrs_sites_owned = ledger["evidence"]["sites"].as_array().cloned();

    // Pass order: each module's own catalytic leaf first, then the design-wide
    // choice on the parts no module claimed.
    // 1. Run both Pass A (B2/uniform) and Pass B (CMA, per distinct config) cleanly.
    let is_b2 = primitive == Some(PrimitiveSpec::CatalyticB2)
        || matches!(leaf, Some(LeafSpec::Uniform))
        || mod_b2;
    let is_cma = matches!(leaf, Some(LeafSpec::Cma { .. })) || !mod_cma.is_empty();

    let mut total_added_ppb = 0u64;
    let mut b2_ev: Option<Value> = None;
    let mut cma_ev: Option<Value> = None;

    // Pass A: B2 / Uniform
    if is_b2 {
        let global_b2 = primitive == Some(PrimitiveSpec::CatalyticB2)
            || matches!(leaf, Some(LeafSpec::Uniform));
        let mut total_sites = Nat::zero();
        let mut target_indices = Vec::new();
        if let Some(parts) = ledger["parts"].as_array() {
            for (idx, part) in parts.iter().enumerate() {
                if !is_native_product_or_qft_part(part) {
                    continue;
                }
                let role = part["role"].as_str().unwrap_or("");
                // A module's own leaf choice wins; the design-wide choice covers the rest.
                let role_b2 = match roles.get(role).and_then(module_leaf_overlay) {
                    Some(ov) => ov != "cma",
                    None => global_b2,
                };
                if !role_b2 {
                    continue;
                }
                let r = nat(&part["rotations"])?;
                if !r.is_zero() {
                    total_sites += r;
                    target_indices.push(idx);
                }
            }
        }
        if total_sites.is_zero() {
            b2_ev = Some(json!({"kind": "catalytic_b2", "sites": "0", "b": 0}));
        } else {
            let avail_ppb = pool_ppb.saturating_sub(used_fixed_ppb).max(2);
            // The rounding is charged outside the rotation pool, beside the
            // fixed reservations. The width is the engine's choice, so never
            // pick one whose rounding alone takes the run past the budget
            // when a wider gradient keeps it inside.
            let headroom_ppb = reservable_ppb.saturating_sub(used_fixed_ppb).max(1);
            let rounding_cap = (avail_ppb / 2).max(1).min(headroom_ppb);
            let (b, rounding_ppb) = b2_width(&total_sites, rounding_cap)?;
            // The same pi_up * sites / 2^b bound in units of 10^-60, rounded up once.
            let b2_den = pi_up_den() << (b as usize);
            let rounding_units60 = (pi_up_num() * &total_sites * units60_scale() + &b2_den - 1u32) / &b2_den;
            let carries = b - 3;
            let per_site_t = 4 * carries + 1;
            let mut phase_t_sum = Nat::zero();
            if let Some(parts) = ledger["parts"].as_array_mut() {
                for idx in target_indices {
                    let part = &mut parts[idx];
                    let r = nat(&part["rotations"])?;
                    let unit_r = nat(&part["per_call"]["rotations"])?;
                    let unit_b = nat(&part["per_call"]["base_T"])?;
                    let old_b = nat(&part["base_T"])?;
                    let add_t = &r * per_site_t;
                    let add_u = &unit_r * per_site_t;
                    part["base_T"] = json!((&old_b + &add_t).to_string());
                    part["rotations"] = json!("0");
                    part["per_call"] = json!({
                        "base_T": (unit_b + add_u).to_string(),
                        "rotations": "0"
                    });
                    let p_extra = integer(&part["phase_extra"])? + carries;
                    part["phase_extra"] = json!(p_extra);
                    transient = transient.max(p_extra);
                    part["reference"]["primitive"] = json!("catalytic-b2");
                    phase_t_sum += add_t;
                }
                parts.push(json!({
                    "role": "primitive_prep",
                    "count": 1,
                    "base_T": "1",
                    "rotations": carries.to_string(),
                    "per_call": {"base_T": "1", "rotations": carries.to_string()},
                    "phase_extra": 0,
                    "reference": {"kernel": "b2_gradient_prep", "b": b}
                }));
            }
            resident = resident.checked_add(b).ok_or("transform_workspace")?;
            commit_workspace(
                ledger,
                transient,
                resident,
                Some(("primitive_catalyst", b)),
                "primitive_workspace",
            )?;
            total_added_ppb = total_added_ppb
                .checked_add(rounding_ppb)
                .ok_or("error_range")?;
            b2_ev = Some(json!({
                "kind": "catalytic_b2",
                "backend": "catalytic-b2",
                "b": b,
                "resident_catalyst": b,
                "carries": carries,
                "sites": total_sites.to_string(),
                "phase_T": phase_t_sum.to_string(),
                "rounding_ppb_ceil": rounding_ppb,
                "rounding_units60": rounding_units60.to_string(),
                "preparation_owner": "primitive_prep"
            }));
        }
    }

    // Pass B: CMA (top-level or per distinct module config `(max_error, max_leaf_bits, rest)`!)
    if is_cma {
        let global_cfg = match leaf {
            Some(LeafSpec::Cma {
                max_error,
                max_leaf_bits,
                rest,
            }) => Some((max_error.clone(), *max_leaf_bits, rest.clone())),
            _ => None,
        };
        // Group eligible parts by exact CMA config `(max_error, max_leaf_bits, rest)`
        type CmaKey = (String, Option<u64>, String);
        let mut groups: BTreeMap<CmaKey, Vec<usize>> = BTreeMap::new();
        if let Some(parts) = ledger["parts"].as_array() {
            for (idx, part) in parts.iter().enumerate() {
                if !is_native_product_or_qft_part(part) {
                    continue;
                }
                if part["reference"].get("primitive").is_some() {
                    continue;
                }
                let role = part["role"].as_str().unwrap_or("");
                let req = roles.get(role).unwrap_or(&Value::Null);
                let cfg_opt = if module_leaf_overlay(req) == Some("cma") {
                    let e = req["max_error"].as_str().ok_or("leaf_selector")?.to_owned();
                    let c = req.get("max_leaf_bits").and_then(Value::as_u64);
                    let r = req
                        .get("rest")
                        .and_then(Value::as_str)
                        .unwrap_or("ross_selinger")
                        .to_owned();
                    Some((e, c, r))
                } else if module_leaf_overlay(req).is_some() {
                    None
                } else {
                    global_cfg.clone()
                };
                if let Some(cfg) = cfg_opt {
                    groups.entry(cfg).or_default().push(idx);
                }
            }
        }
        if groups.is_empty() {
            return Err("no_catalytic_shape");
        }
        let claim_den = (Nat::from(10u32).pow(60) * 7u32) << 4398usize;
        let mut max_cma_w = 0u64;
        let mut total_cma_ands = 0u64;
        let mut total_wide_rot = Nat::zero();
        let mut total_cma_ppb = 0u64;
        let mut total_cma_units60 = Nat::zero();
        let mut group_reports = Vec::with_capacity(groups.len());

        for ((cma_err, cma_cutoff, cma_rest), indices) in groups {
            let cutoff_lim = cma_cutoff.unwrap_or(u64::MAX);
            let mut cat_shapes: BTreeMap<(u64, u64), u64> = BTreeMap::new();
            let mut part_records: Vec<(
                usize,
                BTreeMap<(u64, u64), u64>,
                BTreeMap<(u64, u64), u64>,
                u64,
                bool,
                bool,
            )> = Vec::new();
            if let Some(parts) = ledger["parts"].as_array() {
                for idx in indices {
                    let part = &parts[idx];
                    let role = part["role"].as_str().unwrap_or("");
                    let req = roles.get(role).unwrap_or(&Value::Null);
                    let calls = small(&nat(&part["count"])?)?;
                    let shapes = collect_part_leaf_shapes(req, part, hrs_sites_owned.as_deref())?;
                    if shapes.is_empty() {
                        continue;
                    }
                    let mut p_cat = BTreeMap::new();
                    let mut p_wide = BTreeMap::new();
                    for ((lx, lz, _ctrl), c) in shapes {
                        if lx + lz <= cutoff_lim {
                            *p_cat.entry((lx, lz)).or_insert(0) += c;
                            *cat_shapes.entry((lx, lz)).or_insert(0) += c * calls;
                        } else {
                            *p_wide.entry((lx, lz)).or_insert(0) += c;
                        }
                    }
                    let already_signed =
                        req.get("leaf_method").and_then(Value::as_str) == Some("signed")
                            || req["overflow"] == "shave"
                            || is_ptp(req);
                    let controlled = part["reference"]["controlled"] == true;
                    part_records.push((idx, p_cat, p_wide, calls, already_signed, controlled));
                }
            }
            if cat_shapes.is_empty() {
                return Err("no_catalytic_shape");
            }
            let census = cat_shapes
                .iter()
                .map(|(&(lx, lz), &count)| CmaShape::pair(lx, lz, count))
                .collect::<Result<Vec<_>>>()?;
            let (plan, shift, group_ns) =
                optimize_cma_shapes(&census, cma_cutoff.is_some(), &cma_err)?;
            let w_bits = plan.width;
            max_cma_w = max_cma_w.max(w_bits);
            let guard_by_n: BTreeMap<u64, u64> = if cma_cutoff.is_some() {
                group_ns
                    .into_iter()
                    .zip(plan.guards.iter().copied())
                    .collect()
            } else {
                cat_shapes
                    .keys()
                    .map(|&(lx, lz)| (lx + lz, plan.guards[0]))
                    .collect()
            };

            let mut grp_ands = 0u64;
            let mut grp_wide = Nat::zero();
            if let Some(parts) = ledger["parts"].as_array_mut() {
                for (idx, p_cat, p_wide, calls, already_signed, controlled) in part_records {
                    let part = &mut parts[idx];
                    let mut ands_call = 0u64;
                    let mut save_call = Nat::zero();
                    let mut rem_rot_call = 0u64;
                    let mut leaf_extra = 0u64;
                    for (&(lx, lz), &c) in &p_cat {
                        let g = guard_by_n[&(lx + lz)];
                        ands_call = ands_call
                            .checked_add(tariffs::cma_rows(w_bits, g) * c)
                            .ok_or("catalyst_census_or_limit")?;
                        rem_rot_call += (lx + lz) * c;
                        if !already_signed {
                            let (s, _) = signed_leaf_delta(lx, lz)?;
                            save_call += s * c;
                        }
                        let n = lx + lz;
                        let q_ctrl = if controlled { n } else { 0 };
                        // Include controlled shift `n + W - 1` when controlled.
                        leaf_extra =
                            leaf_extra.max(n + (2 * lz + 1).max(q_ctrl + w_bits.saturating_sub(2)));
                    }
                    let wide_rot_call: u64 =
                        p_wide.iter().map(|(&(lx, lz), &c)| (lx + lz) * c).sum();
                    let old_base = nat(&part["base_T"])?;
                    let old_rot = nat(&part["rotations"])?;
                    let old_unit_b = nat(&part["per_call"]["base_T"])?;
                    let old_unit_r = nat(&part["per_call"]["rotations"])?;
                    let save_tot = take_nat(&save_call * calls, &old_base)?;
                    let new_base =
                        (&old_base - &save_tot) + Nat::from(ands_call * calls) * 4u32;
                    let new_unit_b = (&old_unit_b - take_nat(save_call.clone(), &old_unit_b)?)
                        + Nat::from(ands_call) * 4u32;
                    let rem_tot = take_nat(Nat::from(rem_rot_call * calls), &old_rot)?;
                    let rem_u = take_nat(Nat::from(rem_rot_call), &old_unit_r)?;
                    let new_rot = &old_rot - &rem_tot;
                    let new_unit_r = &old_unit_r - &rem_u;
                    part["base_T"] = json!(new_base.to_string());
                    part["rotations"] = json!(new_rot.to_string());
                    part["per_call"] = json!({
                        "base_T": new_unit_b.to_string(),
                        "rotations": new_unit_r.to_string()
                    });
                    // Add leaf workspace on top of grow-tree phase_extra (never max-masking).
                    let p_extra = integer(&part["phase_extra"])?
                        .checked_add(leaf_extra)
                        .ok_or("transform_workspace")?;
                    part["phase_extra"] = json!(p_extra);
                    transient = transient.max(p_extra);
                    part["reference"]["cma"] = json!({
                        "W": w_bits,
                        "max_error": cma_err,
                        "rest": cma_rest,
                        "wide_rotations_per_call": wide_rot_call
                    });
                    if !new_rot.is_zero() {
                        part["reference"]["cma_rest_method"] = json!(cma_rest);
                    }
                    grp_ands += ands_call * calls;
                    grp_wide += new_rot;
                }
            }
            let claim_scaled =
                native_catalytic::reserve(&cma_err).map_err(|_| "leaf_selector")?;
            let claim_units60 = (&claim_scaled * units60_scale() + &claim_den - 1u32) / &claim_den;
            total_cma_units60 += &claim_units60;
            let claim_ppb =
                small(&((claim_scaled * BILLION + &claim_den - 1u32) / &claim_den))?;
            total_cma_ands += grp_ands;
            total_wide_rot += grp_wide.clone();
            total_cma_ppb = total_cma_ppb
                .checked_add(claim_ppb)
                .ok_or("error_range")?;
            group_reports.push(json!({
                "W": w_bits,
                "guards": plan.guards,
                "ands": grp_ands,
                "row_T": 4u128 * u128::from(grp_ands),
                "max_error": cma_err,
                "max_leaf_bits": cma_cutoff,
                "rest": cma_rest,
                "wide_rotations": grp_wide.to_string(),
                "claimed_ppb": claim_ppb,
                "claimed_units60": claim_units60.to_string(),
                "worst_turns_numerator": plan.units.to_string(),
                "worst_turns_denominator_bits": shift + w_bits
            }));
        }

        if let Some(parts) = ledger["parts"].as_array_mut() {
            parts.push(json!({
                "role": "cma_prep",
                "count": 1,
                "base_T": "1",
                "rotations": (max_cma_w - 3).to_string(),
                "per_call": {"base_T": "1", "rotations": (max_cma_w - 3).to_string()},
                "phase_extra": 0,
                "reference": {"kernel": "cma_gradient_prep", "W": max_cma_w}
            }));
        }
        resident = resident
            .checked_add(max_cma_w)
            .ok_or("transform_workspace")?;
        commit_workspace(
            ledger,
            transient,
            resident,
            Some(("cma_catalyst", max_cma_w)),
            "cma_workspace",
        )?;
        total_added_ppb = total_added_ppb
            .checked_add(total_cma_ppb)
            .ok_or("error_range")?;
        cma_ev = if group_reports.len() == 1 {
            let mut ev = group_reports.pop().unwrap();
            ev["kind"] = json!("cma_leaf");
            ev["preparation_owner"] = json!("cma_prep");
            Some(ev)
        } else {
            Some(json!({
                "kind": "cma_leaf_multi",
                "W": max_cma_w,
                "ands": total_cma_ands,
                "row_T": 4u128 * u128::from(total_cma_ands),
                "wide_rotations": total_wide_rot.to_string(),
                "claimed_ppb": total_cma_ppb,
                "claimed_units60": total_cma_units60.to_string(),
                "preparation_owner": "cma_prep",
                "groups": group_reports
            }))
        };
    }

    let catalytic_ev = match (b2_ev, cma_ev) {
        (Some(b), Some(c)) => Some(json!({"kind": "mixed_b2_cma", "catalytic_b2": b, "cma": c})),
        (Some(b), None) => Some(b),
        (None, Some(c)) => Some(c),
        (None, None) => None,
    };

    // 2. The design-wide leaf or primitive, on every part whose module chose none.
    let (design_ev, design_ppb) = apply_design_wide_leaf(
        roles,
        ledger,
        primitive,
        leaf,
        &mut transient,
        &mut resident,
        hrs_sites_owned.as_deref(),
    )?;
    total_added_ppb = total_added_ppb
        .checked_add(design_ppb)
        .ok_or("error_range")?;
    let final_ev = match (design_ev, catalytic_ev) {
        (Some(mut d), Some(c)) => {
            d["module_leaves"] = c;
            Some(d)
        }
        (Some(d), None) => Some(d),
        (None, c) => c,
    };
    Ok((final_ev, total_added_ppb))
}

/// Largest loss a reservation reports, in ppb (10^9 times a probability of one).
/// A ceiling above one is already vacuous; the cap keeps ledger sums in range
/// while the whole-run check still refuses it and reports the requirement.
const LOSS_CAP_PPB: u64 = 1_000_000_000_000_000_000;

fn loss_ppb(ceiling: Nat) -> u64 {
    ceiling.to_u64().map_or(LOSS_CAP_PPB, |v| v.min(LOSS_CAP_PPB))
}

/// Whether a design-wide leaf or primitive applies to `part`: a priced product
/// or QFT part whose module did not choose its own leaf (`uniform`/`cma`).
/// Composed designs mix PhaseProduct kinds by step, so each module's choice is
/// priced as made and the design-wide choice covers only the others.
fn design_wide_target(roles: &Value, part: &Value) -> bool {
    if !is_native_product_or_qft_part(part) {
        return false;
    }
    let role = part["role"].as_str().unwrap_or("");
    roles.get(role).and_then(module_leaf_overlay).is_none()
}

/// The design-wide non-catalytic leaf (`signed_product`, `rotations`, `hwp`,
/// `load_free_leaf_p`) or primitive (`adaptive-b3`). Returns its evidence and
/// the error it adds; `(None, 0)` when the design chose none of them.
fn apply_design_wide_leaf(
    roles: &Value,
    ledger: &mut Value,
    primitive: Option<PrimitiveSpec>,
    leaf: Option<&LeafSpec>,
    transient: &mut u64,
    resident: &mut u64,
    hrs_sites_owned: Option<&[Value]>,
) -> Result<(Option<Value>, u64)> {

    // 1. Top-level leaf = signed_product
    if let Some(LeafSpec::SignedProduct) = leaf {
        let mut total_saved = Nat::zero();
        let mut max_extra = 0u64;
        if let Some(parts) = ledger["parts"].as_array_mut() {
            for part in parts.iter_mut() {
                if !design_wide_target(roles, part) {
                    continue;
                }
                if part["reference"]["leaf_method"] == "signed" {
                    continue;
                }
                let role = part["role"].as_str().unwrap_or("");
                let req = roles.get(role).unwrap_or(&Value::Null);
                // Shave modules take the shell inside their walk (`sign_module`); their
                // census keys are phase taps, which have no product register to replace.
                if strip_leaf_overlay(req)["overflow"] == "shave" {
                    continue;
                }
                let shapes = collect_part_leaf_shapes(req, part, hrs_sites_owned)?;
                if shapes.is_empty() {
                    continue;
                }
                let mut save_call = Nat::zero();
                let mut extra_ws = 0u64;
                for (&(lx, lz, _ctrl), &c) in &shapes {
                    let (s, ws) = signed_leaf_delta(lx, lz)?;
                    save_call += s * c;
                    extra_ws = extra_ws.max(ws);
                }
                let calls = nat(&part["count"])?;
                let old_base = nat(&part["base_T"])?;
                let total_s = take_nat(&save_call * &calls, &old_base)?;
                let new_base = &old_base - &total_s;
                part["base_T"] = json!(new_base.to_string());
                let old_unit = nat(&part["per_call"]["base_T"])?;
                let unit_s = take_nat(save_call.clone(), &old_unit)?;
                part["per_call"]["base_T"] = json!((old_unit - unit_s).to_string());
                let new_peak = integer(&part["phase_extra"])? + extra_ws;
                part["phase_extra"] = json!(new_peak);
                *transient = (*transient).max(new_peak);
                part["reference"]["leaf_method"] = json!("signed");
                total_saved += total_s;
                max_extra = max_extra.max(extra_ws);
            }
        }
        commit_workspace(ledger, *transient, *resident, None, "signed_workspace")?;
        return Ok((
            Some(json!({
                "kind": "signed_product_leaf",
                "shell_saving_T": total_saved.to_string(),
                "extra_workspace": max_extra
            })),
            0,
        ));
    }

    // 2. Top-level leaf = rotations
    if let Some(LeafSpec::Rotations(method)) = leaf {
        if let Some(parts) = ledger["parts"].as_array_mut() {
            for part in parts.iter_mut() {
                if design_wide_target(roles, part) && !nat(&part["rotations"])?.is_zero() {
                    part["reference"]["leaf_rotation_method"] = json!(method);
                }
            }
        }
        return Ok((
            Some(json!({"kind": "rotations_leaf", "method": method})),
            0,
        ));
    }

    // 2b. Top-level leaf = hwp (Hamming-weight phasing leaf, 100% float-free)
    if let Some(LeafSpec::Hwp {
        r_cap,
        measured_uncompute,
    }) = leaf
    {
        let mut total_cell_ands = Nat::zero();
        let mut total_hw_tof = Nat::zero();
        let mut total_hwp_rot = Nat::zero();
        let mut total_replaced_rot = Nat::zero();
        let mut max_hwp_scratch = 0u64;
        // Every AND of the site (its cells and its weight tree) costs one 4-T Toffoli to compute.
        // A measured site undoes it by measurement (0 T); a coherent site undoes it with a
        // second Toffoli, so it pays compute plus uncompute (oracle/sim/hwp.py).
        let hw_t_per_tof = if *measured_uncompute { 4u64 } else { 8u64 };

        if let Some(parts) = ledger["parts"].as_array_mut() {
            for part in parts.iter_mut() {
                if !design_wide_target(roles, part) {
                    continue;
                }
                let part_controlled = part["reference"]["controlled"] == true;
                if *measured_uncompute && part_controlled {
                    return Err("measure_under_control");
                }
                let role = part["role"].as_str().unwrap_or("");
                let req = roles.get(role).unwrap_or(&Value::Null);
                let shapes = collect_part_leaf_shapes(req, part, hrs_sites_owned)?;
                if shapes.is_empty() {
                    continue;
                }
                let mut cell_ands_call = Nat::zero();
                let mut hw_tof_call = Nat::zero();
                let mut hwp_rot_call = Nat::zero();
                let mut hwp_ctrl_rot_call = Nat::zero();
                let mut orig_leaf_rot_call = Nat::zero();
                let mut orig_leaf_base_call = Nat::zero();
                let mut leaf_sc = 0u64;
                for (&(lx, lz, sub_ctrl), &c) in &shapes {
                    let eff_ctrl = sub_ctrl || part_controlled;
                    // Enforce measurement-under-control prohibition per sub-site (catches folded HRS scratch).
                    if *measured_uncompute && eff_ctrl {
                        return Err("measure_under_control");
                    }
                    let (ca, ht, hr, sc) = hwp_leaf_cost(lx, lz, *r_cap);
                    cell_ands_call += Nat::from(ca) * c;
                    hw_tof_call += Nat::from(ht) * c;
                    let hr_c = Nat::from(hr) * c;
                    hwp_rot_call += &hr_c;
                    if eff_ctrl {
                        hwp_ctrl_rot_call += &hr_c;
                    }
                    let (orig_b, orig_r) = charged_leaf_cost(req, part, lx, lz, eff_ctrl)?;
                    orig_leaf_rot_call += orig_r * c;
                    orig_leaf_base_call += orig_b * c;
                    leaf_sc = leaf_sc.max(sc);
                }
                let calls = nat(&part["count"])?;
                let old_base = nat(&part["base_T"])?;
                let old_rot = nat(&part["rotations"])?;
                let old_unit_b = nat(&part["per_call"]["base_T"])?;
                let old_unit_r = nat(&part["per_call"]["rotations"])?;

                let hwp_base_call =
                    &cell_ands_call * hw_t_per_tof + &hw_tof_call * hw_t_per_tof + &hwp_ctrl_rot_call * 4u32;
                let base_without_leaves_unit =
                    &old_unit_b - take_nat(orig_leaf_base_call.clone(), &old_unit_b)?;
                let new_unit_b = base_without_leaves_unit + &hwp_base_call;
                let base_without_leaves_tot =
                    &old_base - take_nat(&orig_leaf_base_call * &calls, &old_base)?;
                let new_base = base_without_leaves_tot + &hwp_base_call * &calls;

                let rot_rem_unit = take_nat(orig_leaf_rot_call.clone(), &old_unit_r)?;
                let new_unit_r = (&old_unit_r - &rot_rem_unit) + &hwp_rot_call;
                let rot_rem_tot = take_nat(&orig_leaf_rot_call * &calls, &old_rot)?;
                let new_rot = (&old_rot - &rot_rem_tot) + &hwp_rot_call * &calls;

                part["base_T"] = json!(new_base.to_string());
                part["rotations"] = json!(new_rot.to_string());
                part["per_call"] = json!({
                    "base_T": new_unit_b.to_string(),
                    "rotations": new_unit_r.to_string()
                });
                let p_extra = integer(&part["phase_extra"])?
                    .checked_add(leaf_sc)
                    .ok_or("transform_workspace")?;
                part["phase_extra"] = json!(p_extra);
                *transient = (*transient).max(p_extra);
                part["reference"]["leaf_method"] = json!("hwp");
                part["reference"]["hwp"] = json!({
                    "r_cap": r_cap,
                    "measured_uncompute": measured_uncompute,
                    "hw_toffolis_per_call": hw_tof_call.to_string(),
                    "hwp_rotations_per_call": hwp_rot_call.to_string(),
                    "peak_scratch": leaf_sc
                });

                total_cell_ands += cell_ands_call * &calls;
                total_hw_tof += hw_tof_call * &calls;
                total_hwp_rot += hwp_rot_call * &calls;
                total_replaced_rot += rot_rem_tot;
                max_hwp_scratch = max_hwp_scratch.max(leaf_sc);
            }
        }
        commit_workspace(ledger, *transient, *resident, None, "hwp_workspace")?;
        return Ok((
            Some(json!({
                "kind": "hwp_leaf",
                "schema": "forshor.hwp-leaf/v1",
                "r_cap": r_cap,
                "measured_uncompute": measured_uncompute,
                "t_per_hw_toffoli": hw_t_per_tof,
                "t_per_cell_and": hw_t_per_tof,
                "cell_ands": total_cell_ands.to_string(),
                "hw_toffolis": total_hw_tof.to_string(),
                "replaced_rotations": total_replaced_rot.to_string(),
                "hwp_rotations": total_hwp_rot.to_string(),
                "peak_scratch": max_hwp_scratch,
                "cost_basis": "BOUND"
            })),
            0,
        ));
    }

    // 2c. Top-level leaf = load_free_leaf_p (merged/load-free B1 ConstKickback, 100% float-free)
    if let Some(LeafSpec::LoadFreeLeafP {
        catalyst_bits,
        mixed_rounding,
        fresh_rng,
        rng_stream_id,
        seed_policy,
    }) = leaf
    {
        if *mixed_rounding && !*fresh_rng && seed_policy.is_fresh() {
            return Err("seed_not_fresh");
        }
        let b = *catalyst_bits;
        // Every leaf rotation becomes one site kick, priced by the one site law
        // (`tariffs::load_free_site`); deterministic rounding keeps its bottom two
        // bits Clifford. The catalyst's `b - 3` preparation rotations are charged
        // separately in `load_free_prep`.
        let (kick_ands_per_site, t_per_site, site_resident, site_transient) =
            tariffs::load_free_site(u32::try_from(b).map_err(|_| "leaf_selector")?, *mixed_rounding)
                .ok_or("leaf_selector")?;
        // Self-attested fresh draws are honestly capped at `"MODEL"`. `"BOUND"` needs a
        // deterministic rounding: `mixed_rounding: false`, or a fixed seed (priced at its linear
        // deterministic bound below). An `rng_stream_id` is a label, not a committed transcript,
        // and never upgrades the basis.
        let cost_basis = if *mixed_rounding && !seed_policy.rounding_is_deterministic() {
            "MODEL"
        } else {
            "BOUND"
        };
        let ancillas_eliminated = 2 * b - 1;
        let mut total_sites = Nat::zero();
        let mut total_phase_t = Nat::zero();
        let mut target_indices = Vec::new();
        let mut any_controlled_site = false;
        if let Some(parts) = ledger["parts"].as_array() {
            for (idx, part) in parts.iter().enumerate() {
                if !design_wide_target(roles, part) {
                    continue;
                }
                let r = nat(&part["rotations"])?;
                if !r.is_zero() {
                    total_sites += &r;
                    target_indices.push(idx);
                    let role = part["role"].as_str().unwrap_or("");
                    let req = roles.get(role).unwrap_or(&Value::Null);
                    any_controlled_site |= part["reference"]["controlled"] == true
                        || collect_part_leaf_shapes(req, part, hrs_sites_owned)
                            .map(|s| s.keys().any(|k| k.2))
                            .unwrap_or(false);
                }
            }
        }
        // Exact integer rounding error bound per site, from the one rotation pricer: quadratic
        // 5/2^(2b) for mixed rounding with fresh per-site draws, linear pi/2^b for deterministic
        // rounding and for a fixed seed (sites reading one draw are correlated). Summed over the
        // sites, in ppb and in units of 10^-60, each rounded up once.
        let (site_num, site_den) = rounding_bound_per_site(seed_policy, *mixed_rounding, b);
        let rounding_units60 = if total_sites.is_zero() {
            Nat::zero()
        } else {
            (&site_num * &total_sites * units60_scale() + &site_den - 1u32) / &site_den
        };
        let rounding_ppb = if total_sites.is_zero() {
            0u64
        } else {
            let num = &site_num * &total_sites * BILLION;
            loss_ppb((num + &site_den - 1u32) / &site_den)
        };
        // The rounding loss sits outside the rotation pool, beside the other
        // transform reservations: the run's whole ledger is checked against
        // delta/2 once every charge is known (a derived pool absorbs it when the
        // design declared none; a refusal reports the required total).
        if let Some(parts) = ledger["parts"].as_array_mut() {
            for idx in target_indices {
                let part = &mut parts[idx];
                let r = nat(&part["rotations"])?;
                let unit_r = nat(&part["per_call"]["rotations"])?;
                let unit_b = nat(&part["per_call"]["base_T"])?;
                let old_b = nat(&part["base_T"])?;
                let add_t = &r * t_per_site;
                let add_u = &unit_r * t_per_site;
                let role = part["role"].as_str().unwrap_or("");
                let req = roles.get(role).unwrap_or(&Value::Null);
                let is_shave = strip_leaf_overlay(req)["overflow"] == "shave";
                // A controlled grow product bill included 4 * r T for leaf-level controlled rotations;
                // the load-free kickback replaces those rotations with its own kick ANDs (at 0 T
                // extra for the exact global phase / S fixup), so subtract that 4 * r surcharge.
                // (An ancilla-free shave walk uses CP/CCP taps without leaf-level 4*r surcharge.)
                let ctrl_sub_tot = if part["reference"]["controlled"] == true && !is_shave {
                    take_nat(&r * 4u32, &old_b)?
                } else {
                    Nat::zero()
                };
                let ctrl_sub_unit = if part["reference"]["controlled"] == true && !is_shave {
                    take_nat(&unit_r * 4u32, &unit_b)?
                } else {
                    Nat::zero()
                };
                part["base_T"] = json!(((&old_b - ctrl_sub_tot) + &add_t).to_string());
                part["rotations"] = json!("0");
                part["per_call"] = json!({
                    "base_T": ((unit_b - ctrl_sub_unit) + add_u).to_string(),
                    "rotations": "0"
                });
                let p_extra = integer(&part["phase_extra"])? + site_transient;
                part["phase_extra"] = json!(p_extra);
                *transient = (*transient).max(p_extra);
                part["reference"]["leaf_method"] = json!("load_free_leaf_p");
                total_phase_t += add_t;
            }
            if !total_sites.is_zero() {
                let prep_rots = b.saturating_sub(3);
                parts.push(json!({
                    "role": "load_free_prep",
                    "count": 1,
                    "base_T": "1",
                    "rotations": prep_rots.to_string(),
                    "per_call": {"base_T": "1", "rotations": prep_rots.to_string()},
                    "phase_extra": 0,
                    "reference": {"kernel": "load_free_gradient_prep", "b": b}
                }));
            }
        }
        if !total_sites.is_zero() {
            *resident = resident.checked_add(site_resident).ok_or("transform_workspace")?;
            commit_workspace(
                ledger,
                *transient,
                *resident,
                Some(("load_free_catalyst", site_resident)),
                "load_free_workspace",
            )?;
        }
        let mut evidence = json!({
            "kind": "load_free_leaf_p",
            "schema": "forshor.load-free-leaf-p/v1",
            "catalyst_bits": b,
            "mixed_rounding": mixed_rounding,
            "fresh_rng": fresh_rng,
            "rng_stream_id": rng_stream_id,
            "kick_ands_per_site": kick_ands_per_site,
            "t_per_site": t_per_site,
            "loaded_ancillas_eliminated": ancillas_eliminated,
            "sites": total_sites.to_string(),
            "phase_T": total_phase_t.to_string(),
            "rounding_ppb_ceil": rounding_ppb,
            "rounding_units60": rounding_units60.to_string(),
            "preparation_owner": if total_sites.is_zero() { Value::Null } else { json!("load_free_prep") },
            "cost_basis": cost_basis
        });
        // Controlled sites keep an exact global phase: the kickback is built from temporary
        // ANDs that carry their terminal S, so no -i is left on the control. The key is
        // reported only when at least one site is controlled. If a -i were ever proved, the
        // fix would be S = diag(1, i) at 0 T and no Q, reported as `phase_fix` instead.
        if any_controlled_site {
            evidence["global_phase"] = json!("exact");
        }
        // The default policy adds no key, so default receipts stay byte-identical.
        if let Some(c) = seed_policy.commitment_hex() {
            evidence["seed_policy"] = json!(seed_policy.name());
            evidence["seed_commitment"] = json!(c);
            evidence["rounding_bound"] = json!(if *mixed_rounding {
                "linear_deterministic"
            } else {
                "linear"
            });
        }
        return Ok((Some(evidence), rounding_ppb));
    }

    // 3. Top-level primitive = adaptive-b3 (enforce strict atlas cap & pool cap)
    if primitive == Some(PrimitiveSpec::AdaptiveB3) {
        let mut total_sites = Nat::zero();
        let mut total_phase_t = Nat::zero();
        if let Some(parts) = ledger["parts"].as_array() {
            for part in parts {
                if design_wide_target(roles, part) {
                    total_sites += nat(&part["rotations"])?;
                }
            }
        }
        // The atlas's per-site allowance -> ceil(sites * 10^9 / allowance_den) ppb,
        // outside the rotation pool like every transform reservation (checked with
        // the whole ledger).
        let atlas = &b3_atlas::ATLASES[0];
        let allowance_den = Nat::from(atlas.allowance_den);
        let allowance_ppb = loss_ppb((&total_sites * BILLION + &allowance_den - 1u32) / &allowance_den);
        if let Some(parts) = ledger["parts"].as_array_mut() {
            for part in parts.iter_mut() {
                if !design_wide_target(roles, part) {
                    continue;
                }
                let r = nat(&part["rotations"])?;
                if r.is_zero() {
                    continue;
                }
                let calls = nat(&part["count"])?;
                let unit_r = nat(&part["per_call"]["rotations"])?;
                let unit_b = nat(&part["per_call"]["base_T"])?;
                let old_b = nat(&part["base_T"])?;
                let phase_t = (&r * atlas.t_num + (atlas.t_den - 1)) / atlas.t_den;
                let unit_pt = (&unit_r * atlas.t_num + (atlas.t_den - 1)) / atlas.t_den;
                let new_b = &old_b + &phase_t;
                part["base_T"] = json!(new_b.to_string());
                part["rotations"] = json!("0");
                if (&unit_b + &unit_pt) * &calls == new_b {
                    part["per_call"] = json!({
                        "base_T": (unit_b + unit_pt).to_string(),
                        "rotations": "0"
                    });
                } else {
                    part["count"] = json!(1);
                    part["per_call"] = json!({"base_T": new_b.to_string(), "rotations": "0"});
                }
                part["reference"]["primitive"] = json!("adaptive-b3");
                total_phase_t += phase_t;
            }
        }
        return Ok((
            Some(json!({
                "kind": "adaptive_b3",
                "backend": "adaptive-b3",
                "rule": "standalone-b3-certified-digits/v1",
                "atlas_sha256": atlas.sha256,
                "t_kind": "expected_adaptive",
                "phase_expected_t_per_site": format!("{}/{}", atlas.t_num, atlas.t_den),
                "sites": total_sites.to_string(),
                "phase_expected_T": total_phase_t.to_string(),
                "resident_catalyst": 0,
                "site_allowance_ppb": allowance_ppb,
                "error_unit": "half_diamond",
                "site_allowance_units60": ((&total_sites * units60_scale() + (&allowance_den - 1u32)) / &allowance_den).to_string(),
                "scope": "local adaptive B3 expectation; probe measures and resets (0 resident catalyst); not a worst-case ceiling"
            })),
            // What the sites take from the pool: their half-diamond bound at
            // the active rule's weight, so the reservation matches the ledger.
            super::exact_ledger::charged_ppb(allowance_ppb, forshor_schema::budget::ErrorUnit::HalfDiamond),
        ));
    }
    Ok((None, 0))
}

// ============================================================================
// Live QuantumSubroutineRegistry Provider Overlay
// ============================================================================

/// Resolve `provider` (`ext_phase_arith` | `baseline_phase_arith`) LIVE through
/// `QuantumSubroutineRegistry` for compose controlled product steps (`step1` Forward,
/// `step5` Adjoint):
///   - `x + z <= 60`: exact literal gate stream (`angle_den_exp = x + z`, zero clamping!)
///   - `x + z > 60`: live 8x8 tile witness + exact continuous certified scaling
///   - Consistent `7T/Toffoli` (`t_exact = t_single + 7 * toffoli_count`) across BOTH regimes!
pub fn apply_provider_overlay(
    provider_spec: &ProviderSpec,
    ledger: &mut Value,
) -> Result<Value> {
    let reg = build_registry(&provider_spec.disabled);
    let _p = resolve_provider(&reg, &provider_spec.key).map_err(|e| match e {
        SubroutineRefusal::Unknown { .. } => "unknown_provider",
        SubroutineRefusal::Disabled { .. } => "provider_disabled",
        _ => "provider_refused",
    })?;
    let is_ext = provider_spec.key == "ext_phase_arith";
    let mut any_ancilla = false;
    let mut step_evidence = json!({});

    let run_live_tile = |dir: SubroutineDirection| -> Result<Value> {
        let req = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: dir,
            control: ControlMode::CoherentControl { ctrl_wire: 16 },
            target_wires: (0..8).collect(),
            work_wires: (8..16).collect(),
            ancilla_wires: if is_ext { vec![17] } else { vec![] },
            angle_num: 1,
            angle_den_exp: 16,
            modulus: 0,
            multiplier: 0,
        };
        let (plan, binding) = reg
            .synthesize(&provider_spec.key, &req)
            .map_err(|_| "provider_refused")?;
        plan.verify_counts(&req).map_err(|_| "provider_refused")?;
        Ok(json!({
            "tile_dims": [8, 8],
            "resolved_program_sha256": binding.resolved_program_sha256,
            "binding_sha256": binding.binding_sha256,
            "toffoli_count": plan.toffoli_count,
            "t_exact": plan.t_exact,
            "rotation_count": plan.rotation_count,
            "clifford_count": plan.clifford_count,
            "ancilla_used": plan.ancilla_used,
            "error_units_2_128": plan.error_units_2_128.to_string()
        }))
    };

    if let Some(parts) = ledger["parts"].as_array_mut() {
        for (role, dir) in [
            ("step1", SubroutineDirection::Forward),
            ("step5", SubroutineDirection::Adjoint),
        ] {
            let Some(part) = parts.iter_mut().find(|p| p["role"] == role) else {
                continue;
            };
            let r = &part["reference"];
            let x = r["xw"].as_u64().ok_or("provider_refused")?;
            let z = r["zw"].as_u64().ok_or("provider_refused")?;
            let calls = nat(&part["count"])?;

            if x + z <= 60 {
                let x32 = x as u32;
                let z32 = z as u32;
                let ctrl_wire = x32 + z32;
                let req = SubroutineRequest {
                    kind: SubroutineKind::ControlledModMulStep,
                    direction: dir,
                    control: ControlMode::CoherentControl { ctrl_wire },
                    target_wires: (0..x32).collect(),
                    work_wires: (x32..ctrl_wire).collect(),
                    ancilla_wires: if is_ext { vec![ctrl_wire + 1] } else { vec![] },
                    angle_num: 1,
                    angle_den_exp: x32 + z32,
                    modulus: 0,
                    multiplier: 0,
                };
                let (plan, binding) = reg
                    .synthesize(&provider_spec.key, &req)
                    .map_err(|_| "provider_refused")?;
                plan.verify_counts(&req).map_err(|_| "provider_refused")?;
                if plan.ancilla_used > 0 {
                    any_ancilla = true;
                }
                // `plan.t_exact` already includes `7 * plan.toffoli_count + t_single` (zero double-count).
                let unit_base = Nat::from(plan.t_exact);
                let unit_rot = Nat::from(plan.rotation_count);
                part["base_T"] = json!((&unit_base * &calls).to_string());
                part["rotations"] = json!((&unit_rot * &calls).to_string());
                part["per_call"] = json!({
                    "base_T": unit_base.to_string(),
                    "rotations": unit_rot.to_string()
                });
                let ev = json!({
                    "mode": "exact_gate_stream",
                    "direction": if matches!(dir, SubroutineDirection::Forward) { "forward" } else { "adjoint" },
                    "xw": x,
                    "zw": z,
                    "toffoli_t_tariff": 7,
                    "provider_key": provider_spec.key,
                    "provider_id": provider_spec.provider_id,
                    "implementation_rev": provider_spec.implementation_rev,
                    "resolved_program_sha256": binding.resolved_program_sha256,
                    "binding_sha256": binding.binding_sha256,
                    "toffoli_per_call": plan.toffoli_count,
                    "t_exact_per_call": plan.t_exact,
                    "rotations_per_call": plan.rotation_count,
                    "cliffords_per_call": plan.clifford_count,
                    "ancilla_used": plan.ancilla_used,
                    "error_units_2_128": plan.error_units_2_128.to_string()
                });
                part["reference"]["provider"] = ev.clone();
                step_evidence[role] = ev;
            } else {
                // Exact continuous closed forms matching `ExtPhaseArithProvider` & `BaselinePhaseArithProvider`
                // at `angle_num = 1, angle_den_exp = x + z` (only `(x-1, z-1)` has `term_den = 2`!):
                //   ext:      toff = 2*x,   t_fold = 3, rots = 3*(x*z - 1), t_exact = 7*toff + 3, anc = 1
                //   baseline: toff = 2*x*z, t_fold = 2, rots = 5*x*z - 2,   t_exact = 7*toff + 2, anc = 0
                let tile = run_live_tile(dir)?;
                let active_pairs = u128::from(x) * u128::from(z);
                let (toff_per_call, anc_used, rot_per_call, t_fold_per_call) = if is_ext {
                    any_ancilla = true;
                    let toff = 2u128 * u128::from(x);
                    let rots = 3u128 * active_pairs.saturating_sub(1);
                    (toff, 1u64, rots, 3u128)
                } else {
                    let toff = 2u128 * active_pairs;
                    let rots = (5u128 * active_pairs).saturating_sub(2);
                    (toff, 0u64, rots, 2u128)
                };
                let t_exact_per_call = t_fold_per_call + 7u128 * toff_per_call;
                let unit_base = Nat::from(t_exact_per_call);
                let unit_rot = Nat::from(rot_per_call);
                part["base_T"] = json!((&unit_base * &calls).to_string());
                part["rotations"] = json!((&unit_rot * &calls).to_string());
                part["per_call"] = json!({
                    "base_T": unit_base.to_string(),
                    "rotations": unit_rot.to_string()
                });
                let ev = json!({
                    "mode": "certified_large_width_scaling",
                    "direction": if matches!(dir, SubroutineDirection::Forward) { "forward" } else { "adjoint" },
                    "xw": x,
                    "zw": z,
                    "toffoli_t_tariff": 7,
                    "provider_key": provider_spec.key,
                    "provider_id": provider_spec.provider_id,
                    "implementation_rev": provider_spec.implementation_rev,
                    "tile_witness": tile,
                    "toffoli_per_call": toff_per_call.to_string(),
                    "t_single_per_call": t_fold_per_call.to_string(),
                    "t_exact_per_call": t_exact_per_call.to_string(),
                    "rotations_per_call": rot_per_call.to_string(),
                    "ancilla_used": anc_used,
                    "error_units_2_128": "0"
                });
                part["reference"]["provider"] = ev.clone();
                step_evidence[role] = ev;
            }
        }
    }

    let anc_q = u64::from(any_ancilla);
    if anc_q > 0 {
        let regs = integer(&ledger["registers"])?;
        let cursor = integer(&ledger["Q_disjoint"])?;
        let end = cursor.checked_add(anc_q).ok_or("transform_workspace")?;
        ledger["disjoint_half_open"]["provider_ancilla"] = json!([cursor, end]);
        let new_live = integer(&ledger["live_extra"])? + anc_q;
        let new_q_live = regs + new_live;
        let final_dis = if new_q_live > end {
            ledger["disjoint_half_open"]["provider_workspace"] = json!([end, new_q_live]);
            new_q_live
        } else {
            end
        };
        ledger["live_extra"] = json!(new_live);
        ledger["Q_live"] = json!(new_q_live);
        ledger["Q_disjoint"] = json!(final_dis);
        ledger["disjoint_extra"] = json!(final_dis - regs);
    }

    Ok(json!({
        "provider_key": provider_spec.key,
        "provider_id": provider_spec.provider_id,
        "implementation_rev": provider_spec.implementation_rev,
        "ancilla_used": anc_q,
        "error_units_2_128": "0",
        "steps": step_evidence
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    // G1: an overlay that would remove more than was charged is an error,
    // never a silent clamp to the charge.
    #[test]
    fn census_above_charge_is_an_error() {
        assert_eq!(take(5u64, 7u64), Ok(5));
        assert_eq!(take(7u64, 7u64), Ok(7));
        assert_eq!(take(8u64, 7u64), Err("overlay_census_exceeds_charge"));
        assert_eq!(take_nat(Nat::from(3u8), &Nat::from(3u8)), Ok(Nat::from(3u8)));
        assert_eq!(
            take_nat(Nat::from(4u8), &Nat::from(3u8)),
            Err("overlay_census_exceeds_charge")
        );
    }

    // The three-operand census row: the same product width with one more
    // operand has a product half as large (|P| <= 2^(bits - operands)), so
    // its rounding never needs more rows; one width cannot carry two bounds.
    #[test]
    fn cma_shape_triple_bound() {
        let pair = CmaShape::pair(69, 69, 100).unwrap();
        let triple = CmaShape { widths: [46, 46, 46], operands: 3, count: 100 };
        assert_eq!((pair.bits(), pair.drop()), (138, 0));
        assert_eq!((triple.bits(), triple.drop()), (138, 1));
        let (p, ..) = optimize_cma_shapes(&[pair], false, "1e-3").unwrap();
        let (t, ..) = optimize_cma_shapes(&[triple], false, "1e-3").unwrap();
        assert!(t.ands <= p.ands);
        assert_eq!(optimize_cma_shapes(&[pair, triple], true, "1e-3").err(), Some("leaf_selector"));
    }

    const FIXED: &str = "abababababababababababababababababababababababababababababababab";

    /// One uncontrolled product part with `rotations` leaf sites, priced through the same
    /// overlay function every compose call uses.
    fn price_leaf(leaf: &Value, rotations: u64) -> Result<(Value, u64, Value)> {
        let spec = LeafSpec::parse(leaf)?;
        let part = json!({
            "role": "product", "count": 1, "base_T": "1000",
            "rotations": rotations.to_string(),
            "per_call": {"base_T": "1000", "rotations": rotations.to_string()},
            "phase_extra": 10,
            "reference": {"kernel": "standalone_product", "xw": 4, "zw": 4, "controlled": false}
        });
        let mut ledger = json!({
            "registers": 0, "live_extra": 10, "Q_live": 10, "Q_disjoint": 10, "disjoint_extra": 10,
            "disjoint_half_open": {"product": [0, 10]}, "parts": [part], "evidence": {}
        });
        let roles = json!({"product": {}});
        let (ev, ppb) =
            apply_primitive_and_leaf(&roles, &mut ledger, None, Some(&spec), 5_000_000, 0, 0, u64::MAX)?;
        Ok((ev.ok_or("leaf_not_offered")?, ppb, ledger))
    }

    fn leaf(extra: Value) -> Value {
        let mut l = json!({"form": "load_free_leaf_p", "catalyst_bits": 20, "mixed_rounding": true});
        for (k, v) in extra.as_object().unwrap() {
            l[k] = v.clone();
        }
        l
    }

    #[test]
    fn default_seed_policy_is_fresh_and_byte_identical() {
        // No seed_policy key and an explicit fresh policy give the same bytes everywhere.
        for base in [json!({"fresh_rng": true}), json!({"mixed_rounding": false, "fresh_rng": true})] {
            let plain = leaf(base.clone());
            let mut explicit = plain.clone();
            explicit["seed_policy"] = json!({"kind": "fresh_per_site_shot"});
            let a = price_leaf(&plain, 2).unwrap();
            let b = price_leaf(&explicit, 2).unwrap();
            assert_eq!(serde_json::to_vec(&a.0).unwrap(), serde_json::to_vec(&b.0).unwrap());
            assert_eq!(a.1, b.1);
            assert_eq!(serde_json::to_vec(&a.2).unwrap(), serde_json::to_vec(&b.2).unwrap());
            assert!(a.0.get("seed_policy").is_none());
            assert_eq!(
                LeafSpec::parse(&plain).unwrap().describe(),
                LeafSpec::parse(&explicit).unwrap().describe()
            );
        }
        // The fresh mixed item is the quadratic 2 * 5 / 2^40, rounded up once to 10^-60.
        let (ev, _, _) = price_leaf(&leaf(json!({"fresh_rng": true})), 2).unwrap();
        let den = Nat::one() << 40usize;
        let want = (Nat::from(10u32) * units60_scale() + &den - 1u32) / &den;
        assert_eq!(ev["rounding_units60"], json!(want.to_string()));
    }

    #[test]
    fn shared_draw_prices_at_deterministic_bound() {
        // Two load_free sites read one committed draw: the item is 2 * pi / 2^b (linear).
        let fresh = price_leaf(&leaf(json!({"fresh_rng": true})), 2).unwrap();
        let shared =
            price_leaf(&leaf(json!({"seed_policy": {"kind": "fixed", "commitment": FIXED}})), 2).unwrap();
        let den = pi_up_den() << 20usize;
        let linear = (pi_up_num() * 2u32 * units60_scale() + &den - 1u32) / &den;
        assert_eq!(shared.0["rounding_units60"], json!(linear.to_string()));
        assert_ne!(shared.0["rounding_units60"], fresh.0["rounding_units60"]);
        assert_eq!(shared.0["seed_policy"], "fixed");
        assert_eq!(shared.0["seed_commitment"], FIXED);
        assert_eq!(shared.0["rounding_bound"], "linear_deterministic");
        // T is unchanged: same circuit, same sites, same parts.
        assert_eq!(shared.0["phase_T"], fresh.0["phase_T"]);
        assert_eq!(shared.0["t_per_site"], fresh.0["t_per_site"]);
        assert_eq!(shared.2["parts"], fresh.2["parts"]);
        // A fixed seed is deterministic, so its rounding is a bound.
        assert_eq!(shared.0["cost_basis"], "BOUND");
        // Under a fixed seed fresh_rng may be false (it is), but never true.
        assert!(price_leaf(
            &leaf(json!({"fresh_rng": false, "seed_policy": {"kind": "fixed", "commitment": FIXED}})),
            2
        )
        .is_ok());
        assert_eq!(
            price_leaf(&leaf(json!({"fresh_rng": true, "seed_policy": {"kind": "fixed", "commitment": FIXED}})), 2)
                .unwrap_err(),
            "leaf_selector"
        );
        // Stale draws without a fixed seed stay refused.
        assert_eq!(price_leaf(&leaf(json!({"fresh_rng": false})), 2).unwrap_err(), "seed_not_fresh");
        // Malformed policies are selector errors.
        for bad in [json!("fixed"), json!({"kind": "fixed"}), json!({"kind": "fixed", "commitment": "AB"}),
                    json!({"kind": "fresh_per_site_shot", "commitment": FIXED}), json!({"kind": "lottery"})] {
            assert_eq!(price_leaf(&leaf(json!({"seed_policy": bad})), 2).unwrap_err(), "leaf_selector");
        }
    }

    #[test]
    fn rng_stream_id_alone_stays_model() {
        let (ev, _, _) =
            price_leaf(&leaf(json!({"fresh_rng": true, "rng_stream_id": "sha256:fresh-stream-001"})), 2).unwrap();
        assert_eq!(ev["cost_basis"], "MODEL");
        assert_eq!(ev["rng_stream_id"], "sha256:fresh-stream-001");
        let (ev, _, _) = price_leaf(&leaf(json!({"fresh_rng": true})), 2).unwrap();
        assert_eq!(ev["cost_basis"], "MODEL");
        let (ev, _, _) = price_leaf(&leaf(json!({"mixed_rounding": false, "fresh_rng": true})), 2).unwrap();
        assert_eq!(ev["cost_basis"], "BOUND");
    }

    #[test]
    fn far_threshold_16384_rounds_no_saturation() {
        for rounds in [32_767u64, 32_768] {
            let original_rotations = rounds * (16_384 + 16_683);
            let eps = 0.005 / original_rotations as f64;
            for cap in 4..=32 {
                let far = far_threshold(eps, cap);
                assert!(far.is_some_and(|v| v < (1u128 << 62)), "cap={cap} far={far:?}");
            }
        }
    }
}
