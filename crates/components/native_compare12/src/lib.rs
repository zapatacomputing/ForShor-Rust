//! I1 compose -> odd-modulus HRS-PP-hybrid, logical census before synthesis.
//! Reference: forshor-submissions 2ed81b01373a31d4f99a0c651d68d4dfb4b669f2,
//! evaluation/export_v2/{hybrid_census.expected_sites,core_ops,pool_need,
//! static_layout; hybrid_row_census; internal-borrow child accounting}.
//! Mixed kernels assume the same exact PP interfaces and restored workspaces.
//! No transfer of the benchmark's order-finding or minimum-workspace claims.
#![forbid(unsafe_code)]

use native_assembly::{
    plan::{body, Comparator},
    Products, Readout, ReadoutMulti, Tail,
};
use num_bigint::BigUint;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, String>;

/// Closed schema. An HRS request asserts an odd modulus (v=0). The caller
/// must enforce this when binding a concrete modulus; widths alone cannot.
/// Optional `cuts`: nonempty subset of wide/carry/accum/low, each mapped
/// to {"cut":"truncated","t":positive_integer}. No cut on scaled -M.
pub fn validate(choices: &Value) -> Result<()> {
    parse(choices).map(drop)
}

fn parse(choices: &Value) -> Result<BTreeMap<&'static str, u64>> {
    let fields = choices.as_object().ok_or("expected HRS object")?;
    if choices["kind"] != "hrs"
        || fields
            .keys()
            .any(|k| !matches!(k.as_str(), "kind" | "step3" | "cuts"))
        || fields
            .get("step3")
            .is_some_and(|s| s != "flag_carry" && s != "borrowed_helper")
    {
        return Err("expected kind=hrs, optional step3=borrowed_helper|flag_carry and cuts".into());
    }
    let mut cuts = BTreeMap::new();
    if let Some(input) = fields.get("cuts") {
        let entries = input
            .as_object()
            .filter(|m| !m.is_empty())
            .ok_or("expected nonempty HRS cuts")?;
        for (key, value) in entries {
            let slot = match key.as_str() {
                "wide" => "cmpWide",
                "carry" => "cmpCarry",
                "accum" => "cmpAccum",
                "low" => "cmpLow",
                _ => return Err(format!("unsupported HRS cut member: {key}")),
            };
            if value.as_object().is_none_or(|obj| obj.len() != 2) || value["cut"] != "truncated" {
                return Err(format!("{key}: expected truncated CT with t"));
            }
            let t = value["t"]
                .as_u64()
                .filter(|&t| t > 0)
                .ok_or("expected positive HRS cutoff")?;
            cuts.insert(slot, t);
        }
    }
    Ok(cuts)
}

fn add(a: u64, b: u64) -> Result<u64> {
    a.checked_add(b)
        .ok_or_else(|| "HRS workspace overflow".into())
}

// A primitive returns u64. At most 2^20 products per CT or split, <32
// calls per round and <=2^20 rounds, so all extended sums fit u128.
#[derive(Clone, Copy, Default)]
struct Unit {
    base: u128,
    rotations: u128,
    pool: [u64; 2],
    peak: u64,
}

impl Unit {
    fn include(&mut self, other: Unit, copies: u64) {
        self.base += other.base * u128::from(copies);
        self.rotations += other.rotations * u128::from(copies);
        for (width, need) in self.pool.iter_mut().zip(other.pool) {
            *width = (*width).max(need);
        }
        self.peak = self.peak.max(other.peak);
    }

    fn costs(self) -> Value {
        json!({"base_T":self.base.to_string(),"rotations":self.rotations.to_string()})
    }
}

// x and z are always the #397 *grown* dimensions, including both sign bits.
fn product(kernel: &mut Products, x: u64, z: u64, controlled: bool) -> Result<Unit> {
    if kernel.internal() {
        // HRS uses one unsigned AF rectangle, not scratch's strip. Restore
        // CP/CCP compensation for each non-sign partner bit.
        let (a, b) = (x - 1, z - 1);
        let signed = kernel.signed(a, b, controlled)?;
        let correction = u128::from(a + b - 2);
        let (t, r) = if controlled { (8, 5) } else { (0, 3) };
        return Ok(Unit {
            base: u128::from(signed.base) + t * correction,
            rotations: u128::from(signed.rotations) + r * correction,
            ..Unit::default()
        });
    }
    let row = kernel.signed(x, z, controlled)?;
    Ok(Unit {
        base: row.base.into(),
        rotations: row.rotations.into(),
        pool: [add(1, row.reserve[0])?, add(1, row.reserve[1])?],
        peak: add(2, row.peak)?,
    })
}

// CT and scaled CT (-M, M odd) walk the same unbalanced tree. Memoization
// is local to a role and cutoff so equal widths don't share different costs.
fn transform(
    kernel: &mut Products,
    width: u64,
    t: u64,
    cache: &mut BTreeMap<u64, Unit>,
) -> Result<Unit> {
    if width < 2 {
        return Ok(Unit::default());
    }
    if let Some(unit) = cache.get(&width) {
        return Ok(*unit);
    }
    let lo = width / 2;
    let hi = width - lo;
    // Truncate just the twiddle, never the recursive transforms themselves.
    let mut unit = product(kernel, lo.min(t) + 1, hi.min(t) + 1, false)?;
    unit.include(transform(kernel, lo, t, cache)?, 1);
    unit.include(transform(kernel, hi, t, cache)?, 1);
    cache.insert(width, unit);
    Ok(unit)
}

struct Site {
    slot: &'static str,
    role: &'static str,
    copies: u64,
    x: u64,
    z: u64,
    controlled: bool,
    unit: Unit,
    placement: Value,
    cut: Option<u64>,
}

impl Site {
    // Reference placement layout. Only
    // grow roots R1/R2/R5 and P4ab can balance. Both sign bits are already
    // included in the needs. Test the wide operand first, even when it is Z.
    fn balance(&mut self, kernel: &mut Products, pools: [u64; 2]) -> Result<()> {
        let (x, z) = (self.x, self.z);
        if self.z == 0 || self.slot == "site3" || x == z || !kernel.grow() {
            return Ok(());
        }
        let (wide, narrow) = (x.max(z), x.min(z));
        let (copies, side, pad) = if 2 * wide <= 3 * narrow {
            (1, wide, 0)
        } else {
            let copies = wide.div_ceil(narrow);
            let low = narrow - 1;
            let top = wide - (copies - 1) * low;
            let side = narrow.max(top);
            (copies, side, side - low.min(top))
        };
        let square = product(kernel, side, side, self.controlled)?;
        let mut needs = [
            add(square.pool[0], pad)?,
            add(square.pool[1], side - narrow)?,
        ];
        if x < z {
            needs.swap(0, 1);
        }
        let fits = needs[0] <= pools[0] && needs[1] <= pools[1];
        let nominal = add(square.peak, pad + side - narrow)?;
        self.placement = json!({"side":side,"copies":copies,"required":needs,
            "wide_first":if x>z {"x"} else {"z"},"split_taken":fits,
            "rectangle_peak":self.unit.peak,"nominal_peak":nominal});
        if fits {
            self.unit.base = square.base * u128::from(copies);
            self.unit.rotations = square.rotations * u128::from(copies);
            self.unit.peak = nominal;
        }
        // G1 correction: a rejected split cannot hide the rectangle's peak.
        self.unit.peak = self.unit.peak.max(nominal);
        Ok(())
    }

    fn evidence(&self, kernel: &Value) -> Value {
        let template = match (self.slot, self.z, self.controlled) {
            ("cmpLowM", _, _) => "scaled_qft",
            (_, 0, _) => "qft",
            (_, _, true) => "cphase_product",
            _ => "phase_product",
        };
        let mut row = json!({"slot":self.slot,"role":self.role,"per_round":self.copies,
            "template":template,"xw":self.x,"zw":self.z,"controlled":self.controlled,
            "per_call":self.unit.costs(),"phase_extra":self.unit.peak,
            "plain_pool_need":self.unit.pool,"balanced_candidate":self.placement});
        if let Some(t) = self.cut {
            row["template"] = json!("approx_qft");
            row["t"] = json!(t);
        }
        if kernel["overflow"] == "shave" && self.z != 0 {
            row["af_unsigned"] = json!([self.x - 1, self.z - 1]);
        }
        row
    }
}

// One checked program for all aliases, independent caches for each job.
struct Kernels {
    slots: BTreeMap<&'static str, usize>,
    programs: Vec<Products>,
}
impl Kernels {
    fn prepare(roles: &Value, shape: Comparator) -> Result<Self> {
        let mut ids = Vec::new();
        let mut slots = BTreeMap::new();
        let mut programs = Vec::new();
        for node in body(shape) {
            if slots.contains_key(node.role) {
                continue;
            }
            let request = roles.get(node.role).ok_or("missing HRS role")?;
            let id = match ids.iter().position(|p| *p == request) {
                Some(id) => id,
                None => {
                    ids.push(request);
                    programs.push(Products::new(request)?);
                    programs.len() - 1
                }
            };
            slots.insert(node.role, id);
        }
        Ok(Self { slots, programs })
    }
    fn get(&mut self, role: &str) -> &mut Products {
        &mut self.programs[self.slots[role]]
    }
}

fn core(kernels: &mut Kernels, n: u64, w: u64, shape: Comparator) -> Result<(Vec<Site>, [u64; 2])> {
    let mut sites = Vec::new();
    let mut cache = BTreeMap::new();
    // Grouped by #397 slot, adjoints included. Equal-sized R2 and P4ab
    // have different angles and independently selected implementations.
    let mut plain = Unit::default();
    for node in body(shape) {
        let (x, z) = node.widths(n, w);
        let (slot, role, copies, controlled) = (node.slot, node.role, node.copies, node.controlled);
        let kernel = kernels.get(role);
        let unit = if z == 0 {
            transform(kernel, x, u64::MAX, cache.entry(role).or_default())?
        } else {
            product(kernel, x, z, controlled)?
        };
        plain.include(unit, copies);
        sites.push(Site {
            slot,
            role,
            copies,
            x,
            z,
            controlled,
            unit,
            placement: Value::Null,
            cut: None,
        });
    }
    for site in &mut sites {
        site.balance(kernels.get(site.role), plain.pool)?;
    }
    Ok((sites, plain.pool))
}

// #397 comparator_overlay.ct_tail, in turns scaled by 2^bits. Expanding
// (2^l-1)(2^r-1) minus its retained high product cancels both 2^n terms.
// This needs only shifts even for a million-bit width.
fn ct_tail(width: u64, t: u64, bits: u64) -> BigUint {
    let pow = |n: u64| BigUint::from(1u32) << n;
    let mut tail = BigUint::default();
    let mut nodes = BTreeMap::from([(width, 1u64)]);
    while let Some((n, copies)) = nodes.pop_last() {
        let (l, r) = (n / 2, n.div_ceil(2));
        if r <= t {
            continue;
        }
        let (a, b) = (l.min(t), r.min(t));
        let dropped = pow(n - a) + pow(n - b) + 1u32 - (pow(l) + pow(r) + pow(n - a - b));
        tail += (dropped << (bits - n)) * copies;
        *nodes.entry(l).or_default() += copies;
        *nodes.entry(r).or_default() += copies;
    }
    tail
}

// #397 hybrid_census.pool_need retains the *exact* pools and placements.
// A narrower crossing can need more reserve at a policy threshold. Check
// it against those pools instead of silently expanding or rebalancing.
fn truncate(
    sites: &mut [Site],
    kernel: &mut Products,
    pools: [u64; 2],
    cuts: &BTreeMap<&str, u64>,
    rounds: u64,
) -> Result<(u64, String)> {
    let bits = sites
        .iter()
        .filter(|s| cuts.contains_key(s.slot))
        .map(|s| s.x)
        .max()
        .ok_or("missing cut site")?;
    let denominator = BigUint::from(7u32) << bits;
    let mut allowance = BigUint::default();
    for site in sites {
        let Some(&t) = cuts.get(site.slot) else {
            continue;
        };
        if t < site.x.div_ceil(2) {
            site.unit = transform(kernel, site.x, t, &mut BTreeMap::new())?;
            if site.unit.pool[0] > pools[0] || site.unit.pool[1] > pools[1] {
                return Err(format!(
                    "{}: truncated CT exceeds exact HRS pools",
                    site.slot
                ));
            }
            // ctBound caps each transform at two before multiplicity. The
            // common denominator makes the final ppb ceiling the only round.
            let per_call = (ct_tail(site.x, t, bits) * 44u32).min(&denominator * 2u32);
            allowance += per_call * site.copies;
        }
        site.cut = Some(t);
    }
    let total = allowance * rounds;
    // The same bound in units of 10^-60, rounded up once (exact when it divides).
    let units60 = ((&total * BigUint::from(10u32).pow(60) + &denominator - 1u32) / &denominator).to_string();
    let ppb = (total * 1_000_000_000u32 + &denominator - 1u32) / denominator;
    let ppb = u64::try_from(ppb).map_err(|_| "HRS omission allowance overflow".to_string())?;
    Ok((ppb, units60))
}

fn part(role: &str, count: u64, unit: Unit, reference: Value) -> Value {
    let mut total = Unit::default();
    total.include(unit, count);
    json!({"role":role,"count":count,"base_T":total.base.to_string(),
        "rotations":total.rotations.to_string(),"phase_extra":unit.peak,
        "per_call":unit.costs(),"reference":reference})
}

fn fold_role(
    role: &str,
    roles: &Value,
    sites: &[Site],
    n: u64,
    rounds: u64,
    gradients: u64,
) -> Result<Value> {
    if role == "own" {
        // Two Toffolis. Each odd gradient has two Clifford orders, one T
        // order and n-1 general rotations. Its synthesis uses the own role.
        let shell = Unit {
            base: (8 + gradients).into(),
            rotations: ((n - 1) * gradients).into(),
            peak: 1,
            ..Unit::default()
        };
        return Ok(part(
            role,
            rounds,
            shell,
            json!({"kernel":"hrs_shell","toffolis":2,
            "gradient_width":n+2,"gradients":gradients,"odd_modulus":true}),
        ));
    }
    // Exactly one price owner per I1 role. A scratch call now means one
    // comparator bundle, excluding the separately billed P4ab and shell.
    let copies = match role {
        "step4" => 4,
        "data" | "work" => 2,
        _ => 1,
    };
    let mut unit = Unit::default();
    let mut members = vec![];
    for site in sites.iter().filter(|s| s.role == role) {
        unit.include(site.unit, site.copies);
        members.push(site.slot);
    }
    if members.is_empty() || unit.base % copies != 0 || unit.rotations % copies != 0 {
        return Err("invalid HRS role aggregation".into());
    }
    unit.base /= copies;
    unit.rotations /= copies;
    let request = &roles[role];
    let kernel = if request == "leaf" {
        "unbalanced_terminal"
    } else if request["overflow"] == "shave" {
        "internal_borrow"
    } else {
        "grow"
    };
    let mut reference = json!({"kernel":kernel,"hrs_slots":members});
    if request != "leaf" {
        let data = serde_json::to_vec(request).map_err(|e| e.to_string())?;
        reference["request_sha256"] = json!(format!("{:x}", Sha256::digest(data)));
    }
    if roles[role]["overflow"] == "shave" {
        reference["lowering"] = json!("unsigned_af_rectangles");
    }
    if let Some(site) = sites.iter().find(|s| s.role == role && role != "scratch") {
        reference["xw"] = json!(site.x);
        reference["zw"] = json!(site.z);
        reference["controlled"] = json!(site.controlled);
    }
    Ok(part(role, rounds * copies as u64, unit, reference))
}

/// Lower only the chosen comparator body. No precomputed scratch ledger is an input.
pub fn assemble(
    roles: &Value,
    choices: &Value,
    n: u64,
    work: u64,
    rounds: u64,
    tail: Tail,
) -> Result<Value> {
    let cuts = parse(choices)?;
    if n < 2
        || work <= n
        || !(1..=1 << 20).contains(&rounds)
        || u128::from(n) + u128::from(work) + 4 > 1 << 20
    {
        return Err(
            "HRS requires I1 widths: 2 <= n < work; n+work+4, rounds <= 2^20; rounds positive"
                .into(),
        );
    }
    let measured = tail == Tail::Feedback;
    let readout = Readout::bind(roles, rounds, tail)?;
    let step3 = choices
        .get("step3")
        .and_then(Value::as_str)
        .unwrap_or("borrowed_helper");
    let gradients = if step3 == "flag_carry" { 1 } else { 2 };
    let shape = if gradients == 1 {
        Comparator::FlagCarry
    } else {
        Comparator::Helper
    };
    let mut kernels = Kernels::prepare(roles, shape)?;
    let (mut sites, pools) = core(&mut kernels, n, work, shape)?;
    // Cuts reuse the capacities on which the product placement decisions
    // were made. Record the uncropped per-owner demand for each role.
    let mut demands = json!({"pool_x":{},"pool_z":{},"exponent":{}});
    for site in &sites {
        for (j, owner) in ["pool_x", "pool_z"].iter().enumerate() {
            let previous = demands[*owner][site.role].as_u64().unwrap_or(0);
            demands[*owner][site.role] = json!(previous.max(site.unit.pool[j]));
        }
    }
    let omission = if cuts.is_empty() {
        None
    } else {
        Some(truncate(
            &mut sites,
            kernels.get("scratch"),
            pools,
            &cuts,
            rounds,
        )?)
    };
    let mut parts = Vec::new();
    for role in [
        "step1", "step5", "step2", "step4", "data", "work", "scratch", "own",
    ] {
        parts.push(fold_role(role, roles, &sites, n, rounds, gradients)?);
    }
    demands["exponent"]["exponent"] = json!(readout.capacity());
    let mut result = readout.finish(
        parts,
        &[
            ("data", n + 1),
            ("work", work),
            ("flag", 1),
            ("step4_helper", 1),
        ],
        &[
            ("pool_x", "pool_x", pools[0], 2),
            ("pool_z", "pool_z", pools[1], 1),
        ],
        0,
    )?;
    let rows: Vec<_> = sites.iter().map(|s| s.evidence(&roles[s.role])).collect();
    result["evidence"] = json!({"kind":"hrs","step3":step3,"valuation":0,"odd_modulus_required":true,"reserve_claims":demands,"compiled_body_kernels":kernels.programs.len(),
        "reference":"forshor-submissions@2ed81b01 hybrid_census.expected_sites/core_ops; shave_provider.hybrid_row_census",
        "scope":"Exact CT, scaled -M route A. Serial restored kernels; conditional logical census only. No synthesis ancilla or success theorem.",
        "dead_roles":[],"removed":["scratch register","scratch transforms","old step4 products","add/negate shell"],
        "rebound":{"scratch":"P3 and all cmp* transforms per round","step4":"four P4ab products per round","own":"two Toffolis and odd gradients per round"},
        "core_ops_per_round":{"H":2*work,"X":5,"CNOT":if step3=="flag_carry" {0} else {2},
            "Toffoli":2,"phase_gradient":[{"n":n+2,"calls":gradients}]},
        "placement":"Grow roots and P4ab use exact core X/Z pool guards. P3, CT, leaf and unsigned AF are unbalanced.",
        "allocation":"Data includes carry; separate flag and helper. Static pool floors (2,1), isolated exponent reserve, >=1 serial temporary; live includes nominal and selected peaks.",
        "sites":rows,"rounds":rounds,"measured":measured,"external_iqft":tail==Tail::External});
    if let Some((ppb, units60)) = omission {
        let evidence = &mut result["evidence"];
        evidence["scope"] = json!("Truncated comparator CT only; scaled -M exact route A. Serial restored kernels; conditional logical census only. No synthesis ancilla or success theorem.");
        evidence["cuts"] = choices["cuts"].clone();
        evidence["error_role"] = json!("scratch");
        evidence["error_ppb_ceil"] = json!(ppb);
        evidence["error_units60"] = json!(units60);
        evidence["omission"] = json!({
            "reference":"#397 comparator_overlay.ct_bound/cmp_allowance",
            "metric":"Operator norm: ceil(1e9 * rounds * sum(per_round * min(2, 44/7 * ctTail(width,t))))",
            "scenario":"Odd modulus, aligned reference on normalized joint inputs. Add once per branch to synthesis and other independent losses before the joint limit; take the worst branch. No overlapping comparator approximations.",
            "below_one_before_other_losses":ppb < 1_000_000_000u64,
            "pools":"Exact HRS placement and capacities retained; selected twiddles must fit."
        });
    }
    Ok(result)
}

/// Multi-register HRS-PP-hybrid assembly scaling all 13 HRS body sites by `M = sum(widths)`
/// and supporting coherent `⊗_j IQFT_{m_j}` or sequential/interleaved semiclassical readout.
pub fn assemble_multi(
    roles: &Value,
    choices: &Value,
    n: u64,
    work: u64,
    spec: &forshor_schema::ExponentSpec,
    tail: Tail,
) -> Result<Value> {
    let cuts = parse(choices)?;
    let rounds = spec.total_rounds();
    if n < 2
        || work <= n
        || !(1..=1 << 20).contains(&rounds)
        || u128::from(n) + u128::from(work) + 4 > 1 << 20
    {
        return Err("HRS requires 2 <= n < work; n+work+4, total_rounds <= 2^20; total_rounds positive".into());
    }
    let measured = tail == Tail::Feedback;
    let readout = ReadoutMulti::bind(roles, spec, tail)?;
    let step3 = choices
        .get("step3")
        .and_then(Value::as_str)
        .unwrap_or("borrowed_helper");
    let gradients = if step3 == "flag_carry" { 1 } else { 2 };
    let shape = if gradients == 1 {
        Comparator::FlagCarry
    } else {
        Comparator::Helper
    };
    let mut kernels = Kernels::prepare(roles, shape)?;
    let (mut sites, pools) = core(&mut kernels, n, work, shape)?;
    let mut demands = json!({"pool_x": {}, "pool_z": {}, "exponent": {}});
    for site in &sites {
        for (j, owner) in ["pool_x", "pool_z"].iter().enumerate() {
            let previous = demands[*owner][site.role].as_u64().unwrap_or(0);
            demands[*owner][site.role] = json!(previous.max(site.unit.pool[j]));
        }
    }
    let omission = if cuts.is_empty() {
        None
    } else {
        Some(truncate(&mut sites, kernels.get("scratch"), pools, &cuts, rounds)?)
    };
    let mut parts = Vec::new();
    for role in ["step1", "step5", "step2", "step4", "data", "work", "scratch", "own"] {
        parts.push(fold_role(role, roles, &sites, n, rounds, gradients)?);
    }
    if measured || spec.num_registers() == 1 {
        demands["exponent"]["exponent"] = json!(readout.capacities().first().copied().unwrap_or(0));
    } else {
        for (j, &cap) in readout.capacities().iter().enumerate() {
            let k = format!("exponent_{j}");
            demands[&k] = json!({ k.clone(): cap });
        }
        demands.as_object_mut().unwrap().remove("exponent");
    }
    let mut result = readout.finish(
        parts,
        &[
            ("data", n + 1),
            ("work", work),
            ("flag", 1),
            ("step4_helper", 1),
        ],
        &[
            ("pool_x", "pool_x", pools[0], 2),
            ("pool_z", "pool_z", pools[1], 1),
        ],
        0,
        spec,
    )?;
    let rows: Vec<_> = sites.iter().map(|s| s.evidence(&roles[s.role])).collect();
    result["evidence"] = json!({
        "kind": "hrs",
        "step3": step3,
        "valuation": 0,
        "odd_modulus_required": true,
        "reserve_claims": demands,
        "compiled_body_kernels": kernels.programs.len(),
        "reference": "forshor-submissions@2ed81b01 hybrid_census.expected_sites/core_ops; shave_provider.hybrid_row_census",
        "scope": "Exact CT, scaled -M route A (multi-register). Serial restored kernels; conditional logical census only.",
        "core_ops_per_round": {
            "H": 2 * work, "X": 5, "CNOT": if step3 == "flag_carry" { 0 } else { 2 },
            "Toffoli": 2, "phase_gradient": [{"n": n + 2, "calls": gradients}]
        },
        "sites": rows,
        "rounds": rounds,
        "exponents": spec.widths,
        "measured": measured,
        "external_iqft": tail == Tail::External,
        "exponent_spec": spec.to_manifest(),
    });
    if let Some((ppb, units60)) = omission {
        let evidence = &mut result["evidence"];
        evidence["scope"] = json!("Truncated comparator CT only; scaled -M exact route A (multi-register). Serial restored kernels; conditional logical census only.");
        evidence["cuts"] = choices["cuts"].clone();
        evidence["error_role"] = json!("scratch");
        evidence["error_ppb_ceil"] = json!(ppb);
        evidence["error_units60"] = json!(units60);
        evidence["omission"] = json!({
            "reference": "#397 comparator_overlay.ct_bound/cmp_allowance",
            "metric": "Operator norm: ceil(1e9 * total_rounds * sum(per_round * min(2, 44/7 * ctTail(width,t))))",
            "below_one_before_other_losses": ppb < 1_000_000_000u64,
            "pools": "Exact HRS placement and capacities retained; selected twiddles must fit."
        });
    }
    Ok(result)
}
