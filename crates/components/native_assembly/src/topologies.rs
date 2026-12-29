//! Assemblers for `quotient_stream` and `split_step_compare` multiplier topologies,
//! shared by the modular providers and the out-of-geometry fallback.

use super::{own_cost, quotient_census, template_gidney, Tail};
use forshor_schema::ExponentSpec;
use native_driver12::{parse as decode_driver, transforms::Scale, Choice};
use native_j5param::walk::Walk as ShaveWalk;
use native_param::{
    product::{negate_qubits, Engine, Route, Summary},
    table::{self, Table},
};
use num_bigint::{BigInt, BigUint as Nat};
use num_traits::{One, ToPrimitive, Zero};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub type TopoResult<T> = std::result::Result<T, &'static str>;

fn canon_bytes(v: &Value) -> Vec<u8> {
    serde_json::to_vec(v).expect("json value serializes")
}

fn sha256_hex(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}

fn small(n: &Nat) -> TopoResult<u64> {
    n.to_u64().ok_or("assembly_geometry_or_count_limit")
}

fn is_ptp(req: &Value) -> bool {
    req.get("mode").and_then(Value::as_str) == Some("PhaseTripleProduct")
}

fn module_leaf_overlay(req: &Value) -> Option<&str> {
    match req.get("leaf_method").and_then(Value::as_str) {
        Some(m @ ("uniform" | "catalytic-b2" | "catalyticB2" | "cma")) => Some(m),
        _ => None,
    }
}

fn strip_leaf_overlay(req: &Value) -> Value {
    if !req.is_object() {
        return req.clone();
    }
    let mut clean = req.clone();
    if let Some(obj) = clean.as_object_mut() {
        if module_leaf_overlay(req).is_some() {
            obj.remove("leaf_method");
            obj.remove("max_error");
            obj.remove("max_leaf_bits");
            obj.remove("rest");
        }
    }
    clean
}

fn signed_terminal(request: &Value) -> bool {
    request["terminal"] == true
        && request["leaf_method"] == "signed"
        && request.as_object().is_some_and(|o| o.len() == 2)
}

#[derive(Clone, Default)]
struct ArithDelta {
    count: u64,
    removed: u64,
    replacement: u64,
    serial: u64,
    peak: u64,
    active_bands: BTreeSet<usize>,
}

impl ArithDelta {
    fn include(&mut self, other: Self, copies: u64) -> TopoResult<()> {
        if copies == 0 {
            return Ok(());
        }
        let add = |a: u64, b: u64| {
            b.checked_mul(copies)
                .and_then(|v| a.checked_add(v))
                .ok_or("assembly_geometry_or_count_limit")
        };
        self.count = add(self.count, other.count)?;
        self.removed = add(self.removed, other.removed)?;
        self.replacement = add(self.replacement, other.replacement)?;
        self.serial = self.serial.max(other.serial);
        self.peak = self.peak.max(other.peak);
        self.active_bands.extend(other.active_bands);
        Ok(())
    }
}

struct GrowChoices {
    signed: bool,
    scratch: bool,
    sliced: bool,
    shifts: Vec<Vec<u64>>,
    bands: HashMap<(u64, u64), ArithDelta>,
}

impl GrowChoices {
    fn new(request: &Value, signed: bool) -> TopoResult<Self> {
        let scratch = request["scratch_negation"] == true;
        let sliced = request["sliced_add"] == true;
        if scratch && sliced {
            return Err("invalid_or_unsupported_kernel");
        }
        let mut shifts = Vec::new();
        if sliced {
            for band in request["bands"]
                .as_array()
                .ok_or("invalid_or_unsupported_kernel")?
            {
                let mut entries = Vec::new();
                for op in band["ops"]
                    .as_array()
                    .ok_or("invalid_or_unsupported_kernel")?
                {
                    if op.get(0) == Some(&json!(3)) {
                        entries.push(op[4].as_u64().ok_or("invalid_or_unsupported_kernel")?);
                    }
                }
                shifts.push(entries);
            }
        }
        Ok(Self {
            signed,
            scratch,
            sliced,
            shifts,
            bands: HashMap::new(),
        })
    }

    fn product(
        &mut self,
        tables: &[Table],
        route: &Route,
        x: u64,
        z: u64,
        depth: usize,
    ) -> TopoResult<ArithDelta> {
        if depth > 64 {
            return Err("assembly_geometry_or_count_limit");
        }
        let width = x.max(z);
        let (index, children) = match route {
            Route::Leaf => return Ok(ArithDelta::default()),
            Route::Bands => {
                if let Some(hit) = self.bands.get(&(x, z)) {
                    return Ok(hit.clone());
                }
                let Some(index) = tables.iter().position(|t| t.threshold <= width) else {
                    return Ok(ArithDelta::default());
                };
                (index, None)
            }
            Route::Node(index, children) => (*index, Some(children)),
        };
        let table = &tables[index];
        let (w, narrow) = table.widths(x, z);
        if w >= width {
            return Ok(ArithDelta::default());
        }
        let mut out = ArithDelta::default();
        if self.scratch && table.negates > 0 && w >= 2 {
            out.count = 2 * table.negates;
            out.removed = 4 * out.count * native_param::product::negate(w);
            out.replacement = 4 * out.count * (2 * w - 3);
            out.serial = w + 1;
        } else if self.sliced {
            let shifts = &self.shifts[index];
            out.count = 2 * shifts.len() as u64;
            out.removed = 4 * out.count * (w - 1);
            out.replacement = 8 * shifts
                .iter()
                .map(|s| (w - 1).saturating_sub(*s))
                .sum::<u64>();
        }
        if out.count > 0 {
            out.active_bands.insert(index);
        }
        let neg_q = if table.negates > 0 {
            negate_qubits(w)
        } else {
            0
        };
        out.peak = out.serial.max(u64::from(table.adds > 0)).max(neg_q);
        if let Some(children) = children {
            for (child, side) in children.iter().zip(narrow) {
                out.include(self.product(tables, child, side, side, depth + 1)?, 1)?;
            }
        } else {
            out.include(self.product(tables, route, w, w, depth + 1)?, 2 * table.k - 1)?;
        }
        out.peak += 2 * table.k * w - x - z;
        if children.is_none() {
            self.bands.insert((x, z), out.clone());
        }
        Ok(out)
    }
}

struct GrowCensus {
    tables: Vec<Table>,
    root: Route,
    engine: Engine,
    choices: GrowChoices,
}

impl GrowCensus {
    fn new(request: &Value) -> TopoResult<Self> {
        let signed = request.get("leaf_method").and_then(Value::as_str) == Some("signed");
        let mut raw = strip_leaf_overlay(request);
        if let Some(o) = raw.as_object_mut() {
            o.remove("leaf_method");
        }
        let choices = GrowChoices::new(&raw, signed)?;
        raw["scratch_negation"] = json!(false);
        raw["sliced_add"] = json!(false);
        native_param::validate(&raw).map_err(|_| "invalid_or_unsupported_kernel")?;
        let bands = Vec::<table::Band>::deserialize(&raw["bands"])
            .map_err(|_| "invalid_or_unsupported_kernel")?;
        let tables = table::compile(bands).map_err(|_| "invalid_or_unsupported_kernel")?;
        let root = if let Some(tree) = raw.get("tree") {
            let words = Vec::<usize>::deserialize(tree)
                .map_err(|_| "invalid_or_unsupported_kernel")?;
            Route::parse(&mut words.as_slice(), &tables, 0)
                .map_err(|_| "invalid_or_unsupported_kernel")?
        } else {
            Route::Bands
        };
        Ok(Self {
            tables,
            root,
            engine: Engine::for_request(request).map_err(|_| "invalid_or_unsupported_kernel")?,
            choices,
        })
    }

    fn pp(&mut self, x: u64, z: u64) -> TopoResult<Summary> {
        let mut p = self
            .engine
            .product(&self.tables, &self.root, x, z)
            .map_err(|_| "assembly_geometry_or_count_limit")?;
        if self.choices.scratch {
            p.peak = self
                .choices
                .product(&self.tables, &self.root, x, z, 0)?
                .peak;
        }
        Ok(p)
    }
}

fn terminal_cost(x: u64, z: u64, controlled: bool) -> (Nat, Nat) {
    let rotations = Nat::from(x) + z;
    let product = Nat::from(x) * z * 2u32 - x.max(z);
    let mut base = (product + &rotations * 2u32 - 2u32) * 8u32;
    if controlled {
        base += &rotations * 4u32;
    }
    (base, rotations)
}

fn signed_leaf_delta(x: u64, z: u64) -> TopoResult<(Nat, u64)> {
    let (x, z) = (u128::from(x), u128::from(z));
    let saving = 16 * (x + z) - 8 * x.max(z) - 16;
    let extra = (2 * (x + z) + 2 * z + 1).saturating_sub(4 * x.max(z));
    Ok((
        saving.into(),
        u64::try_from(extra).map_err(|_| "assembly_geometry_or_count_limit")?,
    ))
}

fn twiddles(width: u64, mut visit: impl FnMut(u64, u64, u64) -> TopoResult<()>) -> TopoResult<()> {
    if width < 2 {
        return Ok(());
    }
    for depth in 0..(u64::BITS - (width - 1).leading_zeros()) {
        let nodes = 1u64 << depth;
        let (q, r) = (width / nodes, width % nodes);
        for (bits, copies) in [(q, nodes - r), (q + 1, r)] {
            if bits >= 2 && copies != 0 {
                visit(bits / 2 + 1, bits.div_ceil(2) + 1, copies)?;
            }
        }
    }
    Ok(())
}

struct PtpEval {
    base: Nat,
    rotations: Nat,
    reserve: u64,
    peak: u64,
    scratch: u64,
    leaf_width: u64,
    leaves: u64,
}

fn nat_from_val(v: &Value) -> TopoResult<Nat> {
    if let Some(u) = v.as_u64() {
        Ok(Nat::from(u))
    } else if let Some(s) = v.as_str() {
        s.parse::<Nat>().map_err(|_| "assembly_geometry_or_count_limit")
    } else {
        Err("assembly_geometry_or_count_limit")
    }
}

fn eval_ptp(request: &Value, side: u64, controlled: bool) -> TopoResult<PtpEval> {
    let mut clean = strip_leaf_overlay(request);
    let signed = clean.get("leaf_method").and_then(Value::as_str) == Some("signed");
    if let Some(o) = clean.as_object_mut() {
        o.remove("leaf_method");
    }
    let s = side.max(2);
    let rep = native_triple::derive(&clean, s).map_err(|_| "assembly_geometry_or_count_limit")?;
    let mut base = nat_from_val(&rep["base_T"])?;
    let rotations = nat_from_val(&rep["rotations"])?;
    if controlled {
        base += &rotations * 4u32;
    }
    let growth = rep["growth"].as_u64().unwrap_or(0);
    let scratch = rep["scratch"].as_u64().unwrap_or(0);
    let leaf_width = rep["leaf_width"].as_u64().unwrap_or(s);
    let leaves = small(&nat_from_val(&rep["leaves"])?)?;
    if signed {
        let save = Nat::from(56u64.saturating_mul(leaf_width).saturating_sub(32)) * leaves;
        if save <= base {
            base -= save;
        }
    }
    let reserve = growth / 3;
    let peak = growth + 2 + scratch;
    Ok(PtpEval {
        base,
        rotations,
        reserve,
        peak,
        scratch,
        leaf_width,
        leaves,
    })
}

enum ExtKernel {
    Terminal { signed: bool },
    Grow(GrowCensus),
    Internal(ShaveWalk),
    Ptp(Value),
}

impl ExtKernel {
    fn compile(request: &Value) -> TopoResult<Self> {
        if request == "leaf" {
            return Ok(Self::Terminal { signed: false });
        }
        if signed_terminal(request) {
            return Ok(Self::Terminal { signed: true });
        }
        let clean = strip_leaf_overlay(request);
        if is_ptp(&clean) {
            return Ok(Self::Ptp(clean));
        }
        match clean["overflow"].as_str() {
            Some("grow") => Ok(Self::Grow(GrowCensus::new(request)?)),
            Some("shave") => {
                let bands = clean["bands"]
                    .as_array()
                    .ok_or("invalid_or_unsupported_kernel")?;
                let gidney = match clean.get("adder").map(Value::as_str) {
                    None | Some(Some("cuccaro")) => false,
                    Some(Some("gidney")) => true,
                    _ => return Err("invalid_or_unsupported_kernel"),
                };
                let tap_merge = clean
                    .get("tap_merge")
                    .and_then(Value::as_bool)
                    .or_else(|| clean.get("u4_merge").and_then(Value::as_bool))
                    .unwrap_or(false);
                let mut walk = ShaveWalk::new(bands)
                    .map_err(|_| "invalid_or_unsupported_kernel")?
                    .with_gidney(gidney)
                    .with_tap_merge(tap_merge);
                if request["leaf_method"] == "signed" {
                    walk = walk.with_signed_leaf();
                }
                Ok(Self::Internal(walk))
            }
            _ => Err("invalid_or_unsupported_kernel"),
        }
    }

    fn kernel_tag(&self) -> &'static str {
        match self {
            Self::Terminal { .. } => "unbalanced_terminal",
            Self::Grow(_) => "grow",
            Self::Internal(_) => "internal_borrow",
            Self::Ptp(_) => "phase_triple_product",
        }
    }
}

#[derive(Default)]
struct ExtUnit {
    base: Nat,
    rotations: Nat,
    peak: u64,
    serial: u64,
    signed_saving: Nat,
    reference: Value,
}

impl ExtUnit {
    fn sign(&mut self, saving: Nat, workspace: u64) -> TopoResult<()> {
        if saving > self.base {
            return Err("assembly_geometry_or_count_limit");
        }
        self.reference["leaf_method"] = json!("signed");
        self.reference["active"]["signed"] = json!(!saving.is_zero());
        self.reference["signed_saving_T_per_call"] = json!(saving.to_string());
        self.reference["signed_workspace"] = json!(workspace);
        self.reference["native_peak"] = json!(self.peak);
        self.base -= &saving;
        self.signed_saving = saving;
        self.peak = self
            .peak
            .checked_add(workspace)
            .ok_or("assembly_geometry_or_count_limit")?;
        self.serial = self.serial.max(workspace);
        Ok(())
    }

    fn adjust(
        &mut self,
        choices: &GrowChoices,
        p: Summary,
        ops: ArithDelta,
        copies: u64,
    ) -> TopoResult<()> {
        if choices.scratch || choices.sliced {
            let key = if choices.scratch {
                "scratch_negation"
            } else {
                "sliced_add"
            };
            let removed = Nat::from(ops.removed) * copies;
            let replacement = Nat::from(ops.replacement) * copies;
            if removed > self.base {
                return Err("assembly_geometry_or_count_limit");
            }
            self.base -= &removed;
            self.base += &replacement;
            self.serial = ops.serial;
            self.reference["active"][key] = json!(ops.count > 0);
            let saved = (BigInt::from(ops.removed) - BigInt::from(ops.replacement)) * copies;
            self.reference[key] = json!({
                "active_bands": ops.active_bands,
                "operations_per_call": (Nat::from(ops.count) * copies).to_string(),
                "removed_T_per_call": removed.to_string(),
                "replacement_T_per_call": replacement.to_string(),
                "saved_T_per_call": saved.to_string(),
                "serial_workspace": ops.serial
            });
        }
        if choices.signed {
            self.sign(Nat::from(p.signed_saving) * copies, p.signed_workspace)?;
        }
        Ok(())
    }

    fn part(mut self, role: &str, count: u128) -> Value {
        let times = Nat::from(count);
        if self.reference.get("active").is_some() {
            self.reference["serial_workspace"] = json!(self.serial);
        }
        if self.reference["leaf_method"] == "signed" {
            self.reference["signed_saving_T"] = json!((&self.signed_saving * &times).to_string());
        }
        json!({
            "role": role,
            "count": count,
            "base_T": (&self.base * &times).to_string(),
            "rotations": (&self.rotations * &times).to_string(),
            "phase_extra": self.peak,
            "reference": self.reference,
            "per_call": {
                "base_T": self.base.to_string(),
                "rotations": self.rotations.to_string()
            }
        })
    }
}

fn bind_unit(unit: &mut ExtUnit, request: &Value, x: u64, z: u64, controlled: bool) {
    unit.reference["xw"] = json!(x);
    unit.reference["zw"] = json!(z);
    unit.reference["controlled"] = json!(controlled);
    if request != "leaf" {
        unit.reference["request_sha256"] = json!(sha256_hex(&canon_bytes(request)));
    }
}

fn own_scratch_unit(n: u64, scratch: u64, roles: &Value) -> ExtUnit {
    let (base, peak, reference) = own_cost(n, scratch, template_gidney(roles));
    ExtUnit {
        base,
        peak,
        reference,
        ..ExtUnit::default()
    }
}

fn transform_native(kernel: &mut ExtKernel, width: u64) -> TopoResult<(ExtUnit, u64)> {
    let split = if width > 1 { 2 } else { 0 };
    let mut unit = ExtUnit::default();
    let reserve = match kernel {
        ExtKernel::Terminal { signed } => {
            unit.reference = json!({"kernel": "unbalanced_terminal"});
            unit.peak = split;
            let mut saving = Nat::zero();
            let mut workspace = 0u64;
            twiddles(width, |x, z, copies| {
                let (t, r) = terminal_cost(x, z, false);
                unit.base += t * copies;
                unit.rotations += r * copies;
                if *signed {
                    let (delta, extra) = signed_leaf_delta(x, z)?;
                    saving += delta * copies;
                    workspace = workspace.max(extra);
                }
                Ok(())
            })?;
            if *signed {
                unit.sign(saving, workspace)?;
            }
            2
        }
        ExtKernel::Grow(c) => {
            let q = c
                .engine
                .qft(&c.tables, &c.root, width)
                .map_err(|_| "assembly_geometry_or_count_limit")?;
            unit.base = q.cost.base.into();
            unit.rotations = q.cost.rotations.into();
            unit.peak = q.peak;
            unit.reference = json!({"kernel": "grow", "half_reserves": [q.rx, q.rz]});
            let mut ops = ArithDelta::default();
            if c.choices.scratch || c.choices.sliced {
                twiddles(width, |x, z, copies| {
                    ops.include(c.choices.product(&c.tables, &c.root, x, z, 0)?, copies)
                })?;
                unit.peak = split + ops.peak;
            }
            unit.adjust(&c.choices, q, ops, 1)?;
            q.workspace().map_err(|_| "assembly_geometry_or_count_limit")?
        }
        ExtKernel::Internal(walk) => {
            let counts = walk
                .qft(width as u32)
                .map_err(|_| "assembly_geometry_or_count_limit")?;
            let (t, r) = counts
                .charge()
                .map_err(|_| "assembly_geometry_or_count_limit")?;
            unit.base = t.into();
            unit.rotations = r.into();
            unit.peak = split + counts.workspace();
            unit.reference = json!({"kernel": "internal_borrow", "counters": counts});
            if counts.leaf_need() > 0 {
                unit.reference["leaf_method"] = json!("signed");
            }
            split + counts.leaf_need()
        }
        ExtKernel::Ptp(req) => {
            unit.reference = json!({"kernel": "phase_triple_product"});
            unit.peak = split;
            let mut max_res = split;
            twiddles(width, |x, z, copies| {
                let ev = eval_ptp(req, x.max(z), false)?;
                unit.base += ev.base * copies;
                unit.rotations += ev.rotations * copies;
                unit.peak = unit.peak.max(ev.peak);
                unit.serial = unit.serial.max(ev.scratch);
                max_res = max_res.max(2 * ev.reserve + 2);
                Ok(())
            })?;
            max_res
        }
    };
    unit.reference["signed_twiddles"] = json!(width.saturating_sub(1));
    unit.reference["workspace"] = json!(reserve);
    Ok((unit, reserve))
}

fn eval_middle_ext(
    kernel: &mut ExtKernel,
    x: u64,
    z: u64,
) -> TopoResult<(Nat, Nat, u64, [u64; 2], u64)> {
    match kernel {
        ExtKernel::Terminal { signed } => {
            let (mut base, rot) = terminal_cost(x, z, false);
            let mut extra = 0u64;
            if *signed {
                let (save, ws) = signed_leaf_delta(x, z)?;
                base -= save;
                extra = ws;
            }
            Ok((base, rot, extra, [0, 0], extra))
        }
        ExtKernel::Grow(c) => {
            let p = c.pp(x, z)?;
            let mut base = Nat::from(p.cost.base);
            let rot = Nat::from(p.cost.rotations);
            let ops = c.choices.product(&c.tables, &c.root, x, z, 0)?;
            let mut serial = 0u64;
            let mut peak = p.peak;
            if c.choices.scratch || c.choices.sliced {
                let rem = Nat::from(ops.removed);
                let rep = Nat::from(ops.replacement);
                if rem > base {
                    return Err("assembly_geometry_or_count_limit");
                }
                base -= rem;
                base += rep;
                serial = ops.serial;
            }
            if c.choices.signed {
                let save = Nat::from(p.signed_saving);
                if save > base {
                    return Err("assembly_geometry_or_count_limit");
                }
                base -= save;
                peak = peak
                    .checked_add(p.signed_workspace)
                    .ok_or("assembly_geometry_or_count_limit")?;
                serial = serial.max(p.signed_workspace);
            }
            Ok((base, rot, peak, [p.rx, p.rz], serial))
        }
        ExtKernel::Internal(walk) => {
            let counts = walk
                .signed(x as u32, z as u32)
                .map_err(|_| "assembly_geometry_or_count_limit")?;
            let need = counts.workspace();
            let (t, r) = counts
                .charge()
                .map_err(|_| "assembly_geometry_or_count_limit")?;
            Ok((Nat::from(t), Nat::from(r), need, [0, 0], need))
        }
        ExtKernel::Ptp(req) => {
            let ev = eval_ptp(req, x.max(z), false)?;
            Ok((
                ev.base,
                ev.rotations,
                ev.peak,
                [ev.reserve, ev.reserve],
                ev.scratch,
            ))
        }
    }
}

fn eval_fourier_choice_ext(
    scale: &Scale,
    kernel: &mut ExtKernel,
    request: &Value,
    spec: &Value,
    width: u64,
    calls: u64,
) -> TopoResult<Option<(ExtUnit, u64, Nat, Nat, u64, u64, Value)>> {
    let choice = decode_driver(spec).map_err(|_| "fourier_selector_or_inactive_role")?;
    if matches!(choice, Choice::Native) {
        return Ok(None);
    }
    if let Choice::Classic(m) = choice {
        if m > width {
            return Err("classic_depth_exceeds_width");
        }
    }
    match choice {
        Choice::Ct {
            t,
            arithmetic: true,
        } => {
            let direct_ref = scale
                .evaluate(
                    &json!("leaf"),
                    width,
                    calls,
                    Choice::Ct {
                        t,
                        arithmetic: false,
                    },
                )
                .map_err(|_| "fourier_geometry_or_limit")?;
            let mut nodes = BTreeMap::from([(width, 1u64)]);
            let mut middles: BTreeMap<(u64, u64), u64> = BTreeMap::new();
            while let Some((sz, copies)) = nodes.pop_last() {
                if sz < 2 {
                    continue;
                }
                let left = sz / 2;
                let right = sz - left;
                *nodes.entry(left).or_default() += copies;
                *nodes.entry(right).or_default() += copies;
                let (u, v) = (left.min(t), right.min(t));
                *middles.entry((u, v)).or_default() += copies;
            }
            let mut base = Nat::zero();
            let mut rot = Nat::zero();
            let mut workspace = 0u64;
            let mut serial = 0u64;
            let mut halves = [0u64, 0u64];
            for ((u, v), copies) in middles {
                let (x, z) = (u + 1, v + 1);
                let (mb, mr, mp, mr_halves, mser) = eval_middle_ext(kernel, x, z)?;
                base += mb * copies;
                rot += mr * copies;
                workspace = workspace.max(mp.checked_add(2).ok_or("fourier_geometry_or_limit")?);
                serial = serial.max(mser);
                halves[0] = halves[0].max(mr_halves[0] + 1);
                halves[1] = halves[1].max(mr_halves[1] + 1);
            }
            let reserve = halves[0]
                .checked_add(halves[1])
                .ok_or("fourier_geometry_or_limit")?;
            let bound = direct_ref.bound;
            let err_ppb = scale.ppb(&bound).map_err(|_| "fourier_geometry_or_limit")?;
            let change = json!({
                "choice": spec,
                "width": width,
                "calls": calls,
                "parameter": t,
                "error_ppb_ceil": err_ppb,
                "workspace": workspace,
                "owner_reserve": reserve,
                "serial": serial,
                "catalyst": 0
            });
            let unit = ExtUnit {
                base,
                rotations: rot,
                peak: workspace,
                serial,
                reference: json!({
                    "kernel": "driver12",
                    "selection": spec,
                    "workspace": reserve,
                    "half_reserves": halves,
                    "serial": serial,
                    "serial_workspace": serial,
                    "catalyst": 0,
                    "extended_middle": kernel.kernel_tag()
                }),
                ..ExtUnit::default()
            };
            let _ = request;
            Ok(Some((unit, reserve, bound.clone(), bound, 0, t, change)))
        }
        other => {
            let ch = scale
                .evaluate(&json!("leaf"), width, calls, other)
                .map_err(|e| {
                    if e.contains("classic_depth_exceeds_width") {
                        "classic_depth_exceeds_width"
                    } else {
                        "fourier_geometry_or_limit"
                    }
                })?;
            let reserve = ch.halves[0]
                .checked_add(ch.halves[1])
                .ok_or("fourier_geometry_or_limit")?;
            let reserved = ch.declaration.clone().unwrap_or_else(|| ch.bound.clone());
            let err_ppb = scale
                .ppb(&ch.bound)
                .map_err(|_| "fourier_geometry_or_limit")?;
            let change = json!({
                "choice": spec,
                "width": width,
                "calls": calls,
                "parameter": ch.parameter,
                "error_ppb_ceil": err_ppb,
                "workspace": ch.workspace,
                "owner_reserve": reserve,
                "serial": ch.serial,
                "catalyst": ch.catalyst
            });
            let unit = ExtUnit {
                base: ch.base,
                rotations: ch.rotations,
                peak: ch.workspace,
                serial: ch.serial,
                reference: json!({
                    "kernel": "driver12",
                    "selection": spec,
                    "workspace": reserve,
                    "half_reserves": ch.halves,
                    "serial": ch.serial,
                    "serial_workspace": ch.serial,
                    "catalyst": ch.catalyst
                }),
                ..ExtUnit::default()
            };
            Ok(Some((
                unit,
                reserve,
                ch.bound,
                reserved,
                ch.catalyst,
                ch.parameter,
                change,
            )))
        }
    }
}

fn eval_product_unit_for_topo(
    kernel: &mut ExtKernel,
    request: &Value,
    x: u64,
    z: u64,
    controlled: bool,
) -> TopoResult<(ExtUnit, [u64; 2])> {
    let (mut unit, res) = match kernel {
        ExtKernel::Terminal { signed } => {
            let (base, rot) = terminal_cost(x, z, controlled);
            let mut u = ExtUnit {
                base,
                rotations: rot,
                peak: 2,
                reference: json!({"kernel": "unbalanced_terminal", "signed": [x, z]}),
                ..ExtUnit::default()
            };
            if *signed {
                let (save, extra) = signed_leaf_delta(x, z)?;
                u.sign(save, extra)?;
            }
            (u, [1, 1])
        }
        ExtKernel::Internal(walk) => {
            let counters = walk
                .strip((x - 1) as u32, (z - 1) as u32)
                .and_then(|c| c.control(controlled))
                .map_err(|_| "assembly_geometry_or_count_limit")?;
            let need = counters.workspace();
            let (base, rot) = counters
                .charge()
                .map_err(|_| "assembly_geometry_or_count_limit")?;
            (
                ExtUnit {
                    base: base.into(),
                    rotations: rot.into(),
                    peak: need,
                    serial: need,
                    reference: json!({
                        "kernel": "internal_borrow",
                        "unsigned_strip": [x - 1, z - 1],
                        "ratio": 1,
                        "counters": counters
                    }),
                    ..ExtUnit::default()
                },
                [0, 0],
            )
        }
        ExtKernel::Ptp(req) => {
            let ev = eval_ptp(req, x.max(z), controlled)?;
            (
                ExtUnit {
                    base: ev.base,
                    rotations: ev.rotations,
                    peak: ev.peak,
                    serial: ev.scratch,
                    reference: json!({
                        "kernel": "phase_triple_product",
                        "ptp_side": x.max(z).max(2),
                        "plain_reserve": [ev.reserve, ev.reserve],
                        "leaf_width": ev.leaf_width,
                        "leaves": ev.leaves,
                        "serial_workspace": ev.scratch
                    }),
                    ..ExtUnit::default()
                },
                [ev.reserve + 1, ev.reserve + 1],
            )
        }
        ExtKernel::Grow(c) => {
            let p = c.pp(x, z)?;
            let cost = if controlled {
                p.cost
                    .controlled()
                    .map_err(|_| "assembly_geometry_or_count_limit")?
            } else {
                p.cost
            };
            let mut u = ExtUnit {
                base: Nat::from(cost.base),
                rotations: Nat::from(cost.rotations),
                peak: p.peak,
                reference: json!({
                    "kernel": "grow",
                    "plain_reserve": [p.rx, p.rz],
                    "placement": "rectangle",
                    "expansion": [{
                        "xw": x, "zw": z, "count": 1,
                        "base_T": cost.base, "rotations": cost.rotations
                    }]
                }),
                ..ExtUnit::default()
            };
            let ops = c.choices.product(&c.tables, &c.root, x, z, 0)?;
            u.adjust(&c.choices, p, ops, 1)?;
            (u, [p.rx + 1, p.rz + 1])
        }
    };
    bind_unit(&mut unit, request, x, z, controlled);
    Ok((unit, res))
}

/// Assemble the `quotient_stream` topology on both `.grow` and `.shave` modules
/// and both coherent and semiclassical readouts.
#[allow(clippy::too_many_arguments)]
pub fn assemble_quotient_stream(
    roles: &Value,
    profile: &str,
    n: u64,
    work: u64,
    spec: &ExponentSpec,
    tail: Tail,
    fourier: &Value,
    multi_mode: bool,
) -> TopoResult<Value> {
    if n < 2 || work <= n || spec.total_rounds() == 0 {
        return Err("geometry");
    }
    let has_fourier = fourier.as_object().is_some_and(|o| !o.is_empty());
    if has_fourier && fourier.get("scratch").is_some() {
        return Err("quotient_has_no_scratch");
    }
    let m = u128::from(spec.total_rounds());
    let d = spec.num_registers();
    let measured = tail == Tail::Feedback;
    let max_width = [n + 2, work + 1, spec.max_width()].into_iter().max().unwrap_or(2);
    let scale = Scale::new(max_width);

    let mut f_omitted = Nat::zero();
    let mut f_reserved = Nat::zero();
    let mut f_catalyst = 0u64;
    let mut f_changes = json!({});
    let mut f_req_synth = json!({});

    let mut compile_qft = |config_role: &str,
                           output_role: &str,
                           req: &Value,
                           width: u64,
                           count: u128|
     -> TopoResult<(Value, u64)> {
        let mut kernel = ExtKernel::compile(req)?;
        let f_spec = if has_fourier {
            fourier.get(output_role).or_else(|| fourier.get(config_role))
        } else {
            None
        };
        let calls = u64::try_from(count).map_err(|_| "assembly_geometry_or_count_limit")?;
        if let Some(fs) = f_spec {
            if fs["backend"] == "ross_selinger" {
                f_req_synth[output_role] = json!("ross_selinger");
            }
            if let Some((mut unit, res, bnd, rsv, cat, _param, ch)) =
                eval_fourier_choice_ext(&scale, &mut kernel, req, fs, width, calls)?
            {
                f_omitted += bnd;
                f_reserved += rsv;
                f_catalyst = f_catalyst.max(cat);
                f_changes[output_role] = ch;
                bind_unit(&mut unit, req, width, 0, false);
                return Ok((unit.part(output_role, count), res));
            } else {
                f_changes[output_role] =
                    json!({"choice": fs, "width": width, "calls": calls, "native": true});
            }
        }
        let (mut unit, res) = transform_native(&mut kernel, width)?;
        bind_unit(&mut unit, req, width, 0, false);
        Ok((unit.part(output_role, count), res))
    };

    let (exp_reserves, exp_rows) = match tail {
        Tail::External => (vec![0u64; d], Vec::new()),
        Tail::Feedback => {
            let fb = spec.feedback_rotations();
            let feedback = ExtUnit {
                rotations: Nat::one(),
                reference: json!({"kernel": "one_rotation", "recycled_control": true}),
                ..ExtUnit::default()
            };
            (vec![0u64], vec![feedback.part("feedback", u128::from(fb))])
        }
        Tail::Split => {
            let mut res = Vec::with_capacity(d);
            let mut rows = Vec::with_capacity(d);
            for (j, &m_j) in spec.widths.iter().enumerate() {
                let role_key = if !multi_mode || d == 1 {
                    "exponent".to_string()
                } else {
                    format!("exponent_{j}")
                };
                let req = roles.get(&role_key).unwrap_or(&roles["exponent"]);
                let (row, r) = compile_qft("exponent", &role_key, req, m_j, 1)?;
                res.push(r);
                rows.push(row);
            }
            (res, rows)
        }
    };

    let (data_qft, mut data_res) = compile_qft("data", "data", &roles["data"], n + 1, 2 * m)?;
    let (work_qft, mut work_res) = compile_qft("work", "work", &roles["work"], work, 2 * m)?;

    let census = quotient_census::round(n, work).ok_or("geometry")?;
    let mut parts = Vec::with_capacity(10 + d);
    let mut demands = json!({"data": {"data": data_res}, "work": {"work": work_res}});
    for (role, x, z, ctrl, copies, owners) in [
        ("step1", n + 1, work + 1, true, m, ["data", "work"]),
        ("step5", n + 2, work + 1, true, m, ["data", "work"]),
        ("step2", work + 1, n + 2, false, m, ["work", "data"]),
    ] {
        let mut kernel = ExtKernel::compile(&roles[role])?;
        let (mut unit, rpair) = eval_product_unit_for_topo(&mut kernel, &roles[role], x, z, ctrl)?;
        unit.reference["owners"] = json!(owners);
        unit.reference["topology"] = json!("quotient_stream");
        for (&ow, &need) in owners.iter().zip(&rpair) {
            if ow == "data" {
                data_res = data_res.max(need);
                demands["data"][role] = json!(need);
            } else {
                work_res = work_res.max(need);
                demands["work"][role] = json!(need);
            }
        }
        parts.push(unit.part(role, copies));
    }

    parts.push(data_qft);
    parts.push(work_qft);
    for row in exp_rows {
        parts.push(row);
    }
    parts.push(json!({
        "role": "scratch",
        "count": 0,
        "base_T": "0",
        "rotations": "0",
        "phase_extra": 0,
        "per_call": {"base_T": "0", "rotations": "0"},
        "reference": {"kernel": "quotient_stream_eliminated", "scratch_width": 0}
    }));
    let own = ExtUnit {
        base: Nat::from(census.t),
        rotations: Nat::zero(),
        peak: census.clean_peak,
        reference: json!({
            "kernel": "quotient_stream_w1",
            "profile": profile,
            "lowering": "Shor.AF.Quotient (Census.step3UB, Census.step4UB)",
            "step3_toffoli": census.step3_toffoli.to_string(),
            "step4_toffoli": census.step4_toffoli.to_string(),
            "t_per_toffoli": 4,
            "index_width": census.index_width,
            "streamed_quotient_bits": work,
            "scratch_width": 0
        }),
        ..ExtUnit::default()
    };
    parts.push(own.part("own", m));

    let mut live = 0u64;
    let mut serial = 1u64;
    for row in &parts {
        live = live.max(row["phase_extra"].as_u64().unwrap_or(0));
        if let Some(a) = row["reference"].get("serial_workspace").and_then(Value::as_u64) {
            serial = serial.max(a);
        }
    }

    let mut windows = json!({});
    let mut cursor = 0u64;
    let mut allocate = |name: &str, sz: u64| -> TopoResult<u64> {
        let end = cursor.checked_add(sz).ok_or("assembly_geometry_or_count_limit")?;
        windows[name] = json!([cursor, end]);
        cursor = end;
        Ok(end)
    };
    allocate("data", n + 1)?;
    allocate("work", work)?;
    allocate("flag", 1)?;
    allocate("quotient_bit", 1)?;
    let registers = if !multi_mode || measured || d == 1 {
        allocate("exponent", spec.control_wires())?
    } else {
        let mut end = 0u64;
        for (j, &m_j) in spec.widths.iter().enumerate() {
            end = allocate(&format!("exponent_{j}"), m_j)?;
        }
        end
    };
    let mut needs = json!({"data": data_res, "work": work_res});
    allocate("data_reserve", data_res)?;
    allocate("work_reserve", work_res)?;
    if !multi_mode || measured || d == 1 {
        let r0 = exp_reserves.first().copied().unwrap_or(0);
        needs["exponent"] = json!(r0);
        demands["exponent"] = json!({"exponent": r0});
        allocate("exponent_reserve", r0)?;
    } else {
        for (j, &r_j) in exp_reserves.iter().enumerate() {
            let k = format!("exponent_{j}");
            needs[&k] = json!(r_j);
            demands[&k] = json!({k.clone(): r_j});
            allocate(&format!("{k}_reserve"), r_j)?;
        }
    }
    let q_live = registers.checked_add(live).ok_or("assembly_geometry_or_count_limit")?;
    let mut q = cursor
        .checked_add(serial)
        .ok_or("assembly_geometry_or_count_limit")?
        .max(q_live);
    windows["serial_temporaries"] = json!([cursor, q]);

    let mut q_live_final = q_live;
    let mut live_extra_final = live;
    if has_fourier && f_catalyst > 0 {
        if f_catalyst < 4 {
            return Err("fourier_geometry_or_limit");
        }
        let start = q;
        q = q.checked_add(f_catalyst).ok_or("fourier_geometry_or_limit")?;
        q_live_final = q_live_final
            .checked_add(f_catalyst)
            .ok_or("fourier_geometry_or_limit")?;
        live_extra_final = live_extra_final
            .checked_add(f_catalyst)
            .ok_or("fourier_geometry_or_limit")?;
        windows["fourier"] = json!([start, q]);
        let prep = ExtUnit {
            base: Nat::one(),
            rotations: Nat::from(f_catalyst - 3),
            reference: json!({"kernel": "phase_gradient_prep", "width": f_catalyst}),
            ..ExtUnit::default()
        };
        parts.push(prep.part("fourier_prep", 1));
        f_req_synth["fourier_prep"] = json!("ross_selinger");
    }

    let mut ledger = json!({
        "registers": registers,
        "scratch": 0,
        "reserve_need": needs,
        "live_extra": live_extra_final,
        "disjoint_extra": q - registers,
        "Q_live": q_live_final,
        "Q_disjoint": q,
        "disjoint_half_open": windows,
        "parts": parts,
        "evidence": {
            "topology": "quotient_stream",
            "profile": profile,
            "scratch_eliminated": true,
            "scratch_qubits_saved": n + work + 3,
            "coherent_admitted": true,
            "reserve_claims": demands
        },
        "register_convention": "quotient_stream: scratch eliminated (1 streamed quotient bit); contiguous disjoint partition"
    });
    if multi_mode {
        ledger["exponent_spec"] = spec.to_manifest();
    }
    if has_fourier {
        ledger["fourier_effects"] = json!({
            "error_ppb_ceil": scale.ppb(&f_omitted).map_err(|_| "fourier_geometry_or_limit")?,
            "reserved_ppb_ceil": scale.ppb(&f_reserved).map_err(|_| "fourier_geometry_or_limit")?,
            "reserved_units60": scale.units60(&f_reserved),
            "changes": f_changes,
            "required_synthesis": f_req_synth,
            "catalyst": f_catalyst,
            "scope": "quotient_stream Fourier omission bound (no scratch register)"
        });
    }
    Ok(ledger)
}

/// Assemble the `split_step_compare` topology on both `.grow` and `.shave`
/// modules and both coherent and semiclassical readouts, cross-checking the
/// live width against the Verus `quotient_width::split_live_width` kernel.
#[allow(clippy::too_many_arguments)]
pub fn assemble_split_step_compare(
    roles: &Value,
    profile: &str,
    n: u64,
    work: u64,
    spec: &ExponentSpec,
    tail: Tail,
    fourier: &Value,
    multi_mode: bool,
) -> TopoResult<Value> {
    if n < 2 || work <= n || spec.total_rounds() == 0 {
        return Err("geometry");
    }
    let scratch = n
        .checked_add(work)
        .and_then(|v| v.checked_add(3))
        .ok_or("assembly_geometry_or_count_limit")?;
    let (split_lo, split_hi) =
        quotient_width::split_half_widths(n, work).ok_or("assembly_geometry_or_count_limit")?;
    let m = u128::from(spec.total_rounds());
    let d = spec.num_registers();
    let measured = tail == Tail::Feedback;
    let has_fourier = fourier.as_object().is_some_and(|o| !o.is_empty());
    let max_width = [n + 2, work + 1, scratch, spec.max_width()]
        .into_iter()
        .max()
        .unwrap_or(2);
    let scale = Scale::new(max_width);

    let mut f_omitted = Nat::zero();
    let mut f_reserved = Nat::zero();
    let mut f_catalyst = 0u64;
    let mut f_changes = json!({});
    let mut f_req_synth = json!({});

    let mut compile_qft = |config_role: &str,
                           output_role: &str,
                           req: &Value,
                           width: u64,
                           count: u128|
     -> TopoResult<(Value, u64)> {
        let mut kernel = ExtKernel::compile(req)?;
        let f_spec = if has_fourier {
            fourier.get(output_role).or_else(|| fourier.get(config_role))
        } else {
            None
        };
        let calls = u64::try_from(count).map_err(|_| "assembly_geometry_or_count_limit")?;
        if let Some(fs) = f_spec {
            if fs["backend"] == "ross_selinger" {
                f_req_synth[output_role] = json!("ross_selinger");
            }
            if let Some((mut unit, res, bnd, rsv, cat, _param, ch)) =
                eval_fourier_choice_ext(&scale, &mut kernel, req, fs, width, calls)?
            {
                f_omitted += bnd;
                f_reserved += rsv;
                f_catalyst = f_catalyst.max(cat);
                f_changes[output_role] = ch;
                bind_unit(&mut unit, req, width, 0, false);
                return Ok((unit.part(output_role, count), res));
            } else {
                f_changes[output_role] =
                    json!({"choice": fs, "width": width, "calls": calls, "native": true});
            }
        }
        let (mut unit, res) = transform_native(&mut kernel, width)?;
        bind_unit(&mut unit, req, width, 0, false);
        Ok((unit.part(output_role, count), res))
    };

    let (exp_reserves, exp_rows) = match tail {
        Tail::External => (vec![0u64; d], Vec::new()),
        Tail::Feedback => {
            let fb = spec.feedback_rotations();
            let feedback = ExtUnit {
                rotations: Nat::one(),
                reference: json!({"kernel": "one_rotation", "recycled_control": true}),
                ..ExtUnit::default()
            };
            (vec![0u64], vec![feedback.part("feedback", u128::from(fb))])
        }
        Tail::Split => {
            let mut res = Vec::with_capacity(d);
            let mut rows = Vec::with_capacity(d);
            for (j, &m_j) in spec.widths.iter().enumerate() {
                let role_key = if !multi_mode || d == 1 {
                    "exponent".to_string()
                } else {
                    format!("exponent_{j}")
                };
                let req = roles.get(&role_key).unwrap_or(&roles["exponent"]);
                let (row, r) = compile_qft("exponent", &role_key, req, m_j, 1)?;
                res.push(r);
                rows.push(row);
            }
            (res, rows)
        }
    };

    let (data_qft, mut data_res) = compile_qft("data", "data", &roles["data"], n + 1, 2 * m)?;
    let (work_qft, mut work_res) = compile_qft("work", "work", &roles["work"], work, 2 * m)?;
    let (scratch_qft, mut scratch_res) =
        compile_qft("scratch", "scratch", &roles["scratch"], scratch, 4 * m)?;

    let mut parts = Vec::with_capacity(10 + d);
    let mut demands = json!({
        "data": {"data": data_res},
        "work": {"work": work_res},
        "scratch": {"scratch": scratch_res}
    });

    for (role, x, z, ctrl, copies, owners) in [
        ("step1", n + 1, work + 1, true, m, ["data", "work"]),
        ("step5", n + 2, work + 1, true, m, ["data", "work"]),
        ("step2", work + 1, n + 2, false, m, ["work", "data"]),
    ] {
        let mut kernel = ExtKernel::compile(&roles[role])?;
        let (mut unit, rpair) = eval_product_unit_for_topo(&mut kernel, &roles[role], x, z, ctrl)?;
        unit.reference["owners"] = json!(owners);
        unit.reference["topology"] = json!("split_step_compare");
        for (&ow, &need) in owners.iter().zip(&rpair) {
            if ow == "data" {
                data_res = data_res.max(need);
                demands["data"][role] = json!(need);
            } else {
                work_res = work_res.max(need);
                demands["work"][role] = json!(need);
            }
        }
        parts.push(unit.part(role, copies));
    }

    // Split Step 4 into two half-width comparisons: (work + 1, split_lo + 1) + (work + 1, split_hi + 1)
    let mut k4 = ExtKernel::compile(&roles["step4"])?;
    let (u4_lo, r4_lo) =
        eval_product_unit_for_topo(&mut k4, &roles["step4"], work + 1, split_lo + 1, false)?;
    let (u4_hi, r4_hi) =
        eval_product_unit_for_topo(&mut k4, &roles["step4"], work + 1, split_hi + 1, false)?;
    let half_lo_peak = u4_lo.peak;
    let half_hi_peak = u4_hi.peak;
    let mut u4 = ExtUnit {
        base: u4_lo.base + u4_hi.base,
        rotations: u4_lo.rotations + u4_hi.rotations,
        peak: half_lo_peak.max(half_hi_peak),
        serial: u4_lo.serial.max(u4_hi.serial),
        signed_saving: u4_lo.signed_saving + u4_hi.signed_saving,
        reference: json!({
            "kernel": k4.kernel_tag(),
            "topology": "split_step_compare",
            "split_widths": [split_lo + 1, split_hi + 1],
            "owners": ["work", "scratch"]
        }),
    };
    bind_unit(&mut u4, &roles["step4"], work + 1, scratch + 1, false);
    let w4_need = r4_lo[0].max(r4_hi[0]);
    let s4_need = r4_lo[1].max(r4_hi[1]);
    work_res = work_res.max(w4_need);
    scratch_res = scratch_res.max(s4_need);
    demands["work"]["step4"] = json!(w4_need);
    demands["scratch"]["step4"] = json!(s4_need);
    parts.push(u4.part("step4", 2 * m));

    parts.push(data_qft);
    parts.push(work_qft);
    for row in exp_rows {
        parts.push(row);
    }
    parts.push(scratch_qft);

    let mut own = own_scratch_unit(n, scratch, roles);
    let own_peak = own.peak;
    own.base += Nat::from(4 * (split_hi + 2));
    own.reference["topology"] = json!("split_step_compare");
    own.reference["profile"] = json!(profile);
    own.reference["split_widths"] = json!([split_lo, split_hi]);
    parts.push(own.part("own", m));

    let mut live = 0u64;
    let mut other_live = 0u64;
    let mut serial = 1u64;
    for row in &parts {
        let pe = row["phase_extra"].as_u64().unwrap_or(0);
        live = live.max(pe);
        if row["role"] != "step4" && row["role"] != "own" {
            other_live = other_live.max(pe);
        }
        if let Some(a) = row["reference"].get("serial_workspace").and_then(Value::as_u64) {
            serial = serial.max(a);
        }
    }

    let mut windows = json!({});
    let mut cursor = 0u64;
    let mut allocate = |name: &str, sz: u64| -> TopoResult<u64> {
        let end = cursor.checked_add(sz).ok_or("assembly_geometry_or_count_limit")?;
        windows[name] = json!([cursor, end]);
        cursor = end;
        Ok(end)
    };
    allocate("data", n + 1)?;
    allocate("work", work)?;
    allocate("scratch", scratch)?;
    allocate("flag", 1)?;
    allocate("split_carry", 1)?;
    let registers = if !multi_mode || measured || d == 1 {
        allocate("exponent", spec.control_wires())?
    } else {
        let mut end = 0u64;
        for (j, &m_j) in spec.widths.iter().enumerate() {
            end = allocate(&format!("exponent_{j}"), m_j)?;
        }
        end
    };
    let mut needs = json!({"data": data_res, "work": work_res, "scratch": scratch_res});
    allocate("data_reserve", data_res)?;
    allocate("work_reserve", work_res)?;
    allocate("scratch_reserve", scratch_res)?;
    if !multi_mode || measured || d == 1 {
        let r0 = exp_reserves.first().copied().unwrap_or(0);
        needs["exponent"] = json!(r0);
        demands["exponent"] = json!({"exponent": r0});
        allocate("exponent_reserve", r0)?;
    } else {
        for (j, &r_j) in exp_reserves.iter().enumerate() {
            let k = format!("exponent_{j}");
            needs[&k] = json!(r_j);
            demands[&k] = json!({k.clone(): r_j});
            allocate(&format!("{k}_reserve"), r_j)?;
        }
    }
    let verified_q_live = quotient_width::split_live_width(
        n,
        work,
        spec.control_wires(),
        half_lo_peak,
        half_hi_peak,
        other_live.max(own_peak),
    )
    .ok_or("assembly_geometry_or_count_limit")?;
    let q_live = registers.checked_add(live).ok_or("assembly_geometry_or_count_limit")?;
    if q_live != verified_q_live {
        return Err("assembly_geometry_or_count_limit");
    }
    let mut q = cursor
        .checked_add(serial)
        .ok_or("assembly_geometry_or_count_limit")?
        .max(q_live);
    windows["serial_temporaries"] = json!([cursor, q]);

    let mut q_live_final = q_live;
    let mut live_extra_final = live;
    if has_fourier && f_catalyst > 0 {
        if f_catalyst < 4 {
            return Err("fourier_geometry_or_limit");
        }
        let start = q;
        q = q.checked_add(f_catalyst).ok_or("fourier_geometry_or_limit")?;
        q_live_final = q_live_final
            .checked_add(f_catalyst)
            .ok_or("fourier_geometry_or_limit")?;
        live_extra_final = live_extra_final
            .checked_add(f_catalyst)
            .ok_or("fourier_geometry_or_limit")?;
        windows["fourier"] = json!([start, q]);
        let prep = ExtUnit {
            base: Nat::one(),
            rotations: Nat::from(f_catalyst - 3),
            reference: json!({"kernel": "phase_gradient_prep", "width": f_catalyst}),
            ..ExtUnit::default()
        };
        parts.push(prep.part("fourier_prep", 1));
        f_req_synth["fourier_prep"] = json!("ross_selinger");
    }

    let mut ledger = json!({
        "registers": registers,
        "scratch": scratch,
        "reserve_need": needs,
        "live_extra": live_extra_final,
        "disjoint_extra": q - registers,
        "Q_live": q_live_final,
        "Q_disjoint": q,
        "disjoint_half_open": windows,
        "parts": parts,
        "evidence": {
            "topology": "split_step_compare",
            "profile": profile,
            "split_widths": [split_lo, split_hi],
            "coherent_admitted": true,
            "reserve_claims": demands
        },
        "register_convention": "split_step_compare: split Step 4 with 1 split_carry bit; contiguous disjoint partition"
    });
    if multi_mode {
        ledger["exponent_spec"] = spec.to_manifest();
    }
    if has_fourier {
        ledger["fourier_effects"] = json!({
            "error_ppb_ceil": scale.ppb(&f_omitted).map_err(|_| "fourier_geometry_or_limit")?,
            "reserved_ppb_ceil": scale.ppb(&f_reserved).map_err(|_| "fourier_geometry_or_limit")?,
            "reserved_units60": scale.units60(&f_reserved),
            "changes": f_changes,
            "required_synthesis": f_req_synth,
            "catalyst": f_catalyst,
            "scope": "split_step_compare Fourier omission bound"
        });
    }
    Ok(ledger)
}
