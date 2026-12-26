//! Extended module validation, variable-width arithmetic kernels, extended Scratch
//! assembly, and extended HRS-PP-hybrid assembly (including signed/sliced/scratch_negation/
//! PhaseTripleProduct modules, 7x3 HRS cuts, 4 scaled routes, and HRS + Fourier composition).
use crate::json::{object, tag, Result};
use crate::size::algebra::small;
use crate::{bytes, digest};
use forshor_schema::ExponentSpec;
use native_assembly::plan::{body, Comparator};
use native_assembly::Tail;
use native_driver12::{parse as decode_driver, transforms::Scale, Choice};
use native_j5param::walk::Walk as ShaveWalk;
use native_param::{
    placement,
    product::{negate, Engine, Route, Summary},
    table::{self, Table},
};
use num_bigint::{BigInt, BigUint as Nat};
use num_traits::{One, ToPrimitive, Zero};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const DATA: usize = 0;
const WORK: usize = 1;
const SCRATCH: usize = 2;
const REGISTERS: [&str; 4] = ["data", "work", "scratch", "exponent"];

pub fn is_ptp(req: &Value) -> bool {
    req.get("mode").and_then(Value::as_str) == Some("PhaseTripleProduct")
}

pub fn module_leaf_overlay(req: &Value) -> Option<&str> {
    match req.get("leaf_method").and_then(Value::as_str) {
        Some(m @ ("uniform" | "catalytic-b2" | "catalyticB2" | "cma")) => Some(m),
        _ => None,
    }
}

pub fn is_extended_module(req: &Value) -> bool {
    req.get("leaf_method").is_some()
        || req["sliced_add"] == true
        || req["scratch_negation"] == true
        || is_ptp(req)
}

pub fn strip_leaf_overlay(req: &Value) -> Value {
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

pub fn signed_terminal(request: &Value) -> bool {
    request["terminal"] == true
        && request["leaf_method"] == "signed"
        && request.as_object().is_some_and(|o| o.len() == 2)
}

fn validate_cma_fields(obj: &serde_json::Map<String, Value>) -> Result<()> {
    let allowance = obj
        .get("max_error")
        .and_then(Value::as_str)
        .ok_or("leaf_selector")?;
    native_catalytic::reserve(allowance).map_err(|_| "leaf_selector")?;
    let has_cutoff = if let Some(v) = obj.get("max_leaf_bits") {
        if v.as_u64().is_none_or(|n| n == 0) {
            return Err("leaf_selector");
        }
        true
    } else {
        false
    };
    if let Some(rest) = obj.get("rest") {
        let m = rest.as_str().ok_or("leaf_selector")?;
        if !matches!(m, "ross_selinger" | "fallback" | "mixed_fallback" | "direct") {
            return Err("synthesis_method");
        }
        if !has_cutoff && m != "ross_selinger" {
            return Err("cma_rest_without_cutoff");
        }
    }
    Ok(())
}

/// Check and remove every band `inv_cert` of one compose module. The check is
/// the standalone boards' own predicate (`forshor_product::check_band_inv_certs`),
/// so a wrong certificate is refused with `inv_cert` here as well. Returns the
/// module without certificates and, when any band had one, the per-band flags.
pub fn take_inv_certs(module: &Value) -> Result<(Value, Option<Value>)> {
    let has_cert = module
        .get("bands")
        .and_then(Value::as_array)
        .is_some_and(|bands| bands.iter().any(|b| b.get("inv_cert").is_some()));
    if !has_cert {
        return Ok((module.clone(), None));
    }
    let proofs = forshor_product::check_band_inv_certs(&module["bands"]).map_err(|reason| {
        if reason == "inv_cert" {
            "inv_cert"
        } else {
            "invalid_or_unsupported_kernel"
        }
    })?;
    let mut clean = module.clone();
    for band in clean["bands"].as_array_mut().ok_or("invalid_or_unsupported_kernel")? {
        if let Some(obj) = band.as_object_mut() {
            obj.remove("inv_cert");
        }
    }
    Ok((clean, Some(json!(proofs))))
}

/// Validate any `compose` module kernel, including `PhaseTripleProduct`,
/// `leaf_method: "uniform"` / `"cma"`, and all standard `native_assembly` kernels.
pub fn validate_module(req: &Value) -> Result<()> {
    if req == "leaf" {
        return Ok(());
    }
    if let Some(overlay) = module_leaf_overlay(req) {
        let obj = req.as_object().ok_or("invalid_or_unsupported_kernel")?;
        if overlay == "cma" {
            validate_cma_fields(obj)?;
        } else if obj.contains_key("max_error")
            || obj.contains_key("max_leaf_bits")
            || obj.contains_key("rest")
        {
            return Err("invalid_or_unsupported_kernel");
        }
    }
    let mut clean = strip_leaf_overlay(req);
    // A signed-product leaf on an ancilla-free (shave) module replaces its
    // grid leaves' taps by the signed shell (`Walk::with_signed_leaf`).
    if clean["overflow"] == "shave" && clean["leaf_method"] == "signed" {
        if let Some(obj) = clean.as_object_mut() {
            obj.remove("leaf_method");
        }
    }
    if is_ptp(&clean) {
        if clean.get("tree").is_some()
            || clean["exact_widths"] != true
            || clean["overflow"] != "grow"
            || !clean["scratch_negation"].is_boolean()
            || clean.get("sliced_add").is_some_and(|v| !v.is_boolean())
            || (clean["scratch_negation"] == true && clean["sliced_add"] == true)
        {
            return Err("invalid_or_unsupported_kernel");
        }
        let mut raw = clean.clone();
        if let Some(obj) = raw.as_object_mut() {
            if let Some(lm) = obj.remove("leaf_method") {
                if lm != "signed" {
                    return Err("invalid_or_unsupported_kernel");
                }
            }
        }
        let proof = forshor_product::Session::default().check(&bytes(&raw));
        if proof["ok"] != true || proof["state"] != "structural" {
            return Err("invalid_or_unsupported_kernel");
        }
        native_triple::validate(&raw).map_err(|_| "invalid_or_unsupported_kernel")?;
        return Ok(());
    }
    native_assembly::validate_kernel(&clean).map_err(|_| "invalid_or_unsupported_kernel")
}

// ============================================================================
// Arithmetic helper (mirrors native_assembly::arithmetic for extended grow)
// ============================================================================

#[derive(Clone, Default)]
pub struct ArithDelta {
    pub count: u64,
    pub removed: u64,
    pub replacement: u64,
    pub serial: u64,
    pub peak: u64,
    pub active_bands: BTreeSet<usize>,
}

impl ArithDelta {
    fn include(&mut self, part: Self, copies: u64) -> Result<()> {
        let add = |old: u64, unit: u64| {
            unit.checked_mul(copies)
                .and_then(|v| old.checked_add(v))
                .ok_or("assembly_geometry_or_count_limit")
        };
        self.count = add(self.count, part.count)?;
        self.removed = add(self.removed, part.removed)?;
        self.replacement = add(self.replacement, part.replacement)?;
        self.serial = self.serial.max(part.serial);
        self.peak = self.peak.max(part.peak);
        self.active_bands.extend(part.active_bands);
        Ok(())
    }
}

pub struct GrowChoices {
    pub signed: bool,
    pub scratch: bool,
    pub sliced: bool,
    shifts: Vec<Vec<u64>>,
    bands: HashMap<(u64, u64), ArithDelta>,
    widths: HashMap<(usize, u64, u64), (u64, Vec<u64>)>,
}

impl GrowChoices {
    pub fn new(request: &Value, signed: bool) -> Result<Self> {
        let sliced = request["sliced_add"] == true;
        let mut shifts = Vec::new();
        if sliced {
            for band in request["bands"].as_array().ok_or("invalid_or_unsupported_kernel")? {
                let mut entries = Vec::new();
                for op in band["ops"].as_array().ok_or("invalid_or_unsupported_kernel")? {
                    if op[0] == 3 && op[4] != 0 {
                        entries.push(op[4].as_u64().ok_or("invalid_or_unsupported_kernel")?);
                    }
                }
                shifts.push(entries);
            }
        }
        Ok(Self {
            signed,
            scratch: request["scratch_negation"] == true,
            sliced,
            shifts,
            bands: HashMap::new(),
            widths: HashMap::new(),
        })
    }

    pub fn product(
        &mut self,
        tables: &[Table],
        route: &Route,
        x: u64,
        z: u64,
        depth: usize,
    ) -> Result<ArithDelta> {
        if !self.scratch && !self.sliced {
            return Ok(ArithDelta::default());
        }
        if depth > 64 {
            return Err("assembly_geometry_or_count_limit");
        }
        let (index, children) = match route {
            Route::Leaf => return Ok(ArithDelta::default()),
            Route::Bands => {
                if let Some(res) = self.bands.get(&(x, z)) {
                    return Ok(res.clone());
                }
                let Some(i) = tables.iter().position(|t| t.threshold <= x.max(z)) else {
                    return Ok(ArithDelta::default());
                };
                (i, None)
            }
            Route::Node(i, children) => (*i, Some(children)),
        };
        let table = &tables[index];
        let (w, narrow) = self
            .widths
            .entry((index, x, z))
            .or_insert_with(|| table.widths(x, z))
            .clone();
        if w >= x.max(z) {
            return Ok(ArithDelta::default());
        }
        let mut out = ArithDelta::default();
        if self.scratch && table.negates > 0 {
            out.count = 2 * table.negates;
            out.removed = 4 * out.count * negate(w);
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
        let neg_q = if table.negates > 0 { native_param::product::negate_qubits(w) } else { 0 };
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

pub struct GrowCensus {
    pub tables: Vec<Table>,
    pub root: Route,
    pub engine: Engine,
    pub choices: GrowChoices,
}

impl GrowCensus {
    pub fn new(request: &Value) -> Result<Self> {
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

    pub fn pp(&mut self, x: u64, z: u64) -> Result<Summary> {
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

    /// Enumerate leaf shapes `(lx, lz) -> count` for one rectangular `(x, z)` call.
    pub fn leaf_shapes(&self, x: u64, z: u64) -> Result<BTreeMap<(u64, u64), u64>> {
        let mut out = BTreeMap::new();
        self.collect_shapes(&self.root, x, z, 1, 0, &mut out)?;
        Ok(out)
    }

    fn collect_shapes(
        &self,
        route: &Route,
        x: u64,
        z: u64,
        mult: u64,
        depth: usize,
        out: &mut BTreeMap<(u64, u64), u64>,
    ) -> Result<()> {
        if depth > 64 {
            return Err("assembly_geometry_or_count_limit");
        }
        let width = x.max(z);
        let idx = match route {
            Route::Leaf => None,
            Route::Bands => self.tables.iter().position(|t| t.threshold <= width),
            Route::Node(i, _) => Some(*i),
        };
        if let Some(i) = idx {
            let table = &self.tables[i];
            let (common, narrow) = table.widths(x, z);
            if common < width {
                match route {
                    Route::Node(_, children) => {
                        for (child, side) in children.iter().zip(narrow) {
                            self.collect_shapes(child, side, side, mult, depth + 1, out)?;
                        }
                    }
                    _ => {
                        let c = mult
                            .checked_mul(2 * table.k - 1)
                            .ok_or("assembly_geometry_or_count_limit")?;
                        self.collect_shapes(route, common, common, c, depth + 1, out)?;
                    }
                }
                return Ok(());
            }
        }
        let entry = out.entry((x, z)).or_insert(0);
        *entry = entry
            .checked_add(mult)
            .ok_or("assembly_geometry_or_count_limit")?;
        Ok(())
    }
}

pub fn terminal_cost(x: u64, z: u64, controlled: bool) -> (Nat, Nat) {
    let rotations = Nat::from(x) + z;
    let product = Nat::from(x) * z * 2u32 - x.max(z);
    let mut base = (product + &rotations * 2u32 - 2u32) * 8u32;
    if controlled {
        base += &rotations * 4u32;
    }
    (base, rotations)
}

pub fn signed_leaf_delta(x: u64, z: u64) -> Result<(Nat, u64)> {
    let (x, z) = (u128::from(x), u128::from(z));
    let saving = 16 * (x + z) - 8 * x.max(z) - 16;
    let extra = (2 * (x + z) + 2 * z + 1).saturating_sub(4 * x.max(z));
    Ok((
        saving.into(),
        u64::try_from(extra).map_err(|_| "assembly_geometry_or_count_limit")?,
    ))
}

pub fn twiddles(width: u64, mut visit: impl FnMut(u64, u64, u64) -> Result<()>) -> Result<()> {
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

pub struct PtpEval {
    pub base: Nat,
    pub rotations: Nat,
    pub reserve: u64,
    pub peak: u64,
    pub scratch: u64,
    pub leaf_width: u64,
    pub leaves: u64,
}

fn nat_from_val(v: &Value) -> Result<Nat> {
    if let Some(u) = v.as_u64() {
        Ok(Nat::from(u))
    } else if let Some(s) = v.as_str() {
        s.parse::<Nat>().map_err(|_| "assembly_geometry_or_count_limit")
    } else {
        Err("assembly_geometry_or_count_limit")
    }
}

pub fn eval_ptp(request: &Value, side: u64, controlled: bool) -> Result<PtpEval> {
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

pub enum ExtKernel {
    Terminal { signed: bool },
    Grow(GrowCensus),
    Internal(ShaveWalk),
    Ptp(Value),
}

impl ExtKernel {
    pub fn compile(request: &Value) -> Result<Self> {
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
                let mut walk = ShaveWalk::new(bands)
                    .map_err(|_| "invalid_or_unsupported_kernel")?
                    .with_gidney(gidney);
                if request["leaf_method"] == "signed" {
                    walk = walk.with_signed_leaf();
                }
                Ok(Self::Internal(walk))
            }
            _ => Err("invalid_or_unsupported_kernel"),
        }
    }

    pub fn is_grow(&self) -> bool {
        matches!(self, Self::Grow(_))
    }

    pub fn kernel_tag(&self) -> &'static str {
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
    fn sign(&mut self, saving: Nat, workspace: u64) -> Result<()> {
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
    ) -> Result<()> {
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
        unit.reference["request_sha256"] = json!(digest(&bytes(request)));
    }
}

fn own_scratch_unit(n: u64, scratch: u64, roles: &Value) -> ExtUnit {
    let (base, peak, reference) =
        native_assembly::own_cost(n, scratch, native_assembly::template_gidney(roles));
    ExtUnit {
        base,
        peak,
        reference,
        ..ExtUnit::default()
    }
}

fn transform_native(kernel: &mut ExtKernel, width: u64) -> Result<(ExtUnit, u64)> {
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
            q.workspace()
                .map_err(|_| "assembly_geometry_or_count_limit")?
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

fn eval_middle_ext(kernel: &mut ExtKernel, x: u64, z: u64) -> Result<(Nat, Nat, u64, [u64; 2], u64)> {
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

/// Evaluate a Fourier driver or QFT family choice for any module kernel.
fn eval_fourier_choice_ext(
    scale: &Scale,
    kernel: &mut ExtKernel,
    request: &Value,
    spec: &Value,
    width: u64,
    calls: u64,
) -> Result<Option<(ExtUnit, u64, Nat, Nat, u64, u64, Value)>> {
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
        Choice::Ct { t, arithmetic: true } => {
            // Compute exact omission bound via directCT with Scale, and exact extended middles!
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

// ============================================================================
// Extended Scratch Assembler (single & multi-register)
// ============================================================================

pub fn assemble_scratch_ext(
    roles: &Value,
    n: u64,
    work: u64,
    spec: &ExponentSpec,
    tail: Tail,
    fourier: &Value,
    multi_mode: bool,
) -> Result<Value> {
    if n < 2 || work <= n || spec.total_rounds() == 0 {
        return Err("geometry");
    }
    let scratch = n
        .checked_add(work)
        .and_then(|v| v.checked_add(3))
        .ok_or("assembly_geometry_or_count_limit")?;
    let m = u128::from(spec.total_rounds());
    let d = spec.num_registers();
    let measured = tail == Tail::Feedback;
    let body_sites = body(Comparator::Scratch);
    let has_fourier = fourier.as_object().is_some_and(|o| !o.is_empty());

    let max_width = [n + 1, work, scratch, spec.max_width()]
        .into_iter()
        .max()
        .unwrap_or(1);
    let scale = Scale::new(max_width);
    let mut f_omitted = Nat::zero();
    let mut f_reserved = Nat::zero();
    let mut f_catalyst = 0u64;
    let mut f_changes = json!({});
    let mut f_req_synth = json!({});

    // Helper to compile one Fourier role
    let mut compile_qft = |config_role: &str,
                           output_role: &str,
                           req: &Value,
                           width: u64,
                           count: u128|
     -> Result<(Value, u64)> {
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

    // 1. Exponent tail
    let (exp_reserves, exp_rows) = match tail {
        Tail::External => (vec![0u64; d], Vec::new()),
        Tail::Feedback => {
            let fb = spec.feedback_rotations();
            let mut ref_obj = json!({"kernel": "one_rotation", "recycled_control": true});
            if multi_mode {
                ref_obj["control_wires"] = json!(spec.control_wires());
                ref_obj["num_registers"] = json!(d);
                ref_obj["cross_register_feedback"] = json!(0);
            }
            let feedback = ExtUnit {
                rotations: Nat::one(),
                reference: ref_obj,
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

    // 2. Body transforms
    let mut reserve = [0u64; 3];
    let mut transforms = Vec::with_capacity(3);
    for i in [DATA, WORK, SCRATCH] {
        let mut sites = body_sites.iter().filter(|s| s.role == REGISTERS[i]);
        let first = sites.next().ok_or("assembly_geometry_or_count_limit")?;
        let (width, _) = first.widths(n, work);
        let count = m * u128::from(first.copies + sites.map(|s| s.copies).sum::<u64>());
        let role = REGISTERS[i];
        let (part, ws) = compile_qft(role, role, &roles[role], width, count)?;
        reserve[i] = ws;
        transforms.push(part);
    }

    // 3. Pass 1: products plain reserves
    let mut pending = Vec::with_capacity(4);
    for role in ["step1", "step5", "step2", "step4"] {
        let site = body_sites
            .iter()
            .find(|s| s.role == role)
            .ok_or("assembly_geometry_or_count_limit")?;
        let (x, z) = site.widths(n, work);
        let owners = match role {
            "step1" | "step5" => [DATA, WORK],
            "step2" => [WORK, DATA],
            _ => [WORK, SCRATCH],
        };
        let count = m * u128::from(site.copies);
        let mut kernel = ExtKernel::compile(&roles[role])?;
        let (plain, ptp_res) = match &mut kernel {
            ExtKernel::Grow(c) => (c.pp(x, z)?, None),
            ExtKernel::Ptp(req) => {
                let ev = eval_ptp(req, x.max(z), site.controlled)?;
                (Summary::default(), Some(ev.reserve))
            }
            _ => (Summary::default(), None),
        };
        let needs = if let Some(pr) = ptp_res {
            [pr, pr]
        } else {
            [plain.rx, plain.rz]
        };
        for (owner, need) in owners.into_iter().zip(needs) {
            reserve[owner] = reserve[owner].max(
                need.checked_add(1)
                    .ok_or("assembly_geometry_or_count_limit")?,
            );
        }
        pending.push((role, x, z, owners, site.controlled, count, kernel, plain));
    }

    // 4. Pass 2: evaluate products with final capacities
    let mut parts = Vec::with_capacity(9 + d);
    for (role, x, z, owners, controlled, count, mut kernel, plain) in pending {
        let caps = owners.map(|i| reserve[i] - 1);
        let mut unit = match &mut kernel {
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
                u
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
                }
            }
            ExtKernel::Ptp(req) => {
                let ev = eval_ptp(req, x.max(z), controlled)?;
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
                }
            }
            ExtKernel::Grow(c) => {
                let p = placement::select_with(
                    |a, b| c.pp(a, b).map_err(|e| e.to_string()),
                    x,
                    z,
                    plain,
                    (caps[0], caps[1]),
                )
                .map_err(|_| "assembly_geometry_or_count_limit")?;
                let mut selected = plain;
                let square = if let Some(plan) = placement::plan(x.max(z), x.min(z)) {
                    let s = c.pp(plan.side, plan.side)?;
                    if p.square.is_some() {
                        selected = s;
                    }
                    Some(json!({
                        "side": plan.side,
                        "copies": plan.copies,
                        "wide_first": if x > z { "x" } else { "z" },
                        "padding_wide_narrow": [plan.wide_pad, plan.narrow_pad],
                        "reserve_wide_narrow": [s.rx, s.rz]
                    }))
                } else {
                    None
                };
                let cost = if controlled {
                    p.cost
                        .controlled()
                        .map_err(|_| "assembly_geometry_or_count_limit")?
                } else {
                    p.cost
                };
                let (xw, zw) = (p.square.unwrap_or(x), p.square.unwrap_or(z));
                let mut u = ExtUnit {
                    base: Nat::from(cost.base) * p.copies,
                    rotations: Nat::from(cost.rotations) * p.copies,
                    peak: p.nominal.max(p.selected),
                    reference: json!({
                        "kernel": "grow",
                        "plain_reserve": [plain.rx, plain.rz],
                        "available": caps,
                        "candidate": square,
                        "placement": if p.square.is_some() { "balanced" } else { "rectangle" },
                        "nominal_extra": p.nominal,
                        "selected_extra": p.selected,
                        "expansion": [{
                            "xw": xw, "zw": zw, "count": p.copies,
                            "base_T": cost.base, "rotations": cost.rotations
                        }]
                    }),
                    ..ExtUnit::default()
                };
                let ops = c.choices.product(&c.tables, &c.root, xw, zw, 0)?;
                u.adjust(&c.choices, selected, ops, p.copies)?;
                if c.choices.signed || c.choices.sliced || c.choices.scratch {
                    let revised = u64::try_from(&u.base / p.copies)
                        .map_err(|_| "assembly_geometry_or_count_limit")?;
                    u.reference["expansion"][0]["base_T"] = json!(revised);
                }
                u
            }
        };
        bind_unit(&mut unit, &roles[role], x, z, controlled);
        unit.reference["owners"] = json!(owners.map(|i| REGISTERS[i]));
        parts.push(unit.part(role, count));
    }
    parts.extend(transforms);
    parts.push(own_scratch_unit(n, scratch, roles).part("own", m));

    // Insert exponent rows right before "scratch" (matching native_assembly::frame)
    if !exp_rows.is_empty() {
        let at = parts
            .iter()
            .position(|r| r["role"] == "scratch")
            .ok_or("assembly_geometry_or_count_limit")?;
        for (offset, row) in exp_rows.into_iter().enumerate() {
            parts.insert(at + offset, row);
        }
    }

    // Allocation fold
    let mut live = 0u64;
    let mut serial = 1u64;
    for row in &parts {
        live = live.max(row["phase_extra"].as_u64().unwrap_or(0));
        if let Some(amount) = row["reference"].get("serial_workspace").and_then(Value::as_u64) {
            serial = serial.max(amount);
        }
    }
    let mut windows = json!({});
    let mut cursor = 0u64;
    let mut allocate = |name: &str, sz: u64| -> Result<u64> {
        let end = cursor
            .checked_add(sz)
            .ok_or("assembly_geometry_or_count_limit")?;
        windows[name] = json!([cursor, end]);
        cursor = end;
        Ok(end)
    };
    allocate("data", n + 1)?;
    allocate("work", work)?;
    allocate("scratch", scratch)?;
    allocate("flag", 1)?;
    let registers = if !multi_mode || measured || d == 1 {
        allocate("exponent", spec.control_wires())?
    } else {
        let mut end = 0u64;
        for (j, &m_j) in spec.widths.iter().enumerate() {
            end = allocate(&format!("exponent_{j}"), m_j)?;
        }
        end
    };
    let mut needs = json!({});
    for (k, wname, need) in [
        ("data", "data_reserve", reserve[DATA]),
        ("work", "work_reserve", reserve[WORK]),
        ("scratch", "scratch_reserve", reserve[SCRATCH]),
    ] {
        needs[k] = json!(need);
        allocate(wname, need)?;
    }
    if !multi_mode || measured || d == 1 {
        let r0 = exp_reserves.first().copied().unwrap_or(0);
        needs["exponent"] = json!(r0);
        allocate("exponent_reserve", r0)?;
    } else {
        for (j, &r_j) in exp_reserves.iter().enumerate() {
            let k = format!("exponent_{j}");
            needs[&k] = json!(r_j);
            allocate(&format!("{k}_reserve"), r_j)?;
        }
    }
    let q_live = registers
        .checked_add(live)
        .ok_or("assembly_geometry_or_count_limit")?;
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
        q = q
            .checked_add(f_catalyst)
            .ok_or("fourier_geometry_or_limit")?;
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
        "register_convention": "data includes carry; additional reserves; excludes synthesis ancilla"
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
            "scope": "one run; omission only; price all rotations including catalyst preparation by role"
        });
    }
    Ok(ledger)
}

// ============================================================================
// Extended HRS Validator & Assembler
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HrsCut {
    Truncated(u64),
    LeadingBit(u64),
    Classic(u64),
}

impl HrsCut {
    pub fn kind_name(self) -> &'static str {
        match self {
            Self::Truncated(_) => "truncated",
            Self::LeadingBit(_) => "leading_bit",
            Self::Classic(_) => "classic",
        }
    }
    pub fn param(self) -> u64 {
        match self {
            Self::Truncated(t) | Self::LeadingBit(t) | Self::Classic(t) => t,
        }
    }
}

#[derive(Clone)]
pub struct HrsSpec {
    pub step3: &'static str,
    pub scaled_route: &'static str,
    pub explicit_scaled: bool,
    pub cuts: BTreeMap<&'static str, HrsCut>,
}

impl HrsSpec {
    pub fn parse(spec: &Value) -> Result<Self> {
        let fields = object(spec, &["kind", "step3", "cuts", "scaled", "route"])?;
        if tag(fields, "kind", "")? != "hrs" {
            return Err("comparator_selector");
        }
        let step3 = match tag(fields, "step3", "borrowed_helper")? {
            "borrowed_helper" => "borrowed_helper",
            "flag_carry" => "flag_carry",
            _ => return Err("comparator_selector"),
        };
        let norm_route = |s: &str| -> Result<&'static str> {
            match s {
                "A" | "inPlaceMultiply" => Ok("A"),
                "B-Y" | "leafY" => Ok("B-Y"),
                "B-ext" | "extendedHalf" => Ok("B-ext"),
                "B-pp" | "partialProductKicks" => Ok("B-pp"),
                _ => Err("comparator_selector"),
            }
        };
        let explicit_scaled = fields.contains_key("scaled") || fields.contains_key("route");
        let scaled_route = match (fields.get("scaled"), fields.get("route")) {
            (Some(a), Some(b)) => {
                let ra = norm_route(a.as_str().ok_or("comparator_selector")?)?;
                let rb = norm_route(b.as_str().ok_or("comparator_selector")?)?;
                if ra != rb {
                    return Err("comparator_selector");
                }
                ra
            }
            (Some(v), None) | (None, Some(v)) => {
                norm_route(v.as_str().ok_or("comparator_selector")?)?
            }
            (None, None) => "A",
        };
        let mut cuts = BTreeMap::new();
        if let Some(raw_cuts) = fields.get("cuts") {
            let entries = raw_cuts
                .as_object()
                .filter(|m| !m.is_empty())
                .ok_or("comparator_selector")?;
            for (k, v) in entries {
                let slot = match k.as_str() {
                    "t1" => "qft1",
                    "t2" => "qft2",
                    "t5" => "qft5",
                    "wide" => "cmpWide",
                    "carry" => "cmpCarry",
                    "accum" => "cmpAccum",
                    "low" => "cmpLow",
                    _ => return Err("comparator_selector"),
                };
                let entry = object(v, &["cut", "t", "m"]).map_err(|_| "comparator_selector")?;
                if entry.len() != 2 {
                    return Err("comparator_selector");
                }
                let cut_name = tag(entry, "cut", "").map_err(|_| "comparator_selector")?;
                let param_key = if cut_name == "classic" && entry.contains_key("m") {
                    "m"
                } else {
                    "t"
                };
                let p = entry
                    .get(param_key)
                    .and_then(Value::as_u64)
                    .filter(|&x| x > 0)
                    .ok_or("comparator_selector")?;
                let cut = match cut_name {
                    "truncated" => HrsCut::Truncated(p),
                    "leading_bit" => HrsCut::LeadingBit(p),
                    "classic" => HrsCut::Classic(p),
                    _ => return Err("comparator_selector"),
                };
                cuts.insert(slot, cut);
            }
        }
        Ok(Self {
            step3,
            scaled_route,
            explicit_scaled,
            cuts,
        })
    }

    pub fn is_plain_native(&self) -> bool {
        !self.explicit_scaled
            && self.scaled_route == "A"
            && self.cuts.iter().all(|(&slot, cut)| {
                matches!(slot, "cmpWide" | "cmpCarry" | "cmpAccum" | "cmpLow")
                    && matches!(cut, HrsCut::Truncated(_))
            })
    }

    pub fn uses_catalyst(&self) -> bool {
        self.scaled_route != "A"
    }
}

/// Exact integer scaled `-M` route cost `(ands, workspace)` at arbitrary width `n >= 2`.
/// Matches `comparator_overlay.scaled_route_cost(2347, route)` to 0 difference across A/B-Y/B-ext/B-pp!
pub fn scaled_route_cost(n: u64, route: &str) -> Result<(u128, u64)> {
    if n < 2 {
        return Err("hrs_geometry_or_limit");
    }
    let mut nodes: BTreeMap<u64, u64> = BTreeMap::new();
    let mut stack: BTreeMap<u64, u64> = BTreeMap::from([(n, 1)]);
    while let Some((m, k)) = stack.pop_last() {
        if m < 2 {
            continue;
        }
        *nodes.entry(m).or_default() += k;
        let l = m / 2;
        let r = m - l;
        *stack.entry(l).or_default() += k;
        *stack.entry(r).or_default() += k;
    }
    match route {
        "A" => {
            // sum_{L=1}^{n-1} (L - 1) + n * (n - 1)
            let nu = u128::from(n);
            let mul = (nu - 1) * (nu - 2) / 2;
            let merged = nu * (nu - 1);
            let ws = (2 * n - 3).max(2 * (n - 1));
            Ok((mul + merged, ws))
        }
        "B-Y" => {
            let mut ands = 0u128;
            for (&m, &k) in &nodes {
                let wx = m / 2 + 1;
                let wz = m - m / 2 + 1;
                let mut y_c = 0u128;
                for j in 0..wz.min(m) {
                    y_c += u128::from(m - j - 1);
                }
                let mut row_ands = 0u128;
                for i in 0..wx.min(m) {
                    row_ands += u128::from(2 * (m - i) - 1);
                }
                ands = ands
                    .checked_add(u128::from(k) * (2 * y_c + row_ands))
                    .ok_or("hrs_geometry_or_limit")?;
            }
            Ok((ands, 3 * n + 1))
        }
        "B-ext" => {
            let mut ands = 0u128;
            for (&m, &k) in &nodes {
                let l = m / 2;
                let r = m - l;
                let mut mul = 0u128;
                for i in 0..r {
                    let lv = m - 1 - i;
                    if lv >= 1 {
                        mul += u128::from(lv - 1);
                    }
                }
                mul *= 2;
                let mut rows = 0u128;
                for i in 0..l {
                    rows += u128::from(2 * (m - i) - 1);
                }
                ands = ands
                    .checked_add(u128::from(k) * (mul + rows))
                    .ok_or("hrs_geometry_or_limit")?;
            }
            Ok((ands, n / 2 + 2 * n - 1))
        }
        "B-pp" => {
            let mut ands = 0u128;
            for (&m, &k) in &nodes {
                let (l, r, mu) = (u128::from(m / 2), u128::from(m - m / 2), u128::from(m));
                let term = l * r * mu - r * l * (l - 1) / 2 - l * r * (r - 1) / 2;
                ands = ands
                    .checked_add(u128::from(k) * term)
                    .ok_or("hrs_geometry_or_count_limit")
                    .map_err(|_| "hrs_geometry_or_limit")?;
            }
            Ok((ands, 2 * n))
        }
        _ => Err("comparator_selector"),
    }
}

#[derive(Clone, Copy, Default)]
struct HrsUnit {
    base: u128,
    rotations: u128,
    pool: [u64; 2],
    peak: u64,
    serial: u64,
}

impl HrsUnit {
    fn include(&mut self, other: HrsUnit, copies: u64) {
        self.base += other.base * u128::from(copies);
        self.rotations += other.rotations * u128::from(copies);
        for (w, n) in self.pool.iter_mut().zip(other.pool) {
            *w = (*w).max(n);
        }
        self.peak = self.peak.max(other.peak);
        self.serial = self.serial.max(other.serial);
    }

    fn costs(self) -> Value {
        json!({"base_T": self.base.to_string(), "rotations": self.rotations.to_string()})
    }
}

fn hrs_product(kernel: &mut ExtKernel, x: u64, z: u64, controlled: bool) -> Result<HrsUnit> {
    match kernel {
        ExtKernel::Internal(walk) => {
            let (a, b) = (x - 1, z - 1);
            let counts = walk
                .signed(a as u32, b as u32)
                .and_then(|c| c.control(controlled))
                .map_err(|_| "hrs_geometry_or_limit")?;
            let need = counts.workspace();
            let (sb, sr) = counts.charge().map_err(|_| "hrs_geometry_or_limit")?;
            let correction = u128::from(a + b - 2);
            let (t, r) = if controlled { (8, 5) } else { (0, 3) };
            Ok(HrsUnit {
                base: u128::from(sb) + t * correction,
                rotations: u128::from(sr) + r * correction,
                peak: need,
                serial: need,
                ..HrsUnit::default()
            })
        }
        ExtKernel::Terminal { signed } => {
            let (mut base, rot) = terminal_cost(x, z, controlled);
            let mut extra = 0u64;
            if *signed {
                let (save, ws) = signed_leaf_delta(x, z)?;
                base -= save;
                extra = ws;
            }
            Ok(HrsUnit {
                base: base.to_u128().ok_or("hrs_geometry_or_limit")?,
                rotations: rot.to_u128().ok_or("hrs_geometry_or_limit")?,
                pool: [1, 1],
                peak: 2 + extra,
                serial: extra,
            })
        }
        ExtKernel::Ptp(req) => {
            let ev = eval_ptp(req, x.max(z), controlled)?;
            Ok(HrsUnit {
                base: ev.base.to_u128().ok_or("hrs_geometry_or_limit")?,
                rotations: ev.rotations.to_u128().ok_or("hrs_geometry_or_limit")?,
                pool: [1 + ev.reserve, 1 + ev.reserve],
                peak: 2 + ev.peak,
                serial: ev.scratch,
            })
        }
        ExtKernel::Grow(c) => {
            let mut row = c.pp(x, z)?;
            if controlled {
                row.cost = row.cost.controlled().map_err(|_| "hrs_geometry_or_limit")?;
            }
            let mut base = u128::from(row.cost.base);
            let ops = c.choices.product(&c.tables, &c.root, x, z, 0)?;
            let mut serial = 0u64;
            let mut peak = row.peak;
            if c.choices.scratch || c.choices.sliced {
                base = base
                    .checked_sub(u128::from(ops.removed))
                    .and_then(|v| v.checked_add(u128::from(ops.replacement)))
                    .ok_or("hrs_geometry_or_limit")?;
                serial = ops.serial;
            }
            if c.choices.signed {
                base = base
                    .checked_sub(u128::from(row.signed_saving))
                    .ok_or("hrs_geometry_or_limit")?;
                peak = peak
                    .checked_add(row.signed_workspace)
                    .ok_or("hrs_geometry_or_limit")?;
                serial = serial.max(row.signed_workspace);
            }
            Ok(HrsUnit {
                base,
                rotations: u128::from(row.cost.rotations),
                pool: [1 + row.rx, 1 + row.rz],
                peak: 2 + peak,
                serial,
            })
        }
    }
}

fn hrs_transform(
    kernel: &mut ExtKernel,
    width: u64,
    t: u64,
    cache: &mut BTreeMap<u64, HrsUnit>,
) -> Result<HrsUnit> {
    if width < 2 {
        return Ok(HrsUnit::default());
    }
    if let Some(&u) = cache.get(&width) {
        return Ok(u);
    }
    let lo = width / 2;
    let hi = width - lo;
    let mut u = hrs_product(kernel, lo.min(t) + 1, hi.min(t) + 1, false)?;
    u.include(hrs_transform(kernel, lo, t, cache)?, 1);
    u.include(hrs_transform(kernel, hi, t, cache)?, 1);
    cache.insert(width, u);
    Ok(u)
}

fn hrs_ct_tail(width: u64, t: u64, bits: u64) -> Nat {
    let pow = |n: u64| Nat::one() << n;
    let mut tail = Nat::zero();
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

fn hrs_classic_tail(width: u64, m: u64, bits: u64) -> Nat {
    let depth = m.min(width);
    let dropped = width - depth;
    if dropped == 0 {
        return Nat::zero();
    }
    let numer = (Nat::from(dropped - 1) << dropped) + 1u32;
    numer << (bits - width)
}

fn hrs_direct_ct_unit(width: u64, t: u64) -> HrsUnit {
    let mut nodes = BTreeMap::from([(width, 1u64)]);
    let mut base = 0u128;
    let mut rot = 0u128;
    while let Some((n, copies)) = nodes.pop_last() {
        if n < 2 {
            continue;
        }
        let l = n / 2;
        let r = n - l;
        *nodes.entry(l).or_default() += copies;
        *nodes.entry(r).or_default() += copies;
        let (u, v) = (l.min(t), r.min(t));
        let second = u64::from(u >= 2) + u64::from(v >= 2);
        base += u128::from(copies) * u128::from(4 * u * v + second);
        rot += u128::from(copies) * u128::from(u * v - 1 - second);
    }
    HrsUnit {
        base,
        rotations: rot,
        pool: [0, 0],
        peak: 1,
        serial: 1,
    }
}

fn hrs_classic_unit(width: u64, m: u64) -> HrsUnit {
    let depth = m.min(width);
    let k = depth.saturating_sub(1);
    let pairs = k * (2 * width - k - 1) / 2;
    let t_gates = if k >= 2 { width - 2 } else { 0 };
    let r = if k >= 1 {
        pairs - (width - 1) - t_gates
    } else {
        0
    };
    let ws = u64::from(width > 1);
    HrsUnit {
        base: u128::from(4 * pairs + t_gates),
        rotations: u128::from(r),
        pool: [0, 0],
        peak: ws,
        serial: ws,
    }
}

struct HrsSite {
    slot: &'static str,
    role: &'static str,
    copies: u64,
    x: u64,
    z: u64,
    controlled: bool,
    unit: HrsUnit,
    placement: Value,
    cut: Option<HrsCut>,
    fourier_tag: Option<Value>,
}

impl HrsSite {
    fn balance(&mut self, kernel: &mut ExtKernel, pools: [u64; 2]) -> Result<()> {
        let (x, z) = (self.x, self.z);
        if z == 0 || self.slot == "site3" || x == z || !kernel.is_grow() {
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
        let square = hrs_product(kernel, side, side, self.controlled)?;
        let mut needs = [square.pool[0] + pad, square.pool[1] + (side - narrow)];
        if x < z {
            needs.swap(0, 1);
        }
        let fits = needs[0] <= pools[0] && needs[1] <= pools[1];
        let nominal = square.peak + pad + (side - narrow);
        self.placement = json!({
            "side": side,
            "copies": copies,
            "required": needs,
            "wide_first": if x > z { "x" } else { "z" },
            "split_taken": fits,
            "rectangle_peak": self.unit.peak,
            "nominal_peak": nominal
        });
        if fits {
            self.unit.base = square.base * u128::from(copies);
            self.unit.rotations = square.rotations * u128::from(copies);
            self.unit.peak = nominal;
            self.unit.serial = square.serial;
        }
        self.unit.peak = self.unit.peak.max(nominal);
        Ok(())
    }

    fn evidence(&self, kernel_req: &Value) -> Value {
        let template = match (self.slot, self.z, self.controlled) {
            ("cmpLowM", _, _) => "scaled_qft",
            (_, 0, _) => "qft",
            (_, _, true) => "cphase_product",
            _ => "phase_product",
        };
        let mut row = json!({
            "slot": self.slot,
            "role": self.role,
            "per_round": self.copies,
            "template": template,
            "xw": self.x,
            "zw": self.z,
            "controlled": self.controlled,
            "per_call": self.unit.costs(),
            "phase_extra": self.unit.peak,
            "plain_pool_need": self.unit.pool,
            "balanced_candidate": self.placement
        });
        if let Some(c) = self.cut {
            row["template"] = json!("approx_qft");
            row["cut"] = json!(c.kind_name());
            row["t"] = json!(c.param());
        }
        if let Some(ft) = &self.fourier_tag {
            row["fourier"] = ft.clone();
        }
        if kernel_req["overflow"] == "shave" && self.z != 0 {
            row["af_unsigned"] = json!([self.x - 1, self.z - 1]);
        }
        row
    }
}

pub fn assemble_hrs_ext(
    roles: &Value,
    hrs: &HrsSpec,
    raw_comp: &Value,
    fourier: &Value,
    n: u64,
    work: u64,
    spec: &ExponentSpec,
    tail: Tail,
    multi_mode: bool,
) -> Result<Value> {
    let rounds = spec.total_rounds();
    if n < 2
        || work <= n
        || !(1..=1 << 20).contains(&rounds)
        || u128::from(n) + u128::from(work) + 4 > 1 << 20
    {
        return Err("hrs_geometry_or_limit");
    }
    let measured = tail == Tail::Feedback;
    let d = spec.num_registers();
    let gradients = if hrs.step3 == "flag_carry" { 1u64 } else { 2u64 };
    let shape = if gradients == 1 {
        Comparator::FlagCarry
    } else {
        Comparator::Helper
    };
    let has_fourier = fourier.as_object().is_some_and(|o| !o.is_empty());

    // Resolve comparator/scratch Fourier choice (mutually exclusive)
    let cmp_fourier = if has_fourier {
        match (fourier.get("comparator"), fourier.get("scratch")) {
            (Some(_), Some(_)) => return Err("duplicate_transform_owner"),
            (Some(v), None) | (None, Some(v)) => Some(v),
            (None, None) => None,
        }
    } else {
        None
    };

    // Check cut vs fourier conflicts per family (also refuse when all member slots are cut).
    let check_family_cut_conflict = |f_opt: Option<&Value>, member_slots: &[&str]| -> Result<()> {
        let Some(fv) = f_opt else { return Ok(()) };
        let cut_count = member_slots
            .iter()
            .filter(|s| hrs.cuts.contains_key(**s))
            .count();
        if cut_count == 0 {
            return Ok(());
        }
        if cut_count == member_slots.len() {
            return Err("duplicate_transform_owner");
        }
        let ch = decode_driver(fv).map_err(|_| "fourier_selector_or_inactive_role")?;
        match ch {
            Choice::Classic(_) | Choice::Ct { .. } => Err("duplicate_transform_owner"),
            Choice::Band {
                allowance: Some(_), ..
            } => Err("stacked_cut"),
            _ => Ok(()),
        }
    };
    check_family_cut_conflict(fourier.get("work"), &["qft1", "qft5"])?;
    check_family_cut_conflict(fourier.get("data"), &["qft2"])?;
    check_family_cut_conflict(cmp_fourier, &["cmpWide", "cmpCarry", "cmpAccum", "cmpLow"])?;

    // Compile per-role kernels
    let mut kernels: BTreeMap<&'static str, ExtKernel> = BTreeMap::new();
    for node in body(shape) {
        if !kernels.contains_key(node.role) {
            let req = roles.get(node.role).ok_or("hrs_geometry_or_limit")?;
            kernels.insert(node.role, ExtKernel::compile(req)?);
        }
    }

    // Core pass: compute all 13 sites natively first
    let mut sites = Vec::with_capacity(13);
    let mut cache: BTreeMap<&'static str, BTreeMap<u64, HrsUnit>> = BTreeMap::new();
    let mut plain = HrsUnit::default();
    for node in body(shape) {
        let (x, z) = node.widths(n, work);
        let k = kernels.get_mut(node.role).unwrap();
        let unit = if z == 0 {
            hrs_transform(k, x, u64::MAX, cache.entry(node.role).or_default())?
        } else {
            hrs_product(k, x, z, node.controlled)?
        };
        plain.include(unit, node.copies);
        sites.push(HrsSite {
            slot: node.slot,
            role: node.role,
            copies: node.copies,
            x,
            z,
            controlled: node.controlled,
            unit,
            placement: Value::Null,
            cut: None,
            fourier_tag: None,
        });
    }
    let pools = plain.pool;
    for s in &mut sites {
        let k = kernels.get_mut(s.role).unwrap();
        s.balance(k, pools)?;
    }

    // Record exact base reserve claims before cuts/fourier
    let mut demands = json!({"pool_x": {}, "pool_z": {}, "exponent": {}});
    for site in &sites {
        for (j, owner) in ["pool_x", "pool_z"].iter().enumerate() {
            let prev = demands[*owner][site.role].as_u64().unwrap_or(0);
            demands[*owner][site.role] = json!(prev.max(site.unit.pool[j]));
        }
    }

    // Fourier scale & accumulators
    let max_w = [n + 2, work, spec.max_width()].into_iter().max().unwrap_or(2);
    let f_scale = Scale::new(max_w);
    let mut f_omitted = Nat::zero();
    let mut f_reserved = Nat::zero();
    let mut f_catalyst = 0u64;
    let mut f_changes = json!({});
    let mut f_req_synth = json!({});

    // Apply scaled -M route (cmpLowM) if scaled != A or comparator family is catalytic
    let cmp_is_cat = cmp_fourier.is_some_and(|v| v["backend"] == "catalytic");
    if hrs.scaled_route != "A" || cmp_is_cat {
        let (ands, ws) = scaled_route_cost(work, hrs.scaled_route)?;
        let site = sites
            .iter_mut()
            .find(|s| s.slot == "cmpLowM")
            .ok_or("hrs_geometry_or_limit")?;
        site.unit.base = 4 * ands;
        site.unit.rotations = 0;
        site.unit.peak = site.unit.peak.max(ws);
        site.unit.serial = site.unit.serial.max(ws);
        site.fourier_tag = Some(json!({"scaled_route": hrs.scaled_route, "catalytic": true}));
        f_catalyst = f_catalyst.max(work);
    }

    // Apply explicit HRS cuts on all 7 slots x 3 cut kinds
    let mut cut_ppb: Option<u64> = None;
    let mut cut_units60: Option<String> = None;
    if !hrs.cuts.is_empty() {
        let bits = sites
            .iter()
            .filter(|s| hrs.cuts.contains_key(s.slot))
            .map(|s| s.x)
            .max()
            .ok_or("hrs_geometry_or_limit")?;
        let den = Nat::from(7u32) << bits;
        let mut allowance = Nat::zero();
        for site in &mut sites {
            let Some(&cut) = hrs.cuts.get(site.slot) else {
                continue;
            };
            match cut {
                HrsCut::Truncated(t) => {
                    if t < site.x.div_ceil(2) {
                        let k = kernels.get_mut(site.role).unwrap();
                        site.unit = hrs_transform(k, site.x, t, &mut BTreeMap::new())?;
                        let per_call = (hrs_ct_tail(site.x, t, bits) * 44u32).min(&den * 2u32);
                        allowance += per_call * site.copies;
                    }
                }
                HrsCut::LeadingBit(t) => {
                    site.unit = hrs_direct_ct_unit(site.x, t);
                    let per_call = (hrs_ct_tail(site.x, t, bits) * 44u32).min(&den * 2u32);
                    allowance += per_call * site.copies;
                }
                HrsCut::Classic(m) => {
                    if m > site.x {
                        return Err("classic_depth_exceeds_width");
                    }
                    site.unit = hrs_classic_unit(site.x, m);
                    let per_call = (hrs_classic_tail(site.x, m, bits) * 44u32).min(&den * 2u32);
                    allowance += per_call * site.copies;
                }
            }
            site.cut = Some(cut);
        }
        let total = allowance * rounds;
        // The same bound in units of 10^-60, rounded up once (exact when it divides).
        cut_units60 = Some(((&total * Nat::from(10u32).pow(60) + &den - 1u32) / &den).to_string());
        let ppb = (total * 1_000_000_000u32 + &den - 1u32) / den;
        cut_ppb = Some(u64::try_from(ppb).map_err(|_| "hrs_geometry_or_limit")?);
    }

    // Apply Fourier choices to uncut HRS body QFT sites (data, work, comparator/scratch)
    if has_fourier {
        for (f_role, member_slots, f_opt) in [
            ("data", &["qft2"][..], fourier.get("data")),
            ("work", &["qft1", "qft5"][..], fourier.get("work")),
            (
                if fourier.get("comparator").is_some() {
                    "comparator"
                } else {
                    "scratch"
                },
                &["cmpWide", "cmpCarry", "cmpAccum", "cmpLow"][..],
                cmp_fourier,
            ),
        ] {
            let Some(f_spec) = f_opt else { continue };
            if f_spec["backend"] == "ross_selinger" {
                let synth_role = if f_role == "comparator" {
                    "scratch"
                } else {
                    f_role
                };
                f_req_synth[synth_role] = json!("ross_selinger");
            }
            let ch = decode_driver(f_spec).map_err(|_| "fourier_selector_or_inactive_role")?;
            if matches!(ch, Choice::Native) {
                f_changes[f_role] = json!({"choice": f_spec, "native": true});
                continue;
            }
            // Total family calls over uncut member slots (matching native_hrs!)
            let family_calls: u64 = sites
                .iter()
                .filter(|s| member_slots.contains(&s.slot) && s.cut.is_none())
                .map(|s| s.copies * rounds)
                .sum();
            let mut role_reserved_added = false;
            for site in sites
                .iter_mut()
                .filter(|s| member_slots.contains(&s.slot) && s.cut.is_none())
            {
                let site_calls = site.copies * rounds;
                let k = kernels.get_mut(site.role).unwrap();
                let req = &roles[site.role];
                let eff_calls = match ch {
                    Choice::Band { .. } => family_calls,
                    _ => site_calls,
                };
                if let Some((unit, _res, bnd, rsv, cat, param, ch_val)) =
                    eval_fourier_choice_ext(&f_scale, k, req, f_spec, site.x, eff_calls)?
                {
                    site.unit = HrsUnit {
                        base: unit.base.to_u128().ok_or("fourier_geometry_or_limit")?,
                        rotations: unit
                            .rotations
                            .to_u128()
                            .ok_or("fourier_geometry_or_limit")?,
                        pool: [0, 0],
                        peak: site.unit.peak.max(unit.peak),
                        serial: site.unit.serial.max(unit.serial),
                    };
                    site.fourier_tag = Some(json!({"role": f_role, "parameter": param}));
                    f_catalyst = f_catalyst.max(cat);
                    match ch {
                        Choice::Band { .. } => {
                            // Scale omitted bound by site_calls / family_calls; reserve once per family
                            f_omitted += (bnd * site_calls + (family_calls - 1)) / family_calls;
                            if !role_reserved_added {
                                f_reserved += rsv;
                                role_reserved_added = true;
                            }
                        }
                        _ => {
                            f_omitted += bnd;
                            f_reserved += rsv;
                        }
                    }
                    f_changes[f_role] = ch_val;
                }
            }
        }
    }

    // Fold 8 HRS body parts (step1, step5, step2, step4, data, work, scratch, own)
    let mut parts = Vec::with_capacity(10 + d);
    for role in [
        "step1", "step5", "step2", "step4", "data", "work", "scratch", "own",
    ] {
        if role == "own" {
            let shell = HrsUnit {
                base: u128::from(8 + gradients),
                rotations: u128::from((n - 1) * gradients),
                peak: 1,
                ..HrsUnit::default()
            };
            let mut total = HrsUnit::default();
            total.include(shell, rounds);
            parts.push(json!({
                "role": "own",
                "count": rounds,
                "base_T": total.base.to_string(),
                "rotations": total.rotations.to_string(),
                "phase_extra": shell.peak,
                "per_call": shell.costs(),
                "reference": {
                    "kernel": "hrs_shell",
                    "toffolis": 2,
                    "gradient_width": n + 2,
                    "gradients": gradients,
                    "odd_modulus": true
                }
            }));
            continue;
        }
        let copies = match role {
            "step4" => 4u128,
            "data" | "work" => 2,
            _ => 1,
        };
        let mut unit = HrsUnit::default();
        let mut members = Vec::new();
        for site in sites.iter().filter(|s| s.role == role) {
            unit.include(site.unit, site.copies);
            members.push(site.slot);
        }
        let total_calls = rounds * copies as u64;
        // Handle non-divisible (e.g. cut on t1 but not t5) by recording batch count = rounds if needed
        let (eff_count, per_call_unit) =
            if unit.base % copies == 0 && unit.rotations % copies == 0 {
                let mut u = unit;
                u.base /= copies;
                u.rotations /= copies;
                (total_calls, u)
            } else {
                (rounds, unit)
            };
        let mut total = HrsUnit::default();
        total.include(per_call_unit, eff_count);
        let req = &roles[role];
        let k_tag = kernels[role].kernel_tag();
        let mut reference = json!({"kernel": k_tag, "hrs_slots": members});
        if req != "leaf" {
            reference["request_sha256"] = json!(digest(&bytes(req)));
        }
        if req["overflow"] == "shave" {
            reference["lowering"] = json!("unsigned_af_rectangles");
        }
        if per_call_unit.serial > 0 {
            reference["serial_workspace"] = json!(per_call_unit.serial);
        }
        if req["leaf_method"] == "signed" || signed_terminal(req) {
            reference["leaf_method"] = json!("signed");
        }
        if let Some(site) = sites.iter().find(|s| s.role == role && role != "scratch") {
            reference["xw"] = json!(site.x);
            reference["zw"] = json!(site.z);
            reference["controlled"] = json!(site.controlled);
            // The engine priced a balanced square (or squares), not the
            // rectangle; a leaf census must walk what was priced.
            if site.placement["split_taken"] == true {
                let side = site.placement["side"].clone();
                let copies = site.placement["copies"].clone();
                reference["expansion"] =
                    json!([{"xw": side.clone(), "zw": side, "count": copies}]);
            }
            // A replaced Fourier transform (catalytic, driver) has no product
            // leaves: leaf overlays must not treat it as native twiddles.
            if let Some(tag) = &site.fourier_tag {
                reference["overlay"] = json!({"fourier": tag});
            }
        }
        parts.push(json!({
            "role": role,
            "count": eff_count,
            "base_T": total.base.to_string(),
            "rotations": total.rotations.to_string(),
            "phase_extra": per_call_unit.peak,
            "per_call": per_call_unit.costs(),
            "reference": reference
        }));
    }

    // Exponent tail (supporting fourier.exponent!)
    let (exp_reserves, exp_rows) = match tail {
        Tail::External => (vec![0u64; d], Vec::new()),
        Tail::Feedback => {
            let fb = spec.feedback_rotations();
            let mut ref_obj = json!({"kernel": "one_rotation", "recycled_control": true});
            if multi_mode {
                ref_obj["control_wires"] = json!(spec.control_wires());
                ref_obj["num_registers"] = json!(d);
                ref_obj["cross_register_feedback"] = json!(0);
            }
            let feedback = ExtUnit {
                rotations: Nat::one(),
                reference: ref_obj,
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
                let mut kernel = ExtKernel::compile(req)?;
                let f_opt = if has_fourier {
                    fourier.get(&role_key).or_else(|| fourier.get("exponent"))
                } else {
                    None
                };
                let (mut unit, r) = if let Some(fs) = f_opt {
                    if fs["backend"] == "ross_selinger" {
                        f_req_synth[&role_key] = json!("ross_selinger");
                    }
                    if let Some((u, res_w, bnd, rsv, cat, _p, ch)) =
                        eval_fourier_choice_ext(&f_scale, &mut kernel, req, fs, m_j, 1)?
                    {
                        f_omitted += bnd;
                        f_reserved += rsv;
                        f_catalyst = f_catalyst.max(cat);
                        f_changes[&role_key] = ch;
                        (u, res_w)
                    } else {
                        f_changes[&role_key] =
                            json!({"choice": fs, "width": m_j, "calls": 1, "native": true});
                        transform_native(&mut kernel, m_j)?
                    }
                } else {
                    transform_native(&mut kernel, m_j)?
                };
                bind_unit(&mut unit, req, m_j, 0, false);
                res.push(r);
                rows.push(unit.part(&role_key, 1));
            }
            (res, rows)
        }
    };

    if !exp_rows.is_empty() {
        let at = parts
            .iter()
            .position(|r| r["role"] == "scratch")
            .ok_or("hrs_geometry_or_limit")?;
        for (offset, row) in exp_rows.into_iter().enumerate() {
            parts.insert(at + offset, row);
        }
    }

    if !multi_mode || measured || d == 1 {
        demands["exponent"]["exponent"] = json!(exp_reserves.first().copied().unwrap_or(0));
    } else {
        for (j, &cap) in exp_reserves.iter().enumerate() {
            let k = format!("exponent_{j}");
            demands[&k] = json!({ k.clone(): cap });
        }
        if let Some(o) = demands.as_object_mut() {
            o.remove("exponent");
        }
    }

    // Disjoint partition
    let mut live = 0u64;
    let mut serial = 1u64;
    for row in &parts {
        live = live.max(row["phase_extra"].as_u64().unwrap_or(0));
        if let Some(amount) = row["reference"].get("serial_workspace").and_then(Value::as_u64) {
            serial = serial.max(amount);
        }
    }
    let mut windows = json!({});
    let mut cursor = 0u64;
    let mut allocate = |name: &str, sz: u64| -> Result<u64> {
        let end = cursor.checked_add(sz).ok_or("hrs_geometry_or_limit")?;
        windows[name] = json!([cursor, end]);
        cursor = end;
        Ok(end)
    };
    allocate("data", n + 1)?;
    allocate("work", work)?;
    allocate("flag", 1)?;
    allocate("step4_helper", 1)?;
    let registers = if !multi_mode || measured || d == 1 {
        allocate("exponent", spec.control_wires())?
    } else {
        let mut end = 0u64;
        for (j, &m_j) in spec.widths.iter().enumerate() {
            end = allocate(&format!("exponent_{j}"), m_j)?;
        }
        end
    };
    let mut needs = json!({});
    needs["pool_x"] = json!(pools[0]);
    allocate("pool_x", pools[0].max(2))?;
    needs["pool_z"] = json!(pools[1]);
    allocate("pool_z", pools[1].max(1))?;
    if !multi_mode || measured || d == 1 {
        let r0 = exp_reserves.first().copied().unwrap_or(0);
        needs["exponent"] = json!(r0);
        allocate("exponent_reserve", r0)?;
    } else {
        for (j, &r_j) in exp_reserves.iter().enumerate() {
            let k = format!("exponent_{j}");
            needs[&k] = json!(r_j);
            allocate(&format!("{k}_reserve"), r_j)?;
        }
    }
    let q_live = registers.checked_add(live).ok_or("hrs_geometry_or_limit")?;
    let mut q = cursor
        .checked_add(serial)
        .ok_or("hrs_geometry_or_limit")?
        .max(q_live);
    windows["serial_temporaries"] = json!([cursor, q]);

    let mut q_live_final = q_live;
    let mut live_extra_final = live;
    let emit_fourier_effects = has_fourier || f_catalyst > 0;
    if f_catalyst > 0 {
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

    let rows: Vec<_> = sites.iter().map(|s| s.evidence(&roles[s.role])).collect();
    let mut evidence = json!({
        "kind": "hrs",
        "step3": hrs.step3,
        "scaled_route": hrs.scaled_route,
        "valuation": 0,
        "odd_modulus_required": true,
        "reserve_claims": demands,
        "compiled_body_kernels": kernels.len(),
        "scope": "Extended HRS-PP-hybrid logical census (variable-width scaled route, 7x3 cuts, extended arithmetic & Fourier composition).",
        "core_ops_per_round": {
            "H": 2 * work,
            "X": 5,
            "CNOT": if hrs.step3 == "flag_carry" { 0 } else { 2 },
            "Toffoli": 2,
            "phase_gradient": [{"n": n + 2, "calls": gradients}]
        },
        "sites": rows,
        "rounds": rounds,
        "measured": measured,
        "external_iqft": tail == Tail::External
    });
    if multi_mode {
        evidence["exponents"] = json!(spec.widths);
        evidence["exponent_spec"] = spec.to_manifest();
    }
    if let Some(ppb) = cut_ppb {
        evidence["cuts"] = raw_comp["cuts"].clone();
        evidence["error_role"] = json!("scratch");
        evidence["error_ppb_ceil"] = json!(ppb);
        if let Some(units60) = &cut_units60 {
            evidence["error_units60"] = json!(units60);
        }
    }

    let mut result = json!({
        "registers": registers,
        "scratch": 0,
        "reserve_need": needs,
        "live_extra": live_extra_final,
        "disjoint_extra": q - registers,
        "Q_live": q_live_final,
        "Q_disjoint": q,
        "disjoint_half_open": windows,
        "parts": parts,
        "evidence": evidence,
        "register_convention": "data includes carry; additional reserves; excludes synthesis ancilla"
    });
    if multi_mode {
        result["exponent_spec"] = spec.to_manifest();
    }
    if emit_fourier_effects {
        result["fourier_effects"] = json!({
            "error_ppb_ceil": f_scale.ppb(&f_omitted).map_err(|_| "fourier_geometry_or_limit")?,
            "reserved_ppb_ceil": f_scale.ppb(&f_reserved).map_err(|_| "fourier_geometry_or_limit")?,
            "reserved_units60": f_scale.units60(&f_reserved),
            "changes": f_changes,
            "required_synthesis": f_req_synth,
            "catalyst": f_catalyst,
            "scope": "one run; omission only; price all rotations including catalyst preparation by role"
        });
    }
    Ok(result)
}

// ============================================================================
// Multiplier Topologies: `quotient_stream` & `split_step_compare`
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MultiplierTopology {
    Reference,
    QuotientStream,
    SplitStepCompare,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiplierSpec {
    pub topology: MultiplierTopology,
    pub profile: String,
}

impl MultiplierSpec {
    /// Parse `multiplier` selector (string profile/topology OR strict object `{"topology", "profile"}`).
    /// Accepts all 5 `quotient*` profiles and both `splitStep*` profiles.
    pub fn parse(v: &Value) -> Result<Self> {
        let parse_tag = |s: &str| -> Result<(MultiplierTopology, String)> {
            match s {
                "reference" => Ok((MultiplierTopology::Reference, "reference".to_owned())),
                "quotient_stream" | "quotientStream" => {
                    Ok((MultiplierTopology::QuotientStream, "quotient_stream".to_owned()))
                }
                "quotient-exact" | "quotientExact" => {
                    Ok((MultiplierTopology::QuotientStream, "quotient-exact".to_owned()))
                }
                "quotient-catalytic" | "quotientCatalytic" => Ok((
                    MultiplierTopology::QuotientStream,
                    "quotient-catalytic".to_owned(),
                )),
                "quotient-banded-data-catalytic-work" | "quotientBandedDataCatalyticWork" => Ok((
                    MultiplierTopology::QuotientStream,
                    "quotient-banded-data-catalytic-work".to_owned(),
                )),
                "quotient-fallback-data-catalytic-work" | "quotientFallbackDataCatalyticWork" => {
                    Ok((
                        MultiplierTopology::QuotientStream,
                        "quotient-fallback-data-catalytic-work".to_owned(),
                    ))
                }
                "quotient-step2-fallback" | "quotientStep2Fallback" => Ok((
                    MultiplierTopology::QuotientStream,
                    "quotient-step2-fallback".to_owned(),
                )),
                "split_step_compare" | "splitCompare" => Ok((
                    MultiplierTopology::SplitStepCompare,
                    "split_step_compare".to_owned(),
                )),
                "split-step4-kicks" | "splitStep4Kicks" => Ok((
                    MultiplierTopology::SplitStepCompare,
                    "split-step4-kicks".to_owned(),
                )),
                "split-step2-fallback-step4-kicks" | "splitStep2FallbackStep4Kicks" => Ok((
                    MultiplierTopology::SplitStepCompare,
                    "split-step2-fallback-step4-kicks".to_owned(),
                )),
                _ => Err("multiplier_selector"),
            }
        };

        if let Some(s) = v.as_str() {
            let (topology, profile) = parse_tag(s)?;
            return Ok(Self { topology, profile });
        }
        let fields = object(v, &["topology", "profile"]).map_err(|_| "multiplier_selector")?;
        if fields.is_empty() {
            return Err("multiplier_selector");
        }
        let topo_opt = match fields.get("topology") {
            None => None,
            Some(tv) => {
                let ts = tv.as_str().ok_or("multiplier_selector")?;
                match ts {
                    "reference" => Some(MultiplierTopology::Reference),
                    "quotient_stream" | "quotientStream" => Some(MultiplierTopology::QuotientStream),
                    "split_step_compare" | "splitCompare" => {
                        Some(MultiplierTopology::SplitStepCompare)
                    }
                    _ => return Err("multiplier_selector"),
                }
            }
        };
        let prof_opt = match fields.get("profile") {
            None => None,
            Some(pv) => Some(parse_tag(pv.as_str().ok_or("multiplier_selector")?)?),
        };
        match (topo_opt, prof_opt) {
            (Some(t), Some((pt, pname))) => {
                if t != pt {
                    return Err("multiplier_selector");
                }
                Ok(Self {
                    topology: t,
                    profile: pname,
                })
            }
            (Some(t), None) => Ok(Self {
                topology: t,
                profile: match t {
                    MultiplierTopology::Reference => "reference".to_owned(),
                    MultiplierTopology::QuotientStream => "quotient_stream".to_owned(),
                    MultiplierTopology::SplitStepCompare => "split_step_compare".to_owned(),
                },
            }),
            (None, Some((pt, pname))) => Ok(Self {
                topology: pt,
                profile: pname,
            }),
            (None, None) => Err("multiplier_selector"),
        }
    }

    pub fn is_reference(&self) -> bool {
        self.topology == MultiplierTopology::Reference
    }

    pub fn is_quotient_stream(&self) -> bool {
        self.topology == MultiplierTopology::QuotientStream
    }

    pub fn topology_name(&self) -> &'static str {
        match self.topology {
            MultiplierTopology::Reference => "reference",
            MultiplierTopology::QuotientStream => "quotient_stream",
            MultiplierTopology::SplitStepCompare => "split_step_compare",
        }
    }

    pub fn describe(&self) -> Value {
        json!({
            "topology": self.topology_name(),
            "profile": self.profile,
            "scratch_eliminated": self.is_quotient_stream(),
            "coherent_admitted": true
        })
    }
}

fn eval_product_unit_for_topo(
    kernel: &mut ExtKernel,
    request: &Value,
    x: u64,
    z: u64,
    controlled: bool,
) -> Result<(ExtUnit, [u64; 2])> {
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

/// Assemble `quotient_stream` topology on both `.grow` and `.shave`
/// modules and BOTH coherent and semiclassical readouts (100% float-free!).
/// Eliminates the `scratch` register (`scratch = 0`), replacing Steps 3-4 with streamed quotient-bit reduction.
pub fn assemble_quotient_stream_ext(
    roles: &Value,
    mult: &MultiplierSpec,
    n: u64,
    work: u64,
    spec: &ExponentSpec,
    tail: Tail,
    fourier: &Value,
    multi_mode: bool,
) -> Result<Value> {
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
     -> Result<(Value, u64)> {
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

    // Quotient-stream products: step1(n+1, w+1), step5(n+2, w+1), step2(w+1, n+2). Step 4 has no product pair: the
    // scratch-free wiring compares D * 2^w with N * W digit by digit (lane Q "W1", priced in `own` below).
    let census = super::quotient_census::round(n, work).ok_or("geometry")?;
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
    // Zero-cost eliminated scratch placeholder (keeps role schema intact while saving n+work+3 qubits!).
    parts.push(json!({
        "role": "scratch",
        "count": 0,
        "base_T": "0",
        "rotations": "0",
        "phase_extra": 0,
        "per_call": {"base_T": "0", "rotations": "0"},
        "reference": {"kernel": "quotient_stream_eliminated", "scratch_width": 0}
    }));
    // Steps 3 + 4 of every round: ForShor's verified scratch-free lowering (`Shor.AF.Quotient`), priced by its Lean census
    // bounds at 4 T per Toffoli, with clean peak `valid + greater + indexWidth(w)` index bits.
    let own = ExtUnit {
        base: Nat::from(census.t),
        rotations: Nat::zero(),
        peak: census.clean_peak,
        reference: json!({
            "kernel": "quotient_stream_w1",
            "profile": mult.profile,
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
    let mut allocate = |name: &str, sz: u64| -> Result<u64> {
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
            "profile": mult.profile,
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

/// Assemble `split_step_compare` topology on both `.grow`
/// and `.shave` modules and BOTH coherent and semiclassical readouts (100% float-free!).
/// Splits Step 4 across high/low halves of `scratch` (`hi = floor(S/2)`, `lo = S - hi`) with a 1-qubit `split_carry`.
pub fn assemble_split_step_compare_ext(
    roles: &Value,
    mult: &MultiplierSpec,
    n: u64,
    work: u64,
    spec: &ExponentSpec,
    tail: Tail,
    fourier: &Value,
    multi_mode: bool,
) -> Result<Value> {
    if n < 2 || work <= n || spec.total_rounds() == 0 {
        return Err("geometry");
    }
    let scratch = n
        .checked_add(work)
        .and_then(|v| v.checked_add(3))
        .ok_or("assembly_geometry_or_count_limit")?;
    let split_hi = (scratch / 2).max(2);
    let split_lo = scratch.saturating_sub(split_hi).max(2);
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
     -> Result<(Value, u64)> {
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
    let mut u4 = ExtUnit {
        base: u4_lo.base + u4_hi.base,
        rotations: u4_lo.rotations + u4_hi.rotations,
        peak: u4_lo.peak.max(u4_hi.peak),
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
    own.base += Nat::from(4 * (split_hi + 2));
    own.reference["topology"] = json!("split_step_compare");
    own.reference["profile"] = json!(mult.profile);
    own.reference["split_widths"] = json!([split_lo, split_hi]);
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
    let mut allocate = |name: &str, sz: u64| -> Result<u64> {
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
            "profile": mult.profile,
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
