//! H1 scratch template, with independently bound kernels at the eight sites.
//! The caller supplies expanded, normalized B1.5 requests. Each kernel is
//! evaluated only on its own operands. Calls are serial and restore borrowed
//! wires; capacities are maxima within an owner, never across owners.
#![forbid(unsafe_code)]

mod fourier;
mod frame;
pub mod plan;
pub mod quotient_census;
pub mod topologies;
pub use frame::{Readout, ReadoutMulti};

mod arithmetic;
use native_j5param::walk;
use native_param::{placement, product as fold, table};

use arithmetic::{Arithmetic, Choices};
use fold::{Engine, Route, Summary};
use forshor_schema::PricedAdder;
use num_bigint::{BigInt, BigUint as Nat};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use walk::Walk;

type Result<T> = std::result::Result<T, String>;

const DATA: usize = 0;
const WORK: usize = 1;
const SCRATCH: usize = 2;
const REGISTERS: [&str; 4] = ["data", "work", "scratch", "exponent"];

// H1's public product API omits QFT and balanced placement. Bind the same
// checked table and ordered route to both of its native source recurrences.
struct Census {
    tables: Vec<table::Table>,
    root: Route,
    engine: Engine,
    choices: Choices,
}

impl Census {
    fn new(mut request: Value, signed: bool) -> Result<Self> {
        // Validate the actual arithmetic switches, then use H1 only for
        // representation constraints and the unmodified cost baseline.
        let raw = serde_json::to_vec(&request).map_err(|e| e.to_string())?;
        let proof = forshor_product::Session::default().check(&raw);
        if proof["ok"] != true || proof["state"] != "structural" {
            return Err(format!("B1.5: {}", proof["reason"]));
        }
        let choices = Choices::new(&request, signed)?;
        request["scratch_negation"] = json!(false);
        request["sliced_add"] = json!(false);
        native_param::validate(&request)?;
        let bands = Vec::deserialize(&request["bands"]).map_err(|e| e.to_string())?;
        let tables = table::compile(bands)?;
        let root = if let Some(tree) = request.get("tree") {
            let words = Vec::deserialize(tree).map_err(|e| e.to_string())?;
            Route::parse(&mut words.as_slice(), &tables, 0)?
        } else {
            Route::Bands
        };
        Ok(Self {
            tables,
            root,
            engine: Engine::for_request(&request).map_err(|e| e.to_string())?,
            choices,
        })
    }

    fn pp(&mut self, x: u64, z: u64) -> Result<Summary> {
        let mut p = self.engine.product(&self.tables, &self.root, x, z)?;
        Self::signed_view(&mut p, self.choices.signed);
        if self.choices.scratch || self.choices.sliced {
            // Same recurrence, with each node's own scratch from the
            // operations actually executed (scratch negation / sliced adds).
            p.peak = self
                .choices
                .product(&self.tables, &self.root, x, z, 0)?
                .peak;
        }
        Ok(p)
    }

    /// A signed tree runs the signed shell at every leaf: its peak is the
    /// signed recurrence, not the product one plus a flat excess.
    fn signed_view(p: &mut Summary, signed: bool) {
        if signed {
            p.peak = p.signed_peak;
            p.signed_workspace = 0;
        }
    }
}

enum Kernel {
    Terminal { signed: bool },
    Grow(Census),
    Internal(Walk),
}

fn signed_terminal(request: &Value) -> bool {
    request["terminal"] == true
        && request["leaf_method"] == "signed"
        && request.as_object().is_some_and(|object| object.len() == 2)
}

impl Kernel {
    fn qualify(request: &Value) -> Result<Self> {
        if request == "leaf" {
            return Ok(Self::Terminal { signed: false });
        }
        if signed_terminal(request) {
            return Ok(Self::Terminal { signed: true });
        }
        if request["mode"] != "PhaseProduct"
            || request["exact_widths"] != true
            || !request["scratch_negation"].is_boolean()
            || request.get("sliced_add").is_some_and(|v| !v.is_boolean())
        {
            return Err("expected normalized exact PhaseProduct".into());
        }
        let signed = match request.get("leaf_method") {
            None => false,
            Some(value) if value == "signed" => true,
            _ => return Err("expected leaf_method: signed or omitted".into()),
        };
        match request["overflow"].as_str() {
            Some("grow") => {
                if request["scratch_negation"] == true && request["sliced_add"] == true {
                    return Err(
                        "B1.5 does not support scratch and sliced together in one kernel".into(),
                    );
                }
                let mut raw = request.clone();
                raw.as_object_mut()
                    .ok_or("expected PP object")?
                    .remove("leaf_method");
                Ok(Self::Grow(Census::new(raw, signed)?))
            }
            Some("shave") => {
                if signed {
                    return Err("shave uses internal-borrow grids, not product leaves".into());
                }
                // Includes the B1.5 matrix, restoration and column checks.
                native_j5param::validate(request)?;
                let bands = request["bands"].as_array().ok_or("bands")?;
                let adder = PricedAdder::priced(request.get("adder")).ok_or("adder")?;
                let tap_merge = request
                    .get("tap_merge")
                    .and_then(Value::as_bool)
                    .or_else(|| request.get("u4_merge").and_then(Value::as_bool))
                    .unwrap_or(false);
                Ok(Self::Internal(
                    Walk::new(bands)?
                        .with_adder(adder)
                        .with_tap_merge(tap_merge),
                ))
            }
            _ => Err("expected grow or shave".into()),
        }
    }
}

/// Plan-time checks share the exact assembly parser and B1.5 structural gate.
/// Actual operand bounds, reserve guards and count overflow depend on the size.
/// Accepts `"leaf"`, `{"terminal":true,"leaf_method":"signed"}`, or normalized
/// exact PhaseProduct. Grow bands/trees may add `leaf_method:"signed"` and
/// enable at most one of scratch negation and sliced addition. Shave uses
/// internal-borrow grids and supports neither arithmetic switch nor a shell.
pub fn validate_kernel(request: &Value) -> Result<()> {
    Kernel::qualify(request).map(drop)
}

/// A compiled ordinary product program, reusable at each distinct twiddle
/// width. Consumers own the signed-extension and compensation conventions.
pub struct Products(Kernel);

pub struct ProductCost {
    pub base: u64,
    pub rotations: u64,
    pub reserve: [u64; 2],
    pub peak: u64,
}

impl Products {
    pub fn new(request: &Value) -> Result<Self> {
        if request.get("leaf_method").is_some()
            || request["scratch_negation"] == true
            || request["sliced_add"] == true
        {
            return Err("ordinary product required".into());
        }
        Ok(Self(Kernel::qualify(request)?))
    }

    pub fn internal(&self) -> bool {
        matches!(self.0, Kernel::Internal(_))
    }
    pub fn grow(&self) -> bool {
        matches!(self.0, Kernel::Grow(_))
    }

    pub fn signed(&mut self, x: u64, z: u64, control: bool) -> Result<ProductCost> {
        if x.min(z) == 0 || x.max(z) > native_param::MAX_WIDTH {
            return Err("product width".into());
        }
        let mut summary = match &mut self.0 {
            Kernel::Grow(census) => census.pp(x, z)?,
            Kernel::Terminal { .. } => Summary::leaf(x, z),
            Kernel::Internal(walk) => {
                let counts = walk.signed(x as u32, z as u32)?.control(control)?;
                let (base, rotations) = counts.charge()?;
                return Ok(ProductCost {
                    base,
                    rotations,
                    reserve: [0, 0],
                    peak: counts.workspace(),
                });
            }
        };
        if control {
            summary.cost = summary.cost.controlled()?;
        }
        Ok(ProductCost {
            base: summary.cost.base,
            rotations: summary.cost.rotations,
            reserve: [summary.rx, summary.rz],
            peak: summary.peak,
        })
    }
}

#[derive(Default)]
struct Unit {
    base: Nat,
    rotations: Nat,
    peak: u64,
    serial: u64,
    signed_saving: Nat,
    reference: Value,
}

impl Unit {
    fn sign(&mut self, saving: Nat, workspace: u64) -> Result<()> {
        if saving > self.base {
            return Err("signed product saving exceeds charge".into());
        }
        self.reference["leaf_method"] = json!("signed");
        self.reference["active"]["signed"] = json!(saving != Nat::default());
        self.reference["signed_saving_T_per_call"] = json!(saving.to_string());
        self.reference["signed_workspace"] = json!(workspace);
        self.reference["native_peak"] = json!(self.peak);
        self.base -= &saving;
        self.signed_saving = saving;
        // G1 takes the phase-local maximum charge over *executed* leaves.
        // Its live bound adds this to the phase peak. On disjoint wires the
        // leaf and a restored table row can reuse the same serial window.
        self.peak = self
            .peak
            .checked_add(workspace)
            .ok_or("signed peak overflow")?;
        self.serial = self.serial.max(workspace);
        Ok(())
    }

    fn adjust(
        &mut self,
        choices: &Choices,
        p: Summary,
        ops: Arithmetic,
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
                return Err("arithmetic replacement exceeds charge".into());
            }
            self.base -= &removed;
            self.base += &replacement;
            self.serial = ops.serial;
            self.reference["active"][key] = json!(ops.count > 0);
            let saved = (BigInt::from(ops.removed) - BigInt::from(ops.replacement)) * copies;
            self.reference[key] = json!({"active_bands":ops.active_bands,
                "operations_per_call":(Nat::from(ops.count)*copies).to_string(),
                "removed_T_per_call":removed.to_string(), "replacement_T_per_call":replacement.to_string(),
                "saved_T_per_call":saved.to_string(), "serial_workspace":ops.serial});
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
        json!({"role":role, "count":count,
            "base_T":(&self.base * &times).to_string(),
            "rotations":(&self.rotations * &times).to_string(),
            "phase_extra":self.peak, "reference":self.reference,
            "per_call":{"base_T":self.base.to_string(),"rotations":self.rotations.to_string()}})
    }
}

// H1 cli/size/algebra.rs: exact terminal without the CLI's price model.
// Sum twiddles by depth to keep the unrestricted terminal path logarithmic.
fn terminal(x: u64, z: u64, controlled: bool) -> (Nat, Nat) {
    let rotations = Nat::from(x) + z;
    let product = Nat::from(x) * z * 2u32 - x.max(z);
    let mut base = (product + &rotations * 2u32 - 2u32) * 8u32;
    if controlled {
        base += &rotations * 4u32;
    }
    (base, rotations)
}

fn twiddles(width: u64, mut visit: impl FnMut(u64, u64, u64) -> Result<()>) -> Result<()> {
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

// The unrestricted terminal path can exceed the policy engine's u64 T range.
fn signed_leaf(x: u64, z: u64) -> Result<(Nat, u64)> {
    let (x, z) = (u128::from(x), u128::from(z));
    let saving = 16 * (x + z) - 8 * x.max(z) - 16;
    let extra = u128::from(fold::signed_need(x as u64, z as u64))
        .saturating_sub(u128::from(fold::product_need(x as u64, z as u64)));
    Ok((
        saving.into(),
        u64::try_from(extra).map_err(|_| "signed workspace overflow")?,
    ))
}

fn transform(kernel: &mut Kernel, width: u64) -> Result<(Unit, u64)> {
    let split = if width > 1 { 2 } else { 0 };
    let mut unit = Unit::default();
    let reserve = match kernel {
        Kernel::Terminal { signed } => {
            unit.reference = json!({"kernel":"unbalanced_terminal"});
            let mut saving = Nat::default();
            let mut need = 0u64;
            twiddles(width, |x, z, copies| {
                let (t, r) = terminal(x, z, false);
                unit.base += t * copies;
                unit.rotations += r * copies;
                // Each twiddle product holds what its own leaf circuit holds.
                need = need.max(if *signed {
                    fold::signed_need(x, z)
                } else {
                    fold::product_need(x, z)
                });
                if *signed {
                    let (delta, _) = signed_leaf(x, z)?;
                    saving += delta * copies;
                }
                Ok(())
            })?;
            unit.peak = split + need;
            if *signed {
                unit.sign(saving, 0)?;
            }
            // H1 rectangular always provisions a pair, even for IQFT(1).
            2
        }
        Kernel::Grow(c) => {
            let mut q = c.engine.qft(&c.tables, &c.root, width)?;
            Census::signed_view(&mut q, c.choices.signed);
            unit.base = q.cost.base.into();
            unit.rotations = q.cost.rotations.into();
            unit.peak = q.peak;
            unit.reference = json!({"kernel":"grow", "half_reserves":[q.rx,q.rz]});
            let mut ops = Arithmetic::default();
            if c.choices.scratch || c.choices.sliced {
                twiddles(width, |x, z, copies| {
                    ops.include(c.choices.product(&c.tables, &c.root, x, z, 0)?, copies)
                })?;
                unit.peak = split + ops.peak;
            }
            unit.adjust(&c.choices, q, ops, 1)?;
            q.workspace()?
        }
        Kernel::Internal(walk) => {
            let counts = walk.qft(width as u32)?;
            let (t, r) = counts.charge()?;
            unit.base = t.into();
            unit.rotations = r.into();
            // A Gidney adder's carries are transient workspace, never a reserve.
            unit.peak = split + counts.workspace();
            unit.reference = json!({"kernel":"internal_borrow", "counters":counts});
            split
        }
    };
    unit.reference["signed_twiddles"] = json!(width - 1);
    unit.reference["workspace"] = json!(reserve);
    Ok((unit, reserve))
}

struct Product {
    role: &'static str,
    x: u64,
    z: u64,
    owners: [usize; 2],
    controlled: bool,
    count: u128,
}

impl Product {
    fn evaluate(&self, kernel: &mut Kernel, plain: Summary, caps: [u64; 2]) -> Result<Unit> {
        let (x, z, controlled) = (self.x, self.z, self.controlled);
        match kernel {
            Kernel::Terminal { signed } => {
                let (base, rotations) = terminal(x, z, controlled);
                let mut unit = Unit {
                    base,
                    rotations,
                    // The leaf circuit's own ancillas (product register, row,
                    // carries; or the signed shell) over the two split bits.
                    peak: 2 + if *signed { fold::signed_need(x, z) } else { fold::product_need(x, z) },
                    reference: json!({"kernel":"unbalanced_terminal", "signed":[x,z]}),
                    ..Unit::default()
                };
                if *signed {
                    let (saving, _) = signed_leaf(x, z)?;
                    unit.sign(saving, 0)?;
                }
                Ok(unit)
            }
            Kernel::Internal(walk) => {
                // Strip only at the four unsigned macro-sites. Apply control
                // after compensation, including the linear term per grid leaf.
                let counters = walk
                    .strip((x - 1) as u32, (z - 1) as u32)?
                    .control(controlled)?;
                let (base, rotations) = counters.charge()?;
                Ok(Unit {
                    base: base.into(),
                    rotations: rotations.into(),
                    peak: counters.workspace(),
                    reference: json!({"kernel":"internal_borrow", "unsigned_strip":[x-1,z-1],
                        "ratio":1,"counters":counters}),
                    ..Unit::default()
                })
            }
            Kernel::Grow(census) => {
                let p = placement::select_with(|a, b| census.pp(a, b), x, z, plain, (caps[0], caps[1]))?;
                let mut selected = plain;
                let square = if let Some(plan) = placement::plan(x.max(z), x.min(z)) {
                    let s = census.pp(plan.side, plan.side)?;
                    if p.square.is_some() {
                        selected = s;
                    }
                    Some(json!({"side":plan.side, "copies":plan.copies,
                        "wide_first":if x > z {"x"} else {"z"},
                        "padding_wide_narrow":[plan.wide_pad,plan.narrow_pad],
                        "reserve_wide_narrow":[s.rx,s.rz]}))
                } else {
                    None
                };
                let cost = if controlled {
                    p.cost.controlled()?
                } else {
                    p.cost
                };
                let (xw, zw) = (p.square.unwrap_or(x), p.square.unwrap_or(z));
                let mut unit = Unit {
                    base: Nat::from(cost.base) * p.copies,
                    rotations: Nat::from(cost.rotations) * p.copies,
                    peak: p.nominal.max(p.selected),
                    reference: json!({"kernel":"grow", "plain_reserve":[plain.rx,plain.rz],
                        "available":caps, "candidate":square,
                        "placement":if p.square.is_some() {"balanced"} else {"rectangle"},
                        "nominal_extra":p.nominal, "selected_extra":p.selected,
                        "expansion":[{"xw":xw,"zw":zw,
                            "count":p.copies,"base_T":cost.base,"rotations":cost.rotations}]}),
                    ..Unit::default()
                };
                let ops = census
                    .choices
                    .product(&census.tables, &census.root, xw, zw, 0)?;
                unit.adjust(&census.choices, selected, ops, p.copies)?;
                if census.choices.signed || census.choices.sliced || census.choices.scratch {
                    let revised =
                        u64::try_from(&unit.base / p.copies).map_err(|_| "expansion overflow")?;
                    unit.reference["expansion"][0]["base_T"] = json!(revised);
                }
                Ok(unit)
            }
        }
    }
}

/// The template's adders follow the product modules' adder: Gidney only when
/// every product module selects it, else Cuccaro (the default).
pub fn template_adder(roles: &Value) -> std::result::Result<PricedAdder, &'static str> {
    let mut modules = roles
        .as_object()
        .into_iter()
        .flat_map(|m| m.values())
        .filter(|v| v.get("bands").is_some())
        .peekable();
    if modules.peek().is_none() {
        return Ok(PricedAdder::Cuccaro);
    }
    let mut all_gidney = true;
    for v in modules {
        all_gidney &= PricedAdder::priced(v.get("adder")).ok_or("adder")?.is_gidney();
    }
    Ok(PricedAdder::from_bool(all_gidney))
}

/// The template's own arithmetic per round: its adders (`template_adders`,
/// the same adder law as the products) and six negations. Peak: the widest
/// adder's ancillas, at least the negations' 3.
fn own(n: u64, scratch: u64, adder: PricedAdder) -> Unit {
    let (base, peak, reference) = own_cost(n, scratch, adder);
    Unit { base, rotations: Nat::default(), peak, reference, ..Unit::default() }
}

/// (base T, peak, reference) of the template's own arithmetic per round.
pub fn own_cost(n: u64, scratch: u64, adder: PricedAdder) -> (Nat, u64, Value) {
    let negate = Nat::from(fold::negate(scratch));
    let (units, anc) = fold::template_adders(n, scratch, adder);
    let adders = Nat::from(units);
    (
        (&adders + &negate * 6u32) * 4u32,
        anc.max(3),
        json!({"kernel":"template", "adders":adders.to_string(),
            "adder": adder.id(),
            "negations":6, "negate_toffoli":negate.to_string(), "scratch_width":scratch}),
    )
}

fn bind(unit: &mut Unit, request: &Value, x: u64, z: u64, controlled: bool) -> Result<()> {
    unit.reference["xw"] = json!(x);
    unit.reference["zw"] = json!(z);
    unit.reference["controlled"] = json!(controlled);
    if request != "leaf" {
        let bytes = serde_json::to_vec(request).map_err(|e| e.to_string())?;
        unit.reference["request_sha256"] = json!(format!("{:x}", Sha256::digest(bytes)));
    }
    Ok(())
}

pub use forshor_schema::Tail;

/// One shot before synthesis. All part charges include multiplicity. Policy
/// dimensions have H1's 2^20 envelope (measured rounds are a multiplicity,
/// never a discarded IQFT). Terminal-only inputs are limited by u64 layout.
pub fn derive(roles: &Value, n: u64, work: u64, rounds: u64, measured: bool) -> Result<Value> {
    assemble(
        roles,
        n,
        work,
        rounds,
        if measured {
            Tail::Feedback
        } else {
            Tail::Split
        },
    )
}

pub fn assemble(roles: &Value, n: u64, work: u64, rounds: u64, tail: Tail) -> Result<Value> {
    assemble_selected(roles, n, work, rounds, tail, &json!({}))
}

/// Resolve each Fourier site before deriving owner capacities and testing
/// balanced placements. An empty selection retains the original ledger.
pub fn assemble_selected(
    roles: &Value,
    n: u64,
    work: u64,
    rounds: u64,
    tail: Tail,
    fourier: &Value,
) -> Result<Value> {
    let inputs = roles.as_object().ok_or("expected role object")?;
    let expected_roles = if tail == Tail::Split { 8 } else { 7 };
    if inputs.len() != expected_roles {
        return Err("unexpected role set".into());
    }
    if n < 2 || work <= n || rounds == 0 {
        return Err("require n >= 2, work > n and rounds >= 1".into());
    }
    let scratch = n
        .checked_add(work)
        .and_then(|v| v.checked_add(3))
        .ok_or("scratch overflow")?;
    let extended = scratch.checked_add(1).ok_or("scratch extension overflow")?;
    let exponent = if tail == Tail::Feedback { 1 } else { rounds };
    // Body registers are n + work + scratch + 2 = 2*scratch - 1.
    // Reject impossible layouts before any u64 QFT width is incremented.
    if 2 * u128::from(scratch) - 1 + u128::from(exponent) > u128::from(u64::MAX) {
        return Err("register overflow".into());
    }
    if inputs
        .values()
        .any(|kernel| kernel != "leaf" && !signed_terminal(kernel))
        && extended.max(exponent) > native_param::MAX_WIDTH.min(native_j5param::MAX_WIDTH)
    {
        return Err("policy width limit".into());
    }
    let m = u128::from(rounds);
    let body = plan::body(plan::Comparator::Scratch);
    let mut drivers = fourier::Drivers::new(roles, fourier, [n + 1, work, scratch, exponent])?;
    let readout = Readout::bind_with(roles, rounds, tail, &mut drivers)?;
    let mut products = Vec::new();
    for role in ["step1", "step5", "step2", "step4"] {
        let site = body
            .iter()
            .find(|s| s.role == role)
            .ok_or("missing product site")?;
        let (x, z) = site.widths(n, work);
        let owners = match role {
            "step1" | "step5" => [DATA, WORK],
            "step2" => [WORK, DATA],
            _ => [WORK, SCRATCH],
        };
        products.push(Product {
            role,
            x,
            z,
            owners,
            controlled: site.controlled,
            count: m * u128::from(site.copies),
        });
    }
    let mut reserve = [0; 3];
    let mut transforms = Vec::with_capacity(3);
    for i in [DATA, WORK, SCRATCH] {
        let mut sites = body.iter().filter(|s| s.role == REGISTERS[i]);
        let first = sites.next().ok_or("missing transform")?;
        let (width, _) = first.widths(n, work);
        let count = m * u128::from(first.copies + sites.map(|s| s.copies).sum::<u64>());
        let role = REGISTERS[i];
        let (part, workspace) = fourier::compile(&mut drivers, role, &roles[role], width, count)?;
        reserve[i] = workspace;
        transforms.push(part);
    }

    // Pass 1: every product needs an extension on each operand. Provision
    // rectangular fallback even if a guarded square will ultimately fit.
    let mut pending = Vec::with_capacity(4);
    for product in products {
        let mut kernel =
            Kernel::qualify(&roles[product.role]).map_err(|e| format!("{}: {e}", product.role))?;
        let plain = match &mut kernel {
            Kernel::Grow(census) => census.pp(product.x, product.z)?,
            _ => Summary::default(),
        };
        for (i, need) in product.owners.into_iter().zip([plain.rx, plain.rz]) {
            reserve[i] = reserve[i].max(need.checked_add(1).ok_or("extension overflow")?);
        }
        pending.push((product, kernel, plain));
    }
    // Pass 2: placement sees the two final capacities, less the extensions.
    // No reserve from the exponent or an unrelated owner can satisfy a guard.
    let mut parts = Vec::with_capacity(9);
    for (product, mut kernel, plain) in pending {
        let caps = product.owners.map(|i| reserve[i] - 1);
        let mut unit = product.evaluate(&mut kernel, plain, caps)?;
        bind(
            &mut unit,
            &roles[product.role],
            product.x,
            product.z,
            product.controlled,
        )?;
        unit.reference["owners"] = json!(product.owners.map(|i| REGISTERS[i]));
        parts.push(unit.part(product.role, product.count));
    }
    parts.extend(transforms);
    parts.push(own(n, scratch, template_adder(roles)?).part("own", m));
    let ledger = readout.finish(
        parts,
        &[
            ("data", n + 1),
            ("work", work),
            ("scratch", scratch),
            ("flag", 1),
        ],
        &[
            ("data", "data_reserve", reserve[DATA], 0),
            ("work", "work_reserve", reserve[WORK], 0),
            ("scratch", "scratch_reserve", reserve[SCRATCH], 0),
        ],
        scratch,
    )?;
    match drivers {
        Some(drivers) => drivers.finish(ledger),
        None => Ok(ledger),
    }
}

/// Multi-register scratch assembly supporting arbitrary `ExponentSpec`
/// (`[m_0, ..., m_{d-1}]`, coherent `⊗_j IQFT_{m_j}`, sequential 1-wire or interleaved semiclassical).
pub fn assemble_multi(
    roles: &Value,
    n: u64,
    work: u64,
    spec: &forshor_schema::ExponentSpec,
    tail: Tail,
    fourier: &Value,
) -> Result<Value> {
    if n < 2 || work <= n || spec.total_rounds() == 0 {
        return Err("require n >= 2, work > n and positive total rounds".into());
    }
    let inputs = roles.as_object().ok_or("expected role object")?;
    let expected_roles = if tail == Tail::Split { 8 } else { 7 };
    if inputs.len() != expected_roles {
        return Err("unexpected role set".into());
    }
    let scratch = n
        .checked_add(work)
        .and_then(|v| v.checked_add(3))
        .ok_or("scratch overflow")?;
    let extended = scratch.checked_add(1).ok_or("scratch extension overflow")?;
    let control_wires = spec.control_wires();
    if 2 * u128::from(scratch) - 1 + u128::from(control_wires) > u128::from(u64::MAX) {
        return Err("register overflow".into());
    }
    if inputs
        .values()
        .any(|kernel| kernel != "leaf" && !signed_terminal(kernel))
        && extended.max(spec.max_width()) > native_param::MAX_WIDTH.min(native_j5param::MAX_WIDTH)
    {
        return Err("policy width limit".into());
    }
    let m = u128::from(spec.total_rounds());
    let body = plan::body(plan::Comparator::Scratch);
    let mut drivers = fourier::Drivers::new(roles, fourier, [n + 1, work, scratch, spec.max_width()])?;
    let readout = ReadoutMulti::bind_with(roles, spec, tail, &mut drivers)?;
    let mut products = Vec::new();
    for role in ["step1", "step5", "step2", "step4"] {
        let site = body
            .iter()
            .find(|s| s.role == role)
            .ok_or("missing product site")?;
        let (x, z) = site.widths(n, work);
        let owners = match role {
            "step1" | "step5" => [DATA, WORK],
            "step2" => [WORK, DATA],
            _ => [WORK, SCRATCH],
        };
        products.push(Product {
            role,
            x,
            z,
            owners,
            controlled: site.controlled,
            count: m * u128::from(site.copies),
        });
    }
    let mut reserve = [0; 3];
    let mut transforms = Vec::with_capacity(3);
    for i in [DATA, WORK, SCRATCH] {
        let mut sites = body.iter().filter(|s| s.role == REGISTERS[i]);
        let first = sites.next().ok_or("missing transform")?;
        let (width, _) = first.widths(n, work);
        let count = m * u128::from(first.copies + sites.map(|s| s.copies).sum::<u64>());
        let role = REGISTERS[i];
        let (part, workspace) = fourier::compile(&mut drivers, role, &roles[role], width, count)?;
        reserve[i] = workspace;
        transforms.push(part);
    }
    let mut pending = Vec::with_capacity(4);
    for product in products {
        let mut kernel =
            Kernel::qualify(&roles[product.role]).map_err(|e| format!("{}: {e}", product.role))?;
        let plain = match &mut kernel {
            Kernel::Grow(census) => census.pp(product.x, product.z)?,
            _ => Summary::default(),
        };
        for (i, need) in product.owners.into_iter().zip([plain.rx, plain.rz]) {
            reserve[i] = reserve[i].max(need.checked_add(1).ok_or("extension overflow")?);
        }
        pending.push((product, kernel, plain));
    }
    let mut parts = Vec::with_capacity(8 + spec.widths.len());
    for (product, mut kernel, plain) in pending {
        let caps = product.owners.map(|i| reserve[i] - 1);
        let mut unit = product.evaluate(&mut kernel, plain, caps)?;
        bind(&mut unit, &roles[product.role], product.x, product.z, product.controlled)?;
        unit.reference["owners"] = json!(product.owners.map(|i| REGISTERS[i]));
        parts.push(unit.part(product.role, product.count));
    }
    parts.extend(transforms);
    parts.push(own(n, scratch, template_adder(roles)?).part("own", m));
    let ledger = readout.finish(
        parts,
        &[
            ("data", n + 1),
            ("work", work),
            ("scratch", scratch),
            ("flag", 1),
        ],
        &[
            ("data", "data_reserve", reserve[DATA], 0),
            ("work", "work_reserve", reserve[WORK], 0),
            ("scratch", "scratch_reserve", reserve[SCRATCH], 0),
        ],
        scratch,
        spec,
    )?;
    match drivers {
        Some(drivers) => drivers.finish(ledger),
        None => Ok(ledger),
    }
}

#[cfg(test)]
mod tests;
