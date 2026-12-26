//! Variable-width G1 grow census. The caller must validate the original PP
//! tables with B1.5 (including identities, points, and restoration) first.
#![forbid(unsafe_code)]

pub mod placement;
pub mod product;
pub mod table;
use product as fold;

use fold::{negate, Cost, Engine, Route, Summary};
use serde::Deserialize;
use serde_json::{json, Value};

type Result<T> = std::result::Result<T, String>;

// Bounds both BigUint shifts and the unchecked local arithmetic of the G1
// primitives. Recursive costs, reserves and multiplicities use checked folds.
pub const MAX_WIDTH: u64 = 1 << 20;

fn width(w: u64) -> Result<()> {
    if !(1..=MAX_WIDTH).contains(&w) {
        return Err(format!("expected width in 1..={MAX_WIDTH}, got {w}"));
    }
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    mode: String,
    bands: Vec<table::Band>,
    tree: Option<Vec<usize>>,
    #[serde(default = "exact_default")]
    exact_widths: bool,
    #[serde(default = "overflow_default")]
    overflow: String,
    #[serde(default)]
    scratch_negation: bool,
    #[serde(default)]
    sliced_add: bool,
    #[serde(default)]
    adder: Option<String>,
}

fn exact_default() -> bool {
    true
}

fn overflow_default() -> String {
    "grow".into()
}

/// Check representation constraints, including tree depth, before plan issue.
pub fn validate(request: &Value) -> Result<()> {
    Census::new(request).map(drop)
}

struct Census {
    tables: Vec<table::Table>,
    root: Route,
    engine: Engine,
}

impl Census {
    fn new(request: &Value) -> Result<Self> {
        let bands = request["bands"].as_array().ok_or("expected PP bands")?;
        if !bands.iter().all(Value::is_object) {
            return Err("expected named PP band fields".into());
        }
        if let Some(tree) = request.get("tree") {
            if tree.as_array().is_none_or(|words| words.len() > 1_000_000) {
                return Err("invalid tree or census tree length limit".into());
            }
        }
        let req = Request::deserialize(request).map_err(|e| format!("census request: {e}"))?;
        if req.mode != "PhaseProduct"
            || !req.exact_widths
            || req.overflow != "grow"
            || req.scratch_negation
            || req.sliced_add
            || !matches!(req.adder.as_deref(), None | Some("cuccaro") | Some("gidney"))
        {
            return Err("expected exact grow PP, one-qubit negation and unsliced addition".into());
        }
        let tables = table::compile(req.bands)?;
        let root = if let Some(words) = req.tree {
            let mut input = words.as_slice();
            let parsed = Route::parse(&mut input, &tables, 0)?;
            if !input.is_empty() {
                return Err("trailing tree data".into());
            }
            parsed
        } else {
            Route::Bands
        };
        Ok(Self {
            tables,
            root,
            engine: Engine::for_request(request).map_err(|e| e.to_string())?,
        })
    }

    fn pp(&mut self, x: u64, z: u64) -> Result<Summary> {
        self.engine.product(&self.tables, &self.root, x, z)
    }

    fn qft(&mut self, n: u64) -> Result<Summary> {
        self.engine.qft(&self.tables, &self.root, n)
    }
}

/// One signed rectangular product, excluding the operands and control wire.
pub fn product(request: &Value, x: u64, z: u64, controlled: bool) -> Result<Value> {
    width(x)?;
    width(z)?;
    let summary = Census::new(request)?.pp(x, z)?;
    let mut cost = summary.cost;
    if controlled {
        cost = cost.controlled()?;
    }
    Ok(json!({"xw":x, "zw":z, "controlled":controlled,
        "base_T":cost.base, "rotations":cost.rotations, "peak_extra":summary.peak,
        "reserve_x":summary.rx, "reserve_z":summary.rz}))
}

/// One scratch order-finding skeleton. `rounds` is the supplied exponent
/// width, independent of the data and work widths. No precision claim.
pub fn derive(request: &Value, n: u64, work: u64, rounds: u64) -> Result<Value> {
    width(n)?;
    width(work)?;
    width(rounds)?;
    if work <= n {
        return Err("grow requires work >= n+1".into());
    }
    let scratch = n + work + 3;
    width(scratch + 1)?;
    let side = work + 1;
    let mut census = Census::new(request)?;
    let data_qft = census.qft(n + 1)?;
    let work_qft = census.qft(work)?;
    let iqft = census.qft(rounds)?;
    let scratch_qft = census.qft(scratch)?;
    let step1 = census.pp(n + 1, side)?;
    let step5 = census.pp(n + 2, side)?;
    let step2 = census.pp(side, n + 2)?;
    let step4 = census.pp(side, scratch + 1)?;

    // policy_shor_ir.workspace_need less the bits already in the raw sites.
    // All three QFTs have width >= 2, hence at least two workspace bits.
    let y = (data_qft.workspace()? - 1)
        .max(step1.rx)
        .max(step5.rx)
        .max(step2.rz);
    let w = (work_qft.workspace()? - 1)
        .max(step1.rz)
        .max(step5.rz)
        .max(step2.rx)
        .max(step4.rx);
    let s = (scratch_qft.workspace()? - 1).max(step4.rz);
    let calls = [
        (
            "Step 1: controlled phase product (data+1 x work+1), balanced",
            (n + 1, side),
            step1,
            (y, w),
            true,
            rounds,
        ),
        (
            "Step 5: controlled phase product (data+2 x work+1), balanced",
            (n + 2, side),
            step5,
            (y, w),
            true,
            rounds,
        ),
        (
            "Step 2: phase product (work+1 x data+2), balanced",
            (side, n + 2),
            step2,
            (w, y),
            false,
            rounds,
        ),
        (
            "Step 4 cmpLtNW: phase product (work+1 x scratch+1), balanced",
            (side, scratch + 1),
            step4,
            (w, s),
            false,
            2 * rounds,
        ),
    ];
    let mut parts = Vec::with_capacity(9);
    let mut total = Cost::default();
    // The template step holds its widest adder's ancillas (Gidney: e - 1).
    let mut measured = 3u64
        .max(product::template_adders(n, scratch, census.engine.gidney).1)
        .max(data_qft.peak)
        .max(work_qft.peak)
        .max(scratch_qft.peak);
    for (description, (x, z), plain, caps, controlled, count) in calls {
        let p = placement::select(&mut census, x, z, plain, caps)?;
        let phase_extra = p.nominal.max(p.selected);
        measured = measured.max(phase_extra);
        let mut cost = p.cost;
        let site = if controlled {
            cost = cost.controlled()?;
            "cphase_product"
        } else {
            "phase_product"
        };
        let mut part = Cost::default();
        part.add(cost, p.copies * count)?;
        total.add(part, 1)?;
        parts.push(json!({"site":format!("balanced_{site}"), "description":description,
            "xw":x, "zw":z, "count":count, "base":part.base, "rotations":part.rotations,
            "phase_extra":phase_extra, "nominal_extra":p.nominal, "selected_extra":p.selected,
            "placement":if p.square.is_some() {"balanced"} else {"rectangle"},
            "expansion":[{"site":site,"xw":p.square.unwrap_or(x),"zw":p.square.unwrap_or(z),"count":p.copies}]}));
    }
    for (description, width, count, summary) in [
        ("QFT on data+1", n + 1, 2 * rounds, data_qft),
        ("QFT on work", work, 2 * rounds, work_qft),
        ("final QFT on the exponent register", rounds, 1, iqft),
        (
            "Step 4 cmpLtNW: QFT on scratch",
            scratch,
            4 * rounds,
            scratch_qft,
        ),
    ] {
        let mut part = Cost::default();
        part.add(summary.cost, count)?;
        total.add(part, 1)?;
        parts.push(
            json!({"site":"qft", "description":description, "xw":width, "zw":0,
            "count":count, "base":part.base, "rotations":part.rotations, "expansion":null}),
        );
    }
    // G1's AddScaled destinations: one data+1 and four scratch per round.
    // Six one-qubit-scratch negations; all other own gates are Clifford.
    let own = 4
        * rounds
        * (product::template_adders(n, scratch, census.engine.gidney).0 + 6 * negate(scratch));
    total.add(
        Cost {
            base: own,
            rotations: 0,
        },
        1,
    )?;
    parts.push(json!({"site":"own", "description":"the template's own arithmetic (Step 3 and Step 4 adders, negates; Clifford gates)",
        "xw":null, "zw":null, "count":1, "base":own, "rotations":0, "expansion":null}));

    // Restore the raw sites' consumed bits for the #397 reference layout.
    // The data carry is already in base_registers. A separate, serially
    // reused arithmetic temporary replaces it in the sum of extra wires.
    let base = rounds + n + 1 + work + scratch + 1;
    let coherent = measured.max(iqft.peak);
    let exponent = iqft.workspace()?;
    let data = y.checked_add(2).ok_or("data reserve overflow")?;
    let auxiliary = w.checked_add(1).ok_or("work reserve overflow")?;
    let scratch_reserve = s.checked_add(1).ok_or("scratch reserve overflow")?;
    let arithmetic = data
        .checked_add(auxiliary)
        .and_then(|v| v.checked_add(scratch_reserve))
        .ok_or("arithmetic reserve overflow")?;
    let measured_disjoint = arithmetic.max(measured);
    let coherent_disjoint = arithmetic
        .checked_add(exponent)
        .ok_or("exponent reserve overflow")?
        .max(coherent);
    base.checked_add(coherent_disjoint)
        .ok_or("disjoint layout overflow")?;
    Ok(json!({"parts":parts, "iqft":6,
        "widths":{"xW":rounds,"yW":n,"workW":work,"scratchW":scratch},
        "base_registers":base, "coherent_extra":coherent,"measured_extra":measured,"iqft_extra":iqft.peak,
        "reserve_need":{"exponent":exponent,"data":data,"work":auxiliary,"scratch":scratch_reserve},
        "coherent_disjoint_extra":coherent_disjoint, "measured_disjoint_extra":measured_disjoint}))
}

/// Multi-register grow skeleton over `exponents = [m_0, ..., m_{d-1}]`.
/// Emits `d` separate IQFT rows, scales body sites by `M = sum(exponents)`,
/// and takes `iqft_extra = max_j iqft_j.peak`.
pub fn derive_multi(request: &Value, n: u64, work: u64, exponents: &[u64]) -> Result<Value> {
    width(n)?;
    width(work)?;
    if exponents.is_empty() || exponents.len() > forshor_schema::MAX_REGISTERS {
        return Err("invalid_exponents".into());
    }
    let mut rounds = 0u64;
    for &m_j in exponents {
        width(m_j)?;
        rounds = rounds.checked_add(m_j).ok_or("rounds overflow")?;
    }
    width(rounds)?;
    if work <= n {
        return Err("grow requires work >= n+1".into());
    }
    let scratch = n + work + 3;
    width(scratch + 1)?;
    let side = work + 1;
    let mut census = Census::new(request)?;
    let data_qft = census.qft(n + 1)?;
    let work_qft = census.qft(work)?;
    let scratch_qft = census.qft(scratch)?;
    let mut iqfts = Vec::with_capacity(exponents.len());
    for &m_j in exponents {
        iqfts.push((m_j, census.qft(m_j)?));
    }
    let step1 = census.pp(n + 1, side)?;
    let step5 = census.pp(n + 2, side)?;
    let step2 = census.pp(side, n + 2)?;
    let step4 = census.pp(side, scratch + 1)?;

    let y = (data_qft.workspace()? - 1)
        .max(step1.rx)
        .max(step5.rx)
        .max(step2.rz);
    let w = (work_qft.workspace()? - 1)
        .max(step1.rz)
        .max(step5.rz)
        .max(step2.rx)
        .max(step4.rx);
    let s = (scratch_qft.workspace()? - 1).max(step4.rz);
    let calls = [
        ("Step 1: controlled phase product (data+1 x work+1), balanced", (n + 1, side), step1, (y, w), true, rounds),
        ("Step 5: controlled phase product (data+2 x work+1), balanced", (n + 2, side), step5, (y, w), true, rounds),
        ("Step 2: phase product (work+1 x data+2), balanced", (side, n + 2), step2, (w, y), false, rounds),
        ("Step 4 cmpLtNW: phase product (work+1 x scratch+1), balanced", (side, scratch + 1), step4, (w, s), false, 2 * rounds),
    ];
    let mut parts = Vec::with_capacity(8 + exponents.len());
    let mut total = Cost::default();
    // The template step holds its widest adder's ancillas (Gidney: e - 1).
    let mut measured = 3u64
        .max(product::template_adders(n, scratch, census.engine.gidney).1)
        .max(data_qft.peak)
        .max(work_qft.peak)
        .max(scratch_qft.peak);
    for (description, (x, z), plain, caps, controlled, count) in calls {
        let p = placement::select(&mut census, x, z, plain, caps)?;
        let phase_extra = p.nominal.max(p.selected);
        measured = measured.max(phase_extra);
        let mut cost = p.cost;
        let site = if controlled {
            cost = cost.controlled()?;
            "cphase_product"
        } else {
            "phase_product"
        };
        let mut part = Cost::default();
        part.add(cost, p.copies * count)?;
        total.add(part, 1)?;
        parts.push(json!({"site":format!("balanced_{site}"), "description":description,
            "xw":x, "zw":z, "count":count, "base":part.base, "rotations":part.rotations,
            "phase_extra":phase_extra, "nominal_extra":p.nominal, "selected_extra":p.selected,
            "placement":if p.square.is_some() {"balanced"} else {"rectangle"},
            "expansion":[{"site":site,"xw":p.square.unwrap_or(x),"zw":p.square.unwrap_or(z),"count":p.copies}]}));
    }
    for (description, width, count, summary) in [
        ("QFT on data+1", n + 1, 2 * rounds, data_qft),
        ("QFT on work", work, 2 * rounds, work_qft),
        ("Step 4 cmpLtNW: QFT on scratch", scratch, 4 * rounds, scratch_qft),
    ] {
        let mut part = Cost::default();
        part.add(summary.cost, count)?;
        total.add(part, 1)?;
        parts.push(json!({"site":"qft", "description":description, "xw":width, "zw":0,
            "count":count, "base":part.base, "rotations":part.rotations, "expansion":null}));
    }
    let own = 4
        * rounds
        * (product::template_adders(n, scratch, census.engine.gidney).0 + 6 * negate(scratch));
    total.add(Cost { base: own, rotations: 0 }, 1)?;
    parts.push(json!({"site":"own", "description":"the template's own arithmetic",
        "xw":null, "zw":null, "count":1, "base":own, "rotations":0, "expansion":null}));

    let mut iqft_indices = Vec::with_capacity(iqfts.len());
    let mut iqft_peak = 0u64;
    let mut exp_reserves = Vec::with_capacity(iqfts.len());
    let mut exp_reserve_sum = 0u64;
    for (j, (m_j, summary)) in iqfts.into_iter().enumerate() {
        let mut part = Cost::default();
        part.add(summary.cost, 1)?;
        total.add(part, 1)?;
        iqft_peak = iqft_peak.max(summary.peak);
        let ws = summary.workspace()?;
        exp_reserves.push(ws);
        exp_reserve_sum = exp_reserve_sum.checked_add(ws).ok_or("exponent reserve overflow")?;
        iqft_indices.push(parts.len());
        parts.push(json!({"site":"qft", "description":format!("final QFT on exponent register {j}"),
            "xw":m_j, "zw":0, "count":1, "base":part.base, "rotations":part.rotations, "expansion":null}));
    }
    let base = rounds + n + 1 + work + scratch + 1;
    let coherent = measured.max(iqft_peak);
    let data = y.checked_add(2).ok_or("data reserve overflow")?;
    let auxiliary = w.checked_add(1).ok_or("work reserve overflow")?;
    let scratch_reserve = s.checked_add(1).ok_or("scratch reserve overflow")?;
    let arithmetic = data
        .checked_add(auxiliary)
        .and_then(|v| v.checked_add(scratch_reserve))
        .ok_or("arithmetic reserve overflow")?;
    let measured_disjoint = arithmetic.max(measured);
    let coherent_disjoint = arithmetic
        .checked_add(exp_reserve_sum)
        .ok_or("exponent reserve overflow")?
        .max(coherent);
    base.checked_add(coherent_disjoint).ok_or("disjoint layout overflow")?;
    Ok(json!({
        "parts": parts,
        "iqft_indices": iqft_indices,
        "widths": {"exponents": exponents, "xW": rounds, "yW": n, "workW": work, "scratchW": scratch},
        "base_registers": base,
        "coherent_extra": coherent,
        "measured_extra": measured,
        "iqft_extra": iqft_peak,
        "reserve_need": {"exponents": exp_reserves, "exponent": exp_reserve_sum, "data": data, "work": auxiliary, "scratch": scratch_reserve},
        "coherent_disjoint_extra": coherent_disjoint,
        "measured_disjoint_extra": measured_disjoint
    }))
}
