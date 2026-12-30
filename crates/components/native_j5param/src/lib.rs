//! Variable-width J5 scratch skeleton. The B1.5 check validates the band
//! program at its own width; it supplies neither a scaled price nor a proof
//! for the requested widths. Counts follow #397's literal LowGate convention.
//!
//! Scope: #397 (2ed81b01) shave_provider._shave_coherent, SHIPPED internal
//! borrow, square+strip ratio 1. Each call checks its original request, not
//! a grow-mode projection. A B1.5 refusal (including uncovered_shave), missing
//! column evidence, or integer overflow stops the census. Widths including
//! scratch+1 must fit 1..=MAX_WIDTH. No synthesis, feedback or error model.
//!
//! The variable skeleton uses #102 (183ae1ce) ModularExponentiation/Statement
//! and Compiler/Statement steps 1–5. Its caller supplies the work precision and
//! exponent count; the reference binades use 2n-1 or 2n. The generalization
//! assumes serial, restored calls. It does not transfer the 2048 peak theorem.
#![forbid(unsafe_code)]

pub mod row;
pub mod walk;

use forshor_schema::PricedAdder;
use serde_json::{json, Value};
use walk::{Counts, Walk};

type Result<T> = std::result::Result<T, String>;

// Same envelope as grow. A row has <= 7 sources of <= 2^20 bits and
// <= 7*1024+1 possible NAF digits per source. G1's local u32 block counts
// and u64 adder sums fit; all recursive and repeated counts are checked.
pub const MAX_WIDTH: u64 = 1 << 20;

fn width(value: u64) -> Result<u32> {
    if !(1..=MAX_WIDTH).contains(&value) {
        return Err(format!("J5 width outside 1..={MAX_WIDTH}: {value}"));
    }
    Ok(value as u32)
}

pub fn validate(request: &Value) -> Result<()> {
    checked_walk(request).map(drop)
}

fn checked_walk(request: &Value) -> Result<Walk> {
    if request["mode"] != "PhaseProduct"
        || request["overflow"] != "shave"
        || request.get("tree").is_some()
        || request.get("exact_widths").is_some_and(|v| v != true)
        || request.get("scratch_negation").is_some_and(|v| v != false)
        || request.get("sliced_add").is_some_and(|v| v != false)
    {
        return Err("expected exact shave PP bands, one-qubit negation, unsliced addition".into());
    }
    let bands = request["bands"]
        .as_array()
        .filter(|b| (1..=4096).contains(&b.len()) && b.iter().all(Value::is_object))
        .ok_or("expected 1..=4096 named bands")?;
    let tap_merge = match (request.get("tap_merge"), request.get("u4_merge")) {
        (Some(a), Some(b)) => {
            let av = a.as_bool().ok_or("tap_merge")?;
            let bv = b.as_bool().ok_or("u4_merge")?;
            if av != bv {
                return Err("conflicting_tap_merge".into());
            }
            av
        }
        (Some(a), None) | (None, Some(a)) => a.as_bool().ok_or("tap_merge")?,
        (None, None) => false,
    };
    let mut b15_req = request.clone();
    if let Some(obj) = b15_req.as_object_mut() {
        obj.remove("tap_merge");
        obj.remove("u4_merge");
    }
    let bytes = serde_json::to_vec(&b15_req).map_err(|e| e.to_string())?;
    let evidence = forshor_product::Session::default().check(&bytes);
    if evidence["ok"] != true || evidence["state"] != "structural" {
        let reason = evidence["reason"].as_str().unwrap_or("missing structural evidence");
        return Err(format!("B1.5: {reason}"));
    }
    if evidence["table_evidence"] != "verified_matrix_and_columns" {
        return Err("B1.5 matrix and column evidence required".into());
    }
    let adder = PricedAdder::priced(request.get("adder")).ok_or("adder")?;
    Ok(Walk::new(bands)?.with_adder(adder).with_tap_merge(tap_merge))
}

/// A single signed rectangular product, not the unsigned macro-site strip.
/// Widths already include the sign bits. No external adder or control ancilla.
pub fn product(request: &Value, x: u64, z: u64, controlled: bool) -> Result<Value> {
    let (x, z) = (width(x)?, width(z)?);
    let counts = checked_walk(request)?.signed(x, z)?.control(controlled)?;
    let (base, rotations) = counts.charge()?;
    Ok(json!({"xw":x,"zw":z,"controlled":controlled,"base_T":base,
        "rotations":rotations,"peak_extra":counts.workspace(),"reserve_x":0,"reserve_z":0,
        "counters":counts}))
}

// #102 qftWorkspaceNeedOf and qftPeakOf for an AF middle: one extension
// per half whenever there is a split. The two children execute serially.
fn qft_extra(bits: u32) -> u32 {
    if bits < 2 {
        0
    } else {
        2
    }
}

// #102 shorWorkspaceNeedOf with zero product reserve. Allocate consecutive
// half-open ranges; the first data reserve bit is the live carry. This is
// register ownership, not simultaneous live Q or an aliasing optimization.
fn layout(n: u32, work: u32, scratch: u32, rounds: u32, reserves: [u32; 4]) -> Value {
    let mut cursor = 0;
    let mut allocate = |active: u32, spare: u32| {
        let first = cursor;
        cursor += active + spare;
        json!({"active":[first,first+active],"reserve":[first+active,cursor]})
    };
    let [exponent, data, auxiliary, comparison] = reserves;
    let x = allocate(rounds, exponent);
    let y = allocate(n, data);
    let w = allocate(work, auxiliary);
    let s = allocate(scratch, comparison);
    json!({"x":x,"data":y,"work":w,"scratch":s,"flag":cursor,
        "register_span":cursor+1,"arithmetic_temporary":cursor+1,
        "intervals":"half_open_disjoint"})
}

/// The template's own arithmetic: one (n+1)-bit and four scratch-width adds
/// by the request's adder (Cuccaro 2e-3 Toffoli by default, Gidney e-1 ANDs),
/// and six negations.
fn shell(n: u32, scratch: u32, rounds: u32, adder: PricedAdder) -> u64 {
    let s = u64::from(scratch);
    let negate = forshor_product::negation_toffoli(s);
    let add = |e: u64| if adder.is_gidney() { e - 1 } else { 2 * e - 3 };
    let adders = add(u64::from(n) + 1) + 4 * add(s);
    4 * u64::from(rounds) * (adders + 6 * negate)
}

/// The template step's peak: Cuccaro's adds fit under `unit + max(2, negation)`;
/// Gidney's widest add holds `e - 1` clean carries (n for the data add, s - 1
/// for the scratch adds) while it runs.
fn own_peak(n: u32, scratch: u32, request: &Value) -> Result<u32> {
    let adder = PricedAdder::priced(request.get("adder")).ok_or("adder")?;
    Ok(if adder.is_gidney() { 3.max(n).max(scratch - 1) } else { 3 })
}

/// Each product or Fourier phase also holds the widest Gidney adder of the
/// shave walk while that adder runs (0 for Cuccaro, whose carries live in the
/// source register); the template phase (index 4) holds its own adders.
fn phase_peaks(base: [u32; 8], adder: u64, own: u32) -> [u32; 8] {
    let adder = adder as u32;
    let mut out = base;
    for (i, p) in out.iter_mut().enumerate() {
        *p = if i == 4 { own } else { *p + adder };
    }
    out
}

/// Raw coherent G1 parts; `iqft` is an index even when widths coincide.
/// Independent positive round count (one is valid for unit-template algebra).
/// `base` and `rotations` already include `count`. AF counters exclude `own`.
/// `layout` witnesses disjoint coherent intervals. `*_disjoint_extra` budgets
/// every reserve and one serial temporary; `*_extra` counts peak live bits.
/// A measured consumer replaces the exponent register by one distinct control,
/// drops the IQFT, and accounts for feedback separately. Neither live peak
/// licenses an alias between two owned registers.
pub fn derive(request: &Value, n: u64, work: u64, rounds: u64) -> Result<Value> {
    let (n, work, rounds) = (width(n)?, width(work)?, width(rounds)?);
    if work <= n {
        return Err("J5 requires work >= n+1".into());
    }
    let scratch = n + work + 3;
    width(u64::from(scratch + 1))?;
    let mut walk = checked_walk(request)?;
    let mut parts = Vec::with_capacity(9);
    let mut body = Counts::default();
    let mut iqft = Counts::default();
    // Template widths include the extension bits. AF.fullBoardAF 1 removes
    // them only at PhaseProdUsing sites. QFT twiddles remain signed.
    let sites = [
        (n + 1, work + 1, rounds, true),
        (n + 2, work + 1, rounds, true),
        (work + 1, n + 2, rounds, false),
        (work + 1, scratch + 1, 2 * rounds, false),
        (n + 1, 0, 2 * rounds, false),
        (work, 0, 2 * rounds, false),
        (rounds, 0, 1, false),
        (scratch, 0, 4 * rounds, false),
    ];
    const IQFT: usize = 6;
    let mut adder = 0u64;
    for (index, (x, z, count, controlled)) in sites.into_iter().enumerate() {
        let (site, unit) = if z == 0 {
            ("qft", walk.qft(x)?)
        } else {
            let kind = if controlled {
                "balanced_cphase_product"
            } else {
                "balanced_phase_product"
            };
            (kind, walk.strip(x - 1, z - 1)?.control(controlled)?)
        };
        adder = adder.max(unit.workspace());
        let mut part = Counts::default();
        part.include(unit, count)?;
        if index == IQFT {
            iqft = part;
        } else {
            body.include(part, 1)?;
        }
        let (base, rotations) = part.charge()?;
        parts.push(json!({
            "site": site, "xw": x, "zw": z, "count": count,
            "base": base, "rotations": rotations
        }));
    }
    let own = shell(n, scratch, rounds, PricedAdder::priced(request.get("adder")).ok_or("adder")?);
    parts.push(json!({"site":"own","xw":null,"zw":null,"count":1,"base":own,"rotations":0}));
    let mut coherent = body;
    coherent.include(iqft, 1)?;
    let (base_t, _) = coherent.charge()?;
    base_t.checked_add(own).ok_or("J5 total T overflow")?;

    // #102 modMulPhasePeaksWithLAF; step3Peak = unit + max(2, one-qubit negation).
    let peaks = phase_peaks(
        [0, qft_extra(work), qft_extra(n + 1), 0, 1 + 2, qft_extra(scratch), 0, 0],
        adder,
        own_peak(n, scratch, request)?,
    );
    let measured = *peaks.iter().max().unwrap();
    let iqft_extra = qft_extra(rounds);
    // #102 reference reserve minima, before extension. The data carry is
    // counted in base, so remove it and add a distinct serial arithmetic
    // temporary register. No exponent reserve for measured runs.
    let data = 2.max(1 + qft_extra(n + 1));
    let auxiliary = 1.max(qft_extra(work));
    let comparison = 1.max(qft_extra(scratch));
    let arithmetic = ((data - 1) + auxiliary + comparison + 1).max(measured);
    let coherent_extra = measured.max(iqft_extra + adder as u32);
    let reserves = [iqft_extra, data, auxiliary, comparison];
    Ok(json!({
        "base_registers": rounds + n + 1 + work + scratch + 1,
        "phasePeaks": peaks, "iqft": IQFT, "iqft_extra": iqft_extra,
        "measured_extra": measured, "coherent_extra": coherent_extra,
        "widths": {"xW": rounds, "yW": n, "workW": work, "scratchW": scratch},
        "circuit": "j5", "borrow": "internal", "currency": "lean", "parts": parts,
        "body_counts": body, "coherent_counts": coherent, "iqft_counts": iqft,
        "reserve_need": {
            "exponent": iqft_extra, "data": data, "work": auxiliary, "scratch": comparison
        },
        "coherent_disjoint_extra": (arithmetic + iqft_extra).max(coherent_extra),
        "measured_disjoint_extra": arithmetic,
        "layout": layout(n, work, scratch, rounds, reserves)
    }))
}

/// Multi-register J5 internal-borrow skeleton over `exponents = [m_0, ..., m_{d-1}]`.
pub fn derive_multi(request: &Value, n: u64, work: u64, exponents: &[u64]) -> Result<Value> {
    let (n, work) = (width(n)?, width(work)?);
    if exponents.is_empty() || exponents.len() > forshor_schema::MAX_REGISTERS {
        return Err("invalid_exponents".into());
    }
    let mut exp_u32 = Vec::with_capacity(exponents.len());
    let mut rounds_u64 = 0u64;
    for &m_j in exponents {
        exp_u32.push(width(m_j)?);
        rounds_u64 = rounds_u64.checked_add(m_j).ok_or("rounds overflow")?;
    }
    let rounds = width(rounds_u64)?;
    if work <= n {
        return Err("J5 requires work >= n+1".into());
    }
    let scratch = n + work + 3;
    width(u64::from(scratch + 1))?;
    let mut walk = checked_walk(request)?;
    let mut parts = Vec::with_capacity(8 + exp_u32.len());
    let mut body = Counts::default();
    let sites = [
        (n + 1, work + 1, rounds, true),
        (n + 2, work + 1, rounds, true),
        (work + 1, n + 2, rounds, false),
        (work + 1, scratch + 1, 2 * rounds, false),
        (n + 1, 0, 2 * rounds, false),
        (work, 0, 2 * rounds, false),
        (scratch, 0, 4 * rounds, false),
    ];
    let mut adder = 0u64;
    for (x, z, count, controlled) in sites {
        let (site, unit) = if z == 0 {
            ("qft", walk.qft(x)?)
        } else {
            let kind = if controlled { "balanced_cphase_product" } else { "balanced_phase_product" };
            (kind, walk.strip(x - 1, z - 1)?.control(controlled)?)
        };
        adder = adder.max(unit.workspace());
        let mut part = Counts::default();
        part.include(unit, count)?;
        body.include(part, 1)?;
        let (base, rotations) = part.charge()?;
        parts.push(json!({"site": site, "xw": x, "zw": z, "count": count, "base": base, "rotations": rotations}));
    }
    let own = shell(n, scratch, rounds, PricedAdder::priced(request.get("adder")).ok_or("adder")?);
    parts.push(json!({"site":"own","xw":null,"zw":null,"count":1,"base":own,"rotations":0}));

    let mut iqft_total = Counts::default();
    let mut iqft_indices = Vec::with_capacity(exp_u32.len());
    let mut iqft_peak = 0u32;
    let mut exp_reserves = Vec::with_capacity(exp_u32.len());
    let mut exp_reserve_sum = 0u32;
    for &m_j in &exp_u32 {
        let unit = walk.qft(m_j)?;
        iqft_total.include(unit, 1)?;
        let (base, rotations) = unit.charge()?;
        let ex = qft_extra(m_j);
        iqft_peak = iqft_peak.max(ex + unit.workspace() as u32);
        exp_reserves.push(ex);
        exp_reserve_sum += ex;
        iqft_indices.push(parts.len());
        parts.push(json!({"site": "qft", "xw": m_j, "zw": 0, "count": 1, "base": base, "rotations": rotations}));
    }
    let mut coherent = body;
    coherent.include(iqft_total, 1)?;
    let (base_t, _) = coherent.charge()?;
    base_t.checked_add(own).ok_or("J5 total T overflow")?;

    let peaks = phase_peaks(
        [0, qft_extra(work), qft_extra(n + 1), 0, 1 + 2, qft_extra(scratch), 0, 0],
        adder,
        own_peak(n, scratch, request)?,
    );
    let measured = *peaks.iter().max().unwrap();
    let coherent_extra = measured.max(iqft_peak);
    let data = 2.max(1 + qft_extra(n + 1));
    let auxiliary = 1.max(qft_extra(work));
    let comparison = 1.max(qft_extra(scratch));
    let arithmetic = ((data - 1) + auxiliary + comparison + 1).max(measured);
    Ok(json!({
        "base_registers": rounds + n + 1 + work + scratch + 1,
        "phasePeaks": peaks,
        "iqft_indices": iqft_indices,
        "iqft_extra": iqft_peak,
        "measured_extra": measured,
        "coherent_extra": coherent_extra,
        "widths": {"exponents": exponents, "xW": rounds, "yW": n, "workW": work, "scratchW": scratch},
        "circuit": "j5", "borrow": "internal", "currency": "lean",
        "parts": parts,
        "body_counts": body,
        "coherent_counts": coherent,
        "iqft_counts": iqft_total,
        "reserve_need": {"exponents": exp_reserves, "exponent": exp_reserve_sum, "data": data, "work": auxiliary, "scratch": comparison},
        "coherent_disjoint_extra": (arithmetic + exp_reserve_sum).max(coherent_extra),
        "measured_disjoint_extra": arithmetic
    }))
}
