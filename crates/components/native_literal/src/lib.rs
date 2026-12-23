//! ForShor #102: coherent ascending controls, empty bands, Standard allocation.
//! Occurrences in the literal LowGate traversal, including adjoints and zeros.
#![forbid(unsafe_code)]

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

fn inverse(a: &BigUint, modulus: &BigUint) -> Result<BigUint, String> {
    let m = BigInt::from(modulus.clone());
    let (mut r, mut next_r) = (m.clone(), BigInt::from(a.clone()));
    let (mut t, mut next_t) = (BigInt::zero(), BigInt::one());
    while !next_r.is_zero() {
        let q = &r / &next_r;
        (r, next_r) = (next_r.clone(), r - &q * &next_r);
        (t, next_t) = (next_t.clone(), t - q * &next_t);
    }
    if !r.is_one() {
        return Err("gcd(a,N) must be 1".into());
    }
    (((t % &m) + &m) % &m)
        .to_biguint()
        .ok_or_else(|| "negative residue".into())
}

fn schedule(a: &BigUint, modulus: &BigUint, rounds: u64) -> Result<Value, String> {
    let mut c = a.clone();
    let mut inv = inverse(a, modulus)?;
    let mut k1 = a - 1u32;
    let mut digest = Sha256::new();
    let mut rows = (rounds <= 128).then(Vec::new);
    let mut first = Value::Null;
    let mut last = Value::Null;
    let unit = modulus + 1u32;
    // The Standard x.active interval starts at 0 and is consumed in list order.
    for i in 0..rounds {
        if c.is_zero() || &c >= modulus || &inv >= modulus || !(&c * &inv % modulus).is_one() {
            return Err(format!("invalid multiplier or inverse at round {i}"));
        }
        let k5 = (&unit - &inv) % modulus;
        if &k1 + 1u32 != c || &k5 >= modulus || !((&k5 + &inv) % modulus).is_one() {
            return Err(format!("invalid load or cleanup at round {i}"));
        }
        let row = json!([
            i,
            i,
            c.to_string(),
            inv.to_string(),
            k1.to_string(),
            k5.to_string()
        ]);
        digest.update(serde_json::to_vec(&row).map_err(|e| e.to_string())?);
        digest.update(b"\n");
        if i == 0 {
            first = row.clone();
        }
        if i + 1 == rounds {
            last = row.clone();
        } else {
            // Independent check on the multiplier sequence: c²-1 = k1(k1+2).
            k1 = &k1 * (&k1 + 2u32) % modulus;
            c = &c * &c % modulus;
            inv = &inv * &inv % modulus;
        }
        if let Some(all) = &mut rows {
            all.push(row);
        }
    }
    Ok(json!({"rows": rows, "first": first, "last": last,
              "rows_sha256": format!("{:x}", digest.finalize())}))
}

// Standard budgets Balanced.defaultRule even though the empty policy never balances.
fn site_need(x: u64, z: u64) -> (u64, u64) {
    if x < z {
        let (big, small) = site_need(z, x);
        return (small, big);
    }
    if x == z || z < 2 {
        return (0, 0);
    }
    if 2 * x <= 3 * z {
        return (0, x - z);
    }
    let top = x - ((x - 1) / z) * (z - 1);
    let target = top.max(z);
    ((target - z + 1).max(target - top), target - z)
}

fn standard(n: u64, w: u64, m: u64, s: u64) -> (Value, u64) {
    let a = site_need(n + 1, w + 1);
    let b = site_need(w + 1, n + 2);
    let f = site_need(w + 1, s + 1);
    let g = site_need(n + 2, w + 1);
    let data_cap = 2 + 1.max(a.0).max(b.1).max(g.0);
    let work_cap = 1 + 1.max(a.1).max(b.0).max(f.0).max(g.1);
    let scratch_cap = 1 + 1.max(f.1);
    let mut pos = 0;
    let mut register = |width: u64, cap: u64| {
        let start = pos;
        let end = start + width;
        pos = end + cap;
        json!({"active": [start, end], "reserve": [end, pos]})
    };
    let x = register(m, 2);
    let data = register(n, data_cap);
    let work = register(w, work_cap);
    let scratch = register(s, scratch_cap);
    let carry = m + 2 + n;
    let unit = pos - scratch_cap;
    let layout = json!({
        "allocator": "standard", "ranges": "[start,end)",
        "x": x, "data": data, "work": work, "scratch": scratch, "flag": pos,
        "data_carry": carry, "data_sign": carry + 1,
        "scratch_sign": unit - 1, "constant_unit": unit,
        "output": [0,m], "zero_input": [0,pos+1]
    });
    (layout, pos + 1)
}

// Each split has one signed twiddle after extending both children by one wire.
fn qft_pairs(width: u64) -> u64 {
    if width < 2 {
        return 0;
    }
    let left = width / 2;
    let right = width - left;
    qft_pairs(right) + (left + 1) * (right + 1) + qft_pairs(left)
}

fn breakdown(n: u64, w: u64, m: u64, s: u64, pop: u64) -> Value {
    // Widths < 2^14, rounds <= 2^13. Even charging every internal node
    // 2^28 pairs in all nine transforms and 9 gates/pair stays below 2^63.
    let mut transforms = Vec::new();
    let mut twiddles = [0u64; 2];
    let mut splits = [0u64; 2];
    let mut hadamards = [m + m * w, m * w]; // initial x and both work loads
    for (owner, width, calls) in [
        ("work", w, [m, m]),
        ("data+carry", n + 1, [m, m]),
        ("scratch", s, [2 * m, 2 * m]),
        ("x", m, [0, 1]),
    ] {
        let pairs = qft_pairs(width);
        transforms.push(json!({"owner":owner, "width":width, "calls":calls,
                               "signed_pairs_per_call":pairs}));
        for d in 0..2 {
            twiddles[d] += calls[d] * pairs;
            splits[d] += calls[d] * (width - 1);
            hadamards[d] += calls[d] * width;
        }
    }

    let mut sites = Vec::new();
    let mut plain = twiddles;
    let mut controlled = [0u64; 2];
    let mut products = splits;
    for (step, x, z, ctrl, calls) in [
        (1, n + 1, w + 1, true, [m, 0]), // skip carry, append data sign
        (2, w + 1, n + 2, false, [m, 0]),
        (4, w + 1, s + 1, false, [m, m]), // multiplication and uncompute
        (5, n + 2, w + 1, true, [0, m]),  // adjoint, includes carry
    ] {
        sites.push(
            json!({"step":step, "signed_widths":[x,z], "controlled":ctrl,
                          "calls":calls, "signed_pairs_per_call":x*z}),
        );
        let pairs = if ctrl { &mut controlled } else { &mut plain };
        for d in 0..2 {
            pairs[d] += calls[d] * x * z;
            products[d] += calls[d];
        }
    }

    // Step 3 prepares N twice (comparison and conditional subtraction).
    // Both preparations, the comparison difference and Step 4 delta are undone.
    let mut by_direction = json!({});
    let mut totals = json!({});
    let mut count = |name: &str, forward: u64, adjoint: u64| {
        by_direction[name] = json!([forward, adjoint]);
        totals[name] = json!(forward + adjoint);
    };
    let phases = |d: usize| 3 * plain[d] + 5 * controlled[d];
    let pair_cnots = |d: usize| 2 * (plain[d] + controlled[d]);
    count("Phase", phases(0), phases(1));
    count("Toffoli", 2 * controlled[0], 2 * controlled[1]);
    count(
        "CNOT",
        pair_cnots(0) + m * (2 * pop + 3),
        pair_cnots(1) + m * (2 * pop + 1),
    );
    count("H", hadamards[0], hadamards[1]);
    count("X", 1 + 2 * m, m);
    count("RadixReverse", splits[0], splits[1]);
    for op in ["zeroExtend", "zeroDealloc"] {
        count(op, 2 * (products[0] + m), 2 * (products[1] + m));
    }
    count("AddScaled", 3 * m, 2 * m);
    count("Negate", 3 * m, 3 * m);
    json!({
        "directions": ["forward", "adjoint"], "sites": sites,
        "data_carry": {"skip": [1], "include": [2,3,4,5]},
        "step4": ["mul", "delta", "CNOT(sign,flag)", "adj(delta)", "adj(mul)"],
        "step5": "adj(H(work); controlled load(k5); IQFT(work))",
        "phase_rule": "3 per signed pair, 5 per controlled signed pair, including zero angles",
        "qft_recurrence": "P(0)=P(1)=0; l=floor(k/2), r=k-l; P(k)=P(r)+(l+1)(r+1)+P(l)",
        "qft": transforms, "qft_signed_pairs": twiddles,
        "signed_pairs": plain, "controlled_signed_pairs": controlled,
        "modulus_popcount": pop, "by_direction": by_direction, "primitive_occurrences": totals
    })
}

/// Named Standard wires and checked power rows, independent of the chosen lowering.
/// Rows are [round, control, c, inverse, k1, k5], last four fields decimal strings.
pub fn geometry(a: &BigUint, modulus: &BigUint, h: u32) -> Result<Value, String> {
    let n = modulus.bits();
    if !(2..=4096).contains(&n) || !modulus.bit(0) {
        return Err("N must be odd, greater than 2, and at most 4096 bits".into());
    }
    if a <= &BigUint::one() || a >= modulus {
        return Err("require 1 < a < N".into());
    }
    if !(2..=512).contains(&h) {
        return Err("require 2 <= h <= 512".into());
    }
    let rounds = (modulus * modulus).bits();
    let mut out = schedule(a, modulus, rounds)?;
    let level_plus_seven = (BigUint::one() << h) + 4u32;
    let work = n + (&level_plus_seven * &level_plus_seven - 1u32).bits() - 2;
    let scratch = n + work + 3;
    let (layout, named) = standard(n, work, rounds, scratch);
    out["n"] = json!(n);
    out["work"] = json!(work);
    out["scratch"] = json!(scratch);
    out["rounds"] = json!(rounds);
    out["named_Q"] = json!(named);
    out["layout"] = layout;
    Ok(out)
}

pub fn derive(a: &BigUint, modulus: &BigUint, h: u32) -> Result<Value, String> {
    let mut out = geometry(a, modulus, h)?;
    let counts = breakdown(
        modulus.bits(),
        out["work"].as_u64().ok_or("work")?,
        out["rounds"].as_u64().ok_or("rounds")?,
        out["scratch"].as_u64().ok_or("scratch")?,
        modulus.count_ones(),
    );
    out["phase_count"] = counts["primitive_occurrences"]["Phase"].clone();
    out["breakdown"] = counts;
    out["policy"] = json!({"bands":[], "widthRule":"exact", "negation":"oneQubit"});
    out["contract"] = json!({
        "commit":"183ae1cec4b2fc27a1a115dcbf8b2b74638e8cc2",
        "root":"ForShor/ShorVerification/Implementation/",
        "geometry":["Reference/Standard/Statement.lean:33-281", "Reference/Balanced/Statement.lean:98-168"],
        "order":"Shor/Statement.lean:205-219,298-304",
        "steps":"ModularExponentiation/Statement.lean:111-155,167-192,204-266,294-314",
        "comparison":"Compiler/Statement.lean:30-112,169-195",
        "qft":"QFT/Statement.lean:78-119,191-216,317-345,480-491,508-537,561-591",
        "leaves":["PhaseProduct/Statement.lean:1244-1298,1425-1444,1735-1744,1762-1777,1843-1849",
                  "PhaseProduct/Proofs/NaiveLeaf.lean:494,590,875,906"]
    });
    Ok(out)
}

// ============================================================================
// Multi-generator order-finding literal lowering
// ============================================================================

fn standard_multi(n: u64, w: u64, widths: &[u64], s: u64) -> (Value, u64, Vec<u64>) {
    let a = site_need(n + 1, w + 1);
    let b = site_need(w + 1, n + 2);
    let f = site_need(w + 1, s + 1);
    let g = site_need(n + 2, w + 1);
    let data_cap = 2 + 1.max(a.0).max(b.1).max(g.0);
    let work_cap = 1 + 1.max(a.1).max(b.0).max(f.0).max(g.1);
    let scratch_cap = 1 + 1.max(f.1);
    let mut pos = 0u64;
    let mut register = |width: u64, cap: u64| {
        let start = pos;
        let end = start + width;
        pos = end + cap;
        json!({"active": [start, end], "reserve": [end, pos]})
    };
    let mut x_regs = Vec::with_capacity(widths.len());
    let mut control_wires = Vec::new();
    for &m_j in widths {
        let reg = register(m_j, 2);
        let start = reg["active"][0].as_u64().unwrap();
        x_regs.push(reg);
        for bit in 0..m_j {
            control_wires.push(start + bit);
        }
    }
    let data = register(n, data_cap);
    let carry = data["active"][1].as_u64().unwrap();
    let work = register(w, work_cap);
    let scratch = register(s, scratch_cap);
    let unit = pos - scratch_cap;
    let layout = json!({
        "allocator": "standard_multi", "ranges": "[start,end)",
        "exponents": x_regs, "data": data, "work": work, "scratch": scratch, "flag": pos,
        "data_carry": carry, "data_sign": carry + 1,
        "scratch_sign": unit - 1, "constant_unit": unit,
        "zero_input": [0, pos + 1]
    });
    (layout, pos + 1, control_wires)
}

fn breakdown_multi(n: u64, w: u64, widths: &[u64], s: u64, pop: u64) -> Value {
    let m: u64 = widths.iter().copied().sum();
    let mut transforms = Vec::new();
    let mut twiddles = [0u64; 2];
    let mut splits = [0u64; 2];
    let mut hadamards = [m + m * w, m * w];
    for (owner, width, calls) in [
        ("work".to_string(), w, [m, m]),
        ("data+carry".to_string(), n + 1, [m, m]),
        ("scratch".to_string(), s, [2 * m, 2 * m]),
    ] {
        let pairs = qft_pairs(width);
        transforms.push(json!({"owner": owner, "width": width, "calls": calls, "signed_pairs_per_call": pairs}));
        for d in 0..2 {
            twiddles[d] += calls[d] * pairs;
            splits[d] += calls[d] * (width - 1);
            hadamards[d] += calls[d] * width;
        }
    }
    for (j, &m_j) in widths.iter().enumerate() {
        let pairs = qft_pairs(m_j);
        let calls = [0u64, 1u64];
        transforms.push(json!({"owner": format!("x_{j}"), "width": m_j, "calls": calls, "signed_pairs_per_call": pairs}));
        for d in 0..2 {
            twiddles[d] += calls[d] * pairs;
            splits[d] += calls[d] * m_j.saturating_sub(1);
            hadamards[d] += calls[d] * m_j;
        }
    }
    let mut sites = Vec::new();
    let mut plain = twiddles;
    let mut controlled = [0u64; 2];
    let mut products = splits;
    for (step, x, z, ctrl, calls) in [
        (1, n + 1, w + 1, true, [m, 0]),
        (2, w + 1, n + 2, false, [m, 0]),
        (4, w + 1, s + 1, false, [m, m]),
        (5, n + 2, w + 1, true, [0, m]),
    ] {
        sites.push(json!({"step": step, "signed_widths": [x, z], "controlled": ctrl,
                          "calls": calls, "signed_pairs_per_call": x * z}));
        let pairs = if ctrl { &mut controlled } else { &mut plain };
        for d in 0..2 {
            pairs[d] += calls[d] * x * z;
            products[d] += calls[d];
        }
    }
    let mut by_direction = json!({});
    let mut totals = json!({});
    let mut count = |name: &str, forward: u64, adjoint: u64| {
        by_direction[name] = json!([forward, adjoint]);
        totals[name] = json!(forward + adjoint);
    };
    let phases = |d: usize| 3 * plain[d] + 5 * controlled[d];
    let pair_cnots = |d: usize| 2 * (plain[d] + controlled[d]);
    count("Phase", phases(0), phases(1));
    count("Toffoli", 2 * controlled[0], 2 * controlled[1]);
    count("CNOT", pair_cnots(0) + m * (2 * pop + 3), pair_cnots(1) + m * (2 * pop + 1));
    count("H", hadamards[0], hadamards[1]);
    count("X", 1 + 2 * m, m);
    count("RadixReverse", splits[0], splits[1]);
    for op in ["zeroExtend", "zeroDealloc"] {
        count(op, 2 * (products[0] + m), 2 * (products[1] + m));
    }
    count("AddScaled", 3 * m, 2 * m);
    count("Negate", 3 * m, 3 * m);
    json!({
        "directions": ["forward", "adjoint"], "sites": sites,
        "qft": transforms, "qft_signed_pairs": twiddles,
        "signed_pairs": plain, "controlled_signed_pairs": controlled,
        "modulus_popcount": pop, "by_direction": by_direction, "primitive_occurrences": totals
    })
}

/// Multi-generator literal geometry supporting multi-base modular exponentiation schedules.
/// Streams rows in O(1) RAM and caps total rounds at 8,192 (matching single-base `geometry` at 4096-bit N).
pub fn geometry_multi(
    schedule: &forshor_schema::GeneratorSchedule,
    h: u32,
) -> Result<Value, String> {
    let n = schedule.modulus.bits();
    if !(2..=4096).contains(&n) || !schedule.modulus.bit(0) {
        return Err("N must be odd, greater than 2, and at most 4096 bits".into());
    }
    if !(2..=512).contains(&h) {
        return Err("require 2 <= h <= 512".into());
    }
    let widths = schedule.widths();
    let total_rounds = schedule.total_rounds();
    if total_rounds == 0 || total_rounds > 8192 {
        return Err("multi-generator literal schedule requires 1..=8192 total rounds".into());
    }
    let level_plus_seven = (BigUint::one() << h) + 4u32;
    let work = n + (&level_plus_seven * &level_plus_seven - 1u32).bits() - 2;
    let scratch = n + work + 3;
    let (layout, named, control_wires) = standard_multi(n, work, &widths, scratch);
    let mut digest = Sha256::new();
    let mut rows = (total_rounds <= 128).then(Vec::new);
    let mut first = Value::Null;
    let mut last = Value::Null;
    let mut round = 0usize;
    schedule.stream_multipliers(|reg_id, bit_pos, c, inv, k1, k5| {
        let ctrl = control_wires[round];
        let row = json!([
            round as u64,
            ctrl,
            c.to_string(),
            inv.to_string(),
            k1.to_string(),
            k5.to_string(),
            reg_id as u64,
            bit_pos
        ]);
        digest.update(serde_json::to_vec(&row).map_err(|e| e.to_string())?);
        digest.update(b"\n");
        if round == 0 {
            first = row.clone();
        }
        if round + 1 == total_rounds as usize {
            last = row.clone();
        }
        if let Some(all) = &mut rows {
            all.push(row);
        }
        round += 1;
        Ok(())
    })?;
    Ok(json!({
        "rows": rows,
        "first": first,
        "last": last,
        "rows_sha256": format!("{:x}", digest.finalize()),
        "n": n,
        "work": work,
        "scratch": scratch,
        "exponents": widths,
        "rounds": total_rounds,
        "named_Q": named,
        "layout": layout,
    }))
}

pub fn derive_multi(
    schedule: &forshor_schema::GeneratorSchedule,
    h: u32,
) -> Result<Value, String> {
    let mut out = geometry_multi(schedule, h)?;
    let widths = schedule.widths();
    let counts = breakdown_multi(
        schedule.modulus.bits(),
        out["work"].as_u64().ok_or("work")?,
        &widths,
        out["scratch"].as_u64().ok_or("scratch")?,
        schedule.modulus.count_ones(),
    );
    out["phase_count"] = counts["primitive_occurrences"]["Phase"].clone();
    out["breakdown"] = counts;
    out["policy"] = json!({"bands": [], "widthRule": "exact", "negation": "oneQubit"});
    Ok(out)
}
