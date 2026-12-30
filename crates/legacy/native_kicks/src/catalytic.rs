//! Catalytic step grid optimizer and local census helpers (exact parity with
//! `native_catalytic` and `native_census::hybrid` / `arithmetic_ct`) built from
//! `legacy_shared` so `native_kicks` supports companion constructions
//! and grow hybrid selective kicks without modifying `Cargo.toml`.

use forshor_schema::geometry::OrderFindingGeometry;
use legacy_shared::census_product::{Cost as CensusCost, Engine, Route};
use legacy_shared::census_table as table;
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::Zero;
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;

type Leaf = (BigInt, BigUint, u64, u64, u64);
const MAX_MERGE: usize = 65_536;
const MAX_ROUNDS: usize = 65_536;

/// The template's register widths at modulus width `n`, and the fixed-point scale of its phase grid.
#[derive(Clone, Copy)]
pub(crate) struct Shape {
    data: u64,
    work: u64,
    x: u64,
    side: u64,
    scale: u64,
}

impl Shape {
    pub(crate) fn new(geo: &OrderFindingGeometry) -> Self {
        Self {
            data: u64::from(geo.n),
            work: geo.work_w,
            x: geo.x_w,
            side: geo.work_w + 1,
            scale: geo.scratch_w,
        }
    }
}

type Columns = [u128; 66];

fn reserve(geo: &OrderFindingGeometry,text: &str) -> std::result::Result<BigUint, &'static str> {
    let d = &Shape::new(geo);
    let (digits, exponent) = text.split_once("e-").ok_or("phase_budget")?;
    if !digits
        .bytes()
        .chain(exponent.bytes())
        .all(|b| b.is_ascii_digit())
    {
        return Err("phase_budget");
    }
    let scale = exponent.parse::<u32>().map_err(|_| "phase_budget")?;
    let ten = BigUint::from(10u32);
    let amount = digits.parse::<BigUint>().map_err(|_| "phase_budget")?;
    if scale > 60 || amount.is_zero() || amount >= ten.pow(scale) {
        return Err("phase_budget");
    }
    Ok((amount * ten.pow(60 - scale) * 7u32) << d.scale)
}

fn residue(num: &BigInt, den: &BigUint) -> BigUint {
    let mut rem = num.magnitude() % den;
    if num.sign() == Sign::Minus && !rem.is_zero() {
        rem = den - rem;
    }
    rem
}

fn accumulate(cols: &mut [Columns], first: u64, leaf: &Leaf, calls: u64) {
    let (num, den, _, _, mult) = leaf;
    let m = u128::from(*mult) * u128::from(calls);
    let top = first + cols.len() as u64;
    let z = (residue(num, den) << top) / den;
    accumulate_word(cols, first, &z, m);
}

fn accumulate_word(cols: &mut [Columns], first: u64, z: &BigUint, m: u128) {
    let top = first + cols.len() as u64;
    for (offset, col) in cols.iter_mut().enumerate() {
        let f = first + offset as u64;
        let mut k = (z >> (top - f)) + u32::from(z.bit(top - f - 1));
        k.set_bit(f, false);
        let digits = ((&k * 3u32) ^ k) >> 1usize;
        let mut low = digits.count_ones() - u64::from(digits.bit(f));
        for p in 1..=64.min(f) {
            if digits.bit(f - p) {
                col[p as usize] += m;
                low -= 1;
            }
        }
        col[65] += m * u128::from(low);
    }
}

struct Grid {
    n: u64,
    by_shape: bool,
    first: u64,
    cols: Vec<Columns>,
    rounding: BigUint,
}

impl Grid {
    fn new(n: u64, by_shape: bool) -> Self {
        let first = if by_shape {
            32.max(n - 2)
        } else {
            32 + n.saturating_sub(12)
        };
        Self {
            n,
            by_shape,
            first,
            cols: vec![[0; 66]; (65 + n - first) as usize],
            rounding: BigUint::zero(),
        }
    }

    fn min_guard(&self, w: u64) -> u64 {
        self.n.saturating_sub(if self.by_shape { w + 2 } else { 12 })
    }

    fn point(&self, w: u64, g: u64, max_n: u64) -> (u128, u128, BigUint) {
        let col = &self.cols[(w + g - self.first) as usize];
        let mut ands = 0;
        let mut nu = 0;
        for (p, &count) in col.iter().enumerate() {
            ands += count * u128::from(b2u_kick::cma_step_ands(p as u32, w as u32));
            if p > w as usize {
                nu += count;
            }
        }
        let units = (&self.rounding << (max_n - g)) + (BigUint::from(nu) << (max_n + 2));
        (ands, nu, units)
    }
}

#[derive(Default)]
struct State {
    ands: u128,
    guards: Vec<u64>,
    units: BigUint,
    nu: u128,
}

fn optimize(geo: &OrderFindingGeometry,
    grids: &[Grid],
    max_n: u64,
    reserved: &BigUint) -> std::result::Result<(u64, State, BigUint), &'static str> {
    let d = &Shape::new(geo);
    let pi_twice = (BigUint::from(628318530717958647692528676656u128)
        * 7u32
        * BigUint::from(10u32).pow(31))
        << d.scale;
    let mut best: Option<(u64, State)> = None;
    for w in 32..=64 {
        let cap = (reserved << (w + max_n + 2)) / &pi_twice;
        let mut states = vec![State::default()];
        for grid in grids {
            let mut merged = Vec::new();
            for g in grid.min_guard(w)..=grid.n {
                let (ands, nu, units) = grid.point(w, g, max_n);
                for state in &states {
                    let sum = &state.units + &units;
                    if sum > cap {
                        continue;
                    }
                    if merged.len() == MAX_MERGE {
                        return Err("phase_grid_limit");
                    }
                    let mut guards = state.guards.clone();
                    guards.push(g);
                    merged.push(State {
                        ands: state.ands + ands,
                        guards,
                        units: sum,
                        nu: state.nu + nu,
                    });
                }
            }
            merged.sort_unstable_by(|a, b| (a.ands, &a.guards).cmp(&(b.ands, &b.guards)));
            states.clear();
            for state in merged {
                if states.last().is_none_or(|last| state.units < last.units) {
                    states.push(state);
                }
            }
            if states.is_empty() {
                break;
            }
        }
        if let Some(state) = states.into_iter().next() {
            if best.as_ref().is_none_or(|(_, old)| state.ands < old.ands) {
                best = Some((w, state));
            }
        }
    }
    let (w, state) = best.ok_or("phase_grid_unavailable")?;
    let edge_guard = grids
        .iter()
        .zip(&state.guards)
        .any(|(grid, &g)| g == grid.min_guard(w) || g == grid.n);
    if w == 32 || w == 64 || edge_guard {
        return Err("phase_grid_boundary");
    }
    let shift = w + max_n + 2;
    let scaled = &state.units * pi_twice;
    let bound = &scaled >> shift;
    if (&bound << shift) != scaled {
        return Err("phase_grid_limit");
    }
    Ok((w, state, bound))
}

#[derive(Clone, Default)]
struct Packed {
    lanes: [u64; 8],
    low: u64,
}

impl Packed {
    fn add(&mut self, digits: u128, f: u64) {
        let high = if f >= 64 {
            self.low += (digits & ((1u128 << (f - 64)) - 1)).count_ones() as u64;
            (digits >> (f - 64)) as u64
        } else {
            (digits as u64) << (64 - f)
        };
        for (i, lane) in self.lanes.iter_mut().enumerate() {
            *lane += (high >> i) & 0x0101_0101_0101_0101;
        }
    }

    fn flush(&mut self, col: &mut Columns, mult: u128) {
        for (i, lane) in self.lanes.iter().enumerate() {
            for byte in 0..8 {
                let count = (lane >> (8 * byte)) & 255;
                col[64 - i - 8 * byte] += u128::from(count) * mult;
            }
        }
        col[65] += u128::from(self.low) * mult;
        *self = Self::default();
    }
}

struct Batch {
    packed: Vec<Packed>,
    count: u8,
    mult: u128,
}

impl Batch {
    fn add(&mut self, grid: &mut Grid, word: u128, mult: u128) {
        if self.count == 255 || self.mult != mult {
            self.flush(grid);
            self.mult = mult;
        }
        self.count += 1;
        let top = grid.first + self.packed.len() as u64;
        for (i, packed) in self.packed.iter_mut().enumerate() {
            let f = grid.first + i as u64;
            let prefix = word >> (top - f - 1);
            let k = (prefix >> 1) + (prefix & 1);
            let digits = (k.wrapping_mul(3) ^ k) >> 1;
            packed.add(digits, f);
        }
    }

    fn flush(&mut self, grid: &mut Grid) {
        if self.count != 0 {
            for (packed, col) in self.packed.iter_mut().zip(&mut grid.cols) {
                packed.flush(col, self.mult);
            }
            self.count = 0;
        }
    }
}

struct Rounds<'a> {
    factors: BTreeMap<&'a BigUint, BTreeMap<&'a BigInt, u64>>,
    remaining: u64,
}

impl<'a> Rounds<'a> {
    fn new(
        geo: &OrderFindingGeometry,
        leaves: &[Leaf],
        multipliers: &'a [(BigInt, BigUint)],
    ) -> std::result::Result<Self, &'static str> {
        let cap = legacy_shared::dims::rational_bits_cap(geo);
        if multipliers.is_empty() || multipliers.iter().any(|(_, den)| den.is_zero()) {
            return Err("phase_grid_limit");
        }
        if leaves.len() > 100_000
            || multipliers.len() > MAX_ROUNDS
            || leaves
                .iter()
                .any(|(a, b, ..)| a.bits().max(b.bits()) > cap)
            || multipliers
                .iter()
                .any(|(a, b)| a.bits().max(b.bits()) > cap)
        {
            return Err("phase_grid_limit");
        }
        let mut factors = BTreeMap::new();
        for (num, den) in multipliers {
            let group = factors.entry(den).or_insert_with(BTreeMap::new);
            *group.entry(num).or_insert(0) += 1;
        }
        let distinct: u64 = factors.values().map(|g| g.len() as u64).sum();
        let scale = distinct.div_ceil(4095).clamp(1, 16);
        Ok(Self {
            factors,
            remaining: 64_000_000u64.saturating_mul(scale),
        })
    }

    fn accumulate(
        &mut self,
        grid: &mut Grid,
        rows: &[&Leaf],
    ) -> std::result::Result<(), &'static str> {
        let top = grid.first + grid.cols.len() as u64;
        let mut bases = BTreeMap::new();
        for &(num, den, _, _, mult) in rows {
            bases.entry(den).or_insert_with(Vec::new).push((num, *mult));
        }
        if bases.len() * self.factors.len() > 4096 {
            return Err("phase_grid_limit");
        }
        for (den, weights) in bases {
            for (&factor_den, factors) in &self.factors {
                let modulus = den * factor_den;
                let product_cost = modulus.bits().div_ceil(2304).pow(2);
                let grid_cost = if top <= 128 {
                    1
                } else {
                    16 * top.div_ceil(256)
                };
                let work =
                    weights.len().max(16) as u64 * factors.len() as u64 * product_cost * grid_cost;
                self.remaining = self
                    .remaining
                    .checked_sub(work)
                    .ok_or("phase_grid_limit")?;
                let mut reduced = BTreeMap::new();
                for &(weight, mult) in &weights {
                    *reduced.entry(residue(weight, &modulus)).or_insert(0u64) += mult;
                }
                let mut reduced: Vec<_> = reduced.into_iter().collect();
                reduced.sort_unstable_by_key(|(_, mult)| *mult);
                let rounds: Vec<_> = factors.iter().map(|(&num, &times)| (num, times)).collect();
                accumulate_group(grid, &modulus, &reduced, &rounds)?;
            }
        }
        Ok(())
    }
}

fn accumulate_group(
    grid: &mut Grid,
    modulus: &BigUint,
    weights: &[(BigUint, u64)],
    rounds: &[(&BigInt, u64)],
) -> std::result::Result<(), &'static str> {
    if rounds.len() * weights.len() < 200_000 || rounds.len() < 3 {
        accumulate_chunk(grid, modulus, weights, rounds);
        return Ok(());
    }
    let mut chunks = rounds.chunks(rounds.len().div_ceil(3));
    let first = chunks.next().ok_or("phase_grid_limit")?;
    std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for chunk in chunks {
            let mut local = Grid::new(grid.n, grid.by_shape);
            let worker = std::thread::Builder::new()
                .spawn_scoped(scope, move || {
                    accumulate_chunk(&mut local, modulus, weights, chunk);
                    local.cols
                })
                .map_err(|_| "component_worker_error")?;
            workers.push(worker);
        }
        accumulate_chunk(grid, modulus, weights, first);
        for worker in workers {
            let cols = worker.join().map_err(|_| "component_worker_error")?;
            for (out, add) in grid.cols.iter_mut().zip(cols) {
                for (total, count) in out.iter_mut().zip(add) {
                    *total += count;
                }
            }
        }
        Ok(())
    })
}

fn accumulate_chunk(
    grid: &mut Grid,
    modulus: &BigUint,
    weights: &[(BigUint, u64)],
    rounds: &[(&BigInt, u64)],
) {
    let top = grid.first + grid.cols.len() as u64;
    let mask = (BigUint::from(1u32) << top) - 1u32;
    let mut batch = Batch {
        packed: vec![Packed::default(); grid.cols.len()],
        count: 0,
        mult: 0,
    };
    let guard = modulus.bits().div_ceil(64) as usize;
    let shift = (guard + 1) * 64;
    for &(num, times) in rounds {
        let r = residue(num, modulus);
        if r.is_zero() {
            continue;
        }
        let a = (&r << (shift + top as usize)) / modulus;
        for (w, m) in weights {
            let product = &a * w;
            let mult = u128::from(times) * u128::from(*m);
            let mut limbs = product.iter_u64_digits();
            if limbs.nth(guard) == Some(u64::MAX) {
                let z = (((&r * w) % modulus) << top) / modulus;
                accumulate_word(&mut grid.cols, grid.first, &z, mult);
            } else if top <= 128 {
                let lo = u128::from(limbs.next().unwrap_or(0));
                let hi = u128::from(limbs.next().unwrap_or(0));
                let word = (lo | (hi << 64)) & (u128::MAX >> (128 - top));
                batch.add(grid, word, mult);
            } else {
                let z = (&product >> shift) & &mask;
                accumulate_word(&mut grid.cols, grid.first, &z, mult);
            }
        }
    }
    batch.flush(grid);
}

fn choose_impl(geo: &OrderFindingGeometry,
    leaves: &[Leaf],
    calls: u64,
    allowance: &str,
    cutoff: Option<u64>,
    mut rounds: Option<Rounds<'_>>) -> std::result::Result<Value, &'static str> {
    let d = &Shape::new(geo);
    let reserved = reserve(geo, allowance)?;
    let controlled = rounds.is_some();
    let mut shapes = BTreeMap::new();
    let mut removed = 0u64;
    let mut delta = 0i128;
    for leaf @ (_, den, x, z, mult) in leaves {
        let n = x.checked_add(*z).ok_or("phase_grid_limit")?;
        if *x == 0 || *z == 0 || n > 2 * d.scale || den.is_zero() || *mult == 0 || calls == 0 {
            return Err("phase_grid_limit");
        }
        if cutoff.is_some_and(|limit| n > limit) {
            continue;
        }
        let count = mult.checked_mul(calls).ok_or("phase_grid_limit")?;
        let sites = count.checked_mul(n).ok_or("phase_grid_limit")?;
        removed = removed.checked_add(sites).ok_or("phase_grid_limit")?;
        delta -= i128::from(8 * (2 * n - 2 - x.max(z))) * i128::from(count);
        shapes.entry((n, *x, *z)).or_insert_with(Vec::new).push(leaf);
    }
    let &(max_n, _, _) = shapes.keys().next_back().ok_or("no_catalytic_shape")?;
    if controlled && shapes.len() > 32 {
        return Err("phase_grid_limit");
    }
    let mut grids = Vec::new();
    if cutoff.is_none() {
        grids.push(Grid::new(max_n, false));
    }
    for (&(n, _, _), rows) in &shapes {
        if cutoff.is_some() {
            grids.push(Grid::new(n, true));
        }
        let grid = grids.last_mut().ok_or("no_catalytic_shape")?;
        for row in rows {
            grid.rounding += BigUint::from(row.4 * calls) << n;
        }
        if let Some(rounds) = &mut rounds {
            rounds.accumulate(grid, rows)?;
        } else {
            for row in rows {
                accumulate(&mut grid.cols, grid.first, row, calls);
            }
        }
    }
    let (w, state, bound) = optimize(geo, &grids, max_n, &reserved)?;
    let leaf_qubits = shapes
        .keys()
        .map(|&(n, _, z)| {
            let q = if controlled { n } else { 0 };
            n + (2 * z + 1).max(q + w - 2)
        })
        .max();
    let ands = u64::try_from(state.ands).map_err(|_| "phase_grid_limit")?;
    ands.checked_mul(4).ok_or("phase_grid_limit")?;
    let shell_delta = i64::try_from(delta).map_err(|_| "phase_grid_limit")?;
    let mut change = json!({
        "kind":"catalytic_step", "W":w, "G":state.guards[0], "ands":ands,
        "controlled":controlled, "cutoff":cutoff, "allowance":allowance,
        "shell_delta":shell_delta, "rotations_removed":removed, "leaf_qubits":leaf_qubits,
        "bound_units":bound.to_string(), "reserved_units":reserved.to_string(), "nuLo":state.nu
    });
    if state.guards.len() > 1 {
        change["G"] = json!(state.guards);
        change["shapes"] = json!(shapes
            .keys()
            .map(|&(_, x, z)| [x, z])
            .collect::<Vec<_>>());
    }
    Ok(change)
}

pub fn choose(geo: &OrderFindingGeometry,
    leaves: &[Leaf],
    calls: u64,
    allowance: &str,
    cutoff: Option<u64>) -> std::result::Result<Value, &'static str> {
    choose_impl(geo, leaves, calls, allowance, cutoff, None)
}

pub fn controlled(geo: &OrderFindingGeometry,
    leaves: &[Leaf],
    multipliers: &[(BigInt, BigUint)],
    allowance: &str,
    cutoff: Option<u64>) -> std::result::Result<Value, &'static str> {
    let rounds = Rounds::new(geo, leaves, multipliers)?;
    choose_impl(geo,
        leaves,
        multipliers.len() as u64,
        allowance,
        cutoff,
        Some(rounds))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GrowReq {
    mode: String,
    bands: Vec<table::Band>,
    tree: Option<Vec<usize>>,
    #[serde(default = "exact_default")]
    exact_widths: bool,
    #[serde(default)]
    scratch_negation: bool,
    #[serde(default = "overflow_default")]
    overflow: String,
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

fn parse_grow_policy(request: &Value) -> std::result::Result<(Vec<table::Table>, Route), &'static str> {
    let req: GrowReq = serde_json::from_value(request.clone()).map_err(|_| "grow leaf expansion")?;
    if req.mode != "PhaseProduct"
        || !req.exact_widths
        || req.scratch_negation
        || req.sliced_add
        || !matches!(req.adder.as_deref(), None | Some("cuccaro") | Some("gidney"))
        || req.overflow != "grow"
    {
        return Err("grow leaf expansion");
    }
    let tables = table::compile(req.bands).map_err(|_| "grow leaf expansion")?;
    let root = match &req.tree {
        None if request.get("tree").is_none() => Route::Bands,
        Some(tree) if tree.len() <= 1_000_000 => {
            let mut input = tree.as_slice();
            let root = Route::parse(&mut input, &tables, 0).map_err(|_| "grow leaf expansion")?;
            if !input.is_empty() {
                return Err("grow leaf expansion");
            }
            root
        }
        _ => return Err("grow leaf expansion"),
    };
    Ok((tables, root))
}

/// Exact parity with `native_census::arithmetic_ct` for grow requests.
pub fn arithmetic_ct_grow(
    request: &Value,
    geo: &OrderFindingGeometry,
    width: u64,
    t: u64,
) -> std::result::Result<(u64, u64, u64, u64, u64), &'static str> {
    if !(2..=geo.scratch_w).contains(&width) || t == 0 {
        return Err("kick_accounting");
    }
    let (tables, root) = parse_grow_policy(request)?;
    let mut engine = Engine::for_request(request).map_err(|_| "kick_accounting")?;
    let mut nodes = BTreeMap::from([(width, 1u64)]);
    let mut total = CensusCost::default();
    let mut workspace = 0;
    let mut signed = CensusCost::default();
    let mut signed_workspace = 0;
    while let Some((n, copies)) = nodes.pop_last() {
        if n < 2 {
            continue;
        }
        let (l, r) = (n / 2, n - n / 2);
        for size in [l, r] {
            *nodes.entry(size).or_default() += copies;
        }
        let part = engine
            .product(&tables, &root, t.min(l) + 1, t.min(r) + 1)
            .map_err(|_| "kick_accounting")?;
        total.add(part.cost, copies).map_err(|_| "kick_accounting")?;
        signed
            .add(
                CensusCost {
                    base: part.signed_saving,
                    rotations: 0,
                },
                copies,
            )
            .map_err(|_| "kick_accounting")?;
        signed_workspace = signed_workspace.max(part.signed_workspace);
        workspace = workspace.max(2 + part.peak);
    }
    Ok((
        total.base,
        total.rotations,
        workspace,
        signed.base,
        signed_workspace,
    ))
}

/// Arithmetic CT at an ancilla-free (shave) data, work or scratch site: the
/// same circuit `native_borrow::arithmetic_ct` builds for the full board, so
/// the request's node options (`tap_merge`, `cnot_taps`, `external_borrow`,
/// `kick_form`) and its `adder` are priced here exactly as there.
pub fn arithmetic_ct_shave(
    request: &Value,
    geo: &OrderFindingGeometry,
    width: u64,
    t: u64,
) -> std::result::Result<(u64, u64, u64), &'static str> {
    if request["overflow"] != "shave" || !(2..=geo.scratch_w).contains(&width) || t == 0 {
        return Err("kick_accounting");
    }
    native_borrow::arithmetic_ct(request, geo, width, t).map_err(|_| "kick_accounting")
}

/// Exact parity with `native_census::hybrid`, plus per-slot placement flags
/// `(fits_square, nominal_extra, selected_extra)` for grow hybrid kicks.
pub fn hybrid_grow_census(request: &Value, geo: &OrderFindingGeometry) -> std::result::Result<Value, &'static str> {
    let d = &Shape::new(geo);
    let (tables, root) = parse_grow_policy(request)?;
    let mut engine = Engine::for_request(request).map_err(|_| "kick_accounting")?;
    let data = engine
        .qft(&tables, &root, d.data + 1)
        .map_err(|_| "kick_accounting")?;
    let wide = engine
        .qft(&tables, &root, d.data + 2)
        .map_err(|_| "kick_accounting")?;
    let work = engine
        .qft(&tables, &root, d.work)
        .map_err(|_| "kick_accounting")?;
    let exponent = engine
        .qft(&tables, &root, d.x)
        .map_err(|_| "kick_accounting")?;
    let square = engine
        .product(&tables, &root, d.side, d.side)
        .map_err(|_| "kick_accounting")?;
    let load = engine
        .product(&tables, &root, d.data + 1, d.side)
        .map_err(|_| "kick_accounting")?;
    let unload = engine
        .product(&tables, &root, d.data + 2, d.side)
        .map_err(|_| "kick_accounting")?;
    let subtract = engine
        .product(&tables, &root, d.side, d.data + 2)
        .map_err(|_| "kick_accounting")?;
    let site3 = engine
        .product(&tables, &root, 2, d.data + 2)
        .map_err(|_| "kick_accounting")?;
    let mut x_cap = 0;
    let mut z_cap = 0;
    for summary in [data, wide, work] {
        x_cap = x_cap.max(summary.rx - 1);
        z_cap = z_cap.max(summary.rz - 1);
    }
    for summary in [load, unload, subtract, site3] {
        x_cap = x_cap.max(summary.rx);
        z_cap = z_cap.max(summary.rz);
    }
    let mut extra = json!({});
    let mut signed = json!({});
    let mut placements = json!({});
    for (name, summary) in [
        ("qft1", work),
        ("qft2", data),
        ("qft5", work),
        ("cmpCarry", data),
        ("cmpAccum", data),
        ("cmpLow", work),
        ("cmpLowM", work),
        ("cmpWide", wide),
        ("site3", site3),
    ] {
        signed[name] = json!([summary.signed_saving, summary.signed_workspace]);
    }
    let mut peak = json!({
        "cmpWide": wide.peak,
        "site3": 2 + site3.peak,
        "exponent": exponent.peak,
        "qft1": work.peak,
        "qft5": work.peak,
        "qft2": data.peak,
        "cmpLow": work.peak,
        "cmpLowM": work.peak,
        "cmpAccum": data.peak,
        "cmpCarry": data.peak,
        "site4High": 0
    });
    for (name, x, z, plain, controlled) in [
        ("load", d.data + 1, d.side, load, true),
        ("unload", d.data + 2, d.side, unload, true),
        ("subtract", d.side, d.data + 2, subtract, false),
        ("site4Low", d.side, d.data + 2, subtract, false),
    ] {
        let (dx, dz) = (d.side - x, d.side - z);
        let fits = dx <= x_cap && square.rx <= x_cap - dx && dz <= z_cap && square.rz <= z_cap - dz;
        let member = if fits { square } else { plain };
        signed[name] = json!([member.signed_saving, member.signed_workspace]);
        let mut cost = member.cost;
        if controlled {
            cost = cost.controlled().map_err(|_| "kick_accounting")?;
        }
        extra[name] = json!([cost.base, cost.rotations]);
        let nominal = 2 + dx + dz + square.peak;
        let active = if fits { nominal } else { 2 + plain.peak };
        peak[name] = json!(nominal.max(active));
        let (ex_x, ex_z) = if fits { (d.side, d.side) } else { (x, z) };
        placements[name] = json!({
            "fits": fits,
            "xw": x,
            "zw": z,
            "ex_x": ex_x,
            "ex_z": ex_z,
            "nominal_extra": nominal,
            "selected_extra": active,
            "phase_extra": nominal.max(active)
        });
    }
    for (name, summary) in [
        ("site3", site3),
        ("cmpWide", wide),
        ("data", data),
        ("work", work),
        ("exponent", exponent),
    ] {
        extra[name] = json!([summary.cost.base, summary.cost.rotations]);
    }
    Ok(json!({
        "extra": extra,
        "peak": peak,
        "pool_caps": [x_cap, z_cap],
        "signed": signed,
        "placements": placements
    }))
}

#[cfg(test)]
mod shave_ct_tests {
    use super::arithmetic_ct_shave;
    use forshor_schema::geometry::OrderFindingGeometry;
    use serde_json::json;

    fn geo2048() -> OrderFindingGeometry {
        OrderFindingGeometry::for_n(2048).unwrap()
    }

    fn shave_k2() -> serde_json::Value {
        json!({
            "mode": "PhaseProduct",
            "bands": [{
                "threshold": 14,
                "k": 2,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0],
                        [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]
            }],
            "exact_widths": true,
            "overflow": "shave",
            "scratch_negation": false
        })
    }

    #[test]
    fn shave_ct_prices_the_requested_node_options() {
        let plain = arithmetic_ct_shave(&shave_k2(), &geo2048(), 2347, 40).unwrap();
        // cnot_taps leaves this CT's census unchanged; the others change it.
        for (key, value, changes) in [
            ("cnot_taps", json!(true), false),
            ("tap_merge", json!(true), true),
            ("external_borrow", json!(true), true),
            ("kick_form", json!("b2u"), true),
            ("adder", json!("gidney"), true),
        ] {
            let mut request = shave_k2();
            request[key] = value;
            let got = arithmetic_ct_shave(&request, &geo2048(), 2347, 40).unwrap();
            assert_eq!(Ok(got), native_borrow::arithmetic_ct(&request, &geo2048(), 2347, 40), "{key}");
            assert_eq!(got != plain, changes, "{key}");
        }
    }
}
