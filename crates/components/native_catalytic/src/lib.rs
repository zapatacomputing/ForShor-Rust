//! Shared and controlled phase-product grids (forshor-submissions 2ed81b01,
//! export_v2/{phase_rounds,phase_overlay}.py). All charges are per logical run.
#![forbid(unsafe_code)]
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::Zero;
use serde_json::{json, Value};
use std::collections::BTreeMap;

type Leaf = (BigInt, BigUint, u64, u64, u64);
const SCALE_BITS: u64 = 4398;
const MAX_MERGE: usize = 65_536;
pub const STOCK_W_MIN: u64 = 32;
pub const STOCK_W_MAX: u64 = 64;
pub const EXTENDED_W_MIN: u64 = 4;
pub const EXTENDED_W_MAX: u64 = 256;

/// Accepted numeric parameter ranges for catalytic phase-product steps.
pub fn parameter_ranges() -> Value {
    json!({
        "schema": "forshor.catalytic-parameter-ranges/v1",
        "max_error": {
            "format": "<digits>e-<scale>",
            "min_scale": 1,
            "max_scale": 60,
            "min_value": "1e-60",
            "exclusive_upper_bound_delta_1e2": "5e-3",
            "stock_grid_typical_min": "1e-8",
            "extended_grid_min": "1e-60"
        },
        "gradient_width_W": {
            "stock": [STOCK_W_MIN, STOCK_W_MAX],
            "extended": [EXTENDED_W_MIN, EXTENDED_W_MAX],
            "floor": EXTENDED_W_MIN,
            "ceiling": EXTENDED_W_MAX
        },
        "max_leaf_bits": {
            "min": 1,
            "max": 2 * SCALE_BITS,
            "empty_cutoff_behavior": "zero_catalytic_leaves"
        },
        "calls": {
            "min": 1,
            "max": forshor_schema::MAX_CATALYTIC_ROUNDS
        }
    })
}

pub fn reserve(text: &str) -> Result<BigUint, String> {
    reserve_at(text, SCALE_BITS)
}

/// `reserve` on the grid of `2^-scale_bits` units (the run's scratch-register width).
pub fn reserve_at(text: &str, scale_bits: u64) -> Result<BigUint, String> {
    let (digits, exponent) = text.split_once("e-").ok_or("phase_budget")?;
    if !digits.bytes().chain(exponent.bytes()).all(|b| b.is_ascii_digit()) {
        return Err("phase_budget".into());
    }
    let scale = exponent.parse::<u32>().map_err(|_| "phase_budget")?;
    let ten = BigUint::from(10u32);
    let amount = digits.parse::<BigUint>().map_err(|_| "phase_budget")?;
    if scale > 60 || amount.is_zero() || amount >= ten.pow(scale) {
        return Err("phase_budget".into());
    }
    Ok((amount * ten.pow(60 - scale) * 7u32) << scale_bits)
}

// Index p = F-j counts positions from the high end. The carry j=F is
// excluded. Every p>w_max costs W-2 ANDs and contributes to nu_lo at every W.
type Columns = Vec<u128>;

fn residue(num: &BigInt, den: &BigUint) -> BigUint {
    let mut rem = num.magnitude() % den;
    if num.sign() == Sign::Minus && !rem.is_zero() {
        rem = den - rem;
    }
    rem
}

fn accumulate(cols: &mut [Columns], first: u64, w_max: u64, leaf: &Leaf, calls: u64) {
    let (num, den, _, _, mult) = leaf;
    let m = u128::from(*mult) * u128::from(calls);
    let top = first + cols.len() as u64;
    let z = (residue(num, den) << top) / den;
    accumulate_word(cols, first, w_max, &z, m);
}

fn accumulate_word(cols: &mut [Columns], first: u64, w_max: u64, z: &BigUint, m: u128) {
    let top = first + cols.len() as u64;
    let overflow_idx = w_max as usize + 1;
    for (offset, col) in cols.iter_mut().enumerate() {
        let f = first + offset as u64;
        // Half-up rounding of frac(tau)*2^F, reduced modulo 2^F.
        let mut k = (z >> (top - f)) + u32::from(z.bit(top - f - 1));
        k.set_bit(f, false);
        let digits = ((&k * 3u32) ^ k) >> 1usize;
        let mut low = digits.count_ones() - u64::from(digits.bit(f));
        for p in 1..=w_max.min(f) {
            if digits.bit(f - p) {
                col[p as usize] += m;
                low -= 1;
            }
        }
        col[overflow_idx] += m * u128::from(low);
    }
}

struct Grid {
    n: u64,
    by_shape: bool,
    w_min: u64,
    w_max: u64,
    g_extra: u64,
    first: u64,
    cols: Vec<Columns>,
    // sum(m * 2^n) over occurrences. Dividing by 2^(G+2) gives rounding units.
    rounding: BigUint,
}

impl Grid {
    fn new(n: u64, by_shape: bool, w_min: u64, w_max: u64, g_extra: u64) -> Self {
        let first = if by_shape {
            w_min.max(n.saturating_sub(2))
        } else {
            w_min + n.saturating_sub(12)
        };
        let len = (w_max + 1 + n + g_extra - first) as usize;
        let width = w_max as usize + 2;
        Self {
            n,
            by_shape,
            w_min,
            w_max,
            g_extra,
            first,
            cols: vec![vec![0; width]; len],
            rounding: BigUint::zero(),
        }
    }

    fn min_guard(&self, w: u64) -> u64 {
        self.n.saturating_sub(if self.by_shape { w + 2 } else { 12 })
    }

    fn max_guard(&self) -> u64 {
        self.n + self.g_extra
    }

    fn point(&self, w: u64, g: u64, max_g: u64) -> (u128, u128, BigUint) {
        let col = &self.cols[(w + g - self.first) as usize];
        let mut ands = 0;
        let mut nu = 0;
        for (p, &count) in col.iter().enumerate() {
            if count == 0 {
                continue;
            }
            ands += count * p.min(w as usize).saturating_sub(2) as u128;
            if p > w as usize {
                nu += count;
            }
        }
        // Across all guards, units are integers in multiples of 2^(-max_g-2).
        let units = (&self.rounding << (max_g - g)) + (BigUint::from(nu) << (max_g + 2));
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

fn pi_twice_scaled(scale_bits: u64) -> BigUint {
    (BigUint::from(628318530717958647692528676656u128)
        * 7u32
        * BigUint::from(10u32).pow(31))
        << scale_bits
}

// Shared W. Uncut uses one grid across all shapes. Otherwise merge shapes
// in (n,lx,lz) order, retaining every strict improvement in error after
// sorting by (ANDs, guard prefix). Never truncate a frontier to fit a limit.
fn optimize(
    grids: &[Grid],
    max_n: u64,
    reserve: &BigUint,
    w_min: u64,
    w_max: u64,
    g_extra: u64,
    stock_mode: bool,
    scale_bits: u64,
) -> Result<(u64, State, BigUint), String> {
    let pi_twice = pi_twice_scaled(scale_bits);
    let max_g = max_n + g_extra;
    let mut best: Option<(u64, State)> = None;
    for w in w_min..=w_max {
        let cap = (reserve << (w + max_g + 2)) / &pi_twice;
        let mut states = vec![State::default()];
        for grid in grids {
            let mut merged = Vec::new();
            for g in grid.min_guard(w)..=grid.max_guard() {
                let (ands, nu, units) = grid.point(w, g, max_g);
                for state in &states {
                    let sum = &state.units + &units;
                    if sum > cap {
                        continue;
                    }
                    if merged.len() == MAX_MERGE {
                        return Err("phase_frontier_limit".into());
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
            // Widths are visited in order, so ties keep the smaller W.
            if best.as_ref().is_none_or(|(_, old)| state.ands < old.ands) {
                best = Some((w, state));
            }
        }
    }
    let (w, state) = best.ok_or("phase_grid_unavailable")?;
    if stock_mode {
        let edge_guard = grids
            .iter()
            .zip(&state.guards)
            .any(|(grid, &g)| g == grid.min_guard(w) || g == grid.max_guard());
        if w == w_min || w == w_max || edge_guard {
            return Err("phase_grid_boundary".into());
        }
    } else if w == EXTENDED_W_MAX {
        return Err("phase_grid_boundary".into());
    }
    let shift = w + max_g + 2;
    let scaled = &state.units * pi_twice;
    let bound = if shift <= scale_bits {
        let b = &scaled >> shift;
        if (&b << shift) != scaled {
            return Err("phase_bound_scale".into());
        }
        b
    } else {
        let mask = (BigUint::from(1u32) << shift) - 1u32;
        let rem = &scaled & mask;
        (&scaled >> shift) + u32::from(!rem.is_zero())
    };
    Ok((w, state, bound))
}

/// Each row is (signed turn numerator, positive denominator, lx, lz, multiplicity
/// per call). Equal turns of the same shape may be merged. This input does not
/// encode #397's canonical leaf order, so no Merkle commitment is inferred.
pub fn choose(
    leaves: &[(BigInt, BigUint, u64, u64, u64)],
    calls: u64,
    allowance: &str,
    cutoff: Option<u64>,
) -> Result<Value, String> {
    choose_at(leaves, calls, allowance, cutoff, SCALE_BITS)
}

/// `choose` with the error grid at `2^-scale_bits` (the run's scratch-register width).
pub fn choose_at(
    leaves: &[(BigInt, BigUint, u64, u64, u64)],
    calls: u64,
    allowance: &str,
    cutoff: Option<u64>,
    scale_bits: u64,
) -> Result<Value, String> {
    choose_impl(leaves, calls, allowance, cutoff, None, scale_bits)
}

/// Controlled steps 1 and 5: each raw path weight is multiplied by each
/// round factor before taking the fractional part. Multiplicities are per call.
pub fn controlled(
    leaves: &[(BigInt, BigUint, u64, u64, u64)],
    multipliers: &[(BigInt, BigUint)],
    allowance: &str,
    cutoff: Option<u64>,
) -> Result<Value, String> {
    controlled_at(leaves, multipliers, allowance, cutoff, SCALE_BITS)
}

/// `controlled` with the error grid at `2^-scale_bits`.
pub fn controlled_at(
    leaves: &[(BigInt, BigUint, u64, u64, u64)],
    multipliers: &[(BigInt, BigUint)],
    allowance: &str,
    cutoff: Option<u64>,
    scale_bits: u64,
) -> Result<Value, String> {
    let rounds = Rounds::new(leaves, multipliers, scale_bits)?;
    choose_impl(leaves, multipliers.len() as u64, allowance, cutoff, Some(rounds), scale_bits)
}

fn solve_window(
    shapes: &BTreeMap<(u64, u64, u64), Vec<&Leaf>>,
    max_n: u64,
    calls: u64,
    cutoff: Option<u64>,
    reserved: &BigUint,
    rounds: &mut Option<Rounds<'_>>,
    w_min: u64,
    w_max: u64,
    g_extra: u64,
    stock_mode: bool,
    scale_bits: u64,
) -> Result<(u64, State, BigUint), String> {
    let mut grids = Vec::new();
    if cutoff.is_none() {
        grids.push(Grid::new(max_n, false, w_min, w_max, g_extra));
    }
    for (&(n, _, _), rows) in shapes {
        if cutoff.is_some() {
            grids.push(Grid::new(n, true, w_min, w_max, g_extra));
        }
        let grid = grids.last_mut().ok_or("no_catalytic_shape")?;
        for row in rows {
            grid.rounding += BigUint::from(row.4 * calls) << n;
        }
        if let Some(rounds) = rounds.as_mut() {
            rounds.accumulate(grid, rows)?;
        } else {
            for row in rows {
                accumulate(&mut grid.cols, grid.first, grid.w_max, row, calls);
            }
        }
    }
    optimize(&grids, max_n, reserved, w_min, w_max, g_extra, stock_mode, scale_bits)
}

fn choose_impl(
    leaves: &[Leaf],
    calls: u64,
    allowance: &str,
    cutoff: Option<u64>,
    mut rounds: Option<Rounds<'_>>,
    scale_bits: u64,
) -> Result<Value, String> {
    if cutoff == Some(0) {
        return Err("invalid_phase_cutoff".into());
    }
    let reserved = reserve_at(allowance, scale_bits)?;
    let controlled = rounds.is_some();
    if leaves.is_empty() {
        return Err("no_catalytic_shape".into());
    }
    let mut shapes = BTreeMap::new();
    let mut removed = 0u64;
    let mut delta = 0i128;
    let mut min_leaf_bits = u64::MAX;
    for leaf @ (_, den, x, z, mult) in leaves {
        let n = x.checked_add(*z).ok_or("phase_leaf_width")?;
        if *x == 0 || *z == 0 || n > 2 * scale_bits || den.is_zero() || *mult == 0 || calls == 0 {
            return Err("invalid_phase_leaf".into());
        }
        min_leaf_bits = min_leaf_bits.min(n);
        if cutoff.is_some_and(|limit| n > limit) {
            continue;
        }
        let count = mult.checked_mul(calls).ok_or("step_overflow")?;
        let sites = count.checked_mul(n).ok_or("step_overflow")?;
        removed = removed.checked_add(sites).ok_or("step_overflow")?;
        // SignedProduct costs 16*x*z T. ProductPhaseLeaf adds two signed
        // corrections (2*x-1 and 2*z-1) and saves max(x,z) on Product, twice.
        // The controlled board's 4*n site charge remains for q=ctrl AND p.
        delta -= i128::from(8 * (2 * n - 2 - x.max(z))) * i128::from(count);
        shapes.entry((n, *x, *z)).or_insert_with(Vec::new).push(leaf);
    }
    if shapes.is_empty() {
        // Explicit cutoff below the smallest policy leaf: zero catalytic leaves,
        // preserving all rotations for residual synthesis.
        return Ok(json!({
            "kind": "catalytic_step",
            "W": 0u64,
            "G": 0u64,
            "ands": 0u64,
            "controlled": controlled,
            "cutoff": cutoff,
            "allowance": allowance,
            "shell_delta": 0i64,
            "rotations_removed": 0u64,
            "leaf_qubits": 0u64,
            "bound_units": "0",
            "reserved_units": reserved.to_string(),
            "nuLo": 0u64,
            "catalytic_leaves": 0u64,
            "min_leaf_bits": min_leaf_bits
        }));
    }
    let &(max_n, _, _) = shapes.keys().next_back().ok_or("no_catalytic_shape")?;
    if controlled && shapes.len() > 32 {
        return Err("phase_round_limit".into());
    }
    let stock_result = solve_window(
        &shapes,
        max_n,
        calls,
        cutoff,
        &reserved,
        &mut rounds,
        STOCK_W_MIN,
        STOCK_W_MAX,
        0,
        true,
        scale_bits,
    );
    let ((w, state, bound), extended_range) = match stock_result {
        Ok(solved) => (solved, None),
        Err(ref err) if err == "phase_grid_unavailable" || err == "phase_grid_boundary" => {
            // Estimate required W from total rounding weight and error reserve.
            let total_occ: BigUint = shapes
                .iter()
                .map(|(_, rows)| rows.iter().map(|r| BigUint::from(r.4 * calls)).sum::<BigUint>())
                .sum();
            let pi_twice = pi_twice_scaled(scale_bits);
            let est_w = (&pi_twice * (&total_occ.max(BigUint::from(1u32))))
                .bits()
                .saturating_sub(reserved.bits());
            let mut windows: Vec<(u64, u64, u64)> = Vec::new();
            if err == "phase_grid_boundary" && est_w < STOCK_W_MAX {
                windows.push((EXTENDED_W_MIN, STOCK_W_MAX, 16));
            }
            let hi_lo = est_w
                .saturating_sub(8)
                .clamp(EXTENDED_W_MIN, EXTENDED_W_MAX - 16);
            let hi_hi = (hi_lo + 48).min(EXTENDED_W_MAX);
            windows.push((hi_lo, hi_hi, 16));
            if hi_hi < EXTENDED_W_MAX {
                windows.push((hi_hi.saturating_sub(4), EXTENDED_W_MAX, 16));
            }
            let mut last_err = err.clone();
            let mut found = None;
            for (w_lo, w_hi, g_ext) in windows {
                // Reset round work budget when retrying an extended grid window.
                if let Some(r) = rounds.as_mut() {
                    r.reset_budget();
                }
                match solve_window(
                    &shapes,
                    max_n,
                    calls,
                    cutoff,
                    &reserved,
                    &mut rounds,
                    w_lo,
                    w_hi,
                    g_ext,
                    false,
                    scale_bits,
                ) {
                    Ok(solved) => {
                        found = Some((solved, Some([w_lo, w_hi])));
                        break;
                    }
                    Err(e) => last_err = e,
                }
            }
            match found {
                Some(pair) => pair,
                None => return Err(last_err),
            }
        }
        Err(e) => return Err(e),
    };
    let leaf_qubits = shapes
        .keys()
        .map(|&(n, _, z)| {
            let q = if controlled { n } else { 0 };
            n + (2 * z + 1).max(q + w - 2)
        })
        .max();
    let ands = u64::try_from(state.ands).map_err(|_| "step_overflow")?;
    ands.checked_mul(4).ok_or("step_overflow")?;
    let shell_delta = i64::try_from(delta).map_err(|_| "step_overflow")?;
    let mut change = json!({
        "kind":"catalytic_step", "W":w, "G":state.guards[0], "ands":ands,
        "controlled":controlled, "cutoff":cutoff, "allowance":allowance,
        "shell_delta":shell_delta, "rotations_removed":removed, "leaf_qubits":leaf_qubits,
        "bound_units":bound.to_string(), "reserved_units":reserved.to_string(), "nuLo":state.nu
    });
    if let Some(range) = extended_range {
        change["grid_range"] = json!(range);
    }
    if state.guards.len() > 1 {
        change["G"] = json!(state.guards);
        change["shapes"] = json!(shapes.keys().map(|&(_, x, z)| [x, z]).collect::<Vec<_>>());
    }
    Ok(change)
}

// One set of 64 byte counters per precision, plus the population below
// those positions. Each lane counts at most 255 words before a flush; a
// packed addition therefore cannot carry between adjacent counters.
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
            // F <= 127. Overflow of 3*k discards only the excluded carry.
            // Rounding to 2^F likewise puts its sole digit in that carry.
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
    // Group by denominator before reduction: an integer part of a rational
    // factor cannot be discarded when the path weight is non-integral.
    factors: BTreeMap<&'a BigUint, BTreeMap<&'a BigInt, u64>>,
    initial_budget: u64,
    remaining: u64,
}

impl<'a> Rounds<'a> {
    fn new(leaves: &[Leaf], multipliers: &'a [(BigInt, BigUint)], scale_bits: u64) -> Result<Self, String> {
        let cap = 32_768u64.max(2 * scale_bits);
        if multipliers.is_empty() || multipliers.iter().any(|(_, den)| den.is_zero()) {
            return Err("invalid_phase_round".into());
        }
        if leaves.len() > 100_000
            || multipliers.len() > forshor_schema::MAX_CATALYTIC_ROUNDS as usize
            || leaves.iter().any(|(a, b, ..)| a.bits().max(b.bits()) > cap)
            || multipliers.iter().any(|(a, b)| a.bits().max(b.bits()) > cap)
        {
            return Err("phase_round_limit".into());
        }
        let mut factors = BTreeMap::new();
        for (num, den) in multipliers {
            let group = factors.entry(den).or_insert_with(BTreeMap::new);
            *group.entry(num).or_insert(0) += 1;
        }
        let distinct: u64 = factors.values().map(|g| g.len() as u64).sum();
        let scale = distinct.div_ceil(4095).clamp(1, 16);
        let budget = 64_000_000u64.saturating_mul(scale);
        Ok(Self {
            factors,
            initial_budget: budget,
            remaining: budget,
        })
    }

    fn reset_budget(&mut self) {
        self.remaining = self.initial_budget;
    }

    fn accumulate(&mut self, grid: &mut Grid, rows: &[&Leaf]) -> Result<(), String> {
        let top = grid.first + grid.cols.len() as u64;
        let mut bases = BTreeMap::new();
        for &(num, den, _, _, mult) in rows {
            bases.entry(den).or_insert_with(Vec::new).push((num, *mult));
        }
        if bases.len() * self.factors.len() > 4096 {
            return Err("phase_round_limit".into());
        }
        for (den, weights) in bases {
            for (&factor_den, factors) in &self.factors {
                let modulus = den * factor_den;
                // Permit 64M ordinary 2048-bit products. Charge large moduli
                // quadratically, wide grids separately, and at least 16 units
                // per round for the division to obtain the fixed-point factor.
                let product_cost = modulus.bits().div_ceil(2304).pow(2);
                let grid_cost = if top <= 128 && grid.w_max == STOCK_W_MAX {
                    1
                } else {
                    16 * top.div_ceil(256)
                };
                let work = weights.len().max(16) as u64
                    * factors.len() as u64
                    * product_cost
                    * grid_cost;
                self.remaining = self.remaining.checked_sub(work).ok_or("phase_round time limit")?;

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

// For board-sized groups, split the rounds over at most three private grids.
// Only column sums are merged; the caller has already counted all occurrences
// once for the rounding term, sites and shell charge.
fn accumulate_group(
    grid: &mut Grid,
    modulus: &BigUint,
    weights: &[(BigUint, u64)],
    rounds: &[(&BigInt, u64)],
) -> Result<(), String> {
    if rounds.len() * weights.len() < 200_000 || rounds.len() < 3 {
        accumulate_chunk(grid, modulus, weights, rounds);
        return Ok(());
    }
    let mut chunks = rounds.chunks(rounds.len().div_ceil(3));
    let first = chunks.next().ok_or("invalid_phase_round")?;
    std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for chunk in chunks {
            let mut local = Grid::new(
                grid.n,
                grid.by_shape,
                grid.w_min,
                grid.w_max,
                grid.g_extra,
            );
            let worker = std::thread::Builder::new()
                .spawn_scoped(scope, move || {
                    accumulate_chunk(&mut local, modulus, weights, chunk);
                    local.cols
                })
                .map_err(|_| "phase_round_worker")?;
            workers.push(worker);
        }
        accumulate_chunk(grid, modulus, weights, first);
        for worker in workers {
            let cols = worker.join().map_err(|_| "phase_round_worker")?;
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
    let use_packed = top <= 128 && grid.w_max == STOCK_W_MAX;
    let mask = (BigUint::from(1u32) << top) - 1u32;
    let mut batch = Batch {
        packed: if use_packed {
            vec![Packed::default(); grid.cols.len()]
        } else {
            Vec::new()
        },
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
        // #397 phase_rounds._round_floors: A = floor(r*2^P/D).
        // A*w <= r*w*2^P/D < A*w + w, w < 2^(shift-64).
        // Only an all-ones guard limb can carry into the window.
        let a = (&r << (shift + top as usize)) / modulus;
        for (w, m) in weights {
            let product = &a * w;
            let mult = u128::from(times) * u128::from(*m);
            let mut limbs = product.iter_u64_digits();
            if limbs.nth(guard) == Some(u64::MAX) {
                let z = (((&r * w) % modulus) << top) / modulus;
                accumulate_word(&mut grid.cols, grid.first, grid.w_max, &z, mult);
            } else if use_packed {
                let lo = u128::from(limbs.next().unwrap_or(0));
                let hi = u128::from(limbs.next().unwrap_or(0));
                let word = (lo | (hi << 64)) & (u128::MAX >> (128 - top));
                batch.add(grid, word, mult);
            } else {
                let z = (&product >> shift) & &mask;
                accumulate_word(&mut grid.cols, grid.first, grid.w_max, &z, mult);
            }
        }
    }
    if use_packed {
        batch.flush(grid);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_leaves() -> Vec<Leaf> {
        vec![
            (BigInt::from(314159265i64), BigUint::from(1_000_000_007u64), 13, 13, 4000),
            (BigInt::from(-271828182i64), BigUint::from(1_000_000_009u64), 13, 13, 3000),
        ]
    }

    #[test]
    fn scale_bits_at_4398_is_the_default_and_other_widths_price() {
        let leaves = sample_leaves();
        let want = choose(&leaves, 4095, "1e-6", None).unwrap();
        assert_eq!(choose_at(&leaves, 4095, "1e-6", None, 4398).unwrap(), want);
        assert_eq!(reserve_at("1e-6", 4398).unwrap(), reserve("1e-6").unwrap());
        for bits in [302u64 + 2 * 128, 8_800, 32_800] {
            let got = choose_at(&leaves, 4095, "1e-6", None, bits).unwrap();
            assert_eq!(got["W"], want["W"], "bits = {bits}");
            let reserved: BigUint = got["reserved_units"].as_str().unwrap().parse().unwrap();
            assert_eq!(reserved, reserve_at("1e-6", bits).unwrap());
        }
    }

    #[test]
    fn extended_phase_grid_below_1e8() {
        let leaves = sample_leaves();
        let stock = choose(&leaves, 4095, "1e-6", None).expect("stock 1e-6");
        let w_stock = stock["W"].as_u64().unwrap();
        assert!((33..=63).contains(&w_stock));

        for eps in ["1e-12", "1e-20", "1e-30", "1e-50"] {
            let res = choose(&leaves, 4095, eps, None).unwrap_or_else(|e| panic!("{eps}: {e}"));
            let w = res["W"].as_u64().unwrap();
            assert!(w > 64 && w <= EXTENDED_W_MAX, "eps={eps}, W={w}");
            let bound: BigUint = res["bound_units"].as_str().unwrap().parse().unwrap();
            let reserved: BigUint = res["reserved_units"].as_str().unwrap().parse().unwrap();
            assert!(bound <= reserved, "soundness violated for {eps}");
        }
    }

    #[test]
    fn lower_w_and_small_cutoff() {
        let leaves = sample_leaves();
        // Cutoff == Some(0) is rejected cleanly.
        assert_eq!(choose(&leaves, 4095, "1e-4", Some(0)), Err("invalid_phase_cutoff".into()));

        // Cutoff below smallest leaf (26) yields clean zero-catalytic-leaf passthrough.
        let empty = choose(&leaves, 4095, "1e-4", Some(24)).expect("cutoff 24");
        assert_eq!(empty["W"], 0);
        assert_eq!(empty["rotations_removed"], 0);
        assert_eq!(empty["catalytic_leaves"], 0);
        assert_eq!(empty["min_leaf_bits"], 26);

        // Very small leaf count at generous allowance triggers lower-edge W < 32 cleanly.
        let small = vec![(BigInt::from(7i64), BigUint::from(19u64), 4, 4, 1)];
        let low = choose(&small, 1, "1e-3", Some(8)).expect("low W");
        let w = low["W"].as_u64().unwrap();
        assert!((EXTENDED_W_MIN..=64).contains(&w), "unexpected W={w}");
    }

    #[test]
    fn controlled_extended_grid_and_ranges() {
        let leaves = sample_leaves();
        let mults = vec![
            (BigInt::from(5i64), BigUint::from(17u64)),
            (BigInt::from(11i64), BigUint::from(17u64)),
        ];
        let res = controlled(&leaves, &mults, "1e-18", None).expect("controlled 1e-18");
        assert!(res["W"].as_u64().unwrap() > 64);
        assert_eq!(res["controlled"], true);

        let ranges = parameter_ranges();
        assert_eq!(ranges["gradient_width_W"]["extended"], json!([4, 256]));
        assert_eq!(ranges["max_error"]["extended_grid_min"], "1e-60");
    }
}
