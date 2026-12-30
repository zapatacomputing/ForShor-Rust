//! One exact symbolic execution per distinct table. Width queries revisit
//! coefficient extrema rather than replaying the historical operation stream.
use crate::wire::{Band, InvCert};
use crate::{Error, Outcome};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, ToPrimitive, Zero};
use product_kernel::{add_scaled, checkpoints, exact_right, multiply, valid_op};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Clone)]
pub struct Budget {
    pub wide: usize,
    pub small: usize,
    bits: u64,
}

impl Budget {
    pub fn include(&mut self, other: &Budget) -> Outcome<()> {
        self.small += other.small;
        self.wide += other.wide;
        self.charge(other.bits)
    }

    fn charge(&mut self, bits: u64) -> Outcome<()> {
        self.bits += bits.max(64);
        if self.bits > 1024 * 1024 * 1024 {
            return Err(Error::Limit("coefficient_work"));
        }
        Ok(())
    }

    fn resolve(&mut self, fast: Option<i64>, wide: impl FnOnce() -> BigInt) -> Outcome<BigInt> {
        let value = match fast {
            Some(v) => {
                self.small += 1;
                BigInt::from(v)
            }
            None => {
                self.wide += 1;
                wide()
            }
        };
        self.charge(value.bits())?;
        Ok(value)
    }
}

// Lower limbs are unsigned and equally sized. The signed high limb is the only
// asymmetric factor. Positive and negative low-limb coefficients never cancel
// in a row extremum because their operands are independent.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
struct Envelope {
    positive: BigUint,
    negative: BigUint,
    top: BigInt,
}

impl Envelope {
    fn from_row(row: &[BigInt]) -> Self {
        let mut positive = BigUint::zero();
        let mut negative = BigUint::zero();
        for c in &row[..row.len() - 1] {
            if c.sign() == Sign::Minus {
                negative += c.magnitude();
            } else {
                positive += c.magnitude();
            }
        }
        Self {
            positive,
            negative,
            top: row[row.len() - 1].clone(),
        }
    }

    fn width(&self, lower_max: &BigUint, exponent: u32) -> u32 {
        let magnitude = self.top.magnitude();
        let extent = magnitude << exponent;
        let mut high = &self.positive * lower_max + &extent;
        let mut low = &self.negative * lower_max + &extent;
        if self.top.sign() == Sign::Minus {
            low -= magnitude;
        } else {
            high -= magnitude;
        }
        // Smallest signed width for [-low, high]. The range includes zero.
        if !low.is_zero() {
            low -= 1u32;
        }
        1 + high.bits().max(low.bits()) as u32
    }

    fn width_checked(&self, lower_max: &mut Option<BigUint>, limb: u32, top_bits: u32) -> u32 {
        if self.top.sign() != Sign::Minus && top_bits >= 1 {
            if let (Some(pos_lo), Some(neg_lo), Some(top_u)) = (
                self.positive.to_u64(),
                self.negative.to_u64(),
                self.top.magnitude().to_u64(),
            ) {
                if let Some(w) = crate::fast_check::summary_exact_width(
                    pos_lo,
                    neg_lo,
                    top_u,
                    u64::from(limb),
                    u64::from(top_bits),
                ) {
                    return w;
                }
            }
        }
        let low = lower_max.get_or_insert_with(|| (BigUint::one() << limb) - 1u32);
        self.width(low, top_bits.saturating_sub(1))
    }
}

fn prune_envelope_states(states: &BTreeSet<Envelope>) -> Vec<Envelope> {
    let mut nonneg_u64: Vec<(u64, u64, u64)> = Vec::new();
    let mut kept: Vec<Envelope> = Vec::new();
    for env in states {
        if env.top.sign() != Sign::Minus {
            if let (Some(p), Some(n), Some(t)) = (
                env.positive.to_u64(),
                env.negative.to_u64(),
                env.top.magnitude().to_u64(),
            ) {
                nonneg_u64.push((p, n, t));
                continue;
            }
        }
        kept.push(env.clone());
    }
    let frontier = crate::fast_check::prune_row_summary_frontier(&nonneg_u64);
    for (p, n, t) in frontier {
        kept.push(Envelope {
            positive: BigUint::from(p),
            negative: BigUint::from(n),
            top: BigInt::from(t),
        });
    }
    kept
}

#[derive(Clone)]
pub struct SideTable {
    pub k: u8,
    states: Vec<Envelope>,
    points: Vec<Envelope>,
    pub shave_rows: Vec<(usize, bool)>,
    pub ops: Vec<Vec<u32>>,
}

impl SideTable {
    pub fn widths_rect(&self, limb: u32, top: u32) -> (u32, Vec<u32>) {
        let mut low: Option<BigUint> = None;
        let demands: Vec<_> = self
            .states
            .iter()
            .map(|row| row.width_checked(&mut low, limb, top))
            .collect();
        let common = guard::working_width(&demands);
        let children = self
            .points
            .iter()
            .map(|row| row.width_checked(&mut low, limb, top).min(common))
            .collect();
        (common, children)
    }

    pub fn scan_widths_rect(&self, limb: u32, top: u32) -> (u32, Vec<u32>) {
        let k = usize::from(self.k);
        let mut cur = vec![limb; k];
        cur[k - 1] = top;
        let mut mx = limb.max(top);
        let mut checks = Vec::with_capacity(self.points.len());
        for op in &self.ops {
            match op[0] {
                0 => {
                    let i = op[1] as usize;
                    cur[i] = cur[i].saturating_add(op[2]);
                    mx = mx.max(cur[i]);
                }
                1 => {
                    let i = op[1] as usize;
                    cur[i] = cur[i].saturating_sub(op[2]);
                    mx = mx.max(cur[i]);
                }
                2 => {
                    let i = op[1] as usize;
                    cur[i] = cur[i].saturating_add(1);
                    mx = mx.max(cur[i]);
                }
                3 => {
                    let dst = op[1] as usize;
                    let src = op[2] as usize;
                    cur[dst] = 1u32.saturating_add(cur[dst].max(cur[src].saturating_add(op[4])));
                    mx = mx.max(cur[dst]);
                }
                4 => {
                    let i = op[1] as usize;
                    checks.push(1u32.saturating_add(cur[i]));
                }
                _ => (),
            }
        }
        let common = 1u32.saturating_add(mx);
        let children = checks.into_iter().map(|w| w.min(common)).collect();
        (common, children)
    }
}

pub struct Table {
    pub k: u8,
    pub kx: u8,
    pub ky: u8,
    pub kz: u8,
    pub asymmetric: bool,
    pub tag: String,
    pub general: bool,
    pub certified: bool,
    pub inv_cert_verified: bool,
    states: Vec<Envelope>,
    canonical: Vec<Envelope>,
    points: Vec<Envelope>,
    pub shave_rows: Vec<(usize, bool)>,
    pub raw_points: Vec<(bool, BigInt)>,
    pub ops: Vec<Vec<u32>>,
    side_tables: BTreeMap<u8, SideTable>,
}

impl Table {
    pub fn side_k(&self, side: usize, triple: bool) -> u8 {
        if !triple {
            if side == 0 {
                self.kx
            } else {
                self.kz
            }
        } else {
            match side {
                0 => self.kx,
                1 => self.ky,
                _ => self.kz,
            }
        }
    }

    pub fn side_ops(&self, side: usize, triple: bool) -> &[Vec<u32>] {
        let ks = self.side_k(side, triple);
        if !self.asymmetric || (ks == self.k && !self.ops.is_empty()) {
            &self.ops
        } else if let Some(st) = self.side_tables.get(&ks) {
            &st.ops
        } else {
            &self.ops
        }
    }

    pub fn side_shave_rows(&self, side: usize, triple: bool) -> &[(usize, bool)] {
        let ks = self.side_k(side, triple);
        if !self.asymmetric || (ks == self.k && !self.shave_rows.is_empty()) {
            &self.shave_rows
        } else if let Some(st) = self.side_tables.get(&ks) {
            &st.shave_rows
        } else {
            &self.shave_rows
        }
    }

    pub fn side_widths_rect(
        &self,
        side: usize,
        triple: bool,
        limb: u32,
        top: u32,
        exact_widths: bool,
    ) -> (u32, Vec<u32>) {
        let ks = self.side_k(side, triple);
        if !self.asymmetric || ks == self.k {
            if exact_widths {
                self.widths_rect(limb, top)
            } else {
                self.scan_widths_rect(limb, top)
            }
        } else if let Some(st) = self.side_tables.get(&ks) {
            if exact_widths {
                st.widths_rect(limb, top)
            } else {
                st.scan_widths_rect(limb, top)
            }
        } else if exact_widths {
            self.widths_rect(limb, top)
        } else {
            self.scan_widths_rect(limb, top)
        }
    }

    pub fn canonical_width(&self, width: u32) -> u32 {
        let limb = width / u32::from(self.k);
        let top = width - limb * (u32::from(self.k) - 1);
        let mut low: Option<BigUint> = None;
        self.canonical
            .iter()
            .map(|row| row.width_checked(&mut low, limb, top))
            .max()
            .unwrap_or(1)
    }

    pub fn widths(&self, width: u32) -> (u32, Vec<u32>) {
        let limb = width / u32::from(self.k);
        let top = width - limb * (u32::from(self.k) - 1);
        self.widths_rect(limb, top)
    }

    /// Exact working width & per-checkpoint widths for a register with `k - 1`
    /// lower limbs of width `limb` and top signed limb of width `top`.
    pub fn widths_rect(&self, limb: u32, top: u32) -> (u32, Vec<u32>) {
        let mut low: Option<BigUint> = None;
        let demands: Vec<_> = self
            .states
            .iter()
            .map(|row| row.width_checked(&mut low, limb, top))
            .collect();
        let common = guard::working_width(&demands);
        let children = self
            .points
            .iter()
            .map(|row| row.width_checked(&mut low, limb, top).min(common))
            .collect();
        (common, children)
    }

    /// Scanned working width (`Shor.nextSignedWidth`) for `(limb, top)` split.
    /// Mirrors `ForShor` `Statement.lean`: `updateWidthState` + `commonNeededWidth = 1 + max`.
    pub fn scan_widths_rect(&self, limb: u32, top: u32) -> (u32, Vec<u32>) {
        let k = usize::from(self.k);
        let mut cur = vec![limb; k];
        cur[k - 1] = top;
        let mut mx = limb.max(top);
        let mut checks = Vec::with_capacity(self.points.len());
        for op in &self.ops {
            match op[0] {
                0 => {
                    let i = op[1] as usize;
                    cur[i] = cur[i].saturating_add(op[2]);
                    mx = mx.max(cur[i]);
                }
                1 => {
                    let i = op[1] as usize;
                    cur[i] = cur[i].saturating_sub(op[2]);
                    mx = mx.max(cur[i]);
                }
                2 => {
                    let i = op[1] as usize;
                    cur[i] = cur[i].saturating_add(1);
                    mx = mx.max(cur[i]);
                }
                3 => {
                    let dst = op[1] as usize;
                    let src = op[2] as usize;
                    cur[dst] = 1u32.saturating_add(cur[dst].max(cur[src].saturating_add(op[4])));
                    mx = mx.max(cur[dst]);
                }
                4 => {
                    let i = op[1] as usize;
                    checks.push(1u32.saturating_add(cur[i]));
                }
                _ => (),
            }
        }
        let common = 1u32.saturating_add(mx);
        let children = checks.into_iter().map(|w| w.min(common)).collect();
        (common, children)
    }
}

// For the PP internal-borrow route the historical intake rebuilds its
// mirror program from points, NOT from the participant's intermediate rows.
// Each source coefficient is accumulated least-significant NAF digit first.
// Undo visits exactly the same states in reverse, so no second walk is needed.
fn canonical_rows(
    targets: &[Vec<BigInt>],
    band: &Band,
    initial: &[Vec<BigInt>],
    budget: &mut Budget,
) -> Outcome<BTreeSet<Envelope>> {
    let mut states: BTreeSet<_> = initial.iter().map(|row| Envelope::from_row(row)).collect();
    let mut length = targets.len();
    for (row, (reciprocal, _)) in targets.iter().zip(&band.points) {
        let dest = if *reciprocal { row.len() - 1 } else { 0 };
        let mut current = initial[dest].clone();
        for (j, c) in row.iter().enumerate() {
            if j == dest {
                continue;
            }
            let mut magnitude = c.magnitude().clone();
            let mut shift = 0;
            while !magnitude.is_zero() {
                if u64::from(shift) > forshor_schema::geometry::MAX_SHIFT_BITS {
                    return Err(Error::Refused("canonical_shift"));
                }
                if magnitude.bit(0) {
                    let negative = magnitude.bit(1);
                    if negative {
                        magnitude += 1u32;
                    } else {
                        magnitude -= 1u32;
                    }
                    current[j] = update(
                        &current[j],
                        &BigInt::one(),
                        negative ^ (c.sign() == Sign::Minus),
                        shift,
                        budget,
                    )?;
                    states.insert(Envelope::from_row(&current));
                    length += 2;
                    if length > 65536 {
                        return Err(Error::Refused("canonical_length"));
                    }
                }
                magnitude >>= 1usize;
                shift += 1;
            }
        }
        if current != *row {
            return Err(Error::Refused("canonical_row"));
        }
    }
    Ok(states)
}

fn expected(
    reciprocal: bool,
    value: &BigInt,
    k: usize,
    budget: &mut Budget,
) -> Outcome<Vec<BigInt>> {
    let mut row = Vec::with_capacity(k);
    let mut power = BigInt::one();
    for i in 0..k {
        row.push(power.clone());
        if i + 1 < k {
            let fast = power
                .to_i64()
                .zip(value.to_i64())
                .and_then(|(x, y)| multiply(x, y));
            power = budget.resolve(fast, || &power * value)?;
        }
    }
    if reciprocal {
        row.reverse();
    }
    Ok(row)
}

fn update(
    dst: &BigInt,
    src: &BigInt,
    neg: bool,
    shift: u32,
    budget: &mut Budget,
) -> Outcome<BigInt> {
    let fast = dst
        .to_i64()
        .zip(src.to_i64())
        .and_then(|(x, y)| add_scaled(x, y, neg, shift));
    budget.resolve(fast, || {
        let term = src << shift;
        if neg {
            dst - term
        } else {
            dst + term
        }
    })
}

fn apply(rows: &mut [Vec<BigInt>], op: &[u32], budget: &mut Budget) -> Outcome<()> {
    let dest = op[1] as usize;
    let before_i128 = if op[0] == 1 || op[0] == 3 {
        crate::fast_check::row_to_i128(&rows[dest])
    } else {
        None
    };
    let src_shifted_i128 = if op[0] == 3 && before_i128.is_some() {
        let shift = op[4];
        rows[op[2] as usize]
            .iter()
            .map(|v| (v << shift).to_i128())
            .collect::<Option<Vec<i128>>>()
    } else {
        None
    };
    let zero = BigInt::zero();
    for j in 0..rows.len() {
        let x = &rows[dest][j];
        rows[dest][j] = match op[0] {
            0 => update(&zero, x, false, op[2], budget)?,
            1 => {
                let bits = op[2];
                if x.trailing_zeros().is_some_and(|n| n < u64::from(bits)) {
                    return Err(Error::Refused("inexact_shift"));
                }
                let fast = x.to_i64().and_then(|n| exact_right(n, bits));
                budget.resolve(fast, || x >> bits)?
            }
            2 => update(&zero, x, true, 0, budget)?,
            3 => update(x, &rows[op[2] as usize][j], op[3] == 1, op[4], budget)?,
            _ => return Err(Error::Refused("opcode")),
        };
    }
    if op[0] == 3 {
        if let (Some(before), Some(src_shifted), Some(after)) = (
            before_i128.as_deref(),
            src_shifted_i128.as_deref(),
            crate::fast_check::row_to_i128(&rows[dest]),
        ) {
            if !crate::fast_check::verify_flat_add_step(before, src_shifted, &after, op[3] == 1) {
                return Err(Error::Disagreement);
            }
        }
    } else if op[0] == 1 && op[2] < 127 {
        if let (Some(before), Some(after)) = (
            before_i128.as_deref(),
            crate::fast_check::row_to_i128(&rows[dest]),
        ) {
            if !crate::fast_check::verify_flat_shift_r_step(before, &after, op[2]) {
                return Err(Error::Disagreement);
            }
        }
    }
    Ok(())
}

/// Build a canonical NAF `SideTable` for radix `ks` from `raw_points`.
fn build_canonical_side_table(
    ks: u8,
    raw_points: &[(bool, BigInt)],
    shave: bool,
    budget: &mut Budget,
) -> Outcome<SideTable> {
    let k = usize::from(ks);
    let mut targets = Vec::with_capacity(raw_points.len());
    let mut shave_rows = Vec::new();
    for (reciprocal, z) in raw_points {
        let row = expected(*reciprocal, z, k, budget)?;
        if shave {
            let dest = row
                .iter()
                .position(|v| v.magnitude().is_one())
                .ok_or(Error::Refused("no_unit"))?;
            shave_rows.push((dest, z.is_zero()));
        }
        targets.push(row);
    }
    let initial: Vec<Vec<BigInt>> = (0..k)
        .map(|i| (0..k).map(|j| BigInt::from(u8::from(i == j))).collect())
        .collect();
    let mut states: BTreeSet<_> = initial.iter().map(|row| Envelope::from_row(row)).collect();
    let mut ops: Vec<Vec<u32>> = Vec::new();
    let mut length = targets.len();
    for (row, (reciprocal, _)) in targets.iter().zip(raw_points) {
        let dest = if *reciprocal { row.len() - 1 } else { 0 };
        let mut current = initial[dest].clone();
        let mut undo: Vec<Vec<u32>> = Vec::new();
        for (j, c) in row.iter().enumerate() {
            if j == dest {
                continue;
            }
            let mut magnitude = c.magnitude().clone();
            let mut shift = 0u32;
            while !magnitude.is_zero() {
                if u64::from(shift) > forshor_schema::geometry::MAX_SHIFT_BITS {
                    return Err(Error::Refused("canonical_shift"));
                }
                if magnitude.bit(0) {
                    let negative = magnitude.bit(1);
                    if negative {
                        magnitude += 1u32;
                    } else {
                        magnitude -= 1u32;
                    }
                    let neg_op = negative ^ (c.sign() == Sign::Minus);
                    current[j] = update(&current[j], &BigInt::one(), neg_op, shift, budget)?;
                    states.insert(Envelope::from_row(&current));
                    ops.push(vec![3, dest as u32, j as u32, u32::from(neg_op), shift]);
                    undo.push(vec![3, dest as u32, j as u32, u32::from(!neg_op), shift]);
                    length += 2;
                    if length > 65536 {
                        return Err(Error::Refused("canonical_length"));
                    }
                }
                magnitude >>= 1usize;
                shift += 1;
            }
        }
        if current != *row {
            return Err(Error::Refused("canonical_row"));
        }
        ops.push(vec![4, dest as u32]);
        for u_op in undo.into_iter().rev() {
            ops.push(u_op);
        }
    }
    Ok(SideTable {
        k: ks,
        states: prune_envelope_states(&states),
        points: targets.iter().map(|r| Envelope::from_row(r)).collect(),
        shave_rows,
        ops,
    })
}

/// Check a witnessed inverse certificate `M * inv_t^T = scale_d * I` for the
/// band's evaluation points with the S5 kernel `forshor-kernel-toomcook-fast`.
/// Every consumer (standalone boards and compose modules) uses this one check.
pub fn check_inv_cert(cert: &InvCert, raw_points: &[(bool, BigInt)]) -> Outcome<()> {
    let dim = raw_points.len();
    let scale_d = cert.scale_d.as_i128().ok_or(Error::Refused("inv_cert"))?;
    let inv_t_flat = cert
        .inv_t_flat
        .iter()
        .map(|d| d.as_i128().ok_or(Error::Refused("inv_cert")))
        .collect::<Outcome<Vec<i128>>>()?;
    let m_flat = crate::fast_check::build_vandermonde_flat(raw_points, dim)
        .ok_or(Error::Refused("inv_cert"))?;
    if !crate::fast_check::certify_points_by_inv(&m_flat, &inv_t_flat, dim, scale_d) {
        return Err(Error::Refused("inv_cert"));
    }
    Ok(())
}

pub fn check_inv_cert_rect(
    cert: &InvCert,
    raw_points: &[(bool, BigInt)],
    kx: u8,
    ky: u8,
    kz: u8,
    triple: bool,
) -> Outcome<()> {
    let dim = raw_points.len();
    let scale_d = cert.scale_d.as_i128().ok_or(Error::Refused("inv_cert"))?;
    let inv_t_flat = cert
        .inv_t_flat
        .iter()
        .map(|d| d.as_i128().ok_or(Error::Refused("inv_cert")))
        .collect::<Outcome<Vec<i128>>>()?;
    let m_flat = crate::fast_check::build_vandermonde_flat(raw_points, dim)
        .ok_or(Error::Refused("inv_cert"))?;
    if !crate::fast_check::certify_points_by_inv_rect(
        &m_flat,
        &inv_t_flat,
        kx,
        ky,
        kz,
        triple,
        scale_d,
    ) {
        return Err(Error::Refused("inv_cert"));
    }
    Ok(())
}

pub fn validate(
    band: &Band,
    triple: bool,
    shave: bool,
    tree: bool,
    tag: String,
    budget: &mut Budget,
) -> Outcome<Table> {
    let (kx, ky, kz) = band.resolve_radices(triple).map_err(Error::Refused)?;
    let asymmetric = forshor_schema::band_is_asymmetric(triple, kx, ky, kz);
    let k_u8 = if triple { kx.max(ky).max(kz) } else { kx.max(kz) };
    let k = usize::from(k_u8);
    if !asymmetric {
        if band.points.len() != checkpoints(k_u8, triple) {
            return Err(Error::Refused("point_count"));
        }
    } else if !crate::fast_check::verify_rect_points(kx, ky, kz, triple, band.points.len()) {
        return Err(Error::Refused("point_count"));
    }
    if band.ops.len() > 65536 || (!asymmetric && band.ops.is_empty()) {
        return Err(Error::Refused("program_length"));
    }
    let mut distinct = BTreeSet::new();
    let mut targets = Vec::new();
    let mut general = false;
    let mut machine_points = Vec::new();
    let mut shave_rows = Vec::new();
    let mut raw_points = Vec::with_capacity(band.points.len());
    for (reciprocal, raw) in &band.points {
        let z = raw.point().ok_or(Error::Refused("point_size"))?;
        if let Some(v) = z.to_i64() {
            machine_points.push((*reciprocal, v));
        }
        let norm = *reciprocal && !z.magnitude().is_one();
        if !distinct.insert((norm, z.clone())) {
            return Err(Error::Refused("duplicate_point"));
        }
        general |= z.magnitude().count_ones() > 1;
        let row = expected(*reciprocal, &z, k, budget)?;
        if shave {
            let dest = row
                .iter()
                .position(|v| v.magnitude().is_one())
                .ok_or(Error::Refused("no_unit"))?;
            shave_rows.push((dest, z.is_zero()));
        }
        raw_points.push((*reciprocal, z));
        targets.push(row);
    }
    let inv_cert_verified = if let Some(cert) = &band.inv_cert {
        if asymmetric {
            check_inv_cert_rect(cert, &raw_points, kx, ky, kz, triple)?;
        } else {
            check_inv_cert(cert, &raw_points)?;
        }
        true
    } else {
        false
    };
    if asymmetric {
        let mut side_tables = BTreeMap::new();
        let radices = if triple {
            vec![kx, ky, kz]
        } else {
            vec![kx, kz]
        };
        for &ks in &radices {
            if side_tables.contains_key(&ks) {
                continue;
            }
            if ks == k_u8 && !band.ops.is_empty() {
                let initial: Vec<Vec<BigInt>> = (0..k)
                    .map(|i| (0..k).map(|j| BigInt::from(u8::from(i == j))).collect())
                    .collect();
                let mut rows = initial.clone();
                let mut states: BTreeSet<_> = rows.iter().map(|r| Envelope::from_row(r)).collect();
                let mut next = 0;
                for op in &band.ops {
                    if !valid_op(op, k_u8) {
                        return Err(Error::Refused("operation"));
                    }
                    let dest = op[1] as usize;
                    if op[0] == 4 {
                        if targets.get(next) != Some(&rows[dest]) {
                            return Err(Error::Refused("point_order"));
                        }
                        next += 1;
                    } else {
                        apply(&mut rows, op, budget)?;
                        states.insert(Envelope::from_row(&rows[dest]));
                    }
                }
                if next != targets.len() {
                    return Err(Error::Refused("missing_checkpoint"));
                }
                if rows != initial {
                    return Err(Error::Refused("restoration"));
                }
                let flat_final =
                    crate::fast_check::matrix_to_flat_i128(&rows).ok_or(Error::Disagreement)?;
                if !crate::fast_check::verify_flat_identity(&flat_final, k) {
                    return Err(Error::Disagreement);
                }
                side_tables.insert(
                    ks,
                    SideTable {
                        k: ks,
                        states: prune_envelope_states(&states),
                        points: targets.iter().map(|r| Envelope::from_row(r)).collect(),
                        shave_rows: shave_rows.clone(),
                        ops: band.ops.clone(),
                    },
                );
            } else {
                let st = build_canonical_side_table(ks, &raw_points, shave, budget)?;
                side_tables.insert(ks, st);
            }
        }
        let max_st = side_tables.get(&k_u8).ok_or(Error::Disagreement)?.clone();
        return Ok(Table {
            k: k_u8,
            kx,
            ky,
            kz,
            asymmetric: true,
            tag,
            general,
            certified: machine_points.len() == targets.len(),
            inv_cert_verified,
            states: max_st.states,
            canonical: Vec::new(),
            points: max_st.points,
            shave_rows: max_st.shave_rows,
            raw_points,
            ops: max_st.ops,
            side_tables,
        });
    }
    let initial: Vec<Vec<BigInt>> = (0..k)
        .map(|i| (0..k).map(|j| BigInt::from(u8::from(i == j))).collect())
        .collect();
    let mut rows = initial.clone();
    let mut states: BTreeSet<_> = rows.iter().map(|r| Envelope::from_row(r)).collect();
    let mut next = 0;
    for op in &band.ops {
        if !valid_op(op, k_u8) {
            return Err(Error::Refused("operation"));
        }
        let dest = op[1] as usize;
        if op[0] == 4 {
            if targets.get(next) != Some(&rows[dest]) {
                return Err(Error::Refused("point_order"));
            }
            next += 1;
        } else {
            apply(&mut rows, op, budget)?;
            states.insert(Envelope::from_row(&rows[dest]));
        }
    }
    if next != targets.len() {
        return Err(Error::Refused("missing_checkpoint"));
    }
    if rows != initial {
        return Err(Error::Refused("restoration"));
    }
    let flat_final = crate::fast_check::matrix_to_flat_i128(&rows).ok_or(Error::Disagreement)?;
    if !crate::fast_check::verify_flat_identity(&flat_final, k) {
        return Err(Error::Disagreement);
    }
    // Mandatory independent replay for the formal label. This uses the original
    // operations, not the BigInt interpreter's claimed rows or summary counts.
    let certified = machine_points.len() == targets.len()
        && column_check::certify(k_u8, triple, &machine_points, &band.ops);
    if !certified && budget.wide == 0 {
        return Err(Error::Disagreement);
    }
    let canonical = if shave && !triple && !tree {
        prune_envelope_states(&canonical_rows(&targets, band, &initial, budget)?)
    } else {
        Vec::new()
    };
    let pruned_states = prune_envelope_states(&states);
    let points = targets.iter().map(|r| Envelope::from_row(r)).collect();
    Ok(Table {
        k: k_u8,
        kx,
        ky,
        kz,
        asymmetric: false,
        tag,
        general,
        certified,
        inv_cert_verified,
        states: pruned_states,
        canonical,
        points,
        shave_rows,
        raw_points,
        ops: band.ops.clone(),
        side_tables: BTreeMap::new(),
    })
}
