//! Ancilla-free node options (`tap_merge`, `cnot_taps`, `external_borrow`, `kick_form`)
//! implementing node-level tap merging, CNOT controlled taps, external dirty borrow,
//! and AF-B2u / AF-B2r / AF-B3 CNOT kick forms for `native_borrow`.
use borrow_primitive::{split, term, term_adders};
use forshor_schema::PricedAdder;
use forshor_product::{AfNodeCfg as NodeCfg, KickForm};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

#[derive(Clone)]
pub struct OptPoint {
    pub reciprocal: bool,
    pub magnitude: BigUint,
}

#[derive(Clone)]
pub struct OptBand {
    pub threshold: u64,
    pub k: u32,
    pub points: Vec<OptPoint>,
}

impl OptBand {
    pub fn parse(band: &Value) -> Result<Self> {
        Self::parse_mode(band, false)
    }

    pub fn parse_mode(band: &Value, triple: bool) -> Result<Self> {
        let threshold = &band["threshold"];
        if !threshold.is_number() || !threshold.to_string().bytes().all(|b| b.is_ascii_digit()) {
            return Err("natural threshold required".into());
        }
        let threshold = threshold.as_u64().unwrap_or(u64::MAX);
        let k = band["k"]
            .as_u64()
            .filter(|k| (2..=64).contains(k))
            .ok_or("bad k")? as u32;
        let raw = band["points"].as_array().ok_or("points required")?;
        let expected_pts = if triple { 3 * k - 2 } else { 2 * k - 1 } as usize;
        if raw.len() != expected_pts {
            return Err("wrong point arity".into());
        }
        let mut points = Vec::with_capacity(raw.len());
        for point in raw {
            let reciprocal = point[0].as_bool().ok_or("point kind required")?;
            let number = point[1]
                .as_number()
                .ok_or("point integer required")?
                .to_string();
            if number.len() > 310 {
                return Err("oversized point".into());
            }
            let magnitude = number
                .parse::<BigInt>()
                .map_err(|_| "invalid point")?
                .into_parts()
                .1;
            if magnitude.bits() > 1024 {
                return Err("oversized point".into());
            }
            points.push(OptPoint {
                reciprocal,
                magnitude,
            });
        }
        Ok(Self {
            threshold,
            k,
            points,
        })
    }

    pub fn af_pp_2048() -> Vec<Self> {
        let mk = |threshold: u64, k: u32, pts: &[(bool, u32)]| Self {
            threshold,
            k,
            points: pts
                .iter()
                .map(|&(reciprocal, m)| OptPoint {
                    reciprocal,
                    magnitude: BigUint::from(m),
                })
                .collect(),
        };
        vec![
            mk(1025, 4, &[(false, 0), (true, 0), (false, 1), (false, 1), (false, 2), (true, 2), (true, 2)]),
            mk(74, 3, &[(false, 0), (true, 0), (false, 1), (false, 1), (true, 2)]),
            mk(44, 2, &[(false, 0), (true, 0), (false, 1)]),
        ]
    }
}

#[derive(Clone, Default)]
pub struct OptCounts {
    pub tof: u64,
    /// Gidney adder ANDs (Toffoli-class, 4 T each).
    pub ands: u64,
    /// Clean qubits the widest Gidney adder holds while it runs (a maximum).
    pub adder_need: u32,
    pub cnot: u64,
    pub cp: u64,
    pub ccp: u64,
    pub lin: u64,
    pub leaves: u64,
    pub kick_sites: u64,
    pub kick_ands: u64,
    pub kick_regs: BTreeMap<(u32, bool), u64>,
    /// Single-qubit rotations of signed-product leaf shells, and their
    /// controlled form (two rotations each).
    pub rz: u64,
    pub crz: u64,
    /// Clean qubits the widest signed-product leaf shell holds (a maximum).
    pub leaf_need: u32,
    /// Grid leaves this walk runs, by `(wx, wz, controlled)`: the census the
    /// signed-product shells are charged on (evidence, never a second price).
    pub leaf_census: BTreeMap<(u32, u32, bool), u64>,
}

impl OptCounts {
    pub fn include(&mut self, other: &Self, copies: u32) -> Result<()> {
        let add = |a: u64, b: u64| -> Result<u64> {
            b.checked_mul(u64::from(copies))
                .and_then(|v| a.checked_add(v))
                .ok_or_else(|| "shave census overflow".into())
        };
        self.tof = add(self.tof, other.tof)?;
        self.ands = add(self.ands, other.ands)?;
        if copies != 0 {
            self.adder_need = self.adder_need.max(other.adder_need);
        }
        self.cnot = add(self.cnot, other.cnot)?;
        self.cp = add(self.cp, other.cp)?;
        self.ccp = add(self.ccp, other.ccp)?;
        self.lin = add(self.lin, other.lin)?;
        self.leaves = add(self.leaves, other.leaves)?;
        self.kick_sites = add(self.kick_sites, other.kick_sites)?;
        self.kick_ands = add(self.kick_ands, other.kick_ands)?;
        self.rz = add(self.rz, other.rz)?;
        self.crz = add(self.crz, other.crz)?;
        if copies != 0 {
            self.leaf_need = self.leaf_need.max(other.leaf_need);
        }
        for (&k, &v) in &other.kick_regs {
            let entry = self.kick_regs.entry(k).or_insert(0);
            *entry = add(*entry, v)?;
        }
        for (&k, &v) in &other.leaf_census {
            let entry = self.leaf_census.entry(k).or_insert(0);
            *entry = add(*entry, v)?;
        }
        Ok(())
    }

    pub fn charge(&self) -> Result<(u64, u64)> {
        let base = 4 * (u128::from(self.tof) + u128::from(self.ands) + 2 * u128::from(self.ccp));
        let rotations = 3 * u128::from(self.cp)
            + 5 * u128::from(self.ccp)
            + u128::from(self.rz)
            + 2 * u128::from(self.crz);
        Ok((
            base.try_into().map_err(|_| "shave base overflow")?,
            rotations
                .try_into()
                .map_err(|_| "shave rotations overflow")?,
        ))
    }

    pub fn kick_charge_b2u(&self, b: u64) -> Result<u64> {
        if b < 3 {
            return Err("invalid B2 width".into());
        }
        let base = 4u128 * (u128::from(self.tof) + u128::from(self.ands) + 2 * u128::from(self.kick_ands));
        let (kicks, _) = b2u_kick::b2u_kick(self.kick_sites, b as u32, true);
        (base + kicks)
            .try_into()
            .map_err(|_| "kick B2u charge overflow".into())
    }

    /// Adaptive-B3 charge: the walk's Toffoli-class base plus the kick sites'
    /// expected T (the standalone atlas's per-site figure), rounded up once over the part.
    pub fn kick_charge_b3(&self) -> Result<u64> {
        self.kick_charge_b3_with(&b3_atlas::ATLASES[0])
    }

    /// Adaptive-B3 charge with an explicit atlas descriptor.
    pub fn kick_charge_b3_with(&self, atlas: &b3_atlas::Atlas) -> Result<u64> {
        let base = 4u128 * (u128::from(self.tof) + u128::from(self.ands) + 2 * u128::from(self.kick_ands));
        let kicks = b3_atlas::phase_t(self.kick_sites, atlas);
        (base + kicks)
            .try_into()
            .map_err(|_| "kick B3 charge overflow".into())
    }

    /// Adaptive-B3 arithmetic base without the kick sites' phase T.
    pub fn kick_arith_base_t(&self) -> Result<u64> {
        let base = 4u128 * (u128::from(self.tof) + u128::from(self.ands) + 2 * u128::from(self.kick_ands));
        base.try_into().map_err(|_| "kick B3 charge overflow".into())
    }

    /// Exact AF-B2r deterministic T charge using per-register `G_of(m, signed, g)`.
    pub fn kick_charge_b2r(&self, w: u64, g: u64) -> Result<u64> {
        let base = 4u128 * (u128::from(self.tof) + u128::from(self.ands) + 2 * u128::from(self.kick_ands));
        let site_total = u128::from(self.kick_sites) * u128::from(site_t(w));
        let mut reg_total = 0u128;
        for (&(m, signed), &cnt) in &self.kick_regs {
            reg_total = reg_total
                .checked_add(u128::from(cnt) * u128::from(reg_t(m, signed, w, g)))
                .ok_or("kick B2r charge overflow")?;
        }
        base.checked_add(site_total)
            .and_then(|v| v.checked_add(reg_total))
            .and_then(|v| u64::try_from(v).ok())
            .ok_or_else(|| "kick B2r charge overflow".into())
    }
}

pub fn site_t(w: u64) -> u64 {
    b2u_kick::b2r_site_t(w as u32)
}

pub fn g_of(m: u32, signed: bool, g: u64) -> u64 {
    u64::from(m)
        .saturating_sub(if signed { 2 } else { 1 })
        .saturating_sub(g)
}

pub fn reg_t(m: u32, signed: bool, w: u64, g: u64) -> u64 {
    4 * tariffs::cma_rows(w, g_of(m, signed, g))
}

pub fn mstar_for(w: u64, g: u64) -> u32 {
    for m in 1..4096u32 {
        let st = u64::from(m) * site_t(w);
        if reg_t(m, false, w, g) < st && reg_t(m, true, w, g) < st {
            return m;
        }
    }
    u32::MAX
}

pub fn rounding_b2r_fits(
    counts: &OptCounts,
    w: u64,
    g: u64,
    claim_num: &BigUint,
    claim_den: &BigUint,
) -> bool {
    let mut twice_units = BigUint::from(counts.kick_sites);
    for (&(m, signed), &cnt) in &counts.kick_regs {
        if cnt == 0 {
            continue;
        }
        let g_big = g_of(m, signed, g);
        let e_plus_1 = (i64::from(m) - if signed { 2 } else { 1 } - g_big as i64 + 1) as usize;
        let term = (BigUint::one() << e_plus_1) + BigUint::from(2 * ((g_big + 1) / 2));
        twice_units += BigUint::from(cnt) * term;
    }
    let pi_num = BigUint::from(314159265358979323846264338328u128);
    let ten29 = BigUint::from(10u32).pow(29);
    let lhs = &pi_num * &twice_units * claim_den;
    let rhs = (&ten29 * claim_num) << (w as usize);
    lhs <= rhs
}

/// Exact AF-B2r gradient width selector (`choose_b2r`).
pub fn choose_b2r<T>(
    declared: u32,
    claim_num: BigUint,
    claim_den: BigUint,
    mut eval: impl FnMut(u32) -> Result<(OptCounts, T)>,
) -> Result<(u64, u64, u32, OptCounts, T)> {
    let mut cache: BTreeMap<u32, (OptCounts, T)> = BTreeMap::new();
    let mut best: Option<(u64, u64, u64, u32)> = None;
    for g in 0..=4u64 {
        for w in 4..=256u64 {
            let ms = if declared > 0 {
                declared
            } else {
                mstar_for(w, g)
            };
            if !cache.contains_key(&ms) {
                let res = eval(ms)?;
                cache.insert(ms, res);
            }
            let (ref counts, _) = cache[&ms];
            if rounding_b2r_fits(counts, w, g, &claim_num, &claim_den) {
                let obj = counts.kick_charge_b2r(w, g)?;
                if best.as_ref().is_none_or(|(old, ..)| obj < *old) {
                    best = Some((obj, w, g, ms));
                }
                break;
            }
        }
    }
    let (_, w, g, ms) = best.ok_or_else(|| "B2r rounding exceeds allowance".to_string())?;
    let (counts, extra) = cache.remove(&ms).ok_or("missing cached B2r census")?;
    Ok((w, g, ms, counts, extra))
}

/// The narrowest B2 gradient whose rounding over `sites` kicks fits the
/// rounding share `num/den`: pi_up * sites / 2^b <= num/den.
pub fn kick_b2_width_share(sites: u64, num: &BigUint, den: &BigUint) -> Result<u64> {
    if num.is_zero() {
        return Err("B2 rounding exceeds allowance".into());
    }
    let pi_num = BigUint::from(314159265358979323846264338328u128);
    let rhs = BigUint::from(10u32).pow(29) * num;
    let lhs = &pi_num * den * BigUint::from(sites.max(1));
    (4..=4096u64)
        .find(|&b| lhs <= (&rhs << (b as usize)))
        .ok_or_else(|| "B2 rounding exceeds allowance".into())
}

/// The narrowest B2 gradient whose rounding over `sites` kicks fits delta/4:
/// pi_up * sites / 2^b <= delta/4 (1/400 at the default delta = 1e-2).
pub fn kick_b2_width(sites: u64, delta: Option<(u128, u128)>) -> Result<u64> {
    let (dn, dd) = delta.unwrap_or((1, 100));
    kick_b2_width_share(
        sites,
        &BigUint::from(dn),
        &(BigUint::from(dd) * 4u32),
    )
}

#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
enum StaticBit {
    Wire(usize, u32),
    ExternalDirty,
}

struct SideEval {
    md: u32,
    nblocks: u32,
    adders: u32,
    tof: u64,
    ands: u64,
    peak: u32,
    cnot: u64,
    stat: BTreeSet<StaticBit>,
}

fn row_mags(pt: &OptPoint, k: usize) -> Vec<BigUint> {
    let mut row = Vec::with_capacity(k);
    let mut pow = BigUint::one();
    for i in 0..k {
        row.push(pow.clone());
        if i + 1 < k {
            pow *= &pt.magnitude;
        }
    }
    if pt.reciprocal {
        row.reverse();
    }
    row
}

fn naf_shifts(v: &BigUint) -> Vec<u32> {
    let mut out = Vec::new();
    let mut m = v.clone();
    let mut h = 0u32;
    while !m.is_zero() {
        if m.bit(0) {
            out.push(h);
            if m.bit(1) {
                m += 1u32;
            } else {
                m -= 1u32;
            }
        }
        m >>= 1usize;
        h += 1;
    }
    out
}

fn plan_row(row: &[BigUint], fl: &[bool]) -> (usize, Vec<(usize, u32)>) {
    let mut uns = None;
    let mut any = None;
    for (j, v) in row.iter().enumerate() {
        if v.is_one() {
            if any.is_none() {
                any = Some(j);
            }
            if !fl[j] && uns.is_none() {
                uns = Some(j);
            }
        }
    }
    let d = uns.or(any).unwrap_or(0);
    let mut terms = Vec::new();
    for (j, v) in row.iter().enumerate() {
        if j == d || v.is_zero() {
            continue;
        }
        for h in naf_shifts(v) {
            terms.push((j, h));
        }
    }
    (d, terms)
}

fn eval_side(wl: &[u32], fl: &[bool], d: usize, terms: &[(usize, u32)], external_borrow: bool, adder: PricedAdder) -> SideEval {
    let wd = wl[d];
    let md = if external_borrow { wd } else { wd.saturating_sub(1) };
    let mut stat = BTreeSet::new();
    if external_borrow {
        stat.insert(StaticBit::ExternalDirty);
        if fl[d] && wd > 0 {
            stat.insert(StaticBit::Wire(d, wd - 1));
        }
    } else if wd > 0 {
        stat.insert(StaticBit::Wire(d, wd - 1));
    }
    let mut nadd = 0u32;
    let mut tof = 0u64;
    let mut ands = 0u64;
    let mut peak = 0u32;
    let mut cnot = 0u64;
    for &(j, h) in terms {
        let (active, suffix, _, t_cnot) = term(wl[j], fl[j], md, h);
        let (t_tof, t_ands, t_peak) = term_adders(active, adder.is_gidney());
        // Suffix covers the high `suffix` bits (or the top sign bit when active == wl[j] && fl[j]).
        if active < wl[j] {
            for bit in active..wl[j] {
                stat.insert(StaticBit::Wire(j, bit));
            }
        } else if suffix > 0 && wl[j] > 0 {
            stat.insert(StaticBit::Wire(j, wl[j] - 1));
        }
        if active > 0 {
            nadd += 1;
            tof += t_tof;
            ands += t_ands;
            peak = peak.max(t_peak);
            cnot += t_cnot;
        }
    }
    let stat_len = stat.len() as u32;
    SideEval {
        md,
        nblocks: stat_len + nadd,
        adders: nadd,
        tof,
        ands,
        peak,
        cnot,
        stat,
    }
}

fn add_taps(c: &mut OptCounts, nblocks: u32, partners: u32, ctrl: bool, cnot_taps: bool) -> Result<()> {
    if nblocks == 0 || partners == 0 {
        return Ok(());
    }
    let nb = u64::from(nblocks);
    let p = u64::from(partners);
    let (cp_add, ccp_add, cnot_add) = if !ctrl {
        (nb * p, 0, 0)
    } else if !cnot_taps {
        (0, nb * p, 0)
    } else {
        (2 * nb * p + p, 0, 2 * nb)
    };
    c.include(
        &OptCounts {
            cp: cp_add,
            ccp: ccp_add,
            cnot: cnot_add,
            lin: nb + p,
            ..OptCounts::default()
        },
        1,
    )
}

fn mstar_of(kick: KickForm) -> u32 {
    match kick {
        KickForm::None | KickForm::B2u | KickForm::B3 => u32::MAX,
        KickForm::B2r(0) => 14,
        KickForm::B2r(m) => m,
    }
}

fn kick_reg(c: &mut OptCounts, m: u32, s: bool, mstar: u32, mult: u64) -> Result<()> {
    if m == 0 || mult == 0 {
        return Ok(());
    }
    if m >= mstar {
        let entry = c.kick_regs.entry((m, s)).or_insert(0);
        *entry = entry.checked_add(mult).ok_or("kick reg overflow")?;
    } else {
        c.kick_sites = c
            .kick_sites
            .checked_add(u64::from(m).checked_mul(mult).ok_or("kick site overflow")?)
            .ok_or("kick site overflow")?;
    }
    Ok(())
}

fn kick_inst(
    c: &mut OptCounts,
    blocks: &[(u64, Vec<(u32, bool)>)],
    union: &[(u32, bool)],
    ctrl: bool,
    mstar: u32,
) -> Result<()> {
    let mut any = false;
    for (n, regs) in blocks {
        if *n == 0 {
            continue;
        }
        let active: Vec<(u32, bool)> = regs.iter().copied().filter(|&(m, _)| m > 0).collect();
        if active.is_empty() {
            continue;
        }
        any = true;
        c.kick_sites = c.kick_sites.checked_add(*n).ok_or("kick site overflow")?;
        for &(m, s) in &active {
            let dc = 2u64
                .checked_mul(u64::from(m))
                .and_then(|v| v.checked_mul(*n))
                .ok_or("kick cnot overflow")?;
            c.cnot = c.cnot.checked_add(dc).ok_or("kick cnot overflow")?;
            kick_reg(c, m, s, mstar, *n)?;
        }
        if ctrl {
            c.kick_ands = c.kick_ands.checked_add(*n).ok_or("kick and overflow")?;
        }
    }
    if !any {
        return Ok(());
    }
    for &(m, s) in union {
        if m > 0 {
            kick_reg(c, m, s, mstar, 1)?;
        }
    }
    Ok(())
}

pub struct CfgWalk {
    bands: Vec<OptBand>,
    cfg: NodeCfg,
    signed_leaf: bool,
    pp_cache: BTreeMap<(u32, u32, bool, bool, bool), OptCounts>,
    child_cache: BTreeMap<(u32, u32, bool, bool, bool, Option<u32>), OptCounts>,
    qft_cache: BTreeMap<u32, OptCounts>,
}

impl CfgWalk {
    pub fn new(bands: Vec<OptBand>, cfg: NodeCfg) -> Self {
        Self {
            bands,
            cfg,
            signed_leaf: false,
            pp_cache: BTreeMap::new(),
            child_cache: BTreeMap::new(),
            qft_cache: BTreeMap::new(),
        }
    }

    /// Replace every grid leaf's phase taps by the `signed_product` shell, as
    /// `native_j5param::walk::Walk::with_signed_leaf` does for composed designs,
    /// by the one shell law (`tariffs::signed_shell`): its rotations take their
    /// controlled form when the leaf is controlled (the product is computed
    /// uncontrolled and only the final Rz layer is controlled). Under a kick
    /// form each shell rotation is one kick site.
    pub fn with_signed_leaf(mut self, signed: bool) -> Self {
        self.signed_leaf = signed;
        self
    }

    fn leaf(&self, wx: u32, wz: u32, sz: bool, ctrl: bool) -> Result<OptCounts> {
        let mut c = OptCounts::default();
        if wx == 0 || wz == 0 {
            return Ok(c);
        }
        c.leaf_census.insert((wx, wz, ctrl), 1);
        if self.signed_leaf {
            let (x, z) = (u64::from(wx), u64::from(wz));
            let rotations = x + z;
            let (base_t, anc_q, _) = hrs_signed_leaf::hrs_signed_leaf_rect(wx, wz);
            c.tof = base_t / 4;
            c.leaf_need = u32::try_from(anc_q).map_err(|_| "signed leaf need")?;
            if self.cfg.kick_form != KickForm::None {
                c.kick_sites = rotations;
                if ctrl {
                    c.kick_ands = rotations;
                }
            } else if ctrl {
                c.crz = rotations;
            } else {
                c.rz = rotations;
            }
            c.leaves = 1;
            return Ok(c);
        }
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            kick_inst(&mut c, &[(u64::from(wx), vec![(wz, sz)])], &[(wz, sz)], ctrl, mstar)?;
        } else {
            add_taps(&mut c, wx, wz, ctrl, self.cfg.cnot_taps)?;
            if ctrl {
                c.lin = c.lin.checked_add(1).ok_or("shave LIN overflow")?;
            }
        }
        c.leaves = 1;
        Ok(c)
    }

    pub fn call_child(
        &mut self,
        wx: u32,
        wz: u32,
        sx: bool,
        sz: bool,
        ctrl: bool,
        bound: Option<u32>,
    ) -> Result<OptCounts> {
        if wx == 0 || wz == 0 {
            return Ok(OptCounts::default());
        }
        let key = (wx, wz, sx, sz, ctrl, bound);
        if let Some(hit) = self.child_cache.get(&key) {
            return Ok(hit.clone());
        }
        let mut c = OptCounts::default();
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            if !sx && !sz {
                let mut blocks = Vec::new();
                let mut union = Vec::new();
                if wz > 1 {
                    blocks.push((1, vec![(wz - 1, false)]));
                    union.push((wz - 1, false));
                }
                if wx > 1 {
                    blocks.push((1, vec![(wx - 1, false)]));
                    union.push((wx - 1, false));
                }
                kick_inst(&mut c, &blocks, &union, ctrl, mstar)?;
            } else if !sx {
                kick_inst(&mut c, &[(1, vec![(wz, true)])], &[(wz, true)], ctrl, mstar)?;
            } else if !sz {
                kick_inst(&mut c, &[(1, vec![(wx, true)])], &[(wx, true)], ctrl, mstar)?;
            }
        } else if !sx && !sz {
            if !ctrl || !self.cfg.cnot_taps {
                add_taps(&mut c, 1, wz.saturating_sub(1), ctrl, self.cfg.cnot_taps)?;
                add_taps(&mut c, 1, wx.saturating_sub(1), ctrl, self.cfg.cnot_taps)?;
            } else {
                let nb = u64::from(wz > 1) + u64::from(wx > 1);
                let pw = u64::from(wz.saturating_sub(1)) + u64::from(wx.saturating_sub(1));
                c.cp = c.cp.checked_add(3 * pw).ok_or("shave CP overflow")?;
                c.cnot = c.cnot.checked_add(2 * nb).ok_or("shave CNOT overflow")?;
            }
        } else if !sx {
            add_taps(&mut c, 1, wz, ctrl, self.cfg.cnot_taps)?;
        } else if !sz {
            add_taps(&mut c, 1, wx, ctrl, self.cfg.cnot_taps)?;
        }
        let body = if bound.is_some_and(|b| wx.max(wz) >= b) {
            self.leaf(wx, wz, true, ctrl)?
        } else {
            self.product(wx, wz, true, true, ctrl)?
        };
        c.include(&body, 1)?;
        self.child_cache.insert(key, c.clone());
        Ok(c)
    }

    pub fn product(&mut self, wx: u32, wz: u32, sx: bool, sz: bool, ctrl: bool) -> Result<OptCounts> {
        if wx == 0 || wz == 0 {
            return Ok(OptCounts::default());
        }
        let key = (wx, wz, sx, sz, ctrl);
        if let Some(hit) = self.pp_cache.get(&key) {
            return Ok(hit.clone());
        }
        let band_idx = self
            .bands
            .iter()
            .position(|b| b.threshold <= u64::from(wx.max(wz)));
        let Some(bi) = band_idx.filter(|&i| self.bands[i].k <= wx.min(wz)) else {
            let res = self.leaf(wx, wz, sz, ctrl)?;
            self.pp_cache.insert(key, res.clone());
            return Ok(res);
        };
        let k = self.bands[bi].k;
        let ku = k as usize;
        let (low, _) = split(wx.min(wz), k);
        let mut xl = vec![low; ku];
        xl[ku - 1] = wx - (k - 1) * low;
        let mut fx = vec![false; ku];
        fx[ku - 1] = sx;
        let mut zl = vec![low; ku];
        zl[ku - 1] = wz - (k - 1) * low;
        let mut fz = vec![false; ku];
        fz[ku - 1] = sz;

        let mut c = OptCounts::default();
        let merge = self.cfg.tap_merge && self.cfg.kick_form == KickForm::None;
        let pts = self.bands[bi].points.clone();
        if merge {
            let mut blocks: BTreeMap<StaticBit, BTreeSet<(usize, u32)>> = BTreeMap::new();
            let mut zall: BTreeSet<(usize, u32)> = BTreeSet::new();
            for pt in &pts {
                let r = row_mags(pt, ku);
                let supp: Vec<usize> = r
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| !v.is_zero())
                    .map(|(j, _)| j)
                    .collect();
                if supp.len() < 2 {
                    continue;
                }
                let (d, terms) = plan_row(&r, &fx);
                let sx_ev = eval_side(&xl, &fx, d, &terms, self.cfg.external_borrow, self.cfg.adder);
                let mut partners = BTreeSet::new();
                for &j in &supp {
                    for q in 0..zl[j] {
                        partners.insert((j, q));
                        zall.insert((j, q));
                    }
                }
                for bit in sx_ev.stat {
                    blocks.entry(bit).or_default().extend(partners.iter().copied());
                }
            }
            let ntaps: u64 = blocks.values().map(|s| s.len() as u64).sum();
            let nb = blocks.len() as u64;
            let nz = zall.len() as u64;
            if !ctrl {
                c.cp = c.cp.checked_add(ntaps).ok_or("shave CP overflow")?;
            } else if !self.cfg.cnot_taps {
                c.ccp = c.ccp.checked_add(ntaps).ok_or("shave CCP overflow")?;
            } else {
                c.cp = c
                    .cp
                    .checked_add(2 * ntaps + nz)
                    .ok_or("shave CP overflow")?;
                c.cnot = c.cnot.checked_add(2 * nb).ok_or("shave CNOT overflow")?;
            }
            if nb > 0 && nz > 0 {
                c.lin = c.lin.checked_add(nb + nz).ok_or("shave LIN overflow")?;
            }
        }

        let bound = Some(wx.max(wz));
        for pt in &pts {
            let r = row_mags(pt, ku);
            let supp: Vec<usize> = r
                .iter()
                .enumerate()
                .filter(|(_, v)| !v.is_zero())
                .map(|(j, _)| j)
                .collect();
            if supp.len() == 1 {
                let j = supp[0];
                let sub = self.call_child(xl[j], zl[j], fx[j], fz[j], ctrl, bound)?;
                c.include(&sub, 1)?;
                continue;
            }
            let (dx, tx) = plan_row(&r, &fx);
            let sx_ev = eval_side(&xl, &fx, dx, &tx, self.cfg.external_borrow, self.cfg.adder);
            let z_width: u32 = supp.iter().map(|&j| zl[j]).sum();
            c.tof = c.tof.checked_add(sx_ev.tof).ok_or("shave TOF overflow")?;
            c.ands = c.ands.checked_add(sx_ev.ands).ok_or("shave AND overflow")?;
            c.adder_need = c.adder_need.max(sx_ev.peak);
            c.cnot = c.cnot.checked_add(sx_ev.cnot).ok_or("shave CNOT overflow")?;
            if self.cfg.kick_form != KickForm::None {
                let mstar = mstar_of(self.cfg.kick_form);
                let zregs: Vec<(u32, bool)> = supp.iter().map(|&j| (zl[j], fz[j])).collect();
                kick_inst(
                    &mut c,
                    &[(u64::from(sx_ev.nblocks), zregs.clone())],
                    &zregs,
                    ctrl,
                    mstar,
                )?;
            } else if !merge {
                add_taps(&mut c, sx_ev.nblocks, z_width, ctrl, self.cfg.cnot_taps)?;
            } else {
                let nadd = u64::from(sx_ev.adders);
                let p = u64::from(z_width);
                if !ctrl {
                    c.cp = c.cp.checked_add(nadd * p).ok_or("shave CP overflow")?;
                } else if !self.cfg.cnot_taps {
                    c.ccp = c.ccp.checked_add(nadd * p).ok_or("shave CCP overflow")?;
                } else {
                    c.cp = c.cp.checked_add(2 * nadd * p).ok_or("shave CP overflow")?;
                    if p > 0 {
                        c.cnot = c.cnot.checked_add(2 * nadd).ok_or("shave CNOT overflow")?;
                    }
                }
                if nadd > 0 && p > 0 {
                    c.lin = c.lin.checked_add(nadd).ok_or("shave LIN overflow")?;
                }
            }
            let (dz, tz) = plan_row(&r, &fz);
            let sz_ev = eval_side(&zl, &fz, dz, &tz, self.cfg.external_borrow, self.cfg.adder);
            c.tof = c.tof.checked_add(sz_ev.tof).ok_or("shave TOF overflow")?;
            c.ands = c.ands.checked_add(sz_ev.ands).ok_or("shave AND overflow")?;
            c.adder_need = c.adder_need.max(sz_ev.peak);
            c.cnot = c.cnot.checked_add(sz_ev.cnot).ok_or("shave CNOT overflow")?;
            if self.cfg.kick_form != KickForm::None {
                let mstar = mstar_of(self.cfg.kick_form);
                kick_inst(
                    &mut c,
                    &[(u64::from(sz_ev.nblocks), vec![(sx_ev.md, false)])],
                    &[(sx_ev.md, false)],
                    ctrl,
                    mstar,
                )?;
            } else {
                add_taps(&mut c, sz_ev.nblocks, sx_ev.md, ctrl, self.cfg.cnot_taps)?;
            }
            let sub = self.call_child(sx_ev.md, sz_ev.md, false, false, ctrl, bound)?;
            c.include(&sub, 1)?;
        }
        self.pp_cache.insert(key, c.clone());
        Ok(c)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn eval_pp_rows(
        &mut self,
        r: &[BigUint],
        xl: &[u32],
        fx: &[bool],
        zl: &[u32],
        fz: &[bool],
        ctrl: bool,
        merge: bool,
        bound: Option<u32>,
    ) -> Result<OptCounts> {
        let supp: Vec<usize> = r
            .iter()
            .enumerate()
            .filter(|(_, v)| !v.is_zero())
            .map(|(j, _)| j)
            .collect();
        if supp.len() == 1 {
            let j = supp[0];
            return self.call_child(xl[j], zl[j], fx[j], fz[j], ctrl, bound);
        }
        let mut c = OptCounts::default();
        let (dx, tx) = plan_row(r, fx);
        let sx_ev = eval_side(xl, fx, dx, &tx, self.cfg.external_borrow, self.cfg.gidney);
        let z_width: u32 = supp.iter().map(|&j| zl[j]).sum();
        c.tof = c.tof.checked_add(sx_ev.tof).ok_or("shave TOF overflow")?;
        c.ands = c.ands.checked_add(sx_ev.ands).ok_or("shave AND overflow")?;
        c.adder_need = c.adder_need.max(sx_ev.peak);
        c.cnot = c.cnot.checked_add(sx_ev.cnot).ok_or("shave CNOT overflow")?;
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            let zregs: Vec<(u32, bool)> = supp.iter().map(|&j| (zl[j], fz[j])).collect();
            kick_inst(&mut c, &[(u64::from(sx_ev.nblocks), zregs.clone())], &zregs, ctrl, mstar)?;
        } else if !merge {
            add_taps(&mut c, sx_ev.nblocks, z_width, ctrl, self.cfg.cnot_taps)?;
        } else {
            let nadd = u64::from(sx_ev.adders);
            let p = u64::from(z_width);
            if !ctrl {
                c.cp = c.cp.checked_add(nadd * p).ok_or("shave CP overflow")?;
            } else if !self.cfg.cnot_taps {
                c.ccp = c.ccp.checked_add(nadd * p).ok_or("shave CCP overflow")?;
            } else {
                c.cp = c.cp.checked_add(2 * nadd * p).ok_or("shave CP overflow")?;
                if p > 0 {
                    c.cnot = c.cnot.checked_add(2 * nadd).ok_or("shave CNOT overflow")?;
                }
            }
            if nadd > 0 && p > 0 {
                c.lin = c.lin.checked_add(nadd).ok_or("shave LIN overflow")?;
            }
        }
        let (dz, tz) = plan_row(r, fz);
        let sz_ev = eval_side(zl, fz, dz, &tz, self.cfg.external_borrow, self.cfg.gidney);
        c.tof = c.tof.checked_add(sz_ev.tof).ok_or("shave TOF overflow")?;
        c.ands = c.ands.checked_add(sz_ev.ands).ok_or("shave AND overflow")?;
        c.adder_need = c.adder_need.max(sz_ev.peak);
        c.cnot = c.cnot.checked_add(sz_ev.cnot).ok_or("shave CNOT overflow")?;
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            kick_inst(
                &mut c,
                &[(u64::from(sz_ev.nblocks), vec![(sx_ev.md, false)])],
                &[(sx_ev.md, false)],
                ctrl,
                mstar,
            )?;
        } else {
            add_taps(&mut c, sz_ev.nblocks, sx_ev.md, ctrl, self.cfg.cnot_taps)?;
        }
        let sub = self.call_child(sx_ev.md, sz_ev.md, false, false, ctrl, bound)?;
        c.include(&sub, 1)?;
        Ok(c)
    }

    pub fn eval_slice_reg_row(
        &mut self,
        mdx: u32,
        r: &[BigUint],
        zl: &[u32],
        fz: &[bool],
        ctrl: bool,
    ) -> Result<OptCounts> {
        let supp: Vec<usize> = r
            .iter()
            .enumerate()
            .filter(|(_, v)| !v.is_zero())
            .map(|(j, _)| j)
            .collect();
        if supp.len() == 1 {
            let j = supp[0];
            return self.call_child(mdx, zl[j], false, fz[j], ctrl, None);
        }
        let mut c = OptCounts::default();
        let (dz, tz) = plan_row(r, fz);
        let sz_ev = eval_side(zl, fz, dz, &tz, self.cfg.external_borrow, self.cfg.gidney);
        c.tof = c.tof.checked_add(sz_ev.tof).ok_or("shave TOF overflow")?;
        c.ands = c.ands.checked_add(sz_ev.ands).ok_or("shave AND overflow")?;
        c.adder_need = c.adder_need.max(sz_ev.peak);
        c.cnot = c.cnot.checked_add(sz_ev.cnot).ok_or("shave CNOT overflow")?;
        if self.cfg.kick_form != KickForm::None {
            let mstar = mstar_of(self.cfg.kick_form);
            kick_inst(
                &mut c,
                &[(u64::from(sz_ev.nblocks), vec![(mdx, false)])],
                &[(mdx, false)],
                ctrl,
                mstar,
            )?;
        } else {
            add_taps(&mut c, sz_ev.nblocks, mdx, ctrl, self.cfg.cnot_taps)?;
        }
        let sub = self.call_child(mdx, sz_ev.md, false, false, ctrl, None)?;
        c.include(&sub, 1)?;
        Ok(c)
    }

    pub fn triple_product(
        &mut self,
        wx: u32,
        wy: u32,
        wz: u32,
        ctrl_ptp: bool,
    ) -> Result<OptCounts> {
        let mut slice_walk = CfgWalk::new(OptBand::af_pp_2048(), self.cfg).with_signed_leaf(self.signed_leaf);
        type PtpKey = (u32, u32, u32, bool, bool, bool);
        let mut pending: BTreeMap<(u32, PtpKey), u32> = BTreeMap::new();
        pending.insert((wx.max(wy).max(wz), (wx, wy, wz, true, true, true)), 1);
        let mut out = OptCounts::default();
        while let Some((max_w, (x, y, z, fx, fy, fz))) = pending.keys().next_back().cloned() {
            let calls = pending.remove(&(max_w, (x, y, z, fx, fy, fz))).unwrap();
            if x == 0 || y == 0 || z == 0 || calls == 0 {
                continue;
            }
            let min_w = x.min(y).min(z);
            let sel = self
                .bands
                .iter()
                .position(|b| b.threshold <= u64::from(max_w))
                .filter(|&i| min_w >= self.bands[i].k);
            let Some(bi) = sel else {
                let mut leaf_c = OptCounts::default();
                if self.signed_leaf {
                    let xy = x.checked_add(y).ok_or("signed leaf overflow")?;
                    let (t1, _, _) = tariffs::signed_shell(x, y).ok_or("signed leaf overflow")?;
                    let (t2, _, _) = tariffs::signed_shell(xy, z).ok_or("signed leaf overflow")?;
                    leaf_c.tof = t1.checked_add(t2).ok_or("signed leaf overflow")?;
                    let rot = (u64::from(xy) + u64::from(z)).saturating_sub(2).max(1);
                    let need = tariffs::triple_leaf_need(x, y, z, true);
                    leaf_c.leaf_need = u32::try_from(need).map_err(|_| "signed leaf need")?;
                    if ctrl_ptp {
                        leaf_c.crz = rot;
                    } else {
                        leaf_c.rz = rot;
                    }
                } else {
                    let (x64, y64, z64) = (u64::from(x), u64::from(y), u64::from(z));
                    let grid_phases = x64 * y64 * z64 + x64 * z64 + y64 * z64;
                    let grid_cnot = 2 * x64 * y64;
                    if ctrl_ptp && !self.cfg.cnot_taps {
                        leaf_c.ccp = grid_phases;
                        leaf_c.cnot = grid_cnot;
                        leaf_c.lin = 1;
                    } else if ctrl_ptp && self.cfg.cnot_taps {
                        leaf_c.cp = 2 * grid_phases + z64;
                        leaf_c.cnot = grid_cnot + 2 * x64 * y64;
                    } else {
                        leaf_c.cp = grid_phases;
                        leaf_c.cnot = grid_cnot;
                    }
                }
                leaf_c.leaves = 1;
                leaf_c.leaf_census.insert((x, z, ctrl_ptp), 1);
                out.include(&leaf_c, calls)?;
                continue;
            };
            let k = self.bands[bi].k;
            let ku = k as usize;
            let w_low = min_w / k;
            let mut xl = vec![w_low; ku];
            xl[ku - 1] = x - (k - 1) * w_low;
            let mut gx = vec![false; ku];
            gx[ku - 1] = fx;
            let mut yl = vec![w_low; ku];
            yl[ku - 1] = y - (k - 1) * w_low;
            let mut gy = vec![false; ku];
            gy[ku - 1] = fy;
            let mut zl = vec![w_low; ku];
            zl[ku - 1] = z - (k - 1) * w_low;
            let mut gz = vec![false; ku];
            gz[ku - 1] = fz;
            let pts = self.bands[bi].points.clone();
            for pt in &pts {
                let r = row_mags(pt, ku);
                let supp: Vec<usize> = r
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| !v.is_zero())
                    .map(|(j, _)| j)
                    .collect();
                if supp.len() == 1 {
                    let j = supp[0];
                    let (cx, cy, cz) = (xl[j], yl[j], zl[j]);
                    if cx > 0 && cy > 0 && cz > 0 {
                        let cm = cx.max(cy).max(cz);
                        let e = pending.entry((cm, (cx, cy, cz, gx[j], gy[j], gz[j]))).or_insert(0);
                        *e = e.checked_add(calls).ok_or("shave census overflow")?;
                    }
                    continue;
                }
                let (dx, tx) = plan_row(&r, &gx);
                let sx = eval_side(&xl, &gx, dx, &tx, self.cfg.external_borrow, self.cfg.gidney);
                let (dy, ty) = plan_row(&r, &gy);
                let sy = eval_side(&yl, &gy, dy, &ty, self.cfg.external_borrow, self.cfg.gidney);
                let (dz, tz) = plan_row(&r, &gz);
                let sz = eval_side(&zl, &gz, dz, &tz, self.cfg.external_borrow, self.cfg.gidney);
                let mut side_c = OptCounts::default();
                side_c.tof = sx.tof + sy.tof + sz.tof;
                side_c.ands = sx.ands + sy.ands + sz.ands;
                side_c.adder_need = sx.peak.max(sy.peak).max(sz.peak);
                side_c.cnot = sx.cnot + sy.cnot + sz.cnot;
                out.include(&side_c, calls)?;

                let part_x = slice_walk.eval_pp_rows(&r, &yl, &gy, &zl, &gz, true, false, None)?;
                let part_y = slice_walk.eval_slice_reg_row(sx.md, &r, &zl, &gz, true)?;
                let part_z = slice_walk.call_child(sx.md, sy.md, false, false, true, None)?;
                let nx_scale = calls.checked_mul(sx.nblocks).ok_or("shave census overflow")?;
                let ny_scale = calls.checked_mul(sy.nblocks).ok_or("shave census overflow")?;
                let nz_scale = calls.checked_mul(sz.nblocks).ok_or("shave census overflow")?;
                out.include(&part_x, nx_scale)?;
                out.include(&part_y, ny_scale)?;
                out.include(&part_z, nz_scale)?;
                if ctrl_ptp {
                    let ov = u64::from(nx_scale) + u64::from(ny_scale) + u64::from(nz_scale);
                    out.tof = out.tof.checked_add(2 * ov).ok_or("shave TOF overflow")?;
                }
                if sx.md > 0 && sy.md > 0 && sz.md > 0 {
                    let cm = sx.md.max(sy.md).max(sz.md);
                    let e = pending
                        .entry((cm, (sx.md, sy.md, sz.md, false, false, false)))
                        .or_insert(0);
                    *e = e.checked_add(calls).ok_or("shave census overflow")?;
                }
            }
        }
        Ok(out)
    }

    pub fn strip(&mut self, x: u32, z: u32, ctrl: bool) -> Result<OptCounts> {
        let (mut long, mut short) = (x.max(z), x.min(z));
        let mut out = OptCounts::default();
        while short != 0 {
            let sq = self.call_child(short, short, false, false, ctrl, None)?;
            out.include(&sq, long / short)?;
            (long, short) = (short, long % short);
        }
        Ok(out)
    }

    pub fn qft(&mut self, width: u32) -> Result<OptCounts> {
        if width < 2 {
            return Ok(OptCounts::default());
        }
        if let Some(hit) = self.qft_cache.get(&width) {
            return Ok(hit.clone());
        }
        let left = width / 2;
        let right = width - left;
        let mut out = self.product(left + 1, right + 1, true, true, false)?;
        let lq = self.qft(left)?;
        let rq = self.qft(right)?;
        out.include(&lq, 1)?;
        out.include(&rq, 1)?;
        self.qft_cache.insert(width, out.clone());
        Ok(out)
    }
}

pub fn node_cfg_json(cfg: NodeCfg) -> Value {
    let kick = match cfg.kick_form {
        KickForm::None => json!("none"),
        KickForm::B2u => json!("b2u"),
        KickForm::B2r(m) => json!({"form": "b2r", "mstar": if m == 0 { 14 } else { m }}),
        KickForm::B3 => json!("b3"),
    };
    json!({
        "tap_merge": cfg.tap_merge,
        "cnot_taps": cfg.cnot_taps,
        "external_borrow": cfg.external_borrow,
        "kick_form": kick,
        "adder": cfg.adder.id()
    })
}

#[cfg(test)]
mod controlled_rotation_tests {
    use super::*;

    #[test]
    fn a_controlled_rotation_books_two_words_into_the_error_pool() {
        let plain = OptCounts { rz: 5, ..OptCounts::default() };
        let controlled = OptCounts { crz: 5, ..OptCounts::default() };
        assert_eq!(plain.charge().unwrap().1, 5);
        assert_eq!(controlled.charge().unwrap().1, 10);
        let mut total = OptCounts::default();
        total.include(&controlled, 3).unwrap();
        assert_eq!(total.charge().unwrap().1, 30);
    }
}
