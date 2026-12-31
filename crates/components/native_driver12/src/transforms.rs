//! Variable-width #397: I1 cli/transforms.rs Scale, cost, band and driver.
//! Charge only the retained circuit here; synthesis belongs to the caller.
use super::{number, Choice};
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// One ordinary signed product, optionally carrying a traversal commitment.
pub struct MiddleProduct {
    pub base: u64,
    pub rotations: u64,
    pub peak: u64,
    pub halves: [u64; 2],
    pub reached: Option<[u8; 32]>,
}

impl MiddleProduct {
    fn from_cost(p: Value) -> Result<Self, String> {
        Ok(Self {
            base: number(&p, "base_T")?,
            rotations: number(&p, "rotations")?,
            peak: number(&p, "peak_extra")?,
            halves: [number(&p, "reserve_x")?, number(&p, "reserve_z")?],
            reached: None,
        })
    }
}

// Common denominator 7 * 10^60 * 2^max_width. This represents both #397 pi
// bounds, every omitted turn and all admitted family ceilings exactly.
pub struct Scale {
    unit: BigUint,
    driver_coeff: BigUint,
    pi_twice: BigUint,
}

impl Scale {
    pub fn new(max_width: u64) -> Self {
        let decimal = BigUint::from(10u32).pow(60) << max_width;
        let unit = &decimal * 7u32;
        let pi_twice = (&unit / BigUint::from(10u32).pow(29)) * 628318530717958647692528676656u128;
        Self { unit, driver_coeff: decimal * 44u32, pi_twice }
    }

    pub fn ppb(&self, amount: &BigUint) -> Result<u64, String> {
        let rounded = (amount * 1_000_000_000u32 + &self.unit - 1u32) / &self.unit;
        rounded.to_u64().ok_or_else(|| "driver ppb overflow".into())
    }

    /// The same amount as an upper bound in units of 10^-60 (decimal string):
    /// ceil(amount * 10^60 / unit). The unit is 7 * 10^60 * 2^max_width, so
    /// this is ceil(amount / (7 * 2^max_width)); exact whenever that divides.
    pub fn units60(&self, amount: &BigUint) -> String {
        let decimal = BigUint::from(10u32).pow(60);
        ((amount * decimal + &self.unit - 1u32) / &self.unit).to_string()
    }

    // Sum (w - s + 1) / 2^s for s = depth + 1 .. w, times coefficient.
    fn tail(coeff: &BigUint, w: u64, depth: u64) -> BigUint {
        let dropped = w - depth;
        if dropped == 0 {
            return BigUint::zero();
        }
        (coeff >> depth) * (dropped - 1) + (coeff >> w)
    }

    pub fn evaluate(
        &self,
        request: &Value,
        w: u64,
        calls: u64,
        choice: Choice,
    ) -> Result<Replacement, String> {
        self.evaluate_with_grow(request, w, calls, choice, |x, z| {
            MiddleProduct::from_cost(native_param::product(request, x, z, false)?)
        })
    }

    /// Selected assembly can reuse its structurally checked grow tables here.
    pub fn evaluate_with_grow(
        &self,
        request: &Value,
        w: u64,
        calls: u64,
        choice: Choice,
        grow: impl FnMut(u64, u64) -> Result<MiddleProduct, String>,
    ) -> Result<Replacement, String> {
        match choice {
            Choice::Native => Err("native QFT is already assembled".into()),
            Choice::Classic(m) => {
                if m > w {
                    return Err(format!("classic_depth_exceeds_width: m={m} > w={w}"));
                }
                let depth = m;
                let mut out = cost(w, depth - 1, false);
                out.parameter = m;
                let tail = Self::tail(&self.driver_coeff, w, depth);
                out.bound = tail.min(&self.unit * 2u32) * calls;
                Ok(out)
            }
            Choice::Band { catalytic, allowance } => {
                // The allowance is for the entire family, not one invocation.
                let reserve = match allowance {
                    Some((units, scale)) => (&self.unit / BigUint::from(10u32).pow(scale)) * units,
                    None => BigUint::zero(),
                };
                let tail = |depth| Self::tail(&self.pi_twice, w, depth) * calls;
                let (mut lo, mut hi) = (1, w);
                while lo < hi {
                    let mid = (lo + hi) / 2;
                    if tail(mid) <= reserve {
                        hi = mid;
                    } else {
                        lo = mid + 1;
                    }
                }
                if lo == 1 {
                    return Err("empty QFT band".into());
                }
                let mut out = cost(w, lo - 1, catalytic);
                out.bound = tail(lo);
                out.declaration = Some(reserve);
                Ok(out)
            }
            Choice::MbLinear { mode_b, allowance } => {
                let reserve = match allowance {
                    Some((units, scale)) => (&self.unit / BigUint::from(10u32).pow(scale)) * units,
                    None => BigUint::zero(),
                };
                let tail = |b: u64| self.mb_linear_tail(w, b, calls, mode_b);
                let exact_b = w.div_ceil(2).max(2);
                let mut chosen = exact_b;
                let scan_hi = w.min(256).max(2);
                for cand in 2..=scan_hi {
                    if tail(cand) <= reserve {
                        chosen = cand;
                        break;
                    }
                }
                let bnd = tail(chosen);
                if bnd > reserve {
                    return Err("transform_ceiling".into());
                }
                let (base_t, rots, ws) = mb_linear_cost(w, chosen, mode_b);
                Ok(Replacement {
                    parameter: chosen,
                    base: BigUint::from(base_t),
                    rotations: BigUint::from(rots),
                    bound: bnd,
                    declaration: Some(reserve),
                    catalyst: 0,
                    workspace: ws,
                    serial: ws,
                    ..Replacement::default()
                })
            }
            Choice::Ct { t, arithmetic } => self.ct(request, w, calls, t, arithmetic, grow),
        }
    }

    pub fn mb_linear_tail(&self, w: u64, b: u64, calls: u64, mode_b: bool) -> BigUint {
        let l_blk = w.div_ceil(b.max(1));
        let lm2 = l_blk.saturating_sub(2);
        let trunc = (&self.pi_twice >> b) * lm2 * calls;
        if !mode_b {
            return trunc;
        }
        let q_cop = 2 * l_blk - 1;
        let b_rnd = (2 * q_cop).div_ceil(128);
        let p = 2 * b;
        // Mode B Lemma 4.6 factory decay bound at (w0=8, m=128, tau=1/16): 4*B*p*e^{-kappa*m} <= B*p*10^-24.
        let factory = (&self.unit / BigUint::from(10u32).pow(24)) * (b_rnd * p * calls);
        trunc + factory.max(BigUint::from(1u32))
    }

    // Both drivers keep the same high-bit rectangles. Group equal nodes,
    // then evaluate identical signed middles just once per selected role.
    fn ct(
        &self,
        request: &Value,
        w: u64,
        calls: u64,
        t: u64,
        arithmetic: bool,
        mut grow: impl FnMut(u64, u64) -> Result<MiddleProduct, String>,
    ) -> Result<Replacement, String> {
        let mut out = Replacement { parameter: t, ..Replacement::default() };
        let mut nodes = BTreeMap::from([(w, 1u64)]);
        let mut middles = BTreeMap::new();
        let mut omitted = BigUint::zero();
        while let Some((n, copies)) = nodes.pop_last() {
            if n < 2 {
                continue;
            }
            let (left, right) = (n / 2, n - n / 2);
            for child in [left, right] {
                *nodes.entry(child).or_default() += copies;
            }
            let (u, v) = (left.min(t), right.min(t));
            *middles.entry((u, v)).or_insert(0u64) += copies;
            if (left, right) != (u, v) {
                // Expand (1-2^-left)(1-2^-right) - (1-2^-u)(1-2^-v)
                // so the largest I1 widths require only shifts and sums.
                let turn = |bits: u64| &self.driver_coeff >> bits;
                let dropped = turn(u) + turn(v) + turn(n) - turn(left) - turn(right) - turn(u + v);
                omitted += dropped * copies;
            }
        }
        // Width fixes the binary split. Commit to the sorted signed middles
        // and their multiplicities, not the declared (possibly excess) cut.
        let supported = arithmetic && (request == "leaf" || request["overflow"] == "grow");
        let mut reached = supported.then(|| {
            Sha256::new()
                .chain_update(b"arithmeticCT/v1")
                .chain_update(w.to_be_bytes())
        });
        for ((u, v), copies) in middles {
            if arithmetic {
                let (x, z) = (u + 1, v + 1);
                let product = out.middle(request, x, z, copies, &mut grow)?;
                if let (Some(hash), Some(digest)) = (&mut reached, product) {
                    hash.update(x.to_be_bytes());
                    hash.update(z.to_be_bytes());
                    hash.update(copies.to_be_bytes());
                    hash.update(digest);
                } else {
                    reached = None;
                }
            } else {
                let second = u64::from(u >= 2) + u64::from(v >= 2);
                out.base += (4 * u * v + second) * copies;
                out.rotations += (u * v - 1 - second) * copies;
                out.workspace = 1;
                out.serial = 1;
            }
        }
        out.reached_sha256 = reached.map(|hash| format!("{:x}", hash.finalize()));
        out.bound = omitted.min(&self.unit * 2u32) * calls;
        Ok(out)
    }
}

#[derive(Default)]
pub struct Replacement {
    pub reached_sha256: Option<String>,
    pub parameter: u64,
    pub base: BigUint,
    pub rotations: BigUint,
    pub bound: BigUint,
    pub declaration: Option<BigUint>,
    pub catalyst: u64,
    pub workspace: u64,
    pub serial: u64,
    pub halves: [u64; 2],
}

// I1's width envelope bounds the pair formulas and terminal products by
// O(2^40); policy costs and repeated part totals are accumulated as naturals.
fn cost(w: u64, k: u64, catalytic: bool) -> Replacement {
    let pairs = k * (2 * w - k - 1) / 2;
    let t = if k >= 2 { w - 2 } else { 0 };
    let r = if k >= 1 { pairs - (w - 1) - t } else { 0 };
    let workspace = if catalytic { 2 * k } else { u64::from(w > 1) };
    Replacement {
        parameter: k,
        base: BigUint::from(if catalytic { 8 * pairs } else { 4 * pairs + t }),
        rotations: BigUint::from(if catalytic { 0 } else { r }),
        catalyst: if catalytic { k + 1 } else { 0 },
        workspace,
        serial: workspace,
        ..Replacement::default()
    }
}

/// Exact per-call `(base_T, rotations, workspace)` for `MbLinearQft(w, b, mode_b)`
/// matching `forshor-kernel-mb-linear-qft::{mb_qft_gate_counts_checked, mb_qft_q_live_checked}`.
pub fn mb_linear_cost(w: u64, b: u64, mode_b: bool) -> (u128, u128, u64) {
    let b = b.clamp(1, w.max(1));
    let p = 2 * b;
    let l_blk = w.div_ceil(b);
    let q_cop = 2 * l_blk - 1;
    let a_last = w - (l_blk - 1) * b;
    let p128 = u128::from(p);
    let b128 = u128::from(b);
    let l128 = u128::from(l_blk);
    let q128 = u128::from(q_cop);
    let al128 = u128::from(a_last);
    let a_2b = p128.saturating_sub(1);
    let a_b = b128.saturating_sub(1);
    let a_al = al128.saturating_sub(1);
    let tele_tof = 2 * q128 * a_2b + (l128 - 1) * a_b + a_al;
    let (m128, w128, d128): (u128, u128, u128) = (128, 8.min(p128), 12);
    let br128 = if mode_b {
        (2 * q128).div_ceil(m128)
    } else {
        0
    };
    let breed_tof = if mode_b {
        br128 * (3 * m128 + 4 * m128 * d128) * a_2b
    } else {
        0
    };
    let n_tof_and = tele_tof + breed_tof;
    let n_ideal = if mode_b { m128 / 2 } else { q128 };
    let ideal_t_lit = n_ideal * 3 * (p128 - 1);
    let ideal_rot = n_ideal * 3 * ((p128 - 1) * p128.saturating_sub(2) / 2);
    let (breed_t_lit, breed_rot) = if mode_b {
        let bm = br128 * m128;
        let bm_half = br128 * (m128 / 2);
        let n_cp = w128 * (2 * p128 - w128 + 1) / 2;
        let raw_t_lit_each = (if w128 >= 2 { 3 * (p128 - 1) } else { 0 }) + 2;
        let raw_rot_each =
            3 * n_cp.saturating_sub(2 * p128 - 1) + 2 * p128.saturating_sub(2);
        let p_m3 = p128.saturating_sub(3);
        (
            bm * raw_t_lit_each + bm_half + bm,
            bm * raw_rot_each + (bm_half + bm) * p_m3,
        )
    } else {
        (0, 0)
    };
    let b_m2 = b128.saturating_sub(2);
    let b_m3 = b128.saturating_sub(3);
    let al_m2 = al128.saturating_sub(2);
    let al_m3 = al128.saturating_sub(3);
    let tele_rot = 4 * (l128 - 1) * b_m2 + 4 * al_m2 + (l128 - 1) * b_m3 + al_m3;
    let tele_t_lit = 4 * (l128 - 1) * u128::from(b >= 2)
        + 4 * u128::from(a_last >= 2)
        + (l128 - 1) * u128::from(b >= 3)
        + u128::from(a_last >= 3);
    let n_t_lit = ideal_t_lit + breed_t_lit + tele_t_lit;
    let n_rot = ideal_rot + breed_rot + tele_rot;
    let base_t = 4 * n_tof_and + n_t_lit;
    let ws = if mode_b {
        6 * 128 * b + 3 * b + (p - 1)
    } else {
        7 * b + (p - 1)
    };
    (base_t, n_rot, ws)
}

impl Replacement {
    // #397 arithmetic_ct, lifting the fixed census width limit. Sign bits
    // are appended AFTER truncation. Track both static half maxima as in
    // I1 census/src/product.rs::qft, independently of the live maximum.
    fn middle(
        &mut self,
        request: &Value,
        x: u64,
        z: u64,
        copies: u64,
        grow: &mut impl FnMut(u64, u64) -> Result<MiddleProduct, String>,
    ) -> Result<Option<[u8; 32]>, String> {
        // The incoming edge records the dimensions; zero denotes a leaf,
        // including a grow route that stopped before executing a row.
        let mut reached = Some([0; 32]);
        let (base, rotations, peak, rx, rz) = if request == "leaf" {
            // I1 assembly/src/lib.rs::terminal, uncontrolled signed product.
            let product = 2 * x * z - x.max(z);
            (8 * (product + 2 * (x + z) - 2), x + z, 0, 0, 0)
        } else {
            let p = match request["overflow"].as_str() {
                Some("grow") => grow(x, z)?,
                Some("shave") => {
                    MiddleProduct::from_cost(native_j5param::product(request, x, z, false)?)?
                }
                _ => return Err("unknown arithmeticCT kernel".into()),
            };
            reached = p.reached;
            (p.base, p.rotations, p.peak, p.halves[0], p.halves[1])
        };
        self.base += BigUint::from(base) * copies;
        self.rotations += BigUint::from(rotations) * copies;
        self.workspace = self.workspace.max(peak.checked_add(2).ok_or("CT live overflow")?);
        for (half, reserve) in self.halves.iter_mut().zip([rx, rz]) {
            *half = (*half).max(reserve.checked_add(1).ok_or("CT reserve overflow")?);
        }
        Ok(reached)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn classic_refuses_m_gt_w_and_accepts_m_eq_w() {
        let scale = Scale::new(16);
        let ok = scale.evaluate(&json!("leaf"), 12, 1, Choice::Classic(12));
        assert!(ok.is_ok(), "m == w must succeed");
        let rep = ok.unwrap();
        assert_eq!(rep.bound, BigUint::zero());
        let err = scale.evaluate(&json!("leaf"), 12, 1, Choice::Classic(13));
        assert!(err.is_err(), "m > w must be refused rather than silently clamped");
        assert!(err.err().unwrap().contains("classic_depth_exceeds_width"));
    }
}
