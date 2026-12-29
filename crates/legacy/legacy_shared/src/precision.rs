//! Integer units for the independent CT (44/7) and family (2*pi_up) error laws.
use crate::selection::Selection;
use crate::synthesis_data as data;
use crate::{HybridCost as Cost, HybridResult as Result};
use forshor_schema::geometry::OrderFindingGeometry;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub struct Scale {
    pub unit: BigUint,
    ct: BigUint,
    band: BigUint,
}

pub struct Settlement {
    pub eps: f64,
    nearest: f64,
    direct: Option<f64>,
    pub prep_t: f64,
    pub budget: Value,
}

fn direct_rate(share: &BigUint, denominator: &BigUint) -> Option<f64> {
    let twice = share * 2u32;
    data::DIRECT
        .iter()
        .find(|(d, _)| &twice * *d >= *denominator)
        .map(|(_, rate)| *rate)
}

fn price(method: &str, input: f64, direct: Option<f64>) -> Result<f64> {
    match method {
        "ross_selinger" => Ok(3.075 * (1.0 / input).log2() + 0.86),
        "fallback" => Ok(1.03 * (1.0 / (2.0 * input)).log2() + 5.75),
        "mixed_fallback" => Ok(0.53 * (1.0 / (2.0 * input)).log2() + 4.86),
        "direct" => direct.ok_or("hybrid direct precision outside grid"),
        _ => Err("unsupported hybrid rate"),
    }
}

impl Settlement {
    pub fn rate(&self, method: &str) -> Result<(f64, f64)> {
        let input = if method == "ross_selinger" {
            self.eps
        } else {
            self.nearest
        };
        Ok((price(method, input, self.direct)?, input))
    }
}

impl Scale {
    pub fn new(geo: &OrderFindingGeometry) -> Self {
        Self::with_bits(geo.x_w as usize)
    }

    // Use native_catalytic's denominator for the entire joint ledger, including
    // the CT and family claims. Other designs retain the original F1 units.
    pub fn for_design(design: &Value, geo: &OrderFindingGeometry) -> Self {
        if design["phase_product"]
            .as_object()
            .is_some_and(|steps| steps.values().any(|step| step["backend"] == "catalytic"))
        {
            Self::with_bits(geo.scratch_w as usize)
        } else {
            Self::new(geo)
        }
    }

    fn with_bits(bits: usize) -> Self {
        let unit = (BigUint::from(7u32) << bits) * BigUint::from(10u32).pow(60);
        let ct = &unit / 7u32 * 44u32;
        let band = &unit / BigUint::from(10u32).pow(29) * 628318530717958647692528676656u128;
        Self { unit, ct, band }
    }

    pub fn allowance(&self, text: &str) -> Result<BigUint> {
        let (a, b) = text.split_once("e-").ok_or("max_error format")?;
        if a.len() > 60 || b.len() > 2 || !a.bytes().chain(b.bytes()).all(|v| v.is_ascii_digit()) {
            return Err("max_error outside decimal domain");
        }
        let exponent = b.parse::<u32>().map_err(|_| "max_error exponent")?;
        if !(1..=60).contains(&exponent) {
            return Err("max_error scale exceeds 60");
        }
        if b != exponent.to_string() || a.starts_with('0') || a.ends_with('0') {
            return Err("noncanonical max_error");
        }
        let digits = a.parse::<BigUint>().map_err(|_| "max_error digits")?;
        let value = (&self.unit / BigUint::from(10u32).pow(exponent)) * digits;
        if value.is_zero() || value >= self.unit {
            return Err("max_error range");
        }
        Ok(value)
    }

    // Sum of the omitted turns at orders depth+1 .. n, times 2^n.
    fn omitted(n: usize, depth: usize) -> BigUint {
        let m = n.saturating_sub(depth);
        if m == 0 {
            return BigUint::zero();
        }
        (BigUint::from(m - 1) << m) + 1u32
    }

    pub fn band_depth(&self, n: usize, calls: u64, allowance: &BigUint) -> (usize, BigUint) {
        if allowance.is_zero() {
            return (n, BigUint::zero());
        }
        let unit = &self.band >> n;
        let mut lo = 1;
        let mut hi = n;
        while lo < hi {
            let depth = (hi + lo) / 2;
            if Self::omitted(n, depth) * &unit * calls <= *allowance {
                hi = depth;
            } else {
                lo = depth + 1;
            }
        }
        (lo, Self::omitted(n, lo) * unit)
    }

    pub fn classic(&self, n: usize, order: usize) -> (Cost, BigUint) {
        let depth = order.min(n);
        let tail = Self::omitted(n, depth) * (&self.ct >> n);
        (ladder(n, depth - 1), tail.min(&self.unit * 2u32))
    }

    // Leading-bit pairs price directCT. Arithmetic CT uses the same residual but
    // replaces the pair census by the policy-specific twiddle products.
    pub fn direct(&self, width: usize, t: usize) -> (Cost, BigUint) {
        let mut nodes = BTreeMap::from([(width, 1u64)]);
        let mut cost = Cost::default();
        let mut tail = BigUint::zero();
        while let Some((n, copies)) = nodes.pop_last() {
            if n < 2 {
                continue;
            }
            let (l, r) = (n / 2, n - n / 2);
            *nodes.entry(l).or_default() += copies;
            *nodes.entry(r).or_default() += copies;
            let (a, b) = (l.min(t), r.min(t));
            let pairs = (a * b) as u64;
            // One controlled S, then one T per nontrivial side, then rotations.
            let ts = u64::from(a >= 2) + u64::from(b >= 2);
            cost.base += copies * (4 * pairs + ts);
            cost.rot += copies * (pairs - 1 - ts);
            if a != l || b != r {
                let ones = |bits: usize| (BigUint::one() << bits) - 1u32;
                let dropped = ones(l) * ones(r) - ((ones(a) * ones(b)) << (n - a - b));
                tail += dropped * (&self.ct >> n) * copies;
            }
        }
        (cost, tail.min(&self.unit * 2u32))
    }

    pub fn settle(
        &self,
        cuts: &BigUint,
        catalyst: usize,
        cost: Cost,
        options: &Selection,
    ) -> Result<Settlement> {
        self.settle_reserving(cuts, catalyst, cost, options, &(&self.unit / 200u32), &BigUint::zero())
    }

    /// `settle` against an explicit rotation pool (`pool` units of `unit`),
    /// with `reserved` units already claimed beside the declared losses (a
    /// shared kick catalyst's rounding and preparation). With the 1e-2 pool
    /// and nothing reserved it is `settle` exactly.
    pub fn settle_reserving(
        &self,
        cuts: &BigUint,
        catalyst: usize,
        cost: Cost,
        options: &Selection,
        pool: &BigUint,
        reserved: &BigUint,
    ) -> Result<Settlement> {
        let families: BigUint = options.families.values().map(|f| &f.allowance).sum();
        let phases: BigUint = options.phases.values().map(|p| &p.allowance).sum();
        let rotations = cost.rot;
        let pool = pool.clone();
        let identity = reserved.is_zero() && pool == &self.unit / 200u32;
        let claimed = cuts + &families + &phases + reserved;
        if claimed >= pool || rotations == 0 {
            return Err("hybrid synthesis pool exhausted");
        }
        let available = &pool - &claimed;
        let mut prep = BigUint::zero();
        if catalyst != 0 {
            if catalyst < 4 {
                return Err("undersized catalyst");
            }
            prep = (&pool / 10u32).min(&available / 2u32);
        }
        let rest = &available - &prep;
        let denominator = &self.unit * rotations;
        let synthesis_down = binary64(&rest, &denominator, false)?;
        let eps = if identity && catalyst == 0 && options.families.is_empty() && cuts.is_zero() {
            // #397 deliberately keeps the original floating division for identity.
            0.005 / rotations as f64
        } else {
            synthesis_down
        };
        let nearest = binary64(&rest, &denominator, true)?;
        let method = options.global.unwrap_or("ross_selinger");
        let model_input = if method == "ross_selinger" {
            eps
        } else {
            nearest
        };
        let mut prep_t = 0.0;
        let prep_precision = if catalyst == 0 {
            Value::Null
        } else {
            let count = catalyst - 3;
            let prep_denominator = &self.unit * count;
            let per_use = binary64(&prep, &prep_denominator, false)?;
            let fit = if method == "ross_selinger" {
                binary64(&prep, &self.unit, true)? / count as f64
            } else {
                binary64(&prep, &prep_denominator, true)?
            };
            let rate = price(method, fit, direct_rate(&prep, &prep_denominator))?;
            prep_t = count as f64 * rate + 1.0;
            let owner = if options.global.is_some() {
                "global"
            } else {
                "reference"
            };
            json!({"count":count,"model_input":fit,"per_use_down":per_use,
                "method":method,"owner":owner,"rate":rate})
        };
        let mut bill = Settlement {
            eps,
            nearest,
            direct: direct_rate(&rest, &denominator),
            prep_t,
            budget: json!({"delta":"1e-2", "reserved":"1/200", "pool":"1/200",
            "direct_file_sha256":data::TABLE,
            "denominator":self.unit.to_string(), "cut_units":cuts.to_string(),
            "per_use_down":synthesis_down,"model_input":model_input,"prep_precision":prep_precision,
            "family_units":families.to_string(), "prep_units":prep.to_string(),
            "synthesis_units":rest.to_string()}),
        };
        if !phases.is_zero() {
            bill.budget["phase_units"] = json!(phases.to_string());
        }
        Ok(bill)
    }
}

pub fn ladder(n: usize, k: usize) -> Cost {
    let pairs = k * (2 * n - k - 1) / 2;
    let t = if k >= 2 { n - 2 } else { 0 };
    let rot = pairs.saturating_sub(n - 1 + t);
    Cost {
        base: (4 * pairs + t) as u64,
        rot: rot as u64,
    }
}

// Floor positive normal synthesis eps; nearest-even for the preparation budget.
fn binary64(a: &BigUint, b: &BigUint, nearest: bool) -> Result<f64> {
    if a.is_zero() || a >= b {
        return Err("invalid tolerance");
    }
    let mut shift = b.bits() - a.bits();
    if (a << shift) < *b {
        shift += 1;
    }
    if shift > 1022 {
        return Err("subnormal tolerance");
    }
    let scaled = a << (shift + 52);
    let mut sig = (&scaled / b).to_u64().ok_or("tolerance significand")?;
    if nearest {
        let twice = (scaled % b) << 1usize;
        if twice > *b || (twice == *b && sig % 2 == 1) {
            sig += 1;
        }
    }
    Ok(f64::from_bits(((1022 - shift) << 52) + sig))
}
