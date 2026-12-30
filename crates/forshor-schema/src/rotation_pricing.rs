//! Layer-0 100% Float-Free Exact Rational & Shared Rotation-Synthesis Pricing.
//!
//! Unifies all rotation-pricing regimes across order finding, PhaseProduct,
//! PhaseTripleProduct, and `CompPlanIR` without a single IEEE-754 floating-point
//! instruction in any admissibility, upper-bound, or cost calculation:
//!   - `ExactCertifiedWords`: certified Clifford+T words (`CostBasis::Exact`)
//!   - `ConstructiveBound4Log10`: `4 * ceil(log2(1/eps)) + 10` via integer bit-lengths (`CostBasis::Bound`)
//!   - `RossSelingerFit`: `max(1, (123/40) * log2_upper(1/eps, 48) + 43/50)` (`CostBasis::Fit`)
//!   - `DeferredUnpriced`: preserves `t_arith` basis without clobbering (`None`)
#![forbid(unsafe_code)]

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;

use crate::envelope::{AssuranceGrade, CostBasis, Refusal, RefusalClass};
use crate::sampler::SeedPolicy;

/// Reduced exact arbitrary-precision rational `num / den` with `den > 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigUint,
}

fn gcd_biguint(mut a: BigUint, mut b: BigUint) -> BigUint {
    while !b.is_zero() {
        let r = a % &b;
        a = b;
        b = r;
    }
    a
}

impl BigRat {
    pub fn new(num: BigInt, den: BigUint) -> Self {
        assert!(!den.is_zero(), "BigRat denominator must be non-zero");
        if num.is_zero() {
            return Self {
                num: BigInt::zero(),
                den: BigUint::one(),
            };
        }
        let g = gcd_biguint(num.magnitude().clone(), den.clone());
        let g_int = BigInt::from(g.clone());
        Self {
            num: num / g_int,
            den: den / g,
        }
    }

    pub fn from_u128(n: u128, d: u128) -> Result<Self, Refusal> {
        if d == 0 {
            return Err(Refusal::new(
                "E:rot-pricing-zero-den",
                RefusalClass::Rejection,
                "zero denominator in exact rational",
            ));
        }
        Ok(Self::new(BigInt::from(n), BigUint::from(d)))
    }

    pub fn from_biguints(n: BigUint, d: BigUint) -> Result<Self, Refusal> {
        if d.is_zero() {
            return Err(Refusal::new(
                "E:rot-pricing-zero-den",
                RefusalClass::Rejection,
                "zero denominator in exact rational",
            ));
        }
        Ok(Self::new(BigInt::from(n), d))
    }

    pub fn parse_str_pair(num_s: &str, den_s: &str) -> Result<Self, Refusal> {
        let num_valid = if let Some(rest) = num_s.strip_prefix('-') {
            !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
        } else {
            !num_s.is_empty() && num_s.bytes().all(|b| b.is_ascii_digit())
        };
        if !num_valid {
            return Err(Refusal::new(
                "E:parse-rational",
                RefusalClass::Rejection,
                format!("non-canonical rational numerator {num_s:?} (only optional '-' and ASCII digits allowed)"),
            ));
        }
        if den_s.is_empty() || !den_s.bytes().all(|b| b.is_ascii_digit()) {
            return Err(Refusal::new(
                "E:parse-rational",
                RefusalClass::Rejection,
                format!("non-canonical rational denominator {den_s:?} (only ASCII digits allowed)"),
            ));
        }
        let n = BigInt::parse_bytes(num_s.as_bytes(), 10).ok_or_else(|| {
            Refusal::new(
                "E:parse-rational",
                RefusalClass::Rejection,
                format!("invalid rational numerator {num_s:?}"),
            )
        })?;
        let d = BigUint::parse_bytes(den_s.as_bytes(), 10).ok_or_else(|| {
            Refusal::new(
                "E:parse-rational",
                RefusalClass::Rejection,
                format!("invalid rational denominator {den_s:?}"),
            )
        })?;
        if d.is_zero() {
            return Err(Refusal::new(
                "E:parse-rational",
                RefusalClass::Rejection,
                "rational denominator must be > 0",
            ));
        }
        Ok(Self::new(n, d))
    }

    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigUint::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigUint::one(),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn add(&self, other: &Self) -> Self {
        let n = &self.num * BigInt::from(other.den.clone())
            + &other.num * BigInt::from(self.den.clone());
        let d = &self.den * &other.den;
        Self::new(n, d)
    }

    pub fn sub(&self, other: &Self) -> Self {
        let n = &self.num * BigInt::from(other.den.clone())
            - &other.num * BigInt::from(self.den.clone());
        let d = &self.den * &other.den;
        Self::new(n, d)
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self::new(&self.num * &other.num, &self.den * &other.den)
    }

    pub fn mul_u128(&self, k: u128) -> Self {
        Self::new(&self.num * BigInt::from(k), self.den.clone())
    }

    pub fn div_u128(&self, k: u128) -> Result<Self, Refusal> {
        if k == 0 {
            return Err(Refusal::new(
                "E:rot-pricing-zero-den",
                RefusalClass::Rejection,
                "division by zero in exact rational",
            ));
        }
        Ok(Self::new(self.num.clone(), &self.den * BigUint::from(k)))
    }

    pub fn inv(&self) -> Result<Self, Refusal> {
        if self.num.is_zero() {
            return Err(Refusal::new(
                "E:rot-pricing-zero-inv",
                RefusalClass::Rejection,
                "cannot invert zero rational",
            ));
        }
        let mag = self.num.magnitude().clone();
        let den_int = BigInt::from(self.den.clone());
        if self.num.is_negative() {
            Ok(Self::new(-den_int, mag))
        } else {
            Ok(Self::new(den_int, mag))
        }
    }

    pub fn cmp_rat(&self, other: &Self) -> Ordering {
        let lhs = &self.num * BigInt::from(other.den.clone());
        let rhs = &other.num * BigInt::from(self.den.clone());
        lhs.cmp(&rhs)
    }

    /// Exact ceiling as `u128` for non-negative rationals (checked against overflow).
    pub fn ceil_u128(&self) -> Result<u128, Refusal> {
        if self.num.is_negative() {
            return Err(Refusal::new(
                "E:rot-pricing-negative",
                RefusalClass::Limit,
                "negative rational cannot be converted to ceil_u128",
            ));
        }
        let n = self.num.magnitude();
        let q = (n + &self.den - BigUint::one()) / &self.den;
        let digits = q.to_u64_digits();
        match digits.len() {
            0 => Ok(0),
            1 => Ok(digits[0] as u128),
            2 => Ok((digits[0] as u128) | ((digits[1] as u128) << 64)),
            _ => Err(Refusal::new(
                "E:rot-pricing-overflow",
                RefusalClass::Limit,
                "rational ceiling exceeds u128",
            )),
        }
    }

    /// Deterministic fixed-precision decimal representation (`frac_digits` places, rounded half-up)
    /// computed strictly with integer arithmetic (ZERO IEEE-754 floats!).
    pub fn to_decimal_string(&self, frac_digits: usize) -> String {
        let neg = self.num.is_negative();
        let mag = self.num.magnitude();
        let scale = BigUint::from(10u32).pow(frac_digits as u32);
        let scaled = (mag * &scale * BigUint::from(2u32) + &self.den) / (&self.den * BigUint::from(2u32));
        let int_part = &scaled / &scale;
        let frac_part = &scaled % &scale;
        let sign = if neg && (!int_part.is_zero() || !frac_part.is_zero()) {
            "-"
        } else {
            ""
        };
        if frac_digits == 0 {
            format!("{sign}{int_part}")
        } else {
            let mut frac_s = frac_part.to_string();
            while frac_s.len() < frac_digits {
                frac_s.insert(0, '0');
            }
            format!("{sign}{int_part}.{frac_s}")
        }
    }
}

/// Exact integer `ceil(log2(eps_den / eps_num))` for `0 < eps_num <= eps_den`, floored at `1`.
/// Uses pure integer bit-lengths + shift comparison — ZERO floating-point arithmetic!
pub fn ceil_log2_inv(eps_num: &BigUint, eps_den: &BigUint) -> Result<u64, Refusal> {
    if eps_num.is_zero() || eps_den.is_zero() || eps_num > eps_den {
        return Err(Refusal::new(
            "E:rot-pricing-eps",
            RefusalClass::Rejection,
            "rotation epsilon must satisfy 0 < eps_num <= eps_den",
        ));
    }
    if eps_num == eps_den {
        return Ok(1);
    }
    // Find smallest integer k >= 1 such that eps_num * 2^k >= eps_den.
    let mut k: u64 = (eps_den.bits()).saturating_sub(eps_num.bits());
    if k == 0 {
        k = 1;
    }
    while (eps_num << (k as usize)) < *eps_den {
        k = k.checked_add(1).ok_or_else(|| {
            Refusal::new(
                "E:rot-pricing-overflow",
                RefusalClass::Limit,
                "ceil_log2_inv overflow",
            )
        })?;
    }
    while k > 1 && (eps_num << ((k - 1) as usize)) >= *eps_den {
        k -= 1;
    }
    Ok(k)
}

/// The finest per-rotation precision a direct rotation is priced at: `DIRECT_FLOOR_NUM / 10^DIRECT_FLOOR_DEN_EXP10`.
pub const DIRECT_FLOOR_NUM: u32 = 1;
pub const DIRECT_FLOOR_DEN_EXP10: u32 = 60;

/// Why a direct rotation cannot be priced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectRefusal {
    /// The per-rotation precision is zero (or its denominator is).
    Zero,
    /// The per-rotation precision is finer than `1e-60`.
    BelowFloor,
    /// The bit count overflowed (`E:cost-overflow`).
    Overflow,
}

/// The direct-rotation bound (concept: what a DIRECT rotation costs below the live table; see
/// [`constructive_bound_t_per_rot`] for the legacy constructive mode and the fallback/mixed estimate).
/// In the convention of the certified rows (row `(den, T)` is precision `1 / (2 * den)` at
/// `T = 4 * ceil(log2(den)) + 10`, all 64 reproduced): `k = ceil(log2(eps_den / (2 * eps_num)))` (at least 1),
/// `T = 4k + 10`. Integer bit lengths and shifts only; precision finer than the `1e-60` floor is refused.
pub fn direct_ext_bound(eps_num: &BigUint, eps_den: &BigUint) -> Result<(u32, u64), DirectRefusal> {
    if eps_num.is_zero() || eps_den.is_zero() {
        return Err(DirectRefusal::Zero);
    }
    let floor_den = BigUint::from(10u32).pow(DIRECT_FLOOR_DEN_EXP10);
    if eps_num * &floor_den < eps_den * DIRECT_FLOOR_NUM {
        return Err(DirectRefusal::BelowFloor);
    }
    let twice = eps_num * 2u32;
    let k = if &twice > eps_den {
        1
    } else {
        u32::try_from(ceil_log2_inv(&twice, eps_den).map_err(|_| DirectRefusal::Overflow)?)
            .map_err(|_| DirectRefusal::Overflow)?
    };
    Ok((k, 4 * u64::from(k) + 10))
}

/// Legacy constructive-bound pricing mode and the out-of-panel sampled-mean bound (`4 * ceil(log2(1/eps)) + 10`,
/// where `sampled_mean_t` already receives diamond `eps = 2 * eps_op`).
/// Constructive direct-synthesis upper bound `4 * ceil(log2(1/eps)) + 10` T per rotation,
/// `ceil(log2(1/eps))` from [`ceil_log2_inv`] (integer bit-lengths, zero floating point).
pub fn constructive_bound_t_per_rot(eps_num: &BigUint, eps_den: &BigUint) -> Result<u128, Refusal> {
    let k = ceil_log2_inv(eps_num, eps_den)?;
    (k as u128)
        .checked_mul(4)
        .and_then(|v| v.checked_add(10))
        .ok_or_else(|| {
            Refusal::new(
                "E:rot-pricing-overflow",
                RefusalClass::Limit,
                "constructive bound per-rotation T overflow",
            )
        })
}

/// Exact rational upper bound on `log2(x)` for `x > 0` (`bits` fractional bits of precision, zero `f64`).
pub fn log2_upper(x: &BigRat, bits: usize) -> BigRat {
    assert!(x.is_positive(), "log2_upper requires x > 0");
    let num = x.num.magnitude();
    let den = &x.den;
    let mut k = (num.bits() as i64) - (den.bits() as i64);
    if k >= 0 {
        let shifted = den << (k as usize);
        if *num < shifted {
            k -= 1;
        }
    } else {
        let shifted = num << ((-k) as usize);
        if shifted < *den {
            k -= 1;
        }
    }
    let p_bits = bits + 16;
    let one = BigUint::one() << p_bits;
    let two_one = &one << 1;
    let mut y = if k >= 0 {
        let denom = den << (k as usize);
        ((num << p_bits) + &denom - BigUint::one()) / denom
    } else {
        let numer = num << (p_bits + ((-k) as usize));
        (numer + den - BigUint::one()) / den
    };
    let mask_round = (&one) - BigUint::one();
    let mut frac_num = BigUint::zero();
    for i in 1..=bits {
        y = (&y * &y + &mask_round) >> p_bits;
        if y >= two_one {
            frac_num += BigUint::one() << (bits - i);
            y = (&y + BigUint::one()) >> 1;
        }
    }
    if y > one {
        frac_num += BigUint::one();
    }
    let two_bits = BigUint::one() << bits;
    let total_num = BigInt::from(k) * BigInt::from(two_bits.clone()) + BigInt::from(frac_num);
    BigRat::new(total_num, two_bits)
}

/// Exact rational Ross–Selinger T-count per rotation:
/// `max(1, (123/40) * log2_upper(1/eps, 48) + 43/50)` (ZERO `f64`).
pub fn ross_selinger_t_per_rot(eps: &BigRat) -> Result<BigRat, Refusal> {
    let one = BigRat::one();
    if !eps.is_positive() || eps.cmp_rat(&one) == Ordering::Greater {
        return Err(Refusal::new(
            "E:rot-pricing-eps",
            RefusalClass::Rejection,
            "rotation epsilon must satisfy 0 < eps <= 1",
        ));
    }
    if eps.cmp_rat(&one) == Ordering::Equal {
        return Ok(one);
    }
    let inv = eps.inv()?;
    let syn_a = BigRat::from_u128(123, 40)?;
    let syn_b = BigRat::from_u128(43, 50)?;
    let val = syn_a.mul(&log2_upper(&inv, 48)).add(&syn_b);
    if val.cmp_rat(&one) == Ordering::Less {
        Ok(one)
    } else {
        Ok(val)
    }
}

/// Fixed-size `Copy` 64-character lowercase SHA-256 hex digest (ZERO heap allocation, ZERO floats).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Sha256Hex([u8; 64]);

impl Sha256Hex {
    pub fn parse(s: &str) -> Result<Self, Refusal> {
        let b = s.as_bytes();
        if b.len() != 64 || !b.iter().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) {
            return Err(Refusal::new(
                "E:rot-pricing-sha256",
                RefusalClass::Rejection,
                format!("expected 64 lowercase hex characters for bundle_sha256, got {s:?}"),
            ));
        }
        let mut arr = [0u8; 64];
        arr.copy_from_slice(b);
        Ok(Self(arr))
    }

    pub fn as_str(&self) -> &str {
        std::str::from_utf8(&self.0).expect("Sha256Hex contains validated ASCII hex")
    }
}

impl std::fmt::Debug for Sha256Hex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Sha256Hex({:?})", self.as_str())
    }
}

impl std::fmt::Display for Sha256Hex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl PartialEq<&str> for Sha256Hex {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl Serialize for Sha256Hex {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for Sha256Hex {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let s = String::deserialize(deserializer)?;
        Self::parse(&s).map_err(|r| serde::de::Error::custom(r.reason))
    }
}

/// Maximum number of explicit reduced turn denominators in `PerTurnExactAngle` (bounded ingress).
pub const MAX_TURN_DENOMINATORS: usize = 64;

/// Bounded `Copy` list of positive reduced turn denominators (`1..=64` entries, all `>= 1`).
/// Serializes and deserializes identically to a JSON `Vec<u64>` while keeping `RotationPricingMode: Copy`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TurnDenominators {
    len: u8,
    items: [u64; MAX_TURN_DENOMINATORS],
}

impl TurnDenominators {
    pub fn from_slice(xs: &[u64]) -> Result<Self, Refusal> {
        if xs.is_empty() || xs.len() > MAX_TURN_DENOMINATORS {
            return Err(Refusal::new(
                "E:rot-pricing-turn-den",
                RefusalClass::Rejection,
                format!(
                    "turn_denominators length {} outside 1..={MAX_TURN_DENOMINATORS}",
                    xs.len()
                ),
            ));
        }
        if xs.iter().any(|&d| d == 0) {
            return Err(Refusal::new(
                "E:rot-pricing-turn-den",
                RefusalClass::Rejection,
                "every turn denominator must be >= 1",
            ));
        }
        let mut items = [0u64; MAX_TURN_DENOMINATORS];
        items[..xs.len()].copy_from_slice(xs);
        Ok(Self {
            len: xs.len() as u8,
            items,
        })
    }

    pub fn as_slice(&self) -> &[u64] {
        &self.items[..self.len as usize]
    }

    pub fn len(&self) -> usize {
        self.len as usize
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn to_vec(&self) -> Vec<u64> {
        self.as_slice().to_vec()
    }
}

impl std::fmt::Debug for TurnDenominators {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.as_slice().iter()).finish()
    }
}

impl Serialize for TurnDenominators {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.len()))?;
        for &d in self.as_slice() {
            seq.serialize_element(&d)?;
        }
        seq.end()
    }
}

impl<'de> Deserialize<'de> for TurnDenominators {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let v = Vec::<u64>::deserialize(deserializer)?;
        Self::from_slice(&v).map_err(|r| serde::de::Error::custom(r.reason))
    }
}

/// Unified 7-regime rotation-synthesis pricing selector.
///
/// Uses a strict custom `Deserialize` backed by a `#[serde(deny_unknown_fields)]`
/// wire struct so extra keys on unit or struct variants (e.g. `{"mode":"ross_selinger_fit","evil":1}`
/// or cross-variant fields like `{"mode":"ross_selinger_fit","catalyst_bits":32}`) are ALWAYS refused
/// with an `"unknown field"` error (closing Serde's internally-tagged unit-variant bypass).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum RotationPricingMode {
    /// Certified Clifford+T word length (from `native_words` / `klmpp-synth`) -> `CostBasis::Exact`.
    ExactCertifiedWords { exact_t_per_rot: u64 },
    /// Constructive Ross–Selinger / gridsynth upper bound `4 * ceil(log2(1/eps)) + 10` -> `CostBasis::Bound`.
    ConstructiveBound4Log10,
    /// Rational Ross–Selinger scaling `max(1, 3.075 * log2_upper(1/eps, 48) + 0.86)` -> `CostBasis::Fit`.
    RossSelingerFit,
    /// Unpriced pass-through (does NOT clobber `t_arith`'s `EXACT`/`BOUND` basis!) -> `None`.
    DeferredUnpriced,
    /// `forshor.pp-class-bundle/v1` sampled angle-class pricing -> `CostBasis::Fit` (`S4/FIT`).
    PpClassBundleV1 {
        bundle_sha256: Sha256Hex,
        angle_classes: u64,
        mean_t_per_rot_milli: u64,
    },
    /// Mixed-rounding B1 ConstKickback catalyst synthesis -> `CostBasis::Bound` (`S4/BOUND`).
    /// Requires mandatory `fresh_rng: true` (stale RNG refused fail-closed with `E:seed-not-fresh`).
    MixedRoundingB1 {
        precision_bits: u64,
        catalyst_bits: u64,
        fresh_rng: bool,
    },
    /// Exact per-turn angle-aware pricing:
    /// exact `0` T for Clifford (`d in {1, 2, 4}`), exact `1` T for `T`/`T†` (`d == 8`),
    /// Ross–Selinger rational fit for non-Clifford+T turns (`CostBasis::Model` capped at `S2`).
    PerTurnExactAngle {
        turn_denominators: TurnDenominators,
    },
}

fn deserialize_present<'de, T, D>(deserializer: D) -> Result<Option<Option<T>>, D::Error>
where
    T: Deserialize<'de>,
    D: serde::Deserializer<'de>,
{
    Option::<T>::deserialize(deserializer).map(Some)
}

fn require_present<T, E: serde::de::Error>(
    field: Option<Option<T>>,
    name: &'static str,
) -> Result<T, E> {
    match field {
        Some(Some(v)) => Ok(v),
        Some(None) => Err(E::invalid_type(serde::de::Unexpected::Unit, &name)),
        None => Err(E::missing_field(name)),
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RotationPricingModeWire {
    mode: String,
    #[serde(default, deserialize_with = "deserialize_present")]
    exact_t_per_rot: Option<Option<u64>>,
    #[serde(default, deserialize_with = "deserialize_present")]
    catalyst_bits: Option<Option<u64>>,
    #[serde(default, deserialize_with = "deserialize_present")]
    bundle_sha256: Option<Option<String>>,
    #[serde(default, deserialize_with = "deserialize_present")]
    angle_classes: Option<Option<u64>>,
    #[serde(default, deserialize_with = "deserialize_present")]
    mean_t_per_rot_milli: Option<Option<u64>>,
    #[serde(default, deserialize_with = "deserialize_present")]
    precision_bits: Option<Option<u64>>,
    #[serde(default, deserialize_with = "deserialize_present")]
    fresh_rng: Option<Option<bool>>,
    #[serde(default, deserialize_with = "deserialize_present")]
    turn_denominators: Option<Option<Vec<u64>>>,
}

impl RotationPricingModeWire {
    fn reject_unexpected<E: serde::de::Error>(&self, allowed: &'static [&'static str]) -> Result<(), E> {
        let checks: [(&'static str, bool); 8] = [
            ("exact_t_per_rot", self.exact_t_per_rot.is_some()),
            ("catalyst_bits", self.catalyst_bits.is_some()),
            ("bundle_sha256", self.bundle_sha256.is_some()),
            ("angle_classes", self.angle_classes.is_some()),
            ("mean_t_per_rot_milli", self.mean_t_per_rot_milli.is_some()),
            ("precision_bits", self.precision_bits.is_some()),
            ("fresh_rng", self.fresh_rng.is_some()),
            ("turn_denominators", self.turn_denominators.is_some()),
        ];
        for (name, present) in checks {
            if present && !allowed.contains(&name) {
                return Err(E::unknown_field(name, allowed));
            }
        }
        Ok(())
    }
}

impl<'de> Deserialize<'de> for RotationPricingMode {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let wire = RotationPricingModeWire::deserialize(deserializer)?;
        match wire.mode.as_str() {
            "exact_certified_words" => {
                wire.reject_unexpected::<D::Error>(&["mode", "exact_t_per_rot"])?;
                let exact_t_per_rot =
                    require_present::<u64, D::Error>(wire.exact_t_per_rot, "exact_t_per_rot")?;
                Ok(Self::ExactCertifiedWords { exact_t_per_rot })
            }
            "constructive_bound4_log10" => {
                wire.reject_unexpected::<D::Error>(&["mode"])?;
                Ok(Self::ConstructiveBound4Log10)
            }
            "ross_selinger_fit" => {
                wire.reject_unexpected::<D::Error>(&["mode"])?;
                Ok(Self::RossSelingerFit)
            }
            "deferred_unpriced" => {
                wire.reject_unexpected::<D::Error>(&["mode"])?;
                Ok(Self::DeferredUnpriced)
            }
            "pp_class_bundle_v1" => {
                wire.reject_unexpected::<D::Error>(&[
                    "mode",
                    "bundle_sha256",
                    "angle_classes",
                    "mean_t_per_rot_milli",
                ])?;
                let sha_s =
                    require_present::<String, D::Error>(wire.bundle_sha256, "bundle_sha256")?;
                let bundle_sha256 =
                    Sha256Hex::parse(&sha_s).map_err(|r| serde::de::Error::custom(r.reason))?;
                let angle_classes =
                    require_present::<u64, D::Error>(wire.angle_classes, "angle_classes")?;
                let mean_t_per_rot_milli = require_present::<u64, D::Error>(
                    wire.mean_t_per_rot_milli,
                    "mean_t_per_rot_milli",
                )?;
                Ok(Self::PpClassBundleV1 {
                    bundle_sha256,
                    angle_classes,
                    mean_t_per_rot_milli,
                })
            }
            "mixed_rounding_b1" => {
                wire.reject_unexpected::<D::Error>(&[
                    "mode",
                    "precision_bits",
                    "catalyst_bits",
                    "fresh_rng",
                ])?;
                let precision_bits =
                    require_present::<u64, D::Error>(wire.precision_bits, "precision_bits")?;
                let catalyst_bits =
                    require_present::<u64, D::Error>(wire.catalyst_bits, "catalyst_bits")?;
                let fresh_rng =
                    require_present::<bool, D::Error>(wire.fresh_rng, "fresh_rng")?;
                Ok(Self::MixedRoundingB1 {
                    precision_bits,
                    catalyst_bits,
                    fresh_rng,
                })
            }
            "per_turn_exact_angle" => {
                wire.reject_unexpected::<D::Error>(&["mode", "turn_denominators"])?;
                let raw_dens = require_present::<Vec<u64>, D::Error>(
                    wire.turn_denominators,
                    "turn_denominators",
                )?;
                let turn_denominators = TurnDenominators::from_slice(&raw_dens)
                    .map_err(|r| serde::de::Error::custom(r.reason))?;
                Ok(Self::PerTurnExactAngle { turn_denominators })
            }
            other => Err(serde::de::Error::unknown_variant(
                other,
                &[
                    "exact_certified_words",
                    "constructive_bound4_log10",
                    "ross_selinger_fit",
                    "deferred_unpriced",
                    "pp_class_bundle_v1",
                    "mixed_rounding_b1",
                    "per_turn_exact_angle",
                ],
            )),
        }
    }
}

/// Certified pinned `forshor.pp-class-bundle/v1` digests.
/// Any external or unpinned `bundle_sha256` (e.g. `"0000...0000"`) is refused with
/// `E:unpinned-rotation-bundle` rather than admitted at `S4`/`S5`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApprovedPpClassBundle {
    pub bundle_sha256: &'static str,
    pub angle_classes: u64,
    pub certified_mean_t_per_rot_milli: u64,
    pub max_certified_k_bits: u64,
}

pub const APPROVED_PP_CLASS_BUNDLES: &[ApprovedPpClassBundle] = &[ApprovedPpClassBundle {
    bundle_sha256: "a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4",
    angle_classes: 22,
    certified_mean_t_per_rot_milli: 24_332,
    max_certified_k_bits: 40,
}];

/// Look up a certified `forshor.pp-class-bundle/v1` digest in the pinned registry.
pub fn lookup_approved_pp_class_bundle(sha: &str) -> Option<&'static ApprovedPpClassBundle> {
    APPROVED_PP_CLASS_BUNDLES
        .iter()
        .find(|entry| entry.bundle_sha256 == sha)
}

/// Exact integer information-theoretic / KLMPP floor on `mean_t_per_rot_milli` for a
/// phase-polynomial angle-class bundle at `k_bits = ceil(log2(1/eps))` bits of precision:
/// `max(1000, 500 * k_bits)` milli-T/rot, forbidding `1.0` T/rot spoofing at deep `eps`.
pub fn certified_pp_bundle_lower_bound_milli(k_bits: u64) -> u64 {
    k_bits.saturating_mul(500).max(1_000)
}

impl RotationPricingMode {
    /// Honest maximum assurance grade admitted by this rotation-pricing mode (anti-promotion!).
    pub fn max_assurance_grade(self, basis: Option<CostBasis>) -> AssuranceGrade {
        let from_mode = match self {
            Self::ConstructiveBound4Log10 | Self::RossSelingerFit => AssuranceGrade::S5,
            // Unpinned caller-supplied `exact_t_per_rot` without an attached word-bundle
            // SHA-256 is capped at S4 (in addition to enforcing `E:rot-pricing-rate-floor`).
            Self::ExactCertifiedWords { .. } => AssuranceGrade::S4,
            // Unpriced rotations must never promote above S2.
            Self::DeferredUnpriced => AssuranceGrade::S2,
            Self::MixedRoundingB1 { .. } => AssuranceGrade::S4,
            Self::PpClassBundleV1 { bundle_sha256, .. } => {
                if lookup_approved_pp_class_bundle(bundle_sha256.as_str()).is_some() {
                    AssuranceGrade::S4
                } else {
                    AssuranceGrade::S2
                }
            }
            Self::PerTurnExactAngle { .. } => AssuranceGrade::S2,
        };
        match basis {
            Some(b) if b.rank() <= CostBasis::Empirical.rank() => from_mode.min(AssuranceGrade::S0),
            Some(CostBasis::Model) => from_mode.min(AssuranceGrade::S2),
            _ => from_mode,
        }
    }
}

/// Exact integer validation of feeder mode parameters (executed unconditionally, even when `rotations == 0`).
fn validate_mode_params(
    mode: RotationPricingMode,
    seed: &SeedPolicy,
    rotations: u128,
    eps_num: &BigUint,
    eps_den: &BigUint,
) -> Result<(), Refusal> {
    match mode {
        RotationPricingMode::ExactCertifiedWords { exact_t_per_rot } => {
            if rotations > 0 {
                if exact_t_per_rot == 0 {
                    return Err(Refusal::new(
                        "E:rot-pricing-zero-t",
                        RefusalClass::Rejection,
                        "ExactCertifiedWords cannot assign 0 T-gates per non-Clifford rotation when rotations > 0",
                    ));
                }
                // Enforce exact integer information-theoretic / KLMPP lower bound
                // `exact_t_per_rot * 1000 >= certified_pp_bundle_lower_bound_milli(k_bits)`.
                let k_bits = ceil_log2_inv(eps_num, eps_den)?;
                let floor_milli = certified_pp_bundle_lower_bound_milli(k_bits);
                let actual_milli = (exact_t_per_rot as u128).saturating_mul(1_000);
                if actual_milli < (floor_milli as u128) {
                    return Err(Refusal::new(
                        "E:rot-pricing-rate-floor",
                        RefusalClass::Rejection,
                        format!(
                            "exact_certified_words exact_t_per_rot={exact_t_per_rot} violates KLMPP/info-theoretic floor ({floor_milli} milli-T/rot at k={k_bits} bits)"
                        ),
                    ));
                }
            }
        }
        RotationPricingMode::PpClassBundleV1 {
            bundle_sha256,
            angle_classes,
            mean_t_per_rot_milli,
        } => {
            let Some(pinned) = lookup_approved_pp_class_bundle(bundle_sha256.as_str()) else {
                return Err(Refusal::new(
                    "E:unpinned-rotation-bundle",
                    RefusalClass::Rejection,
                    format!(
                        "pp_class_bundle_v1 bundle_sha256={} is not in APPROVED_PP_CLASS_BUNDLES",
                        bundle_sha256.as_str()
                    ),
                ));
            };
            if !(1..=65_536).contains(&angle_classes) || angle_classes != pinned.angle_classes {
                return Err(Refusal::new(
                    "E:pp-bundle-classes",
                    RefusalClass::Rejection,
                    format!(
                        "pp_class_bundle_v1 angle_classes={angle_classes} does not match pinned bundle ({})",
                        pinned.angle_classes
                    ),
                ));
            }
            let k_bits = ceil_log2_inv(eps_num, eps_den)?;
            if k_bits > pinned.max_certified_k_bits {
                return Err(Refusal::new(
                    "E:pp-bundle-domain",
                    RefusalClass::Rejection,
                    format!(
                        "pp_class_bundle_v1 requested precision k={k_bits} bits exceeds pinned bundle certified ceiling {} bits",
                        pinned.max_certified_k_bits
                    ),
                ));
            }
            let floor_milli = pinned
                .certified_mean_t_per_rot_milli
                .max(certified_pp_bundle_lower_bound_milli(k_bits));
            if mean_t_per_rot_milli < floor_milli || mean_t_per_rot_milli > 10_000_000 {
                return Err(Refusal::new(
                    "E:pp-bundle-rate",
                    RefusalClass::Rejection,
                    format!(
                        "pp_class_bundle_v1 mean_t_per_rot_milli={mean_t_per_rot_milli} outside certified [{floor_milli}, 10000000]"
                    ),
                ));
            }
        }
        RotationPricingMode::MixedRoundingB1 {
            precision_bits,
            catalyst_bits,
            fresh_rng,
        } => {
            match seed {
                SeedPolicy::FreshPerSiteShot if !fresh_rng => {
                    return Err(Refusal::new(
                        "E:seed-not-fresh",
                        RefusalClass::Rejection,
                        "mixed_rounding_b1 requires fresh_rng=true (independent per-shot randomness; correlated seed lottery refused)",
                    ));
                }
                SeedPolicy::Fixed { .. } if fresh_rng => {
                    return Err(Refusal::new(
                        "E:seed-policy-conflict",
                        RefusalClass::Rejection,
                        "mixed_rounding_b1 declares fresh_rng=true under a fixed seed; a fixed seed is not a fresh draw",
                    ));
                }
                _ => {}
            }
            if !(4..=64).contains(&catalyst_bits) {
                return Err(Refusal::new(
                    "E:mixed-rounding-catalyst",
                    RefusalClass::Rejection,
                    format!("mixed_rounding_b1 catalyst_bits={catalyst_bits} outside 4..=64"),
                ));
            }
            if precision_bits < 2 || precision_bits > catalyst_bits {
                return Err(Refusal::new(
                    "E:mixed-rounding-precision",
                    RefusalClass::Rejection,
                    format!(
                        "mixed_rounding_b1 precision_bits={precision_bits} must be in 2..={catalyst_bits}"
                    ),
                ));
            }
            // Fresh draws: quadratic mixed-rounding diamond bound pi^2 / (2 * 2^(2*p)) < 5 / 2^(2*p) < eps
            // (equality is refused).
            // Fixed seed: the linear deterministic bound pi / 2^p < eps. Checked STRICTLY on
            // `precision_bits` (NEVER decoupled via `catalyst_bits`!).
            let (bound_num, bound_den) = rounding_bound_per_site(seed, true, precision_bits);
            if !bound_within_eps(&bound_num, &bound_den, eps_num, eps_den, true) {
                if seed.is_fresh() {
                    return Err(Refusal::new(
                        "E:mixed-rounding-eps",
                        RefusalClass::Rejection,
                        format!(
                            "mixed_rounding_b1 precision_bits={precision_bits} violates quadratic error bound 5/2^(2p) < eps"
                        ),
                    ));
                }
                let r = rotations.max(1);
                let total = BigRat::from_biguints(bound_num * BigUint::from(r), bound_den)?;
                let pool = BigRat::from_biguints(eps_num * BigUint::from(r), eps_den.clone())?;
                return Err(Refusal::new(
                    "seed_not_fresh",
                    RefusalClass::Rejection,
                    format!(
                        "a fixed seed is priced at its deterministic bound: the deterministic total {} \
                         ({r} sites x pi/2^{precision_bits}) is not strictly below the pool {} ({r} sites x eps); \
                         fresh per-site draws would be charged 5/2^(2p) per site",
                        total.to_decimal_string(6),
                        pool.to_decimal_string(6)
                    ),
                ));
            }
        }
        RotationPricingMode::PerTurnExactAngle { turn_denominators } => {
            if turn_denominators.is_empty()
                || turn_denominators.len() > MAX_TURN_DENOMINATORS
                || turn_denominators.as_slice().iter().any(|&d| d == 0)
            {
                return Err(Refusal::new(
                    "E:rot-pricing-turn-den",
                    RefusalClass::Rejection,
                    "per_turn_exact_angle requires 1..=64 positive turn denominators",
                ));
            }
            if rotations > 0 && (turn_denominators.len() as u128) != rotations {
                return Err(Refusal::new(
                    "E:rot-pricing-turn-coverage",
                    RefusalClass::Rejection,
                    format!(
                        "per_turn_exact_angle requires exact 1-to-1 turn_denominators coverage (got {} denominators for {rotations} rotations)",
                        turn_denominators.len()
                    ),
                ));
            }
            if rotations > 0
                && turn_denominators
                    .as_slice()
                    .iter()
                    .all(|&d| matches!(d, 1 | 2 | 4))
            {
                return Err(Refusal::new(
                    "E:rot-pricing-zero-t",
                    RefusalClass::Rejection,
                    "per_turn_exact_angle cannot assign 0 T-gates to non-Clifford rotations (all turn_denominators in {1, 2, 4})",
                ));
            }
        }
        RotationPricingMode::ConstructiveBound4Log10
        | RotationPricingMode::RossSelingerFit
        | RotationPricingMode::DeferredUnpriced => {}
    }
    Ok(())
}

/// The kind of rotation gate placed under a control.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlledKind {
    /// Controlled `Rz(theta)`: `Rz(theta/2) CNOT Rz(-theta/2) CNOT`.
    Rz,
    /// Controlled phase: `Rz(theta/2)` on each wire, then `CNOT Rz(-theta/2) CNOT`.
    Phase,
}

/// What `n` controlled rotations cost as the circuits actually built: synthesized
/// words, CNOTs, and one synthesis-error item per word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ControlledRotationBill {
    pub words: u128,
    pub error_items: u128,
    pub cnots: u128,
}

/// Price `n` controlled rotations of `kind` as emitted. A word's recorded global
/// phase never lowers this bill: a controlled word is rebuilt, not reused.
pub fn controlled_rotation(
    kind: ControlledKind,
    n: u128,
) -> Result<ControlledRotationBill, Refusal> {
    let overflow = || {
        Refusal::new(
            "E:rot-pricing-overflow",
            RefusalClass::Rejection,
            "controlled rotation count overflows u128",
        )
    };
    let per = match kind {
        ControlledKind::Rz => 2,
        ControlledKind::Phase => 3,
    };
    let words = n.checked_mul(per).ok_or_else(overflow)?;
    Ok(ControlledRotationBill { words, error_items: words, cnots: n * 2 })
}

/// Float-free output of pricing `rotations` non-Clifford `R_z` gates at per-rotation error `eps`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RotationPriceResult {
    pub mode: RotationPricingMode,
    pub rotations: u128,
    pub per_rot_t_num: String,
    pub per_rot_t_den: String,
    pub total_t_num: String,
    pub total_t_den: String,
    pub total_t_ceil: u128,
    pub total_t_decimal: String,
    pub basis: Option<CostBasis>,
}

/// Price `rotations` single-qubit `R_z` rotations at per-rotation diamond error `eps = eps_num / eps_den`
/// using 100% exact integer / arbitrary-precision rational arithmetic (zero floats).
pub fn price_rotations(
    mode: RotationPricingMode,
    rotations: u128,
    eps_num: &BigUint,
    eps_den: &BigUint,
) -> Result<RotationPriceResult, Refusal> {
    price_rotations_sited_and_seeded(
        mode,
        &SeedPolicy::FreshPerSiteShot,
        rotations,
        eps_num,
        eps_den,
        None,
    )
}

/// [`price_rotations`] with the T of one catalytic site kick. `MixedRoundingB1` turns
/// every rotation into one site kick against its `catalyst_bits` catalyst; the site's
/// price is the kernel site law (`tariffs::load_free_site`), which this layer cannot
/// call, so the caller supplies it. Without it a mixed-rounding rotation has no price
/// and is refused.
pub fn price_rotations_sited(
    mode: RotationPricingMode,
    rotations: u128,
    eps_num: &BigUint,
    eps_den: &BigUint,
    site_t: Option<u64>,
) -> Result<RotationPriceResult, Refusal> {
    price_rotations_sited_and_seeded(
        mode,
        &SeedPolicy::FreshPerSiteShot,
        rotations,
        eps_num,
        eps_den,
        site_t,
    )
}

/// [`price_rotations`] under a declared [`SeedPolicy`]. The T count is the circuit's and does
/// not depend on the seed; the seed only decides which rounding bound must fit `eps`
/// (`mixed_rounding_b1`: quadratic for fresh per-site draws, linear for a fixed seed). Every other
/// mode synthesizes deterministically and prices identically under either policy.
pub fn price_rotations_seeded(
    mode: RotationPricingMode,
    seed: &SeedPolicy,
    rotations: u128,
    eps_num: &BigUint,
    eps_den: &BigUint,
) -> Result<RotationPriceResult, Refusal> {
    let default_site_t = match mode {
        RotationPricingMode::MixedRoundingB1 { catalyst_bits, .. } => {
            u64::from(catalyst_bits).checked_mul(4)
        }
        _ => None,
    };
    price_rotations_sited_and_seeded(mode, seed, rotations, eps_num, eps_den, default_site_t)
}

fn price_rotations_sited_and_seeded(
    mode: RotationPricingMode,
    seed: &SeedPolicy,
    rotations: u128,
    eps_num: &BigUint,
    eps_den: &BigUint,
    site_t: Option<u64>,
) -> Result<RotationPriceResult, Refusal> {
    // Always validate 0 < eps_num <= eps_den unconditionally (even when rotations == 0).
    if eps_num.is_zero() || eps_den.is_zero() || eps_num > eps_den {
        return Err(Refusal::new(
            "E:rot-pricing-eps",
            RefusalClass::Rejection,
            "rotation epsilon must satisfy 0 < eps_num <= eps_den",
        ));
    }
    validate_mode_params(mode, seed, rotations, eps_num, eps_den)?;
    if rotations == 0 {
        return Ok(RotationPriceResult {
            mode,
            rotations: 0,
            per_rot_t_num: "0".to_string(),
            per_rot_t_den: "1".to_string(),
            total_t_num: "0".to_string(),
            total_t_den: "1".to_string(),
            total_t_ceil: 0,
            total_t_decimal: "0.000000".to_string(),
            basis: match mode {
                RotationPricingMode::DeferredUnpriced => None,
                _ => Some(CostBasis::Exact),
            },
        });
    }
    match mode {
        RotationPricingMode::DeferredUnpriced => Ok(RotationPriceResult {
            mode,
            rotations,
            per_rot_t_num: "0".to_string(),
            per_rot_t_den: "1".to_string(),
            total_t_num: "0".to_string(),
            total_t_den: "1".to_string(),
            total_t_ceil: 0,
            total_t_decimal: "UNPRICED".to_string(),
            basis: None,
        }),
        RotationPricingMode::ExactCertifiedWords { exact_t_per_rot } => {
            let total = rotations.checked_mul(exact_t_per_rot as u128).ok_or_else(|| {
                Refusal::new(
                    "E:rot-pricing-overflow",
                    RefusalClass::Limit,
                    "exact rotation T-count overflow",
                )
            })?;
            Ok(RotationPriceResult {
                mode,
                rotations,
                per_rot_t_num: exact_t_per_rot.to_string(),
                per_rot_t_den: "1".to_string(),
                total_t_num: total.to_string(),
                total_t_den: "1".to_string(),
                total_t_ceil: total,
                total_t_decimal: format!("{total}.000000"),
                basis: Some(CostBasis::Exact),
            })
        }
        RotationPricingMode::ConstructiveBound4Log10 => {
            let per_rot = constructive_bound_t_per_rot(eps_num, eps_den)?;
            let total = rotations.checked_mul(per_rot).ok_or_else(|| {
                Refusal::new(
                    "E:rot-pricing-overflow",
                    RefusalClass::Limit,
                    "constructive bound total T overflow",
                )
            })?;
            Ok(RotationPriceResult {
                mode,
                rotations,
                per_rot_t_num: per_rot.to_string(),
                per_rot_t_den: "1".to_string(),
                total_t_num: total.to_string(),
                total_t_den: "1".to_string(),
                total_t_ceil: total,
                total_t_decimal: format!("{total}.000000"),
                basis: Some(CostBasis::Bound),
            })
        }
        RotationPricingMode::RossSelingerFit => {
            let eps = BigRat::from_biguints(eps_num.clone(), eps_den.clone())?;
            let per = ross_selinger_t_per_rot(&eps)?;
            let tot = per.mul_u128(rotations);
            let tot_ceil = tot.ceil_u128()?;
            Ok(RotationPriceResult {
                mode,
                rotations,
                per_rot_t_num: per.num.to_string(),
                per_rot_t_den: per.den.to_string(),
                total_t_num: tot.num.to_string(),
                total_t_den: tot.den.to_string(),
                total_t_ceil: tot_ceil,
                total_t_decimal: tot.to_decimal_string(6),
                basis: Some(CostBasis::Fit),
            })
        }
        RotationPricingMode::PpClassBundleV1 {
            mean_t_per_rot_milli,
            ..
        } => {
            let per = BigRat::from_u128(mean_t_per_rot_milli as u128, 1_000)?;
            let tot = per.mul_u128(rotations);
            let tot_ceil = tot.ceil_u128()?;
            Ok(RotationPriceResult {
                mode,
                rotations,
                per_rot_t_num: per.num.to_string(),
                per_rot_t_den: per.den.to_string(),
                total_t_num: tot.num.to_string(),
                total_t_den: tot.den.to_string(),
                total_t_ceil: tot_ceil,
                total_t_decimal: tot.to_decimal_string(6),
                basis: Some(CostBasis::Fit),
            })
        }
        RotationPricingMode::MixedRoundingB1 {
            precision_bits: _,
            catalyst_bits,
            fresh_rng: _,
        } => {
            let k_bits = ceil_log2_inv(eps_num, eps_den)?;
            let per_int = u128::from(site_t.ok_or_else(|| {
                Refusal::new(
                    "E:rot-pricing-site-law",
                    RefusalClass::Limit,
                    "mixed_rounding_b1 rotations are site kicks: price them with the site law",
                )
            })?);
            let prep_t = ((catalyst_bits - 3) as u128)
                .checked_mul((k_bits as u128) * 4 + 10)
                .and_then(|v| v.checked_add(1))
                .ok_or_else(|| {
                    Refusal::new(
                        "E:rot-pricing-overflow",
                        RefusalClass::Limit,
                        "mixed_rounding_b1 preparation overflow",
                    )
                })?;
            let per = BigRat::from_u128(per_int, 1)?;
            let tot = per
                .mul_u128(rotations)
                .add(&BigRat::from_u128(prep_t, 1)?);
            let tot_ceil = tot.ceil_u128()?;
            Ok(RotationPriceResult {
                mode,
                rotations,
                per_rot_t_num: per.num.to_string(),
                per_rot_t_den: per.den.to_string(),
                total_t_num: tot.num.to_string(),
                total_t_den: tot.den.to_string(),
                total_t_ceil: tot_ceil,
                total_t_decimal: tot.to_decimal_string(6),
                basis: Some(CostBasis::Bound),
            })
        }
        RotationPricingMode::PerTurnExactAngle { turn_denominators } => {
            // Exact 1-to-1 coverage verified by `validate_mode_params` (`dens.len() == rotations`).
            // Caller-supplied uncertified turn denominators are capped honestly at `CostBasis::Model`
            // (max `S2`) so no caller can self-promote unverified turns to `S5/EXACT`.
            let dens = turn_denominators.as_slice();
            let l = dens.len() as u128;
            let mut exact_t_cnt = 0u128;
            let mut synth_cnt = 0u128;
            for &d in dens {
                if matches!(d, 1 | 2 | 4) {
                    // Exact Clifford (I / Z / S / S†): 0 T-gates, 0 synthesis error.
                } else if d == 8 {
                    // Exact T / T†: 1 T-gate, 0 synthesis error.
                    exact_t_cnt += 1;
                } else {
                    synth_cnt += 1;
                }
            }
            let tot = if synth_cnt == 0 {
                BigRat::from_u128(exact_t_cnt, 1)?
            } else {
                let eps = BigRat::from_biguints(eps_num.clone(), eps_den.clone())?;
                let rs = ross_selinger_t_per_rot(&eps)?;
                BigRat::from_u128(exact_t_cnt, 1)?.add(&rs.mul_u128(synth_cnt))
            };
            let per = tot.div_u128(l)?;
            let tot_ceil = tot.ceil_u128()?;
            Ok(RotationPriceResult {
                mode,
                rotations,
                per_rot_t_num: per.num.to_string(),
                per_rot_t_den: per.den.to_string(),
                total_t_num: tot.num.to_string(),
                total_t_den: tot.den.to_string(),
                total_t_ceil: tot_ceil,
                total_t_decimal: tot.to_decimal_string(6),
                basis: Some(CostBasis::Model),
            })
        }
    }
}

// ---------------------------------------------------------------- sampled-mean rotation table
//
// The one rotation price basis: the measured mean expected T per rotation of the pinned
// klmpp-fast panel, one row per (mode, k) at eps = 10^-k, every value an exact rational.
// The table is data (`sampled_mean_v1.json`, byte-identical to `data/synthesis/`, pinned in
// `data/synthesis/pin.json`); the panel edges come from the rows present, so a later table
// with finer rows extends the panel without code changes.
//
// Extension path: `sampled_mean_v2.json` (same schema, its own pin entry) will hold the v1 rows
// MERGED with the k = 16..60 rows as one file. The merge happens off-line in
// `tools/build_sampled_mean_table.py`, which writes the merged table; this module embeds that
// one file. `parse_sampled_mean_table` refuses a duplicate (mode, k), so a row present in both
// sources cannot enter twice.

/// Exact rational used by the sampled-mean lookup (swap point for a shared rational type).
type Rational = BigRat;

pub const SAMPLED_MEAN_SCHEMA: &str = "forshor.sampled_mean/v1";
pub const SAMPLED_MEAN_TABLE_JSON: &str = include_str!("sampled_mean_v1.json");

/// `pi < 314159265358979323846264338328 / 10^29`: the rational upper bound every deterministic
/// rounding bound uses.
pub fn pi_upper() -> (BigUint, BigUint) {
    (
        BigUint::from(314_159_265_358_979_323_846_264_338_328u128),
        BigUint::from(10u32).pow(29),
    )
}

/// Per-site rounding distance `(num, den)` of a `bits`-bit kickback.
///
/// Mixed rounding with fresh per-site draws averages the two neighbouring grid angles:
/// `pi^2 / (2 * 4^bits) < 5 / 4^bits`. Deterministic rounding, and mixed rounding whose draws
/// come from a fixed seed (every shot the same unitary; two sites reading one draw are
/// correlated), is charged the linear bound `pi / 2^bits`.
pub fn rounding_bound_per_site(seed: &SeedPolicy, mixed_rounding: bool, bits: u64) -> (BigUint, BigUint) {
    if mixed_rounding && seed.is_fresh() {
        (BigUint::from(5u32), BigUint::one() << ((2 * bits) as usize))
    } else {
        let (n, d) = pi_upper();
        (n, d << (bits as usize))
    }
}

/// `bound_num / bound_den <= eps_num / eps_den`, exactly.
/// `strict == false`: `bound <= eps` (the fresh-draw precision check, unchanged).
/// `strict == true`: `bound < eps`, the pool rule every fixed-seed decision uses.
fn bound_within_eps(
    bound_num: &BigUint,
    bound_den: &BigUint,
    eps_num: &BigUint,
    eps_den: &BigUint,
    strict: bool,
) -> bool {
    let lhs = bound_num * eps_den;
    let rhs = eps_num * bound_den;
    if strict {
        lhs < rhs
    } else {
        lhs <= rhs
    }
}

/// Rotation synthesis protocol whose sampled mean T is charged.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RotationMode {
    Direct,
    Fallback,
    Mixed,
    /// A rotation spent as one word of the frozen pool: priced by [`frozen_words_price`], never by
    /// the sampled table (which holds no rows for it, so [`sampled_mean_t`] refuses it).
    FrozenWords,
}

impl RotationMode {
    fn from_table(s: &str) -> Option<Self> {
        match s {
            "direct" => Some(Self::Direct),
            "fallback" => Some(Self::Fallback),
            "mixed" => Some(Self::Mixed),
            _ => None,
        }
    }
}

/// The price per rotation a site is charged.
///
/// `in_panel == true`: `row_eps` is the grid eps of the table row used and `mean_T` its sampled
/// mean. `in_panel == false` (the site eps is finer than every row of the mode): `row_eps` is the
/// site eps itself and `mean_T` is the constructive direct bound `4 * ceil(log2(1/eps)) + 10`
/// ([`constructive_bound_t_per_rot`]), an upper estimate, so a caller that ignores the flag still
/// never under-charges; the option built on it is not rankable.
#[allow(non_snake_case)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SampledMean {
    pub row_eps: Rational,
    pub mean_T: Rational,
    pub in_panel: bool,
}

impl SampledMean {
    /// Ranking reads the panel flag: a price below the measured panel is an upper estimate and does not rank.
    pub fn rankable(&self) -> bool {
        self.in_panel
    }
}

/// Class and sentence of the not-yet-rankable state (priced, unranked, waiting for the extended table).
pub const BELOW_PANEL_WAIT_CLASS: &str = "wait";
pub const BELOW_PANEL_WAIT_MESSAGE: &str = "Rejected for ranking: precision finer than 1e-15 is outside the measured rotation table; the row is priced as its receipt's basis says and ranks once the extended table lands. Fix: raise delta or wait for the extended table.";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SampledMeanRow {
    pub mode: RotationMode,
    pub k: u8,
    pub eps: Rational,
    pub mean_t: Rational,
}

#[allow(non_snake_case)]
#[derive(Deserialize)]
struct SampledMeanRowRaw {
    mode: String,
    k: u8,
    eps: String,
    mean_T: String,
    #[serde(default)]
    mean_T_lo: Option<String>,
}

#[derive(Deserialize)]
struct SampledMeanTableRaw {
    schema: String,
    n_angles: u32,
    rows: Vec<SampledMeanRowRaw>,
}

fn sampled_mean_refusal(reason: impl Into<String>) -> Refusal {
    Refusal::new("E:sampled-mean-table", RefusalClass::Rejection, reason)
}

/// Parse a canonical `"p/q"` rational string (decimal digits only, optional leading `-`).
pub(crate) fn parse_sampled_mean_ratio(s: &str) -> Result<Rational, Refusal> {
    let (n, d) = s.split_once('/').ok_or_else(|| {
        Refusal::new(
            "E:parse-rational",
            RefusalClass::Rejection,
            format!("rational {s:?} is not of the form p/q"),
        )
    })?;
    BigRat::parse_str_pair(n, d)
}

/// Parse and validate a sampled-mean table: schema, eps == 10^-k, unique (mode, k), positive means.
pub fn parse_sampled_mean_table(json: &str) -> Result<Vec<SampledMeanRow>, Refusal> {
    let raw: SampledMeanTableRaw = serde_json::from_str(json)
        .map_err(|e| sampled_mean_refusal(format!("unreadable sampled-mean table: {e}")))?;
    if raw.schema != SAMPLED_MEAN_SCHEMA {
        return Err(sampled_mean_refusal(format!("unknown table schema {:?}", raw.schema)));
    }
    if raw.n_angles == 0 {
        return Err(sampled_mean_refusal("sampled-mean table averages zero angles"));
    }
    let mut rows: Vec<SampledMeanRow> = Vec::with_capacity(raw.rows.len());
    for r in raw.rows {
        let mode = RotationMode::from_table(&r.mode)
            .ok_or_else(|| sampled_mean_refusal(format!("unknown rotation mode {:?}", r.mode)))?;
        let eps = parse_sampled_mean_ratio(&r.eps)?;
        let grid = BigRat::from_biguints(BigUint::one(), BigUint::from(10u32).pow(u32::from(r.k)))?;
        if eps != grid {
            return Err(sampled_mean_refusal(format!(
                "row ({:?}, k = {}) has eps {} instead of 10^-k",
                mode, r.k, r.eps
            )));
        }
        let mean_t = parse_sampled_mean_ratio(&r.mean_T)?;
        if !mean_t.is_positive() {
            return Err(sampled_mean_refusal(format!("row ({mode:?}, k = {}) has a non-positive mean", r.k)));
        }
        if mode != RotationMode::Direct {
            let lo = r.mean_T_lo.as_deref().ok_or_else(|| {
                sampled_mean_refusal(format!("row ({mode:?}, k = {}) lacks its certified lower end", r.k))
            })?;
            if parse_sampled_mean_ratio(lo)?.cmp_rat(&mean_t) == Ordering::Greater {
                return Err(sampled_mean_refusal(format!(
                    "row ({mode:?}, k = {}) has a lower end above its mean",
                    r.k
                )));
            }
        }
        if rows.iter().any(|x| x.mode == mode && x.k == r.k) {
            return Err(sampled_mean_refusal(format!("duplicate row ({mode:?}, k = {})", r.k)));
        }
        rows.push(SampledMeanRow { mode, k: r.k, eps, mean_t });
    }
    Ok(rows)
}

/// Grid rule over the given rows: the row with the largest grid eps <= the site eps (the finer
/// row, never the coarser). A site coarser than every row prices at the coarsest row; a site
/// finer than every row gets the constructive direct bound with `in_panel == false`.
pub fn lookup_sampled_mean(
    rows: &[SampledMeanRow],
    mode: RotationMode,
    eps: &Rational,
) -> Result<SampledMean, Refusal> {
    if !eps.is_positive() {
        return Err(sampled_mean_refusal("rotation precision must be positive"));
    }
    if !rows.iter().any(|r| r.mode == mode) {
        return Err(sampled_mean_refusal(format!("no sampled-mean rows for mode {mode:?}")));
    }
    let mut at_or_finer: Option<&SampledMeanRow> = None; // largest row eps <= site eps
    for r in rows.iter().filter(|r| r.mode == mode) {
        if r.eps.cmp_rat(eps) != Ordering::Greater
            && at_or_finer.map_or(true, |b| r.eps.cmp_rat(&b.eps) == Ordering::Greater)
        {
            at_or_finer = Some(r);
        }
    }
    Ok(match at_or_finer {
        Some(r) => SampledMean { row_eps: r.eps.clone(), mean_T: r.mean_t.clone(), in_panel: true },
        None => {
            let eps_num = eps.num.magnitude();
            let floor_den = BigUint::from(10u32).pow(DIRECT_FLOOR_DEN_EXP10);
            if eps_num * &floor_den < &eps.den * DIRECT_FLOOR_NUM {
                return Err(Refusal::new(
                    "E:direct-below-floor",
                    RefusalClass::Limit,
                    "per-rotation precision is finer than 1e-60",
                ));
            }
            let bound = constructive_bound_t_per_rot(eps_num, &eps.den).map_err(|_| {
                Refusal::new("E:cost-overflow", RefusalClass::Limit, "direct bound bit count overflow")
            })?;
            SampledMean { row_eps: eps.clone(), mean_T: BigRat::from_u128(bound, 1)?, in_panel: false }
        }
    })
}

fn sampled_mean_rows() -> Result<&'static [SampledMeanRow], Refusal> {
    static ROWS: std::sync::OnceLock<Result<Vec<SampledMeanRow>, Refusal>> = std::sync::OnceLock::new();
    ROWS.get_or_init(|| parse_sampled_mean_table(SAMPLED_MEAN_TABLE_JSON))
        .as_deref()
        .map_err(Clone::clone)
}

/// Sampled mean T per rotation for `mode` at site precision `eps`, from the pinned table.
pub fn sampled_mean_t(mode: RotationMode, eps: &Rational) -> Result<SampledMean, Refusal> {
    lookup_sampled_mean(sampled_mean_rows()?, mode, eps)
}

/// Price of one mixed-fallback site under its seed policy.
///
/// `share` is the site's error share `s` (operator-norm / half-diamond units, the ledger's unit).
/// `item` is the full certified distance the site adds to the exact ledger; `mean` is the
/// sampled-average T charged per site, read from the pinned table at `table_eps` for `priced_as`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeededSitePrice {
    pub seed_policy: SeedPolicy,
    pub priced_as: RotationMode,
    pub table_eps: Rational,
    pub mean: SampledMean,
    pub item: Rational,
}

impl SeededSitePrice {
    pub fn receipt(&self) -> serde_json::Value {
        let mut r = serde_json::json!({
            "seed_policy": self.seed_policy.name(),
            "priced_as": match self.priced_as {
                RotationMode::Direct => "direct",
                RotationMode::Fallback => "fallback",
                RotationMode::Mixed => "mixed",
                RotationMode::FrozenWords => "frozen_words",
            },
            "table_eps": rat_str(&self.table_eps),
            "mean_T": rat_str(&self.mean.mean_T),
            "in_panel": self.mean.in_panel,
            "item": rat_str(&self.item),
        });
        if let Some(c) = self.seed_policy.commitment_hex() {
            r["seed_commitment"] = serde_json::json!(c);
        }
        r
    }
}

fn rat_str(r: &Rational) -> String {
    format!("{}/{}", r.num, r.den)
}

/// Price one mixed-fallback site at share `s` (half-diamond ledger units).
///
/// Every table row is read at `eps_dia = 2s`, as v1.1.0 keys fallback and mixed_fallback rates by
/// the same `x = log2(1 / (2 * share))`.
/// * Fresh per-site draws: the mixed row at `eps_dia`; the item stays `s` (full certified
///   distance, no extra half for randomization).
/// * Fixed seed, `max_component_distance_dia` known: the same circuit (the mixed row at
///   `eps_dia`), and the item is the deterministic bound. `max_component_distance_dia` is the
///   table's certified DIAMOND distance of the worst component; the half-diamond ledger item is
///   `d / 2` (the same convention as item `s` for `eps_dia = 2s`). The caller passes the column
///   value of the row `eps_dia` rounds down to, unconverted; the halving happens here only.
/// * Fixed seed, no such row: the site is priced as `fallback` at the same share (the fallback row
///   at `eps_dia`, item `s`), and the receipt says so.
pub fn price_mixed_site(
    seed: &SeedPolicy,
    share: &Rational,
    max_component_distance_dia: Option<&Rational>,
) -> Result<SeededSitePrice, Refusal> {
    if !share.is_positive() {
        return Err(sampled_mean_refusal("a mixed site's share must be positive"));
    }
    let eps_dia = share.mul_u128(2);
    let (priced_as, item) = match (seed, max_component_distance_dia) {
        (SeedPolicy::FreshPerSiteShot, _) => (RotationMode::Mixed, share.clone()),
        (SeedPolicy::Fixed { .. }, Some(d)) => {
            if !d.is_positive() {
                return Err(sampled_mean_refusal("max_component_distance must be positive"));
            }
            (RotationMode::Mixed, d.div_u128(2)?)
        }
        (SeedPolicy::Fixed { .. }, None) => (RotationMode::Fallback, share.clone()),
    };
    let mean = sampled_mean_t(priced_as, &eps_dia)?;
    Ok(SeededSitePrice { seed_policy: *seed, priced_as, table_eps: eps_dia, mean, item })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn controlled_rotation_bills_two_words_two_items() {
        let b = controlled_rotation(ControlledKind::Rz, 7).unwrap();
        assert_eq!((b.words, b.error_items, b.cnots), (14, 14, 14));
        let b = controlled_rotation(ControlledKind::Phase, 7).unwrap();
        assert_eq!((b.words, b.error_items, b.cnots), (21, 21, 14));
        assert_eq!(controlled_rotation(ControlledKind::Rz, 0).unwrap().words, 0);
        assert!(controlled_rotation(ControlledKind::Phase, u128::MAX).is_err());
    }

    #[test]
    fn controlled_word_is_never_priced_as_one_word() {
        for n in 1..5u128 {
            for k in [ControlledKind::Rz, ControlledKind::Phase] {
                let b = controlled_rotation(k, n).unwrap();
                assert!(b.words >= 2 * n && b.error_items == b.words);
            }
        }
    }

    #[test]
    fn rotation_pricing_mode_rejects_unknown_fields_on_all_variants() {
        let valid_sha = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        // Valid round-trips for all 7 variants
        let cases = [
            (
                r#"{"mode":"ross_selinger_fit"}"#.to_string(),
                RotationPricingMode::RossSelingerFit,
            ),
            (
                r#"{"mode":"constructive_bound4_log10"}"#.to_string(),
                RotationPricingMode::ConstructiveBound4Log10,
            ),
            (
                r#"{"mode":"deferred_unpriced"}"#.to_string(),
                RotationPricingMode::DeferredUnpriced,
            ),
            (
                r#"{"mode":"exact_certified_words","exact_t_per_rot":140}"#.to_string(),
                RotationPricingMode::ExactCertifiedWords {
                    exact_t_per_rot: 140,
                },
            ),
            (
                format!(
                    r#"{{"mode":"pp_class_bundle_v1","bundle_sha256":"{valid_sha}","angle_classes":22,"mean_t_per_rot_milli":24332}}"#
                ),
                RotationPricingMode::PpClassBundleV1 {
                    bundle_sha256: Sha256Hex::parse(valid_sha).unwrap(),
                    angle_classes: 22,
                    mean_t_per_rot_milli: 24332,
                },
            ),
            (
                r#"{"mode":"mixed_rounding_b1","precision_bits":37,"catalyst_bits":37,"fresh_rng":true}"#.to_string(),
                RotationPricingMode::MixedRoundingB1 {
                    precision_bits: 37,
                    catalyst_bits: 37,
                    fresh_rng: true,
                },
            ),
            (
                r#"{"mode":"per_turn_exact_angle","turn_denominators":[1,2,4,8,16,32]}"#.to_string(),
                RotationPricingMode::PerTurnExactAngle {
                    turn_denominators: TurnDenominators::from_slice(&[1, 2, 4, 8, 16, 32]).unwrap(),
                },
            ),
        ];
        for (wire, expected) in cases {
            let parsed: RotationPricingMode = serde_json::from_str(&wire).expect(&wire);
            assert_eq!(parsed, expected);
            assert_eq!(serde_json::to_string(&parsed).unwrap(), wire);
        }

        // HIGH-01 regression: extra keys & cross-variant fields MUST fail with "unknown field" on ALL 7 variants!
        for bad in [
            r#"{"mode":"ross_selinger_fit","evil":1}"#,
            r#"{"mode":"constructive_bound4_log10","evil":1}"#,
            r#"{"mode":"deferred_unpriced","evil":1}"#,
            r#"{"mode":"ross_selinger_fit","exact_t_per_rot":10}"#,
            r#"{"mode":"ross_selinger_fit","catalyst_bits":40}"#,
            r#"{"mode":"constructive_bound4_log10","exact_t_per_rot":10}"#,
            r#"{"mode":"deferred_unpriced","exact_t_per_rot":10}"#,
            r#"{"mode":"exact_certified_words","exact_t_per_rot":140,"evil":1}"#,
            r#"{"mode":"pp_class_bundle_v1","bundle_sha256":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef","angle_classes":5,"mean_t_per_rot_milli":15000,"evil":1}"#,
            r#"{"mode":"pp_class_bundle_v1","bundle_sha256":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef","angle_classes":5,"mean_t_per_rot_milli":15000,"catalyst_bits":37}"#,
            r#"{"mode":"mixed_rounding_b1","precision_bits":37,"catalyst_bits":37,"fresh_rng":true,"evil":1}"#,
            r#"{"mode":"mixed_rounding_b1","precision_bits":37,"catalyst_bits":37,"fresh_rng":true,"angle_classes":5}"#,
            r#"{"mode":"ross_selinger_fit","fresh_rng":true}"#,
            r#"{"mode":"per_turn_exact_angle","turn_denominators":[4,8,16],"evil":1}"#,
            r#"{"mode":"per_turn_exact_angle","turn_denominators":[4,8,16],"catalyst_bits":40}"#,
        ] {
            let err = serde_json::from_str::<RotationPricingMode>(bad)
                .unwrap_err()
                .to_string();
            assert!(
                err.contains("unknown field"),
                "expected unknown field error for {bad}, got: {err}"
            );
        }

        // Missing required fields & malformed values
        for miss in [
            r#"{"mode":"exact_certified_words"}"#,
            r#"{"mode":"pp_class_bundle_v1","bundle_sha256":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef","angle_classes":5}"#,
            r#"{"mode":"mixed_rounding_b1","precision_bits":37}"#,
            r#"{"mode":"mixed_rounding_b1","precision_bits":37,"catalyst_bits":37}"#,
            r#"{"mode":"per_turn_exact_angle"}"#,
        ] {
            let err = serde_json::from_str::<RotationPricingMode>(miss)
                .unwrap_err()
                .to_string();
            assert!(err.contains("missing field"), "got: {err} for {miss}");
        }

        // Invalid bundle_sha256 & invalid turn_denominators rejected
        assert!(serde_json::from_str::<RotationPricingMode>(
            r#"{"mode":"pp_class_bundle_v1","bundle_sha256":"NOT_HEX","angle_classes":5,"mean_t_per_rot_milli":15000}"#
        ).is_err());
        assert!(serde_json::from_str::<RotationPricingMode>(
            r#"{"mode":"per_turn_exact_angle","turn_denominators":[]}"#
        ).is_err());
        assert!(serde_json::from_str::<RotationPricingMode>(
            r#"{"mode":"per_turn_exact_angle","turn_denominators":[4,0,8]}"#
        ).is_err());

        // Unknown mode variants
        assert!(serde_json::from_str::<RotationPricingMode>(r#"{"mode":"bogus"}"#).is_err());
        assert!(serde_json::from_str::<RotationPricingMode>(r#"{"mode":"unknown_synth_mode"}"#).is_err());
    }

    #[test]
    fn all_three_feeder_modes_pricing_and_negative_controls() {
        let one = BigUint::from(1u32);
        let eps_1e12 = BigUint::from(1_000_000_000_000u64);

        // 1. pp_class_bundle_v1 -> honest S4/FIT ceiling + invalid rate refused
        let sha = Sha256Hex::parse(
            "a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4",
        )
        .unwrap();
        let ppb = price_rotations(
            RotationPricingMode::PpClassBundleV1 {
                bundle_sha256: sha,
                angle_classes: 22,
                mean_t_per_rot_milli: 24_332,
            },
            1_000,
            &one,
            &eps_1e12,
        )
        .expect("pp bundle");
        assert_eq!(ppb.basis, Some(CostBasis::Fit));
        assert_eq!(ppb.total_t_ceil, 24_332);
        assert_eq!(
            price_rotations(
                RotationPricingMode::PpClassBundleV1 {
                    bundle_sha256: sha,
                    angle_classes: 22,
                    mean_t_per_rot_milli: 500,
                },
                100,
                &one,
                &eps_1e12,
            )
            .unwrap_err()
            .code,
            "E:pp-bundle-rate"
        );

        // 2. mixed_rounding_b1 -> quadratic bound S4/BOUND + too-small catalyst & stale RNG refused
        let mr24 = RotationPricingMode::MixedRoundingB1 {
            precision_bits: 24,
            catalyst_bits: 24,
            fresh_rng: true,
        };
        // The site's T is the caller's (the kernel site law); this layer only adds it up.
        let mr = price_rotations_sited(mr24, 1_000, &one, &eps_1e12, Some(77)).expect("mixed rounding b1");
        assert_eq!(mr.basis, Some(CostBasis::Bound));
        assert_eq!(mr.per_rot_t_num, "77");
        // Without the site law a mixed-rounding rotation has no price.
        assert_eq!(
            price_rotations(mr24, 1_000, &one, &eps_1e12).unwrap_err().code,
            "E:rot-pricing-site-law"
        );
        // fresh_rng=false MUST fail closed with E:seed-not-fresh.
        assert_eq!(
            price_rotations(
                RotationPricingMode::MixedRoundingB1 {
                    precision_bits: 24,
                    catalyst_bits: 24,
                    fresh_rng: false,
                },
                1_000,
                &one,
                &eps_1e12,
            )
            .unwrap_err()
            .code,
            "E:seed-not-fresh"
        );
        // 5 * 10^12 <= 2^48 (2.81e14) passes; b=18 -> 2^36 = 6.87e10 < 5e12 fails!
        assert_eq!(
            price_rotations(
                RotationPricingMode::MixedRoundingB1 {
                    precision_bits: 18,
                    catalyst_bits: 18,
                    fresh_rng: true,
                },
                1_000,
                &one,
                &eps_1e12,
            )
            .unwrap_err()
            .code,
            "E:mixed-rounding-eps"
        );

        // 3. per_turn_exact_angle: requires exact 1-to-1 coverage and honest S2/MODEL cap.
        let pt_exact = price_rotations(
            RotationPricingMode::PerTurnExactAngle {
                turn_denominators: TurnDenominators::from_slice(&[1, 2, 4, 8]).unwrap(),
            },
            4,
            &one,
            &eps_1e12,
        )
        .expect("per-turn exact 1-to-1 coverage");
        assert_eq!(pt_exact.basis, Some(CostBasis::Model));
        assert_eq!(pt_exact.total_t_ceil, 1); // 1 out of 4 turns is d=8 (1 T), 3 are 0 T!
        assert_eq!(
            RotationPricingMode::PerTurnExactAngle {
                turn_denominators: TurnDenominators::from_slice(&[1, 2, 4, 8]).unwrap(),
            }
            .max_assurance_grade(pt_exact.basis),
            AssuranceGrade::S2
        );

        let rs = price_rotations(RotationPricingMode::RossSelingerFit, 4, &one, &eps_1e12).unwrap();
        let pt_mixed = price_rotations(
            RotationPricingMode::PerTurnExactAngle {
                turn_denominators: TurnDenominators::from_slice(&[2, 8, 16, 4096]).unwrap(),
            },
            4,
            &one,
            &eps_1e12,
        )
        .expect("per-turn mixed 1-to-1");
        assert_eq!(pt_mixed.basis, Some(CostBasis::Model));
        assert!(pt_mixed.total_t_ceil < rs.total_t_ceil);
    }

    #[test]
    fn rotation_pricing_assurance_bypasses_refused() {
        let one = BigUint::from(1u32);
        let eps_2_42 = BigUint::from(1u64 << 42);

        // per_turn_exact_angle short list [1, 2, 4] over 3,028 AQFT rotations MUST fail closed.
        assert_eq!(
            price_rotations(
                RotationPricingMode::PerTurnExactAngle {
                    turn_denominators: TurnDenominators::from_slice(&[1, 2, 4]).unwrap(),
                },
                3_028,
                &one,
                &eps_2_42,
            )
            .unwrap_err()
            .code,
            "E:rot-pricing-turn-coverage"
        );
        // per_turn_exact_angle all-Clifford [1, 2, 4] even with len == rotations MUST fail closed.
        assert_eq!(
            price_rotations(
                RotationPricingMode::PerTurnExactAngle {
                    turn_denominators: TurnDenominators::from_slice(&[1, 2, 4]).unwrap(),
                },
                3,
                &one,
                &eps_2_42,
            )
            .unwrap_err()
            .code,
            "E:rot-pricing-zero-t"
        );

        // mixed_rounding_b1 precision_bits=1, catalyst_bits=64 at eps=2^-42 MUST fail closed.
        assert_eq!(
            price_rotations(
                RotationPricingMode::MixedRoundingB1 {
                    precision_bits: 1,
                    catalyst_bits: 64,
                    fresh_rng: true,
                },
                3_028,
                &one,
                &eps_2_42,
            )
            .unwrap_err()
            .code,
            "E:mixed-rounding-precision"
        );
        // mixed_rounding_b1 precision_bits=10, catalyst_bits=64 violates 5/2^(2p) < 2^-42.
        assert_eq!(
            price_rotations(
                RotationPricingMode::MixedRoundingB1 {
                    precision_bits: 10,
                    catalyst_bits: 64,
                    fresh_rng: true,
                },
                3_028,
                &one,
                &eps_2_42,
            )
            .unwrap_err()
            .code,
            "E:mixed-rounding-eps"
        );
        // Exactly at the boundary eps = 5/2^(2p) (p = 10) the bound is strict: refused.
        let boundary_mode = || RotationPricingMode::MixedRoundingB1 {
            precision_bits: 10,
            catalyst_bits: 64,
            fresh_rng: true,
        };
        let five = BigUint::from(5u32);
        let den_2_20 = BigUint::from(1u32) << 20usize;
        assert_eq!(
            price_rotations_sited(boundary_mode(), 3_028, &five, &den_2_20, Some(82))
                .unwrap_err()
                .code,
            "E:mixed-rounding-eps"
        );
        // One unit above the boundary (eps = (5 * 2^10 + 1) / 2^30) is accepted.
        let above_num = BigUint::from(5u32 * 1024 + 1);
        let den_2_30 = BigUint::from(1u32) << 30usize;
        price_rotations_sited(boundary_mode(), 3_028, &above_num, &den_2_30, Some(82))
            .expect("eps strictly above 5/2^(2p) accepted");
        // honest precision_bits=23, catalyst_bits=23, fresh_rng=true at eps=2^-42 passes with the
        // caller's site T per rotation, max S4.
        let mr_ok = price_rotations_sited(
            RotationPricingMode::MixedRoundingB1 {
                precision_bits: 23,
                catalyst_bits: 23,
                fresh_rng: true,
            },
            3_028,
            &one,
            &eps_2_42,
            Some(82),
        )
        .expect("honest mixed_rounding_b1");
        assert_eq!(mr_ok.per_rot_t_num, "82");
        assert_eq!(
            RotationPricingMode::MixedRoundingB1 {
                precision_bits: 23,
                catalyst_bits: 23,
                fresh_rng: true,
            }
            .max_assurance_grade(mr_ok.basis),
            AssuranceGrade::S4
        );

        // pp_class_bundle_v1 unpinned/zero digest at 1.0 T/rot MUST fail closed.
        let fake_sha = Sha256Hex::parse(
            "0000000000000000000000000000000000000000000000000000000000000000",
        )
        .unwrap();
        assert_eq!(
            price_rotations(
                RotationPricingMode::PpClassBundleV1 {
                    bundle_sha256: fake_sha,
                    angle_classes: 1,
                    mean_t_per_rot_milli: 1_000,
                },
                3_028,
                &one,
                &eps_2_42,
            )
            .unwrap_err()
            .code,
            "E:unpinned-rotation-bundle"
        );
        // pinned bundle exceeds its certified k=40 domain at eps=2^-42.
        let pinned_sha = Sha256Hex::parse(
            "a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4",
        )
        .unwrap();
        assert_eq!(
            price_rotations(
                RotationPricingMode::PpClassBundleV1 {
                    bundle_sha256: pinned_sha,
                    angle_classes: 22,
                    mean_t_per_rot_milli: 24_332,
                },
                3_028,
                &one,
                &eps_2_42,
            )
            .unwrap_err()
            .code,
            "E:pp-bundle-domain"
        );
        // pinned bundle at eps=10^-12 is capped strictly at S4 (never S5).
        assert_eq!(
            RotationPricingMode::PpClassBundleV1 {
                bundle_sha256: pinned_sha,
                angle_classes: 22,
                mean_t_per_rot_milli: 24_332,
            }
            .max_assurance_grade(Some(CostBasis::Fit)),
            AssuranceGrade::S4
        );
    }

    #[test]
    fn rotation_pricing_rate_floor_and_strict_null_regressions() {
        let one = BigUint::from(1u32);
        let eps_2_42 = BigUint::from(1u64 << 42);

        // exact_certified_words with exact_t_per_rot=1 at eps=2^-42 (k=42, floor=21 T/rot) MUST refuse.
        assert_eq!(
            price_rotations(
                RotationPricingMode::ExactCertifiedWords { exact_t_per_rot: 1 },
                3_028,
                &one,
                &eps_2_42,
            )
            .unwrap_err()
            .code,
            "E:rot-pricing-rate-floor"
        );
        // Realistic exact_t_per_rot=130 at eps=2^-42 succeeds, capped at S4 (unpinned)!
        let ecw_ok = price_rotations(
            RotationPricingMode::ExactCertifiedWords {
                exact_t_per_rot: 130,
            },
            3_028,
            &one,
            &eps_2_42,
        )
        .expect("realistic exact_certified_words");
        assert_eq!(ecw_ok.total_t_ceil, 3_028 * 130);
        assert_eq!(
            RotationPricingMode::ExactCertifiedWords {
                exact_t_per_rot: 130,
            }
            .max_assurance_grade(ecw_ok.basis),
            AssuranceGrade::S4
        );

        // DeferredUnpriced max_assurance_grade MUST be S2 (never S5).
        assert_eq!(
            RotationPricingMode::DeferredUnpriced.max_assurance_grade(None),
            AssuranceGrade::S2
        );
        assert_eq!(
            RotationPricingMode::DeferredUnpriced.max_assurance_grade(Some(CostBasis::Exact)),
            AssuranceGrade::S2
        );

        // cross-variant `null` fields MUST be refused with "unknown field".
        for bad_null in [
            r#"{"mode":"ross_selinger_fit","catalyst_bits":null}"#,
            r#"{"mode":"constructive_bound4_log10","exact_t_per_rot":null}"#,
            r#"{"mode":"deferred_unpriced","precision_bits":null}"#,
            r#"{"mode":"exact_certified_words","exact_t_per_rot":140,"catalyst_bits":null}"#,
            r#"{"mode":"mixed_rounding_b1","precision_bits":24,"catalyst_bits":24,"fresh_rng":true,"angle_classes":null}"#,
        ] {
            let err = serde_json::from_str::<RotationPricingMode>(bad_null)
                .unwrap_err()
                .to_string();
            assert!(
                err.contains("unknown field"),
                "expected unknown field for {bad_null}, got: {err}"
            );
        }
        // Allowed required field set to `null` MUST also fail!
        assert!(serde_json::from_str::<RotationPricingMode>(
            r#"{"mode":"exact_certified_words","exact_t_per_rot":null}"#
        )
        .is_err());
    }
}

#[cfg(test)]
mod sampled_mean_tests {
    use super::*;

    fn rat(s: &str) -> BigRat {
        parse_sampled_mean_ratio(s).expect("test rational")
    }

    fn pow10(k: u32) -> BigRat {
        BigRat::from_biguints(BigUint::one(), BigUint::from(10u32).pow(k)).unwrap()
    }

    fn table_row(mode: &str, k: u8) -> serde_json::Value {
        let t: serde_json::Value = serde_json::from_str(SAMPLED_MEAN_TABLE_JSON).unwrap();
        t["rows"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["mode"] == mode && r["k"] == k)
            .unwrap()
            .clone()
    }

    #[test]
    fn sampled_mean_direct_1e12_exact() {
        let got = sampled_mean_t(RotationMode::Direct, &pow10(12)).unwrap();
        assert_eq!(got.mean_T, rat("250685/2048"));
        assert_eq!(got.row_eps, pow10(12));
        assert!(got.in_panel);
        assert_eq!(got.mean_T.to_decimal_string(11), "122.40478515625");
    }

    #[test]
    fn sampled_mean_mixed_1e12_exact() {
        let got = sampled_mean_t(RotationMode::Mixed, &pow10(12)).unwrap();
        assert_eq!(got.mean_T, rat(table_row("mixed", 12)["mean_T"].as_str().unwrap()));
        assert_eq!(got.mean_T.to_decimal_string(10), "26.1179467074");
        assert!(got.in_panel);
    }

    #[test]
    fn sampled_mean_fallback_1e12_exact() {
        let got = sampled_mean_t(RotationMode::Fallback, &pow10(12)).unwrap();
        assert_eq!(got.mean_T, rat(table_row("fallback", 12)["mean_T"].as_str().unwrap()));
        assert_eq!(got.mean_T.to_decimal_string(10), "47.9682770782");
    }

    #[test]
    fn sampled_mean_grid_rounds_to_finer_row() {
        let cases = [(rat("28/100000000000000"), 13), (pow10(12), 12), (rat("5/1000000000000"), 12)];
        for mode in [RotationMode::Direct, RotationMode::Fallback, RotationMode::Mixed] {
            for (eps, k) in &cases {
                let got = sampled_mean_t(mode, eps).unwrap();
                assert_eq!(got.row_eps, pow10(*k), "{mode:?} eps {eps:?}");
                assert!(got.in_panel);
            }
        }
    }

    #[test]
    fn sampled_mean_out_of_panel_flags() {
        for mode in [RotationMode::Direct, RotationMode::Fallback, RotationMode::Mixed] {
            // finer than every row: the constructive direct bound 4*ceil(log2(1/eps)) + 10, never less,
            // and is flagged out of panel (unranked), never less than the finest row
            for (k, bits) in [(16u32, 54u128), (20, 67)] {
                let fine = sampled_mean_t(mode, &pow10(k)).unwrap();
                assert!(!fine.in_panel && !fine.rankable());
                assert_eq!(fine.row_eps, pow10(k));
                assert_eq!(fine.mean_T, BigRat::from_u128(4 * bits + 10, 1).unwrap());
                let ten = BigUint::from(10u32).pow(k);
                assert_eq!(
                    fine.mean_T,
                    BigRat::from_u128(constructive_bound_t_per_rot(&BigUint::one(), &ten).unwrap(), 1).unwrap()
                );
                let finest = sampled_mean_t(mode, &pow10(15)).unwrap();
                assert!(fine.mean_T.cmp_rat(&finest.mean_T) == Ordering::Greater);
            }
            let coarse = sampled_mean_t(mode, &rat("1/1000")).unwrap();
            assert!(coarse.in_panel);
            assert_eq!(coarse.row_eps, pow10(4));
            let edge = sampled_mean_t(mode, &pow10(15)).unwrap();
            assert!(edge.in_panel);
        }
    }

    #[test]
    fn mixed_k20_is_priced_unranked_and_k12_ranks() {
        let fine = sampled_mean_t(RotationMode::Mixed, &pow10(20)).unwrap();
        assert!(!fine.rankable());
        assert_eq!(fine.mean_T, BigRat::from_u128(4 * 67 + 10, 1).unwrap());
        assert!(sampled_mean_t(RotationMode::Mixed, &pow10(12)).unwrap().rankable());
        assert!(BELOW_PANEL_WAIT_MESSAGE.contains("Fix:") && BELOW_PANEL_WAIT_CLASS == "wait");
    }

    #[test]
    fn sampled_mean_panel_edge_derives_from_rows() {
        // A table with a k = 20 direct row keeps 1e-16 in panel; nothing is hard-coded to k <= 15.
        let json = r#"{"schema":"forshor.sampled_mean/v1","n_angles":2,"rows":[
            {"mode":"direct","k":4,"eps":"1/10000","mean_T":"83/2"},
            {"mode":"direct","k":20,"eps":"1/100000000000000000000","mean_T":"173/2"}]}"#;
        let rows = parse_sampled_mean_table(json).unwrap();
        let got = lookup_sampled_mean(&rows, RotationMode::Direct, &pow10(16)).unwrap();
        assert!(got.in_panel);
        assert_eq!(got.row_eps, pow10(20));
        assert_eq!(got.mean_T, rat("173/2"));
        assert!(!lookup_sampled_mean(&rows, RotationMode::Direct, &pow10(21)).unwrap().in_panel);
        assert!(lookup_sampled_mean(&rows, RotationMode::Mixed, &pow10(5)).is_err());
    }

    #[test]
    fn sampled_mean_table_shape_and_refusals() {
        let rows = parse_sampled_mean_table(SAMPLED_MEAN_TABLE_JSON).unwrap();
        assert_eq!(rows.len(), 36);
        assert!(sampled_mean_t(RotationMode::Direct, &BigRat::zero()).is_err());
        assert!(sampled_mean_t(RotationMode::Direct, &rat("-1/10")).is_err());
        let bad_eps = r#"{"schema":"forshor.sampled_mean/v1","n_angles":1,"rows":[
            {"mode":"direct","k":4,"eps":"1/1000","mean_T":"1/1"}]}"#;
        assert!(parse_sampled_mean_table(bad_eps).is_err());
        let dup = r#"{"schema":"forshor.sampled_mean/v1","n_angles":1,"rows":[
            {"mode":"direct","k":4,"eps":"1/10000","mean_T":"1/1"},
            {"mode":"direct","k":4,"eps":"1/10000","mean_T":"2/1"}]}"#;
        assert!(parse_sampled_mean_table(dup).is_err());
        let lo_above = r#"{"schema":"forshor.sampled_mean/v1","n_angles":1,"rows":[
            {"mode":"mixed","k":4,"eps":"1/10000","mean_T":"11/1","mean_T_lo":"12/1"}]}"#;
        assert!(parse_sampled_mean_table(lo_above).is_err());
        let lo_missing = r#"{"schema":"forshor.sampled_mean/v1","n_angles":1,"rows":[
            {"mode":"fallback","k":4,"eps":"1/10000","mean_T":"20/1"}]}"#;
        assert!(parse_sampled_mean_table(lo_missing).is_err());
        let lo_ok = r#"{"schema":"forshor.sampled_mean/v1","n_angles":1,"rows":[
            {"mode":"fallback","k":4,"eps":"1/10000","mean_T":"20/1","mean_T_lo":"20/1"}]}"#;
        assert!(parse_sampled_mean_table(lo_ok).is_ok());
        let wrong_schema = r#"{"schema":"other","n_angles":1,"rows":[]}"#;
        assert!(parse_sampled_mean_table(wrong_schema).is_err());
        let float_value = r#"{"schema":"forshor.sampled_mean/v1","n_angles":1,"rows":[
            {"mode":"direct","k":4,"eps":"1/10000","mean_T":"41.7"}]}"#;
        assert!(parse_sampled_mean_table(float_value).is_err());
    }

    #[test]
    fn sampled_mean_embedded_copy_matches_data_file() {
        // Only meaningful inside the workspace; a staged raw-rustc build has neither.
        let Some(dir) = option_env!("CARGO_MANIFEST_DIR") else { return };
        let path = std::path::Path::new(dir).join("../../data/synthesis/sampled_mean_v1.json");
        let Ok(on_disk) = std::fs::read_to_string(path) else { return };
        assert_eq!(on_disk, SAMPLED_MEAN_TABLE_JSON);
    }

    #[test]
    fn sampled_mean_no_f64_on_lookup() {
        let src = include_str!("rotation_pricing.rs");
        let banned = [concat!("f", "64"), concat!("f", "32"), concat!("as_", "f")];
        for (i, line) in src.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            for b in banned {
                // a float type or accessor, not an identifier that merely contains the letters
                let hit = code.match_indices(b).any(|(at, _)| {
                    let before = code[..at].chars().next_back();
                    !matches!(before, Some(c) if c.is_ascii_alphabetic() || c == '_')
                });
                assert!(!hit, "float token {b:?} on line {}", i + 1);
            }
        }
    }
}

// --- Frozen words ------------------------------------------------------------------------
//
// The Ross-Selinger readout and the catalyst preparation spend a fixed pool of pre-synthesised
// Clifford+T words, one per rotation exponent k = 2..=33 (the rotation by 2*pi/2^k). Each word
// is pinned data: its T count is the number of T gates in its pulse string, and its synthesis
// error is the exact operator-norm distance the pool was published with. This is the one place
// those words are priced; every consumer reads them here, through `RotationMode::FrozenWords`.

/// SHA-256 of the published word pool these entries were read from.
pub const FROZEN_WORD_POOL_SHA256: &str = "6ba13439056c45387a672f95e5d3718f1a343a78419783406c26d2c16540f3ba";

/// The smallest and largest rotation exponent the pool holds a word for.
pub const FROZEN_WORD_MIN_K: u64 = 2;
pub const FROZEN_WORD_MAX_K: u64 = 33;

/// One frozen word: its T count and its exact synthesis error, as a decimal fraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrozenWord {
    pub t: u64,
    pub error_num: &'static str,
    pub error_den: &'static str,
}

/// The pool, in order k = 2..=33.
pub const FROZEN_WORDS: [FrozenWord; 32] = [
    FrozenWord { t: 0, error_num: "25453051058539575038344632992258291108026873549438964014420685979081239", error_den: "1524291284333980581729295522359944485228807686848130444755447734192076044345588681699368214386470689042884243711624327585667956874652483059712" },
    FrozenWord { t: 1, error_num: "19521086575380355743778038392777354313732965581713494554000342750729741", error_den: "762145642166990290864647761179972242614403843424065222377723867096038022172794340849684107193235344521442121855812163792833978437326241529856" },
    FrozenWord { t: 132, error_num: "40736944841477549771000334365712239035397525107015296903296205165510953", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
    FrozenWord { t: 124, error_num: "14013620681662994803341359105565495024801677925959831530643216861038535", error_den: "121416805764108066932466369176469931665150427440758720078238275608681517825325531136" },
    FrozenWord { t: 126, error_num: "64693699118110058104833755672471837921809091381625756141531283323551973", error_den: "971334446112864535459730953411759453321203419526069760625906204869452142602604249088" },
    FrozenWord { t: 128, error_num: "40095340239034621347084954478802459673512520464261459248360267462250799", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
    FrozenWord { t: 130, error_num: "62849387853184660106124835398722079552363844731654762306828815625030803", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 128, error_num: "8446326775243637378971148554150786080267012035680716505911866515258291", error_den: "60708402882054033466233184588234965832575213720379360039119137804340758912662765568" },
    FrozenWord { t: 128, error_num: "43888777545888234056789462151282437431807332064210568513247150781296629", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 130, error_num: "13912980290234329935541333802968976901039778707921448279215936001377345", error_den: "121416805764108066932466369176469931665150427440758720078238275608681517825325531136" },
    FrozenWord { t: 130, error_num: "32616329020572562276579530371368153326135339208061970666927511219408343", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
    FrozenWord { t: 132, error_num: "16827453784424811650413937863142964870859362909812060671028992608169141", error_den: "121416805764108066932466369176469931665150427440758720078238275608681517825325531136" },
    FrozenWord { t: 130, error_num: "41856033758365301852901169211957603462048249044202109067676213409110873", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
    FrozenWord { t: 130, error_num: "14795884653730091798508028180918795014742864074012272150201420102780453", error_den: "121416805764108066932466369176469931665150427440758720078238275608681517825325531136" },
    FrozenWord { t: 130, error_num: "8377325994837632623284536915939761651036232060836741389244057538482073", error_den: "60708402882054033466233184588234965832575213720379360039119137804340758912662765568" },
    FrozenWord { t: 128, error_num: "97809222636601023083383044935403396834089720184919837191423013934315241", error_den: "1942668892225729070919461906823518906642406839052139521251812409738904285205208498176" },
    FrozenWord { t: 130, error_num: "37673587425023624192665800875310703601280509871458666720562714015805161", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 130, error_num: "58677066278348338391100568604515823600494042586808404434443663277366187", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 132, error_num: "40686759206682920922125346574382897714133470229722253736577221851903287", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
    FrozenWord { t: 126, error_num: "80492734589141097910468667358905259044917703952869931409241296019864097", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 132, error_num: "81276445205099590868535406905674737510215098462185587536913823232631123", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 130, error_num: "79593511726461727132512267127663186268667710238758926650195907902511883", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 130, error_num: "81698689907041610654571846063930949231856903187771574398886461834546093", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 126, error_num: "39384696355880831002614147377289256265779596273308521763400362132984401", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
    FrozenWord { t: 126, error_num: "76203177252956820432632852233014763897610269630327263024252154106201039", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 130, error_num: "79883435478894559436267562670711955057499226525936970932613622230574505", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 134, error_num: "42696985308469998699538717476168304354986411388547578155432773716671183", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
    FrozenWord { t: 130, error_num: "84037331623564434264405819065455652667923368382573312723985169441800817", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 138, error_num: "85670388563079155866636693293503624699545568500579336713764401506823749", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 138, error_num: "85769926571656898609181726063936541918873738777251134339118272217471493", error_den: "485667223056432267729865476705879726660601709763034880312953102434726071301302124544" },
    FrozenWord { t: 138, error_num: "42918731379154743791355102684139511291954813770255678344757425852092009", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
    FrozenWord { t: 140, error_num: "42924253514953447384708143436863911235249186539929930069303277856073781", error_den: "242833611528216133864932738352939863330300854881517440156476551217363035650651062272" },
];


/// The pool's word for the rotation exponent `k`, or `None` outside `2..=33`.
pub fn frozen_word(k: u64) -> Option<&'static FrozenWord> {
    if !(FROZEN_WORD_MIN_K..=FROZEN_WORD_MAX_K).contains(&k) {
        return None;
    }
    let idx = usize::try_from(k - FROZEN_WORD_MIN_K).ok()?;
    FROZEN_WORDS.get(idx)
}

/// What a run of frozen words costs: the exact T and the exact summed synthesis error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrozenWordsPrice {
    pub t: u128,
    pub error: BigRat,
}

/// Price `count` copies of the word for each `(k, count)`: T and synthesis error both add.
pub fn frozen_words_price(uses: &[(u64, u128)]) -> Result<FrozenWordsPrice, Refusal> {
    let mut t: u128 = 0;
    let mut error = BigRat::zero();
    for (k, count) in uses {
        let word = frozen_word(*k).ok_or_else(|| {
            Refusal::new(
                "frozen_word_missing",
                RefusalClass::Rejection,
                format!("the frozen pool holds words for exponents 2..=33, and a rotation by 2*pi/2^{k} was asked for"),
            )
        })?;
        let words_t = u128::from(word.t)
            .checked_mul(*count)
            .ok_or_else(|| Refusal::new("E:cost-overflow", RefusalClass::Limit, "frozen word T overflow"))?;
        t = t
            .checked_add(words_t)
            .ok_or_else(|| Refusal::new("E:cost-overflow", RefusalClass::Limit, "frozen word T overflow"))?;
        let e = BigRat::parse_str_pair(word.error_num, word.error_den)?;
        error = error.add(&e.mul_u128(*count));
    }
    Ok(FrozenWordsPrice { t, error })
}

#[cfg(test)]
mod frozen_word_tests {
    use super::*;

    #[test]
    fn the_pool_spans_the_published_exponents() {
        assert!(frozen_word(1).is_none());
        assert!(frozen_word(34).is_none());
        assert_eq!(frozen_word(2).map(|w| w.t), Some(0));
        assert_eq!(frozen_word(33).map(|w| w.t), Some(140));
    }

    #[test]
    fn the_catalyst_preparation_costs_the_published_count() {
        let uses: Vec<(u64, u128)> = (2..=33).map(|k| (k, 1)).collect();
        assert_eq!(frozen_words_price(&uses).unwrap().t, 3917);
    }

    #[test]
    fn the_words_are_not_exact_so_their_error_is_charged() {
        // the readout at exponent width 4096: exponent k is spent 4097 - k times, k = 2..=26
        let uses: Vec<(u64, u128)> = (2..=26).map(|k| (k, u128::from(4097 - k as u32))).collect();
        let price = frozen_words_price(&uses).unwrap();
        assert_eq!(price.t, 12_119_450);
        // the published bound on the readout's word error: 1.26e-8 < sum <= 1.265e-8
        let lo = BigRat::parse_str_pair("126", "10000000000").unwrap();
        let hi = BigRat::parse_str_pair("1265", "100000000000").unwrap();
        assert_eq!(price.error.cmp_rat(&lo), Ordering::Greater);
        assert_ne!(price.error.cmp_rat(&hi), Ordering::Greater);
        for w in FROZEN_WORDS {
            assert_ne!(w.error_num, "0", "every frozen word carries a nonzero synthesis error");
        }
    }

    #[test]
    fn the_sampled_table_does_not_price_frozen_words() {
        let eps = BigRat::parse_str_pair("1", "1000000").unwrap();
        assert!(sampled_mean_t(RotationMode::FrozenWords, &eps).is_err());
    }
}

#[cfg(test)]
mod seed_policy_tests {
    use super::*;
    use crate::sampler::SeedPolicy;

    fn rat(n: u128, d: u128) -> Rational {
        BigRat::from_u128(n, d).unwrap()
    }

    fn fixed() -> SeedPolicy {
        SeedPolicy::Fixed { commitment: [0xab; 32] }
    }

    fn mixed_mode(p: u64, fresh_rng: bool) -> RotationPricingMode {
        RotationPricingMode::MixedRoundingB1 { precision_bits: p, catalyst_bits: 32, fresh_rng }
    }

    #[test]
    fn default_seed_policy_is_fresh_and_byte_identical() {
        assert_eq!(SeedPolicy::default(), SeedPolicy::FreshPerSiteShot);
        let eps_n = BigUint::from(1u32);
        let eps_d = BigUint::from(10u32).pow(9);
        let modes = [
            RotationPricingMode::RossSelingerFit,
            RotationPricingMode::ConstructiveBound4Log10,
            RotationPricingMode::DeferredUnpriced,
            mixed_mode(20, true),
        ];
        for mode in modes {
            let site_t = match mode {
                RotationPricingMode::MixedRoundingB1 { catalyst_bits, .. } => {
                    Some(catalyst_bits * 4)
                }
                _ => None,
            };
            for r in [0u128, 1, 7, 1_000_000] {
                let plain = price_rotations_sited(mode, r, &eps_n, &eps_d, site_t).unwrap();
                let seeded =
                    price_rotations_seeded(mode, &SeedPolicy::FreshPerSiteShot, r, &eps_n, &eps_d).unwrap();
                assert_eq!(serde_json::to_vec(&plain).unwrap(), serde_json::to_vec(&seeded).unwrap());
            }
        }
        // The fresh-draw refusals are unchanged too.
        let stale = price_rotations(mixed_mode(20, false), 3, &eps_n, &eps_d).unwrap_err();
        assert_eq!(stale.code, "E:seed-not-fresh");
        let coarse = price_rotations(mixed_mode(4, true), 3, &eps_n, &eps_d).unwrap_err();
        assert_eq!(coarse.code, "E:mixed-rounding-eps");
        // A fresh mixed site keeps item s at eps_dia = 2s and the mixed sampled mean.
        let s = rat(1, 2_000_000_000_000);
        let p = price_mixed_site(&SeedPolicy::FreshPerSiteShot, &s, None).unwrap();
        assert_eq!(p.priced_as, RotationMode::Mixed);
        assert_eq!(p.item, s);
        assert_eq!(p.table_eps, rat(1, 1_000_000_000_000));
        assert_eq!(p.mean, sampled_mean_t(RotationMode::Mixed, &rat(1, 1_000_000_000_000)).unwrap());
        assert_eq!(p.receipt()["seed_policy"], "fresh_per_site_shot");
        assert_eq!(p.receipt()["priced_as"], "mixed");
    }

    #[test]
    fn shared_draw_prices_at_deterministic_bound() {
        // Two sites read one draw: each is charged the linear deterministic bound pi/2^b,
        // never the quadratic mixed item 5/2^(2b).
        let b = 20u64;
        let (fn_, fd) = rounding_bound_per_site(&SeedPolicy::FreshPerSiteShot, true, b);
        assert_eq!((fn_, fd), (BigUint::from(5u32), BigUint::one() << 40usize));
        let (sn, sd) = rounding_bound_per_site(&fixed(), true, b);
        let (pn, pd) = pi_upper();
        assert_eq!((sn.clone(), sd.clone()), (pn, pd << 20usize));
        // deterministic rounding (no mixing) is the same linear bound under either policy
        assert_eq!(rounding_bound_per_site(&SeedPolicy::FreshPerSiteShot, false, b), (sn, sd));
        // T is the same circuit: identical price.
        let eps_n = BigUint::from(1u32);
        let eps_d = BigUint::from(1_000u32);
        let fresh = price_rotations_sited(mixed_mode(b, true), 2, &eps_n, &eps_d, Some(128)).unwrap();
        let shared = price_rotations_seeded(mixed_mode(b, false), &fixed(), 2, &eps_n, &eps_d).unwrap();
        assert_eq!(fresh.total_t_num, shared.total_t_num);
        assert_eq!(fresh.total_t_den, shared.total_t_den);
        assert_eq!(fresh.basis, shared.basis);
    }

    #[test]
    fn fixed_seed_mixed_fallback_prices_component_bound() {
        let s = rat(1, 2_000_000_000_000);
        // Row present: the row's certified diamond max_component_distance d enters the
        // half-diamond ledger as d / 2; T is the mixed mean at eps_dia = 2s.
        let d = rat(3, 10_000_000);
        let p = price_mixed_site(&fixed(), &s, Some(&d)).unwrap();
        assert_eq!(p.priced_as, RotationMode::Mixed);
        assert_eq!(p.item, rat(3, 20_000_000));
        assert_eq!(p.table_eps, rat(1, 1_000_000_000_000));
        assert_eq!(p.mean, sampled_mean_t(RotationMode::Mixed, &rat(1, 1_000_000_000_000)).unwrap());
        assert_eq!(p.receipt()["seed_policy"], "fixed");
        assert_eq!(p.receipt()["priced_as"], "mixed");
        // Row absent: priced as fallback at the same share, keyed like v1.1.0 at eps_dia = 2s.
        let p = price_mixed_site(&fixed(), &s, None).unwrap();
        assert_eq!(p.priced_as, RotationMode::Fallback);
        assert_eq!(p.item, s);
        assert_eq!(p.table_eps, rat(1, 1_000_000_000_000));
        assert_eq!(p.mean, sampled_mean_t(RotationMode::Fallback, &rat(1, 1_000_000_000_000)).unwrap());
        let r = p.receipt();
        assert_eq!(r["seed_policy"], "fixed");
        assert_eq!(r["priced_as"], "fallback");
        assert_eq!(r["seed_commitment"], "ab".repeat(32));
        assert!(price_mixed_site(&fixed(), &s, Some(&BigRat::zero())).is_err());
    }

    #[test]
    fn fixed_seed_over_pool_refused() {
        // b = 12: the deterministic bound pi/4096 ~ 7.67e-4 is above eps = 1e-4, while the
        // fresh quadratic bound 5/2^24 ~ 2.98e-7 fits.
        let eps_n = BigUint::from(1u32);
        let eps_d = BigUint::from(10_000u32);
        assert!(price_rotations_sited(mixed_mode(12, true), 2, &eps_n, &eps_d, Some(128)).is_ok());
        let r = price_rotations_seeded(mixed_mode(12, false), &fixed(), 2, &eps_n, &eps_d).unwrap_err();
        assert_eq!(r.code, "seed_not_fresh");
        assert_eq!(r.class, RefusalClass::Rejection);
        assert!(r.reason.contains("deterministic total"), "{}", r.reason);
        assert!(r.reason.contains("not strictly below"), "{}", r.reason);
        assert!(r.reason.contains("total 0.001534"), "{}", r.reason); // 2 * pi / 4096 = 0.0015339...
        assert!(r.reason.contains("pool 0.000200"), "{}", r.reason); // 2 * 1e-4
        // A deterministic total exactly at the pool is refused (strict <): pi_up/2^20 per site.
        let (pn, pd) = pi_upper();
        let pd = pd << 20usize;
        let at = price_rotations_seeded(mixed_mode(20, false), &fixed(), 2, &pn, &pd).unwrap_err();
        assert_eq!(at.code, "seed_not_fresh");
        // one unit above the bound is accepted
        assert!(price_rotations_seeded(mixed_mode(20, false), &fixed(), 2, &(&pn * 2u32 + 1u32), &(&pd * 2u32)).is_ok());
        // A fixed seed that fits is priced, not refused.
        assert!(price_rotations_seeded(mixed_mode(20, false), &fixed(), 2, &eps_n, &eps_d).is_ok());
        // Declaring fresh_rng under a fixed seed is a contradiction.
        let c = price_rotations_seeded(mixed_mode(20, true), &fixed(), 2, &eps_n, &eps_d).unwrap_err();
        assert_eq!(c.code, "E:seed-policy-conflict");
    }

    #[test]
    fn rng_stream_id_alone_stays_model() {
        // The schema side: only a fixed seed makes the rounding deterministic.
        assert!(!SeedPolicy::FreshPerSiteShot.rounding_is_deterministic());
        assert!(fixed().rounding_is_deterministic());
    }
}
