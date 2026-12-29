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
            if !fresh_rng {
                return Err(Refusal::new(
                    "E:seed-not-fresh",
                    RefusalClass::Rejection,
                    "mixed_rounding_b1 requires fresh_rng=true (independent per-shot randomness; correlated seed lottery refused)",
                ));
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
            // Quadratic mixed-rounding diamond bound: pi^2 / (2 * 2^(2*p)) < 5 / 2^(2*p) <= eps
            // checked STRICTLY on `precision_bits` (NEVER decoupled via `catalyst_bits`!).
            let lhs = eps_den * 5u32;
            let rhs = eps_num << ((2 * precision_bits) as usize);
            if lhs > rhs {
                return Err(Refusal::new(
                    "E:mixed-rounding-eps",
                    RefusalClass::Rejection,
                    format!(
                        "mixed_rounding_b1 precision_bits={precision_bits} violates quadratic error bound 5/2^(2p) <= eps"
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
    price_rotations_sited(mode, rotations, eps_num, eps_den, None)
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
    // Always validate 0 < eps_num <= eps_den unconditionally (even when rotations == 0).
    if eps_num.is_zero() || eps_den.is_zero() || eps_num > eps_den {
        return Err(Refusal::new(
            "E:rot-pricing-eps",
            RefusalClass::Rejection,
            "rotation epsilon must satisfy 0 < eps_num <= eps_den",
        ));
    }
    validate_mode_params(mode, rotations, eps_num, eps_den)?;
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
            let k = ceil_log2_inv(eps_num, eps_den)?;
            let per_rot = (k as u128)
                .checked_mul(4)
                .and_then(|v| v.checked_add(10))
                .ok_or_else(|| {
                    Refusal::new(
                        "E:rot-pricing-overflow",
                        RefusalClass::Limit,
                        "constructive bound per-rotation T overflow",
                    )
                })?;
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
        // mixed_rounding_b1 precision_bits=10, catalyst_bits=64 violates 5/2^(2p) <= 2^-42.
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
