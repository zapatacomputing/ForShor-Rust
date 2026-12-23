//! Layer-0 Canonical `SubroutineTy` 7-Tuple, `ErrorChannel`, `MetricBasisVec`, `ExactRat`,
//! and `SubroutineCert`.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), 100% float-free exact rationals, strict
//! `#[serde(deny_unknown_fields)]` on every struct.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use std::cmp::Ordering;

use crate::envelope::{AssuranceGrade, CostBasis, Refusal, RefusalClass};
use crate::rns_types::{ContextAlgebra, PhaseVerifierKind, RegisterEncoding};
use crate::rotation_pricing::BigRat;

/// Custom `u128` deserializer compatible with internally-tagged enums (`#[serde(tag = "kind")]`)
/// under `serde_json`'s `arbitrary_precision` feature (accepts non-negative integer `<= u64::MAX`
/// or base-10 integer string up to `u128::MAX`; rejects floats/negatives!).
fn de_u128<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<u128, D::Error> {
    struct U128Visitor;
    impl<'de> serde::de::Visitor<'de> for U128Visitor {
        type Value = u128;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a non-negative integer (u64 or base-10 string) fitting in u128")
        }
        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<u128, E> {
            Ok(v as u128)
        }
        fn visit_u128<E: serde::de::Error>(self, v: u128) -> Result<u128, E> {
            Ok(v)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<u128, E> {
            if v.is_empty() || !v.bytes().all(|b| b.is_ascii_digit()) {
                return Err(E::custom("expected unsigned base-10 integer string for u128"));
            }
            v.parse::<u128>().map_err(E::custom)
        }
    }
    deserializer.deserialize_any(U128Visitor)
}

/// Serializable reduced exact rational (`num / den`, `den > 0`, zero IEEE-754 floats).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExactRat {
    pub num: String,
    pub den: String,
}

impl ExactRat {
    pub fn zero() -> Self {
        Self {
            num: "0".to_string(),
            den: "1".to_string(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: "1".to_string(),
            den: "1".to_string(),
        }
    }

    pub fn from_u128(n: u128, d: u128) -> Result<Self, Refusal> {
        let r = BigRat::from_u128(n, d)?;
        Ok(Self::from_bigrat(&r))
    }

    pub fn from_bigrat(r: &BigRat) -> Self {
        Self {
            num: r.num.to_string(),
            den: r.den.to_string(),
        }
    }

    pub fn to_bigrat(&self) -> Result<BigRat, Refusal> {
        BigRat::parse_str_pair(&self.num, &self.den)
    }

    pub fn add(&self, other: &Self) -> Result<Self, Refusal> {
        let a = self.to_bigrat()?;
        let b = other.to_bigrat()?;
        Ok(Self::from_bigrat(&a.add(&b)))
    }

    pub fn mul(&self, other: &Self) -> Result<Self, Refusal> {
        let a = self.to_bigrat()?;
        let b = other.to_bigrat()?;
        Ok(Self::from_bigrat(&a.mul(&b)))
    }

    pub fn mul_u128(&self, k: u128) -> Result<Self, Refusal> {
        let a = self.to_bigrat()?;
        Ok(Self::from_bigrat(&a.mul_u128(k)))
    }
}

/// First-class wire polarity including ordered control pins.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum WirePolarity {
    Input,
    Output,
    InPlace,
    Control { polarity: bool },
}

/// Named register pin inside a `RegisterSig` telescope.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegisterPin {
    pub name: String,
    pub encoding: RegisterEncoding,
    pub width: u64,
    pub polarity: WirePolarity,
}

/// Ordered named register telescope (`DomainEnc` / `CodomainEnc`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegisterSig {
    pub pins: Vec<RegisterPin>,
}

impl RegisterSig {
    pub fn total_width(&self) -> Result<u64, Refusal> {
        let mut acc = 0u64;
        for p in &self.pins {
            acc = acc.checked_add(p.width).ok_or_else(|| {
                Refusal::new(
                    "E:subroutine-ty-overflow",
                    RefusalClass::Limit,
                    "register signature width overflow",
                )
            })?;
        }
        Ok(acc)
    }

    pub fn primary_encoding(&self) -> Option<RegisterEncoding> {
        self.pins
            .iter()
            .find(|p| !matches!(p.polarity, WirePolarity::Control { .. }))
            .or_else(|| self.pins.first())
            .map(|p| p.encoding)
    }
}

/// Channel vs uniform-input error guarantee scope (`A07`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ErrorScope {
    DiamondNorm,
    WorstCasePureState,
    GoodBranchUniformInput,
}

impl ErrorScope {
    pub fn rank(self) -> u8 {
        match self {
            Self::DiamondNorm => 2,
            Self::WorstCasePureState => 1,
            Self::GoodBranchUniformInput => 0,
        }
    }

    /// Meet in the error-scope lattice: uniform-input bounds NEVER promote to diamond norm!
    pub fn meet(self, other: Self) -> Self {
        if self.rank() <= other.rank() {
            self
        } else {
            other
        }
    }
}

/// Typed multi-currency exact rational error channel (zero floats, §3.1).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ErrorChannel {
    pub theta_op: ExactRat,
    pub dev_d: ExactRat,
    pub norm_s: ExactRat,
    pub norm_k: u64,
    #[serde(deserialize_with = "de_u128")]
    pub rot_count: u128,
    pub eps_rot: ExactRat,
    pub p_keep: ExactRat,
    pub scope: ErrorScope,
}

impl ErrorChannel {
    pub fn exact_zero() -> Self {
        Self {
            theta_op: ExactRat::zero(),
            dev_d: ExactRat::zero(),
            norm_s: ExactRat::zero(),
            norm_k: 0,
            rot_count: 0,
            eps_rot: ExactRat::zero(),
            p_keep: ExactRat::one(),
            scope: ErrorScope::DiamondNorm,
        }
    }

    /// Validate all non-negativity & retention bounds (`0 < p_keep <= 1`).
    pub fn validate(&self) -> Result<(), Refusal> {
        for (name, rat) in [
            ("theta_op", &self.theta_op),
            ("dev_d", &self.dev_d),
            ("norm_s", &self.norm_s),
            ("eps_rot", &self.eps_rot),
        ] {
            let r = rat.to_bigrat()?;
            if r.is_negative() {
                return Err(Refusal::new(
                    "E:error-channel-negative",
                    RefusalClass::Rejection,
                    format!("ErrorChannel.{name} must be >= 0"),
                ));
            }
        }
        let pk = self.p_keep.to_bigrat()?;
        let one = BigRat::one();
        if !pk.is_positive() || pk.cmp_rat(&one) == Ordering::Greater {
            return Err(Refusal::new(
                "E:error-channel-pkeep",
                RefusalClass::Rejection,
                "ErrorChannel.p_keep must satisfy 0 < p_keep <= 1",
            ));
        }
        Ok(())
    }

    /// Exact sequential / parallel composition of two error channels (§3.1):
    ///   - `theta = theta_1 + theta_2`
    ///   - `dev_d = dev_d_1 + dev_d_2` (union bound BEFORE `2*sqrt(D)`)
    ///   - `K*S = K1*S1 + K2*S2` (normalized to `(K1*S1 + K2*S2, 1)` when both non-zero)
    ///   - `p_keep = max(0, p_keep_1 + p_keep_2 - 1)` (union bound without independence assumption;
    ///     refuses if lower bound drops to `<= 0`!)
    ///   - `scope = scope_1.meet(scope_2)`
    pub fn compose(&self, other: &Self) -> Result<Self, Refusal> {
        self.validate()?;
        other.validate()?;
        let theta_op = self.theta_op.add(&other.theta_op)?;
        let dev_d = self.dev_d.add(&other.dev_d)?;
        let ks1 = self.norm_s.mul_u128(self.norm_k as u128)?;
        let ks2 = other.norm_s.mul_u128(other.norm_k as u128)?;
        let ks_sum = ks1.add(&ks2)?;
        let (norm_s, norm_k) = if ks_sum.to_bigrat()?.is_zero() {
            (ExactRat::zero(), 0)
        } else {
            (ks_sum, 1)
        };
        let rot_count = self.rot_count.checked_add(other.rot_count).ok_or_else(|| {
            Refusal::new(
                "E:error-channel-overflow",
                RefusalClass::Limit,
                "rotation count overflow in ErrorChannel::compose",
            )
        })?;
        // Conservative worst-case per-rotation epsilon: max(eps_1, eps_2) when both have rotations.
        let e1 = self.eps_rot.to_bigrat()?;
        let e2 = other.eps_rot.to_bigrat()?;
        let eps_rot = if self.rot_count == 0 {
            other.eps_rot.clone()
        } else if other.rot_count == 0 {
            self.eps_rot.clone()
        } else if e1.cmp_rat(&e2) != Ordering::Less {
            self.eps_rot.clone()
        } else {
            other.eps_rot.clone()
        };
        let pk1 = self.p_keep.to_bigrat()?;
        let pk2 = other.p_keep.to_bigrat()?;
        let pk_union = pk1.add(&pk2).sub(&BigRat::one());
        if !pk_union.is_positive() {
            return Err(Refusal::new(
                "E:error-channel-pkeep-exhausted",
                RefusalClass::Limit,
                "union-bound retention p_keep_1 + p_keep_2 - 1 <= 0",
            ));
        }
        Ok(Self {
            theta_op,
            dev_d,
            norm_s,
            norm_k,
            rot_count,
            eps_rot,
            p_keep: ExactRat::from_bigrat(&pk_union),
            scope: self.scope.meet(other.scope),
        })
    }

    /// Exact K-fold symbolic repetition (`Repeat(K, body)`):
    /// `theta -> K*theta`, `dev_d -> K*dev_d`, `K_norm -> K * norm_k`, `rot -> K * rot`,
    /// `p_keep -> 1 - K * (1 - p_keep)` (fails closed if `<= 0`!).
    pub fn repeat(&self, count: u64) -> Result<Self, Refusal> {
        self.validate()?;
        if count == 0 {
            return Ok(Self::exact_zero());
        }
        let k128 = count as u128;
        let theta_op = self.theta_op.mul_u128(k128)?;
        let dev_d = self.dev_d.mul_u128(k128)?;
        let norm_k = self.norm_k.checked_mul(count).ok_or_else(|| {
            Refusal::new(
                "E:error-channel-overflow",
                RefusalClass::Limit,
                "norm_k overflow in ErrorChannel::repeat",
            )
        })?;
        let rot_count = self.rot_count.checked_mul(k128).ok_or_else(|| {
            Refusal::new(
                "E:error-channel-overflow",
                RefusalClass::Limit,
                "rotation count overflow in ErrorChannel::repeat",
            )
        })?;
        let pk = self.p_keep.to_bigrat()?;
        let fail_one = BigRat::one().sub(&pk);
        let pk_rep = BigRat::one().sub(&fail_one.mul_u128(k128));
        if !pk_rep.is_positive() {
            return Err(Refusal::new(
                "E:error-channel-pkeep-exhausted",
                RefusalClass::Limit,
                "repeated retention union bound 1 - K*(1 - p_keep) <= 0",
            ));
        }
        Ok(Self {
            theta_op,
            dev_d,
            norm_s: self.norm_s.clone(),
            norm_k,
            rot_count,
            eps_rot: self.eps_rot.clone(),
            p_keep: ExactRat::from_bigrat(&pk_rep),
            scope: self.scope,
        })
    }
}

/// Optional metric basis slot (`CostBasis` or explicit `UNPRICED`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "state", content = "basis", rename_all = "snake_case")]
pub enum MetricBasis {
    Unpriced,
    Basis(CostBasis),
}

impl MetricBasis {
    pub fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unpriced, x) | (x, Self::Unpriced) => x,
            (Self::Basis(a), Self::Basis(b)) => Self::Basis(CostBasis::weakest(a, b)),
        }
    }

    pub fn as_basis(self) -> Option<CostBasis> {
        match self {
            Self::Unpriced => None,
            Self::Basis(b) => Some(b),
        }
    }
}

/// 8-component per-metric cost-basis semilattice vector (§3.3).
/// Prevents basis conflation (e.g., `t_rot = UNPRICED` never corrupts `t_arith = EXACT/BOUND`,
/// while `p_keep = MODEL` or `live_q = MODEL` strictly caps `aggregate_basis() <= MODEL`!).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MetricBasisVec {
    pub t_arith: MetricBasis,
    pub t_rot: MetricBasis,
    pub live_q: MetricBasis,
    pub disjoint_q: MetricBasis,
    pub clifford_2q: MetricBasis,
    pub err: MetricBasis,
    pub p_keep: MetricBasis,
    pub c_post: MetricBasis,
}

impl MetricBasisVec {
    pub fn exact_all_cpost_unpriced() -> Self {
        Self {
            t_arith: MetricBasis::Basis(CostBasis::Exact),
            t_rot: MetricBasis::Unpriced,
            live_q: MetricBasis::Basis(CostBasis::Exact),
            disjoint_q: MetricBasis::Basis(CostBasis::Exact),
            clifford_2q: MetricBasis::Basis(CostBasis::Exact),
            err: MetricBasis::Basis(CostBasis::Exact),
            p_keep: MetricBasis::Basis(CostBasis::Exact),
            c_post: MetricBasis::Unpriced,
        }
    }

    /// Component-wise meet in the semilattice.
    pub fn meet(self, other: Self) -> Self {
        Self {
            t_arith: self.t_arith.meet(other.t_arith),
            t_rot: self.t_rot.meet(other.t_rot),
            live_q: self.live_q.meet(other.live_q),
            disjoint_q: self.disjoint_q.meet(other.disjoint_q),
            clifford_2q: self.clifford_2q.meet(other.clifford_2q),
            err: self.err.meet(other.err),
            p_keep: self.p_keep.meet(other.p_keep),
            c_post: self.c_post.meet(other.c_post),
        }
    }

    /// Require all 5 mandatory quantum core metrics (`t_arith`, `live_q`, `disjoint_q`, `err`, `p_keep`)
    /// to carry an explicit `CostBasis` (NEVER `Unpriced`! Only `t_rot`, `clifford_2q`, `c_post` may be `Unpriced`).
    pub fn validate_core_priced(self) -> Result<(), Refusal> {
        for (name, m) in [
            ("t_arith", self.t_arith),
            ("live_q", self.live_q),
            ("disjoint_q", self.disjoint_q),
            ("err", self.err),
            ("p_keep", self.p_keep),
        ] {
            if m.as_basis().is_none() {
                return Err(Refusal::new(
                    "E:metric-basis-unpriced",
                    RefusalClass::Rejection,
                    format!("required core MetricBasisVec.{name} cannot be UNPRICED"),
                ));
            }
        }
        Ok(())
    }

    /// Aggregate basis over active quantum core metrics
    /// (`{t_arith, t_rot, live_q, disjoint_q, err, p_keep}`, ignoring optional `c_post`/`clifford_2q`
    /// when `Unpriced`). If ANY mandatory core metric is `Unpriced`, fails closed to `Heuristic` (S0)!
    pub fn aggregate_basis(self) -> CostBasis {
        if self.validate_core_priced().is_err() {
            return CostBasis::Heuristic;
        }
        let mut acc = CostBasis::Exact;
        for m in [
            self.t_arith,
            self.t_rot,
            self.live_q,
            self.disjoint_q,
            self.err,
            self.p_keep,
        ] {
            if let Some(b) = m.as_basis() {
                acc = CostBasis::weakest(acc, b);
            }
        }
        acc
    }
}

/// Ancilla discipline contract (`clean_peak <= clean_disjoint`, restoration proof).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AncillaDiscipline {
    pub clean_peak: u64,
    pub clean_disjoint: u64,
    pub dirty_borrowed: u64,
    pub catalytic_resident: u64,
    pub measured_scratch: u64,
    pub restoration_verified: bool,
}

impl AncillaDiscipline {
    pub fn validate(&self) -> Result<(), Refusal> {
        if self.clean_peak > self.clean_disjoint {
            return Err(Refusal::new(
                "E:ancilla-invariant",
                RefusalClass::Limit,
                "AncillaDiscipline requires clean_peak <= clean_disjoint",
            ));
        }
        Ok(())
    }
}

/// Non-lossy resource census + per-metric basis vector (§1.1).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CostAlgebra {
    #[serde(deserialize_with = "de_u128")]
    pub and_pairs: u128,
    #[serde(deserialize_with = "de_u128")]
    pub toffoli_ccx: u128,
    #[serde(deserialize_with = "de_u128")]
    pub t_single: u128,
    #[serde(deserialize_with = "de_u128")]
    pub rotations: u128,
    pub t_rot_num: String,
    pub t_rot_den: String,
    #[serde(deserialize_with = "de_u128")]
    pub clifford_1q: u128,
    #[serde(deserialize_with = "de_u128")]
    pub clifford_2q: u128,
    #[serde(deserialize_with = "de_u128")]
    pub meas_mx: u128,
    pub live_q: u64,
    pub disjoint_q: u64,
    pub forward_extent_q: u64,
    pub c_post: String,
    pub bases: MetricBasisVec,
}

impl CostAlgebra {
    pub fn validate(&self) -> Result<(), Refusal> {
        if self.live_q > self.disjoint_q {
            return Err(Refusal::new(
                "E:cost-qubit-invariant",
                RefusalClass::Limit,
                "CostAlgebra requires live_q <= disjoint_q",
            ));
        }
        if self.forward_extent_q < self.live_q {
            return Err(Refusal::new(
                "E:cost-qubit-invariant",
                RefusalClass::Limit,
                "CostAlgebra requires forward_extent_q >= live_q",
            ));
        }
        if self.c_post != "UNPRICED" {
            return Err(Refusal::new(
                "E:c-post-unpriced",
                RefusalClass::Rejection,
                "CostAlgebra requires c_post == \"UNPRICED\"",
            ));
        }
        let trot = BigRat::parse_str_pair(&self.t_rot_num, &self.t_rot_den)?;
        if trot.is_negative() {
            return Err(Refusal::new(
                "E:rot-pricing-negative",
                RefusalClass::Rejection,
                "CostAlgebra t_rot must be >= 0",
            ));
        }
        self.bases.validate_core_priced()?;
        Ok(())
    }
}

/// Machine-checkable provenance and anti-promotion certificate (§1.1).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssuranceCert {
    pub grade: AssuranceGrade,
    pub ceiling: AssuranceGrade,
    pub used_fallback: bool,
    pub kernel_crate: String,
    pub binding_sha256: String,
}

/// Complete 7-tuple dependent product type for every quantum subroutine in ForShor-Rust.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubroutineTy {
    pub domain: RegisterSig,
    pub codomain: RegisterSig,
    pub context: ContextAlgebra,
    pub ancilla: AncillaDiscipline,
    pub error: ErrorChannel,
    pub cost: CostAlgebra,
    pub cert: AssuranceCert,
}

impl SubroutineTy {
    /// Enforce all static `SubroutineTy` soundness invariants:
    ///   - `uses_midcircuit_mx => !supports_coherent_control && !supports_adjoint && phase_verifier != None`
    ///   - `supports_coherent_control => global_phase_exact`
    ///   - Ancilla, ErrorChannel, CostAlgebra, and grade <= ceiling invariants.
    pub fn validate(&self) -> Result<(), Refusal> {
        if self.context.uses_midcircuit_mx {
            if self.context.supports_coherent_control || self.context.supports_adjoint {
                return Err(Refusal::new(
                    "E:measure-under-control",
                    RefusalClass::Rejection,
                    "SubroutineTy invariant violated: uses_midcircuit_mx forbids coherent control and adjoint",
                ));
            }
            if self.context.phase_verifier == PhaseVerifierKind::None {
                return Err(Refusal::new(
                    "E:mx-unverified",
                    RefusalClass::Rejection,
                    "SubroutineTy invariant violated: uses_midcircuit_mx requires phase_verifier != none",
                ));
            }
        } else if self.cost.meas_mx > 0 || self.ancilla.measured_scratch > 0 {
            return Err(Refusal::new(
                "E:measure-under-control",
                RefusalClass::Rejection,
                "SubroutineTy invariant violated: uses_midcircuit_mx=false requires meas_mx == 0 and measured_scratch == 0",
            ));
        }
        if self.context.supports_coherent_control && !self.context.global_phase_exact {
            return Err(Refusal::new(
                "E:global-phase-violation",
                RefusalClass::Rejection,
                "SubroutineTy invariant violated: supports_coherent_control requires global_phase_exact",
            ));
        }
        if self.domain.pins.is_empty() || self.codomain.pins.is_empty() {
            return Err(Refusal::new(
                "E:subroutine-ty-empty-sig",
                RefusalClass::Rejection,
                "SubroutineTy requires non-empty domain and codomain register pins",
            ));
        }
        for p in self.domain.pins.iter().chain(self.codomain.pins.iter()) {
            let _ = p.encoding.checked_width()?;
            if p.width == 0 {
                return Err(Refusal::new(
                    "E:subroutine-ty-zero-width",
                    RefusalClass::Rejection,
                    format!("RegisterPin {:?} must have width >= 1", p.name),
                ));
            }
        }
        self.ancilla.validate()?;
        self.error.validate()?;
        let th = self.error.theta_op.to_bigrat()?;
        if th.cmp_rat(&BigRat::one()) == Ordering::Greater {
            return Err(Refusal::new(
                "E:error-channel-bounds",
                RefusalClass::Rejection,
                "ErrorChannel.theta_op must satisfy <= 1",
            ));
        }
        self.cost.validate()?;
        if self.cost.rotations != self.error.rot_count {
            return Err(Refusal::new(
                "E:error-channel-rot-mismatch",
                RefusalClass::Rejection,
                "SubroutineTy cost.rotations must match error.rot_count",
            ));
        }
        if self.ancilla.clean_disjoint > self.cost.disjoint_q {
            return Err(Refusal::new(
                "E:ancilla-invariant",
                RefusalClass::Limit,
                "SubroutineTy requires ancilla.clean_disjoint <= cost.disjoint_q",
            ));
        }
        let dom_w = self.domain.total_width()?;
        let cod_w = self.codomain.total_width()?;
        if (self.cost.live_q as u128) < (dom_w as u128) || (self.cost.live_q as u128) < (cod_w as u128) {
            return Err(Refusal::new(
                "E:cost-qubit-invariant",
                RefusalClass::Limit,
                "SubroutineTy requires cost.live_q >= max(domain.total_width, codomain.total_width)",
            ));
        }
        if !self.ancilla.restoration_verified && self.cert.grade.rank() > AssuranceGrade::S2.rank() {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                "SubroutineTy with restoration_verified=false cannot claim assurance > S2",
            ));
        }
        if self.cert.grade.rank() > self.cert.ceiling.rank() {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                "SubroutineTy cert.grade exceeds cert.ceiling",
            ));
        }
        Ok(())
    }
}

/// Universal typed evaluation certificate returned by `TypedSubroutineProvider` (§2.1).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubroutineCert {
    pub schema: String,
    pub provider_id: String,
    pub implementation_rev: String,
    pub variant: String,
    pub ty: SubroutineTy,
    pub plan_sha256: String,
    pub notes: Vec<String>,
}
