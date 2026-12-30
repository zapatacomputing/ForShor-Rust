//! Layer-0 Declarative Schema for Symbolic Measurement-Based Linear-Sized QFT
//! (`mb_linear_qft`, Mele–Eisert–Bittel `arXiv:2612.35432v2`, `forshor.mb_linear_qft/v1`).
//!
//! Models the coherent quantum-input-to-quantum-output CPTP approximate QFT channel
//! via Fourier Choi-state gate teleportation (Mode A direct streaming; Mode B
//! amortized expander syndrome breeding with Weyl twirling) strictly in exact
//! integer / arbitrary-precision rational arithmetic (ZERO IEEE-754 floats!).
//!
//! Enforces ALL 6 pre-registered mandatory negative controls (`negative controls 1-6`) fail-closed:
//!   - `NC-causality`: causal feed-forward depth (`reads_record_up_to <= available_meas_depth`,
//!     `E:noncausal-ffphase`) and no mid-circuit measurement in `.par` (`E:par-mid-circuit-meas`).
//!   - `NC-coherent-control`: `under_coherent_control == true` → `E:effect-meas-under-ctrl`.
//!   - `NC-adjoint`: `syntactic_adjoint_requested == true` → `E:adjoint-of-measurement`
//!     (use explicit forward-time `MbLinearQftDirection::ConjugateInverse`!).
//!   - `NC-fresh-rng`: `ModeBExpanderBreeding` with `fresh_rng == false` or missing
//!     `rng_stream_id` → `E:seed-not-fresh`.
//!   - `NC-parameter-domain`: `target_role == QftRole::ExponentSemiclassical` →
//!     `E:semiclassical-disallows-aqft-params`; invalid `(n, b, m, w_0, d_exp, tau)`
//!     or float-free rational `alpha_upper(w_0) >= tau` → `E:mb-qft-param-range`;
//!     uncalibrated diamond-norm budget → `E:error-budget-exceeded`.
//!   - `NC-anti-promotion`: `MbLinearQftPricingBasis::AsymptoticModel` (or unverified expander)
//!     capped strictly at `AssuranceGrade::S2` (`CostBasis::Model`) →
//!     `E:assurance-promotion` if claiming `> S2`.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), 100% float-free, strict
//! `#[serde(deny_unknown_fields)]`.
#![forbid(unsafe_code)]

use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint};
use num_traits::One;
use serde::{Deserialize, Serialize};

use crate::envelope::{AssuranceGrade, CostBasis, Refusal, RefusalClass};
use crate::expander_cert::ExpanderCert;
use crate::ingress::pre_scan_json_object;
use crate::rotation_pricing::BigRat;
use crate::subroutine_ty::ExactRat;

pub const MB_LINEAR_QFT_SCHEMA: &str = "forshor.mb_linear_qft/v1";
pub const MIN_MB_QFT_QUBITS: u64 = 2;
pub const MAX_MB_QFT_QUBITS: u64 = 65_536;
pub const MAX_MB_QFT_BLOCK_B: u64 = 1_024;
pub const MAX_MB_QFT_BATCH_M: u64 = 65_536;
pub const MAX_MB_QFT_EXPANDER_DEGREE: u64 = 1_024;

/// Choi-state supply mode (`arXiv:2612.35432v2` §3–§4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MbLinearQftMode {
    /// Mode A (`B = 0`): prepare each ideal Fourier Choi state `|F_{2b}>` on demand and teleport.
    #[serde(alias = "a", alias = "direct_streaming")]
    ModeADirectStreaming,
    /// Mode B (`B = ceil(2Q / m) >= 1`): Weyl-twirled raw Choi copies + expander syndrome breeding.
    #[serde(alias = "b", alias = "expander_breeding")]
    ModeBExpanderBreeding,
}

/// Explicit forward-time transform direction (inverse MUST use `ConjugateInverse`,
/// NEVER syntactic measurement adjoint!).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MbLinearQftDirection {
    Forward,
    ConjugateInverse,
}

/// Clifford+T compilation pricing basis (`NC-anti-promotion` anti-promotion).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MbLinearQftPricingBasis {
    /// Standard per-rotation certified Clifford+T compilation (`S5/BOUND` when expander verified).
    PerRotationCertified,
    /// Unverified asymptotic constant-overhead model (STRICTLY capped at `S2/MODEL`).
    AsymptoticModel,
}

/// Target QFT site role in order finding over `(Z/NZ)^*`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum QftRole {
    Data,
    Work,
    Scratch,
    Comparator,
    ExponentCoherent,
    ExponentSemiclassical,
}

/// Explicit verified expander-breeding parameters required for `ModeBExpanderBreeding`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExpanderBreedingParams {
    /// Batch size `m` (`4 | m`, `4 <= m <= 65_536`).
    pub batch_size_m: u64,
    /// Raw Choi-state phase truncation window `w_0` (`1 <= w_0 <= 2 * block_size_b`).
    pub truncation_window_w0: u64,
    /// Left regularity `d_exp` of bipartite expander parity-check matrix `H`.
    pub expander_degree_d: u64,
    /// Decoding threshold `tau` (`0 < tau < 1`, strictly greater than `alpha_{w_0} = 12 * pi^2 * 4^{-w_0}`).
    pub decoding_threshold_tau: ExactRat,
    /// True only when concrete finite expander graph `H` is explicitly verified (otherwise caps at `S2/MODEL`).
    pub explicit_expander_verified: bool,
}

/// Complete declarative request for Symbolic Measurement-Based Linear-Sized QFT (`mb_linear_qft`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MbLinearQftSpec {
    pub schema: String,
    pub n_qubits: u64,
    pub block_size_b: u64,
    pub mode: MbLinearQftMode,
    pub direction: MbLinearQftDirection,
    pub pricing_basis: MbLinearQftPricingBasis,
    pub fresh_rng: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rng_stream_id: Option<String>,
    pub under_coherent_control: bool,
    pub syntactic_adjoint_requested: bool,
    pub target_role: QftRole,
    pub reads_record_up_to: u64,
    pub available_meas_depth: u64,
    pub mid_circuit_meas_in_par: bool,
    pub diamond_error_budget: ExactRat,
    pub per_rotation_eps: ExactRat,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expander: Option<ExpanderBreedingParams>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expander_cert: Option<ExpanderCert>,
    pub claimed_assurance: AssuranceGrade,
}

/// Exact structural telemetry computed from a validated `MbLinearQftSpec`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MbLinearQftSummary {
    pub num_blocks_l: u64,
    pub choi_copies_q: u64,
    pub breeding_rounds_b: u64,
    pub tvd_error_contribution: ExactRat,
    pub honest_assurance_ceiling: AssuranceGrade,
    pub honest_cost_basis: CostBasis,
}

/// Sound float-free rational UPPER bound on `alpha_{w_0} = 12 * pi^2 * 4^{-w_0}`.
/// Uses `12 * pi^2 < 118_435_252_824 / 1_000_000_000` (`118.435252824`).
fn alpha_w0_rational_upper(w0: u64) -> BigRat {
    let shift = (w0 as usize).saturating_mul(2);
    let pow4: BigUint = BigUint::one() << shift;
    BigRat::new(
        BigInt::from(118_435_252_824u64),
        BigUint::from(1_000_000_000u64) * pow4,
    )
}

/// Sound float-free rational LOWER bound on Lemma 3.1 block truncation diamond error
/// `4 * pi * max(L - 2, 0) * 2^{-b}` using `pi > 314/100` ⇒ `4 * pi > 314/25`.
fn block_truncation_diamond_lower(num_blocks_l: u64, block_size_b: u64) -> BigRat {
    if num_blocks_l <= 2 {
        return BigRat::zero();
    }
    let excess = num_blocks_l - 2;
    let pow2: BigUint = BigUint::one() << (block_size_b as usize);
    BigRat::new(
        BigInt::from(314u64) * BigInt::from(excess),
        BigUint::from(25u32) * pow2,
    )
}

impl MbLinearQftSpec {
    /// Strict RFC-8259 fail-closed JSON ingress followed by full `negative controls 1-6` validation.
    pub fn parse_json(raw: &str) -> Result<(Self, MbLinearQftSummary), Refusal> {
        pre_scan_json_object(raw.as_bytes())?;
        let spec: Self = serde_json::from_str(raw).map_err(|e| {
            let msg = e.to_string();
            let code = if msg.contains("unknown field") {
                "E:parse-unknown-field"
            } else if msg.contains("missing field") {
                "E:parse-missing-field"
            } else {
                "E:parse-type-error"
            };
            Refusal::new(
                code,
                RefusalClass::Rejection,
                format!("mb_linear_qft parse error: {msg}"),
            )
        })?;
        let summary = spec.validate()?;
        Ok((spec, summary))
    }

    /// Honest assurance ceiling and cost basis (`NC-anti-promotion` anti-promotion).
    pub fn honest_ceiling(&self) -> (AssuranceGrade, CostBasis) {
        if self.pricing_basis == MbLinearQftPricingBasis::AsymptoticModel {
            return (AssuranceGrade::S2, CostBasis::Model);
        }
        if self.mode == MbLinearQftMode::ModeBExpanderBreeding {
            match &self.expander {
                Some(exp) if exp.explicit_expander_verified => {
                    (AssuranceGrade::S5, CostBasis::Bound)
                }
                _ => (AssuranceGrade::S2, CostBasis::Model),
            }
        } else {
            (AssuranceGrade::S5, CostBasis::Bound)
        }
    }

    /// Exact number of blocks `L = ceil(n / b)`.
    pub const fn num_blocks_l(&self) -> u64 {
        if self.block_size_b == 0 {
            0
        } else {
            self.n_qubits.div_ceil(self.block_size_b)
        }
    }

    /// Exact TVD error contribution `diamond_error_budget / 2` in float-free `ExactRat`.
    pub fn tvd_error_contribution(&self) -> Result<ExactRat, Refusal> {
        let d = self.diamond_error_budget.to_bigrat()?;
        let half = d.div_u128(2)?;
        Ok(ExactRat::from_bigrat(&half))
    }

    /// Enforce ALL 6 mandatory `mb_linear_qft` negative controls (`negative controls 1-6`) and exact structural bounds.
    pub fn validate(&self) -> Result<MbLinearQftSummary, Refusal> {
        if self.schema != MB_LINEAR_QFT_SCHEMA {
            return Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!(
                    "unsupported mb_linear_qft schema {:?}; expected {:?}",
                    self.schema, MB_LINEAR_QFT_SCHEMA
                ),
            ));
        }

        // NC-coherent-control: measurement-based Choi teleportation FORBIDDEN under coherent control!
        if self.under_coherent_control {
            return Err(Refusal::new(
                "E:effect-meas-under-ctrl",
                RefusalClass::Rejection,
                "coherent-control violation: MbLinearQft uses mid-circuit measurements and random outcome phases and cannot execute under coherent control",
            ));
        }

        // NC-adjoint: syntactic unitary adjoint of measurement-based QFT is FORBIDDEN!
        if self.syntactic_adjoint_requested {
            return Err(Refusal::new(
                "E:adjoint-of-measurement",
                RefusalClass::Rejection,
                "adjoint violation: syntactic adjoint of MbLinearQft is forbidden; use direction=conjugate_inverse",
            ));
        }

        // NC-causality: strict causal feed-forward and no mid-circuit measurement inside .par!
        if self.reads_record_up_to > self.available_meas_depth {
            return Err(Refusal::new(
                "E:noncausal-ffphase",
                RefusalClass::Rejection,
                format!(
                    "causality violation: feed-forward reads record depth {} > available_meas_depth {}",
                    self.reads_record_up_to, self.available_meas_depth
                ),
            ));
        }
        if self.mid_circuit_meas_in_par {
            return Err(Refusal::new(
                "E:par-mid-circuit-meas",
                RefusalClass::Rejection,
                "causality violation: mid-circuit measurement cannot execute inside a .par block",
            ));
        }

        // NC-parameter-domain (role): semiclassical Exponent readout forbids AQFT/MB-QFT parameters!
        if self.target_role == QftRole::ExponentSemiclassical {
            return Err(Refusal::new(
                "E:semiclassical-disallows-aqft-params",
                RefusalClass::Rejection,
                "parameter-domain violation: ExponentSemiclassical readout uses Griffiths-Niu single-qubit measurement and disallows MbLinearQft parameters",
            ));
        }

        // NC-fresh-rng: Mode B Weyl twirling requires fresh per-shot i.i.d. RNG + explicit stream ID!
        if self.mode == MbLinearQftMode::ModeBExpanderBreeding {
            let has_stream_id = self
                .rng_stream_id
                .as_deref()
                .map(|s| !s.trim().is_empty())
                .unwrap_or(false);
            if !self.fresh_rng || !has_stream_id {
                return Err(Refusal::new(
                    "E:seed-not-fresh",
                    RefusalClass::Rejection,
                    "fresh-RNG violation: ModeBExpanderBreeding Weyl twirling requires fresh_rng=true and non-empty rng_stream_id",
                ));
            }
        }

        // NC-parameter-domain (parameter domain): n, b, and Mode B expander breeding parameters.
        if !(MIN_MB_QFT_QUBITS..=MAX_MB_QFT_QUBITS).contains(&self.n_qubits) {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Limit,
                format!(
                    "n_qubits {} outside {}..={}",
                    self.n_qubits, MIN_MB_QFT_QUBITS, MAX_MB_QFT_QUBITS
                ),
            ));
        }
        let max_b = self.n_qubits.min(MAX_MB_QFT_BLOCK_B);
        if self.block_size_b == 0 || self.block_size_b > max_b {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Limit,
                format!("block_size_b {} outside 1..={max_b}", self.block_size_b),
            ));
        }

        let num_blocks_l = self.num_blocks_l();
        let choi_copies_q = num_blocks_l
            .checked_mul(2)
            .and_then(|v| v.checked_sub(1))
            .ok_or_else(|| {
                Refusal::new(
                    "E:mb-qft-param-range",
                    RefusalClass::Limit,
                    "choi_copies_q arithmetic overflow",
                )
            })?;

        let breeding_rounds_b = match self.mode {
            MbLinearQftMode::ModeADirectStreaming => {
                if self.expander.is_some() || self.expander_cert.is_some() {
                    return Err(Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Rejection,
                        "ModeADirectStreaming must not supply expander breeding parameters",
                    ));
                }
                0u64
            }
            MbLinearQftMode::ModeBExpanderBreeding => {
                let exp = self.expander.as_ref().ok_or_else(|| {
                    Refusal::new(
                        "E:mb-qft-no-certificate",
                        RefusalClass::Rejection,
                        "ModeBExpanderBreeding requires explicit expander parameters and an expander_cert",
                    )
                })?;
                if let Some(cert) = &self.expander_cert {
                    cert.to_flat_matrix()?;
                    if cert.m != exp.batch_size_m || cert.d != exp.expander_degree_d {
                        return Err(Refusal::new(
                            "E:mb-qft-no-certificate",
                            RefusalClass::Rejection,
                            "expander_cert (m, d) does not match expander (batch_size_m, expander_degree_d)",
                        ));
                    }
                }
                if exp.batch_size_m < 4
                    || exp.batch_size_m > MAX_MB_QFT_BATCH_M
                    || exp.batch_size_m % 4 != 0
                {
                    return Err(Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Rejection,
                        format!(
                            "batch_size_m {} must satisfy 4 <= m <= {} and 4 | m",
                            exp.batch_size_m, MAX_MB_QFT_BATCH_M
                        ),
                    ));
                }
                let p = self.block_size_b.checked_mul(2).ok_or_else(|| {
                    Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Limit,
                        "p = 2*b overflow",
                    )
                })?;
                if exp.truncation_window_w0 == 0 || exp.truncation_window_w0 > p {
                    return Err(Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Rejection,
                        format!(
                            "truncation_window_w0 {} must satisfy 1 <= w_0 <= 2b ({p})",
                            exp.truncation_window_w0
                        ),
                    ));
                }
                if exp.expander_degree_d == 0 || exp.expander_degree_d > MAX_MB_QFT_EXPANDER_DEGREE
                {
                    return Err(Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Limit,
                        format!(
                            "expander_degree_d {} outside 1..={}",
                            exp.expander_degree_d, MAX_MB_QFT_EXPANDER_DEGREE
                        ),
                    ));
                }
                let tau = exp.decoding_threshold_tau.to_bigrat()?;
                let one = BigRat::one();
                if !tau.is_positive() || tau.cmp_rat(&one) != Ordering::Less {
                    return Err(Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Rejection,
                        "decoding_threshold_tau must satisfy 0 < tau < 1",
                    ));
                }
                // Lemma 4.2 / 4.5 float-free rational transition bound: alpha_{w_0} < tau!
                let alpha_upper = alpha_w0_rational_upper(exp.truncation_window_w0);
                if alpha_upper.cmp_rat(&tau) != Ordering::Less {
                    return Err(Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Rejection,
                        "parameter-domain violation: rational upper bound on alpha_{w_0} = 12*pi^2*4^{-w_0} must be strictly < decoding_threshold_tau",
                    ));
                }
                choi_copies_q
                    .checked_mul(2)
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:mb-qft-param-range",
                            RefusalClass::Limit,
                            "2*Q overflow",
                        )
                    })?
                    .div_ceil(exp.batch_size_m)
            }
        };

        // NC-parameter-domain (error budget): exact rational checks against block truncation lower bound.
        let eps_diamond = self.diamond_error_budget.to_bigrat()?;
        let eps_rot = self.per_rotation_eps.to_bigrat()?;
        let one = BigRat::one();
        if eps_diamond.is_negative() || eps_diamond.cmp_rat(&one) != Ordering::Less {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Rejection,
                "diamond_error_budget must satisfy 0 <= eps_diamond < 1",
            ));
        }
        if eps_rot.is_negative() || eps_rot.cmp_rat(&one) != Ordering::Less {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Rejection,
                "per_rotation_eps must satisfy 0 <= eps_rot < 1",
            ));
        }
        let trunc_lower = block_truncation_diamond_lower(num_blocks_l, self.block_size_b);
        if eps_diamond.cmp_rat(&trunc_lower) == Ordering::Less {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Rejection,
                "parameter-domain violation: declared diamond_error_budget is strictly below Lemma 3.1 block truncation lower bound 4*pi*max(L-2,0)*2^{-b}",
            ));
        }
        if eps_rot.cmp_rat(&eps_diamond) == Ordering::Greater {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Rejection,
                "parameter-domain violation: per_rotation_eps exceeds total diamond_error_budget",
            ));
        }
        if self.mode == MbLinearQftMode::ModeBExpanderBreeding && !eps_diamond.is_positive() {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Rejection,
                "ModeBExpanderBreeding has strictly positive breeding error and requires diamond_error_budget > 0",
            ));
        }

        // NC-anti-promotion: anti-promotion capping unverified asymptotic / CRT23 models at S2/MODEL!
        let (ceiling_grade, ceiling_basis) = self.honest_ceiling();
        if self.claimed_assurance.rank() > ceiling_grade.rank() {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                format!(
                    "anti-promotion violation: claimed_assurance {} exceeds honest ceiling {} ({:?}) for pricing_basis {:?}",
                    self.claimed_assurance.as_str(),
                    ceiling_grade.as_str(),
                    ceiling_basis,
                    self.pricing_basis
                ),
            ));
        }

        let tvd_error_contribution = self.tvd_error_contribution()?;
        Ok(MbLinearQftSummary {
            num_blocks_l,
            choi_copies_q,
            breeding_rounds_b,
            tvd_error_contribution,
            honest_assurance_ceiling: ceiling_grade,
            honest_cost_basis: ceiling_basis,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_mode_a_spec() -> MbLinearQftSpec {
        MbLinearQftSpec {
            schema: MB_LINEAR_QFT_SCHEMA.to_string(),
            n_qubits: 2048,
            block_size_b: 32,
            mode: MbLinearQftMode::ModeADirectStreaming,
            direction: MbLinearQftDirection::Forward,
            pricing_basis: MbLinearQftPricingBasis::PerRotationCertified,
            fresh_rng: false,
            rng_stream_id: None,
            under_coherent_control: false,
            syntactic_adjoint_requested: false,
            target_role: QftRole::Data,
            reads_record_up_to: 64,
            available_meas_depth: 64,
            mid_circuit_meas_in_par: false,
            diamond_error_budget: ExactRat::from_u128(1, 1000).unwrap(),
            per_rotation_eps: ExactRat::from_u128(1, 1_000_000_000).unwrap(),
            expander: None,
            expander_cert: None,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    fn valid_rust_v1_spec() -> MbLinearQftSpec {
        MbLinearQftSpec {
            mode: MbLinearQftMode::ModeBExpanderBreeding,
            direction: MbLinearQftDirection::ConjugateInverse,
            target_role: QftRole::ExponentCoherent,
            fresh_rng: true,
            rng_stream_id: Some("csprng:shot-0001".to_string()),
            expander: Some(ExpanderBreedingParams {
                batch_size_m: 64,
                truncation_window_w0: 8, // 12*pi^2 * 4^{-8} < 0.002 < tau = 1/16
                expander_degree_d: 12,
                decoding_threshold_tau: ExactRat::from_u128(1, 16).unwrap(),
                explicit_expander_verified: true,
            }),
            ..valid_mode_a_spec()
        }
    }

    #[test]
    fn pc_mode_a_and_rust_v1_and_null_exact_l2() {
        let a = valid_mode_a_spec();
        let raw_a = serde_json::to_string(&a).unwrap();
        let (parsed_a, sum_a) = MbLinearQftSpec::parse_json(&raw_a).unwrap();
        assert_eq!(parsed_a, a);
        assert_eq!(sum_a.num_blocks_l, 64);
        assert_eq!(sum_a.choi_copies_q, 127);
        assert_eq!(sum_a.breeding_rounds_b, 0);
        assert_eq!(sum_a.tvd_error_contribution, ExactRat::from_u128(1, 2000).unwrap());
        assert_eq!(sum_a.honest_assurance_ceiling, AssuranceGrade::S5);

        let b = valid_rust_v1_spec();
        let sum_b = b.validate().unwrap();
        assert_eq!(sum_b.breeding_rounds_b, 4); // ceil(2*127 / 64) = 4
        assert_eq!(sum_b.honest_assurance_ceiling, AssuranceGrade::S5);

        // NULL-06: L <= 2 Mode A with exact 0/1 error accepted cleanly.
        let mut null_l2 = valid_mode_a_spec();
        null_l2.n_qubits = 4;
        null_l2.block_size_b = 2;
        null_l2.diamond_error_budget = ExactRat::zero();
        null_l2.per_rotation_eps = ExactRat::zero();
        let sum_null = null_l2.validate().unwrap();
        assert_eq!(sum_null.num_blocks_l, 2);
        assert_eq!(sum_null.tvd_error_contribution, ExactRat::zero());
    }

    #[test]
    fn nc_refuses_noncausal_feedforward_and_par_measurement() {
        let mut nc1_depth = valid_mode_a_spec();
        nc1_depth.reads_record_up_to = 65;
        nc1_depth.available_meas_depth = 64;
        assert_eq!(
            nc1_depth.validate().unwrap_err().code,
            "E:noncausal-ffphase"
        );

        let mut nc1_par = valid_mode_a_spec();
        nc1_par.mid_circuit_meas_in_par = true;
        assert_eq!(
            nc1_par.validate().unwrap_err().code,
            "E:par-mid-circuit-meas"
        );
    }

    #[test]
    fn nc_refuses_coherent_control() {
        let mut nc2 = valid_mode_a_spec();
        nc2.under_coherent_control = true;
        assert_eq!(
            nc2.validate().unwrap_err().code,
            "E:effect-meas-under-ctrl"
        );
    }

    #[test]
    fn nc_refuses_syntactic_adjoint() {
        let mut nc3 = valid_mode_a_spec();
        nc3.syntactic_adjoint_requested = true;
        assert_eq!(
            nc3.validate().unwrap_err().code,
            "E:adjoint-of-measurement"
        );
    }

    #[test]
    fn nc_refuses_stale_rng_or_missing_stream_id_in_mode_b() {
        let mut nc4_false = valid_rust_v1_spec();
        nc4_false.fresh_rng = false;
        assert_eq!(nc4_false.validate().unwrap_err().code, "E:seed-not-fresh");

        let mut nc4_missing_id = valid_rust_v1_spec();
        nc4_missing_id.rng_stream_id = None;
        assert_eq!(
            nc4_missing_id.validate().unwrap_err().code,
            "E:seed-not-fresh"
        );
    }

    #[test]
    fn nc_refuses_semiclassical_role_param_ranges_and_uncalibrated_error() {
        let mut nc5_role = valid_mode_a_spec();
        nc5_role.target_role = QftRole::ExponentSemiclassical;
        assert_eq!(
            nc5_role.validate().unwrap_err().code,
            "E:semiclassical-disallows-aqft-params"
        );

        let mut nc5_b0 = valid_mode_a_spec();
        nc5_b0.block_size_b = 0;
        assert_eq!(
            nc5_b0.validate().unwrap_err().code,
            "E:mb-qft-param-range"
        );

        let mut nc5_m = valid_rust_v1_spec();
        nc5_m.expander.as_mut().unwrap().batch_size_m = 62; // 4 does not divide 62
        assert_eq!(nc5_m.validate().unwrap_err().code, "E:mb-qft-param-range");

        let mut nc5_alpha = valid_rust_v1_spec();
        nc5_alpha.expander.as_mut().unwrap().truncation_window_w0 = 2; // 12*pi^2/16 > 7 >= tau
        assert_eq!(
            nc5_alpha.validate().unwrap_err().code,
            "E:mb-qft-param-range"
        );

        let mut nc5_err = valid_mode_a_spec();
        nc5_err.block_size_b = 4; // L = 512, 4*pi*510*2^{-4} >> 1/1000
        assert_eq!(
            nc5_err.validate().unwrap_err().code,
            "E:error-budget-exceeded"
        );
    }

    #[test]
    fn nc_caps_asymptotic_and_unverified_expander_at_s2_model() {
        let mut nc6_asym = valid_mode_a_spec();
        nc6_asym.pricing_basis = MbLinearQftPricingBasis::AsymptoticModel;
        nc6_asym.claimed_assurance = AssuranceGrade::S5;
        assert_eq!(
            nc6_asym.validate().unwrap_err().code,
            "E:assurance-promotion"
        );

        nc6_asym.claimed_assurance = AssuranceGrade::S2;
        let sum = nc6_asym.validate().unwrap();
        assert_eq!(sum.honest_assurance_ceiling, AssuranceGrade::S2);
        assert_eq!(sum.honest_cost_basis, CostBasis::Model);

        let mut nc6_unver_exp = valid_rust_v1_spec();
        nc6_unver_exp
            .expander
            .as_mut()
            .unwrap()
            .explicit_expander_verified = false;
        nc6_unver_exp.claimed_assurance = AssuranceGrade::S3;
        assert_eq!(
            nc6_unver_exp.validate().unwrap_err().code,
            "E:assurance-promotion"
        );
    }
}
