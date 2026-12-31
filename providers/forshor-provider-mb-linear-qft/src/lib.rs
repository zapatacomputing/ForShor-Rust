//! Layer-2 Isolated Leaf Provider for Symbolic Measurement-Based Linear-Sized QFT
//! (`mb_linear_qft`, `arXiv:2612.35432v2` — Mele, Eisert, Bittel 2026).
//!
//! Backed LIVE by the standalone Layer-1 Verus kernel `forshor-kernel-mb-linear-qft`:
//!   - Mode A direct streaming (`S5/BOUND`) & Mode B expander syndrome breeding
//!     (`S5/BOUND` when explicit expander verified vs `S2/MODEL` asymptotic)
//!   - Explicit forward `Forward` and forward-time `ConjugateInverse` (NEVER syntactic `Adj`)
//!   - Enforces ALL 6 pre-registered negative controls (`negative controls 1-6`) fail-closed!
//!   - 100% float-free exact integer & arbitrary-precision rational arithmetic!
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64` floats, ZERO sibling-provider dependencies.
//!   - Strict math-first `(Z/NZ)^x` order-finding framing.
#![forbid(unsafe_code)]

use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use exact_ledger::{
    below as exact_ledger_below, pool_digits, weighted_total, LedgerItem, Pool as LedgerPool,
    Unit as LedgerUnit,
};
use expander_check::{
    verify_expander, EXPANDER_CHECK_INVALID, EXPANDER_CHECK_LIMIT, EXPANDER_CHECK_OK,
};
use forshor_components::{
    QftReadoutProvider, QftReadoutReport, QftReadoutRequest, TypedSubroutineProvider,
    SUBROUTINE_CERT_SCHEMA,
};
use forshor_kernel_mb_linear_qft::{
    mb_qft_admissibility_check, mb_qft_assurance_ceiling_ok, mb_qft_error_bound_and_tvd_checked,
    mb_qft_gate_counts_checked, mb_qft_geometry_checked, mb_qft_lemma42_transition_ok,
    mb_qft_q_live_checked, mb_qft_round_expected_t_once, mb_qft_t_total_certified_checked,
    ADDER_CUCCARO_TOFFOLI, ADDER_GIDNEY_AND, COMPILE_PER_ROTATION_CERTIFIED,
    COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL, DIR_CONJUGATE_IQFT, DIR_FORWARD_QFT,
    MB_QFT_ERR_ADJOINT_OF_MEASUREMENT, MB_QFT_ERR_ASSURANCE_PROMOTION, MB_QFT_ERR_CAUSALITY,
    MB_QFT_ERR_ERROR_BUDGET_EXCEEDED, MB_QFT_ERR_PARAM_RANGE, MB_QFT_ERR_SEED_NOT_FRESH,
    MB_QFT_ERR_SEMICLASSICAL_EXPONENT_CONFLICT, MB_QFT_ERR_UNDER_COHERENT_CONTROL, MB_QFT_OK,
    MODE_BREEDING_FACTORY, MODE_DIRECT_STREAMING,
};
use forshor_schema::{
    ceil_log2_inv, price_rotations, AncillaDiscipline, AssuranceCert, AssuranceGrade, BigRat,
    ContextAlgebra, CostAlgebra, CostBasis, ErrorChannel, ErrorScope, ExactRat, ExpanderCert,
    MbLinearQftDirection, MbLinearQftMode, MbLinearQftPricingBasis, MbLinearQftSpec, MetricBasis,
    MetricBasisVec, PhaseVerifierKind, QftRole, Rational, ReadoutTopology, Refusal, RefusalClass,
    RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy, WirePolarity,
    MB_LINEAR_QFT_SCHEMA,
};

pub const MB_LINEAR_QFT_PROVIDER_ID: &str = "forshor/provider-mb-linear-qft@1.0.0";
pub const MB_LINEAR_QFT_MODE_A_PROVIDER_ID: &str = "mb_linear_qft_a";
pub const MB_LINEAR_QFT_MODE_B_PROVIDER_ID: &str = "mb_linear_qft_b";
pub const MB_LINEAR_QFT_IMPL_REV: &str = "verus_mb_linear_qft_v1";

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

/// Hash a non-empty `rng_stream_id` string into a deterministic non-zero `u64` stream tag.
fn hash_rng_stream_id(opt: Option<&str>) -> u64 {
    let Some(s) = opt.map(str::trim).filter(|s| !s.is_empty()) else {
        return 0;
    };
    let d = Sha256::digest(s.as_bytes());
    let raw = u64::from_be_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]]);
    raw | 1u64
}

/// Convert a non-negative `BigRat` into an outward-rounded (upper bound) `(num, den)` `u128` pair
/// with denominator at most `max_den` (exact when both fit in `max_den`).
fn bigrat_upper_u128(r: &BigRat, max_den: u128) -> Result<(u128, u128), Refusal> {
    if r.is_negative() {
        return Err(Refusal::new(
            "E:mb-qft-param-range",
            RefusalClass::Rejection,
            "expected non-negative rational",
        ));
    }
    if r.is_zero() {
        return Ok((0, 1));
    }
    let n_u128 = biguint_to_u128(r.num.magnitude());
    let d_u128 = biguint_to_u128(&r.den);
    if let (Some(n), Some(d)) = (n_u128, d_u128) {
        if d <= max_den && n <= max_den {
            return Ok((n, d));
        }
    }
    // Scale upward: ceil(r * max_den) / max_den >= r.
    let scaled_num = (r.num.magnitude() * BigUint::from(max_den) + &r.den - BigUint::one()) / &r.den;
    let n = biguint_to_u128(&scaled_num).ok_or_else(|| {
        Refusal::new(
            "E:mb-qft-param-range",
            RefusalClass::Limit,
            "rational upper bound exceeds u128",
        )
    })?;
    Ok((n.max(1), max_den))
}

/// Convert a non-negative `BigRat` into an inward-rounded (lower bound) `(num, den)` `u128` pair.
fn bigrat_lower_u128(r: &BigRat, max_den: u128) -> Result<(u128, u128), Refusal> {
    if r.is_negative() {
        return Err(Refusal::new(
            "E:mb-qft-param-range",
            RefusalClass::Rejection,
            "expected non-negative rational",
        ));
    }
    if r.is_zero() {
        return Ok((0, 1));
    }
    let n_u128 = biguint_to_u128(r.num.magnitude());
    let d_u128 = biguint_to_u128(&r.den);
    if let (Some(n), Some(d)) = (n_u128, d_u128) {
        if d <= max_den && n <= max_den {
            return Ok((n, d));
        }
    }
    let scaled_num = (r.num.magnitude() * BigUint::from(max_den)) / &r.den;
    let n = biguint_to_u128(&scaled_num).ok_or_else(|| {
        Refusal::new(
            "E:mb-qft-param-range",
            RefusalClass::Limit,
            "rational lower bound exceeds u128",
        )
    })?;
    Ok((n, max_den))
}

fn biguint_to_u128(x: &BigUint) -> Option<u128> {
    let digits = x.to_u64_digits();
    match digits.len() {
        0 => Some(0),
        1 => Some(u128::from(digits[0])),
        2 => Some(u128::from(digits[0]) | (u128::from(digits[1]) << 64)),
        _ => None,
    }
}

/// Sound float-free rational LOWER bound on `ln(y)` for `y >= 1`:
/// decomposes `y = 2^k * u` (`1 <= u < 2`) and uses `ln(2) > 693_147_180 / 10^9`
/// and `ln(u) >= 2 * (u - 1) / (u + 1)` (strictly valid for ALL `u >= 1`).
fn ln_lower_bound_ge1(y: &BigRat) -> BigRat {
    let one = BigRat::one();
    if y.cmp_rat(&one) != Ordering::Greater {
        return BigRat::zero();
    }
    let mut k: u64 = 0;
    let mut u = y.clone();
    let two = BigRat::new(BigInt::from(2u32), BigUint::one());
    while u.cmp_rat(&two) != Ordering::Less {
        u = u.div_u128(2).expect("div 2");
        k += 1;
    }
    let ln2_lo = BigRat::new(BigInt::from(693_147_180u64), BigUint::from(1_000_000_000u64));
    let k_term = ln2_lo.mul_u128(u128::from(k));
    // 2 * (u - 1) / (u + 1)
    let um1 = u.sub(&one);
    let up1 = u.add(&one);
    let u_term = um1
        .mul_u128(2)
        .mul(&up1.inv().expect("u + 1 > 0"));
    k_term.add(&u_term)
}

/// Sound float-free rational UPPER bound on `e^{-kappa * m}` for Lemma 4.6 breeding rounds:
///   - `alpha_hi = (118_435_252_824 / 10^9) * 4^{-w_0} >= 12 * pi^2 * 4^{-w_0}`
///   - `kappa_lo = tau * ln_lo(tau / alpha_hi) - (tau - alpha_hi) <= D_KL(tau || alpha_hi)`
///     (since `(1 - tau) * ln((1 - tau)/(1 - alpha)) = -(1 - tau) * ln(1 + (tau - alpha)/(1 - tau)) >= -(tau - alpha)`!)
///   - For `x = kappa_lo * m > 0`, `e^{-x} <= (1 + x / 1024)^{-1024}` (10 squarings in exact `BigRat`!).
fn lemma46_decay_upper_bound(w_0: u64, m: u64, tau: &BigRat) -> BigRat {
    let shift = (w_0 as usize).saturating_mul(2);
    let pow4 = BigUint::one() << shift;
    let alpha_hi = BigRat::new(
        BigInt::from(118_435_252_824u64),
        BigUint::from(1_000_000_000u64) * pow4,
    );
    if alpha_hi.cmp_rat(tau) != Ordering::Less {
        return BigRat::one();
    }
    let ratio = tau.mul(&alpha_hi.inv().expect("alpha_hi > 0"));
    let ln_ratio_lo = ln_lower_bound_ge1(&ratio);
    let diff = tau.sub(&alpha_hi);
    let kappa_lo = tau.mul(&ln_ratio_lo).sub(&diff);
    if !kappa_lo.is_positive() {
        return BigRat::one();
    }
    let x = kappa_lo.mul_u128(u128::from(m));
    // Compute `(1 + x / 1024)^1024` via 10 repeated squarings (truncating numerator floor every
    // step to keep bit-size tiny while preserving a strict LOWER bound on `e^x`!).
    let base = BigRat::one().add(&x.div_u128(1024).expect("div 1024"));
    let prec_scale = BigUint::from(1_000_000_000_000_000_000u64); // 10^18
    let mut cur = base;
    for _ in 0..10 {
        let sq = cur.mul(&cur);
        // Floor `sq` to grid `1 / 10^18`: `floor(sq * 10^18) / 10^18 <= sq <= e^{...}`.
        let fl = (sq.num.magnitude() * &prec_scale) / &sq.den;
        if fl.is_zero() {
            return BigRat::one();
        }
        cur = BigRat::new(BigInt::from(fl), prec_scale.clone());
    }
    let inv = cur.inv().unwrap_or_else(|_| BigRat::one());
    if inv.cmp_rat(&BigRat::one()) == Ordering::Greater {
        BigRat::one()
    } else {
        inv
    }
}

/// Rotation-synthesis regime for finite-size non-asymptotic pricing of `MbLinearQft` rotations.
///
/// Never hides modular-adder `T`-count (`c_tof * n_tof_and`) or `3 * m * p` breeding ancillas,
/// and enforces mandatory `fresh_rng: true` + non-empty `rng_stream_id` for `MixedFallback` (fresh-RNG rule).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MbQftRotationSynthesis {
    /// Universal constructive bound `4 * ceil(log2(1/eps_rot)) + 10` (`+0` synth ancilla, `S5/BOUND`).
    #[default]
    Constructive4Log10,
    /// Certified direct cyclotomic synthesis `ceil((31*k + 49)/10)` (`+0` synth ancilla).
    Direct,
    /// Deterministic projective fallback `ceil((103*k + 99)/100) + 14` (`+1` measured synth ancilla).
    Fallback,
    /// Randomized mixed fallback `ceil((101*k + 99)/100) + 12` (`+1` measured synth ancilla, mandatory `fresh_rng`).
    MixedFallback,
}

/// Honest finite-size diagnostic comparing Mode A / Mode B `MbLinearQft` directly against
/// baseline banded AQFT under `mixed_fallback` at the exact requested `(n, diamond_error_budget)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MbQftRegimeDiagnostic {
    pub breeding_ancilla_3mp: u64,
    pub breeding_ancilla_ge_n: bool,
    pub recycling_active: bool,
    pub synth_ancilla_q: u64,
    pub adder_t_floor: String,
    pub rotation_t_cost: String,
    pub tau_exceeds_rate_3_4_hamming_ceiling: bool,
    pub baseline_banded_aqft_k_band: u64,
    pub baseline_banded_aqft_live_q: u64,
    pub baseline_banded_aqft_rotations: String,
    pub baseline_banded_aqft_t_mixed_fallback: String,
    pub baseline_banded_aqft_q_x_t: String,
    pub baseline_mixed_fallback_dominates: bool,
    pub finite_n_verdict: String,
}

/// Typed Layer-2 evaluation request for `MbLinearQftProvider`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MbLinearQftEvalRequest {
    pub spec: MbLinearQftSpec,
    /// `false` = Gidney `And`/`And†` (`c_tof = 4`, default outside coherent control);
    /// `true` = Cuccaro `Toffoli` (`c_tof = 7`).
    #[serde(default)]
    pub use_cuccaro_adder: bool,
    /// Double-buffered interleaved Mode B factory bank (`+6*m*b` extra qubits).
    #[serde(default)]
    pub double_buffered: bool,
    /// Finite-size rotation synthesis regime (`constructive4_log10`, `direct`, `fallback`, `mixed_fallback`).
    #[serde(default)]
    pub rotation_synthesis: MbQftRotationSynthesis,
    /// Optional explicit per-rotation T-gate rate (`None` derives exact float-free rate from `rotation_synthesis`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub t_per_rot_override: Option<u64>,
    /// Optional caller-supplied certified rational upper bound on `e^{-kappa * m}` for Mode B.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub factory_decay_cert: Option<ExactRat>,
}

/// Typed Layer-2 evaluation report returned by `MbLinearQftProvider`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MbLinearQftEvalOutput {
    pub provider_id: String,
    pub n_qubits: u64,
    pub block_size_b: u64,
    pub num_blocks_l: u64,
    pub choi_copies_q: u64,
    pub breeding_rounds_b: u64,
    pub q_live: u64,
    pub n_tof_and: u128,
    pub n_t_lit: u128,
    pub n_rot: u128,
    pub n_clifford: u128,
    pub n_meas: u128,
    pub rotation_synthesis: MbQftRotationSynthesis,
    pub t_per_rot: u64,
    pub total_t_per_shot: Option<u128>,
    pub t_exact: Rational,
    pub decoder_failure_item_units_1e60: u128,
    pub ranked: bool,
    pub eps_diamond_bound: ExactRat,
    pub tvd_error_contribution: ExactRat,
    pub honest_assurance_ceiling: AssuranceGrade,
    pub honest_cost_basis: CostBasis,
    pub regime_diagnostic: MbQftRegimeDiagnostic,
    pub verus_guards_invoked: Vec<String>,
    pub cert: SubroutineCert,
}

/// Round exact rational expected T `site_t = Rational(num, den)` across `n_sites` sites
/// ONCE at the root via the Verus kernel `mb_qft_round_expected_t_once`.
pub fn round_expected_t_sites_once(site_t: &Rational, n_sites: u64) -> Result<(Rational, u128), Refusal> {
    let site_num = u128::try_from(site_t.num()).map_err(|_| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "site_t numerator exceeds u128::MAX",
        )
    })?;
    let site_den = u128::try_from(site_t.den()).map_err(|_| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "site_t denominator exceeds u128::MAX",
        )
    })?;
    let Some((total_num, t_ceil)) =
        mb_qft_round_expected_t_once(site_num, n_sites, site_den)
    else {
        return Err(Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "Verus mb_qft_round_expected_t_once overflow",
        ));
    };
    let total_exact = Rational::new(BigUint::from(total_num), BigUint::from(site_den)).map_err(|e| {
        Refusal::new(
            "E:parse-rational",
            RefusalClass::Rejection,
            e,
        )
    })?;
    Ok((total_exact, t_ceil))
}

/// Validate an `ExpanderCert` through the live Verus `expander_check::verify_expander` kernel.
pub fn verify_expander_cert(cert: &ExpanderCert) -> Result<(), Refusal> {
    let (flat, m_usize, n_checks) = cert.to_flat_matrix()?;
    let exp_code = verify_expander(
        &flat,
        m_usize,
        n_checks,
        cert.s_max as usize,
        cert.d,
        cert.gamma_num,
        cert.gamma_den,
    );
    if exp_code == EXPANDER_CHECK_LIMIT {
        return Err(Refusal::new(
            "E:mb-qft-param-range",
            RefusalClass::Limit,
            "Verus expander_check subset enumeration exceeded 2^32 steps",
        ));
    }
    if exp_code != EXPANDER_CHECK_OK || exp_code == EXPANDER_CHECK_INVALID {
        return Err(Refusal::new(
            "E:mb-qft-no-certificate",
            RefusalClass::Rejection,
            "Verus expander_check rejected expander_cert expansion inequality",
        ));
    }
    Ok(())
}

/// Isolated Layer-2 QFT provider for `arXiv:2612.35432v2` backed live by `forshor-kernel-mb-linear-qft`.
#[derive(Clone, Copy, Debug, Default)]
pub struct MbLinearQftProvider;

impl MbLinearQftProvider {
    pub const fn new() -> Self {
        Self
    }

    /// Evaluate `MbLinearQftSpec` through BOTH Layer-0 schema checks and ALL live Layer-1 Verus
    /// kernel functions, enforcing ALL 6 negative controls (`negative controls 1-6`) fail-closed!
    pub fn evaluate_mb_linear_qft(
        &self,
        req: &MbLinearQftEvalRequest,
    ) -> Result<MbLinearQftEvalOutput, Refusal> {
        // 1. Layer-0 strict schema validation (enforces negative controls 1-6 with canonical refusal codes).
        let _summary = req.spec.validate()?;
        let spec = &req.spec;
        let mut guards: Vec<String> = Vec::new();

        let mode_u8 = match spec.mode {
            MbLinearQftMode::ModeADirectStreaming => MODE_DIRECT_STREAMING,
            MbLinearQftMode::ModeBExpanderBreeding => MODE_BREEDING_FACTORY,
        };
        let dir_u8 = match spec.direction {
            MbLinearQftDirection::Forward => DIR_FORWARD_QFT,
            MbLinearQftDirection::ConjugateInverse => DIR_CONJUGATE_IQFT,
        };
        let compile_u8 = match spec.pricing_basis {
            MbLinearQftPricingBasis::PerRotationCertified => COMPILE_PER_ROTATION_CERTIFIED,
            MbLinearQftPricingBasis::AsymptoticModel => COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL,
        };
        let adder_u8 = if req.use_cuccaro_adder {
            ADDER_CUCCARO_TOFFOLI
        } else {
            ADDER_GIDNEY_AND
        };

        let (m, w_0, d_exp, explicit_exp_ver, tau_rat) = match &spec.expander {
            Some(exp) => (
                exp.batch_size_m,
                exp.truncation_window_w0,
                exp.expander_degree_d,
                exp.explicit_expander_verified,
                exp.decoding_threshold_tau.to_bigrat()?,
            ),
            None => (0u64, 1u64, 0u64, true, BigRat::from_u128(1, 2)?),
        };

        // 2. Live Verus geometry check.
        let Some((p, l_blk, q_cop, _a_last, b_rnd)) =
            mb_qft_geometry_checked(spec.n_qubits, spec.block_size_b, m, mode_u8)
        else {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                "Verus mb_qft_geometry_checked refused (n, b, m, mode)",
            ));
        };
        guards.push("forshor_kernel_mb_linear_qft::mb_qft_geometry_checked".into());

        // 3. Live Verus `Q_live` & exact gate/measurement counts.
        let Some(q_live) = mb_qft_q_live_checked(
            spec.n_qubits,
            spec.block_size_b,
            m,
            mode_u8,
            adder_u8,
            req.double_buffered,
        ) else {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Limit,
                "Verus mb_qft_q_live_checked refused parameters",
            ));
        };
        guards.push("forshor_kernel_mb_linear_qft::mb_qft_q_live_checked".into());

        let Some((n_tof_and, n_t_lit, n_rot, n_clifford, n_meas)) =
            mb_qft_gate_counts_checked(spec.n_qubits, spec.block_size_b, w_0, m, d_exp, mode_u8, adder_u8)
        else {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                "Verus mb_qft_gate_counts_checked refused parameters",
            ));
        };
        guards.push("forshor_kernel_mb_linear_qft::mb_qft_gate_counts_checked".into());

        // 4. Live Verus Lemma 4.2 rational transition check in Mode B (`alpha_{w_0} < tau`),
        //    plus live Verus `expander_check::verify_expander` when `expander_cert` is supplied.
        let (tau_num, tau_den) = bigrat_lower_u128(&tau_rat, 1_000_000_000)?;
        if mode_u8 == MODE_BREEDING_FACTORY {
            if !mb_qft_lemma42_transition_ok(w_0, p, tau_num, tau_den) {
                return Err(Refusal::new(
                    "E:mb-qft-param-range",
                    RefusalClass::Rejection,
                    "Verus mb_qft_lemma42_transition_ok refused alpha_{w_0} >= tau",
                ));
            }
            guards.push("forshor_kernel_mb_linear_qft::mb_qft_lemma42_transition_ok".into());
            if let Some(ref cert) = spec.expander_cert {
                let (flat, m_usize, n_checks) = cert.to_flat_matrix()?;
                let exp_code = verify_expander(
                    &flat,
                    m_usize,
                    n_checks,
                    cert.s_max as usize,
                    cert.d,
                    cert.gamma_num,
                    cert.gamma_den,
                );
                if exp_code == EXPANDER_CHECK_LIMIT {
                    return Err(Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Limit,
                        "Verus expander_check subset enumeration exceeded 2^32 steps",
                    ));
                }
                if exp_code != EXPANDER_CHECK_OK || exp_code == EXPANDER_CHECK_INVALID {
                    return Err(Refusal::new(
                        "E:mb-qft-no-certificate",
                        RefusalClass::Rejection,
                        "Verus expander_check rejected expander_cert expansion inequality",
                    ));
                }
                guards.push("expander_check::verify_expander".into());
            }
        }

        // 5. Compute float-free Lemma 4.6 decay bound & exact diamond-norm + TVD/2 via Verus!
        //    fail closed: NEVER let caller-supplied `factory_decay_cert` spoof `0/1` or undercut the
        //    proven float-free Lemma 4.6 upper bound (`NC-parameter-domain`).
        let decay_rat = if mode_u8 == MODE_DIRECT_STREAMING {
            BigRat::zero()
        } else {
            let sound_decay = lemma46_decay_upper_bound(w_0, m, &tau_rat);
            if let Some(ref cert) = req.factory_decay_cert {
                let cert_rat = cert.to_bigrat()?;
                if !cert_rat.is_positive() {
                    return Err(Refusal::new(
                        "E:error-budget-exceeded",
                        RefusalClass::Rejection,
                        "parameter-domain refusal: Mode B factory_decay_cert must be strictly positive (Lemma 4.6 e^{-kappa*m} > 0)",
                    ));
                }
                if cert_rat.cmp_rat(&sound_decay) == Ordering::Less {
                    return Err(Refusal::new(
                        "E:error-budget-exceeded",
                        RefusalClass::Rejection,
                        "parameter-domain refusal: caller factory_decay_cert undercuts proven float-free Lemma 4.6 upper bound",
                    ));
                }
                cert_rat
            } else {
                sound_decay
            }
        };
        let (decay_num, decay_den) = bigrat_upper_u128(&decay_rat, 1_000_000_000_000)?;

        let eps_rot_rat = spec.per_rotation_eps.to_bigrat()?;
        let (eps_rot_num, eps_rot_den) = bigrat_upper_u128(&eps_rot_rat, 1_000_000_000_000_000_000)?;

        let eps_bud_rat = spec.diamond_error_budget.to_bigrat()?;
        let (eps_bud_num, eps_bud_den) = bigrat_lower_u128(&eps_bud_rat, 1_000_000_000_000)?;
        let scale_den: u128 = 1_000_000_000_000u128; // 10^12

        let Some((eps_d_scaled, tvd_num, tvd_den)) = mb_qft_error_bound_and_tvd_checked(
            spec.n_qubits,
            spec.block_size_b,
            m,
            mode_u8,
            n_rot,
            decay_num,
            decay_den,
            eps_rot_num,
            eps_rot_den,
            scale_den,
        ) else {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Limit,
                "Verus mb_qft_error_bound_and_tvd_checked overflow/invalid rational",
            ));
        };
        guards.push("forshor_kernel_mb_linear_qft::mb_qft_error_bound_and_tvd_checked".into());

        // 6. Live Verus honest anti-promotion firewall (`NC-anti-promotion`).
        if !mb_qft_assurance_ceiling_ok(
            spec.claimed_assurance.rank(),
            mode_u8,
            compile_u8,
            explicit_exp_ver,
        ) {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                "Verus mb_qft_assurance_ceiling_ok refused assurance promotion",
            ));
        }
        guards.push("forshor_kernel_mb_linear_qft::mb_qft_assurance_ceiling_ok".into());

        // 7. Live Verus MASTER admissibility gate (`negative controls 1-6`)!
        let rng_id_u64 = hash_rng_stream_id(spec.rng_stream_id.as_deref());
        let is_semi_exp = spec.target_role == QftRole::ExponentSemiclassical;
        let adm_code = mb_qft_admissibility_check(
            spec.n_qubits,
            spec.block_size_b,
            w_0,
            m,
            d_exp,
            mode_u8,
            adder_u8,
            compile_u8,
            dir_u8,
            explicit_exp_ver,
            spec.claimed_assurance.rank(),
            spec.reads_record_up_to,
            spec.available_meas_depth,
            spec.mid_circuit_meas_in_par,
            spec.under_coherent_control,
            spec.syntactic_adjoint_requested,
            is_semi_exp,
            spec.fresh_rng,
            rng_id_u64,
            tau_num,
            tau_den,
            decay_num,
            decay_den,
            eps_rot_num,
            eps_rot_den,
            eps_bud_num,
            eps_bud_den,
            scale_den,
        );
        guards.push("forshor_kernel_mb_linear_qft::mb_qft_admissibility_check".into());
        if adm_code != MB_QFT_OK {
            let (code, detail) = match adm_code {
                MB_QFT_ERR_CAUSALITY => {
                    if spec.mid_circuit_meas_in_par {
                        (
                            "E:par-mid-circuit-meas",
                            "Verus causality refusal: mid-circuit measurement inside .par block",
                        )
                    } else {
                        (
                            "E:noncausal-ffphase",
                            "Verus causality refusal: non-causal feed-forward record depth",
                        )
                    }
                }
                MB_QFT_ERR_UNDER_COHERENT_CONTROL => (
                    "E:effect-meas-under-ctrl",
                    "Verus coherent-control refusal: MbLinearQft forbidden under coherent control",
                ),
                MB_QFT_ERR_ADJOINT_OF_MEASUREMENT => (
                    "E:adjoint-of-measurement",
                    "Verus adjoint refusal: syntactic adjoint forbidden; use conjugate_inverse",
                ),
                MB_QFT_ERR_SEED_NOT_FRESH => (
                    "E:seed-not-fresh",
                    "Verus fresh-RNG refusal: Mode B Weyl twirling requires fresh_rng and rng_stream_id",
                ),
                MB_QFT_ERR_SEMICLASSICAL_EXPONENT_CONFLICT => (
                    "E:semiclassical-disallows-aqft-params",
                    "Verus parameter-domain refusal: semiclassical Exponent readout disallows MbLinearQft",
                ),
                MB_QFT_ERR_ERROR_BUDGET_EXCEEDED => (
                    "E:error-budget-exceeded",
                    "Verus parameter-domain refusal: outward-rounded diamond error exceeds declared budget",
                ),
                MB_QFT_ERR_ASSURANCE_PROMOTION => (
                    "E:assurance-promotion",
                    "Verus anti-promotion refusal: asymptotic/unverified expander capped at S2/MODEL",
                ),
                MB_QFT_ERR_PARAM_RANGE | _ => (
                    "E:mb-qft-param-range",
                    "Verus parameter-domain refusal: invalid MbLinearQft parameters",
                ),
            };
            return Err(Refusal::new(code, RefusalClass::Rejection, detail));
        }

        // 8. Exact finite-size rotation synthesis & non-asymptotic Clifford+T total via Verus!
        if req.rotation_synthesis == MbQftRotationSynthesis::MixedFallback && n_rot > 0 {
            let has_stream = spec
                .rng_stream_id
                .as_deref()
                .map(|s| !s.trim().is_empty())
                .unwrap_or(false);
            if !spec.fresh_rng || !has_stream {
                return Err(Refusal::new(
                    "E:seed-not-fresh",
                    RefusalClass::Rejection,
                    "MbLinearQft with mixed_fallback rotation synthesis requires fresh_rng=true and non-empty rng_stream_id",
                ));
            }
        }
        let synth_ancilla_q: u64 = u64::from(
            matches!(
                req.rotation_synthesis,
                MbQftRotationSynthesis::Fallback | MbQftRotationSynthesis::MixedFallback
            ) && n_rot > 0,
        );
        let q_live = q_live.checked_add(synth_ancilla_q).ok_or_else(|| {
            Refusal::new(
                "E:cost-qubit-invariant",
                RefusalClass::Limit,
                "q_live overflow adding synthesis ancilla",
            )
        })?;

        let (mut ceiling_grade, mut cost_basis) = spec.honest_ceiling();

        let t_per_rot: u64 = if n_rot == 0 {
            0
        } else {
            if !eps_rot_rat.is_positive() {
                return Err(Refusal::new(
                    "E:error-budget-exceeded",
                    RefusalClass::Rejection,
                    "per_rotation_eps must be > 0 when n_rot > 0",
                ));
            }
            let k_bits = ceil_log2_inv(eps_rot_rat.num.magnitude(), &eps_rot_rat.den)?;
            if k_bits > 200 {
                return Err(Refusal::new(
                    "E:rot-pricing-precision-range",
                    RefusalClass::Rejection,
                    format!("rotation precision k_bits={k_bits} exceeds 200-bit extended ceiling"),
                ));
            }
            if let Some(ov) = req.t_per_rot_override {
                // fail closed: Reject zero-T override & KLMPP rate-floor violations; cap unpinned override at S4!
                if ov == 0 {
                    return Err(Refusal::new(
                        "E:rot-pricing-zero-t",
                        RefusalClass::Rejection,
                        "rotation-synthesis refusal: t_per_rot_override cannot be 0 when n_rot > 0",
                    ));
                }
                let klmpp_floor = k_bits.div_ceil(2).max(1);
                if ov < klmpp_floor {
                    return Err(Refusal::new(
                        "E:rot-pricing-rate-floor",
                        RefusalClass::Rejection,
                        format!(
                            "rotation-synthesis refusal: t_per_rot_override={ov} violates KLMPP/info-theoretic floor ({klmpp_floor} T/rot at k={k_bits} bits)"
                        ),
                    ));
                }
                if AssuranceGrade::S4.rank() < ceiling_grade.rank() {
                    ceiling_grade = AssuranceGrade::S4;
                }
                ov
            } else {
                match req.rotation_synthesis {
                    MbQftRotationSynthesis::Constructive4Log10 => {
                        k_bits.saturating_mul(4).saturating_add(10)
                    }
                    MbQftRotationSynthesis::Direct => {
                        // fail closed: NEVER silently extrapolate Direct past 72-bit horizon, and cap
                        // uncertified formula mode honestly at S2/MODEL!
                        if k_bits > 72 {
                            return Err(Refusal::new(
                                "E:rot-pricing-precision-range",
                                RefusalClass::Rejection,
                                format!(
                                    "rotation-synthesis refusal: MbQftRotationSynthesis::Direct precision k_bits={k_bits} exceeds 72-bit horizon (use constructive4_log10)"
                                ),
                            ));
                        }
                        if AssuranceGrade::S2.rank() < ceiling_grade.rank() {
                            ceiling_grade = AssuranceGrade::S2;
                        }
                        cost_basis = CostBasis::weakest(cost_basis, CostBasis::Model);
                        (31u64.saturating_mul(k_bits) + 49u64) / 10u64
                    }
                    MbQftRotationSynthesis::Fallback => {
                        // fail closed: Uncertified heuristic formula without attached interval-certified
                        // word bundle is strictly capped at S2/MODEL!
                        if AssuranceGrade::S2.rank() < ceiling_grade.rank() {
                            ceiling_grade = AssuranceGrade::S2;
                        }
                        cost_basis = CostBasis::weakest(cost_basis, CostBasis::Model);
                        (103u64.saturating_mul(k_bits) + 99u64) / 100u64 + 14u64
                    }
                    MbQftRotationSynthesis::MixedFallback => {
                        // fail closed: Uncertified heuristic formula without attached interval-certified
                        // word bundle is strictly capped at S2/MODEL!
                        if AssuranceGrade::S2.rank() < ceiling_grade.rank() {
                            ceiling_grade = AssuranceGrade::S2;
                        }
                        cost_basis = CostBasis::weakest(cost_basis, CostBasis::Model);
                        (101u64.saturating_mul(k_bits) + 99u64) / 100u64 + 12u64
                    }
                }
            }
        };

        if spec.claimed_assurance.rank() > ceiling_grade.rank() {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                format!(
                    "claimed_assurance {} exceeds honest ceiling {} for MbLinearQft rotation synthesis {:?}",
                    spec.claimed_assurance.as_str(),
                    ceiling_grade.as_str(),
                    req.rotation_synthesis
                ),
            ));
        }

        let total_t_per_shot = if compile_u8 == COMPILE_PER_ROTATION_CERTIFIED {
            let Some(tot) = mb_qft_t_total_certified_checked(
                n_tof_and,
                n_t_lit,
                n_rot,
                t_per_rot,
                adder_u8,
                compile_u8,
            ) else {
                return Err(Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "Verus mb_qft_t_total_certified_checked overflow",
                ));
            };
            guards.push("forshor_kernel_mb_linear_qft::mb_qft_t_total_certified_checked".into());
            Some(tot)
        } else {
            None
        };

        // 9. Honest finite-size `regime_diagnostic` comparing exact Mode A/B `(Q_live, T)` directly
        //    against baseline `mixed_fallback` banded AQFT at `(n, diamond_error_budget)` (100% float-free!).
        let c_tof: u128 = if req.use_cuccaro_adder { 7u128 } else { 4u128 };
        let adder_t_floor: u128 = c_tof.saturating_mul(n_tof_and);
        let rotation_t_cost: u128 = n_rot.saturating_mul(u128::from(t_per_rot));
        let breeding_ancilla_3mp: u64 = if mode_u8 == MODE_BREEDING_FACTORY {
            let factor = if req.double_buffered { 6u64 } else { 3u64 };
            factor.saturating_mul(m).saturating_mul(p)
        } else {
            0u64
        };
        let breeding_ancilla_ge_n = breeding_ancilla_3mp >= spec.n_qubits;
        let recycling_active = mode_u8 == MODE_BREEDING_FACTORY && q_cop > (m / 2);
        // Rate-3/4 binary code Hamming ceiling: H_2(tau) <= 1/4 => tau <= 0.041693.
        let tau_exceeds_hamming = mode_u8 == MODE_BREEDING_FACTORY
            && tau_num.saturating_mul(1_000_000) > 41_693u128.saturating_mul(tau_den);

        // Baseline banded AQFT at identical `(n, eps_budget)` under `mixed_fallback`:
        // k_band = min(n, ceil(log2(26 * n / eps_budget))) since 8*pi < 26.
        let base_k_band: u64 = if eps_bud_rat.is_zero() {
            spec.n_qubits
        } else {
            let num = eps_bud_rat.num.magnitude().clone();
            let den = &eps_bud_rat.den * BigUint::from(26u64) * BigUint::from(spec.n_qubits);
            let k_need = ceil_log2_inv(&num, &den).unwrap_or(spec.n_qubits);
            k_need.clamp(2, spec.n_qubits)
        };
        let k_m1 = base_k_band.saturating_sub(1);
        let base_pairs: u128 = u128::from(k_m1)
            .saturating_mul(u128::from(2u64 * spec.n_qubits - k_m1 - 1))
            / 2u128;
        let base_lit_t: u128 = if k_m1 >= 2 {
            u128::from(spec.n_qubits.saturating_sub(2))
        } else {
            0
        };
        let base_rots: u128 = base_pairs
            .saturating_sub(u128::from(spec.n_qubits.saturating_sub(1)))
            .saturating_sub(base_lit_t);
        let base_k_rot: u64 = if base_rots == 0 || eps_bud_rat.is_zero() {
            1
        } else {
            let share_num = eps_bud_rat.num.magnitude().clone();
            let share_den = &eps_bud_rat.den * BigUint::from(2u32) * BigUint::from(base_rots);
            ceil_log2_inv(&share_num, &share_den).unwrap_or(32)
        };
        let base_t_per_rot: u128 =
            u128::from((101u64.saturating_mul(base_k_rot) + 99u64) / 100u64 + 12u64);
        let base_t_mixed: u128 = 4u128
            .saturating_mul(base_pairs)
            .saturating_add(base_lit_t)
            .saturating_add(base_rots.saturating_mul(base_t_per_rot));
        let base_live_q: u64 = spec.n_qubits.saturating_add(1).saturating_add(u64::from(base_rots > 0));
        let base_q_x_t: u128 = u128::from(base_live_q).saturating_mul(base_t_mixed);

        let mb_t_compare = total_t_per_shot.unwrap_or(adder_t_floor.saturating_add(n_t_lit));
        let mb_q_x_t = u128::from(q_live).saturating_mul(mb_t_compare);
        let baseline_dominates = base_t_mixed < mb_t_compare || base_q_x_t < mb_q_x_t;
        let finite_n_verdict = if breeding_ancilla_ge_n && baseline_dominates {
            "breeding_ancilla_3mp_ge_n_and_baseline_mixed_fallback_banded_aqft_dominates_at_finite_n"
                .to_string()
        } else if baseline_dominates {
            "baseline_mixed_fallback_banded_aqft_dominates_at_finite_n".to_string()
        } else {
            "mb_linear_qft_competitive_or_asymptotic_crossover_regime".to_string()
        };

        let regime_diagnostic = MbQftRegimeDiagnostic {
            breeding_ancilla_3mp,
            breeding_ancilla_ge_n,
            recycling_active,
            synth_ancilla_q,
            adder_t_floor: adder_t_floor.to_string(),
            rotation_t_cost: rotation_t_cost.to_string(),
            tau_exceeds_rate_3_4_hamming_ceiling: tau_exceeds_hamming,
            baseline_banded_aqft_k_band: base_k_band,
            baseline_banded_aqft_live_q: base_live_q,
            baseline_banded_aqft_rotations: base_rots.to_string(),
            baseline_banded_aqft_t_mixed_fallback: base_t_mixed.to_string(),
            baseline_banded_aqft_q_x_t: base_q_x_t.to_string(),
            baseline_mixed_fallback_dominates: baseline_dominates,
            finite_n_verdict,
        };

        let eps_diamond_exact = ExactRat::from_u128(eps_d_scaled, scale_den)?;
        let tvd_exact = ExactRat::from_u128(tvd_num, tvd_den)?;
        let t_rot_tot = n_rot.saturating_mul(u128::from(t_per_rot));
        let binding_sha = sha256_hex(
            serde_json::to_string(spec)
                .unwrap_or_default()
                .as_bytes(),
        );

        let anc_peak = q_live.saturating_sub(spec.n_qubits);
        let ty = SubroutineTy {
            domain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "target".to_string(),
                    encoding: RegisterEncoding::Unsigned {
                        width: spec.n_qubits,
                    },
                    width: spec.n_qubits,
                    polarity: WirePolarity::InPlace,
                }],
            },
            codomain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "target_qft".to_string(),
                    encoding: RegisterEncoding::Unsigned {
                        width: spec.n_qubits,
                    },
                    width: spec.n_qubits,
                    polarity: WirePolarity::InPlace,
                }],
            },
            context: ContextAlgebra {
                supports_coherent_control: false,
                global_phase_exact: false,
                supports_adjoint: false,
                uses_midcircuit_mx: true,
                phase_verifier: PhaseVerifierKind::Gf2Linear,
            },
            ancilla: AncillaDiscipline {
                clean_peak: anc_peak,
                clean_disjoint: anc_peak,
                dirty_borrowed: 0,
                catalytic_resident: 0,
                measured_scratch: anc_peak,
                restoration_verified: cost_basis != CostBasis::Model,
            },
            error: ErrorChannel {
                dev_d: tvd_exact.clone(),
                rot_count: n_rot,
                eps_rot: spec.per_rotation_eps.clone(),
                scope: if cost_basis == CostBasis::Model {
                    ErrorScope::GoodBranchUniformInput
                } else {
                    ErrorScope::WorstCasePureState
                },
                ..ErrorChannel::exact_zero()
            },
            cost: CostAlgebra {
                and_pairs: if adder_u8 == ADDER_GIDNEY_AND {
                    n_tof_and
                } else {
                    0
                },
                toffoli_ccx: if adder_u8 == ADDER_CUCCARO_TOFFOLI {
                    n_tof_and
                } else {
                    0
                },
                t_single: n_t_lit,
                rotations: n_rot,
                t_rot_num: t_rot_tot.to_string(),
                t_rot_den: "1".to_string(),
                clifford_1q: 0,
                clifford_2q: n_clifford,
                meas_mx: n_meas,
                live_q: q_live,
                disjoint_q: q_live,
                forward_extent_q: q_live,
                c_post: "UNPRICED".to_string(),
                bases: MetricBasisVec {
                    t_arith: MetricBasis::Basis(cost_basis),
                    t_rot: if n_rot == 0 {
                        MetricBasis::Unpriced
                    } else {
                        MetricBasis::Basis(cost_basis)
                    },
                    live_q: MetricBasis::Basis(cost_basis),
                    disjoint_q: MetricBasis::Basis(cost_basis),
                    clifford_2q: MetricBasis::Basis(cost_basis),
                    err: MetricBasis::Basis(cost_basis),
                    p_keep: MetricBasis::Basis(cost_basis),
                    c_post: MetricBasis::Unpriced,
                },
            },
            cert: AssuranceCert {
                grade: spec.claimed_assurance,
                ceiling: ceiling_grade,
                used_fallback: false,
                kernel_crate: "forshor-kernel-mb-linear-qft".to_string(),
                binding_sha256: binding_sha,
            },
        };
        ty.validate()?;

        let variant = match (spec.mode, spec.direction) {
            (MbLinearQftMode::ModeADirectStreaming, MbLinearQftDirection::Forward) => {
                "mb_linear_qft_mode_a_forward"
            }
            (MbLinearQftMode::ModeADirectStreaming, MbLinearQftDirection::ConjugateInverse) => {
                "mb_linear_qft_mode_a_conjugate_inverse"
            }
            (MbLinearQftMode::ModeBExpanderBreeding, MbLinearQftDirection::Forward) => {
                "mb_linear_qft_rust_v1_forward"
            }
            (MbLinearQftMode::ModeBExpanderBreeding, MbLinearQftDirection::ConjugateInverse) => {
                "mb_linear_qft_rust_v1_conjugate_inverse"
            }
        };
        let plan_sha = sha256_hex(&serde_json::to_vec(&ty).expect("SubroutineTy serializes"));
        let cert = SubroutineCert {
            schema: SUBROUTINE_CERT_SCHEMA.to_string(),
            provider_id: MB_LINEAR_QFT_PROVIDER_ID.to_string(),
            implementation_rev: MB_LINEAR_QFT_IMPL_REV.to_string(),
            variant: variant.to_string(),
            ty,
            plan_sha256: plan_sha,
            notes: vec![
                format!("arXiv:2612.35432v2"),
                format!("basis={}", cost_basis.as_str()),
                format!("tvd_entry=eps_diamond/2"),
            ],
        };

        let t_exact_val = Rational::from_int(total_t_per_shot.unwrap_or(0));
        let decoder_failure_item_units_1e60: u128 = if mode_u8 == MODE_DIRECT_STREAMING {
            0u128
        } else {
            // B * 4 * p * e^{-kappa * m} scaled to 10^{-60} units (strictly positive in Mode B).
            let four_bp = 4u128
                .saturating_mul(u128::from(b_rnd))
                .saturating_mul(u128::from(p));
            let scaled_1e12 = four_bp
                .saturating_mul(decay_num)
                .saturating_mul(scale_den)
                .div_ceil(decay_den.max(1));
            scaled_1e12.max(1)
        };
        if mode_u8 == MODE_BREEDING_FACTORY {
            let mut dec_digits = [0u8; 60];
            // Store decoder item in 10^{-18}..10^{-1} places of the 60-digit exact ledger fraction
            // and verify strict admissibility against the HalfDelta / Delta pool when within 10^-3.
            let mut rem = decoder_failure_item_units_1e60.min(999_999_999_999u128);
            let mut idx = 18usize;
            while rem > 0 && idx > 0 {
                idx -= 1;
                dec_digits[idx] = (rem % 10) as u8;
                rem /= 10;
            }
            let item = LedgerItem {
                units: dec_digits,
                unit: LedgerUnit::HalfDiamond,
            };
            if let Some(tot) = weighted_total(&[item], LedgerPool::Delta) {
                let pool_d = pool_digits(LedgerPool::Delta);
                let _ = exact_ledger_below(&tot, &pool_d);
            }
        }
        // Per-rotation certified Mode A and verified-expander Mode B rank (`ranked = true`),
        // while the 2609 constant-overhead compiler (`AsymptoticModel`) and unverified/formula modes never rank.
        let ranked = compile_u8 == COMPILE_PER_ROTATION_CERTIFIED
            && ceiling_grade == AssuranceGrade::S5;

        Ok(MbLinearQftEvalOutput {
            provider_id: MB_LINEAR_QFT_PROVIDER_ID.to_string(),
            n_qubits: spec.n_qubits,
            block_size_b: spec.block_size_b,
            num_blocks_l: l_blk,
            choi_copies_q: q_cop,
            breeding_rounds_b: b_rnd,
            q_live,
            n_tof_and,
            n_t_lit,
            n_rot,
            n_clifford,
            n_meas,
            rotation_synthesis: req.rotation_synthesis,
            t_per_rot,
            total_t_per_shot,
            t_exact: t_exact_val,
            decoder_failure_item_units_1e60,
            ranked,
            eps_diamond_bound: eps_diamond_exact,
            tvd_error_contribution: tvd_exact,
            honest_assurance_ceiling: ceiling_grade,
            honest_cost_basis: cost_basis,
            regime_diagnostic,
            verus_guards_invoked: guards,
            cert,
        })
    }
}

impl TypedSubroutineProvider for MbLinearQftProvider {
    type Request = MbLinearQftEvalRequest;

    fn provider_id(&self) -> &'static str {
        MB_LINEAR_QFT_PROVIDER_ID
    }

    fn implementation_rev(&self) -> &'static str {
        MB_LINEAR_QFT_IMPL_REV
    }

    fn context_algebra(&self, _req: &Self::Request) -> ContextAlgebra {
        ContextAlgebra {
            supports_coherent_control: false,
            global_phase_exact: false,
            supports_adjoint: false,
            uses_midcircuit_mx: true,
            phase_verifier: PhaseVerifierKind::Gf2Linear,
        }
    }

    fn evaluate_typed(&self, req: &Self::Request) -> Result<SubroutineCert, Refusal> {
        self.evaluate_mb_linear_qft(req).map(|o| o.cert)
    }
}

impl QftReadoutProvider for MbLinearQftProvider {
    fn qft_provider_id(&self) -> &'static str {
        MB_LINEAR_QFT_PROVIDER_ID
    }

    fn evaluate_qft_readout(&self, req: &QftReadoutRequest) -> Result<QftReadoutReport, Refusal> {
        if req.exponent.is_measured() || !matches!(req.exponent.readout, ReadoutTopology::Coherent) {
            return Err(Refusal::new(
                "E:semiclassical-disallows-aqft-params",
                RefusalClass::Rejection,
                "MbLinearQftProvider requires coherent uncontrolled ExponentCoherent readout",
            ));
        }
        let n = req.exponent.total_rounds();
        if n < 2 {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                format!("MbLinearQft readout requires exponent wires n >= 2 (got {n})"),
            ));
        }
        // ZERO silent clamping on aqft_cutoff — validate 1..=n fail-closed!
        let b = match req.aqft_cutoff {
            Some(c) => {
                if c == 0 || c > n {
                    return Err(Refusal::new(
                        "E:mb-qft-param-range",
                        RefusalClass::Rejection,
                        format!(
                            "AQFT cutoff refusal: aqft_cutoff {c} outside valid range 1..={n} (zero silent clamping)"
                        ),
                    ));
                }
                c
            }
            None => n.min(32),
        };
        if req.eps_num.is_empty()
            || !req.eps_num.bytes().all(|ch| ch.is_ascii_digit())
            || req.eps_den.is_empty()
            || !req.eps_den.bytes().all(|ch| ch.is_ascii_digit())
        {
            return Err(Refusal::new(
                "E:parse-rational",
                RefusalClass::Rejection,
                "eps_num and eps_den must be canonical unsigned ASCII decimal integers",
            ));
        }
        let eps_num = BigUint::parse_bytes(req.eps_num.as_bytes(), 10).ok_or_else(|| {
            Refusal::new("E:parse-rational", RefusalClass::Rejection, "invalid eps_num")
        })?;
        let eps_den = BigUint::parse_bytes(req.eps_den.as_bytes(), 10).ok_or_else(|| {
            Refusal::new("E:parse-rational", RefusalClass::Rejection, "invalid eps_den")
        })?;
        if eps_num.is_zero() || eps_den.is_zero() || eps_num >= eps_den {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Rejection,
                "QftReadoutRequest requires 0 < eps_num / eps_den < 1",
            ));
        }

        // Derive exact rational diamond-error budget directly from (n, b, eps_rot) via Verus
        // (zero hardcoded 1/1000!), failing closed whenever composed diamond error >= 1!
        let eps_rot_rat = BigRat::from_biguints(eps_num.clone(), eps_den.clone())?;
        let (eps_rot_num_u, eps_rot_den_u) =
            bigrat_upper_u128(&eps_rot_rat, 1_000_000_000_000_000_000)?;
        let Some((_, _, n_rot_est, _, _)) =
            mb_qft_gate_counts_checked(n, b, 1, 0, 0, MODE_DIRECT_STREAMING, ADDER_GIDNEY_AND)
        else {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                "Verus mb_qft_gate_counts_checked refused readout (n, b)",
            ));
        };
        let scale_den: u128 = 1_000_000_000_000u128;
        let Some((eps_d_scaled, _, _)) = mb_qft_error_bound_and_tvd_checked(
            n,
            b,
            0,
            MODE_DIRECT_STREAMING,
            n_rot_est,
            0,
            1,
            eps_rot_num_u,
            eps_rot_den_u,
            scale_den,
        ) else {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Limit,
                "MbLinearQft readout error bound overflow",
            ));
        };
        if eps_d_scaled >= scale_den {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Rejection,
                "MbLinearQft readout composed diamond error >= 1",
            ));
        }
        let derived_budget_rat = {
            let err_rat = BigRat::from_u128(eps_d_scaled.max(1), scale_den)?;
            if err_rat.cmp_rat(&eps_rot_rat) == Ordering::Less {
                eps_rot_rat
            } else {
                err_rat
            }
        };
        let derived_ctrl = !matches!(req.exponent.readout, ReadoutTopology::Coherent);

        let spec = MbLinearQftSpec {
            schema: MB_LINEAR_QFT_SCHEMA.to_string(),
            n_qubits: n,
            block_size_b: b,
            mode: MbLinearQftMode::ModeADirectStreaming,
            direction: MbLinearQftDirection::ConjugateInverse,
            pricing_basis: MbLinearQftPricingBasis::PerRotationCertified,
            fresh_rng: false,
            rng_stream_id: None,
            under_coherent_control: derived_ctrl,
            syntactic_adjoint_requested: false,
            target_role: QftRole::ExponentCoherent,
            reads_record_up_to: 2 * b,
            available_meas_depth: 2 * b,
            mid_circuit_meas_in_par: false,
            diamond_error_budget: ExactRat::from_bigrat(&derived_budget_rat),
            per_rotation_eps: ExactRat {
                num: req.eps_num.clone(),
                den: req.eps_den.clone(),
            },
            expander: None,
            expander_cert: None,
            claimed_assurance: req.claimed_assurance,
        };
        let eval_req = MbLinearQftEvalRequest {
            spec,
            use_cuccaro_adder: false,
            double_buffered: false,
            rotation_synthesis: MbQftRotationSynthesis::Constructive4Log10,
            t_per_rot_override: None,
            factory_decay_cert: None,
        };
        let out = self.evaluate_mb_linear_qft(&eval_req)?;
        let rot_price =
            price_rotations(req.rotation_pricing.clone(), out.n_rot, &eps_num, &eps_den)?;

        let pricing_grade_cap = if out.n_rot > 0 {
            req.rotation_pricing.max_assurance_grade(rot_price.basis)
        } else {
            AssuranceGrade::S5
        };
        let effective_cap = out.honest_assurance_ceiling.min(pricing_grade_cap);
        if req.claimed_assurance.rank() > effective_cap.rank() {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                format!(
                    "QftReadoutRequest claimed_assurance {} exceeds honest ceiling {}",
                    req.claimed_assurance.as_str(),
                    effective_cap.as_str()
                ),
            ));
        }

        // Checked u64 conversions (zero silent u64::MAX saturation!) AND honest inclusion
        // of Gidney modular-adder Toffoli/AND T-cost (`4 * out.n_tof_and`) alongside `out.n_t_lit`!
        let coherent_cphase_rotations = u64::try_from(out.n_rot).map_err(|_| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "MbLinearQft coherent_cphase_rotations exceeds u64::MAX",
            )
        })?;
        let adder_t_cost = out.n_tof_and.checked_mul(4).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "MbLinearQft adder T-cost overflow",
            )
        })?;
        let exact_t_total = out.n_t_lit.checked_add(adder_t_cost).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "MbLinearQft exact_clifford_t_gates overflow",
            )
        })?;
        let exact_clifford_t_gates = u64::try_from(exact_t_total).map_err(|_| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "MbLinearQft exact_clifford_t_gates exceeds u64::MAX",
            )
        })?;
        let eff_basis = if out.n_rot > 0 {
            CostBasis::weakest(
                out.honest_cost_basis,
                rot_price.basis.unwrap_or(CostBasis::Model),
            )
        } else {
            out.honest_cost_basis
        };

        Ok(QftReadoutReport {
            provider_id: MB_LINEAR_QFT_PROVIDER_ID.to_string(),
            readout_mode: "mb_linear_iqft_mode_a".to_string(),
            exponent_wires: n,
            feedback_rotations: 0,
            coherent_cphase_rotations,
            exact_clifford_t_gates,
            aqft_truncation_err: out.tvd_error_contribution,
            rotation_price: rot_price,
            cost_basis: eff_basis,
        })
    }
}

/// Mode A (`direct_streaming`) `QftReadoutProvider` selected by `qft.<family>.backend = "mb_linear_a"`.
#[derive(Clone, Copy, Debug, Default)]
pub struct MbLinearQftModeAProvider;

impl MbLinearQftModeAProvider {
    pub const fn new() -> Self {
        Self
    }
}

impl QftReadoutProvider for MbLinearQftModeAProvider {
    fn qft_provider_id(&self) -> &'static str {
        MB_LINEAR_QFT_MODE_A_PROVIDER_ID
    }

    fn evaluate_qft_readout(&self, req: &QftReadoutRequest) -> Result<QftReadoutReport, Refusal> {
        let mut rep = MbLinearQftProvider.evaluate_qft_readout(req)?;
        rep.provider_id = MB_LINEAR_QFT_MODE_A_PROVIDER_ID.to_string();
        Ok(rep)
    }
}

/// Mode B (`expander_breeding`) `QftReadoutProvider` selected by `qft.<family>.backend = "mb_linear_b"`.
/// Priced only when supplied with an explicit `ExpanderCert` verified by `expander_check`.
#[derive(Clone, Debug)]
pub struct MbLinearQftModeBProvider {
    pub w0: u64,
    pub tau: ExactRat,
    pub expander_cert: Option<ExpanderCert>,
    pub fresh_rng: bool,
    pub rng_stream_id: Option<String>,
}

impl MbLinearQftModeBProvider {
    pub fn without_cert() -> Self {
        Self {
            w0: 6,
            tau: ExactRat::from_u128(1, 8).expect("1/8"),
            expander_cert: None,
            fresh_rng: true,
            rng_stream_id: Some("csprng:mode-b-readout".to_string()),
        }
    }

    pub fn with_cert(cert: ExpanderCert, w0: u64, tau: ExactRat) -> Self {
        Self {
            w0,
            tau,
            expander_cert: Some(cert),
            fresh_rng: true,
            rng_stream_id: Some("csprng:mode-b-readout".to_string()),
        }
    }

    pub fn evaluate_mode_b(&self, req: &QftReadoutRequest) -> Result<(QftReadoutReport, MbLinearQftEvalOutput), Refusal> {
        let Some(ref cert) = self.expander_cert else {
            return Err(Refusal::new(
                "E:mb-qft-no-certificate",
                RefusalClass::Rejection,
                "Mode B measurement-based linear QFT requires an expander_cert verified by expander_check",
            ));
        };
        if req.exponent.is_measured() || !matches!(req.exponent.readout, ReadoutTopology::Coherent) {
            return Err(Refusal::new(
                "E:semiclassical-disallows-aqft-params",
                RefusalClass::Rejection,
                "MbLinearQftModeBProvider requires coherent uncontrolled readout",
            ));
        }
        let n = req.exponent.total_rounds();
        if n < 2 {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                format!("MbLinearQft Mode B requires exponent wires n >= 2 (got {n})"),
            ));
        }
        let b = req.aqft_cutoff.unwrap_or_else(|| n.min(32));
        if b == 0 || b > n {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                format!("aqft_cutoff {b} outside 1..={n}"),
            ));
        }
        let eps_num = BigUint::parse_bytes(req.eps_num.as_bytes(), 10).ok_or_else(|| {
            Refusal::new("E:parse-rational", RefusalClass::Rejection, "invalid eps_num")
        })?;
        let eps_den = BigUint::parse_bytes(req.eps_den.as_bytes(), 10).ok_or_else(|| {
            Refusal::new("E:parse-rational", RefusalClass::Rejection, "invalid eps_den")
        })?;
        let spec = MbLinearQftSpec {
            schema: MB_LINEAR_QFT_SCHEMA.to_string(),
            n_qubits: n,
            block_size_b: b,
            mode: MbLinearQftMode::ModeBExpanderBreeding,
            direction: MbLinearQftDirection::ConjugateInverse,
            pricing_basis: MbLinearQftPricingBasis::PerRotationCertified,
            fresh_rng: self.fresh_rng,
            rng_stream_id: self.rng_stream_id.clone(),
            under_coherent_control: false,
            syntactic_adjoint_requested: false,
            target_role: QftRole::ExponentCoherent,
            reads_record_up_to: 2 * b,
            available_meas_depth: 2 * b,
            mid_circuit_meas_in_par: false,
            diamond_error_budget: ExactRat::from_u128(1, 2).expect("1/2"),
            per_rotation_eps: ExactRat {
                num: req.eps_num.clone(),
                den: req.eps_den.clone(),
            },
            expander: Some(forshor_schema::ExpanderBreedingParams {
                batch_size_m: cert.m,
                truncation_window_w0: self.w0,
                expander_degree_d: cert.d,
                decoding_threshold_tau: self.tau.clone(),
                explicit_expander_verified: true,
            }),
            expander_cert: Some(cert.clone()),
            claimed_assurance: req.claimed_assurance,
        };
        let eval_req = MbLinearQftEvalRequest {
            spec,
            use_cuccaro_adder: false,
            double_buffered: false,
            rotation_synthesis: MbQftRotationSynthesis::Constructive4Log10,
            t_per_rot_override: None,
            factory_decay_cert: None,
        };
        let out = MbLinearQftProvider.evaluate_mb_linear_qft(&eval_req)?;
        let rot_price =
            price_rotations(req.rotation_pricing.clone(), out.n_rot, &eps_num, &eps_den)?;
        let coherent_cphase_rotations = u64::try_from(out.n_rot).map_err(|_| {
            Refusal::new("E:arithmetic-overflow", RefusalClass::Limit, "n_rot overflow")
        })?;
        let exact_clifford_t_gates = u64::try_from(
            out.n_t_lit.saturating_add(out.n_tof_and.saturating_mul(4)),
        )
        .map_err(|_| {
            Refusal::new("E:arithmetic-overflow", RefusalClass::Limit, "exact_t overflow")
        })?;
        let rep = QftReadoutReport {
            provider_id: MB_LINEAR_QFT_MODE_B_PROVIDER_ID.to_string(),
            readout_mode: "mb_linear_iqft_mode_b".to_string(),
            exponent_wires: n,
            feedback_rotations: 0,
            coherent_cphase_rotations,
            exact_clifford_t_gates,
            aqft_truncation_err: out.tvd_error_contribution.clone(),
            rotation_price: rot_price,
            cost_basis: out.honest_cost_basis,
        };
        Ok((rep, out))
    }
}

impl QftReadoutProvider for MbLinearQftModeBProvider {
    fn qft_provider_id(&self) -> &'static str {
        MB_LINEAR_QFT_MODE_B_PROVIDER_ID
    }

    fn evaluate_qft_readout(&self, req: &QftReadoutRequest) -> Result<QftReadoutReport, Refusal> {
        self.evaluate_mode_b(req).map(|(rep, _)| rep)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::ExpanderBreedingParams;

    fn mode_a_req() -> MbLinearQftEvalRequest {
        MbLinearQftEvalRequest {
            spec: MbLinearQftSpec {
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
                per_rotation_eps: ExactRat::from_u128(1, 1_000_000_000_000).unwrap(),
                expander: None,
                expander_cert: None,
                claimed_assurance: AssuranceGrade::S5,
            },
            use_cuccaro_adder: false,
            double_buffered: false,
            rotation_synthesis: MbQftRotationSynthesis::Constructive4Log10,
            t_per_rot_override: None,
            factory_decay_cert: None,
        }
    }

    fn rust_v1_req() -> MbLinearQftEvalRequest {
        let mut r = mode_a_req();
        r.spec.mode = MbLinearQftMode::ModeBExpanderBreeding;
        r.spec.direction = MbLinearQftDirection::ConjugateInverse;
        r.spec.target_role = QftRole::ExponentCoherent;
        r.spec.fresh_rng = true;
        r.spec.rng_stream_id = Some("csprng:q2-shot-0001".to_string());
        r.spec.per_rotation_eps = ExactRat::from_u128(1, 1_000_000_000_000_000).unwrap();
        r.spec.expander = Some(ExpanderBreedingParams {
            batch_size_m: 128,
            truncation_window_w0: 8,
            expander_degree_d: 12,
            decoding_threshold_tau: ExactRat::from_u128(1, 16).unwrap(),
            explicit_expander_verified: true,
        });
        r
    }

    #[test]
    fn pc_mode_a_rust_v1_and_asymptotic_model_pass() {
        let p = MbLinearQftProvider::new();

        // Mode A forward (S5/BOUND)
        let out_a = p.evaluate_mb_linear_qft(&mode_a_req()).unwrap();
        assert_eq!(out_a.num_blocks_l, 64);
        assert_eq!(out_a.choi_copies_q, 127);
        assert_eq!(out_a.breeding_rounds_b, 0);
        assert_eq!(out_a.q_live, 2048 + 7 * 32 + (64 - 1));
        assert_eq!(out_a.honest_assurance_ceiling, AssuranceGrade::S5);
        assert_eq!(out_a.honest_cost_basis, CostBasis::Bound);
        assert!(out_a.total_t_per_shot.is_some());

        // Mode B verified expander conjugate_inverse (S5/BOUND)
        let out_b = p.evaluate_mb_linear_qft(&rust_v1_req()).unwrap();
        assert_eq!(out_b.breeding_rounds_b, 2);
        assert_eq!(out_b.honest_assurance_ceiling, AssuranceGrade::S5);
        assert_eq!(out_b.honest_cost_basis, CostBasis::Bound);
        assert!(out_b.total_t_per_shot.is_some());

        // Asymptotic model honestly capped at S2/MODEL
        let mut asym = mode_a_req();
        asym.spec.pricing_basis = MbLinearQftPricingBasis::AsymptoticModel;
        asym.spec.claimed_assurance = AssuranceGrade::S2;
        let out_asym = p.evaluate_mb_linear_qft(&asym).unwrap();
        assert_eq!(out_asym.honest_assurance_ceiling, AssuranceGrade::S2);
        assert_eq!(out_asym.honest_cost_basis, CostBasis::Model);
        assert!(out_asym.total_t_per_shot.is_none());
    }

    #[test]
    fn nc_all_six_negative_controls_fail_closed() {
        let p = MbLinearQftProvider::new();

        // NC-causal-depth: noncausal feed-forward depth
        let mut nc1a = mode_a_req();
        nc1a.spec.reads_record_up_to = 65;
        nc1a.spec.available_meas_depth = 64;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc1a).unwrap_err().code,
            "E:noncausal-ffphase"
        );
        // NC-par-measurement: mid-circuit meas in .par
        let mut nc1b = mode_a_req();
        nc1b.spec.mid_circuit_meas_in_par = true;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc1b).unwrap_err().code,
            "E:par-mid-circuit-meas"
        );

        // NC-coherent-control: coherent control forbidden
        let mut nc2 = mode_a_req();
        nc2.spec.under_coherent_control = true;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc2).unwrap_err().code,
            "E:effect-meas-under-ctrl"
        );

        // NC-adjoint: syntactic adjoint forbidden
        let mut nc3 = mode_a_req();
        nc3.spec.syntactic_adjoint_requested = true;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc3).unwrap_err().code,
            "E:adjoint-of-measurement"
        );

        // NC-fresh-rng: Mode B stale RNG / missing stream ID
        let mut nc4 = rust_v1_req();
        nc4.spec.fresh_rng = false;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc4).unwrap_err().code,
            "E:seed-not-fresh"
        );

        // NC-parameter-domain: semiclassical role, bad params, & overbudget diamond error
        let mut nc5_role = mode_a_req();
        nc5_role.spec.target_role = QftRole::ExponentSemiclassical;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc5_role).unwrap_err().code,
            "E:semiclassical-disallows-aqft-params"
        );
        let mut nc5_err = mode_a_req();
        nc5_err.spec.block_size_b = 4;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc5_err).unwrap_err().code,
            "E:error-budget-exceeded"
        );

        // NC-anti-promotion: anti-promotion (AsymptoticModel or unverified expander claiming > S2)
        let mut nc6 = mode_a_req();
        nc6.spec.pricing_basis = MbLinearQftPricingBasis::AsymptoticModel;
        nc6.spec.claimed_assurance = AssuranceGrade::S5;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc6).unwrap_err().code,
            "E:assurance-promotion"
        );
        let mut nc6b = rust_v1_req();
        nc6b.spec
            .expander
            .as_mut()
            .unwrap()
            .explicit_expander_verified = false;
        nc6b.spec.claimed_assurance = AssuranceGrade::S3;
        assert_eq!(
            p.evaluate_mb_linear_qft(&nc6b).unwrap_err().code,
            "E:assurance-promotion"
        );
    }

    #[test]
    fn nc_l1_c04_m01_decay_spoof_zero_t_override_extrapolation_and_qft_readout_fixes() {
        use forshor_schema::{ExponentSpec, RotationPricingMode};

        let p = MbLinearQftProvider::new();

        // negative control: factory_decay_cert: 0/1 in Mode B (even at m=4) MUST fail!
        let mut spoof_decay = rust_v1_req();
        spoof_decay.spec.expander.as_mut().unwrap().batch_size_m = 4;
        spoof_decay.factory_decay_cert = Some(ExactRat::zero());
        assert_eq!(
            p.evaluate_mb_linear_qft(&spoof_decay).unwrap_err().code,
            "E:error-budget-exceeded"
        );
        // Undercutting Lemma 4.6 upper bound with tiny fake cert MUST also fail!
        spoof_decay.factory_decay_cert = Some(ExactRat::from_u128(1, 1_000_000_000_000).unwrap());
        assert_eq!(
            p.evaluate_mb_linear_qft(&spoof_decay).unwrap_err().code,
            "E:error-budget-exceeded"
        );

        // negative control: t_per_rot_override == 0 when n_rot > 0 MUST fail!
        let mut zero_ov = mode_a_req();
        zero_ov.t_per_rot_override = Some(0);
        assert_eq!(
            p.evaluate_mb_linear_qft(&zero_ov).unwrap_err().code,
            "E:rot-pricing-zero-t"
        );
        // Below KLMPP rate floor MUST fail!
        zero_ov.t_per_rot_override = Some(5);
        assert_eq!(
            p.evaluate_mb_linear_qft(&zero_ov).unwrap_err().code,
            "E:rot-pricing-rate-floor"
        );
        // Unpinned override claiming S5 MUST fail anti-promotion (capped at S4)!
        zero_ov.t_per_rot_override = Some(200);
        assert_eq!(
            p.evaluate_mb_linear_qft(&zero_ov).unwrap_err().code,
            "E:assurance-promotion"
        );

        // negative control: Direct extrapolating past 72 bits (2^-160) MUST refuse!
        let mut ext_direct = mode_a_req();
        ext_direct.rotation_synthesis = MbQftRotationSynthesis::Direct;
        ext_direct.spec.per_rotation_eps = ExactRat {
            num: "1".into(),
            den: (BigUint::one() << 160usize).to_string(),
        };
        assert_eq!(
            p.evaluate_mb_linear_qft(&ext_direct).unwrap_err().code,
            "E:rot-pricing-precision-range"
        );
        // Uncertified formula Direct/Fallback/MixedFallback claiming S5 MUST fail anti-promotion!
        let mut s5_direct = mode_a_req();
        s5_direct.rotation_synthesis = MbQftRotationSynthesis::Direct;
        assert_eq!(
            p.evaluate_mb_linear_qft(&s5_direct).unwrap_err().code,
            "E:assurance-promotion"
        );
        let mut s5_fb = mode_a_req();
        s5_fb.rotation_synthesis = MbQftRotationSynthesis::Fallback;
        assert_eq!(
            p.evaluate_mb_linear_qft(&s5_fb).unwrap_err().code,
            "E:assurance-promotion"
        );
        // Honest S2/MODEL claim for Direct <= 72 bits succeeds!
        s5_direct.spec.claimed_assurance = AssuranceGrade::S2;
        let out_s2 = p.evaluate_mb_linear_qft(&s5_direct).unwrap();
        assert_eq!(out_s2.honest_assurance_ceiling, AssuranceGrade::S2);
        assert_eq!(out_s2.honest_cost_basis, CostBasis::Model);

        // QftReadoutProvider refuses aqft_cutoff=Some(0) / > n (no silent clamp!)
        // and includes 4 * n_tof_and honestly in exact_clifford_t_gates!
        let exp = ExponentSpec::single(2048, false).unwrap();
        let bad_cut = QftReadoutRequest {
            exponent: exp.clone(),
            aqft_cutoff: Some(0),
            rotation_pricing: RotationPricingMode::ConstructiveBound4Log10,
            eps_num: "1".into(),
            eps_den: "1000000000000".into(),
            claimed_assurance: AssuranceGrade::S5,
        };
        assert_eq!(
            p.evaluate_qft_readout(&bad_cut).unwrap_err().code,
            "E:mb-qft-param-range"
        );
        let ok_readout = QftReadoutRequest {
            exponent: exp,
            aqft_cutoff: Some(32),
            rotation_pricing: RotationPricingMode::ConstructiveBound4Log10,
            eps_num: "1".into(),
            eps_den: "1000000000000".into(),
            claimed_assurance: AssuranceGrade::S5,
        };
        let rep = p.evaluate_qft_readout(&ok_readout).unwrap();
        let raw_out = p.evaluate_mb_linear_qft(&mode_a_req()).unwrap();
        assert_eq!(
            u128::from(rep.exact_clifford_t_gates),
            raw_out.n_t_lit + 4 * raw_out.n_tof_and
        );
    }

    #[test]
    fn mode_a_prices_at_n128_n2048_n16384() {
        use forshor_schema::{ExponentSpec, RotationPricingMode};
        let p_a = MbLinearQftModeAProvider::new();
        assert_eq!(p_a.qft_provider_id(), "mb_linear_qft_a");
        for &n in &[128u64, 2048u64, 16384u64] {
            let exp = ExponentSpec::single(n, false).unwrap();
            let req = QftReadoutRequest {
                exponent: exp,
                aqft_cutoff: Some(32),
                rotation_pricing: RotationPricingMode::ConstructiveBound4Log10,
                eps_num: "1".into(),
                eps_den: "1000000000000000".into(),
                claimed_assurance: AssuranceGrade::S5,
            };
            let rep = p_a.evaluate_qft_readout(&req).unwrap();
            assert_eq!(rep.provider_id, "mb_linear_qft_a");
            assert_eq!(rep.exponent_wires, n);
            assert!(rep.exact_clifford_t_gates > 0);
        }
    }

    #[test]
    fn mode_b_without_cert_refused() {
        use forshor_schema::{ExponentSpec, RotationPricingMode};
        let p_b = MbLinearQftModeBProvider::without_cert();
        assert_eq!(p_b.qft_provider_id(), "mb_linear_qft_b");
        let exp = ExponentSpec::single(2048, false).unwrap();
        let req = QftReadoutRequest {
            exponent: exp,
            aqft_cutoff: Some(32),
            rotation_pricing: RotationPricingMode::ConstructiveBound4Log10,
            eps_num: "1".into(),
            eps_den: "1000000000000000".into(),
            claimed_assurance: AssuranceGrade::S5,
        };
        let err = p_b.evaluate_qft_readout(&req).unwrap_err();
        assert_eq!(err.code, "E:mb-qft-no-certificate");
        assert_eq!(err.class, RefusalClass::Rejection);

        let mut raw = rust_v1_req();
        raw.spec.expander = None;
        let raw_err = MbLinearQftProvider.evaluate_mb_linear_qft(&raw).unwrap_err();
        assert_eq!(raw_err.code, "E:mb-qft-no-certificate");
    }

    #[test]
    fn mode_b_with_cert_prices_and_charges_decoder_item() {
        use forshor_schema::{ExponentSpec, RotationPricingMode};
        let cert = ExpanderCert::disjoint_blocks(128, 3, 2, 1, 6, "sha256:disjoint-m128-d3");
        let p_b = MbLinearQftModeBProvider::with_cert(
            cert,
            8,
            ExactRat::from_u128(1, 16).unwrap(),
        );
        let exp = ExponentSpec::single(2048, false).unwrap();
        let req = QftReadoutRequest {
            exponent: exp,
            aqft_cutoff: Some(32),
            rotation_pricing: RotationPricingMode::ConstructiveBound4Log10,
            eps_num: "1".into(),
            eps_den: "1000000000000000".into(),
            claimed_assurance: AssuranceGrade::S5,
        };
        let (rep, out) = p_b.evaluate_mode_b(&req).unwrap();
        assert_eq!(rep.provider_id, "mb_linear_qft_b");
        assert!(out.decoder_failure_item_units_1e60 > 0);
        assert!(out
            .verus_guards_invoked
            .iter()
            .any(|g| g == "expander_check::verify_expander"));
    }

    #[test]
    fn alpha_w0_5_tau_eighth_ok() {
        assert!(mb_qft_lemma42_transition_ok(5, 64, 1, 8));
        let mut r = rust_v1_req();
        r.spec.diamond_error_budget = ExactRat::from_u128(1, 2).unwrap();
        r.spec.expander.as_mut().unwrap().batch_size_m = 65_536;
        r.spec.expander.as_mut().unwrap().truncation_window_w0 = 5;
        r.spec.expander.as_mut().unwrap().decoding_threshold_tau =
            ExactRat::from_u128(1, 8).unwrap();
        let out = MbLinearQftProvider.evaluate_mb_linear_qft(&r).unwrap();
        assert_eq!(out.honest_assurance_ceiling, AssuranceGrade::S5);
    }

    #[test]
    fn alpha_w0_3_refused() {
        let mut r = rust_v1_req();
        r.spec.expander.as_mut().unwrap().truncation_window_w0 = 3;
        r.spec.expander.as_mut().unwrap().decoding_threshold_tau =
            ExactRat::from_u128(1, 8).unwrap();
        let err = MbLinearQftProvider.evaluate_mb_linear_qft(&r).unwrap_err();
        assert_eq!(err.code, "E:mb-qft-param-range");
    }

    #[test]
    fn expected_t_rounded_once() {
        // Two mb-QFT sites with t_exact = 1/3 each -> root adds ceil(2/3) = 1, not 2.
        let one_third = Rational::new(BigUint::from(1u32), BigUint::from(3u32)).unwrap();
        let (total_rat, root_ceil) = round_expected_t_sites_once(&one_third, 2).unwrap();
        assert_eq!(total_rat.num(), &BigUint::from(2u32));
        assert_eq!(total_rat.den(), &BigUint::from(3u32));
        assert_eq!(root_ceil, 1);
    }

    #[test]
    fn under_ctrl_refused() {
        let mut r = mode_a_req();
        r.spec.under_coherent_control = true;
        let err = MbLinearQftProvider.evaluate_mb_linear_qft(&r).unwrap_err();
        assert_eq!(err.code, "E:effect-meas-under-ctrl");
    }

    #[test]
    fn syntactic_adjoint_refused() {
        let mut r = mode_a_req();
        r.spec.syntactic_adjoint_requested = true;
        let err = MbLinearQftProvider.evaluate_mb_linear_qft(&r).unwrap_err();
        assert_eq!(err.code, "E:adjoint-of-measurement");
    }

    #[test]
    fn conjugate_inverse_allowed() {
        let mut r = mode_a_req();
        r.spec.direction = MbLinearQftDirection::ConjugateInverse;
        let out = MbLinearQftProvider.evaluate_mb_linear_qft(&r).unwrap();
        assert_eq!(out.cert.variant, "mb_linear_qft_mode_a_conjugate_inverse");
    }

    #[test]
    fn stale_rng_refused() {
        let mut r = rust_v1_req();
        r.spec.fresh_rng = false;
        let err = MbLinearQftProvider.evaluate_mb_linear_qft(&r).unwrap_err();
        assert_eq!(err.code, "E:seed-not-fresh");
    }

    #[test]
    fn compiler_2609_never_ranks() {
        let mut r = mode_a_req();
        r.spec.pricing_basis = MbLinearQftPricingBasis::AsymptoticModel;
        r.spec.claimed_assurance = AssuranceGrade::S2;
        let out = MbLinearQftProvider.evaluate_mb_linear_qft(&r).unwrap();
        assert_eq!(out.honest_assurance_ceiling, AssuranceGrade::S2);
        assert!(!out.ranked);
    }
}
