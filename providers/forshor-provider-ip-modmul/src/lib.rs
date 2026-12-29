//! Layer-2 Isolated Leaf Provider for In-Place Modular Multiplication
//! `|x> -> |a * x mod N>` in `(Z/NZ)^x`.
//!
//! Implements `ModMulSlot` backed LIVE by the standalone Layer-1 Verus kernel
//! `forshor-kernel-ip-modmul`:
//!   - `ip_modmul_width_ok`, `ip_modmul_max_assurance_and_basis`, `ip_modmul_admissible`
//!   - `beauregard_pair_costs_checked`, `dialog_exact_costs_checked`, `dialog_approx_costs_checked`
//!   - `extreg_reserve_disjoint_ok`, `extreg_touched_qubits_checked`, `disjoint_reserve_allocator_cost`
//!   - `b2_dirty_adder_bridge_ok`, `b2_bridge_cost_checked` (Bennett + canonical mod + `-i` cancel)
//!   - `small_unit_coprime_witness_ok` (concrete non-vacuity check in `(Z/NZ)^x`)
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64` floats, ZERO sibling-provider dependencies.
//!   - Strict math-first `(Z/NZ)^x` order-finding framing across `n in [128, 16384]`.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use forshor_components::{
    validate_modmul_contract, validate_modmul_request, ModMulEvalOutput, ModMulEvalRequest,
    ModMulSlot, SUBROUTINE_CERT_SCHEMA,
};
use forshor_kernel_ip_modmul::{
    b2_bridge_cost_checked, b2_dirty_adder_bridge_ok, beauregard_pair_costs_checked,
    dialog_approx_costs_checked, dialog_exact_costs_checked, disjoint_reserve_allocator_cost,
    extreg_reserve_disjoint_ok, extreg_touched_qubits_checked, ip_modmul_admissible,
    ip_modmul_max_assurance_and_basis, ip_modmul_width_ok, small_unit_coprime_witness_ok,
    ADDER_CUCCARO_CLEAN, ADDER_GIDNEY_MX, ADDER_QFT_DRAPER, BASIS_BOUND, BASIS_EXACT, BASIS_MODEL,
    ERR_ASSURANCE_PROMOTION, ERR_COHERENT_CONTROL_UNSAFE, ERR_DIRTY_GARBAGE_LEAK,
    ERR_EXACTNESS_MISMATCH, ERR_GLOBAL_PHASE_MINUS_I, ERR_MULTIPLIER_NOT_UNIT,
    ERR_NON_CANONICAL_MOD, ERR_OK, ERR_PARAM_RANGE, ERR_VARIANT_INVALID, ERR_WIDTH_RANGE,
    ERR_ZERO_APPROX_ERROR, VARIANT_BEAUREGARD_PAIR, VARIANT_DIALOG_APPROX, VARIANT_DIALOG_EXACT,
};
use forshor_schema::{
    price_rotations, AncillaDiscipline, AssuranceCert, AssuranceGrade, ContextAlgebra, CostAlgebra,
    CostBasis, ErrorChannel, ExactRat, IpModMulVariant, MetricBasis, MetricBasisVec,
    PhaseVerifierKind, Refusal, RefusalClass, RegisterEncoding, RegisterPin, RegisterSig,
    RotationPricingMode, SubroutineCert, SubroutineTy, WirePolarity,
};

pub const IP_MODMUL_PROVIDER_ID: &str = "forshor/provider-ip-modmul@1.0.0";
pub const IP_MODMUL_IMPL_REV: &str = "verus_ip_modmul_v1";

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

/// Optional adder & bridge parameters for `IpModMulProvider::evaluate_detailed`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IpModMulOptions {
    /// Use Draper QFT adder for `BeauregardPair` (`false` selects Cuccaro / Gidney).
    #[serde(default)]
    pub use_qft_draper: bool,
    /// True when certified rotation synthesis bounds accompany `QftDraper`.
    #[serde(default)]
    pub has_certified_synthesis_bound: bool,
    /// Enable 3-to-5 carry compression in `DialogExact` / `DialogApprox`.
    #[serde(default)]
    pub compress_3to5: bool,
    /// Available dirty ancillas for `BeauregardPair` (`0..=n-1`).
    #[serde(default)]
    pub avail_dirty: u64,
    /// Optional explicit iteration count for `DialogApprox` (default `2 * n`).
    #[serde(default)]
    pub dialog_iterations: Option<u64>,
    /// Optional padding bits for `DialogApprox` (default `16`).
    #[serde(default)]
    pub dialog_u_pad: Option<u64>,
    /// Optional MSB comparison bits for `DialogApprox` (default `min(32, n)`).
    #[serde(default)]
    pub dialog_cmp_msb_bits: Option<u64>,
    /// True if modulus is pseudo-Mersenne in `DialogApprox`.
    #[serde(default)]
    pub is_pseudo_mersenne: bool,
    /// Apply explicit disjoint reserve extra qubits (`+reserve_extra`, e.g. `+4`).
    #[serde(default)]
    pub b10_reserve_extra: u64,
    /// Apply explicit 3-step dirty-adder bridge (`+1 Q`, Bennett + canonical + `S_dag` `-i` cancel).
    #[serde(default)]
    pub apply_b2_bridge: bool,
    /// Optional bridge primitive T-cost parameters when `apply_b2_bridge == true`.
    #[serde(default)]
    pub b2_t_prim: u128,
    #[serde(default)]
    pub b2_t_copy_cnot: u128,
    #[serde(default)]
    pub b2_t_compare_sub_mod: u128,
    /// soundness check: Explicit bridge flag attesting Bennett dirty-adder wrap sits inside outer `.ctrl`.
    /// Defaults fail-closed (`None` => `false`) whenever `apply_b2_bridge == true`!
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub b2_inside_outer_ctrl: Option<bool>,
    /// soundness check: Explicit bridge flag attesting canonical reduction mod `N`.
    /// Defaults fail-closed (`None` => `false`) whenever `apply_b2_bridge == true`!
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub b2_output_canonical_mod_n: Option<bool>,
    /// Explicit Jones/Selinger catalyzed 4-T CCX ancilla (`+1` clean resident catalyst qubit).
    /// When `false` (default), clean unitary `Cuccaro` CCX is billed honestly at `7` T/Toffoli!
    #[serde(default)]
    pub use_catalyzed_ccx_ancilla: bool,
}

impl Default for IpModMulOptions {
    fn default() -> Self {
        Self {
            use_qft_draper: false,
            has_certified_synthesis_bound: false,
            compress_3to5: false,
            avail_dirty: 0,
            dialog_iterations: None,
            dialog_u_pad: None,
            dialog_cmp_msb_bits: None,
            is_pseudo_mersenne: false,
            b10_reserve_extra: 0,
            apply_b2_bridge: false,
            b2_t_prim: 0,
            b2_t_copy_cnot: 0,
            b2_t_compare_sub_mod: 0,
            b2_inside_outer_ctrl: None,
            b2_output_canonical_mod_n: None,
            use_catalyzed_ccx_ancilla: false,
        }
    }
}

/// Rich evaluation report for `ip_modmul` CLI board and windowed composition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IpModMulDetailedOutput {
    pub output: ModMulEvalOutput,
    pub ancilla_q: u64,
    pub b2_delta_q: u64,
    pub b2_delta_t: u128,
    pub b10_delta_q: u64,
    pub touched_extreg_qubits: u64,
    pub total_t_per_shot: u128,
    pub honest_max_assurance: AssuranceGrade,
    pub honest_cost_basis: CostBasis,
    pub verus_guards_invoked: Vec<String>,
}

fn map_variant(v: IpModMulVariant) -> u8 {
    match v {
        IpModMulVariant::BeauregardPair => VARIANT_BEAUREGARD_PAIR,
        IpModMulVariant::DialogExact => VARIANT_DIALOG_EXACT,
        IpModMulVariant::DialogApprox => VARIANT_DIALOG_APPROX,
    }
}

fn map_kernel_grade(g: u8) -> AssuranceGrade {
    match g {
        0 => AssuranceGrade::S0,
        1 => AssuranceGrade::S1,
        2 => AssuranceGrade::S2,
        3 => AssuranceGrade::S3,
        4 => AssuranceGrade::S4,
        5 => AssuranceGrade::S5,
        _ => AssuranceGrade::S0,
    }
}

fn map_kernel_basis(b: u8) -> CostBasis {
    match b {
        BASIS_EXACT => CostBasis::Exact,
        BASIS_BOUND => CostBasis::Bound,
        BASIS_MODEL => CostBasis::Model,
        _ => CostBasis::Empirical,
    }
}

/// Isolated Layer-2 `ModMulSlot` provider backed live by `forshor-kernel-ip-modmul`.
#[derive(Clone, Copy, Debug, Default)]
pub struct IpModMulProvider;

impl IpModMulProvider {
    pub const fn new() -> Self {
        Self
    }

    /// Verify a small concrete unit-group witness `a * a_inv == 1 (mod N)` via Verus.
    pub fn check_small_unit_witness(n_val: u64, a_val: u64, a_inv_val: u64) -> bool {
        small_unit_coprime_witness_ok(n_val, a_val, a_inv_val)
    }

    /// Evaluate an in-place modular multiplication request through ALL live Layer-1 Verus checks
    /// (`ip_modmul_width_ok`, `ip_modmul_max_assurance_and_basis`, `ip_modmul_admissible`,
    /// `extreg_reserve_disjoint_ok`, `b2_dirty_adder_bridge_ok`, and exact variant cost functions).
    pub fn evaluate_detailed(
        &self,
        req: &ModMulEvalRequest,
        opts: IpModMulOptions,
    ) -> Result<IpModMulDetailedOutput, Refusal> {
        validate_modmul_request(req)?;
        let spec = &req.spec;
        let n = spec.operand_width_n;
        let mut guards: Vec<String> = Vec::new();

        // 1. Live Verus width check (`128..=16_384`).
        if !ip_modmul_width_ok(n, false) {
            return Err(Refusal::new(
                "E:ip-modmul-width-range",
                RefusalClass::Limit,
                format!("Verus ip_modmul_width_ok refused n={n} outside 128..=16384"),
            ));
        }
        guards.push("forshor_kernel_ip_modmul::ip_modmul_width_ok".into());

        // 2. Live Verus (`ExtReg.reserve` disjointness).
        let max_ext_id = spec
            .ext_reg
            .active
            .iter()
            .chain(spec.ext_reg.reserve.iter())
            .copied()
            .max()
            .unwrap_or(1);
        let ctrl_slot = max_ext_id + 1;
        let touched_total: u64 = if spec.ext_reg.reserve.is_empty() {
            // Still verify active vs control disjointness through Verus.
            for &act in &spec.ext_reg.active {
                let synth_res = ctrl_slot + 1;
                let code = extreg_reserve_disjoint_ok(act, 1, synth_res, 1, ctrl_slot, 1);
                if code != ERR_OK {
                    return Err(Refusal::new(
                        "E:reserve-register-alias",
                        RefusalClass::Rejection,
                        "Verus extreg_reserve_disjoint_ok refused register layout",
                    ));
                }
            }
            (spec.ext_reg.active.len() as u64).saturating_add(1)
        } else {
            for &act in &spec.ext_reg.active {
                for &res in &spec.ext_reg.reserve {
                    let code = extreg_reserve_disjoint_ok(act, 1, res, 1, ctrl_slot, 1);
                    if code != ERR_OK {
                        return Err(Refusal::new(
                            "E:reserve-register-alias",
                            RefusalClass::Rejection,
                            format!(
                                "Verus reserve-disjointness refusal: ExtReg.reserve {res} aliases active {act}"
                            ),
                        ));
                    }
                    let (ok_t, _) = extreg_touched_qubits_checked(act, 1, res, 1, ctrl_slot, 1);
                    if !ok_t {
                        return Err(Refusal::new(
                            "E:reserve-register-alias",
                            RefusalClass::Rejection,
                            "Verus extreg_touched_qubits_checked failed",
                        ));
                    }
                }
            }
            (spec.ext_reg.active.len() as u64)
                .saturating_add(spec.ext_reg.reserve.len() as u64)
                .saturating_add(1)
        };
        guards.push("forshor_kernel_ip_modmul::extreg_reserve_disjoint_ok".into());
        guards.push("forshor_kernel_ip_modmul::extreg_touched_qubits_checked".into());

        // 3. Live Verus dirty-adder bridge check:
        //    Pass independent caller-attested `inside_outer_ctrl` and `output_canonical_mod_n`
        //    (defaulting FAIL-CLOSED to `false` when `apply_b2_bridge == true`, zero tautology!).
        if opts.apply_b2_bridge
            || opts.b2_inside_outer_ctrl.is_some()
            || opts.b2_output_canonical_mod_n.is_some()
        {
            let inside_outer_ctrl = opts.b2_inside_outer_ctrl.unwrap_or(false);
            let output_canonical_mod_n = opts.b2_output_canonical_mod_n.unwrap_or(false);
            let b2_code = b2_dirty_adder_bridge_ok(
                spec.dirty_ancilla_restored,
                inside_outer_ctrl,
                output_canonical_mod_n,
                spec.global_phase_exact,
                spec.under_coherent_control,
            );
            guards.push("forshor_kernel_ip_modmul::b2_dirty_adder_bridge_ok".into());
            if b2_code != ERR_OK {
                let err_code = match b2_code {
                    ERR_DIRTY_GARBAGE_LEAK => "E:dirty-garbage-leak",
                    ERR_NON_CANONICAL_MOD => "E:encoding-mismatch",
                    ERR_GLOBAL_PHASE_MINUS_I => "E:global-phase-minus-i",
                    _ => "E:ip-modmul-param-range",
                };
                return Err(Refusal::new(
                    err_code,
                    RefusalClass::Rejection,
                    format!("Verus dirty-adder bridge check refused (code={b2_code})"),
                ));
            }
        }

        // 4. Resolve variant & adder backend and run Verus `ip_modmul_max_assurance_and_basis` + `ip_modmul_admissible`.
        let variant_u8 = map_variant(spec.variant);
        let adder_u8 = if opts.use_qft_draper && spec.variant == IpModMulVariant::BeauregardPair {
            ADDER_QFT_DRAPER
        } else if spec.uses_midcircuit_mx {
            ADDER_GIDNEY_MX
        } else {
            ADDER_CUCCARO_CLEAN
        };

        let (va_ok, max_a_u8, basis_u8) = ip_modmul_max_assurance_and_basis(
            variant_u8,
            adder_u8,
            opts.has_certified_synthesis_bound,
        );
        guards.push("forshor_kernel_ip_modmul::ip_modmul_max_assurance_and_basis".into());
        if !va_ok {
            return Err(Refusal::new(
                "E:ip-modmul-variant-invalid",
                RefusalClass::Rejection,
                "Verus ip_modmul_max_assurance_and_basis rejected variant/adder pair",
            ));
        }

        let iterations = opts.dialog_iterations.unwrap_or_else(|| n.saturating_mul(2));
        let u_pad = opts.dialog_u_pad.unwrap_or(16);
        let cmp_msb = opts.dialog_cmp_msb_bits.unwrap_or_else(|| n.min(32));
        let eps_rat = spec.error_budget.to_bigrat()?;
        let eps_nonzero = eps_rat.is_positive();
        let eps_valid = !eps_rat.is_negative();
        let require_worst_case_exact = spec.variant == IpModMulVariant::DialogExact;

        let adm_code = ip_modmul_admissible(
            n,
            false,
            n,
            variant_u8,
            adder_u8,
            true,
            req.multiplier_is_unit,
            iterations,
            u_pad,
            cmp_msb,
            eps_valid,
            eps_nonzero,
            require_worst_case_exact,
            spec.under_coherent_control,
            spec.global_phase_exact,
            opts.has_certified_synthesis_bound,
            req.claimed_assurance.rank(),
        );
        guards.push("forshor_kernel_ip_modmul::ip_modmul_admissible".into());
        if adm_code != ERR_OK {
            let (code, detail) = match adm_code {
                ERR_WIDTH_RANGE => (
                    "E:ip-modmul-width-range",
                    "Verus ip_modmul_admissible refused modulus width",
                ),
                ERR_VARIANT_INVALID => (
                    "E:ip-modmul-variant-invalid",
                    "Verus ip_modmul_admissible refused variant/adder pair",
                ),
                ERR_MULTIPLIER_NOT_UNIT => (
                    "E:modmul-nonunit-multiplier",
                    "Verus ip_modmul_admissible refused non-unit multiplier",
                ),
                ERR_EXACTNESS_MISMATCH | ERR_ZERO_APPROX_ERROR => (
                    "E:ip-modmul-error-invalid",
                    "Verus ip_modmul_admissible refused invalid approx error",
                ),
                ERR_COHERENT_CONTROL_UNSAFE => {
                    if adder_u8 == ADDER_GIDNEY_MX {
                        (
                            "E:measure-under-control",
                            "Verus ip_modmul_admissible refused Gidney MX adder under coherent control",
                        )
                    } else if !spec.global_phase_exact {
                        (
                            "E:global-phase-minus-i",
                            "Verus ip_modmul_admissible refused non-exact global phase under coherent control",
                        )
                    } else {
                        (
                            "E:ip-modmul-control-unsafe",
                            "Verus ip_modmul_admissible refused DialogApprox under coherent control",
                        )
                    }
                }
                ERR_ASSURANCE_PROMOTION => (
                    "E:assurance-promotion",
                    "Verus ip_modmul_admissible refused assurance overclaim",
                ),
                ERR_PARAM_RANGE => (
                    "E:ip-modmul-param-range",
                    "Verus ip_modmul_admissible refused out-of-range parameters",
                ),
                _ => (
                    "E:ip-modmul-param-range",
                    "Verus ip_modmul_admissible refused specification",
                ),
            };
            return Err(Refusal::new(code, RefusalClass::Rejection, detail));
        }

        // 5. Compute exact variant resource costs via Verus checked formulas.
        let (ok_cost, mut live_q, ancilla_q, tofs_or_ands, rots) = match spec.variant {
            IpModMulVariant::BeauregardPair => {
                guards.push("forshor_kernel_ip_modmul::beauregard_pair_costs_checked".into());
                beauregard_pair_costs_checked(n, n, adder_u8, opts.avail_dirty, false)
            }
            IpModMulVariant::DialogExact => {
                guards.push("forshor_kernel_ip_modmul::dialog_exact_costs_checked".into());
                dialog_exact_costs_checked(n, adder_u8, opts.compress_3to5, false)
            }
            IpModMulVariant::DialogApprox => {
                guards.push("forshor_kernel_ip_modmul::dialog_approx_costs_checked".into());
                dialog_approx_costs_checked(
                    n,
                    adder_u8,
                    opts.is_pseudo_mersenne,
                    opts.compress_3to5,
                    iterations,
                    u_pad,
                    cmp_msb,
                    false,
                )
            }
        };
        if !ok_cost {
            return Err(Refusal::new(
                "E:ip-modmul-param-range",
                RefusalClass::Limit,
                "Verus variant cost formula rejected parameters",
            ));
        }

        // 6. Optional explicit disjoint reserve allocator billing (additive, NEVER `.max()`!).
        let b10_delta_q = if opts.b10_reserve_extra > 0 {
            let (ok_r, new_q) = disjoint_reserve_allocator_cost(live_q, opts.b10_reserve_extra);
            guards.push("forshor_kernel_ip_modmul::disjoint_reserve_allocator_cost".into());
            if !ok_r {
                return Err(Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "Verus disjoint_reserve_allocator_cost overflow",
                ));
            }
            live_q = new_q;
            opts.b10_reserve_extra
        } else {
            0
        };

        // 7. Optional explicit dirty-adder bridge billing (`+1 Q`, `2*t_prim + t_copy + t_cmp` T).
        let (b2_delta_q, b2_delta_t) = if opts.apply_b2_bridge {
            let (ok_b2, new_q, dt) = b2_bridge_cost_checked(
                opts.b2_t_prim,
                opts.b2_t_copy_cnot,
                opts.b2_t_compare_sub_mod,
                live_q,
            );
            guards.push("forshor_kernel_ip_modmul::b2_bridge_cost_checked".into());
            if !ok_b2 {
                return Err(Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "Verus b2_bridge_cost_checked overflow",
                ));
            }
            live_q = new_q;
            (1u64, dt)
        } else {
            (0u64, 0u128)
        };

        let honest_max = map_kernel_grade(max_a_u8);
        let kernel_basis = map_kernel_basis(basis_u8);
        let eff_basis = CostBasis::weakest(spec.cost_basis, kernel_basis);
        let eff_grade = if req.claimed_assurance.rank() <= honest_max.rank() {
            req.claimed_assurance
        } else {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                "claimed_assurance exceeds honest Verus ceiling",
            ));
        };

        let (and_pairs, toffoli_ccx) = if adder_u8 == ADDER_GIDNEY_MX {
            (tofs_or_ands, 0u128)
        } else {
            (0u128, tofs_or_ands)
        };
        // Clean unitary Cuccaro CCX (`ADDER_CUCCARO_CLEAN`) bills 7 T/Toffoli unless
        // an explicit Jones/Selinger catalyzed ancilla (`+1` clean resident catalyst qubit) is attested!
        let (toffoli_to_t, cat_ccx_q): (u128, u64) = if adder_u8 == ADDER_GIDNEY_MX {
            (4u128, 0u64)
        } else if adder_u8 == ADDER_CUCCARO_CLEAN {
            if opts.use_catalyzed_ccx_ancilla {
                (4u128, 1u64)
            } else {
                (7u128, 0u64)
            }
        } else {
            (0u128, 0u64)
        };
        if cat_ccx_q > 0 {
            live_q = live_q.checked_add(cat_ccx_q).ok_or_else(|| {
                Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "live_q overflow adding catalyzed CCX ancilla",
                )
            })?;
        }
        let arith_t = tofs_or_ands
            .checked_mul(toffoli_to_t)
            .and_then(|v| v.checked_add(b2_delta_t))
            .ok_or_else(|| {
                Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "ip_modmul arithmetic T-count overflow",
                )
            })?;

        // fail closed: NEVER bill 0 T-gates for BeauregardPair + ADDER_QFT_DRAPER rotations at S4/BOUND!
        // Price every rotation via exact certified float-free ConstructiveBound4Log10 synthesis when
        // `has_certified_synthesis_bound == true` (requiring error_budget > 0), or mark Unpriced at S2/MODEL.
        let (t_rot_tot, t_rot_basis, eps_rot_exact) = if rots > 0 {
            if opts.has_certified_synthesis_bound {
                if !eps_rat.is_positive() {
                    return Err(Refusal::new(
                        "E:ip-modmul-error-invalid",
                        RefusalClass::Rejection,
                        "rotation-pricing refusal: BeauregardPair QftDraper with certified synthesis bound requires error_budget > 0",
                    ));
                }
                let eps_per_rot = eps_rat.div_u128(rots)?;
                let rot_price = price_rotations(
                    RotationPricingMode::ConstructiveBound4Log10,
                    rots,
                    eps_per_rot.num.magnitude(),
                    &eps_per_rot.den,
                )?;
                if rot_price.total_t_ceil == 0 {
                    return Err(Refusal::new(
                        "E:rot-pricing-zero-t",
                        RefusalClass::Rejection,
                        "certified QftDraper rotation synthesis produced 0 T-gates",
                    ));
                }
                (
                    rot_price.total_t_ceil,
                    MetricBasis::Basis(eff_basis),
                    ExactRat::from_bigrat(&eps_per_rot),
                )
            } else {
                (0u128, MetricBasis::Unpriced, ExactRat::zero())
            }
        } else {
            (0u128, MetricBasis::Unpriced, ExactRat::zero())
        };
        let total_t_per_shot = arith_t.checked_add(t_rot_tot).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "ip_modmul total_t_per_shot overflow",
            )
        })?;

        let binding_sha = sha256_hex(
            serde_json::to_string(spec)
                .unwrap_or_default()
                .as_bytes(),
        );

        let ty = SubroutineTy {
            domain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "x".to_string(),
                    encoding: RegisterEncoding::CanonicalMod { modulus_bits: n },
                    width: n,
                    polarity: WirePolarity::InPlace,
                }],
            },
            codomain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "x_out".to_string(),
                    encoding: RegisterEncoding::CanonicalMod { modulus_bits: n },
                    width: n,
                    polarity: WirePolarity::InPlace,
                }],
            },
            context: ContextAlgebra {
                supports_coherent_control: !spec.uses_midcircuit_mx
                    && spec.variant != IpModMulVariant::DialogApprox
                    && spec.global_phase_exact,
                global_phase_exact: spec.global_phase_exact,
                supports_adjoint: !spec.uses_midcircuit_mx,
                uses_midcircuit_mx: spec.uses_midcircuit_mx,
                phase_verifier: if spec.uses_midcircuit_mx {
                    PhaseVerifierKind::F2SymbolicAll2M
                } else {
                    PhaseVerifierKind::None
                },
            },
            ancilla: AncillaDiscipline {
                clean_peak: ancilla_q.saturating_add(b10_delta_q).saturating_add(b2_delta_q),
                clean_disjoint: ancilla_q
                    .saturating_add(b10_delta_q)
                    .saturating_add(b2_delta_q),
                dirty_borrowed: opts.avail_dirty,
                catalytic_resident: cat_ccx_q,
                measured_scratch: if spec.uses_midcircuit_mx { ancilla_q } else { 0 },
                restoration_verified: spec.dirty_ancilla_restored,
            },
            error: ErrorChannel {
                theta_op: spec.error_budget.clone(),
                rot_count: rots,
                eps_rot: eps_rot_exact,
                ..ErrorChannel::exact_zero()
            },
            cost: CostAlgebra {
                and_pairs,
                toffoli_ccx,
                t_single: b2_delta_t,
                rotations: rots,
                t_rot_num: t_rot_tot.to_string(),
                t_rot_den: "1".to_string(),
                clifford_1q: 0,
                clifford_2q: tofs_or_ands.saturating_mul(2),
                meas_mx: if spec.uses_midcircuit_mx {
                    tofs_or_ands
                } else {
                    0
                },
                live_q,
                disjoint_q: live_q,
                forward_extent_q: live_q,
                c_post: "UNPRICED".to_string(),
                bases: MetricBasisVec {
                    t_arith: MetricBasis::Basis(eff_basis),
                    t_rot: t_rot_basis,
                    live_q: MetricBasis::Basis(eff_basis),
                    disjoint_q: MetricBasis::Basis(eff_basis),
                    clifford_2q: MetricBasis::Basis(eff_basis),
                    err: MetricBasis::Basis(eff_basis),
                    p_keep: MetricBasis::Basis(eff_basis),
                    c_post: MetricBasis::Unpriced,
                },
            },
            cert: AssuranceCert {
                grade: eff_grade,
                ceiling: honest_max,
                used_fallback: false,
                kernel_crate: "forshor-kernel-ip-modmul".to_string(),
                binding_sha256: binding_sha,
            },
        };
        ty.validate()?;

        let variant_name = match spec.variant {
            IpModMulVariant::BeauregardPair => "beauregard_pair",
            IpModMulVariant::DialogExact => "dialog_exact",
            IpModMulVariant::DialogApprox => "dialog_approx",
        };
        let plan_sha = sha256_hex(&serde_json::to_vec(&ty).expect("SubroutineTy serializes"));
        let output = ModMulEvalOutput {
            provider_id: IP_MODMUL_PROVIDER_ID.to_string(),
            variant: spec.variant,
            width_bits: n,
            live_q,
            disjoint_q: live_q,
            and_pairs,
            toffoli_ccx,
            rotations: rots,
            effective_error: spec.error_budget.clone(),
            cert: SubroutineCert {
                schema: SUBROUTINE_CERT_SCHEMA.to_string(),
                provider_id: IP_MODMUL_PROVIDER_ID.to_string(),
                implementation_rev: IP_MODMUL_IMPL_REV.to_string(),
                variant: variant_name.to_string(),
                ty,
                plan_sha256: plan_sha,
                notes: vec![format!("basis={}", eff_basis.as_str())],
            },
        };
        validate_modmul_contract(req, &output)?;

        Ok(IpModMulDetailedOutput {
            output,
            ancilla_q,
            b2_delta_q,
            b2_delta_t,
            b10_delta_q,
            touched_extreg_qubits: touched_total,
            total_t_per_shot,
            honest_max_assurance: honest_max,
            honest_cost_basis: eff_basis,
            verus_guards_invoked: guards,
        })
    }
}

impl ModMulSlot for IpModMulProvider {
    fn slot_id(&self) -> &'static str {
        "forshor-provider-ip-modmul"
    }

    fn supports_variant(&self, _variant: IpModMulVariant) -> bool {
        true
    }

    fn evaluate_modmul(&self, req: &ModMulEvalRequest) -> Result<ModMulEvalOutput, Refusal> {
        self.evaluate_detailed(req, IpModMulOptions::default())
            .map(|d| d.output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{ExactRat, ExtReg, IpModMulSpec, IP_MODMUL_SCHEMA};

    fn dialog_exact_req(n: u64) -> ModMulEvalRequest {
        ModMulEvalRequest {
            spec: IpModMulSpec {
                schema: IP_MODMUL_SCHEMA.to_string(),
                variant: IpModMulVariant::DialogExact,
                operand_width_n: n,
                ext_reg: ExtReg {
                    active: vec![1, 2],
                    reserve: vec![3, 4],
                },
                error_budget: ExactRat::zero(),
                under_coherent_control: true,
                under_adjoint: false,
                uses_midcircuit_mx: false,
                global_phase_exact: true,
                dirty_ancilla_restored: true,
                cost_basis: CostBasis::Exact,
                claimed_assurance: AssuranceGrade::S5,
            },
            multiplier_is_unit: true,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn pc_a8_dialog_exact_approx_beauregard_and_bridges() {
        let p = IpModMulProvider::new();
        assert!(IpModMulProvider::check_small_unit_witness(15, 7, 13));
        assert!(!IpModMulProvider::check_small_unit_witness(15, 5, 3));

        for n in [128u64, 2048, 16_384] {
            let out = p.evaluate_modmul(&dialog_exact_req(n)).unwrap();
            assert_eq!(out.width_bits, n);
            assert_eq!(out.live_q, 6 * n + 8);
            assert_eq!(out.toffoli_ccx, 60u128 * u128::from(n) * u128::from(n));
        }

        // reserve (+4 Q) + dirty-adder bridge (+1 Q) additive billing check (with explicit non-tautological bridge flags)!
        let det = p
            .evaluate_detailed(
                &dialog_exact_req(2048),
                IpModMulOptions {
                    b10_reserve_extra: 4,
                    apply_b2_bridge: true,
                    b2_t_prim: 100,
                    b2_t_copy_cnot: 0,
                    b2_t_compare_sub_mod: 40,
                    b2_inside_outer_ctrl: Some(true),
                    b2_output_canonical_mod_n: Some(true),
                    ..Default::default()
                },
            )
            .unwrap();
        assert_eq!(det.b10_delta_q, 4);
        assert_eq!(det.b2_delta_q, 1);
        assert_eq!(det.b2_delta_t, 240);
        assert_eq!(det.output.live_q, 6 * 2048 + 8 + 4 + 1);
        // Clean unitary Cuccaro CCX billed at 7 T/Toffoli by default!
        assert_eq!(det.total_t_per_shot, 7 * det.output.toffoli_ccx + 240);

        // DialogApprox (uncontrolled, Cuccaro -> S4/BOUND) & BeauregardPair (QFT Draper, S4/BOUND)
        let mut approx = dialog_exact_req(2048);
        approx.spec.variant = IpModMulVariant::DialogApprox;
        approx.spec.under_coherent_control = false;
        approx.spec.error_budget = ExactRat::from_u128(1, 100_000).unwrap();
        approx.spec.cost_basis = CostBasis::Bound;
        approx.spec.claimed_assurance = AssuranceGrade::S4;
        approx.claimed_assurance = AssuranceGrade::S4;
        assert!(p.evaluate_modmul(&approx).is_ok());

        let mut beau = dialog_exact_req(2048);
        beau.spec.variant = IpModMulVariant::BeauregardPair;
        beau.spec.error_budget = ExactRat::from_u128(1, 1000).unwrap();
        beau.spec.cost_basis = CostBasis::Bound;
        beau.spec.claimed_assurance = AssuranceGrade::S4;
        beau.claimed_assurance = AssuranceGrade::S4;
        let det_b = p
            .evaluate_detailed(
                &beau,
                IpModMulOptions {
                    use_qft_draper: true,
                    has_certified_synthesis_bound: true,
                    ..Default::default()
                },
            )
            .unwrap();
        assert_eq!(det_b.output.live_q, 2 * 2048 + 3);
        // fail closed: BeauregardPair + QFT Draper MUST price all 34.4B rotations (non-zero T & t_rot_num)!
        assert!(det_b.output.rotations > 0);
        assert!(det_b.total_t_per_shot > det_b.output.rotations * 14);
        assert_ne!(det_b.output.cert.ty.cost.t_rot_num, "0");
    }

    #[test]
    fn nc_a8_b10_b2_refused_fail_closed() {
        let p = IpModMulProvider::new();
        let mut aliased = dialog_exact_req(2048);
        aliased.spec.ext_reg.reserve.push(1);
        assert_eq!(
            p.evaluate_modmul(&aliased).unwrap_err().code,
            "E:reserve-register-alias"
        );

        let mut bad_w = dialog_exact_req(127);
        assert_eq!(
            p.evaluate_modmul(&bad_w).unwrap_err().code,
            "E:ip-modmul-width-range"
        );
        bad_w.spec.operand_width_n = 16_385;
        assert_eq!(
            p.evaluate_modmul(&bad_w).unwrap_err().code,
            "E:ip-modmul-width-range"
        );

        let mut minus_i = dialog_exact_req(2048);
        minus_i.spec.global_phase_exact = false;
        assert_eq!(
            p.evaluate_modmul(&minus_i).unwrap_err().code,
            "E:global-phase-minus-i"
        );
    }

    #[test]
    fn nc_l1_c05_h02_m02_m07_ip_modmul_regressions() {
        let p = IpModMulProvider::new();

        // map_kernel_grade fails CLOSED to S0 on invalid ranks!
        assert_eq!(map_kernel_grade(5), AssuranceGrade::S5);
        assert_eq!(map_kernel_grade(6), AssuranceGrade::S0);
        assert_eq!(map_kernel_grade(255), AssuranceGrade::S0);

        // soundness check: apply_b2_bridge=true without explicit b2_inside_outer_ctrl / b2_output_canonical_mod_n fails closed!
        let req = dialog_exact_req(2048);
        assert_eq!(
            p.evaluate_detailed(
                &req,
                IpModMulOptions {
                    apply_b2_bridge: true,
                    b2_output_canonical_mod_n: Some(true),
                    ..Default::default()
                },
            )
            .unwrap_err()
            .code,
            "E:dirty-garbage-leak"
        );
        assert_eq!(
            p.evaluate_detailed(
                &req,
                IpModMulOptions {
                    apply_b2_bridge: true,
                    b2_inside_outer_ctrl: Some(true),
                    ..Default::default()
                },
            )
            .unwrap_err()
            .code,
            "E:encoding-mismatch"
        );

        // soundness check: DialogApprox + ADDER_GIDNEY_MX adds +n carry workspace and caps at S2/MODEL!
        let mut approx_mx = dialog_exact_req(2048);
        approx_mx.spec.variant = IpModMulVariant::DialogApprox;
        approx_mx.spec.under_coherent_control = false;
        approx_mx.spec.uses_midcircuit_mx = true;
        approx_mx.spec.error_budget = ExactRat::from_u128(1, 100_000).unwrap();
        approx_mx.spec.cost_basis = CostBasis::Bound;
        approx_mx.spec.claimed_assurance = AssuranceGrade::S4;
        approx_mx.claimed_assurance = AssuranceGrade::S4;
        assert_eq!(
            p.evaluate_modmul(&approx_mx).unwrap_err().code,
            "E:assurance-promotion"
        );
        approx_mx.spec.cost_basis = CostBasis::Model;
        approx_mx.spec.claimed_assurance = AssuranceGrade::S2;
        approx_mx.claimed_assurance = AssuranceGrade::S2;
        let det_mx = p
            .evaluate_detailed(&approx_mx, IpModMulOptions::default())
            .unwrap();
        // Cuccaro live_q = 2*n + 4*n + 16 + 32 = 6*n + 48; Gidney MX adds +n carry workspace => 7*n + 48!
        assert_eq!(det_mx.output.live_q, 7 * 2048 + 48);
        assert_eq!(det_mx.honest_max_assurance, AssuranceGrade::S2);
        assert_eq!(det_mx.honest_cost_basis, CostBasis::Model);

        // fail closed: BeauregardPair + QFT Draper with error_budget == 0 MUST fail closed!
        let mut beau_zero = dialog_exact_req(2048);
        beau_zero.spec.variant = IpModMulVariant::BeauregardPair;
        beau_zero.spec.error_budget = ExactRat::zero();
        beau_zero.spec.cost_basis = CostBasis::Bound;
        beau_zero.spec.claimed_assurance = AssuranceGrade::S4;
        beau_zero.claimed_assurance = AssuranceGrade::S4;
        assert_eq!(
            p.evaluate_detailed(
                &beau_zero,
                IpModMulOptions {
                    use_qft_draper: true,
                    has_certified_synthesis_bound: true,
                    ..Default::default()
                },
            )
            .unwrap_err()
            .code,
            "E:ip-modmul-error-invalid"
        );

        // Clean unitary Cuccaro CCX = 7 T/Toffoli; attested catalyzed CCX = 4 T/Toffoli + 1 catalyst Q!
        let det_clean = p
            .evaluate_detailed(&req, IpModMulOptions::default())
            .unwrap();
        let det_cat = p
            .evaluate_detailed(
                &req,
                IpModMulOptions {
                    use_catalyzed_ccx_ancilla: true,
                    ..Default::default()
                },
            )
            .unwrap();
        assert_eq!(det_clean.total_t_per_shot, 7 * det_clean.output.toffoli_ccx);
        assert_eq!(det_cat.total_t_per_shot, 4 * det_cat.output.toffoli_ccx);
        assert_eq!(det_cat.output.live_q, det_clean.output.live_q + 1);
    }
}
