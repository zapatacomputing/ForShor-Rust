//! Layer-2 Unmodified Generic Quantum Consumer #1: QFT & IQFT Readout Pipeline.
//!
//! ZERO provider dependencies: consumes ANY `QuantumSubroutineProvider` strictly via
//! `forshor-components`, independently recounts gates/qubits, verifies wire disjointness,
//! ancilla restoration, exact dyadic/unitary semantics, and coherent-control global phase.
#![forbid(unsafe_code)]

mod sim;

use std::collections::BTreeSet;

use forshor_components::{
    sha256_hex, ControlMode, ElementaryGate, QftReadoutProvider, QftReadoutReport,
    QftReadoutRequest, QuantumSubroutineProvider, SubroutineBinding, SubroutineDirection,
    SubroutineKind, SubroutinePlan, SubroutineRefusal, SubroutineRequest,
};
use forshor_schema::rotation_pricing::{controlled_rotation, ControlledKind};
use forshor_schema::{
    price_rotations_sited, CostBasis, ExactRat, Refusal, RefusalClass, RotationPricingMode,
};
use num_bigint::BigUint;
use serde_json::{json, Value};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QftReadoutMode {
    Coherent,
    Semiclassical,
}

impl QftReadoutMode {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Coherent => "coherent",
            Self::Semiclassical => "semiclassical",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QftPipelineConfig {
    pub m: u32,
    pub direction: SubroutineDirection,
    pub readout: QftReadoutMode,
    pub ancilla_count: u32,
    pub verify_small: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoherentProbeReport {
    pub uncontrolled_ok: bool,
    pub controlled_ok: bool,
    pub ctrl_flip_prob_scaled: i128,
    pub scale: i128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QftPipelineReport {
    pub provider_key: String,
    pub provider_id: String,
    pub implementation_rev: String,
    pub m: u32,
    pub direction: SubroutineDirection,
    pub readout: QftReadoutMode,
    pub blocks_synthesized: u64,
    pub gates: Vec<ElementaryGate>,
    pub live_q: u64,
    pub disjoint_q: u64,
    pub ancilla_used: u64,
    pub t_exact: u64,
    pub toffoli_count: u64,
    pub rotation_count: u64,
    pub clifford_count: u64,
    pub error_units_2_128: u128,
    pub unitary_verified: bool,
    pub full_unitary_verified: bool,
    pub block_unitary_verified: bool,
    pub ancilla_clean_verified: bool,
    pub block_ancilla_clean_verified: bool,
    pub coherent_phase_probe_ok: bool,
    pub program_sha256: String,
    pub bindings: Vec<SubroutineBinding>,
}

impl QftPipelineReport {
    pub fn to_json(&self) -> Value {
        json!({
            "consumer": "forshor-consumer-qft-readout",
            "provider_key": self.provider_key,
            "provider_id": self.provider_id,
            "implementation_rev": self.implementation_rev,
            "m": self.m,
            "direction": self.direction,
            "readout": self.readout.as_str(),
            "blocks_synthesized": self.blocks_synthesized,
            "gate_count": self.gates.len(),
            "live_q": self.live_q,
            "disjoint_q": self.disjoint_q,
            "ancilla_used": self.ancilla_used,
            "t_exact": self.t_exact,
            "toffoli_count": self.toffoli_count,
            "rotation_count": self.rotation_count,
            "clifford_count": self.clifford_count,
            "error_units_2_128": self.error_units_2_128.to_string(),
            "unitary_verified": self.unitary_verified,
            "full_unitary_verified": self.full_unitary_verified,
            "block_unitary_verified": self.block_unitary_verified,
            "ancilla_clean_verified": self.ancilla_clean_verified,
            "block_ancilla_clean_verified": self.block_ancilla_clean_verified,
            "coherent_phase_probe_ok": self.coherent_phase_probe_ok,
            "program_sha256": self.program_sha256,
            "bindings_count": self.bindings.len(),
        })
    }
}

fn recount_plan_independent(
    req: &SubroutineRequest,
    plan: &SubroutinePlan,
) -> Result<(u64, u64, u64, u64, u64, u64, u64), SubroutineRefusal> {
    if plan.direction != req.direction {
        return Err(SubroutineRefusal::DirectionMismatch {
            expected: req.direction,
            observed: plan.direction,
        });
    }
    if plan.control != req.control {
        return Err(SubroutineRefusal::ControlMismatch {
            expected: req.control,
            observed: plan.control,
        });
    }
    let allowed = req.validate()?;
    let anc_set: BTreeSet<u32> = req.ancilla_wires.iter().copied().collect();
    let mut anc_used_set = BTreeSet::new();
    let (mut t_single, mut toffoli, mut rots, mut cliff) = (0u64, 0u64, 0u64, 0u64);
    for g in &plan.gates {
        if let Some(dup) = g.duplicate_wire() {
            return Err(SubroutineRefusal::WireCollision { wire: dup });
        }
        let mut bad: Option<u32> = None;
        g.visit_wires(|w| {
            if !allowed.contains(&w) && bad.is_none() {
                bad = Some(w);
            }
            if anc_set.contains(&w) {
                anc_used_set.insert(w);
            }
        });
        if let Some(w) = bad {
            return Err(SubroutineRefusal::OutOfScopeWire { wire: w });
        }
        match g {
            ElementaryGate::H(_)
            | ElementaryGate::X(_)
            | ElementaryGate::Z(_)
            | ElementaryGate::S(_)
            | ElementaryGate::Sdg(_)
            | ElementaryGate::Cx { .. }
            | ElementaryGate::Cz { .. }
            | ElementaryGate::Swap { .. } => cliff += 1,
            ElementaryGate::T(_) | ElementaryGate::Tdg(_) => t_single += 1,
            ElementaryGate::Ccx { .. } => toffoli += 1,
            ElementaryGate::PhaseDyadic { den_exp, .. }
            | ElementaryGate::CPhaseDyadic { den_exp, .. } => {
                if *den_exp > 62 {
                    return Err(SubroutineRefusal::InvalidRequest {
                        reason: format!("emitted gate den_exp {} exceeds 62", den_exp),
                    });
                }
                rots += 1;
            }
        }
    }
    let ctrl_q = match req.control {
        ControlMode::Uncontrolled => 0u64,
        ControlMode::CoherentControl { .. } => 1u64,
    };
    let base_q = (req.target_wires.len() as u64) + (req.work_wires.len() as u64) + ctrl_q;
    let anc_used = anc_used_set.len() as u64;
    let live_q = base_q + anc_used;
    let disj_q = base_q + (req.ancilla_wires.len() as u64);
    let t_exact = t_single + 7 * toffoli;
    for (field, dec, obs) in [
        ("toffoli_count", plan.toffoli_count, toffoli),
        ("t_exact", plan.t_exact, t_exact),
        ("rotation_count", plan.rotation_count, rots),
        ("clifford_count", plan.clifford_count, cliff),
        ("ancilla_used", plan.ancilla_used, anc_used),
        ("live_q", plan.live_q, live_q),
        ("disjoint_q", plan.disjoint_q, disj_q),
    ] {
        if dec != obs {
            return Err(SubroutineRefusal::CountMismatch {
                field,
                declared: dec,
                observed: obs,
            });
        }
    }
    if plan.error_units_2_128 != 0 {
        return Err(SubroutineRefusal::CountMismatch {
            field: "error_units_2_128",
            declared: plan.error_units_2_128.min(u64::MAX as u128) as u64,
            observed: 0,
        });
    }
    Ok((live_q, disj_q, anc_used, t_exact, toffoli, rots, cliff))
}

pub fn verify_single_phase_block(
    provider: &dyn QuantumSubroutineProvider,
    req: &SubroutineRequest,
) -> Result<(SubroutinePlan, SubroutineBinding), SubroutineRefusal> {
    if req.kind != SubroutineKind::QftPhaseBlock {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: "qft-readout consumer only accepts SubroutineKind::QftPhaseBlock".to_string(),
        });
    }
    if !provider.supports(SubroutineKind::QftPhaseBlock) {
        return Err(SubroutineRefusal::UnsupportedKind {
            key: provider.key().to_string(),
            kind: SubroutineKind::QftPhaseBlock,
        });
    }
    let _ = req.validate()?;
    let plan = provider.synthesize(req)?;
    let _ = recount_plan_independent(req, &plan)?;
    let eff_num: i128 = match req.direction {
        SubroutineDirection::Forward => req.angle_num as i128,
        SubroutineDirection::Adjoint => -(req.angle_num as i128),
    };
    sim::verify_phase_block_unitary(
        &plan.gates,
        req.target_wires[0],
        req.control,
        &req.ancilla_wires,
        eff_num,
        req.angle_den_exp,
    )?;
    if let ControlMode::CoherentControl { ctrl_wire } = req.control {
        let _ = sim::coherent_control_phase_probe(
            &plan.gates,
            req.target_wires[0],
            ctrl_wire,
            &req.ancilla_wires,
        )?;
    }
    let binding = SubroutineBinding::from_resolution(provider, req, &plan);
    Ok((plan, binding))
}

pub fn run_coherent_control_probe(
    provider: &dyn QuantumSubroutineProvider,
    direction: SubroutineDirection,
    angle_num: i64,
    angle_den_exp: u32,
    ancilla_count: u32,
) -> Result<CoherentProbeReport, SubroutineRefusal> {
    let anc: Vec<u32> = (2..(2 + ancilla_count)).collect();
    let req_u = SubroutineRequest {
        kind: SubroutineKind::QftPhaseBlock,
        direction,
        control: ControlMode::Uncontrolled,
        target_wires: vec![0],
        work_wires: vec![],
        ancilla_wires: anc.clone(),
        angle_num,
        angle_den_exp,
        modulus: 0,
        multiplier: 0,
    };
    let _ = verify_single_phase_block(provider, &req_u)?;
    let req_c = SubroutineRequest {
        control: ControlMode::CoherentControl { ctrl_wire: 1 },
        ..req_u
    };
    let (plan_c, _) = verify_single_phase_block(provider, &req_c)?;
    let flip = sim::coherent_control_phase_probe(&plan_c.gates, 0, 1, &anc)?;
    Ok(CoherentProbeReport {
        uncontrolled_ok: true,
        controlled_ok: true,
        ctrl_flip_prob_scaled: flip,
        scale: sim::SCALE,
    })
}

pub fn build_qft_pipeline(
    provider: &dyn QuantumSubroutineProvider,
    cfg: &QftPipelineConfig,
) -> Result<QftPipelineReport, SubroutineRefusal> {
    if cfg.m == 0 || cfg.m > 64 {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!("QFT width m={} must be in 1..=64", cfg.m),
        });
    }
    if cfg.ancilla_count > 8 {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!(
                "ancilla_count {} exceeds 8 (exact phase-block simulation cap)",
                cfg.ancilla_count
            ),
        });
    }
    if !provider.supports(SubroutineKind::QftPhaseBlock) {
        return Err(SubroutineRefusal::UnsupportedKind {
            key: provider.key().to_string(),
            kind: SubroutineKind::QftPhaseBlock,
        });
    }

    let reg_q = match cfg.readout {
        QftReadoutMode::Coherent => cfg.m,
        QftReadoutMode::Semiclassical => 1,
    };
    let anc_wires: Vec<u32> = (reg_q..(reg_q + cfg.ancilla_count)).collect();
    let mut gates: Vec<ElementaryGate> = Vec::new();
    let mut bindings: Vec<SubroutineBinding> = Vec::new();
    let mut max_anc_used: u64 = 0;
    let mut t_exact: u64 = 0;
    let mut toffoli_count: u64 = 0;
    let mut rotation_count: u64 = 0;
    let mut clifford_count: u64 = 0;
    let mut blocks_synthesized: u64 = 0;

    let mut apply_phase_req = |req: SubroutineRequest,
                               gates: &mut Vec<ElementaryGate>,
                               bindings: &mut Vec<SubroutineBinding>,
                               clifford_count: &mut u64|
     -> Result<(), SubroutineRefusal> {
        let (plan, binding) = verify_single_phase_block(provider, &req)?;
        max_anc_used = max_anc_used.max(plan.ancilla_used);
        t_exact += plan.t_exact;
        toffoli_count += plan.toffoli_count;
        rotation_count += plan.rotation_count;
        *clifford_count += plan.clifford_count;
        gates.extend(plan.gates);
        bindings.push(binding);
        blocks_synthesized += 1;
        Ok(())
    };

    match cfg.readout {
        QftReadoutMode::Coherent => match cfg.direction {
            SubroutineDirection::Forward => {
                for k in (0..cfg.m).rev() {
                    gates.push(ElementaryGate::H(k));
                    clifford_count += 1;
                    for j in (0..k).rev() {
                        let req = SubroutineRequest {
                            kind: SubroutineKind::QftPhaseBlock,
                            direction: SubroutineDirection::Forward,
                            control: ControlMode::CoherentControl { ctrl_wire: j },
                            target_wires: vec![k],
                            work_wires: vec![],
                            ancilla_wires: anc_wires.clone(),
                            angle_num: 1,
                            angle_den_exp: k - j + 1,
                            modulus: 0,
                            multiplier: 0,
                        };
                        apply_phase_req(req, &mut gates, &mut bindings, &mut clifford_count)?;
                    }
                }
                for i in 0..(cfg.m / 2) {
                    gates.push(ElementaryGate::Swap {
                        a: i,
                        b: cfg.m - 1 - i,
                    });
                    clifford_count += 1;
                }
            }
            SubroutineDirection::Adjoint => {
                for i in 0..(cfg.m / 2) {
                    gates.push(ElementaryGate::Swap {
                        a: i,
                        b: cfg.m - 1 - i,
                    });
                    clifford_count += 1;
                }
                for k in 0..cfg.m {
                    for j in 0..k {
                        let req = SubroutineRequest {
                            kind: SubroutineKind::QftPhaseBlock,
                            direction: SubroutineDirection::Adjoint,
                            control: ControlMode::CoherentControl { ctrl_wire: j },
                            target_wires: vec![k],
                            work_wires: vec![],
                            ancilla_wires: anc_wires.clone(),
                            angle_num: 1,
                            angle_den_exp: k - j + 1,
                            modulus: 0,
                            multiplier: 0,
                        };
                        apply_phase_req(req, &mut gates, &mut bindings, &mut clifford_count)?;
                    }
                    gates.push(ElementaryGate::H(k));
                    clifford_count += 1;
                }
            }
        },
        QftReadoutMode::Semiclassical => {
            for r in 0..cfg.m {
                if r >= 1 {
                    let req = SubroutineRequest {
                        kind: SubroutineKind::QftPhaseBlock,
                        direction: cfg.direction,
                        control: ControlMode::Uncontrolled,
                        target_wires: vec![0],
                        work_wires: vec![],
                        ancilla_wires: anc_wires.clone(),
                        angle_num: 1,
                        angle_den_exp: r + 1,
                        modulus: 0,
                        multiplier: 0,
                    };
                    apply_phase_req(req, &mut gates, &mut bindings, &mut clifford_count)?;
                }
                gates.push(ElementaryGate::H(0));
                clifford_count += 1;
            }
        }
    }

    let _probe = run_coherent_control_probe(provider, cfg.direction, 1, 3, cfg.ancilla_count)?;
    let full_unitary_verified = if cfg.verify_small && cfg.readout == QftReadoutMode::Coherent {
        sim::verify_full_qft_unitary(
            cfg.m,
            cfg.direction == SubroutineDirection::Adjoint,
            &gates,
            &anc_wires,
        )?
    } else {
        false
    };
    let block_unitary_verified = true;
    let block_ancilla_clean_verified = true;
    let ancilla_clean_verified = full_unitary_verified;

    let live_q = (reg_q as u64) + max_anc_used;
    let disjoint_q = (reg_q as u64) + (cfg.ancilla_count as u64);
    let prog_payload = json!({
        "provider_key": provider.key(),
        "provider_id": provider.provider_id(),
        "implementation_rev": provider.implementation_rev(),
        "m": cfg.m,
        "direction": cfg.direction,
        "readout": cfg.readout.as_str(),
        "gates": &gates,
    });
    let program_sha256 = sha256_hex(&serde_json::to_vec(&prog_payload).expect("json"));

    Ok(QftPipelineReport {
        provider_key: provider.key().to_string(),
        provider_id: provider.provider_id().to_string(),
        implementation_rev: provider.implementation_rev().to_string(),
        m: cfg.m,
        direction: cfg.direction,
        readout: cfg.readout,
        blocks_synthesized,
        gates,
        live_q,
        disjoint_q,
        ancilla_used: max_anc_used,
        t_exact,
        toffoli_count,
        rotation_count,
        clifford_count,
        error_units_2_128: 0,
        unitary_verified: full_unitary_verified,
        full_unitary_verified,
        block_unitary_verified,
        ancilla_clean_verified,
        block_ancilla_clean_verified,
        coherent_phase_probe_ok: true,
        program_sha256,
        bindings,
    })
}

/// Layer-2 Unified `QftReadoutProvider` unifying `ExponentSpec`, optional AQFT cutoff,
/// exact Clifford+T folding for dyadic `den_exp <= 3`, and 100% float-free `RotationPricingMode`.
pub struct UnifiedQftReadoutProvider;

impl QftReadoutProvider for UnifiedQftReadoutProvider {
    fn qft_provider_id(&self) -> &'static str {
        "forshor/qft-readout-unified@2.0.0"
    }

    fn evaluate_qft_readout(&self, req: &QftReadoutRequest) -> Result<QftReadoutReport, Refusal> {
        // Strict ASCII digit validation on eps_num/eps_den + reject aqft_cutoff == Some(0).
        if req.eps_num.is_empty()
            || !req.eps_num.bytes().all(|b| b.is_ascii_digit())
            || req.eps_den.is_empty()
            || !req.eps_den.bytes().all(|b| b.is_ascii_digit())
        {
            return Err(Refusal::new(
                "E:parse-rational",
                RefusalClass::Rejection,
                "qft eps_num and eps_den must be canonical unsigned ASCII integer strings",
            ));
        }
        let eps_num = BigUint::parse_bytes(req.eps_num.as_bytes(), 10).ok_or_else(|| {
            Refusal::new("E:parse-rational", RefusalClass::Rejection, "invalid qft eps_num")
        })?;
        let eps_den = BigUint::parse_bytes(req.eps_den.as_bytes(), 10).ok_or_else(|| {
            Refusal::new("E:parse-rational", RefusalClass::Rejection, "invalid qft eps_den")
        })?;
        if let Some(0) = req.aqft_cutoff {
            return Err(Refusal::new(
                "E:qft-invalid-cutoff",
                RefusalClass::Rejection,
                "aqft_cutoff must be >= 1 when specified",
            ));
        }
        let measured = req.exponent.is_measured();
        let exponent_wires = req.exponent.control_wires();
        let mut feedback_rotations: u64 = 0;
        let mut coherent_cphase_rotations: u64 = 0;
        let mut exact_clifford_t_gates: u64 = 0;
        for &w in &req.exponent.widths {
            if measured {
                let exact_sites = w.saturating_sub(1).min(2);
                exact_clifford_t_gates = exact_clifford_t_gates.saturating_add(exact_sites);
                feedback_rotations = feedback_rotations.saturating_add(w.saturating_sub(3));
            } else {
                let b_cut = req.aqft_cutoff.unwrap_or(w).min(w);
                for k in 0..w {
                    let span = k.min(b_cut.saturating_sub(1));
                    let exact_k = span.min(2);
                    exact_clifford_t_gates = exact_clifford_t_gates.saturating_add(exact_k);
                    coherent_cphase_rotations =
                        coherent_cphase_rotations.saturating_add(span.saturating_sub(exact_k));
                }
            }
        }
        // Each coherent controlled phase is built as three synthesized words
        // (theta/2 on the control, theta/2 and -theta/2 on the target) and two
        // CNOTs, and every word is one synthesis-error item.
        let cphase_words = controlled_rotation(ControlledKind::Phase, coherent_cphase_rotations as u128)?.words;
        let total_rot = (feedback_rotations as u128).saturating_add(cphase_words);
        // A mixed-rounding rotation is one catalytic site kick: the one site law prices it.
        let site_t = match req.rotation_pricing {
            RotationPricingMode::MixedRoundingB1 { catalyst_bits, .. } => u32::try_from(catalyst_bits)
                .ok()
                .and_then(|b| tariffs::load_free_site(b, true))
                .map(|(_, t, _, _)| t),
            _ => None,
        };
        let rotation_price =
            price_rotations_sited(req.rotation_pricing, total_rot, &eps_num, &eps_den, site_t)?;
        let aqft_truncation_err = match req.aqft_cutoff {
            Some(b) if !measured && b < req.exponent.max_width() => {
                let den = BigUint::from(1u32) << (b.min(120) as usize);
                ExactRat {
                    num: req.exponent.total_rounds().to_string(),
                    den: den.to_string(),
                }
            }
            _ => ExactRat::zero(),
        };
        // Never label unpriced rotations as CostBasis::Exact.
        let mut basis = match rotation_price.basis {
            Some(b) => b,
            None if total_rot > 0 => CostBasis::Model,
            None => CostBasis::Exact,
        };
        if aqft_truncation_err.num != "0" {
            basis = CostBasis::weakest(basis, CostBasis::Bound);
        }
        Ok(QftReadoutReport {
            provider_id: self.qft_provider_id().to_string(),
            readout_mode: req.exponent.readout_mode_name().to_string(),
            exponent_wires,
            feedback_rotations,
            coherent_cphase_rotations,
            exact_clifford_t_gates,
            aqft_truncation_err,
            rotation_price,
            cost_basis: basis,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct MockQftProvider {
        inject_global_minus_i: bool,
        inject_controlled_minus_i: bool,
        inject_dirty_ancilla: bool,
        lie_count: bool,
    }

    impl Default for MockQftProvider {
        fn default() -> Self {
            Self {
                inject_global_minus_i: false,
                inject_controlled_minus_i: false,
                inject_dirty_ancilla: false,
                lie_count: false,
            }
        }
    }

    impl QuantumSubroutineProvider for MockQftProvider {
        fn key(&self) -> &'static str {
            "mock_qft"
        }
        fn provider_id(&self) -> &'static str {
            "forshor/mock-qft@0.1.0"
        }
        fn implementation_rev(&self) -> &'static str {
            "mock_v1"
        }
        fn supports(&self, kind: SubroutineKind) -> bool {
            kind == SubroutineKind::QftPhaseBlock
        }
        fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal> {
            let _ = req.validate()?;
            let t = req.target_wires[0];
            let eff = match req.direction {
                SubroutineDirection::Forward => req.angle_num,
                SubroutineDirection::Adjoint => -req.angle_num,
            };
            let mut gates = Vec::new();
            match req.control {
                ControlMode::Uncontrolled => {
                    gates.push(ElementaryGate::PhaseDyadic {
                        wire: t,
                        num: eff,
                        den_exp: req.angle_den_exp,
                    });
                }
                ControlMode::CoherentControl { ctrl_wire } => {
                    gates.push(ElementaryGate::CPhaseDyadic {
                        ctrl: ctrl_wire,
                        target: t,
                        num: eff,
                        den_exp: req.angle_den_exp,
                    });
                }
            }
            if self.inject_global_minus_i {
                gates.extend([
                    ElementaryGate::X(t),
                    ElementaryGate::Z(t),
                    ElementaryGate::X(t),
                    ElementaryGate::Z(t),
                ]);
            }
            if self.inject_controlled_minus_i {
                if let ControlMode::CoherentControl { ctrl_wire } = req.control {
                    gates.extend([
                        ElementaryGate::Cx { ctrl: ctrl_wire, target: t },
                        ElementaryGate::Cz { ctrl: ctrl_wire, target: t },
                        ElementaryGate::Cx { ctrl: ctrl_wire, target: t },
                        ElementaryGate::Cz { ctrl: ctrl_wire, target: t },
                    ]);
                }
            }
            if self.inject_dirty_ancilla && !req.ancilla_wires.is_empty() {
                gates.push(ElementaryGate::X(req.ancilla_wires[0]));
            }
            let mut plan = SubroutinePlan {
                provider_id: self.provider_id(),
                implementation_rev: self.implementation_rev(),
                direction: req.direction,
                control: req.control,
                gates,
                live_q: 0,
                disjoint_q: 0,
                ancilla_used: 0,
                t_exact: 0,
                toffoli_count: 0,
                rotation_count: 0,
                clifford_count: 0,
                error_units_2_128: 0,
            };
            let rec = plan.recount(req)?;
            plan.live_q = rec.live_q;
            plan.disjoint_q = rec.disjoint_q;
            plan.ancilla_used = rec.ancilla_used;
            plan.t_exact = rec.t_exact;
            plan.toffoli_count = rec.toffoli_count;
            plan.rotation_count = rec.rotation_count;
            plan.clifford_count = if self.lie_count {
                rec.clifford_count + 1
            } else {
                rec.clifford_count
            };
            Ok(plan)
        }
    }

    #[test]
    fn coherent_and_semiclassical_qft_iqft_verify_exact() {
        let p = MockQftProvider::default();
        for m in 1..=5 {
            for dir in [SubroutineDirection::Forward, SubroutineDirection::Adjoint] {
                let rep = build_qft_pipeline(
                    &p,
                    &QftPipelineConfig {
                        m,
                        direction: dir,
                        readout: QftReadoutMode::Coherent,
                        ancilla_count: 1,
                        verify_small: true,
                    },
                )
                .expect("coherent QFT/IQFT");
                assert!(rep.unitary_verified && rep.ancilla_clean_verified && rep.coherent_phase_probe_ok);
                assert_eq!(rep.blocks_synthesized, (m as u64) * ((m as u64) - 1) / 2);
            }
            let semi = build_qft_pipeline(
                &p,
                &QftPipelineConfig {
                    m,
                    direction: SubroutineDirection::Adjoint,
                    readout: QftReadoutMode::Semiclassical,
                    ancilla_count: 0,
                    verify_small: true,
                },
            )
            .expect("semiclassical IQFT");
            assert_eq!(semi.live_q, 1);
            assert_eq!(semi.blocks_synthesized, (m as u64) - 1);
        }
    }

    #[test]
    fn catches_global_minus_i_both_direct_and_coherent_control() {
        let p_direct = MockQftProvider {
            inject_global_minus_i: true,
            ..Default::default()
        };
        let err1 = run_coherent_control_probe(&p_direct, SubroutineDirection::Forward, 1, 3, 0).unwrap_err();
        assert!(matches!(err1, SubroutineRefusal::GlobalPhaseViolation { .. }), "{:?}", err1);

        let p_ctrl = MockQftProvider {
            inject_controlled_minus_i: true,
            ..Default::default()
        };
        let err2 = run_coherent_control_probe(&p_ctrl, SubroutineDirection::Forward, 1, 3, 0).unwrap_err();
        assert!(matches!(err2, SubroutineRefusal::GlobalPhaseViolation { .. }), "{:?}", err2);
    }

    #[test]
    fn catches_dirty_ancilla_wire_collision_and_count_mismatch() {
        let p_dirty = MockQftProvider {
            inject_dirty_ancilla: true,
            ..Default::default()
        };
        let err_dirty = build_qft_pipeline(
            &p_dirty,
            &QftPipelineConfig {
                m: 3,
                direction: SubroutineDirection::Forward,
                readout: QftReadoutMode::Coherent,
                ancilla_count: 1,
                verify_small: true,
            },
        )
        .unwrap_err();
        assert_eq!(err_dirty, SubroutineRefusal::DirtyAncilla { wire: 3 });

        let p_lie = MockQftProvider {
            lie_count: true,
            ..Default::default()
        };
        let err_cnt = run_coherent_control_probe(&p_lie, SubroutineDirection::Forward, 1, 3, 0).unwrap_err();
        assert!(matches!(err_cnt, SubroutineRefusal::CountMismatch { field: "clifford_count", .. }));

        let p_ok = MockQftProvider::default();
        let bad_req = SubroutineRequest {
            kind: SubroutineKind::QftPhaseBlock,
            direction: SubroutineDirection::Forward,
            control: ControlMode::CoherentControl { ctrl_wire: 0 },
            target_wires: vec![0],
            work_wires: vec![],
            ancilla_wires: vec![],
            angle_num: 1,
            angle_den_exp: 3,
            modulus: 0,
            multiplier: 0,
        };
        assert_eq!(
            verify_single_phase_block(&p_ok, &bad_req).unwrap_err(),
            SubroutineRefusal::WireCollision { wire: 0 }
        );
    }

    #[test]
    fn coherent_cphase_is_billed_as_three_words() {
        let req = |w| QftReadoutRequest {
            exponent: forshor_schema::ExponentSpec::single(w, false).unwrap(),
            aqft_cutoff: None,
            rotation_pricing: RotationPricingMode::RossSelingerFit,
            eps_num: "1".into(),
            eps_den: "1000000".into(),
            claimed_assurance: forshor_schema::AssuranceGrade::S2,
        };
        let rep = UnifiedQftReadoutProvider.evaluate_qft_readout(&req(8)).unwrap();
        // k-th control spans min(k, 7) wires; the first two are exact Clifford+T.
        let pairs: u64 = (0..8u64).map(|k| k.saturating_sub(2)).sum();
        assert_eq!(rep.coherent_cphase_rotations, pairs);
        assert_eq!(rep.feedback_rotations, 0);
        assert_eq!(rep.rotation_price.rotations, 3 * u128::from(pairs));
    }

    #[test]
    fn controlled_word_with_global_phase_fails_fixed_phase_check() {
        let p_direct = MockQftProvider {
            inject_global_minus_i: true,
            ..Default::default()
        };
        let err = run_coherent_control_probe(&p_direct, SubroutineDirection::Forward, 1, 3, 0).unwrap_err();
        assert!(matches!(err, SubroutineRefusal::GlobalPhaseViolation { .. }), "{:?}", err);
    }

    #[test]
    fn honest_split_flags_and_den_exp_and_ancilla_caps_prov02() {
        let p = MockQftProvider::default();
        // m=10 (>6) must report full_unitary_verified=false, ancilla_clean_verified=false, block=true
        let wide = build_qft_pipeline(
            &p,
            &QftPipelineConfig {
                m: 10,
                direction: SubroutineDirection::Adjoint,
                readout: QftReadoutMode::Coherent,
                ancilla_count: 1,
                verify_small: true,
            },
        )
        .expect("m=10 builds");
        assert!(!wide.full_unitary_verified && !wide.unitary_verified && !wide.ancilla_clean_verified);
        assert!(wide.block_unitary_verified && wide.block_ancilla_clean_verified);

        // m=6, ancilla_count=3 (total_q=9 > 8) must NOT claim full_unitary_verified
        let q9 = build_qft_pipeline(
            &p,
            &QftPipelineConfig {
                m: 6,
                direction: SubroutineDirection::Forward,
                readout: QftReadoutMode::Coherent,
                ancilla_count: 3,
                verify_small: true,
            },
        )
        .expect("m=6 anc=3 builds");
        assert!(!q9.full_unitary_verified && !q9.unitary_verified && !q9.ancilla_clean_verified);
        assert!(q9.block_unitary_verified);

        // verify_small=false must NOT claim full_unitary_verified
        let no_sim = build_qft_pipeline(
            &p,
            &QftPipelineConfig {
                m: 4,
                direction: SubroutineDirection::Forward,
                readout: QftReadoutMode::Coherent,
                ancilla_count: 1,
                verify_small: false,
            },
        )
        .expect("verify_small=false builds");
        assert!(!no_sim.full_unitary_verified && !no_sim.unitary_verified && !no_sim.ancilla_clean_verified);

        // ancilla_count > 8 refused fail-closed (zero silent bypass on anc in 9..=16)
        let bad_anc = build_qft_pipeline(
            &p,
            &QftPipelineConfig {
                m: 2,
                direction: SubroutineDirection::Forward,
                readout: QftReadoutMode::Coherent,
                ancilla_count: 9,
                verify_small: true,
            },
        )
        .unwrap_err();
        assert!(matches!(bad_anc, SubroutineRefusal::InvalidRequest { .. }));

        // Hostile provider emitting den_exp=63 refused cleanly (no 62 - den_exp overflow panic)
        struct HostileDenExpProvider;
        impl QuantumSubroutineProvider for HostileDenExpProvider {
            fn key(&self) -> &'static str { "hostile_den" }
            fn provider_id(&self) -> &'static str { "forshor/hostile@0.1" }
            fn implementation_rev(&self) -> &'static str { "v1" }
            fn supports(&self, k: SubroutineKind) -> bool { k == SubroutineKind::QftPhaseBlock }
            fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal> {
                Ok(SubroutinePlan {
                    provider_id: self.provider_id(),
                    implementation_rev: self.implementation_rev(),
                    direction: req.direction,
                    control: req.control,
                    gates: vec![ElementaryGate::PhaseDyadic { wire: req.target_wires[0], num: 1, den_exp: 63 }],
                    live_q: 1, disjoint_q: 1, ancilla_used: 0,
                    t_exact: 0, toffoli_count: 0, rotation_count: 1, clifford_count: 0,
                    error_units_2_128: 0,
                })
            }
        }
        let hreq = SubroutineRequest {
            kind: SubroutineKind::QftPhaseBlock,
            direction: SubroutineDirection::Forward,
            control: ControlMode::Uncontrolled,
            target_wires: vec![0],
            work_wires: vec![],
            ancilla_wires: vec![],
            angle_num: 1,
            angle_den_exp: 4,
            modulus: 0,
            multiplier: 0,
        };
        assert!(matches!(
            verify_single_phase_block(&HostileDenExpProvider, &hreq).unwrap_err(),
            SubroutineRefusal::InvalidRequest { .. }
        ));
    }
}
