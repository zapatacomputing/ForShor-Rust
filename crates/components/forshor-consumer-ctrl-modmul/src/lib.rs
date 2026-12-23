//! Layer-2 Unmodified Generic Quantum Consumer #2: Controlled Modular Phase-Product Multiplication.
//!
//! ZERO provider dependencies: consumes ANY `QuantumSubroutineProvider` strictly via
//! `forshor-components`, independently recounts gates/qubits, verifies ancilla restoration
//! (`DirtyAncilla`), exact bilinear phase-product unitary, and coherent-control global phase
//! (`GlobalPhaseViolation`).
#![forbid(unsafe_code)]

mod sim;

use std::collections::BTreeSet;

use forshor_components::{
    sha256_hex, ControlMode, ElementaryGate, QuantumSubroutineProvider, SubroutineBinding,
    SubroutineDirection, SubroutineKind, SubroutinePlan, SubroutineRefusal, SubroutineRequest,
};
use serde_json::{json, Value};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModMulStepReport {
    pub step_label: String,
    pub provider_key: String,
    pub provider_id: String,
    pub implementation_rev: String,
    pub direction: SubroutineDirection,
    pub control: ControlMode,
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
    pub small_witness_verified: bool,
    pub ancilla_clean_verified: bool,
    pub coherent_phase_probe_ok: bool,
    pub binding: SubroutineBinding,
}

impl ModMulStepReport {
    pub fn to_json(&self) -> Value {
        json!({
            "consumer": "forshor-consumer-ctrl-modmul",
            "step": self.step_label,
            "provider_key": self.provider_key,
            "provider_id": self.provider_id,
            "implementation_rev": self.implementation_rev,
            "direction": self.direction,
            "control": self.control,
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
            "small_witness_verified": self.small_witness_verified,
            "ancilla_clean_verified": self.ancilla_clean_verified,
            "coherent_phase_probe_ok": self.coherent_phase_probe_ok,
            "binding": self.binding,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModMulRoundConfig {
    pub n_x: u32,
    pub n_z: u32,
    pub ancilla_count: u32,
    pub angle_num: i64,
    pub angle_den_exp: u32,
    pub modulus: u64,
    pub multiplier: u64,
    pub step5_direction: SubroutineDirection,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModMulRoundReport {
    pub provider_key: String,
    pub provider_id: String,
    pub implementation_rev: String,
    pub step5_orientation: SubroutineDirection,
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
    pub small_witness_verified: bool,
    pub ancilla_clean_verified: bool,
    pub coherent_phase_probe_ok: bool,
    pub round_program_sha256: String,
    pub steps: Vec<ModMulStepReport>,
}

impl ModMulRoundReport {
    pub fn to_json(&self) -> Value {
        json!({
            "consumer": "forshor-consumer-ctrl-modmul",
            "provider_key": self.provider_key,
            "provider_id": self.provider_id,
            "implementation_rev": self.implementation_rev,
            "step5_orientation": self.step5_orientation,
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
            "small_witness_verified": self.small_witness_verified,
            "ancilla_clean_verified": self.ancilla_clean_verified,
            "coherent_phase_probe_ok": self.coherent_phase_probe_ok,
            "round_program_sha256": self.round_program_sha256,
            "steps": self.steps.iter().map(ModMulStepReport::to_json).collect::<Vec<_>>(),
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

pub fn build_modmul_step(
    provider: &dyn QuantumSubroutineProvider,
    step_label: &str,
    req: &SubroutineRequest,
) -> Result<ModMulStepReport, SubroutineRefusal> {
    if req.kind != SubroutineKind::ControlledModMulStep {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: "ctrl-modmul consumer only accepts SubroutineKind::ControlledModMulStep"
                .to_string(),
        });
    }
    if !provider.supports(SubroutineKind::ControlledModMulStep) {
        return Err(SubroutineRefusal::UnsupportedKind {
            key: provider.key().to_string(),
            kind: SubroutineKind::ControlledModMulStep,
        });
    }
    let _ = req.validate()?;
    let plan = provider.synthesize(req)?;
    let (live_q, disjoint_q, ancilla_used, t_exact, toffoli_count, rotation_count, clifford_count) =
        recount_plan_independent(req, &plan)?;

    let total_q = req.target_wires.len()
        + req.work_wires.len()
        + req.ancilla_wires.len()
        + match req.control {
            ControlMode::Uncontrolled => 0,
            ControlMode::CoherentControl { .. } => 1,
        };
    let (full_unitary_verified, small_witness_verified) = if total_q <= 9 {
        sim::verify_modmul_unitary(&plan.gates, req)?;
        if let ControlMode::CoherentControl { ctrl_wire } = req.control {
            let _ = sim::coherent_control_modmul_probe(&plan.gates, req, ctrl_wire)?;
        }
        (true, false)
    } else {
        // Always run a small-width exact unitary + clean-ancilla + coherent-control phase witness
        // on the same provider so wide registers never bypass phase/ancilla verification, while
        // honestly reporting full_unitary_verified=false and ancilla_clean_verified=false!
        let anc_w: Vec<u32> = if req.ancilla_wires.is_empty() {
            vec![]
        } else {
            vec![5]
        };
        let witness_req = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: req.direction,
            control: match req.control {
                ControlMode::Uncontrolled => ControlMode::Uncontrolled,
                ControlMode::CoherentControl { .. } => ControlMode::CoherentControl { ctrl_wire: 4 },
            },
            target_wires: vec![0, 1],
            work_wires: vec![2, 3],
            ancilla_wires: anc_w,
            angle_num: req.angle_num,
            angle_den_exp: req.angle_den_exp.min(8).max(4),
            modulus: req.modulus,
            multiplier: req.multiplier,
        };
        let wplan = provider.synthesize(&witness_req)?;
        let _ = recount_plan_independent(&witness_req, &wplan)?;
        sim::verify_modmul_unitary(&wplan.gates, &witness_req)?;
        if let ControlMode::CoherentControl { ctrl_wire } = witness_req.control {
            let _ = sim::coherent_control_modmul_probe(&wplan.gates, &witness_req, ctrl_wire)?;
        }
        (false, true)
    };

    let binding = SubroutineBinding::from_resolution(provider, req, &plan);
    Ok(ModMulStepReport {
        step_label: step_label.to_string(),
        provider_key: provider.key().to_string(),
        provider_id: provider.provider_id().to_string(),
        implementation_rev: provider.implementation_rev().to_string(),
        direction: plan.direction,
        control: plan.control,
        gates: plan.gates,
        live_q,
        disjoint_q,
        ancilla_used,
        t_exact,
        toffoli_count,
        rotation_count,
        clifford_count,
        error_units_2_128: plan.error_units_2_128,
        unitary_verified: full_unitary_verified,
        full_unitary_verified,
        small_witness_verified,
        ancilla_clean_verified: full_unitary_verified,
        coherent_phase_probe_ok: true,
        binding,
    })
}

pub fn verify_forward_adjoint_inverse(
    provider: &dyn QuantumSubroutineProvider,
    req_fwd: &SubroutineRequest,
) -> Result<(), SubroutineRefusal> {
    let mut rf = req_fwd.clone();
    rf.direction = SubroutineDirection::Forward;
    let mut ra = req_fwd.clone();
    ra.direction = SubroutineDirection::Adjoint;
    let rep_f = build_modmul_step(provider, "fwd", &rf)?;
    let rep_a = build_modmul_step(provider, "adj", &ra)?;
    let mut combined = rep_f.gates;
    combined.extend(rep_a.gates);
    let mut id_req = rf;
    id_req.angle_num = 0;
    sim::verify_modmul_unitary(&combined, &id_req)?;
    Ok(())
}

pub fn build_order_finding_round(
    provider: &dyn QuantumSubroutineProvider,
    cfg: &ModMulRoundConfig,
) -> Result<ModMulRoundReport, SubroutineRefusal> {
    if cfg.step5_direction != SubroutineDirection::Adjoint {
        return Err(SubroutineRefusal::DirectionMismatch {
            expected: SubroutineDirection::Adjoint,
            observed: cfg.step5_direction,
        });
    }
    if cfg.n_x == 0 || cfg.n_x > 64 || cfg.n_z == 0 || cfg.n_z > 64 {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!("invalid register widths ({}, {})", cfg.n_x, cfg.n_z),
        });
    }
    if cfg.ancilla_count > 16 {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!("ancilla_count {} exceeds 16", cfg.ancilla_count),
        });
    }
    let data_wires: Vec<u32> = (0..cfg.n_x).collect();
    let work_wires: Vec<u32> = (cfg.n_x..(cfg.n_x + cfg.n_z)).collect();
    let ctrl_wire: u32 = cfg.n_x + cfg.n_z;
    let anc_wires: Vec<u32> = ((ctrl_wire + 1)..(ctrl_wire + 1 + cfg.ancilla_count)).collect();

    let step_specs: [(&str, SubroutineDirection, ControlMode, Vec<u32>, Vec<u32>); 5] = [
        (
            "step1",
            SubroutineDirection::Forward,
            ControlMode::CoherentControl { ctrl_wire },
            data_wires.clone(),
            work_wires.clone(),
        ),
        (
            "step2",
            SubroutineDirection::Forward,
            ControlMode::Uncontrolled,
            work_wires.clone(),
            data_wires.clone(),
        ),
        (
            "step4_forward",
            SubroutineDirection::Forward,
            ControlMode::Uncontrolled,
            work_wires.clone(),
            data_wires.clone(),
        ),
        (
            "step4_adjoint",
            SubroutineDirection::Adjoint,
            ControlMode::Uncontrolled,
            work_wires.clone(),
            data_wires.clone(),
        ),
        (
            "step5",
            cfg.step5_direction,
            ControlMode::CoherentControl { ctrl_wire },
            data_wires.clone(),
            work_wires.clone(),
        ),
    ];

    let mut steps = Vec::with_capacity(5);
    let (mut max_live_q, mut max_disjoint_q, mut max_anc) = (0u64, 0u64, 0u64);
    let (mut t_exact, mut toffoli, mut rots, mut cliff) = (0u64, 0u64, 0u64, 0u64);
    let mut step_hashes = Vec::with_capacity(5);

    for (label, dir, ctrl, tw, ww) in step_specs {
        let req = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: dir,
            control: ctrl,
            target_wires: tw,
            work_wires: ww,
            ancilla_wires: anc_wires.clone(),
            angle_num: cfg.angle_num,
            angle_den_exp: cfg.angle_den_exp,
            modulus: cfg.modulus,
            multiplier: cfg.multiplier,
        };
        let rep = build_modmul_step(provider, label, &req)?;
        max_live_q = max_live_q.max(rep.live_q);
        max_disjoint_q = max_disjoint_q.max(rep.disjoint_q);
        max_anc = max_anc.max(rep.ancilla_used);
        t_exact += rep.t_exact;
        toffoli += rep.toffoli_count;
        rots += rep.rotation_count;
        cliff += rep.clifford_count;
        step_hashes.push(rep.binding.resolved_program_sha256.clone());
        steps.push(rep);
    }

    let round_pre = json!({
        "provider_key": provider.key(),
        "provider_id": provider.provider_id(),
        "implementation_rev": provider.implementation_rev(),
        "step5_orientation": cfg.step5_direction,
        "step_hashes": step_hashes,
    });
    let round_program_sha256 = sha256_hex(&serde_json::to_vec(&round_pre).expect("json"));

    let full_unitary_verified = steps.iter().all(|s| s.full_unitary_verified);
    let small_witness_verified = steps.iter().any(|s| s.small_witness_verified);
    let ancilla_clean_verified = steps.iter().all(|s| s.ancilla_clean_verified);
    let coherent_phase_probe_ok = steps.iter().all(|s| s.coherent_phase_probe_ok);

    Ok(ModMulRoundReport {
        provider_key: provider.key().to_string(),
        provider_id: provider.provider_id().to_string(),
        implementation_rev: provider.implementation_rev().to_string(),
        step5_orientation: cfg.step5_direction,
        live_q: max_live_q,
        disjoint_q: max_disjoint_q,
        ancilla_used: max_anc,
        t_exact,
        toffoli_count: toffoli,
        rotation_count: rots,
        clifford_count: cliff,
        error_units_2_128: 0,
        unitary_verified: full_unitary_verified,
        full_unitary_verified,
        small_witness_verified,
        ancilla_clean_verified,
        coherent_phase_probe_ok,
        round_program_sha256,
        steps,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    struct MockModMulProvider {
        inject_global_minus_i: bool,
        inject_controlled_minus_i: bool,
        inject_dirty_ancilla: bool,
        lie_toffoli: bool,
    }

    impl Default for MockModMulProvider {
        fn default() -> Self {
            Self {
                inject_global_minus_i: false,
                inject_controlled_minus_i: false,
                inject_dirty_ancilla: false,
                lie_toffoli: false,
            }
        }
    }

    impl QuantumSubroutineProvider for MockModMulProvider {
        fn key(&self) -> &'static str {
            "mock_modmul"
        }
        fn provider_id(&self) -> &'static str {
            "forshor/mock-modmul@0.1.0"
        }
        fn implementation_rev(&self) -> &'static str {
            "mock_mm_v1"
        }
        fn supports(&self, kind: SubroutineKind) -> bool {
            kind == SubroutineKind::ControlledModMulStep
        }
        fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal> {
            let _ = req.validate()?;
            let eff: i128 = match req.direction {
                SubroutineDirection::Forward => req.angle_num as i128,
                SubroutineDirection::Adjoint => -(req.angle_num as i128),
            };
            let mut gates = Vec::new();
            match req.control {
                ControlMode::Uncontrolled => {
                    for (i, &xw) in req.target_wires.iter().enumerate() {
                        for (j, &zw) in req.work_wires.iter().enumerate() {
                            let shift = (i + j) as u32;
                            if shift >= req.angle_den_exp {
                                continue;
                            }
                            let ed = req.angle_den_exp - shift;
                            let r = eff.rem_euclid(1i128 << ed) as i64;
                            if r != 0 {
                                gates.push(ElementaryGate::CPhaseDyadic {
                                    ctrl: xw,
                                    target: zw,
                                    num: r,
                                    den_exp: ed,
                                });
                            }
                        }
                    }
                }
                ControlMode::CoherentControl { ctrl_wire } => {
                    if let Some(&anc) = req.ancilla_wires.first() {
                        for (i, &xw) in req.target_wires.iter().enumerate() {
                            gates.push(ElementaryGate::Ccx {
                                ctrl0: ctrl_wire,
                                ctrl1: xw,
                                target: anc,
                            });
                            for (j, &zw) in req.work_wires.iter().enumerate() {
                                let shift = (i + j) as u32;
                                if shift >= req.angle_den_exp {
                                    continue;
                                }
                                let ed = req.angle_den_exp - shift;
                                let r = eff.rem_euclid(1i128 << ed) as i64;
                                if r != 0 {
                                    gates.push(ElementaryGate::CPhaseDyadic {
                                        ctrl: anc,
                                        target: zw,
                                        num: r,
                                        den_exp: ed,
                                    });
                                }
                            }
                            if !self.inject_dirty_ancilla {
                                gates.push(ElementaryGate::Ccx {
                                    ctrl0: ctrl_wire,
                                    ctrl1: xw,
                                    target: anc,
                                });
                            }
                        }
                    } else {
                        for (i, &xw) in req.target_wires.iter().enumerate() {
                            for (j, &zw) in req.work_wires.iter().enumerate() {
                                let shift = (i + j) as u32;
                                if shift >= req.angle_den_exp {
                                    continue;
                                }
                                let ed = req.angle_den_exp - shift;
                                let m = 1i128 << (ed + 1);
                                let h = eff.rem_euclid(m) as i64;
                                let mh = (-eff).rem_euclid(m) as i64;
                                gates.push(ElementaryGate::CPhaseDyadic {
                                    ctrl: ctrl_wire,
                                    target: xw,
                                    num: h,
                                    den_exp: ed + 1,
                                });
                                gates.push(ElementaryGate::PhaseDyadic {
                                    wire: zw,
                                    num: h,
                                    den_exp: ed + 1,
                                });
                                gates.push(ElementaryGate::Ccx { ctrl0: ctrl_wire, ctrl1: xw, target: zw });
                                gates.push(ElementaryGate::PhaseDyadic {
                                    wire: zw,
                                    num: mh,
                                    den_exp: ed + 1,
                                });
                                gates.push(ElementaryGate::Ccx { ctrl0: ctrl_wire, ctrl1: xw, target: zw });
                            }
                        }
                    }
                }
            }
            let t0 = req.target_wires[0];
            if self.inject_global_minus_i {
                gates.extend([
                    ElementaryGate::X(t0),
                    ElementaryGate::Z(t0),
                    ElementaryGate::X(t0),
                    ElementaryGate::Z(t0),
                ]);
            }
            if self.inject_controlled_minus_i {
                if let ControlMode::CoherentControl { ctrl_wire } = req.control {
                    gates.extend([
                        ElementaryGate::Cx { ctrl: ctrl_wire, target: t0 },
                        ElementaryGate::Cz { ctrl: ctrl_wire, target: t0 },
                        ElementaryGate::Cx { ctrl: ctrl_wire, target: t0 },
                        ElementaryGate::Cz { ctrl: ctrl_wire, target: t0 },
                    ]);
                }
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
            plan.toffoli_count = if self.lie_toffoli { rec.toffoli_count + 1 } else { rec.toffoli_count };
            plan.rotation_count = rec.rotation_count;
            plan.clifford_count = rec.clifford_count;
            Ok(plan)
        }
    }

    #[test]
    fn round_and_forward_adjoint_inverse_verify_clean() {
        let p = MockModMulProvider::default();
        for anc in [0u32, 1u32] {
            let rep = build_order_finding_round(
                &p,
                &ModMulRoundConfig {
                    n_x: 2,
                    n_z: 2,
                    ancilla_count: anc,
                    angle_num: 9,
                    angle_den_exp: 5,
                    modulus: 21,
                    multiplier: 2,
                    step5_direction: SubroutineDirection::Adjoint,
                },
            )
            .expect("round ok");
            assert!(rep.unitary_verified && rep.ancilla_clean_verified && rep.coherent_phase_probe_ok);
            assert_eq!(rep.steps.len(), 5);
        }
        let req = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: SubroutineDirection::Forward,
            control: ControlMode::CoherentControl { ctrl_wire: 4 },
            target_wires: vec![0, 1],
            work_wires: vec![2, 3],
            ancilla_wires: vec![5],
            angle_num: 9,
            angle_den_exp: 5,
            modulus: 21,
            multiplier: 2,
        };
        verify_forward_adjoint_inverse(&p, &req).expect("fwd*adj == +I");
    }

    #[test]
    fn catches_minus_i_dirty_ancilla_step5_and_count_mismatch() {
        let req = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: SubroutineDirection::Forward,
            control: ControlMode::CoherentControl { ctrl_wire: 4 },
            target_wires: vec![0, 1],
            work_wires: vec![2, 3],
            ancilla_wires: vec![5],
            angle_num: 1,
            angle_den_exp: 4,
            modulus: 21,
            multiplier: 2,
        };
        let p_g = MockModMulProvider { inject_global_minus_i: true, ..Default::default() };
        assert!(matches!(
            build_modmul_step(&p_g, "s1", &req).unwrap_err(),
            SubroutineRefusal::GlobalPhaseViolation { .. }
        ));
        let p_c = MockModMulProvider { inject_controlled_minus_i: true, ..Default::default() };
        assert!(matches!(
            build_modmul_step(&p_c, "s1", &req).unwrap_err(),
            SubroutineRefusal::GlobalPhaseViolation { .. }
        ));
        let p_d = MockModMulProvider { inject_dirty_ancilla: true, ..Default::default() };
        assert_eq!(
            build_modmul_step(&p_d, "s1", &req).unwrap_err(),
            SubroutineRefusal::DirtyAncilla { wire: 5 }
        );
        let p_l = MockModMulProvider { lie_toffoli: true, ..Default::default() };
        assert!(matches!(
            build_modmul_step(&p_l, "s1", &req).unwrap_err(),
            SubroutineRefusal::CountMismatch { field: "toffoli_count", .. }
        ));
        let p_ok = MockModMulProvider::default();
        assert!(matches!(
            build_order_finding_round(
                &p_ok,
                &ModMulRoundConfig {
                    n_x: 2,
                    n_z: 2,
                    ancilla_count: 1,
                    angle_num: 1,
                    angle_den_exp: 4,
                    modulus: 21,
                    multiplier: 2,
                    step5_direction: SubroutineDirection::Forward,
                }
            )
            .unwrap_err(),
            SubroutineRefusal::DirectionMismatch { .. }
        ));
    }

    #[test]
    fn honest_split_flags_wide_refusal_and_den_exp_guard_prov02() {
        let p = MockModMulProvider::default();
        // Wide circuit n_x=5, n_z=5, ctrl=1, anc=1 => total_q=12 > 9
        let wide_round = build_order_finding_round(
            &p,
            &ModMulRoundConfig {
                n_x: 5,
                n_z: 5,
                ancilla_count: 1,
                angle_num: 1,
                angle_den_exp: 10,
                modulus: 21,
                multiplier: 2,
                step5_direction: SubroutineDirection::Adjoint,
            },
        )
        .expect("wide round builds with witness");
        assert!(!wide_round.full_unitary_verified);
        assert!(!wide_round.unitary_verified);
        assert!(!wide_round.ancilla_clean_verified);
        assert!(wide_round.small_witness_verified);
        assert!(wide_round.coherent_phase_probe_ok);

        // verify_forward_adjoint_inverse MUST refuse when total_q > 9 (never silent Ok!)
        let wide_req = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: SubroutineDirection::Forward,
            control: ControlMode::CoherentControl { ctrl_wire: 10 },
            target_wires: vec![0, 1, 2, 3, 4],
            work_wires: vec![5, 6, 7, 8, 9],
            ancilla_wires: vec![11],
            angle_num: 1,
            angle_den_exp: 6,
            modulus: 21,
            multiplier: 2,
        };
        assert!(matches!(
            verify_forward_adjoint_inverse(&p, &wide_req).unwrap_err(),
            SubroutineRefusal::InvalidRequest { .. }
        ));

        // Hostile provider emitting den_exp=63 refused cleanly (no 62 - den_exp overflow panic)
        struct HostileDenExpModMul;
        impl QuantumSubroutineProvider for HostileDenExpModMul {
            fn key(&self) -> &'static str { "hostile_mm" }
            fn provider_id(&self) -> &'static str { "forshor/hostile-mm@0.1" }
            fn implementation_rev(&self) -> &'static str { "v1" }
            fn supports(&self, k: SubroutineKind) -> bool { k == SubroutineKind::ControlledModMulStep }
            fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal> {
                Ok(SubroutinePlan {
                    provider_id: self.provider_id(),
                    implementation_rev: self.implementation_rev(),
                    direction: req.direction,
                    control: req.control,
                    gates: vec![ElementaryGate::CPhaseDyadic {
                        ctrl: req.target_wires[0],
                        target: req.work_wires[0],
                        num: 1,
                        den_exp: 63,
                    }],
                    live_q: 2, disjoint_q: 2, ancilla_used: 0,
                    t_exact: 0, toffoli_count: 0, rotation_count: 1, clifford_count: 0,
                    error_units_2_128: 0,
                })
            }
        }
        let hreq = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: SubroutineDirection::Forward,
            control: ControlMode::Uncontrolled,
            target_wires: vec![0],
            work_wires: vec![1],
            ancilla_wires: vec![],
            angle_num: 1,
            angle_den_exp: 4,
            modulus: 21,
            multiplier: 2,
        };
        assert!(matches!(
            build_modmul_step(&HostileDenExpModMul, "hostile", &hreq).unwrap_err(),
            SubroutineRefusal::InvalidRequest { .. }
        ));
    }
}
