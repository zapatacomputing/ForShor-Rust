//! Layer-2 Host Baseline Quantum Subroutine Provider (`baseline_phase_arith`).
//!
//! ZERO consumer or sibling-provider dependencies (`forshor-components` only).
//! Pure integer / dyadic arithmetic — zero unsafe code, zero floating-point types.
//! Uses direct pairwise ancilla-free parity decompositions with exact Clifford+T folding,
//! exact +1 global phase, and zero premature mod-2 reduction before halving (`9/4` safe).
#![forbid(unsafe_code)]

use forshor_components::{
    ControlMode, ElementaryGate, QuantumSubroutineProvider, SubroutineDirection, SubroutineKind,
    SubroutinePlan, SubroutineRefusal, SubroutineRequest,
};

#[cfg(feature = "trap-forbidden-paths")]
pub fn trap_unselected_provider(reason: &str) -> ! {
    panic!(
        "FORBIDDEN_PATH_REACHED(forshor-provider-phase-baseline): {}",
        reason
    );
}

#[cfg(not(feature = "trap-forbidden-paths"))]
#[inline]
pub fn trap_unselected_provider(_reason: &str) {}

#[derive(Clone, Copy, Debug)]
pub struct BaselinePhaseArithProvider {
    disabled_trap: bool,
}

impl Default for BaselinePhaseArithProvider {
    fn default() -> Self {
        Self::new()
    }
}

impl BaselinePhaseArithProvider {
    pub const fn new() -> Self {
        Self {
            disabled_trap: false,
        }
    }

    pub const fn disabled_trap() -> Self {
        Self {
            disabled_trap: true,
        }
    }
}

/// Emit single-qubit phase `diag(1, exp(2*pi*i * num / 2^den_exp))` folded into exact Clifford+T
/// whenever the reduced dyadic denominator is `<= 8` (`den_exp <= 3`).
fn emit_single_phase(gates: &mut Vec<ElementaryGate>, wire: u32, num: i128, mut den_exp: u32) {
    if den_exp == 0 {
        return;
    }
    let m = 1i128 << den_exp;
    let mut r = num.rem_euclid(m);
    while den_exp > 0 && (r & 1) == 0 {
        r >>= 1;
        den_exp -= 1;
    }
    if den_exp == 0 || r == 0 {
        return;
    }
    if den_exp <= 3 {
        let oct = (r << (3 - den_exp)) as u8;
        match oct {
            1 => gates.push(ElementaryGate::T(wire)),
            2 => gates.push(ElementaryGate::S(wire)),
            3 => {
                gates.push(ElementaryGate::S(wire));
                gates.push(ElementaryGate::T(wire));
            }
            4 => gates.push(ElementaryGate::Z(wire)),
            5 => {
                gates.push(ElementaryGate::Z(wire));
                gates.push(ElementaryGate::T(wire));
            }
            6 => gates.push(ElementaryGate::Sdg(wire)),
            7 => gates.push(ElementaryGate::Tdg(wire)),
            _ => {}
        }
    } else {
        gates.push(ElementaryGate::PhaseDyadic {
            wire,
            num: r as i64,
            den_exp,
        });
    }
}

/// Emit exact controlled phase `CP(num / 2^den_exp)` on `(ctrl, target)` via forward-order
/// parity decomposition. Halves BEFORE any modular reduction (`9/4` safe!).
fn emit_cphase(gates: &mut Vec<ElementaryGate>, ctrl: u32, target: u32, num: i128, den_exp: u32) {
    if den_exp == 0 || num.rem_euclid(1i128 << den_exp) == 0 {
        return;
    }
    let half_d = den_exp + 1;
    emit_single_phase(gates, ctrl, num, half_d);
    emit_single_phase(gates, target, num, half_d);
    gates.push(ElementaryGate::Cx { ctrl, target });
    emit_single_phase(gates, target, -num, half_d);
    gates.push(ElementaryGate::Cx { ctrl, target });
}

/// Emit exact doubly-controlled phase `CCP(num / 2^den_exp)` on `(ctrl, xw, zw)` with ZERO
/// ancillas and exact +1 global phase via `c*x*z = 1/2 * (c*x + z - (z ^ (c*x)))`.
fn emit_ccphase(
    gates: &mut Vec<ElementaryGate>,
    ctrl: u32,
    xw: u32,
    zw: u32,
    num: i128,
    den_exp: u32,
) {
    if den_exp == 0 || num.rem_euclid(1i128 << den_exp) == 0 {
        return;
    }
    let half_d = den_exp + 1;
    emit_cphase(gates, ctrl, xw, num, half_d);
    emit_single_phase(gates, zw, num, half_d);
    gates.push(ElementaryGate::Ccx {
        ctrl0: ctrl,
        ctrl1: xw,
        target: zw,
    });
    emit_single_phase(gates, zw, -num, half_d);
    gates.push(ElementaryGate::Ccx {
        ctrl0: ctrl,
        ctrl1: xw,
        target: zw,
    });
}

impl QuantumSubroutineProvider for BaselinePhaseArithProvider {
    fn key(&self) -> &'static str {
        "baseline_phase_arith"
    }

    fn provider_id(&self) -> &'static str {
        "forshor/provider-phase-baseline@1.0.0"
    }

    fn implementation_rev(&self) -> &'static str {
        "baseline_direct_v1"
    }

    fn supports(&self, kind: SubroutineKind) -> bool {
        matches!(
            kind,
            SubroutineKind::QftPhaseBlock | SubroutineKind::ControlledModMulStep
        )
    }

    fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal> {
        if self.disabled_trap {
            trap_unselected_provider("disabled_baseline_provider_invoked");
            #[allow(unreachable_code)]
            return Err(SubroutineRefusal::Disabled {
                key: self.key().to_string(),
            });
        }
        let _ = req.validate()?;
        let eff_num: i128 = match req.direction {
            SubroutineDirection::Forward => req.angle_num as i128,
            SubroutineDirection::Adjoint => -(req.angle_num as i128),
        };
        let mut gates = Vec::new();
        match req.kind {
            SubroutineKind::QftPhaseBlock => {
                let t = req.target_wires[0];
                match req.control {
                    ControlMode::Uncontrolled => {
                        emit_single_phase(&mut gates, t, eff_num, req.angle_den_exp);
                    }
                    ControlMode::CoherentControl { ctrl_wire } => {
                        emit_cphase(&mut gates, ctrl_wire, t, eff_num, req.angle_den_exp);
                    }
                }
            }
            SubroutineKind::ControlledModMulStep => {
                for (i, &xw) in req.target_wires.iter().enumerate() {
                    for (j, &zw) in req.work_wires.iter().enumerate() {
                        let shift = (i + j) as u32;
                        if shift >= req.angle_den_exp {
                            continue;
                        }
                        let eff_d = req.angle_den_exp - shift;
                        match req.control {
                            ControlMode::Uncontrolled => {
                                emit_cphase(&mut gates, xw, zw, eff_num, eff_d);
                            }
                            ControlMode::CoherentControl { ctrl_wire } => {
                                emit_ccphase(&mut gates, ctrl_wire, xw, zw, eff_num, eff_d);
                            }
                        }
                    }
                }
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
        plan.toffoli_count = rec.toffoli_count;
        plan.rotation_count = rec.rotation_count;
        plan.clifford_count = rec.clifford_count;
        Ok(plan)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval_dyadic(gates: &[ElementaryGate], mut state: usize) -> (usize, i128) {
        let m = 1i128 << 62;
        let mut ph = 0i128;
        for g in gates {
            match *g {
                ElementaryGate::X(w) => state ^= 1usize << w,
                ElementaryGate::Z(w) => {
                    if (state & (1 << w)) != 0 {
                        ph = (ph + (1i128 << 61)) & (m - 1);
                    }
                }
                ElementaryGate::S(w) => {
                    if (state & (1 << w)) != 0 {
                        ph = (ph + (1i128 << 60)) & (m - 1);
                    }
                }
                ElementaryGate::Sdg(w) => {
                    if (state & (1 << w)) != 0 {
                        ph = (ph + (3i128 << 60)) & (m - 1);
                    }
                }
                ElementaryGate::T(w) => {
                    if (state & (1 << w)) != 0 {
                        ph = (ph + (1i128 << 59)) & (m - 1);
                    }
                }
                ElementaryGate::Tdg(w) => {
                    if (state & (1 << w)) != 0 {
                        ph = (ph + (7i128 << 59)) & (m - 1);
                    }
                }
                ElementaryGate::PhaseDyadic { wire, num, den_exp } => {
                    if (state & (1 << wire)) != 0 && den_exp > 0 {
                        let r = (num as i128).rem_euclid(1i128 << den_exp) << (62 - den_exp);
                        ph = (ph + r) & (m - 1);
                    }
                }
                ElementaryGate::Cx { ctrl, target } => {
                    if (state & (1 << ctrl)) != 0 {
                        state ^= 1usize << target;
                    }
                }
                ElementaryGate::Ccx { ctrl0, ctrl1, target } => {
                    if (state & (1 << ctrl0)) != 0 && (state & (1 << ctrl1)) != 0 {
                        state ^= 1usize << target;
                    }
                }
                _ => panic!("unexpected gate {:?}", g),
            }
        }
        (state, ph)
    }

    #[test]
    fn qft_phase_block_exact_folding_and_9_over_4_no_premature_mod2() {
        let p = BaselinePhaseArithProvider::new();
        let req_t = SubroutineRequest {
            kind: SubroutineKind::QftPhaseBlock,
            direction: SubroutineDirection::Forward,
            control: ControlMode::Uncontrolled,
            target_wires: vec![0],
            work_wires: vec![],
            ancilla_wires: vec![],
            angle_num: 1,
            angle_den_exp: 3,
            modulus: 0,
            multiplier: 0,
        };
        let plan_t = p.synthesize(&req_t).unwrap();
        assert_eq!(plan_t.gates, vec![ElementaryGate::T(0)]);
        assert_eq!(plan_t.t_exact, 1);
        assert_eq!(plan_t.rotation_count, 0);
        plan_t.verify_counts(&req_t).unwrap();

        // 9/8 turns (i.e. 9/4 * pi!) under CoherentControl: half-angle MUST be 9/16 turns, NOT 1/16!
        let req_9_4 = SubroutineRequest {
            kind: SubroutineKind::QftPhaseBlock,
            direction: SubroutineDirection::Forward,
            control: ControlMode::CoherentControl { ctrl_wire: 1 },
            target_wires: vec![0],
            work_wires: vec![],
            ancilla_wires: vec![],
            angle_num: 9,
            angle_den_exp: 3,
            modulus: 0,
            multiplier: 0,
        };
        let plan_9_4 = p.synthesize(&req_9_4).unwrap();
        plan_9_4.verify_counts(&req_9_4).unwrap();
        assert!(plan_9_4.gates.iter().any(|g| matches!(
            g,
            ElementaryGate::PhaseDyadic { num: 9, den_exp: 4, .. }
        )));
        for s in 0..4usize {
            let (out, ph) = eval_dyadic(&plan_9_4.gates, s);
            assert_eq!(out, s);
            let exp = if s == 3 { 1i128 << 59 } else { 0 };
            assert_eq!(ph, exp);
        }
    }

    #[test]
    fn controlled_modmul_exact_phases_forward_and_adjoint() {
        let p = BaselinePhaseArithProvider::new();
        for dir in [SubroutineDirection::Forward, SubroutineDirection::Adjoint] {
            for ctrl in [ControlMode::Uncontrolled, ControlMode::CoherentControl { ctrl_wire: 4 }] {
                let req = SubroutineRequest {
                    kind: SubroutineKind::ControlledModMulStep,
                    direction: dir,
                    control: ctrl,
                    target_wires: vec![0, 1],
                    work_wires: vec![2, 3],
                    ancilla_wires: vec![5],
                    angle_num: 9,
                    angle_den_exp: 5,
                    modulus: 21,
                    multiplier: 2,
                };
                let plan = p.synthesize(&req).unwrap();
                plan.verify_counts(&req).unwrap();
                assert_eq!(plan.ancilla_used, 0);
                let states = if matches!(ctrl, ControlMode::CoherentControl { .. }) { 32 } else { 16 };
                let sign: i128 = if dir == SubroutineDirection::Forward { 1 } else { -1 };
                for s in 0..states {
                    let (out, ph) = eval_dyadic(&plan.gates, s);
                    assert_eq!(out, s);
                    let c = if matches!(ctrl, ControlMode::CoherentControl { .. }) { ((s >> 4) & 1) as i128 } else { 1 };
                    let x = (s & 3) as i128;
                    let z = ((s >> 2) & 3) as i128;
                    let exp = (sign * c * 9 * x * z).rem_euclid(32) << (62 - 5);
                    assert_eq!(ph, exp);
                }
            }
        }
    }

    #[cfg(feature = "trap-forbidden-paths")]
    #[test]
    #[should_panic(expected = "FORBIDDEN_PATH_REACHED(forshor-provider-phase-baseline)")]
    fn disabled_trap_panics_when_feature_enabled() {
        let p = BaselinePhaseArithProvider::disabled_trap();
        let req = SubroutineRequest {
            kind: SubroutineKind::QftPhaseBlock,
            direction: SubroutineDirection::Forward,
            control: ControlMode::Uncontrolled,
            target_wires: vec![0],
            work_wires: vec![],
            ancilla_wires: vec![],
            angle_num: 1,
            angle_den_exp: 3,
            modulus: 0,
            multiplier: 0,
        };
        let _ = p.synthesize(&req);
    }
}
