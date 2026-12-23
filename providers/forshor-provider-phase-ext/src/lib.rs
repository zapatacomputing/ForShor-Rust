//! Independent Layer-2 Quantum Subroutine Provider (`ext_phase_arith`).
//! Pure integer / dyadic arithmetic — zero unsafe code, zero floating-point types.
#![forbid(unsafe_code)]

use forshor_components::{
    ControlMode, ElementaryGate, QuantumSubroutineProvider, SubroutineDirection, SubroutineKind,
    SubroutinePlan, SubroutineRefusal, SubroutineRequest,
};

pub const PROVIDER_KEY: &str = "ext_phase_arith";
pub const PROVIDER_ID: &str = "forshor/provider-phase-ext@1.0.0";
pub const IMPLEMENTATION_REV: &str = "ext_factored_v1";

/// Panic-trap helper active ONLY when compiled with `--features trap-forbidden-paths`.
#[cfg(feature = "trap-forbidden-paths")]
pub fn trap_unselected_provider(reason: &str) -> ! {
    panic!(
        "FORBIDDEN_PATH_REACHED(forshor-provider-phase-ext): {}",
        reason
    );
}

#[cfg(not(feature = "trap-forbidden-paths"))]
#[inline]
pub fn trap_unselected_provider(_reason: &str) {}

/// Independent ancilla-factored dyadic phase arithmetic provider.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExtPhaseArithProvider {
    disabled_trap: bool,
}

/// Value-namespace constant allowing unit-struct-style construction (`ExtPhaseArithProvider`)
/// alongside `ExtPhaseArithProvider::new()`, `Default`, and `ExtPhaseArithProvider::disabled_trap()`.
#[allow(non_upper_case_globals)]
pub const ExtPhaseArithProvider: ExtPhaseArithProvider = ExtPhaseArithProvider {
    disabled_trap: false,
};

impl ExtPhaseArithProvider {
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

impl QuantumSubroutineProvider for ExtPhaseArithProvider {
    fn key(&self) -> &'static str {
        PROVIDER_KEY
    }

    fn provider_id(&self) -> &'static str {
        PROVIDER_ID
    }

    fn implementation_rev(&self) -> &'static str {
        IMPLEMENTATION_REV
    }

    fn supports(&self, kind: SubroutineKind) -> bool {
        matches!(
            kind,
            SubroutineKind::QftPhaseBlock | SubroutineKind::ControlledModMulStep
        )
    }

    fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal> {
        if self.disabled_trap {
            trap_unselected_provider("ExtPhaseArithProvider::disabled_trap reached in synthesize");
            #[allow(unreachable_code)]
            return Err(SubroutineRefusal::Disabled {
                key: self.key().to_string(),
            });
        }

        let _ = req.validate()?;
        let signed_num = effective_numerator(req)?;

        let mut gates = Vec::new();
        match req.kind {
            SubroutineKind::QftPhaseBlock => {
                synthesize_qft_phase_block(&mut gates, req, signed_num);
            }
            SubroutineKind::ControlledModMulStep => {
                synthesize_controlled_mod_mul_step(&mut gates, req, signed_num);
            }
        }

        build_plan(self, req, gates)
    }
}

fn effective_numerator(req: &SubroutineRequest) -> Result<i128, SubroutineRefusal> {
    let eff_i64 = match req.direction {
        SubroutineDirection::Forward => req.angle_num,
        SubroutineDirection::Adjoint => {
            req.angle_num
                .checked_neg()
                .ok_or_else(|| SubroutineRefusal::InvalidRequest {
                    reason: "angle_num overflow on Adjoint negation".to_string(),
                })?
        }
    };
    Ok(eff_i64 as i128)
}

#[inline]
fn is_integer_turn(num: i128, den_exp: u32) -> bool {
    if den_exp == 0 {
        return true;
    }
    let modulus = 1i128 << den_exp;
    num.rem_euclid(modulus) == 0
}

/// Reduces `num / 2^den_exp` modulo 1 into lowest dyadic terms `(r, d)` with `0 <= r < 2^d`.
/// Must ONLY be called AFTER any halving or quartering (`den_exp <= 62`).
fn reduce_dyadic(num: i128, den_exp: u32) -> (i64, u32) {
    if den_exp == 0 {
        return (0, 0);
    }
    debug_assert!(den_exp <= 62);
    let modulus = 1i128 << den_exp;
    let mut r = num.rem_euclid(modulus) as u64;
    if r == 0 {
        return (0, 0);
    }
    let tz = r.trailing_zeros().min(den_exp);
    r >>= tz;
    let d = den_exp - tz;
    (r as i64, d)
}

fn emit_single_phase(gates: &mut Vec<ElementaryGate>, wire: u32, num: i128, den_exp: u32) {
    let (r, d) = reduce_dyadic(num, den_exp);
    match d {
        0 => {}
        1 => gates.push(ElementaryGate::Z(wire)),
        2 => match r {
            1 => gates.push(ElementaryGate::S(wire)),
            3 => gates.push(ElementaryGate::Sdg(wire)),
            _ => unreachable!("reduced d=2 numerator must be 1 or 3"),
        },
        3 => match r {
            1 => gates.push(ElementaryGate::T(wire)),
            3 => {
                gates.push(ElementaryGate::S(wire));
                gates.push(ElementaryGate::T(wire));
            }
            5 => {
                gates.push(ElementaryGate::Z(wire));
                gates.push(ElementaryGate::T(wire));
            }
            7 => gates.push(ElementaryGate::Tdg(wire)),
            _ => unreachable!("reduced d=3 numerator must be odd in 1..8"),
        },
        _ => gates.push(ElementaryGate::PhaseDyadic {
            wire,
            num: r,
            den_exp: d,
        }),
    }
}

/// Reversed-order exact parity decomposition of `CP(num / 2^den_exp)` with global phase `+1`.
/// Forms half-angle `(num, den_exp + 1)` BEFORE any modular reduction.
fn emit_cp_parity(
    gates: &mut Vec<ElementaryGate>,
    ctrl: u32,
    target: u32,
    num: i128,
    den_exp: u32,
) {
    if is_integer_turn(num, den_exp) {
        return;
    }
    let half_den_exp = den_exp + 1;
    gates.push(ElementaryGate::Cx { ctrl, target });
    emit_single_phase(gates, target, -num, half_den_exp);
    gates.push(ElementaryGate::Cx { ctrl, target });
    emit_single_phase(gates, target, num, half_den_exp);
    emit_single_phase(gates, ctrl, num, half_den_exp);
}

/// Ancilla-free exact 3-qubit parity decomposition of `CCP(num / 2^den_exp)` on `(ctrl, x, z)`
/// using 2 `Ccx` gates, exact `+1` global phase, and no premature modular reduction.
fn emit_ccp_ancilla_free(
    gates: &mut Vec<ElementaryGate>,
    ctrl: u32,
    x_wire: u32,
    z_wire: u32,
    num: i128,
    den_exp: u32,
) {
    if is_integer_turn(num, den_exp) {
        return;
    }
    let half_den_exp = den_exp + 1;
    gates.push(ElementaryGate::Ccx {
        ctrl0: ctrl,
        ctrl1: x_wire,
        target: z_wire,
    });
    emit_single_phase(gates, z_wire, -num, half_den_exp);
    gates.push(ElementaryGate::Ccx {
        ctrl0: ctrl,
        ctrl1: x_wire,
        target: z_wire,
    });
    emit_single_phase(gates, z_wire, num, half_den_exp);
    emit_cp_parity(gates, ctrl, x_wire, num, half_den_exp);
}

fn synthesize_qft_phase_block(
    gates: &mut Vec<ElementaryGate>,
    req: &SubroutineRequest,
    signed_num: i128,
) {
    let target = req.target_wires[0];
    match req.control {
        ControlMode::Uncontrolled => {
            emit_single_phase(gates, target, signed_num, req.angle_den_exp);
        }
        ControlMode::CoherentControl { ctrl_wire } => {
            emit_cp_parity(gates, ctrl_wire, target, signed_num, req.angle_den_exp);
        }
    }
}

/// Computes the exact reduced denominator exponent `d - (i + j)` for term `eff_num * 2^(i+j) / 2^d`,
/// returning `None` iff the term is an exact integer number of full turns (unitary == +I).
#[inline]
fn active_term_den_exp(signed_num: i128, angle_den_exp: u32, i: usize, j: usize) -> Option<u32> {
    let shift = i.saturating_add(j);
    if shift >= angle_den_exp as usize {
        return None;
    }
    let den_exp = angle_den_exp - (shift as u32);
    if is_integer_turn(signed_num, den_exp) {
        None
    } else {
        Some(den_exp)
    }
}

fn synthesize_controlled_mod_mul_step(
    gates: &mut Vec<ElementaryGate>,
    req: &SubroutineRequest,
    signed_num: i128,
) {
    let nx = req.target_wires.len();
    let nz = req.work_wires.len();

    match req.control {
        ControlMode::Uncontrolled => {
            for i in (0..nx).rev() {
                let x_wire = req.target_wires[i];
                for j in (0..nz).rev() {
                    if let Some(term_den) = active_term_den_exp(signed_num, req.angle_den_exp, i, j)
                    {
                        emit_cp_parity(gates, x_wire, req.work_wires[j], signed_num, term_den);
                    }
                }
            }
        }
        ControlMode::CoherentControl { ctrl_wire } if !req.ancilla_wires.is_empty() => {
            let anc = req.ancilla_wires[0];
            for i in (0..nx).rev() {
                let has_active_j = (0..nz)
                    .any(|j| active_term_den_exp(signed_num, req.angle_den_exp, i, j).is_some());
                if !has_active_j {
                    continue;
                }
                let x_wire = req.target_wires[i];
                gates.push(ElementaryGate::Ccx {
                    ctrl0: ctrl_wire,
                    ctrl1: x_wire,
                    target: anc,
                });
                for j in (0..nz).rev() {
                    if let Some(term_den) = active_term_den_exp(signed_num, req.angle_den_exp, i, j)
                    {
                        emit_cp_parity(gates, anc, req.work_wires[j], signed_num, term_den);
                    }
                }
                gates.push(ElementaryGate::Ccx {
                    ctrl0: ctrl_wire,
                    ctrl1: x_wire,
                    target: anc,
                });
            }
        }
        ControlMode::CoherentControl { ctrl_wire } => {
            for i in (0..nx).rev() {
                let x_wire = req.target_wires[i];
                for j in (0..nz).rev() {
                    if let Some(term_den) = active_term_den_exp(signed_num, req.angle_den_exp, i, j)
                    {
                        emit_ccp_ancilla_free(
                            gates,
                            ctrl_wire,
                            x_wire,
                            req.work_wires[j],
                            signed_num,
                            term_den,
                        );
                    }
                }
            }
        }
    }
}

fn build_plan(
    provider: &ExtPhaseArithProvider,
    req: &SubroutineRequest,
    gates: Vec<ElementaryGate>,
) -> Result<SubroutinePlan, SubroutineRefusal> {
    let mut plan = SubroutinePlan {
        provider_id: provider.provider_id(),
        implementation_rev: provider.implementation_rev(),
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
    let counts = plan.recount(req)?;
    plan.live_q = counts.live_q;
    plan.disjoint_q = counts.disjoint_q;
    plan.ancilla_used = counts.ancilla_used;
    plan.t_exact = counts.t_exact;
    plan.toffoli_count = counts.toffoli_count;
    plan.rotation_count = counts.rotation_count;
    plan.clifford_count = counts.clifford_count;
    let _ = plan.verify_counts(req)?;
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_components::QuantumSubroutineRegistry;

    const PHASE_BITS: u32 = 62;
    const PHASE_MOD: i128 = 1i128 << PHASE_BITS;

    fn add_turn(acc: &mut i128, num: i128, den_exp: u32) {
        assert!(den_exp <= PHASE_BITS, "den_exp {} > 62", den_exp);
        if den_exp == 0 {
            return;
        }
        let r = num.rem_euclid(1i128 << den_exp);
        let scaled = r << (PHASE_BITS - den_exp);
        *acc = (*acc + scaled).rem_euclid(PHASE_MOD);
    }

    /// Exact pure-integer computational-basis simulator (zero floats, precision 2^-62 turns).
    fn simulate_monomial(gates: &[ElementaryGate], mut bits: u64) -> (u64, i128) {
        let mut phase: i128 = 0;
        for &g in gates {
            match g {
                ElementaryGate::X(w) => bits ^= 1u64 << w,
                ElementaryGate::Z(w) => {
                    if (bits >> w) & 1 == 1 {
                        add_turn(&mut phase, 1, 1);
                    }
                }
                ElementaryGate::S(w) => {
                    if (bits >> w) & 1 == 1 {
                        add_turn(&mut phase, 1, 2);
                    }
                }
                ElementaryGate::Sdg(w) => {
                    if (bits >> w) & 1 == 1 {
                        add_turn(&mut phase, 3, 2);
                    }
                }
                ElementaryGate::T(w) => {
                    if (bits >> w) & 1 == 1 {
                        add_turn(&mut phase, 1, 3);
                    }
                }
                ElementaryGate::Tdg(w) => {
                    if (bits >> w) & 1 == 1 {
                        add_turn(&mut phase, 7, 3);
                    }
                }
                ElementaryGate::PhaseDyadic { wire, num, den_exp } => {
                    if (bits >> wire) & 1 == 1 {
                        add_turn(&mut phase, num as i128, den_exp);
                    }
                }
                ElementaryGate::Cx { ctrl, target } => {
                    if (bits >> ctrl) & 1 == 1 {
                        bits ^= 1u64 << target;
                    }
                }
                ElementaryGate::Cz { ctrl, target } => {
                    if ((bits >> ctrl) & 1 == 1) && ((bits >> target) & 1 == 1) {
                        add_turn(&mut phase, 1, 1);
                    }
                }
                ElementaryGate::CPhaseDyadic {
                    ctrl,
                    target,
                    num,
                    den_exp,
                } => {
                    if ((bits >> ctrl) & 1 == 1) && ((bits >> target) & 1 == 1) {
                        add_turn(&mut phase, num as i128, den_exp);
                    }
                }
                ElementaryGate::Ccx {
                    ctrl0,
                    ctrl1,
                    target,
                } => {
                    if ((bits >> ctrl0) & 1 == 1) && ((bits >> ctrl1) & 1 == 1) {
                        bits ^= 1u64 << target;
                    }
                }
                ElementaryGate::Swap { a, b } => {
                    let ba = (bits >> a) & 1;
                    let bb = (bits >> b) & 1;
                    if ba != bb {
                        bits ^= (1u64 << a) | (1u64 << b);
                    }
                }
                ElementaryGate::H(_) => panic!("unexpected non-monomial gate H in phase circuit"),
            }
        }
        (bits, phase)
    }

    fn qft_req(
        dir: SubroutineDirection,
        ctrl: ControlMode,
        num: i64,
        den_exp: u32,
    ) -> SubroutineRequest {
        SubroutineRequest {
            kind: SubroutineKind::QftPhaseBlock,
            direction: dir,
            control: ctrl,
            target_wires: vec![2],
            work_wires: vec![],
            ancilla_wires: vec![],
            angle_num: num,
            angle_den_exp: den_exp,
            modulus: 0,
            multiplier: 0,
        }
    }

    #[test]
    fn identity_constructors_registry_and_determinism() {
        let p_val: ExtPhaseArithProvider = ExtPhaseArithProvider;
        let p_new: ExtPhaseArithProvider = ExtPhaseArithProvider::new();
        let p_def: ExtPhaseArithProvider = ExtPhaseArithProvider::default();
        assert_eq!(p_val, p_new);
        assert_eq!(p_new, p_def);
        assert_eq!(p_new.key(), "ext_phase_arith");
        assert_eq!(p_new.provider_id(), "forshor/provider-phase-ext@1.0.0");
        assert_eq!(p_new.implementation_rev(), IMPLEMENTATION_REV);
        assert!(p_new.implementation_rev().starts_with("ext_factored_"));
        assert!(p_new.supports(SubroutineKind::QftPhaseBlock));
        assert!(p_new.supports(SubroutineKind::ControlledModMulStep));

        let mut reg = QuantumSubroutineRegistry::new();
        reg.register(Box::new(ExtPhaseArithProvider));
        let req = qft_req(
            SubroutineDirection::Forward,
            ControlMode::CoherentControl { ctrl_wire: 0 },
            9,
            3,
        );
        let (plan1, bind1) = reg.synthesize("ext_phase_arith", &req).unwrap();
        let (plan2, bind2) = reg.synthesize("ext_phase_arith", &req).unwrap();
        assert_eq!(plan1, plan2);
        assert_eq!(bind1, bind2);
        assert_eq!(bind1.provider_key, "ext_phase_arith");
        assert_eq!(bind1.implementation_rev, IMPLEMENTATION_REV);
    }

    #[test]
    fn qft_phase_block_exhaustive_exact_unitary_and_adjoint() {
        let p = ExtPhaseArithProvider::new();
        let angles: &[(i64, u32)] = &[
            (0, 3),
            (1, 0),
            (1, 1),
            (1, 2),
            (1, 3),
            (2, 3),
            (3, 3),
            (4, 3),
            (5, 3),
            (6, 3),
            (7, 3),
            (8, 3),
            (1, 4),
            (9, 2),
            (5, 2),
            (9, 3),
            (9, 1),
            (-9, 2),
            (10, 3),
            (1, 60),
            (i64::MAX, 60),
        ];
        for &(num, den_exp) in angles {
            for ctrl in [
                ControlMode::Uncontrolled,
                ControlMode::CoherentControl { ctrl_wire: 5 },
            ] {
                let fwd_req = qft_req(SubroutineDirection::Forward, ctrl, num, den_exp);
                let adj_req = qft_req(SubroutineDirection::Adjoint, ctrl, num, den_exp);
                let fwd = p.synthesize(&fwd_req).unwrap();
                let adj = p.synthesize(&adj_req).unwrap();
                fwd.verify_counts(&fwd_req).unwrap();
                adj.verify_counts(&adj_req).unwrap();

                let combined: Vec<ElementaryGate> =
                    fwd.gates.iter().chain(adj.gates.iter()).copied().collect();

                for c_bit in 0u64..=1 {
                    for t_bit in 0u64..=1 {
                        let bits = (c_bit << 5) | (t_bit << 2);
                        let active = match ctrl {
                            ControlMode::Uncontrolled => t_bit == 1,
                            ControlMode::CoherentControl { .. } => c_bit == 1 && t_bit == 1,
                        };
                        let mut exp_fwd = 0i128;
                        let mut exp_adj = 0i128;
                        if active {
                            add_turn(&mut exp_fwd, num as i128, den_exp);
                            add_turn(&mut exp_adj, -(num as i128), den_exp);
                        }
                        let (out_f, ph_f) = simulate_monomial(&fwd.gates, bits);
                        let (out_a, ph_a) = simulate_monomial(&adj.gates, bits);
                        let (out_c, ph_c) = simulate_monomial(&combined, bits);
                        assert_eq!((out_f, ph_f), (bits, exp_fwd));
                        assert_eq!((out_a, ph_a), (bits, exp_adj));
                        assert_eq!((out_c, ph_c), (bits, 0));
                    }
                }
            }
        }
    }

    #[test]
    fn qft_clifford_t_folding_and_nine_quarters_hazard() {
        let p = ExtPhaseArithProvider::new();
        // Exact Clifford+T folding for all k/8 uncontrolled: rotation_count == 0.
        for k in 0..=8i64 {
            let req = qft_req(SubroutineDirection::Forward, ControlMode::Uncontrolled, k, 3);
            let plan = p.synthesize(&req).unwrap();
            assert_eq!(plan.rotation_count, 0);
            if k == 0 || k == 8 {
                assert!(plan.gates.is_empty());
            } else if k % 2 == 1 {
                assert_eq!(plan.t_exact, 1);
            } else {
                assert_eq!(plan.t_exact, 0);
            }
        }
        // 9/4 controlled: half-angle is 9/8 -> 1/8 (T) and -9/8 -> 7/8 (Tdg), 0 rotations.
        let req_9_4 = qft_req(
            SubroutineDirection::Forward,
            ControlMode::CoherentControl { ctrl_wire: 0 },
            9,
            2,
        );
        let plan_9_4 = p.synthesize(&req_9_4).unwrap();
        assert_eq!(plan_9_4.rotation_count, 0);
        assert_eq!(plan_9_4.t_exact, 3);
        assert_eq!(plan_9_4.clifford_count, 2);

        // 5/4 controlled: NO premature mod-4 reduction! Half-angle is 5/8 (Z,T) & 3/8 (S,T).
        let req_5_4 = qft_req(
            SubroutineDirection::Forward,
            ControlMode::CoherentControl { ctrl_wire: 0 },
            5,
            2,
        );
        let plan_5_4 = p.synthesize(&req_5_4).unwrap();
        assert_eq!(plan_5_4.rotation_count, 0);
        assert_eq!(plan_5_4.t_exact, 3);
        assert_eq!(plan_5_4.clifford_count, 5);

        // 9/8 controlled: NO premature mod-8 reduction! Half-angles MUST be 9/16 & 7/16.
        let req_9_8 = qft_req(
            SubroutineDirection::Forward,
            ControlMode::CoherentControl { ctrl_wire: 0 },
            9,
            3,
        );
        let plan_9_8 = p.synthesize(&req_9_8).unwrap();
        assert_eq!(plan_9_8.rotation_count, 3);
        assert!(plan_9_8.gates.contains(&ElementaryGate::PhaseDyadic {
            wire: 2,
            num: 7,
            den_exp: 4,
        }));
        assert!(plan_9_8.gates.contains(&ElementaryGate::PhaseDyadic {
            wire: 2,
            num: 9,
            den_exp: 4,
        }));
        assert!(plan_9_8.gates.contains(&ElementaryGate::PhaseDyadic {
            wire: 0,
            num: 9,
            den_exp: 4,
        }));
    }

    fn check_modmul_exhaustive(req: &SubroutineRequest) -> SubroutinePlan {
        let p = ExtPhaseArithProvider::new();
        let fwd = p.synthesize(req).unwrap();
        let mut adj_req = req.clone();
        adj_req.direction = match req.direction {
            SubroutineDirection::Forward => SubroutineDirection::Adjoint,
            SubroutineDirection::Adjoint => SubroutineDirection::Forward,
        };
        let adj = p.synthesize(&adj_req).unwrap();
        fwd.verify_counts(req).unwrap();
        adj.verify_counts(&adj_req).unwrap();

        let combined: Vec<ElementaryGate> =
            fwd.gates.iter().chain(adj.gates.iter()).copied().collect();

        let nx = req.target_wires.len();
        let nz = req.work_wires.len();
        let has_ctrl = matches!(req.control, ControlMode::CoherentControl { .. });
        let eff_num: i128 = match req.direction {
            SubroutineDirection::Forward => req.angle_num as i128,
            SubroutineDirection::Adjoint => -(req.angle_num as i128),
        };

        for c in 0u64..=(if has_ctrl { 1 } else { 0 }) {
            for x in 0u64..(1u64 << nx) {
                for z in 0u64..(1u64 << nz) {
                    let mut bits = 0u64;
                    if let ControlMode::CoherentControl { ctrl_wire } = req.control {
                        bits |= c << ctrl_wire;
                    }
                    for (i, &w) in req.target_wires.iter().enumerate() {
                        bits |= ((x >> i) & 1) << w;
                    }
                    for (j, &w) in req.work_wires.iter().enumerate() {
                        bits |= ((z >> j) & 1) << w;
                    }
                    // All ancilla wires start at |0>.
                    let mut expected = 0i128;
                    let c_eff = if has_ctrl { c } else { 1 };
                    if c_eff == 1 {
                        let prod = (x as i128) * (z as i128);
                        add_turn(&mut expected, eff_num * prod, req.angle_den_exp);
                    }
                    let (out_f, ph_f) = simulate_monomial(&fwd.gates, bits);
                    assert_eq!(out_f, bits, "basis/ancilla corrupted for c={c}, x={x}, z={z}");
                    assert_eq!(ph_f, expected, "phase mismatch for c={c}, x={x}, z={z}");
                    for &aw in &req.ancilla_wires {
                        assert_eq!((out_f >> aw) & 1, 0, "dirty ancilla wire {aw}");
                    }
                    let (out_c, ph_c) = simulate_monomial(&combined, bits);
                    assert_eq!((out_c, ph_c), (bits, 0), "Forward*Adjoint != +I");
                }
            }
        }
        fwd
    }

    #[test]
    fn controlled_modmul_all_modes_exact_clean_ancillas_and_toffoli_advantage() {
        let base_angles: &[(i64, u32)] = &[(0, 4), (1, 4), (9, 2), (5, 4), (-9, 3), (7, 5)];
        for &(num, den_exp) in base_angles {
            // Uncontrolled
            let req_u = SubroutineRequest {
                kind: SubroutineKind::ControlledModMulStep,
                direction: SubroutineDirection::Forward,
                control: ControlMode::Uncontrolled,
                target_wires: vec![5, 1, 7],
                work_wires: vec![2, 8],
                ancilla_wires: vec![],
                angle_num: num,
                angle_den_exp: den_exp,
                modulus: 15,
                multiplier: 7,
            };
            let plan_u = check_modmul_exhaustive(&req_u);
            assert_eq!(plan_u.toffoli_count, 0);
            assert_eq!(plan_u.ancilla_used, 0);

            // CoherentControl without ancillas (ancilla-free 3-qubit parity)
            let req_no_anc = SubroutineRequest {
                control: ControlMode::CoherentControl { ctrl_wire: 9 },
                ancilla_wires: vec![],
                ..req_u.clone()
            };
            let plan_no_anc = check_modmul_exhaustive(&req_no_anc);
            assert_eq!(plan_no_anc.ancilla_used, 0);

            // CoherentControl with 2 ancillas (ancilla-factored uses only ancilla_wires[0])
            let req_anc = SubroutineRequest {
                control: ControlMode::CoherentControl { ctrl_wire: 9 },
                ancilla_wires: vec![11, 12],
                ..req_u.clone()
            };
            let plan_anc = check_modmul_exhaustive(&req_anc);
            if num != 0 && den_exp >= 4 {
                assert_eq!(plan_anc.ancilla_used, 1);
                assert_eq!(plan_anc.live_q, 7);
                assert_eq!(plan_anc.disjoint_q, 8);
                assert!(plan_anc.toffoli_count <= 2 * 3);
                assert!(plan_anc.toffoli_count < plan_no_anc.toffoli_count);
            }
        }
    }

    #[test]
    fn controlled_modmul_large_64bit_high_precision_no_overflow() {
        let p = ExtPhaseArithProvider::new();
        let req = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: SubroutineDirection::Adjoint,
            control: ControlMode::CoherentControl { ctrl_wire: 200 },
            target_wires: (0..64).collect(),
            work_wires: (64..128).collect(),
            ancilla_wires: vec![201],
            angle_num: i64::MAX,
            angle_den_exp: 60,
            modulus: 0,
            multiplier: 0,
        };
        let plan = p.synthesize(&req).unwrap();
        plan.verify_counts(&req).unwrap();
        assert_eq!(plan.ancilla_used, 1);
        assert_eq!(plan.toffoli_count, 120); // Only i in 0..60 have i + 0 < 60
        assert_eq!(plan.error_units_2_128, 0);
    }

    #[test]
    fn unused_ancillas_and_den60_modmul_exact_simulation() {
        let p = ExtPhaseArithProvider::new();
        // QftPhaseBlock with unused ancilla wires reports ancilla_used = 0, disjoint_q = base + 2.
        let mut qreq = qft_req(
            SubroutineDirection::Forward,
            ControlMode::CoherentControl { ctrl_wire: 0 },
            1,
            3,
        );
        qreq.ancilla_wires = vec![10, 11];
        let qplan = p.synthesize(&qreq).unwrap();
        assert_eq!(qplan.ancilla_used, 0);
        assert_eq!(qplan.live_q, 2);
        assert_eq!(qplan.disjoint_q, 4);

        // Zero-angle ControlledModMulStep with ancilla leaves ancilla untouched (ancilla_used = 0).
        let zero_mm = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: SubroutineDirection::Forward,
            control: ControlMode::CoherentControl { ctrl_wire: 0 },
            target_wires: vec![1, 2],
            work_wires: vec![3, 4],
            ancilla_wires: vec![5],
            angle_num: 0,
            angle_den_exp: 10,
            modulus: 0,
            multiplier: 0,
        };
        let zplan = check_modmul_exhaustive(&zero_mm);
        assert!(zplan.gates.is_empty());
        assert_eq!(zplan.ancilla_used, 0);
        assert_eq!(zplan.live_q, 5);
        assert_eq!(zplan.disjoint_q, 6);

        // Extreme precision den_exp = 60, angle_num = i64::MAX verified at exact 2^-62 turn precision
        // in both ancilla-free (emits den_exp = 62) and ancilla-factored (emits den_exp = 61) modes.
        for anc in [vec![], vec![7]] {
            let max_mm = SubroutineRequest {
                kind: SubroutineKind::ControlledModMulStep,
                direction: SubroutineDirection::Forward,
                control: ControlMode::CoherentControl { ctrl_wire: 0 },
                target_wires: vec![1, 2],
                work_wires: vec![3, 4],
                ancilla_wires: anc,
                angle_num: i64::MAX,
                angle_den_exp: 60,
                modulus: 21,
                multiplier: 11,
            };
            let _ = check_modmul_exhaustive(&max_mm);
        }
    }

    #[test]
    fn fail_closed_validation_refusals() {
        let p = ExtPhaseArithProvider::new();
        let mut r = qft_req(
            SubroutineDirection::Forward,
            ControlMode::CoherentControl { ctrl_wire: 2 },
            1,
            3,
        );
        assert_eq!(
            p.synthesize(&r).err(),
            Some(SubroutineRefusal::WireCollision { wire: 2 })
        );
        r.control = ControlMode::Uncontrolled;
        r.angle_den_exp = 61;
        assert!(matches!(
            p.synthesize(&r),
            Err(SubroutineRefusal::InvalidRequest { .. })
        ));
        r.angle_den_exp = 3;
        r.angle_num = i64::MIN;
        assert!(matches!(
            p.synthesize(&r),
            Err(SubroutineRefusal::InvalidRequest { .. })
        ));
        let bad_mod = SubroutineRequest {
            kind: SubroutineKind::ControlledModMulStep,
            direction: SubroutineDirection::Forward,
            control: ControlMode::Uncontrolled,
            target_wires: vec![0],
            work_wires: vec![1],
            ancilla_wires: vec![],
            angle_num: 1,
            angle_den_exp: 3,
            modulus: 15,
            multiplier: 5, // gcd(5, 15) = 5 != 1
        };
        assert!(matches!(
            p.synthesize(&bad_mod),
            Err(SubroutineRefusal::InvalidRequest { .. })
        ));
    }

    #[cfg(feature = "trap-forbidden-paths")]
    #[test]
    #[should_panic(expected = "FORBIDDEN_PATH_REACHED(forshor-provider-phase-ext)")]
    fn trap_helper_panics_under_feature() {
        trap_unselected_provider("direct_probe");
    }

    #[cfg(feature = "trap-forbidden-paths")]
    #[test]
    #[should_panic(expected = "FORBIDDEN_PATH_REACHED(forshor-provider-phase-ext)")]
    fn disabled_trap_provider_panics_under_feature() {
        let p = ExtPhaseArithProvider::disabled_trap();
        let req = qft_req(SubroutineDirection::Forward, ControlMode::Uncontrolled, 1, 3);
        let _ = p.synthesize(&req);
    }

    #[cfg(not(feature = "trap-forbidden-paths"))]
    #[test]
    fn disabled_trap_provider_refuses_without_feature() {
        trap_unselected_provider("noop_probe");
        let p = ExtPhaseArithProvider::disabled_trap();
        let req = qft_req(SubroutineDirection::Forward, ControlMode::Uncontrolled, 1, 3);
        assert_eq!(
            p.synthesize(&req).err(),
            Some(SubroutineRefusal::Disabled {
                key: "ext_phase_arith".to_string()
            })
        );
    }
}
