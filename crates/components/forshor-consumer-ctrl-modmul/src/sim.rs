//! Pure-integer exact dyadic & Q50 complex statevector verifier for bilinear phase-product
//! modular multiplication steps (ZERO f32/f64).

use forshor_components::{
    ControlMode, ElementaryGate, SubroutineDirection, SubroutineRefusal, SubroutineRequest,
};

pub const SCALE_BITS: u32 = 50;
pub const SCALE: i128 = 1i128 << SCALE_BITS;
pub const TOL: i128 = 1i128 << 24;
pub const DYADIC_EXP: u32 = 62;
pub const DYADIC_MOD: i128 = 1i128 << DYADIC_EXP;

fn round_isqrt_u128(n: u128) -> i128 {
    if n == 0 {
        return 0;
    }
    let m = (n << 2) + 1;
    let mut x = 1u128 << ((128 - m.leading_zeros() + 1) / 2);
    loop {
        let next = (x + m / x) >> 1;
        if next >= x {
            return (x >> 1) as i128;
        }
        x = next;
    }
}

fn inv_sqrt2_q50() -> i128 {
    round_isqrt_u128(1u128 << 99)
}

fn c_mul(a: (i128, i128), b: (i128, i128)) -> (i128, i128) {
    let half = 1i128 << (SCALE_BITS - 1);
    let rr = a.0 * b.0 - a.1 * b.1;
    let ir = a.0 * b.1 + a.1 * b.0;
    let re = if rr >= 0 { (rr + half) >> SCALE_BITS } else { -((-rr + half) >> SCALE_BITS) };
    let im = if ir >= 0 { (ir + half) >> SCALE_BITS } else { -((-ir + half) >> SCALE_BITS) };
    (re, im)
}

fn c_conj(a: (i128, i128)) -> (i128, i128) {
    (a.0, -a.1)
}

fn c_abs_diff(a: (i128, i128), b: (i128, i128)) -> i128 {
    (a.0 - b.0).abs().max((a.1 - b.1).abs())
}

fn phase_q50(num: i128, mut den_exp: u32) -> (i128, i128) {
    if den_exp == 0 {
        return (SCALE, 0);
    }
    if den_exp > 62 {
        return phase_q50(num >> (den_exp - 62), 62);
    }
    let m = 1i128 << den_exp;
    let mut r = num.rem_euclid(m);
    while den_exp > 0 && (r & 1) == 0 {
        r >>= 1;
        den_exp -= 1;
    }
    if den_exp == 0 || r == 0 {
        return (SCALE, 0);
    }
    if den_exp == 1 {
        return (-SCALE, 0);
    }
    let q = (r >> (den_exp - 2)) & 3;
    let mut acc = match q {
        0 => (SCALE, 0),
        1 => (0, SCALE),
        2 => (-SCALE, 0),
        _ => (0, -SCALE),
    };
    let rem = r & ((1i128 << (den_exp - 2)) - 1);
    if rem == 0 {
        return acc;
    }
    let max_k = (den_exp as usize).min(60);
    let mut cos_tbl = vec![0i128; max_k + 1];
    let mut sin_tbl = vec![0i128; max_k + 1];
    cos_tbl[0] = SCALE;
    cos_tbl[1] = -SCALE;
    sin_tbl[2] = SCALE;
    for k in 3..=max_k {
        let cp = cos_tbl[k - 1];
        cos_tbl[k] = round_isqrt_u128(((SCALE + cp) as u128) << (SCALE_BITS - 1));
        sin_tbl[k] = round_isqrt_u128(((SCALE - cp) as u128) << (SCALE_BITS - 1));
    }
    for bit in 0..(den_exp - 2) {
        if ((rem >> bit) & 1) != 0 {
            let k = (den_exp - bit) as usize;
            if k <= max_k {
                acc = c_mul(acc, (cos_tbl[k], sin_tbl[k]));
            }
        }
    }
    acc
}

pub fn apply_gate(state: &mut [(i128, i128)], gate: &ElementaryGate, idx_of: &dyn Fn(u32) -> usize) {
    let dim = state.len();
    match *gate {
        ElementaryGate::H(w) => {
            let b = 1usize << idx_of(w);
            let is2 = inv_sqrt2_q50();
            for i in 0..dim {
                if (i & b) == 0 {
                    let a0 = state[i];
                    let a1 = state[i | b];
                    state[i] = c_mul((a0.0 + a1.0, a0.1 + a1.1), (is2, 0));
                    state[i | b] = c_mul((a0.0 - a1.0, a0.1 - a1.1), (is2, 0));
                }
            }
        }
        ElementaryGate::X(w) => {
            let b = 1usize << idx_of(w);
            for i in 0..dim {
                if (i & b) == 0 {
                    state.swap(i, i | b);
                }
            }
        }
        ElementaryGate::Z(w) => {
            let b = 1usize << idx_of(w);
            for (i, amp) in state.iter_mut().enumerate() {
                if (i & b) != 0 {
                    *amp = (-amp.0, -amp.1);
                }
            }
        }
        ElementaryGate::S(w) => {
            let b = 1usize << idx_of(w);
            for (i, amp) in state.iter_mut().enumerate() {
                if (i & b) != 0 {
                    *amp = (-amp.1, amp.0);
                }
            }
        }
        ElementaryGate::Sdg(w) => {
            let b = 1usize << idx_of(w);
            for (i, amp) in state.iter_mut().enumerate() {
                if (i & b) != 0 {
                    *amp = (amp.1, -amp.0);
                }
            }
        }
        ElementaryGate::T(w) => {
            let b = 1usize << idx_of(w);
            let ph = phase_q50(1, 3);
            for (i, amp) in state.iter_mut().enumerate() {
                if (i & b) != 0 {
                    *amp = c_mul(*amp, ph);
                }
            }
        }
        ElementaryGate::Tdg(w) => {
            let b = 1usize << idx_of(w);
            let ph = phase_q50(7, 3);
            for (i, amp) in state.iter_mut().enumerate() {
                if (i & b) != 0 {
                    *amp = c_mul(*amp, ph);
                }
            }
        }
        ElementaryGate::PhaseDyadic { wire, num, den_exp } => {
            let b = 1usize << idx_of(wire);
            let ph = phase_q50(num as i128, den_exp);
            for (i, amp) in state.iter_mut().enumerate() {
                if (i & b) != 0 {
                    *amp = c_mul(*amp, ph);
                }
            }
        }
        ElementaryGate::Cx { ctrl, target } => {
            let bc = 1usize << idx_of(ctrl);
            let bt = 1usize << idx_of(target);
            for i in 0..dim {
                if (i & bc) != 0 && (i & bt) == 0 {
                    state.swap(i, i | bt);
                }
            }
        }
        ElementaryGate::Cz { ctrl, target } => {
            let bc = 1usize << idx_of(ctrl);
            let bt = 1usize << idx_of(target);
            for (i, amp) in state.iter_mut().enumerate() {
                if (i & bc) != 0 && (i & bt) != 0 {
                    *amp = (-amp.0, -amp.1);
                }
            }
        }
        ElementaryGate::CPhaseDyadic { ctrl, target, num, den_exp } => {
            let bc = 1usize << idx_of(ctrl);
            let bt = 1usize << idx_of(target);
            let ph = phase_q50(num as i128, den_exp);
            for (i, amp) in state.iter_mut().enumerate() {
                if (i & bc) != 0 && (i & bt) != 0 {
                    *amp = c_mul(*amp, ph);
                }
            }
        }
        ElementaryGate::Ccx { ctrl0, ctrl1, target } => {
            let b0 = 1usize << idx_of(ctrl0);
            let b1 = 1usize << idx_of(ctrl1);
            let bt = 1usize << idx_of(target);
            for i in 0..dim {
                if (i & b0) != 0 && (i & b1) != 0 && (i & bt) == 0 {
                    state.swap(i, i | bt);
                }
            }
        }
        ElementaryGate::Swap { a, b } => {
            let ba = 1usize << idx_of(a);
            let bb = 1usize << idx_of(b);
            for i in 0..dim {
                if (i & ba) != 0 && (i & bb) == 0 {
                    state.swap(i, (i ^ ba) | bb);
                }
            }
        }
    }
}

fn dyadic_step(
    state: &mut usize,
    phase: &mut i128,
    gate: &ElementaryGate,
    idx_of: &dyn Fn(u32) -> usize,
) -> bool {
    match *gate {
        ElementaryGate::H(_) => return false,
        ElementaryGate::X(w) => *state ^= 1usize << idx_of(w),
        ElementaryGate::Z(w) => {
            if (*state & (1usize << idx_of(w))) != 0 {
                *phase = (*phase + (1i128 << (DYADIC_EXP - 1))) & (DYADIC_MOD - 1);
            }
        }
        ElementaryGate::S(w) => {
            if (*state & (1usize << idx_of(w))) != 0 {
                *phase = (*phase + (1i128 << (DYADIC_EXP - 2))) & (DYADIC_MOD - 1);
            }
        }
        ElementaryGate::Sdg(w) => {
            if (*state & (1usize << idx_of(w))) != 0 {
                *phase = (*phase + (3i128 << (DYADIC_EXP - 2))) & (DYADIC_MOD - 1);
            }
        }
        ElementaryGate::T(w) => {
            if (*state & (1usize << idx_of(w))) != 0 {
                *phase = (*phase + (1i128 << (DYADIC_EXP - 3))) & (DYADIC_MOD - 1);
            }
        }
        ElementaryGate::Tdg(w) => {
            if (*state & (1usize << idx_of(w))) != 0 {
                *phase = (*phase + (7i128 << (DYADIC_EXP - 3))) & (DYADIC_MOD - 1);
            }
        }
        ElementaryGate::PhaseDyadic { wire, num, den_exp } => {
            if (*state & (1usize << idx_of(wire))) != 0 && den_exp > 0 {
                if den_exp > DYADIC_EXP {
                    return false;
                }
                let m = 1i128 << den_exp;
                let r = (num as i128).rem_euclid(m) << (DYADIC_EXP - den_exp);
                *phase = (*phase + r) & (DYADIC_MOD - 1);
            }
        }
        ElementaryGate::Cx { ctrl, target } => {
            if (*state & (1usize << idx_of(ctrl))) != 0 {
                *state ^= 1usize << idx_of(target);
            }
        }
        ElementaryGate::Cz { ctrl, target } => {
            if (*state & (1usize << idx_of(ctrl))) != 0 && (*state & (1usize << idx_of(target))) != 0 {
                *phase = (*phase + (1i128 << (DYADIC_EXP - 1))) & (DYADIC_MOD - 1);
            }
        }
        ElementaryGate::CPhaseDyadic { ctrl, target, num, den_exp } => {
            if (*state & (1usize << idx_of(ctrl))) != 0
                && (*state & (1usize << idx_of(target))) != 0
                && den_exp > 0
            {
                if den_exp > DYADIC_EXP {
                    return false;
                }
                let m = 1i128 << den_exp;
                let r = (num as i128).rem_euclid(m) << (DYADIC_EXP - den_exp);
                *phase = (*phase + r) & (DYADIC_MOD - 1);
            }
        }
        ElementaryGate::Ccx { ctrl0, ctrl1, target } => {
            if (*state & (1usize << idx_of(ctrl0))) != 0 && (*state & (1usize << idx_of(ctrl1))) != 0 {
                *state ^= 1usize << idx_of(target);
            }
        }
        ElementaryGate::Swap { a, b } => {
            let ba = 1usize << idx_of(a);
            let bb = 1usize << idx_of(b);
            if ((*state & ba) != 0) != ((*state & bb) != 0) {
                *state ^= ba | bb;
            }
        }
    }
    true
}

fn wire_layout(req: &SubroutineRequest) -> (Vec<u32>, usize, Option<usize>) {
    let mut wires = Vec::new();
    for &w in &req.target_wires {
        wires.push(w);
    }
    for &w in &req.work_wires {
        wires.push(w);
    }
    let ctrl_idx = match req.control {
        ControlMode::Uncontrolled => None,
        ControlMode::CoherentControl { ctrl_wire } => {
            let idx = wires.len();
            wires.push(ctrl_wire);
            Some(idx)
        }
    };
    let anc_start = wires.len();
    for &w in &req.ancilla_wires {
        wires.push(w);
    }
    (wires, anc_start, ctrl_idx)
}

fn target_phase_dyadic(req: &SubroutineRequest, s: usize, ctrl_idx: Option<usize>) -> i128 {
    let nx = req.target_wires.len();
    let nz = req.work_wires.len();
    let c_val: i128 = match ctrl_idx {
        None => 1,
        Some(ci) => {
            if (s & (1usize << ci)) != 0 { 1 } else { 0 }
        }
    };
    if c_val == 0 || req.angle_den_exp == 0 {
        return 0;
    }
    let x_val = (s & ((1usize << nx) - 1)) as i128;
    let z_val = ((s >> nx) & ((1usize << nz) - 1)) as i128;
    let eff = match req.direction {
        SubroutineDirection::Forward => req.angle_num as i128,
        SubroutineDirection::Adjoint => -(req.angle_num as i128),
    };
    let m = 1i128 << req.angle_den_exp;
    let num_mod = (eff.rem_euclid(m) * ((x_val * z_val) % m)).rem_euclid(m);
    num_mod << (DYADIC_EXP - req.angle_den_exp)
}

pub fn verify_modmul_unitary(
    gates: &[ElementaryGate],
    req: &SubroutineRequest,
) -> Result<(), SubroutineRefusal> {
    let (wires, anc_start, ctrl_idx) = wire_layout(req);
    let total_q = wires.len();
    if total_q > 9 {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!(
                "modmul total_q={} exceeds exact simulation cap 9",
                total_q
            ),
        });
    }
    if req.angle_den_exp > DYADIC_EXP {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!(
                "modmul angle_den_exp {} exceeds {}",
                req.angle_den_exp, DYADIC_EXP
            ),
        });
    }
    let idx_of = |w: u32| -> usize {
        wires.iter().position(|&x| x == w).expect("wire in scope")
    };
    let active_states = 1usize << anc_start;
    let has_h = gates.iter().any(|g| matches!(g, ElementaryGate::H(_)));

    if !has_h {
        let mut diffs = Vec::with_capacity(active_states);
        for s in 0..active_states {
            let mut cur = s;
            let mut ph = 0i128;
            for g in gates {
                if !dyadic_step(&mut cur, &mut ph, g, &idx_of) {
                    return Err(SubroutineRefusal::InvalidRequest {
                        reason: "gate exceeded dyadic verification precision (den_exp > 62)"
                            .to_string(),
                    });
                }
            }
            for (k, &aw) in req.ancilla_wires.iter().enumerate() {
                if (cur & (1usize << (anc_start + k))) != 0 {
                    return Err(SubroutineRefusal::DirtyAncilla { wire: aw });
                }
            }
            if cur != s {
                return Err(SubroutineRefusal::UnitaryMismatch {
                    detail: format!("modmul basis state {} mapped to {}", s, cur),
                });
            }
            let exp_ph = target_phase_dyadic(req, s, ctrl_idx);
            diffs.push((ph - exp_ph).rem_euclid(DYADIC_MOD));
        }
        let d0 = diffs[0];
        if diffs.iter().all(|&d| d == d0) {
            if d0 != 0 {
                let detail = if ctrl_idx.is_some() {
                    format!(
                        "under coherent control: constant global phase shift {} / 2^{}",
                        d0, DYADIC_EXP
                    )
                } else {
                    format!(
                        "uncontrolled constant global phase shift {} / 2^{} (breaks coherent controlability)",
                        d0, DYADIC_EXP
                    )
                };
                return Err(SubroutineRefusal::GlobalPhaseViolation { detail });
            }
            return Ok(());
        }
        if let Some(ci) = ctrl_idx {
            let cbit = 1usize << ci;
            let mut c0_zero = true;
            let mut c1_val: Option<i128> = None;
            let mut c1_const = true;
            for (s, &d) in diffs.iter().enumerate() {
                if (s & cbit) == 0 {
                    if d != 0 {
                        c0_zero = false;
                    }
                } else {
                    match c1_val {
                        None => c1_val = Some(d),
                        Some(v) if v != d => c1_const = false,
                        _ => {}
                    }
                }
            }
            if c0_zero && c1_const && c1_val.is_some_and(|v| v != 0) {
                return Err(SubroutineRefusal::GlobalPhaseViolation {
                    detail: format!(
                        "under coherent control: modmul phase kickback {} / 2^{} on |1>_ctrl",
                        c1_val.unwrap(),
                        DYADIC_EXP
                    ),
                });
            }
        }
        return Err(SubroutineRefusal::UnitaryMismatch {
            detail: "modmul phase-product unitary mismatch".to_string(),
        });
    }

    let dim = 1usize << total_q;
    let mut ratios = Vec::with_capacity(active_states);
    for s in 0..active_states {
        let mut sv = vec![(0i128, 0i128); dim];
        sv[s] = (SCALE, 0);
        for g in gates {
            apply_gate(&mut sv, g, &idx_of);
        }
        for (idx, amp) in sv.iter().enumerate() {
            if c_abs_diff(*amp, (0, 0)) > TOL {
                for (k, &aw) in req.ancilla_wires.iter().enumerate() {
                    if (idx & (1usize << (anc_start + k))) != 0 {
                        return Err(SubroutineRefusal::DirtyAncilla { wire: aw });
                    }
                }
                if idx != s {
                    return Err(SubroutineRefusal::UnitaryMismatch {
                        detail: format!("modmul off-diagonal amplitude at {} from {}", idx, s),
                    });
                }
            }
        }
        let exp_ph = target_phase_dyadic(req, s, ctrl_idx);
        let exp_amp = phase_q50(exp_ph, DYADIC_EXP);
        ratios.push(c_mul(sv[s], c_conj(exp_amp)));
    }
    let r0 = ratios[0];
    if ratios.iter().all(|&r| c_abs_diff(r, r0) <= TOL) {
        if c_abs_diff(r0, (SCALE, 0)) > TOL {
            let detail = if ctrl_idx.is_some() {
                "under coherent control: non-unit global phase on modmul step".to_string()
            } else {
                "uncontrolled non-unit global phase on modmul step (breaks coherent controlability)"
                    .to_string()
            };
            return Err(SubroutineRefusal::GlobalPhaseViolation { detail });
        }
        return Ok(());
    }
    if let Some(ci) = ctrl_idx {
        let cbit = 1usize << ci;
        let c0_ok = ratios.iter().enumerate().filter(|(s, _)| (s & cbit) == 0).all(|(_, &r)| c_abs_diff(r, (SCALE, 0)) <= TOL);
        let r1 = ratios[cbit];
        let c1_ok = ratios.iter().enumerate().filter(|(s, _)| (s & cbit) != 0).all(|(_, &r)| c_abs_diff(r, r1) <= TOL);
        if c0_ok && c1_ok && c_abs_diff(r1, (SCALE, 0)) > TOL {
            return Err(SubroutineRefusal::GlobalPhaseViolation {
                detail: "under coherent control: modmul leaked phase kickback on |1>_ctrl"
                    .to_string(),
            });
        }
    }
    Err(SubroutineRefusal::UnitaryMismatch {
        detail: "Q50 statevector mismatch on modmul step".to_string(),
    })
}

pub fn coherent_control_modmul_probe(
    gates: &[ElementaryGate],
    req: &SubroutineRequest,
    ctrl_wire: u32,
) -> Result<i128, SubroutineRefusal> {
    let (wires, _anc_start, ctrl_idx) = wire_layout(req);
    let total_q = wires.len();
    if total_q > 9 {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!(
                "coherent_control_modmul_probe total_q={} exceeds exact cap 9",
                total_q
            ),
        });
    }
    let ci = ctrl_idx.ok_or_else(|| SubroutineRefusal::InvalidRequest {
        reason: "coherent probe requires CoherentControl".to_string(),
    })?;
    let idx_of = |w: u32| -> usize {
        wires.iter().position(|&x| x == w).expect("wire in scope")
    };
    let dim = 1usize << total_q;
    let mut sv = vec![(0i128, 0i128); dim];
    sv[0] = (SCALE, 0);
    apply_gate(&mut sv, &ElementaryGate::H(ctrl_wire), &idx_of);
    for g in gates {
        apply_gate(&mut sv, g, &idx_of);
    }
    apply_gate(&mut sv, &ElementaryGate::H(ctrl_wire), &idx_of);
    let cbit = 1usize << ci;
    let mut p_one: i128 = 0;
    for (i, amp) in sv.iter().enumerate() {
        if (i & cbit) != 0 {
            p_one += c_mul(*amp, c_conj(*amp)).0;
        }
    }
    if p_one > TOL {
        return Err(SubroutineRefusal::GlobalPhaseViolation {
            detail: format!(
                "under coherent control: modmul probe flipped |+> -> |-> (P(ctrl=1)={}/{})",
                p_one, SCALE
            ),
        });
    }
    Ok(p_one)
}
