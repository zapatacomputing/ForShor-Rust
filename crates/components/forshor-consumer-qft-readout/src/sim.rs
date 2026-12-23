//! Pure-integer exact dyadic & Q50 complex statevector verifier (ZERO f32/f64).

use forshor_components::{ControlMode, ElementaryGate, SubroutineRefusal};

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

pub fn inv_sqrt2_q50() -> i128 {
    round_isqrt_u128(1u128 << 99)
}

pub fn c_mul(a: (i128, i128), b: (i128, i128)) -> (i128, i128) {
    let half = 1i128 << (SCALE_BITS - 1);
    let rr = a.0 * b.0 - a.1 * b.1;
    let ir = a.0 * b.1 + a.1 * b.0;
    let re = if rr >= 0 { (rr + half) >> SCALE_BITS } else { -((-rr + half) >> SCALE_BITS) };
    let im = if ir >= 0 { (ir + half) >> SCALE_BITS } else { -((-ir + half) >> SCALE_BITS) };
    (re, im)
}

pub fn c_add(a: (i128, i128), b: (i128, i128)) -> (i128, i128) {
    (a.0 + b.0, a.1 + b.1)
}

pub fn c_sub(a: (i128, i128), b: (i128, i128)) -> (i128, i128) {
    (a.0 - b.0, a.1 - b.1)
}

pub fn c_conj(a: (i128, i128)) -> (i128, i128) {
    (a.0, -a.1)
}

pub fn c_abs_diff(a: (i128, i128), b: (i128, i128)) -> i128 {
    (a.0 - b.0).abs().max((a.1 - b.1).abs())
}

pub fn phase_q50(num: i128, mut den_exp: u32) -> (i128, i128) {
    if den_exp == 0 {
        return (SCALE, 0);
    }
    if den_exp > 62 {
        let shift = den_exp - 62;
        return phase_q50(num >> shift, 62);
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
                    let s0 = c_add(a0, a1);
                    let s1 = c_sub(a0, a1);
                    state[i] = c_mul(s0, (is2, 0));
                    state[i | b] = c_mul(s1, (is2, 0));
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

fn dyadic_phase_of_gate(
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
            let va = (*state & ba) != 0;
            let vb = (*state & bb) != 0;
            if va != vb {
                *state ^= ba | bb;
            }
        }
    }
    true
}

pub fn verify_phase_block_unitary(
    gates: &[ElementaryGate],
    target_wire: u32,
    control: ControlMode,
    ancilla_wires: &[u32],
    eff_num: i128,
    den_exp: u32,
) -> Result<(), SubroutineRefusal> {
    let mut wire_list = vec![target_wire];
    let has_ctrl = match control {
        ControlMode::Uncontrolled => false,
        ControlMode::CoherentControl { ctrl_wire } => {
            wire_list.push(ctrl_wire);
            true
        }
    };
    let anc_start = wire_list.len();
    for &a in ancilla_wires {
        wire_list.push(a);
    }
    let total_q = wire_list.len();
    if total_q > 10 {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!(
                "phase block total_q={} exceeds exact simulation cap 10",
                total_q
            ),
        });
    }
    if den_exp > DYADIC_EXP {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!("phase block den_exp {} exceeds {}", den_exp, DYADIC_EXP),
        });
    }
    let idx_of = |w: u32| -> usize {
        wire_list
            .iter()
            .position(|&x| x == w)
            .expect("validated wire in scope")
    };
    let active_states = 1usize << anc_start;
    let target_dyadic = if den_exp == 0 {
        0i128
    } else {
        let m = 1i128 << den_exp;
        eff_num.rem_euclid(m) << (DYADIC_EXP - den_exp)
    };
    let has_h = gates.iter().any(|g| matches!(g, ElementaryGate::H(_)));

    if !has_h {
        let mut diffs = Vec::with_capacity(active_states);
        for s in 0..active_states {
            let mut cur = s;
            let mut ph = 0i128;
            for g in gates {
                if !dyadic_phase_of_gate(&mut cur, &mut ph, g, &idx_of) {
                    return Err(SubroutineRefusal::InvalidRequest {
                        reason: "gate exceeded dyadic verification precision (den_exp > 62)"
                            .to_string(),
                    });
                }
            }
            for (k, &aw) in ancilla_wires.iter().enumerate() {
                if (cur & (1usize << (anc_start + k))) != 0 {
                    return Err(SubroutineRefusal::DirtyAncilla { wire: aw });
                }
            }
            if cur != s {
                return Err(SubroutineRefusal::UnitaryMismatch {
                    detail: format!("basis state {} mapped to {} (expected diagonal)", s, cur),
                });
            }
            let active = if has_ctrl { (s & 3) == 3 } else { (s & 1) == 1 };
            let exp_ph = if active { target_dyadic } else { 0 };
            diffs.push((ph - exp_ph).rem_euclid(DYADIC_MOD));
        }
        let d0 = diffs[0];
        if diffs.iter().all(|&d| d == d0) {
            if d0 != 0 {
                let detail = if has_ctrl {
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
        if has_ctrl && diffs[0] == 0 && diffs[1] == 0 && diffs[2] == diffs[3] && diffs[2] != 0 {
            return Err(SubroutineRefusal::GlobalPhaseViolation {
                detail: format!(
                    "under coherent control: phase kickback {} / 2^{} on |1>_ctrl",
                    diffs[2], DYADIC_EXP
                ),
            });
        }
        return Err(SubroutineRefusal::UnitaryMismatch {
            detail: format!("phase mismatch across basis states: {:?}", diffs),
        });
    }

    let dim = 1usize << total_q;
    let mut diag_ratios: Vec<(i128, i128)> = Vec::with_capacity(active_states);
    for s in 0..active_states {
        let mut sv = vec![(0i128, 0i128); dim];
        sv[s] = (SCALE, 0);
        for g in gates {
            apply_gate(&mut sv, g, &idx_of);
        }
        for (idx, amp) in sv.iter().enumerate() {
            if c_abs_diff(*amp, (0, 0)) > TOL {
                for (k, &aw) in ancilla_wires.iter().enumerate() {
                    if (idx & (1usize << (anc_start + k))) != 0 {
                        return Err(SubroutineRefusal::DirtyAncilla { wire: aw });
                    }
                }
                if idx != s {
                    return Err(SubroutineRefusal::UnitaryMismatch {
                        detail: format!("off-diagonal amplitude at {} from input {}", idx, s),
                    });
                }
            }
        }
        let active = if has_ctrl { (s & 3) == 3 } else { (s & 1) == 1 };
        let exp_amp = if active { phase_q50(eff_num, den_exp) } else { (SCALE, 0) };
        diag_ratios.push(c_mul(sv[s], c_conj(exp_amp)));
    }
    let r0 = diag_ratios[0];
    if diag_ratios.iter().all(|&r| c_abs_diff(r, r0) <= TOL) {
        if c_abs_diff(r0, (SCALE, 0)) > TOL {
            let detail = if has_ctrl {
                format!(
                    "under coherent control: non-unit global phase ({}, {}) / 2^{}",
                    r0.0, r0.1, SCALE_BITS
                )
            } else {
                format!(
                    "uncontrolled non-unit global phase ({}, {}) / 2^{} (breaks coherent controlability)",
                    r0.0, r0.1, SCALE_BITS
                )
            };
            return Err(SubroutineRefusal::GlobalPhaseViolation { detail });
        }
        return Ok(());
    }
    if has_ctrl
        && c_abs_diff(diag_ratios[0], (SCALE, 0)) <= TOL
        && c_abs_diff(diag_ratios[1], (SCALE, 0)) <= TOL
        && c_abs_diff(diag_ratios[2], diag_ratios[3]) <= TOL
        && c_abs_diff(diag_ratios[2], (SCALE, 0)) > TOL
    {
        return Err(SubroutineRefusal::GlobalPhaseViolation {
            detail: "under coherent control: leaked global phase kickback on |1>_ctrl".to_string(),
        });
    }
    Err(SubroutineRefusal::UnitaryMismatch {
        detail: "Q50 statevector unitary mismatch on phase block".to_string(),
    })
}

/// Runs explicit coherent-control `|+>_ctrl |0>_target -> H(ctrl)` probe catching `-I` (`|+> -> |->`).
/// Returns `P(ctrl=1)` scaled by `SCALE` (0 on valid +1 global phase; `SCALE` on `-I`).
pub fn coherent_control_phase_probe(
    gates: &[ElementaryGate],
    target_wire: u32,
    ctrl_wire: u32,
    ancilla_wires: &[u32],
) -> Result<i128, SubroutineRefusal> {
    let mut wire_list = vec![target_wire, ctrl_wire];
    for &a in ancilla_wires {
        wire_list.push(a);
    }
    if wire_list.len() > 10 {
        return Err(SubroutineRefusal::InvalidRequest {
            reason: format!(
                "coherent_control_phase_probe total_q={} exceeds exact cap 10",
                wire_list.len()
            ),
        });
    }
    let dim = 1usize << wire_list.len();
    let idx_of = |w: u32| -> usize {
        wire_list.iter().position(|&x| x == w).expect("wire in scope")
    };
    let mut sv = vec![(0i128, 0i128); dim];
    sv[0] = (SCALE, 0);
    apply_gate(&mut sv, &ElementaryGate::H(ctrl_wire), &idx_of);
    for g in gates {
        apply_gate(&mut sv, g, &idx_of);
    }
    apply_gate(&mut sv, &ElementaryGate::H(ctrl_wire), &idx_of);
    let ctrl_bit = 1usize << 1;
    let mut p_one_scaled: i128 = 0;
    for (i, amp) in sv.iter().enumerate() {
        if (i & ctrl_bit) != 0 {
            let norm_sq = c_mul(*amp, c_conj(*amp)).0;
            p_one_scaled += norm_sq;
        }
    }
    if p_one_scaled > TOL {
        return Err(SubroutineRefusal::GlobalPhaseViolation {
            detail: format!(
                "under coherent control: probe flipped |+> -> |-> (P(ctrl=1) = {}/{})",
                p_one_scaled, SCALE
            ),
        });
    }
    Ok(p_one_scaled)
}

pub fn verify_full_qft_unitary(
    m: u32,
    is_adjoint: bool,
    gates: &[ElementaryGate],
    ancilla_wires: &[u32],
) -> Result<bool, SubroutineRefusal> {
    let total_q = (m as usize) + ancilla_wires.len();
    if m == 0 || m > 6 || total_q > 8 {
        return Ok(false);
    }
    let mut wire_list: Vec<u32> = (0..m).collect();
    let anc_start = wire_list.len();
    for &a in ancilla_wires {
        wire_list.push(a);
    }
    let idx_of = |w: u32| -> usize {
        wire_list.iter().position(|&x| x == w).expect("wire in scope")
    };
    let n_states = 1usize << m;
    let dim = 1usize << total_q;
    let norm = round_isqrt_u128((1u128 << (2 * SCALE_BITS)) / (n_states as u128));
    let sign: i128 = if is_adjoint { -1 } else { 1 };
    for x in 0..n_states {
        let mut sv = vec![(0i128, 0i128); dim];
        sv[x] = (SCALE, 0);
        for g in gates {
            apply_gate(&mut sv, g, &idx_of);
        }
        for (idx, amp) in sv.iter().enumerate() {
            if idx >= n_states {
                if c_abs_diff(*amp, (0, 0)) > TOL {
                    for (k, &aw) in ancilla_wires.iter().enumerate() {
                        if (idx & (1usize << (anc_start + k))) != 0 {
                            return Err(SubroutineRefusal::DirtyAncilla { wire: aw });
                        }
                    }
                    return Err(SubroutineRefusal::UnitaryMismatch {
                        detail: format!("nonzero amplitude outside register at {}", idx),
                    });
                }
            } else {
                let y = idx;
                let ph = phase_q50(sign * (x as i128) * (y as i128), m);
                let exp_amp = c_mul((norm, 0), ph);
                if c_abs_diff(*amp, exp_amp) > TOL {
                    return Err(SubroutineRefusal::UnitaryMismatch {
                        detail: format!("QFT matrix mismatch at (x={}, y={})", x, y),
                    });
                }
            }
        }
    }
    Ok(true)
}
