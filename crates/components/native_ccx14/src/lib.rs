//! Textbook exact Toffoli via H–CCZ–H, with no workspace.
#![forbid(unsafe_code)]

use serde::Serialize;
use serde_json::{json, Value};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "UPPERCASE")]
enum Gate {
    H(usize),
    T(usize),
    Tdg(usize),
    Cnot(usize, usize),
}

use Gate::*;

fn gate_from_s5(idx: u8) -> Result<Gate, String> {
    let (op, w0, w1) = order_finding_s5::ccx14_program_gate(idx);
    match op {
        order_finding_s5::CCX_OP_H => Ok(H(usize::from(w0))),
        order_finding_s5::CCX_OP_T => Ok(T(usize::from(w0))),
        order_finding_s5::CCX_OP_TDG => Ok(Tdg(usize::from(w0))),
        order_finding_s5::CCX_OP_CNOT => Ok(Cnot(usize::from(w0), usize::from(w1))),
        _ => Err(format!("invalid canonical CCX14 gate at index {idx}")),
    }
}

fn canonical_program() -> Result<[Gate; 15], String> {
    let mut program = [H(0); 15];
    for (idx, slot) in program.iter_mut().enumerate() {
        *slot = gate_from_s5(idx as u8)?;
    }
    Ok(program)
}

/// Chronological single-key objects: H/T/TDG map to a wire, CNOT to
/// [control, target]. Wires 0,1 control wire 2. T count includes TDG.
pub fn contract() -> Result<Value, String> {
    let program = canonical_program()?;
    checked_contract(&program)
}

fn gate_to_op(gate: Gate) -> (u8, u8, u8) {
    match gate {
        H(w) => (order_finding_s5::CCX_OP_H, w.min(255) as u8, 0),
        T(w) => (order_finding_s5::CCX_OP_T, w.min(255) as u8, 0),
        Tdg(w) => (order_finding_s5::CCX_OP_TDG, w.min(255) as u8, 0),
        Cnot(c, t) => (
            order_finding_s5::CCX_OP_CNOT,
            c.min(255) as u8,
            t.min(255) as u8,
        ),
    }
}

fn checked_contract(program: &[Gate]) -> Result<Value, String> {
    let [H(2), body @ .., H(2)] = program else {
        return Err("expected target Hadamards around CCZ".into());
    };
    let mut t_count = 0u64;
    let mut cnot_count = 0u64;
    for &gate in body {
        let (op, w0, w1) = gate_to_op(gate);
        if !order_finding_s5::ccx14_gate_ok(op, w0, w1) {
            return Err("invalid three-wire CCZ instruction".into());
        }
        match op {
            order_finding_s5::CCX_OP_T | order_finding_s5::CCX_OP_TDG => t_count += 1,
            order_finding_s5::CCX_OP_CNOT => cnot_count += 1,
            _ => return Err("invalid three-wire CCZ instruction".into()),
        }
    }
    let h_count = (program.len() - body.len()) as u64;
    if !order_finding_s5::ccx14_counts_ok(h_count, t_count, cnot_count, 0) {
        return Err("unexpected CCZ gate counts".into());
    }

    // With omega = exp(i*pi/4), the body must restore every bit and apply
    // omega^(4abt). Thus each target block is H Z^(ab) H = X^(ab), with
    // exactly the same phase on all controls, even under entanglement.
    for input in 0u8..8u8 {
        let mut bits = input;
        let mut phase = 0u8;
        for &gate in body {
            let (op, w0, w1) = gate_to_op(gate);
            (bits, phase) = order_finding_s5::ccx14_truth_step(op, w0, w1, bits, phase)
                .ok_or_else(|| "invalid three-wire CCZ instruction".to_string())?;
        }
        if !order_finding_s5::ccx14_truth_row_ok(input, bits, phase) {
            return Err(format!("CCZ action mismatch on {input}"));
        }
    }

    Ok(json!({
        "t_count": t_count,
        "ancilla": 0,
        "cnot_count": cnot_count,
        "h_count": h_count,
        "program": program,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_mutations() {
        let program = canonical_program().unwrap();
        let expected: [Gate; 15] = [
            H(2),
            Cnot(1, 2),
            Tdg(2),
            Cnot(0, 2),
            T(2),
            Cnot(1, 2),
            Tdg(2),
            Cnot(0, 2),
            T(1),
            T(2),
            Cnot(0, 1),
            T(0),
            Tdg(1),
            Cnot(0, 1),
            H(2),
        ];
        assert_eq!(program, expected);
        for i in 0..program.len() {
            let mut shortened = program.to_vec();
            shortened.remove(i);
            assert!(checked_contract(&shortened).is_err());

            let mut changed = program;
            changed[i] = match program[i] {
                T(w) => Tdg(w),
                Tdg(w) => T(w),
                Cnot(c, t) => Cnot(t, c),
                H(_) => H(0),
            };
            assert!(checked_contract(&changed).is_err(), "gate {i}");
        }
        for invalid in [T(3), Cnot(1, 1), Cnot(3, 0), H(2)] {
            let mut changed = program;
            changed[1] = invalid;
            assert!(checked_contract(&changed).is_err());
        }
    }

    #[test]
    fn exact_entangled_action_of_exported_program() {
        let result = contract().unwrap();
        assert_eq!(result["t_count"], 7);
        assert_eq!(result["ancilla"], 0);
        assert_eq!(result["cnot_count"], 6);
        assert_eq!(result["h_count"], 2);

        // Three Bell pairs: index = 8*reference + data, a is the high data bit.
        // Drop the common input normalization and the two H factors of 1/sqrt(2).
        // Amplitudes are coefficients of 1, omega, omega^2, omega^3; omega^4=-1.
        let mut state = [[0i32; 4]; 64];
        for x in 0..8 {
            state[8 * x + x][0] = 1;
        }
        let mask = |wire: &Value| 4usize >> wire.as_u64().unwrap();
        for instruction in result["program"].as_array().unwrap() {
            let gate = instruction.as_object().unwrap();
            assert_eq!(gate.len(), 1);
            let (name, args) = gate.iter().next().unwrap();
            let before = state;
            for (i, amp) in state.iter_mut().enumerate() {
                match name.as_str() {
                    "CNOT" => {
                        if i & mask(&args[0]) != 0 {
                            *amp = before[i ^ mask(&args[1])];
                        }
                    }
                    "H" => {
                        let bit = mask(args);
                        let sign = if i & bit == 0 { 1 } else { -1 };
                        for (k, coeff) in amp.iter_mut().enumerate() {
                            *coeff = before[i & !bit][k] + sign * before[i | bit][k];
                        }
                    }
                    "T" | "TDG" => {
                        if i & mask(args) != 0 {
                            let [a, b, c, d] = before[i];
                            *amp = if name == "T" { [-d, a, b, c] } else { [b, c, d, -a] };
                        }
                    }
                    _ => panic!("unknown gate {name}"),
                }
            }
        }
        let mut expected = [[0; 4]; 64];
        for (x, y) in [0, 1, 2, 3, 4, 5, 7, 6].into_iter().enumerate() {
            expected[8 * x + y][0] = 2;
        }
        assert_eq!(state, expected);
    }
}
