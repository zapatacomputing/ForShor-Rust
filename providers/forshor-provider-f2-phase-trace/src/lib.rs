//! Isolated Layer-2 Symbolic All-2^M F_2 Phase-Cancellation & Ancilla-Cleanliness Verifier
//! (`forshor.verify.f2_phase_trace/v1`, consumed by `comp_plan::verify_trace_cert`).
//!
//! Tracks exact canonical ANF polynomials over F_2[x_0..x_{n-1}, m_0..m_{M-1}] using compact
//! sorted `Vec<u128>` monomial bitmasks (`lo 64 = data vars x`, `hi 64 = MX outcome bits m`),
//! calls all 5 Verus functions of `f2_phase_verus` live (including cumulative quadratic-DoS
//! `f2_mul_budget_ok` with `F2_MAX_MUL_STEPS = 250_000`), physically expands measurement-based
//! `AND_DAGGER` as `MX + COND_CZ` (refused under coherent control), enforces exact
//! `data_qubits ⊔ ancilla_qubits == 0..num_qubits` partitioning, refuses `MX` on data qubits,
//! refuses `-I` global phase under coherent control, and unlocks `S5 (EXACT)` via Aeneas-extracted
//! `f2_phase_verus` + `rns_arith_s5_core::rns_assurance_ceiling_ok`.
//!
//! Zero sibling-provider deps, `#![forbid(unsafe_code)]`, 100% float-free, strict fail-closed parsing.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use f2_phase_verus::{
    f2_dims_ok, f2_final_verdict_ok, f2_monomial_class, f2_mul_budget_ok, f2_op_admissible,
    F2_MAX_MUL_STEPS, F2_MAX_SUPPORT, F2_OP_AND, F2_OP_AND_DAGGER, F2_OP_CCX, F2_OP_CCZ,
    F2_OP_COND_CZ, F2_OP_COND_PHASE_CONST, F2_OP_COND_Z, F2_OP_CX, F2_OP_CZ, F2_OP_MX,
    F2_OP_PHASE_CONST, F2_OP_X, F2_OP_Z,
};
use forshor_components::{TraceVerificationCert, TraceVerifierKind, TraceVerifierProvider};
use forshor_schema::{
    strict_opt_bool_or, strict_opt_schema, strict_opt_u64_vec, strict_parse_assurance,
    strict_reject_unknown_keys, strict_req_str, strict_req_u64, AssuranceGrade, Refusal,
    RefusalClass, F2_PHASE_TRACE_SCHEMA,
};
use rns_arith_s5_core::rns_assurance_ceiling_ok;
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};

pub struct StandardF2PhaseTraceVerifier;

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in d {
        out.push_str(&format!("{:02x}", b));
    }
    out
}

/// Sparse canonical ANF polynomial over F_2[x_0..x_61, m_0..m_63] stored as a strictly sorted `Vec<u128>`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct AnfPoly {
    terms: Vec<u128>,
}

impl AnfPoly {
    fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    fn one() -> Self {
        Self { terms: vec![0u128] }
    }

    fn var_x(idx: u64) -> Self {
        Self {
            terms: vec![1u128 << idx],
        }
    }

    fn var_m(idx: u64) -> Self {
        Self {
            terms: vec![1u128 << (64 + idx)],
        }
    }

    fn xor_in(&mut self, other: &Self) -> Result<(), Refusal> {
        if other.terms.is_empty() {
            return Ok(());
        }
        let mut out = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.terms.len() && j < other.terms.len() {
            let a = self.terms[i];
            let b = other.terms[j];
            if a < b {
                out.push(a);
                i += 1;
            } else if b < a {
                out.push(b);
                j += 1;
            } else {
                // a == b -> cancels mod 2
                i += 1;
                j += 1;
            }
        }
        out.extend_from_slice(&self.terms[i..]);
        out.extend_from_slice(&other.terms[j..]);
        if out.len() as u64 > F2_MAX_SUPPORT {
            return Err(Refusal::new(
                "E:f2-limit",
                RefusalClass::Limit,
                format!("ANF polynomial support exceeded F2_MAX_SUPPORT ({F2_MAX_SUPPORT})"),
            ));
        }
        self.terms = out;
        Ok(())
    }

    fn mul(&self, other: &Self, used_mul_steps: &mut u64) -> Result<Self, Refusal> {
        let l = self.terms.len() as u64;
        let r = other.terms.len() as u64;
        if !f2_mul_budget_ok(*used_mul_steps, l, r) {
            return Err(Refusal::new(
                "E:f2-limit",
                RefusalClass::Limit,
                format!(
                    "ANF multiplication work budget exceeded F2_MAX_MUL_STEPS ({F2_MAX_MUL_STEPS}): used={used_mul_steps}, lhs={l}, rhs={r}"
                ),
            ));
        }
        *used_mul_steps += l * r;
        if self.terms.is_empty() || other.terms.is_empty() {
            return Ok(Self::zero());
        }
        let mut raw = Vec::with_capacity((l * r) as usize);
        for &a in &self.terms {
            for &b in &other.terms {
                raw.push(a | b);
            }
        }
        raw.sort_unstable();
        let mut out = Vec::with_capacity(raw.len().min(F2_MAX_SUPPORT as usize + 1));
        let mut idx = 0usize;
        while idx < raw.len() {
            let val = raw[idx];
            let mut count = 1usize;
            while idx + count < raw.len() && raw[idx + count] == val {
                count += 1;
            }
            if count & 1 == 1 {
                out.push(val);
                if out.len() as u64 > F2_MAX_SUPPORT {
                    return Err(Refusal::new(
                        "E:f2-limit",
                        RefusalClass::Limit,
                        format!("ANF product support exceeded F2_MAX_SUPPORT ({F2_MAX_SUPPORT})"),
                    ));
                }
            }
            idx += count;
        }
        Ok(Self { terms: out })
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }
}

fn parse_op_code(op: &str) -> Result<u8, Refusal> {
    match op {
        "X" => Ok(F2_OP_X),
        "CX" => Ok(F2_OP_CX),
        "CCX" => Ok(F2_OP_CCX),
        "AND" => Ok(F2_OP_AND),
        "AND_DAGGER" => Ok(F2_OP_AND_DAGGER),
        "Z" => Ok(F2_OP_Z),
        "CZ" => Ok(F2_OP_CZ),
        "CCZ" => Ok(F2_OP_CCZ),
        "PHASE_CONST" => Ok(F2_OP_PHASE_CONST),
        "MX" => Ok(F2_OP_MX),
        "COND_Z" => Ok(F2_OP_COND_Z),
        "COND_CZ" => Ok(F2_OP_COND_CZ),
        "COND_PHASE_CONST" => Ok(F2_OP_COND_PHASE_CONST),
        other => Err(Refusal::new(
            "E:f2-phase-residual",
            RefusalClass::Rejection,
            format!("unknown F2 trace op `{other}`"),
        )),
    }
}

fn parse_strict_op_operands(
    op_obj: &Map<String, Value>,
    op_code: u8,
    live_mx: u64,
    ctx: &str,
) -> Result<(u64, u64, u64, u64), Refusal> {
    match op_code {
        F2_OP_X | F2_OP_Z => {
            strict_reject_unknown_keys(op_obj, &["op", "q0"], ctx)?;
            Ok((strict_req_u64(op_obj, "q0", ctx)?, 0, 0, 0))
        }
        F2_OP_CX | F2_OP_CZ => {
            strict_reject_unknown_keys(op_obj, &["op", "q0", "q1"], ctx)?;
            Ok((
                strict_req_u64(op_obj, "q0", ctx)?,
                strict_req_u64(op_obj, "q1", ctx)?,
                0,
                0,
            ))
        }
        F2_OP_CCX | F2_OP_AND | F2_OP_CCZ => {
            strict_reject_unknown_keys(op_obj, &["op", "q0", "q1", "q2"], ctx)?;
            Ok((
                strict_req_u64(op_obj, "q0", ctx)?,
                strict_req_u64(op_obj, "q1", ctx)?,
                strict_req_u64(op_obj, "q2", ctx)?,
                0,
            ))
        }
        F2_OP_AND_DAGGER => {
            strict_reject_unknown_keys(op_obj, &["op", "q0", "q1", "q2"], ctx)?;
            Ok((
                strict_req_u64(op_obj, "q0", ctx)?,
                strict_req_u64(op_obj, "q1", ctx)?,
                strict_req_u64(op_obj, "q2", ctx)?,
                live_mx,
            ))
        }
        F2_OP_PHASE_CONST => {
            strict_reject_unknown_keys(op_obj, &["op"], ctx)?;
            Ok((0, 0, 0, 0))
        }
        F2_OP_MX => {
            strict_reject_unknown_keys(op_obj, &["op", "q0"], ctx)?;
            Ok((strict_req_u64(op_obj, "q0", ctx)?, 0, 0, live_mx))
        }
        F2_OP_COND_Z => {
            strict_reject_unknown_keys(op_obj, &["op", "q0", "m"], ctx)?;
            Ok((
                strict_req_u64(op_obj, "q0", ctx)?,
                0,
                0,
                strict_req_u64(op_obj, "m", ctx)?,
            ))
        }
        F2_OP_COND_CZ => {
            strict_reject_unknown_keys(op_obj, &["op", "q0", "q1", "m"], ctx)?;
            Ok((
                strict_req_u64(op_obj, "q0", ctx)?,
                strict_req_u64(op_obj, "q1", ctx)?,
                0,
                strict_req_u64(op_obj, "m", ctx)?,
            ))
        }
        F2_OP_COND_PHASE_CONST => {
            strict_reject_unknown_keys(op_obj, &["op", "m"], ctx)?;
            Ok((0, 0, 0, strict_req_u64(op_obj, "m", ctx)?))
        }
        _ => unreachable!(),
    }
}

impl StandardF2PhaseTraceVerifier {
    pub fn provider_id(&self) -> &'static str {
        "forshor/f2-phase-trace@2.0.0"
    }

    pub fn verify_f2_trace(&self, data: &Value) -> Result<Value, Refusal> {
        const CTX: &str = "f2_trace";
        let obj = data.as_object().ok_or_else(|| {
            Refusal::new("E:parse-type-error", RefusalClass::Rejection, "object required")
        })?;
        strict_reject_unknown_keys(
            obj,
            &[
                "board",
                "schema",
                "num_qubits",
                "data_qubits",
                "ancilla_qubits",
                "require_coherent_control",
                "require_exact_global_phase",
                "allow_branch_const",
                "ops",
                "claimed_assurance",
            ],
            CTX,
        )?;
        strict_opt_schema(obj, F2_PHASE_TRACE_SCHEMA, CTX)?;
        let num_qubits = strict_req_u64(obj, "num_qubits", CTX)?;
        let ops = obj
            .get("ops")
            .ok_or_else(|| {
                Refusal::new("E:parse-missing-field", RefusalClass::Rejection, "missing array `ops`")
            })?
            .as_array()
            .ok_or_else(|| {
                Refusal::new("E:parse-type-error", RefusalClass::Rejection, "`ops` must be an array")
            })?;

        // Count BOTH `MX` and measurement-based `AND_DAGGER` against `F2_MAX_MX = 64`!
        let mx_total: u64 = ops
            .iter()
            .filter(|item| {
                matches!(
                    item.get("op").and_then(Value::as_str),
                    Some("MX") | Some("AND_DAGGER")
                )
            })
            .count() as u64;

        if !f2_dims_ok(num_qubits, ops.len() as u64, mx_total) {
            return Err(Refusal::new(
                "E:f2-limit",
                RefusalClass::Limit,
                format!(
                    "F2 phase trace dimensions out of verified bounds (1<=qubits<=62, 1<=ops<=16384, mx+and_dagger<=64; got q={num_qubits}, ops={}, mx={mx_total})",
                    ops.len()
                ),
            ));
        }

        let req_coh = strict_opt_bool_or(obj, "require_coherent_control", false, CTX)?;
        let req_exact_gp = strict_opt_bool_or(obj, "require_exact_global_phase", true, CTX)?;
        let allow_branch_const = strict_opt_bool_or(obj, "allow_branch_const", false, CTX)?;

        let claimed = strict_parse_assurance(obj, AssuranceGrade::S5, CTX)?;
        if !rns_assurance_ceiling_ok(claimed.rank(), false, false, false, false) {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                format!(
                    "f2 phase trace claimed assurance {} exceeds S5 ceiling",
                    claimed.as_str()
                ),
            ));
        }

        let anc_opt = strict_opt_u64_vec(obj, "ancilla_qubits", CTX)?;
        let data_opt = strict_opt_u64_vec(obj, "data_qubits", CTX)?;

        let mut anc_set: BTreeSet<u64> = BTreeSet::new();
        if let Some(arr) = anc_opt {
            for q in arr {
                if q >= num_qubits || !anc_set.insert(q) {
                    return Err(Refusal::new(
                        "E:f2-phase-residual",
                        RefusalClass::Rejection,
                        format!("invalid or duplicate ancilla qubit {q} (num_qubits={num_qubits})"),
                    ));
                }
            }
        }
        let mut data_set: BTreeSet<u64> = BTreeSet::new();
        if let Some(arr) = data_opt {
            for q in arr {
                if q >= num_qubits || anc_set.contains(&q) || !data_set.insert(q) {
                    return Err(Refusal::new(
                        "E:f2-phase-residual",
                        RefusalClass::Rejection,
                        format!("invalid, duplicate, or colliding data qubit {q}"),
                    ));
                }
            }
            if (data_set.len() + anc_set.len()) as u64 != num_qubits {
                return Err(Refusal::new(
                    "E:f2-phase-residual",
                    RefusalClass::Rejection,
                    format!(
                        "data_qubits ({}) + ancilla_qubits ({}) must exactly partition 0..{num_qubits}",
                        data_set.len(),
                        anc_set.len()
                    ),
                ));
            }
        } else {
            for q in 0..num_qubits {
                if !anc_set.contains(&q) {
                    data_set.insert(q);
                }
            }
        }

        let mut wire_polys: Vec<AnfPoly> = (0..num_qubits)
            .map(|q| {
                if anc_set.contains(&q) {
                    AnfPoly::zero()
                } else {
                    AnfPoly::var_x(q)
                }
            })
            .collect();
        let mut phase_poly = AnfPoly::zero();
        let mut live_mx: u64 = 0;
        let mut used_mul_steps: u64 = 0;
        let mut and_count: u64 = 0;
        let mut c1q: u64 = 0;
        let mut c2q: u64 = 0;

        for (idx, item) in ops.iter().enumerate() {
            let op_ctx = format!("f2_trace.ops[{idx}]");
            let op_obj = item.as_object().ok_or_else(|| {
                Refusal::new("E:parse-type-error", RefusalClass::Rejection, format!("{op_ctx} must be object"))
            })?;
            let op_name = strict_req_str(op_obj, "op", &op_ctx)?;
            let op_code = parse_op_code(op_name)?;
            let (q0, q1, q2, m_bit) = parse_strict_op_operands(op_obj, op_code, live_mx, &op_ctx)?;

            if !f2_op_admissible(op_code, q0, q1, q2, m_bit, num_qubits, live_mx, req_coh) {
                let is_mx_coh = req_coh
                    && matches!(
                        op_code,
                        F2_OP_AND_DAGGER
                            | F2_OP_MX
                            | F2_OP_COND_Z
                            | F2_OP_COND_CZ
                            | F2_OP_COND_PHASE_CONST
                    );
                return Err(Refusal::new(
                    if is_mx_coh { "E:compat-coherent-control" } else { "E:f2-phase-residual" },
                    RefusalClass::Rejection,
                    format!("{op_ctx} `{op_name}` rejected by Verus f2_phase_verus::f2_op_admissible"),
                ));
            }

            match op_code {
                F2_OP_X => {
                    wire_polys[q0 as usize].xor_in(&AnfPoly::one())?;
                    c1q += 1;
                }
                F2_OP_CX => {
                    let src = wire_polys[q0 as usize].clone();
                    wire_polys[q1 as usize].xor_in(&src)?;
                    c2q += 1;
                }
                F2_OP_CCX | F2_OP_AND => {
                    if op_code == F2_OP_AND && (!anc_set.contains(&q2) || !wire_polys[q2 as usize].is_zero()) {
                        return Err(Refusal::new(
                            "E:f2-phase-residual",
                            RefusalClass::Rejection,
                            format!("{op_ctx} AND target qubit {q2} must be a clean |0> ancilla"),
                        ));
                    }
                    let prod = wire_polys[q0 as usize].mul(&wire_polys[q1 as usize], &mut used_mul_steps)?;
                    wire_polys[q2 as usize].xor_in(&prod)?;
                    and_count += 1;
                }
                F2_OP_AND_DAGGER => {
                    if !anc_set.contains(&q2) {
                        return Err(Refusal::new(
                            "E:f2-phase-residual",
                            RefusalClass::Rejection,
                            format!("{op_ctx} AND_DAGGER target qubit {q2} is a data qubit, not an ancilla"),
                        ));
                    }
                    let m_poly = AnfPoly::var_m(live_mx);
                    let kicked = m_poly.mul(&wire_polys[q2 as usize], &mut used_mul_steps)?;
                    phase_poly.xor_in(&kicked)?;
                    wire_polys[q2 as usize] = AnfPoly::zero();
                    let prod = wire_polys[q0 as usize].mul(&wire_polys[q1 as usize], &mut used_mul_steps)?;
                    let corr = m_poly.mul(&prod, &mut used_mul_steps)?;
                    phase_poly.xor_in(&corr)?;
                    live_mx += 1;
                    c1q += 1;
                    c2q += 1;
                }
                F2_OP_Z => {
                    phase_poly.xor_in(&wire_polys[q0 as usize])?;
                    c1q += 1;
                }
                F2_OP_CZ => {
                    let prod = wire_polys[q0 as usize].mul(&wire_polys[q1 as usize], &mut used_mul_steps)?;
                    phase_poly.xor_in(&prod)?;
                    c2q += 1;
                }
                F2_OP_CCZ => {
                    let p01 = wire_polys[q0 as usize].mul(&wire_polys[q1 as usize], &mut used_mul_steps)?;
                    let p012 = p01.mul(&wire_polys[q2 as usize], &mut used_mul_steps)?;
                    phase_poly.xor_in(&p012)?;
                    and_count += 1;
                }
                F2_OP_PHASE_CONST => {
                    phase_poly.xor_in(&AnfPoly::one())?;
                }
                F2_OP_MX => {
                    if !anc_set.contains(&q0) {
                        return Err(Refusal::new(
                            "E:f2-phase-residual",
                            RefusalClass::Rejection,
                            format!("{op_ctx} MX applied to data qubit {q0} (only ancilla_qubits may be measured)"),
                        ));
                    }
                    let m_poly = AnfPoly::var_m(live_mx);
                    let kicked = m_poly.mul(&wire_polys[q0 as usize], &mut used_mul_steps)?;
                    phase_poly.xor_in(&kicked)?;
                    wire_polys[q0 as usize] = AnfPoly::zero();
                    live_mx += 1;
                    c1q += 1;
                }
                F2_OP_COND_Z => {
                    let m_poly = AnfPoly::var_m(m_bit);
                    let term = m_poly.mul(&wire_polys[q0 as usize], &mut used_mul_steps)?;
                    phase_poly.xor_in(&term)?;
                    c1q += 1;
                }
                F2_OP_COND_CZ => {
                    let m_poly = AnfPoly::var_m(m_bit);
                    let prod = wire_polys[q0 as usize].mul(&wire_polys[q1 as usize], &mut used_mul_steps)?;
                    let term = m_poly.mul(&prod, &mut used_mul_steps)?;
                    phase_poly.xor_in(&term)?;
                    c2q += 1;
                }
                F2_OP_COND_PHASE_CONST => {
                    let m_poly = AnfPoly::var_m(m_bit);
                    phase_poly.xor_in(&m_poly)?;
                }
                _ => unreachable!(),
            }
        }

        let mut dirty_ancillas: Vec<u64> = Vec::new();
        for &a in &anc_set {
            if !wire_polys[a as usize].is_zero() {
                dirty_ancillas.push(a);
            }
        }
        let mut const_terms: u64 = 0;
        let mut branch_const_terms: u64 = 0;
        let mut data_dep_terms: u64 = 0;
        for &mask in &phase_poly.terms {
            match f2_monomial_class(mask) {
                0 => const_terms += 1,
                1 => branch_const_terms += 1,
                _ => data_dep_terms += 1,
            }
        }

        let verdict_ok = f2_final_verdict_ok(
            dirty_ancillas.len() as u64,
            data_dep_terms,
            const_terms,
            branch_const_terms,
            req_exact_gp,
            req_coh,
            allow_branch_const,
        );
        if !verdict_ok {
            return Err(Refusal::new(
                "E:f2-phase-residual",
                RefusalClass::Rejection,
                format!(
                    "symbolic all-2^M F_2 verification failed: dirty_ancillas={dirty_ancillas:?}, data_dep_terms={data_dep_terms}, const_terms={const_terms}, branch_const_terms={branch_const_terms}, req_coh={req_coh}"
                ),
            ));
        }

        let ops_sha256 = sha256_hex(&serde_json::to_vec(ops).expect("ops serialize"));
        let gp_exact = const_terms == 0 && branch_const_terms == 0;
        let coh_compat = live_mx == 0 && gp_exact;
        Ok(json!({
            "ok": true,
            "schema": F2_PHASE_TRACE_SCHEMA,
            "state": "verified",
            "verified": true,
            "residual_support_empty": phase_poly.terms.is_empty(),
            "coherent_control_compatible": coh_compat,
            "global_phase_exact": gp_exact,
            "dirty_ancillas": dirty_ancillas,
            "data_dep_terms": data_dep_terms,
            "const_terms": const_terms,
            "branch_const_terms": branch_const_terms,
            "num_qubits": num_qubits,
            "data_qubits_count": data_set.len(),
            "ancilla_qubits_count": anc_set.len(),
            "mx_measurements": live_mx,
            "mul_steps_used": used_mul_steps,
            "and_count": and_count,
            "clifford_1q": c1q,
            "clifford_2q": c2q,
            "ops_sha256": ops_sha256,
            "assurance_grade": claimed.as_str(),
            "max_assurance": "S5",
            "used_fallback": false,
            "cost_basis": "EXACT",
            "c_post": "UNPRICED",
        }))
    }
}

impl TraceVerifierProvider for StandardF2PhaseTraceVerifier {
    fn trace_kind(&self) -> TraceVerifierKind {
        TraceVerifierKind::F2PhaseTrace
    }

    fn verify_trace_cert(&self, data: &Value) -> Result<TraceVerificationCert, Refusal> {
        let rep = self.verify_f2_trace(data)?;
        let grade = match rep["assurance_grade"].as_str().unwrap_or("S2") {
            "S0" => AssuranceGrade::S0,
            "S1" => AssuranceGrade::S1,
            "S2" => AssuranceGrade::S2,
            "S3" => AssuranceGrade::S3,
            "S4" => AssuranceGrade::S4,
            "S5" => AssuranceGrade::S5,
            _ => AssuranceGrade::S2,
        };
        Ok(TraceVerificationCert {
            kind: TraceVerifierKind::F2PhaseTrace,
            provider_id: self.provider_id().to_string(),
            verified: rep["verified"].as_bool().unwrap_or(false),
            ops_sha256: rep["ops_sha256"].as_str().unwrap_or("").to_string(),
            coherent_control_compatible: rep["coherent_control_compatible"].as_bool().unwrap_or(false),
            global_phase_exact: rep["global_phase_exact"].as_bool().unwrap_or(false),
            assurance_grade: grade,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn f2_dos_and_dagger_and_const_phase_blocked() {
        let v = StandardF2PhaseTraceVerifier;
        // (1) AND_DAGGER under coherent control MUST fail with E:compat-coherent-control!
        let r = v.verify_f2_trace(&json!({
            "num_qubits": 3,
            "data_qubits": [0, 1],
            "ancilla_qubits": [2],
            "require_coherent_control": true,
            "ops": [{"op": "AND", "q0": 0, "q1": 1, "q2": 2}, {"op": "AND_DAGGER", "q0": 0, "q1": 1, "q2": 2}]
        }));
        assert_eq!(r.unwrap_err().code, "E:compat-coherent-control");

        // (2) -I global phase under coherent control even with require_exact_global_phase=false MUST fail!
        let r2 = v.verify_f2_trace(&json!({
            "num_qubits": 2,
            "data_qubits": [0],
            "ancilla_qubits": [1],
            "require_coherent_control": true,
            "require_exact_global_phase": false,
            "ops": [{"op": "PHASE_CONST"}]
        }));
        assert_eq!(r2.unwrap_err().code, "E:f2-phase-residual");

        // (3) Forged AND_DAGGER on non-product ancilla MUST leave residual phase and fail!
        let r3 = v.verify_f2_trace(&json!({
            "num_qubits": 3,
            "data_qubits": [0, 1],
            "ancilla_qubits": [2],
            "ops": [
                {"op": "CX", "q0": 0, "q1": 2},
                {"op": "AND_DAGGER", "q0": 0, "q1": 1, "q2": 2}
            ]
        }));
        assert_eq!(r3.unwrap_err().code, "E:f2-phase-residual");

        // (4) Clean AND + AND_DAGGER + TraceVerifierProvider::verify_trace_cert succeeds at S5!
        let cert = v.verify_trace_cert(&json!({
            "num_qubits": 3,
            "data_qubits": [0, 1],
            "ancilla_qubits": [2],
            "require_coherent_control": false,
            "claimed_assurance": "S5",
            "ops": [{"op": "AND", "q0": 0, "q1": 1, "q2": 2}, {"op": "AND_DAGGER", "q0": 0, "q1": 1, "q2": 2}]
        })).unwrap();
        assert!(cert.verified);
        assert!(cert.global_phase_exact);
        assert_eq!(cert.assurance_grade, AssuranceGrade::S5);
    }
}
