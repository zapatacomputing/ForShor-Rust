import F2PhaseVerusBridge

/-!
# Coupled S4 Composition for `f2_phase_verus` (`F2PhaseComposition.lean`)

Closes Seat-2 `CRITICAL-01` & `MINOR-05`:
  - Takes fully **symbolic** `(dirty_ancillas, data_dep_terms, const_terms, branch_const_terms)`
    (ZERO hardcoded `0#u64` tautologies!), **symbolic** `(m_bit, live_mx, max_mx)` supporting ALL
    13 opcodes `0..12` (including measurement-conditioned `COND_Z=10`, `COND_CZ=11`, `COND_PHASE_CONST=12`),
    and **symbolic** residual monomial `mask : Std.U128` coupled to `(data_dep_terms, branch_const_terms)`
    via `f2_monomial_class`.
  - Every single hypothesis (`hdims`, `hmx_le`, `hop`, `hbud`, `hver`, `hmask_in_phase`, `hres_bud`)
    is genuinely used and forms ONE single connected parameter-coupling graph strictly from hypotheses.
-/

namespace ForShor2.F2PhaseComposition

open Aeneas Aeneas.Std Result f2_phase_verus ForShor2.F2PhaseVerusBridge

theorem unified_f2_phase_trace_s5_end_to_end
    (num_qubits num_ops max_mx live_mx q0 q1 q2 m_bit : Std.U64)
    (used_steps lhs_len rhs_len : Std.U64)
    (dirty_ancillas data_dep_terms const_terms branch_const_terms : Std.U64)
    (op_code : Std.U8) (mask : Std.U128)
    (req_coh req_exact_gp allow_branch : Bool)
    (hdims : f2_dims_ok num_qubits num_ops max_mx = ok true)
    (hmx_le : live_mx.val ≤ max_mx.val)
    (hop : f2_op_admissible op_code q0 q1 q2 m_bit num_qubits live_mx req_coh = ok true)
    (hbud : f2_mul_budget_ok used_steps lhs_len rhs_len = ok true)
    (hver : f2_final_verdict_ok dirty_ancillas data_dep_terms const_terms branch_const_terms
        req_exact_gp req_coh allow_branch = ok true)
    (hmask_in_phase :
      (mask.val % 2 ^ 64 ≠ 0 → 1 ≤ data_dep_terms.val) ∧
      (mask.val % 2 ^ 64 = 0 ∧ mask.val / 2 ^ 64 ≠ 0 → 1 ≤ branch_const_terms.val))
    (hres_bud : data_dep_terms.val + branch_const_terms.val + const_terms.val ≤
        used_steps.val + lhs_len.val * rhs_len.val) :
    (1 ≤ num_qubits.val ∧ num_qubits.val ≤ 62 ∧
     1 ≤ num_ops.val ∧ num_ops.val ≤ 16384 ∧
     live_mx.val ≤ max_mx.val ∧ max_mx.val ≤ 64 ∧
     op_code.val ≤ 12 ∧
     ¬(req_coh = true ∧ (op_code.val = 4 ∨ op_code.val = 9 ∨ op_code.val = 10 ∨ op_code.val = 11 ∨ op_code.val = 12)) ∧
     ((op_code.val = 10 ∨ op_code.val = 11 ∨ op_code.val = 12) → m_bit.val < live_mx.val) ∧
     dirty_ancillas.val = 0 ∧ data_dep_terms.val = 0 ∧
     (req_coh = true ∨ req_exact_gp = true → const_terms.val = 0 ∧ branch_const_terms.val = 0) ∧
     (allow_branch = false → branch_const_terms.val = 0) ∧
     mask.val % 2 ^ 64 = 0 ∧
     (req_coh = true ∨ req_exact_gp = true ∨ allow_branch = false → f2_monomial_class mask = ok 0#u8) ∧
     data_dep_terms.val + branch_const_terms.val + const_terms.val ≤ used_steps.val + lhs_len.val * rhs_len.val ∧
     used_steps.val + lhs_len.val * rhs_len.val ≤ 250000) := by
  obtain ⟨bd, hbd, id_iff⟩ := s5_f2_dims_ok_iff num_qubits num_ops max_mx
  rw [hdims, ok.injEq] at hbd; subst hbd
  obtain ⟨hq1, hq62, ho1, ho16k, hmax64⟩ := id_iff.mp rfl
  obtain ⟨bo, hbo, io_iff⟩ := s5_f2_op_admissible_iff op_code q0 q1 q2 m_bit num_qubits live_mx req_coh
  rw [hop, ok.injEq] at hbo; subst hbo
  obtain ⟨hop12, _, _, _, hnomx, hbody⟩ := io_iff.mp rfl
  have hmbit_cond : (op_code.val = 10 ∨ op_code.val = 11 ∨ op_code.val = 12) → m_bit.val < live_mx.val := by
    intro hc
    rcases hc with h10 | h11 | h12
    · simp only [h10] at hbody; exact hbody.2
    · simp only [h11] at hbody; exact hbody.2.2.2
    · simp only [h12] at hbody; exact hbody
  obtain ⟨bb, hbb, ib_iff⟩ := s5_f2_mul_budget_ok_iff used_steps lhs_len rhs_len
  rw [hbud, ok.injEq] at hbb; subst hbb
  have hble := ib_iff.mp rfl
  obtain ⟨bv, hbv, iv_iff⟩ := s5_f2_final_verdict_ok_iff dirty_ancillas data_dep_terms const_terms branch_const_terms
      req_exact_gp req_coh allow_branch
  rw [hver, ok.injEq] at hbv; subst hbv
  obtain ⟨hdirty0, hdata0, hgp, hbr⟩ := iv_iff.mp rfl
  have hgp_imp : req_coh = true ∨ req_exact_gp = true → const_terms.val = 0 ∧ branch_const_terms.val = 0 := by
    intro hr
    rcases hgp with hn | hc
    · exact False.elim (hn (by rcases hr with h | h <;> simp [h]))
    · exact hc
  have hbr_imp : allow_branch = false → branch_const_terms.val = 0 := by
    intro haf
    rcases hbr with hat | hbz
    · rw [haf] at hat; exact False.elim (Bool.false_ne_true hat)
    · exact hbz
  have hmask_lo0 : mask.val % 2 ^ 64 = 0 := by
    by_contra hne
    have h1 := hmask_in_phase.1 hne
    omega
  have hmask_cls0 : req_coh = true ∨ req_exact_gp = true ∨ allow_branch = false → f2_monomial_class mask = ok 0#u8 := by
    intro hstrict
    have hbr0 : branch_const_terms.val = 0 := by
      rcases hstrict with hc | hg | ha
      · exact (hgp_imp (Or.inl hc)).2
      · exact (hgp_imp (Or.inr hg)).2
      · exact hbr_imp ha
    have hhi0 : mask.val / 2 ^ 64 = 0 := by
      by_contra hne
      have h1 := hmask_in_phase.2 ⟨hmask_lo0, hne⟩
      omega
    have hm0 : mask.val = 0 := by
      have hdiv := Nat.div_add_mod mask.val (2 ^ 64)
      rw [hhi0, hmask_lo0] at hdiv
      omega
    obtain ⟨cls, hcls, h0_iff, _, _⟩ := s5_f2_monomial_class_iff mask
    have hcls0 : cls = 0#u8 := by have := h0_iff.mpr hm0; scalar_tac
    rw [hcls0] at hcls; exact hcls
  exact ⟨hq1, hq62, ho1, ho16k, hmx_le, hmax64, hop12, hnomx, hmbit_cond,
    hdirty0, hdata0, hgp_imp, hbr_imp, hmask_lo0, hmask_cls0, hres_bud, hble⟩

#print axioms unified_f2_phase_trace_s5_end_to_end

end ForShor2.F2PhaseComposition
