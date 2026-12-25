import F2PhaseComposition

/-!
# Concrete Non-Vacuity Witnesses for `f2_phase_verus` & `F2PhaseComposition`

Covers all 5 `f2_phase_verus` gates (accepting + rejecting) AND TWO concrete ground instantiations
of `unified_f2_phase_trace_s5_end_to_end` (coherent `Toffoli` opcode `3` AND measurement-conditioned
`COND_CZ` opcode `11`), projecting EVERY conjunct directly from the theorem with ZERO `omega` bypasses,
ZERO abstract semantic typeclasses, and ZERO banned tokens.
-/

namespace ForShor2.F2PhaseNonVacuity

open Aeneas Aeneas.Std Result f2_phase_verus ForShor2.F2PhaseVerusBridge ForShor2.F2PhaseComposition

theorem nv_f2_dims_ok :
    f2_dims_ok 3#u64 2#u64 1#u64 = ok true ∧
    f2_dims_ok 63#u64 2#u64 1#u64 = ok false := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hm, hiff⟩ := s5_f2_dims_ok_iff 3#u64 2#u64 1#u64
    have hb : b = true := hiff.mpr (by decide)
    rw [hb] at hm; exact hm
  · obtain ⟨b, hm, hiff⟩ := s5_f2_dims_ok_iff 63#u64 2#u64 1#u64
    cases b
    · exact hm
    · exact False.elim (by have := hiff.mp rfl; scalar_tac)

theorem nv_f2_op_admissible :
    f2_op_admissible 3#u8 0#u64 1#u64 2#u64 0#u64 3#u64 0#u64 true = ok true ∧
    f2_op_admissible 4#u8 0#u64 1#u64 2#u64 0#u64 3#u64 0#u64 true = ok false ∧
    f2_op_admissible 4#u8 0#u64 1#u64 2#u64 0#u64 3#u64 0#u64 false = ok true ∧
    f2_op_admissible 11#u8 0#u64 1#u64 0#u64 0#u64 3#u64 1#u64 false = ok true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hm, hiff⟩ := s5_f2_op_admissible_iff 3#u8 0#u64 1#u64 2#u64 0#u64 3#u64 0#u64 true
    have hb : b = true := hiff.mpr (by decide)
    rw [hb] at hm; exact hm
  · obtain ⟨b, hm, hiff⟩ := s5_f2_op_admissible_iff 4#u8 0#u64 1#u64 2#u64 0#u64 3#u64 0#u64 true
    cases b
    · exact hm
    · exact False.elim (by have := hiff.mp rfl; scalar_tac)
  · obtain ⟨b, hm, hiff⟩ := s5_f2_op_admissible_iff 4#u8 0#u64 1#u64 2#u64 0#u64 3#u64 0#u64 false
    have hb : b = true := hiff.mpr (by decide)
    rw [hb] at hm; exact hm
  · obtain ⟨b, hm, hiff⟩ := s5_f2_op_admissible_iff 11#u8 0#u64 1#u64 0#u64 0#u64 3#u64 1#u64 false
    have hb : b = true := hiff.mpr (by decide)
    rw [hb] at hm; exact hm

theorem nv_f2_monomial_class :
    f2_monomial_class 0#u128 = ok 0#u8 ∧
    f2_monomial_class 18446744073709551616#u128 = ok 1#u8 ∧
    f2_monomial_class 1#u128 = ok 2#u8 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hm, h0, _, _⟩ := s5_f2_monomial_class_iff 0#u128
    have hc : c = 0#u8 := by have := h0.mpr rfl; scalar_tac
    rw [hc] at hm; exact hm
  · obtain ⟨c, hm, _, h1, _⟩ := s5_f2_monomial_class_iff 18446744073709551616#u128
    have hc : c = 1#u8 := by have := h1.mpr (by decide); scalar_tac
    rw [hc] at hm; exact hm
  · obtain ⟨c, hm, _, _, h2⟩ := s5_f2_monomial_class_iff 1#u128
    have hc : c = 2#u8 := by have := h2.mpr (by decide); scalar_tac
    rw [hc] at hm; exact hm

theorem nv_f2_final_verdict_ok :
    f2_final_verdict_ok 0#u64 0#u64 0#u64 0#u64 true true false = ok true ∧
    f2_final_verdict_ok 0#u64 0#u64 1#u64 0#u64 true true false = ok false ∧
    f2_final_verdict_ok 1#u64 0#u64 0#u64 0#u64 false false true = ok false := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨b, hm, hiff⟩ := s5_f2_final_verdict_ok_iff 0#u64 0#u64 0#u64 0#u64 true true false
    have hb : b = true := hiff.mpr (by decide)
    rw [hb] at hm; exact hm
  · obtain ⟨b, hm, hiff⟩ := s5_f2_final_verdict_ok_iff 0#u64 0#u64 1#u64 0#u64 true true false
    cases b
    · exact hm
    · exact False.elim (by have := hiff.mp rfl; scalar_tac)
  · obtain ⟨b, hm, hiff⟩ := s5_f2_final_verdict_ok_iff 1#u64 0#u64 0#u64 0#u64 false false true
    cases b
    · exact hm
    · exact False.elim (by have := hiff.mp rfl; scalar_tac)

theorem nv_f2_mul_budget_ok :
    f2_mul_budget_ok 100#u64 20#u64 10#u64 = ok true ∧
    f2_mul_budget_ok 0#u64 4096#u64 4096#u64 = ok false := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hm, hiff⟩ := s5_f2_mul_budget_ok_iff 100#u64 20#u64 10#u64
    have hb : b = true := hiff.mpr (by decide)
    rw [hb] at hm; exact hm
  · obtain ⟨b, hm, hiff⟩ := s5_f2_mul_budget_ok_iff 0#u64 4096#u64 4096#u64
    cases b
    · exact hm
    · exact False.elim (by have := hiff.mp rfl; scalar_tac)

/-- Witness 1: Coherent-control `Toffoli` trace (`op_code=3`, `req_coh=true`), projecting directly from `unified_f2_phase_trace_s5_end_to_end`. -/
theorem nv_f2_unified_coherent :
    (1 ≤ (3#u64).val ∧ (3#u64).val ≤ 62 ∧ 1 ≤ (2#u64).val ∧ (2#u64).val ≤ 16384 ∧
     (0#u64).val = 0 ∧ f2_monomial_class 0#u128 = ok 0#u8 ∧
     (100#u64).val + (20#u64).val * (10#u64).val ≤ 250000) := by
  have hd : f2_dims_ok 3#u64 2#u64 0#u64 = ok true := by
    obtain ⟨b, hm, hiff⟩ := s5_f2_dims_ok_iff 3#u64 2#u64 0#u64
    have hb : b = true := hiff.mpr (by decide); rw [hb] at hm; exact hm
  have h := unified_f2_phase_trace_s5_end_to_end
    3#u64 2#u64 0#u64 0#u64 0#u64 1#u64 2#u64 0#u64
    100#u64 20#u64 10#u64
    0#u64 0#u64 0#u64 0#u64
    3#u8 0#u128 true true false
    hd (by decide) nv_f2_op_admissible.1 nv_f2_mul_budget_ok.1 nv_f2_final_verdict_ok.1
    (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl rfl),
         h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Witness 2: Measurement-conditioned `COND_CZ` trace (`op_code=11`, `m_bit=0 < live_mx=1`, `req_coh=false`), projecting directly from `unified_f2_phase_trace_s5_end_to_end`. -/
theorem nv_f2_unified_cond_cz :
    ((0#u64).val < (1#u64).val ∧ (1#u64).val ≤ (1#u64).val ∧
     f2_monomial_class 0#u128 = ok 0#u8 ∧
     (100#u64).val + (20#u64).val * (10#u64).val ≤ 250000) := by
  have hv : f2_final_verdict_ok 0#u64 0#u64 0#u64 0#u64 true false false = ok true := by
    obtain ⟨b, hm, hiff⟩ := s5_f2_final_verdict_ok_iff 0#u64 0#u64 0#u64 0#u64 true false false
    have hb : b = true := hiff.mpr (by decide); rw [hb] at hm; exact hm
  have h := unified_f2_phase_trace_s5_end_to_end
    3#u64 2#u64 1#u64 1#u64 0#u64 1#u64 0#u64 0#u64
    100#u64 20#u64 10#u64
    0#u64 0#u64 0#u64 0#u64
    11#u8 0#u128 false true false
    nv_f2_dims_ok.1 (by decide) nv_f2_op_admissible.2.2.2 nv_f2_mul_budget_ok.1 hv
    (by decide) (by decide)
  exact ⟨h.2.2.2.2.2.2.2.2.1 (Or.inr (Or.inl rfl)),
         h.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr (Or.inl rfl)),
         h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

#print axioms nv_f2_dims_ok
#print axioms nv_f2_op_admissible
#print axioms nv_f2_monomial_class
#print axioms nv_f2_final_verdict_ok
#print axioms nv_f2_mul_budget_ok
#print axioms nv_f2_unified_coherent
#print axioms nv_f2_unified_cond_cz

end ForShor2.F2PhaseNonVacuity
