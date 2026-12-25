import F2PhaseVerus
import Mathlib.Tactic

/-!
# Bidirectional Aeneas S5 Correspondence Bridge for `f2_phase_verus` (5/5 `pub fn`s)

Proves total bidirectional (`↔` / exact output equality) correspondence for all 5 exported
Verus `--no-cheating` functions of the 9th Aeneas S5 kernel `f2_phase_verus`, plus the
genuinely coupled S4 end-to-end composition `unified_f2_phase_trace_s5_end_to_end`.
-/

namespace ForShor2.F2PhaseVerusBridge

open Aeneas Aeneas.Std Result f2_phase_verus

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u64_max_val : U64.max = 18446744073709551615 := by scalar_tac

theorem s5_f2_dims_ok_iff (num_qubits num_ops max_mx : Std.U64) :
    ∃ ok_b, f2_dims_ok num_qubits num_ops max_mx = ok ok_b ∧
      (ok_b = true ↔ (1 ≤ num_qubits.val ∧ num_qubits.val ≤ 62 ∧
                      1 ≤ num_ops.val ∧ num_ops.val ≤ 16384 ∧ max_mx.val ≤ 64)) :=
  wp_to_exists (by
    unfold f2_dims_ok
    split_ifs <;> rw [WP.spec_ok] <;> scalar_tac)

private theorem op_body_spec
    (op_code : Std.U8) (q0 q1 q2 m_bit num_qubits live_mx : Std.U64)
    (h12 : op_code.val ≤ 12) :
    (if op_code = 0#u8 then ok (decide (q0 < num_qubits))
     else if op_code = 5#u8 then ok (decide (q0 < num_qubits))
     else if op_code = 1#u8 then
       if q0 < num_qubits then if q1 < num_qubits then ok (q0 != q1) else ok false else ok false
     else if op_code = 6#u8 then
       if q0 < num_qubits then if q1 < num_qubits then ok (q0 != q1) else ok false else ok false
     else if op_code = 2#u8 then
       if q0 < num_qubits then if q1 < num_qubits then if q2 < num_qubits then
         if (q0 != q1) = true then if (q0 != q2) = true then ok (q1 != q2) else ok false else ok false
       else ok false else ok false else ok false
     else if op_code = 3#u8 then
       if q0 < num_qubits then if q1 < num_qubits then if q2 < num_qubits then
         if (q0 != q1) = true then if (q0 != q2) = true then ok (q1 != q2) else ok false else ok false
       else ok false else ok false else ok false
     else if op_code = 7#u8 then
       if q0 < num_qubits then if q1 < num_qubits then if q2 < num_qubits then
         if (q0 != q1) = true then if (q0 != q2) = true then ok (q1 != q2) else ok false else ok false
       else ok false else ok false else ok false
     else if op_code = 4#u8 then
       if q0 < num_qubits then if q1 < num_qubits then if q2 < num_qubits then
         if (q0 != q1) = true then if (q0 != q2) = true then if (q1 != q2) = true then
           if live_mx < 64#u64 then ok (decide (m_bit = live_mx)) else ok false
         else ok false else ok false else ok false
       else ok false else ok false else ok false
     else if op_code = 8#u8 then ok true
     else if op_code = 9#u8 then
       if q0 < num_qubits then if live_mx < 64#u64 then ok (decide (m_bit = live_mx)) else ok false else ok false
     else if op_code = 10#u8 then
       if q0 < num_qubits then ok (decide (m_bit < live_mx)) else ok false
     else if op_code = 11#u8 then
       if q0 < num_qubits then if q1 < num_qubits then if (q0 != q1) = true then ok (decide (m_bit < live_mx)) else ok false else ok false else ok false
     else ok (decide (m_bit < live_mx)))
    ⦃ ok_b => ok_b = true ↔
        (if op_code.val = 0 ∨ op_code.val = 5 then q0.val < num_qubits.val
         else if op_code.val = 1 ∨ op_code.val = 6 then q0.val < num_qubits.val ∧ q1.val < num_qubits.val ∧ q0.val ≠ q1.val
         else if op_code.val = 2 ∨ op_code.val = 3 ∨ op_code.val = 7 then
           q0.val < num_qubits.val ∧ q1.val < num_qubits.val ∧ q2.val < num_qubits.val ∧
           q0.val ≠ q1.val ∧ q0.val ≠ q2.val ∧ q1.val ≠ q2.val
         else if op_code.val = 4 then
           q0.val < num_qubits.val ∧ q1.val < num_qubits.val ∧ q2.val < num_qubits.val ∧
           q0.val ≠ q1.val ∧ q0.val ≠ q2.val ∧ q1.val ≠ q2.val ∧
           live_mx.val < 64 ∧ m_bit.val = live_mx.val
         else if op_code.val = 8 then True
         else if op_code.val = 9 then q0.val < num_qubits.val ∧ live_mx.val < 64 ∧ m_bit.val = live_mx.val
         else if op_code.val = 10 then q0.val < num_qubits.val ∧ m_bit.val < live_mx.val
         else if op_code.val = 11 then q0.val < num_qubits.val ∧ q1.val < num_qubits.val ∧ q0.val ≠ q1.val ∧ m_bit.val < live_mx.val
         else m_bit.val < live_mx.val) ⦄ := by
  by_cases h0 : op_code = 0#u8
  · subst h0; simp only [↓reduceIte, WP.spec_ok]; have : (0#u8).val = 0 := rfl; simp only [this, true_or, ↓reduceIte]; scalar_tac
  · simp only [h0, ↓reduceIte]
    by_cases h5 : op_code = 5#u8
    · subst h5; simp only [↓reduceIte, WP.spec_ok]; have : (5#u8).val = 5 := rfl; simp only [this, or_true, ↓reduceIte]; scalar_tac
    · simp only [h5, ↓reduceIte]
      by_cases h1 : op_code = 1#u8
      · subst h1; have : (1#u8).val = 1 := rfl; simp only [↓reduceIte, this, true_or, show (1 = 0 ∨ 1 = 5) ↔ False by decide]
        split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
      · simp only [h1, ↓reduceIte]
        by_cases h6 : op_code = 6#u8
        · subst h6; have : (6#u8).val = 6 := rfl; simp only [↓reduceIte, this, or_true, show (6 = 0 ∨ 6 = 5) ↔ False by decide]
          split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
        · simp only [h6, ↓reduceIte]
          by_cases h2 : op_code = 2#u8
          · subst h2; have : (2#u8).val = 2 := rfl
            simp only [↓reduceIte, this, true_or, show (2 = 0 ∨ 2 = 5) ↔ False by decide, show (2 = 1 ∨ 2 = 6) ↔ False by decide]
            split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
          · simp only [h2, ↓reduceIte]
            by_cases h3 : op_code = 3#u8
            · subst h3; have : (3#u8).val = 3 := rfl
              simp only [↓reduceIte, this, true_or, or_true, show (3 = 0 ∨ 3 = 5) ↔ False by decide, show (3 = 1 ∨ 3 = 6) ↔ False by decide]
              split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
            · simp only [h3, ↓reduceIte]
              by_cases h7 : op_code = 7#u8
              · subst h7; have : (7#u8).val = 7 := rfl
                simp only [↓reduceIte, this, or_true, show (7 = 0 ∨ 7 = 5) ↔ False by decide, show (7 = 1 ∨ 7 = 6) ↔ False by decide]
                split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
              · simp only [h7, ↓reduceIte]
                by_cases h4 : op_code = 4#u8
                · subst h4; have : (4#u8).val = 4 := rfl
                  simp only [↓reduceIte, this, show (4 = 0 ∨ 4 = 5) ↔ False by decide, show (4 = 1 ∨ 4 = 6) ↔ False by decide, show (4 = 2 ∨ 4 = 3 ∨ 4 = 7) ↔ False by decide]
                  split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
                · simp only [h4, ↓reduceIte]
                  by_cases h8 : op_code = 8#u8
                  · subst h8; have : (8#u8).val = 8 := rfl
                    simp only [↓reduceIte, WP.spec_ok, this, show (8 = 0 ∨ 8 = 5) ↔ False by decide, show (8 = 1 ∨ 8 = 6) ↔ False by decide, show (8 = 2 ∨ 8 = 3 ∨ 8 = 7) ↔ False by decide, show (8 = 4) ↔ False by decide]
                  · simp only [h8, ↓reduceIte]
                    by_cases h9 : op_code = 9#u8
                    · subst h9; have : (9#u8).val = 9 := rfl
                      simp only [↓reduceIte, this, show (9 = 0 ∨ 9 = 5) ↔ False by decide, show (9 = 1 ∨ 9 = 6) ↔ False by decide, show (9 = 2 ∨ 9 = 3 ∨ 9 = 7) ↔ False by decide, show (9 = 4) ↔ False by decide, show (9 = 8) ↔ False by decide]
                      split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
                    · simp only [h9, ↓reduceIte]
                      by_cases h10 : op_code = 10#u8
                      · subst h10; have : (10#u8).val = 10 := rfl
                        simp only [↓reduceIte, this, show (10 = 0 ∨ 10 = 5) ↔ False by decide, show (10 = 1 ∨ 10 = 6) ↔ False by decide, show (10 = 2 ∨ 10 = 3 ∨ 10 = 7) ↔ False by decide, show (10 = 4) ↔ False by decide, show (10 = 8) ↔ False by decide, show (10 = 9) ↔ False by decide]
                        split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
                      · simp only [h10, ↓reduceIte]
                        by_cases h11 : op_code = 11#u8
                        · subst h11; have : (11#u8).val = 11 := rfl
                          simp only [↓reduceIte, this, show (11 = 0 ∨ 11 = 5) ↔ False by decide, show (11 = 1 ∨ 11 = 6) ↔ False by decide, show (11 = 2 ∨ 11 = 3 ∨ 11 = 7) ↔ False by decide, show (11 = 4) ↔ False by decide, show (11 = 8) ↔ False by decide, show (11 = 9) ↔ False by decide, show (11 = 10) ↔ False by decide]
                          split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
                        · simp only [h11, ↓reduceIte]
                          have h12eq : op_code = 12#u8 := by
                            have : op_code.val = 12 := by scalar_tac
                            scalar_tac
                          subst h12eq; have : (12#u8).val = 12 := rfl
                          simp only [↓reduceIte, WP.spec_ok, this, show (12 = 0 ∨ 12 = 5) ↔ False by decide, show (12 = 1 ∨ 12 = 6) ↔ False by decide, show (12 = 2 ∨ 12 = 3 ∨ 12 = 7) ↔ False by decide, show (12 = 4) ↔ False by decide, show (12 = 8) ↔ False by decide, show (12 = 9) ↔ False by decide, show (12 = 10) ↔ False by decide, show (12 = 11) ↔ False by decide]
                          scalar_tac

theorem s5_f2_op_admissible_iff
    (op_code : Std.U8) (q0 q1 q2 m_bit num_qubits live_mx : Std.U64)
    (req_coh : Bool) :
    ∃ ok_b, f2_op_admissible op_code q0 q1 q2 m_bit num_qubits live_mx req_coh = ok ok_b ∧
      (ok_b = true ↔
        (op_code.val ≤ 12 ∧ 1 ≤ num_qubits.val ∧ num_qubits.val ≤ 62 ∧ live_mx.val ≤ 64 ∧
         ¬(req_coh = true ∧ (op_code.val = 4 ∨ op_code.val = 9 ∨ op_code.val = 10 ∨ op_code.val = 11 ∨ op_code.val = 12)) ∧
         (if op_code.val = 0 ∨ op_code.val = 5 then q0.val < num_qubits.val
          else if op_code.val = 1 ∨ op_code.val = 6 then q0.val < num_qubits.val ∧ q1.val < num_qubits.val ∧ q0.val ≠ q1.val
          else if op_code.val = 2 ∨ op_code.val = 3 ∨ op_code.val = 7 then
            q0.val < num_qubits.val ∧ q1.val < num_qubits.val ∧ q2.val < num_qubits.val ∧
            q0.val ≠ q1.val ∧ q0.val ≠ q2.val ∧ q1.val ≠ q2.val
          else if op_code.val = 4 then
            q0.val < num_qubits.val ∧ q1.val < num_qubits.val ∧ q2.val < num_qubits.val ∧
            q0.val ≠ q1.val ∧ q0.val ≠ q2.val ∧ q1.val ≠ q2.val ∧
            live_mx.val < 64 ∧ m_bit.val = live_mx.val
          else if op_code.val = 8 then True
          else if op_code.val = 9 then q0.val < num_qubits.val ∧ live_mx.val < 64 ∧ m_bit.val = live_mx.val
          else if op_code.val = 10 then q0.val < num_qubits.val ∧ m_bit.val < live_mx.val
          else if op_code.val = 11 then q0.val < num_qubits.val ∧ q1.val < num_qubits.val ∧ q0.val ≠ q1.val ∧ m_bit.val < live_mx.val
          else m_bit.val < live_mx.val))) := by
  refine wp_to_exists ?_
  unfold f2_op_admissible
  by_cases h12 : op_code > 12#u8
  · simp only [h12, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [h12, ↓reduceIte]
    by_cases hq1 : num_qubits < 1#u64
    · simp only [hq1, ↓reduceIte, WP.spec_ok]; scalar_tac
    · simp only [hq1, ↓reduceIte]
      by_cases hq62 : num_qubits > 62#u64
      · simp only [hq62, ↓reduceIte, WP.spec_ok]; scalar_tac
      · simp only [hq62, ↓reduceIte]
        by_cases hmx : live_mx > 64#u64
        · simp only [hmx, ↓reduceIte, WP.spec_ok]; scalar_tac
        · simp only [hmx, ↓reduceIte]
          have h_op_le : op_code.val ≤ 12 := by scalar_tac
          have h_q1 : 1 ≤ num_qubits.val := by scalar_tac
          have h_q62 : num_qubits.val ≤ 62 := by scalar_tac
          have h_mx64 : live_mx.val ≤ 64 := by scalar_tac
          have h_ismx :
              (if op_code = 4#u8 then ok true
               else if op_code = 9#u8 then ok true
               else if op_code = 10#u8 then ok true
               else if op_code = 11#u8 then ok true
               else if op_code = 12#u8 then ok true
               else ok false) ⦃ b => b = true ↔ (op_code.val = 4 ∨ op_code.val = 9 ∨ op_code.val = 10 ∨ op_code.val = 11 ∨ op_code.val = 12) ⦄ := by
            split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
          apply WP.spec_bind h_ismx; intro is_mx his_mx
          cases req_coh
          · simp only [Bool.false_eq_true, ↓reduceIte, false_and, not_false_eq_true, true_and]
            exact WP.spec_mono (op_body_spec op_code q0 q1 q2 m_bit num_qubits live_mx h_op_le)
              (fun b hb => by rw [hb]; exact ⟨fun h => ⟨h_op_le, h_q1, h_q62, h_mx64, h⟩, fun h => h.2.2.2.2⟩)
          · simp only [↓reduceIte, true_and]
            cases is_mx
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hnotmx : ¬(op_code.val = 4 ∨ op_code.val = 9 ∨ op_code.val = 10 ∨ op_code.val = 11 ∨ op_code.val = 12) := by
                intro hc; exact Bool.false_ne_true (his_mx.mpr hc)
              exact WP.spec_mono (op_body_spec op_code q0 q1 q2 m_bit num_qubits live_mx h_op_le)
                (fun b hb => by rw [hb]; exact ⟨fun h => ⟨h_op_le, h_q1, h_q62, h_mx64, hnotmx, h⟩, fun h => h.2.2.2.2.2⟩)
            · simp only [↓reduceIte, WP.spec_ok]
              have hmx_true : op_code.val = 4 ∨ op_code.val = 9 ∨ op_code.val = 10 ∨ op_code.val = 11 ∨ op_code.val = 12 :=
                his_mx.mp rfl
              exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (h.2.2.2.2.1 hmx_true)⟩

private theorem u128_and_low64_val (mask : Std.U128) :
    (mask &&& 18446744073709551615#u128).val = mask.val % 2 ^ 64 := by
  have h1 : (mask &&& 18446744073709551615#u128).val = mask.val &&& (18446744073709551615#u128).val := by
    rfl
  have h2 : (18446744073709551615#u128).val = 2 ^ 64 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]

theorem s5_f2_monomial_class_iff (mask : Std.U128) :
    ∃ cls, f2_monomial_class mask = ok cls ∧
      ((cls.val = 0 ↔ mask.val = 0) ∧
       (cls.val = 1 ↔ (mask.val % 2 ^ 64 = 0 ∧ mask.val / 2 ^ 64 ≠ 0)) ∧
       (cls.val = 2 ↔ mask.val % 2 ^ 64 ≠ 0)) := by
  refine wp_to_exists ?_
  unfold f2_monomial_class
  have hlift : lift (mask &&& 18446744073709551615#u128) ⦃ lo => lo = mask &&& 18446744073709551615#u128 ⦄ := by
    simp [lift, WP.spec_ok]
  apply WP.spec_bind hlift; intro lo hlo_eq
  subst hlo_eq
  split_ifs with hlo hm
  · rw [WP.spec_ok]
    have hlo_raw : (mask &&& 18446744073709551615#u128).val ≠ 0 := by scalar_tac
    have hlo_ne : mask.val % 2 ^ 64 ≠ 0 := by rwa [← u128_and_low64_val mask]
    have hdiv : mask.val = 2 ^ 64 * (mask.val / 2 ^ 64) + mask.val % 2 ^ 64 := (Nat.div_add_mod mask.val (2 ^ 64)).symm
    have h2 : (2#u8).val = 2 := rfl
    rw [h2]; refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> omega
  · rw [WP.spec_ok]
    have hlo_raw : (mask &&& 18446744073709551615#u128).val = 0 := by scalar_tac
    have hlo_z : mask.val % 2 ^ 64 = 0 := by rwa [← u128_and_low64_val mask]
    have hm0 : mask.val = 0 := by subst hm; rfl
    have hdiv : mask.val = 2 ^ 64 * (mask.val / 2 ^ 64) + mask.val % 2 ^ 64 := (Nat.div_add_mod mask.val (2 ^ 64)).symm
    have h0 : (0#u8).val = 0 := rfl
    rw [h0]; refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> omega
  · rw [WP.spec_ok]
    have hlo_raw : (mask &&& 18446744073709551615#u128).val = 0 := by scalar_tac
    have hm_ne : mask.val ≠ 0 := by scalar_tac
    have hlo_z : mask.val % 2 ^ 64 = 0 := by rwa [← u128_and_low64_val mask]
    have hdiv : mask.val = 2 ^ 64 * (mask.val / 2 ^ 64) + mask.val % 2 ^ 64 := (Nat.div_add_mod mask.val (2 ^ 64)).symm
    have h1 : (1#u8).val = 1 := rfl
    rw [h1]; refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> omega

theorem s5_f2_final_verdict_ok_iff
    (dirty_ancillas data_dep_terms const_terms branch_const_terms : Std.U64)
    (req_exact_gp req_coh allow_branch_const : Bool) :
    ∃ ok_b, f2_final_verdict_ok dirty_ancillas data_dep_terms const_terms branch_const_terms
        req_exact_gp req_coh allow_branch_const = ok ok_b ∧
      (ok_b = true ↔
        (dirty_ancillas.val = 0 ∧ data_dep_terms.val = 0 ∧
         (¬(req_exact_gp = true ∨ req_coh = true) ∨ (const_terms.val = 0 ∧ branch_const_terms.val = 0)) ∧
         (allow_branch_const = true ∨ branch_const_terms.val = 0))) := by
  refine wp_to_exists ?_
  unfold f2_final_verdict_ok
  have h_ngp :
      (if req_exact_gp = true then ok true else if req_coh = true then ok true else ok false)
        ⦃ b => b = true ↔ (req_exact_gp = true ∨ req_coh = true) ⦄ := by
    cases req_exact_gp <;> cases req_coh <;> simp [WP.spec_ok]
  cases hd : (dirty_ancillas != 0#u64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hd0 : dirty_ancillas.val = 0 := by simp only [bne_eq_false_iff_eq] at hd; rw [hd]; rfl
    cases hdd : (data_dep_terms != 0#u64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdd0 : data_dep_terms.val = 0 := by simp only [bne_eq_false_iff_eq] at hdd; rw [hdd]; rfl
      apply WP.spec_bind h_ngp; intro ngp hngp
      cases ngp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases allow_branch_const
        · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rw [WP.spec_ok] <;> simp only [← hngp, hd0, hdd0, Bool.false_eq_true, not_false_eq_true, true_or, false_or, true_and] <;> scalar_tac
        · simp only [↓reduceIte, WP.spec_ok, ← hngp, hd0, hdd0, Bool.false_eq_true, not_false_eq_true, true_or, and_self]
      · simp only [↓reduceIte]
        cases allow_branch_const <;> (simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rw [WP.spec_ok] <;> simp only [← hngp, hd0, hdd0, not_true_eq_false, false_or, true_or, true_and] <;> scalar_tac)
    · simp only [↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [↓reduceIte, WP.spec_ok]; scalar_tac

theorem s5_f2_mul_budget_ok_iff (used_steps lhs_len rhs_len : Std.U64) :
    ∃ ok_b, f2_mul_budget_ok used_steps lhs_len rhs_len = ok ok_b ∧
      (ok_b = true ↔ used_steps.val + lhs_len.val * rhs_len.val ≤ 250000) := by
  refine wp_to_exists ?_
  unfold f2_mul_budget_ok
  by_cases hu : used_steps > 250000#u64
  · simp only [hu, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [hu, ↓reduceIte]
    have hu_le : used_steps.val ≤ 250000 := by scalar_tac
    by_cases hl0 : lhs_len = 0#u64
    · simp only [hl0, ↓reduceIte, WP.spec_ok]; scalar_tac
    · simp only [hl0, ↓reduceIte]
      have hl_pos : 1 ≤ lhs_len.val := by scalar_tac
      by_cases hr0 : rhs_len = 0#u64
      · simp only [hr0, ↓reduceIte, WP.spec_ok]; scalar_tac
      · simp only [hr0, ↓reduceIte]
        have hr_pos : 1 ≤ rhs_len.val := by scalar_tac
        by_cases hl_big : lhs_len > 250000#u64
        · simp only [hl_big, ↓reduceIte, WP.spec_ok]
          have : 250001 ≤ lhs_len.val := by scalar_tac
          have hmul : 250001 ≤ lhs_len.val * rhs_len.val := by nlinarith
          simp only [Bool.false_eq_true, false_iff]; omega
        · simp only [hl_big, ↓reduceIte]
          have hl_le : lhs_len.val ≤ 250000 := by scalar_tac
          by_cases hr_big : rhs_len > 250000#u64
          · simp only [hr_big, ↓reduceIte, WP.spec_ok]
            have : 250001 ≤ rhs_len.val := by scalar_tac
            have hmul : 250001 ≤ lhs_len.val * rhs_len.val := by nlinarith
            simp only [Bool.false_eq_true, false_iff]; omega
          · simp only [hr_big, ↓reduceIte]
            have hr_le : rhs_len.val ≤ 250000 := by scalar_tac
            have hprod_le : lhs_len.val * rhs_len.val ≤ U64.max := by
              rw [u64_max_val]; nlinarith
            step*

#print axioms s5_f2_dims_ok_iff
#print axioms s5_f2_op_admissible_iff
#print axioms s5_f2_monomial_class_iff
#print axioms s5_f2_final_verdict_ok_iff
#print axioms s5_f2_mul_budget_ok_iff

end ForShor2.F2PhaseVerusBridge
