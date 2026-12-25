import OrderFindingS5

open Aeneas Aeneas.Std Result order_finding_s5

namespace ForShor2.OrderFindingS5Bridge

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x => rw [WP.spec_ok] at h; exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

theorem u64_max_val : U64.max = 18446744073709551615 := by scalar_tac
theorem u128_max_val : U128.max = 340282366920938463463374607431768211455 := by scalar_tac

def wordsGateStepSpec (g : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if g = 72 then some (0, 4, 1, 0)
  else if g = 88 then some (1, 4, 0, 0)
  else if g = 84 then some (2, 1, 0, 1)
  else if g = 116 then some (2, 7, 0, 1)
  else if g = 83 then some (2, 2, 0, 0)
  else if g = 115 then some (2, 6, 0, 0)
  else if g = 90 then some (2, 4, 0, 0)
  else none

def ch14GateStepSpec (g : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if g = 72 then some (0, 1, 0)
  else if g = 88 then some (1, 0, 0)
  else if g = 84 then some (2, 0, 1)
  else if g = 83 then some (3, 0, 0)
  else if g = 87 then some (4, 0, 0)
  else none

private theorem halves_le_pow2_100 (hi lo : Std.U64) :
    (hi.val * 2 ^ 64 + lo.val ≤ 2 ^ 100) ↔
      (hi.val < 68719476736 ∨ (hi.val = 68719476736 ∧ lo.val = 0)) := by
  have hlo : lo.val < 2 ^ 64 := lo.hBounds
  have hp : (2 : ℕ) ^ 100 = 68719476736 * 2 ^ 64 := by norm_num
  rw [hp]; omega

-- A1: words_domain_ok
theorem s5_words_domain_ok_iff (d : Std.U32) (len : Std.U64) :
    ∃ ok_b, words_domain_ok d len = ok ok_b ∧ (ok_b = true ↔ d.val ≤ 256 ∧ len.val ≤ 65536) :=
  wp_to_exists (by unfold words_domain_ok; step* <;> simp_all <;> omega)

private theorem abs_ok_spec (abs_hi abs_lo : Std.U64) :
    (if abs_hi < 68719476736#u64 then ok true
     else if abs_hi = 68719476736#u64 then ok (decide (abs_lo = 0#u64))
     else ok false) ⦃ b =>
      b = true ↔ (abs_hi.val < 68719476736 ∨ abs_hi.val = 68719476736 ∧ abs_lo.val = 0) ⦄ := by
  by_cases h1 : abs_hi < 68719476736#u64
  · rw [ite_eq_left h1, WP.spec_ok]; scalar_tac
  · rw [ite_eq_right h1]
    by_cases h2 : abs_hi = 68719476736#u64
    · rw [ite_eq_left h2, WP.spec_ok]; simp only [decide_eq_true_eq]; scalar_tac
    · rw [ite_eq_right h2, WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
      rintro (ha | ⟨ha, _⟩)
      · exact h1 (by scalar_tac)
      · exact h2 (UScalar.eq_of_val_eq (by simpa using ha))

-- A2: words_pi_domain_ok
theorem s5_words_pi_domain_ok_iff (abs_hi abs_lo den len : Std.U64) :
    ∃ ok_b, words_pi_domain_ok abs_hi abs_lo den len = ok ok_b ∧
      (ok_b = true ↔ (abs_hi.val * 2 ^ 64 + abs_lo.val ≤ 2 ^ 100 ∧
        1 ≤ den.val ∧ den.val ≤ 2 ^ 42 ∧ len.val ≤ 65536)) := by
  rw [halves_le_pow2_100]
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  rw [h42]
  exact wp_to_exists (by
    unfold words_pi_domain_ok
    apply WP.spec_bind (abs_ok_spec abs_hi abs_lo)
    intro abs_ok habs
    cases abs_ok <;> (step* <;> simp_all <;> omega))

-- A3: words_gate_step
theorem s5_words_gate_step_iff (gate : Std.U8) :
    ∃ out, words_gate_step gate = ok out ∧
      out.map (fun t => (t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.val)) =
        wordsGateStepSpec gate.val := by
  unfold words_gate_step wordsGateStepSpec
  split <;> refine ⟨_, rfl, ?_⟩
  all_goals try (simp; decide)
  · rename_i h72 h88 h84 h116 h83 h115 h90
    have ne_of : ∀ {n : BitVec (UScalarTy.numBits .U8)}, gate ≠ @UScalar.mk .U8 n → gate.val ≠ n.toNat :=
      fun h hv => h (UScalar.eq_of_val_eq hv)
    have c1 := ne_of h72; have c2 := ne_of h88; have c3 := ne_of h84
    have c4 := ne_of h116; have c5 := ne_of h83; have c6 := ne_of h115; have c7 := ne_of h90
    simp only [Option.map_none]
    split_ifs <;> simp_all <;> decide

-- A4: words_cyclo_phase_sign
theorem s5_words_cyclo_phase_sign_iff (power idx : Std.U8) :
    ∃ neg, words_cyclo_phase_sign power idx = ok neg ∧
      (neg = true ↔ ((idx.val % 4 < (power.val % 8) % 4) ↔ ¬ (4 ≤ power.val % 8))) :=
  wp_to_exists (by unfold words_cyclo_phase_sign; step*)

-- A5: words_cyclo_conj_sign
theorem s5_words_cyclo_conj_sign_iff (idx : Std.U8) :
    ∃ out, words_cyclo_conj_sign idx = ok out ∧
      (idx.val % 4 = 0 → out.1.val = 0 ∧ out.2 = false) ∧
      (idx.val % 4 = 1 → out.1.val = 3 ∧ out.2 = true) ∧
      (idx.val % 4 = 2 → out.1.val = 2 ∧ out.2 = true) ∧
      (idx.val % 4 = 3 → out.1.val = 1 ∧ out.2 = true) :=
  wp_to_exists (by
    unfold words_cyclo_conj_sign
    apply WP.spec_bind (UScalar.rem_spec idx (by decide : (4#u8 : Std.U8).val ≠ 0))
    intro i hi
    have hiv : i.val = idx.val % 4 := by simpa using hi
    split <;> rw [WP.spec_ok]
    · have h0 : idx.val % 4 = 0 := by rw [← hiv]; decide
      exact ⟨fun _ => ⟨by decide, rfl⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩
    · have h1 : idx.val % 4 = 1 := by rw [← hiv]; decide
      exact ⟨fun h => by omega, fun _ => ⟨by decide, rfl⟩, fun h => by omega, fun h => by omega⟩
    · have h2 : idx.val % 4 = 2 := by rw [← hiv]; decide
      exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨by decide, rfl⟩, fun h => by omega⟩
    · rename_i h0 h1 h2
      have ne_of : ∀ {n : BitVec (UScalarTy.numBits .U8)}, i ≠ @UScalar.mk .U8 n → i.val ≠ n.toNat :=
        fun h hv => h (UScalar.eq_of_val_eq hv)
      have n0 : i.val ≠ 0 := ne_of h0
      have n1 : i.val ≠ 1 := ne_of h1
      have n2 : i.val ≠ 2 := ne_of h2
      exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨by decide, rfl⟩⟩)

-- A6: words_cyclo_mul_cell
theorem s5_words_cyclo_mul_cell_iff (i j : Std.U8) :
    ∃ out, words_cyclo_mul_cell i j = ok out ∧
      (let s := i.val % 4 + j.val % 4
       if s < 4 then out.1.val = s ∧ out.2 = false else out.1.val = s - 4 ∧ out.2 = true) :=
  wp_to_exists (by
    unfold words_cyclo_mul_cell
    step* <;> split_ifs <;> scalar_tac)

-- A7: words_pi_angle_reduce
theorem s5_words_pi_angle_reduce_iff (residue den : Std.U64) (k : Std.U8) :
    ∃ out, words_pi_angle_reduce residue den k = ok out ∧
      (out.isSome ↔ 1 ≤ den.val ∧ den.val ≤ 2 ^ 42 ∧ residue.val < 2 * den.val ∧ k.val < 4) ∧
      (∀ rn rd, out = some (rn, rd) →
        rn.val = (4 * residue.val + k.val * den.val) % (8 * den.val) ∧
        rd.val = 4 * den.val ∧ rn.val < 2 * rd.val) := by
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  rw [h42]
  exact wp_to_exists (by
    unfold words_pi_angle_reduce
    step* <;> simp_all
    all_goals try (rw [u64_max_val]; omega)
    all_goals try (
      have hk : k.val * den.val ≤ 3 * 4398046511104 := Nat.mul_le_mul (by omega) (by omega)
      rw [u64_max_val]; omega)
    all_goals (
      refine ⟨by omega, ?_⟩
      have hpos : 0 < 8 * den.val := by omega
      have hlt := Nat.mod_lt (4 * residue.val + k.val * den.val) hpos
      omega))

-- A8: words_outward_sqrt_ok
set_option maxHeartbeats 400000 in
theorem s5_words_outward_sqrt_ok_iff (n_lo root : Std.U64) (is_ceil : Bool) :
    ∃ ok_b, words_outward_sqrt_ok n_lo root is_ceil = ok ok_b ∧
      (ok_b = true ↔ (if is_ceil then
          root.val * root.val ≥ n_lo.val ∧ (root.val = 0 ∨ (root.val - 1) * (root.val - 1) < n_lo.val)
        else
          root.val * root.val ≤ n_lo.val ∧ n_lo.val < (root.val + 1) * (root.val + 1))) :=
  wp_to_exists (by
    unfold words_outward_sqrt_ok
    cases is_ceil
    · step* <;> simp_all
      · have hgt : 4294967296 ≤ root.val := by omega
        have hsq : 4294967296 * 4294967296 ≤ root.val * root.val := Nat.mul_le_mul hgt hgt
        have hlt : n_lo.val < 2 ^ 64 := n_lo.hBounds
        omega
      · have hle : root.val + 1 ≤ 4294967296 := by omega
        have hsq : (root.val + 1) * (root.val + 1) ≤ 4294967296 * 4294967296 := Nat.mul_le_mul hle hle
        rw [u128_max_val]; omega
    · step* <;> simp_all
      · have hge : 4294967296 ≤ root.val - 1 := by omega
        have hsq : 4294967296 * 4294967296 ≤ (root.val - 1) * (root.val - 1) := Nat.mul_le_mul hge hge
        have hlt : n_lo.val < 2 ^ 64 := n_lo.hBounds
        intro _; exact ⟨by omega, by omega⟩)

-- A9: words_precision_step_ok
theorem s5_words_precision_step_ok_iff (bits : Std.U64) (lo_eq_hi : Bool) :
    ∃ st, words_precision_step_ok bits lo_eq_hi = ok st ∧
      st.val = (if bits.val < 640 ∨ bits.val > 10240 then 0
                else if lo_eq_hi then 1 else if bits.val ≤ 5120 then 2 else 0) :=
  wp_to_exists (by
    unfold words_precision_step_ok
    cases lo_eq_hi <;> (step* <;> split_ifs <;> scalar_tac))

-- A10: words_bigint_ceil_sqrt_ok
theorem s5_words_bigint_ceil_sqrt_ok_iff
    (n_is_zero out_is_zero out_sq_ge_n prev_sq_lt_n : Bool) :
    ∃ ok_b, words_bigint_ceil_sqrt_ok n_is_zero out_is_zero out_sq_ge_n prev_sq_lt_n = ok ok_b ∧
      (ok_b = true ↔ (if n_is_zero then out_is_zero = true
                      else out_is_zero = false ∧ out_sq_ge_n = true ∧ prev_sq_lt_n = true)) :=
  wp_to_exists (by
    unfold words_bigint_ceil_sqrt_ok
    cases n_is_zero <;> cases out_is_zero <;> cases out_sq_ge_n <;> cases prev_sq_lt_n <;>
      simp [WP.spec_ok])

-- B1: channel14_domain_ok
theorem s5_channel14_domain_ok_iff (abs_hi abs_lo den comp_count : Std.U64) (mixed : Bool) :
    ∃ ok_b, channel14_domain_ok abs_hi abs_lo den comp_count mixed = ok ok_b ∧
      (ok_b = true ↔ (abs_hi.val * 2 ^ 64 + abs_lo.val ≤ 2 ^ 100 ∧
        1 ≤ den.val ∧ den.val ≤ 2 ^ 42 ∧
        (if mixed then 1 ≤ comp_count.val ∧ comp_count.val ≤ 64 else comp_count.val = 1))) := by
  rw [halves_le_pow2_100]
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  rw [h42]
  exact wp_to_exists (by
    unfold channel14_domain_ok
    apply WP.spec_bind (abs_ok_spec abs_hi abs_lo)
    intro abs_ok habs
    cases abs_ok <;> cases mixed <;> (step* <;> simp_all <;> scalar_tac))

-- B2: channel14_weight_ok
theorem s5_channel14_weight_ok_iff (num den word_len total_bytes : Std.U64) :
    ∃ ok_b, channel14_weight_ok num den word_len total_bytes = ok ok_b ∧
      (ok_b = true ↔ 0 < num.val ∧ num.val ≤ den.val ∧ word_len.val ≤ 4096 ∧
        total_bytes.val ≤ 32768 ∧ word_len.val ≤ total_bytes.val) :=
  wp_to_exists (by unfold channel14_weight_ok; step* <;> simp_all <;> omega)

-- B3: channel14_gate_step
theorem s5_channel14_gate_step_iff (gate : Std.U8) :
    ∃ out, channel14_gate_step gate = ok out ∧
      out.map (fun t => (t.1.val, t.2.1.val, t.2.2.val)) = ch14GateStepSpec gate.val := by
  unfold channel14_gate_step ch14GateStepSpec
  split <;> refine ⟨_, rfl, ?_⟩
  all_goals try (simp; decide)
  · rename_i h72 h88 h84 h83 h87
    have ne_of : ∀ {n : BitVec (UScalarTy.numBits .U8)}, gate ≠ @UScalar.mk .U8 n → gate.val ≠ n.toNat :=
      fun h hv => h (UScalar.eq_of_val_eq hv)
    have c1 := ne_of h72; have c2 := ne_of h88; have c3 := ne_of h84; have c4 := ne_of h83; have c5 := ne_of h87
    simp only [Option.map_none]
    split_ifs <;> simp_all <;> decide

-- B4: channel14_choi_outward_params
theorem s5_channel14_choi_outward_params_iff (bits output_bits ulp_shift : Std.U32) :
    ∃ out, channel14_choi_outward_params bits output_bits ulp_shift = ok out ∧
      (out.isSome ↔ output_bits.val = 128 ∧ output_bits.val + 256 ≤ bits.val ∧ bits.val ≤ 4096 ∧
        18 ≤ ulp_shift.val ∧ ulp_shift.val ≤ 30) ∧
      (∀ ev um, out = some (ev, um) →
        ev.val = bits.val - output_bits.val + 1 ∧ um.val = 2 ^ ulp_shift.val ∧ 2 ^ 18 ≤ um.val) :=
  wp_to_exists (by
    unfold channel14_choi_outward_params
    step* <;> simp_all <;> try omega
    all_goals (
      have hlt : 2 ^ ulp_shift.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hsize : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      have hshl : 1 <<< ulp_shift.val = 2 ^ ulp_shift.val := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [hshl, hsize, Nat.mod_eq_of_lt hlt]
      exact ⟨rfl, Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 18 ≤ ulp_shift.val)⟩))

-- B5: channel14_cost_invariant_ok
theorem s5_channel14_cost_invariant_ok_iff (lo_le_hi hi_le_worst : Bool) (ancilla : Std.U64) (sum_one : Bool) :
    ∃ ok_b, channel14_cost_invariant_ok lo_le_hi hi_le_worst ancilla sum_one = ok ok_b ∧
      (ok_b = true ↔ lo_le_hi = true ∧ hi_le_worst = true ∧ ancilla.val = 1 ∧ sum_one = true) :=
  wp_to_exists (by
    unfold channel14_cost_invariant_ok
    cases lo_le_hi <;> cases hi_le_worst <;> cases sum_one <;> (step* <;> simp_all <;> omega))

end ForShor2.OrderFindingS5Bridge
