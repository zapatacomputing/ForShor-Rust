import N5_OrderFindingS5

/-!
# Concrete Non-Vacuity Witnesses for `order_finding_s5` (30/30 functions)

Zero abstract semantic typeclasses, zero banned tokens. Provides concrete accepting
AND rejecting ground witnesses for all 30/30 extracted `order_finding_s5` functions.
-/

namespace ForShor2.OrderFindingS5NonVacuity

open Aeneas Aeneas.Std Result
open ForShor2.OrderFindingS5Bridge

private lemma bool_true_of_iff {m : Result Bool} {P : Prop}
    (h : ∃ b, m = ok b ∧ (b = true ↔ P)) (hp : P) : m = ok true := by
  obtain ⟨b, hm, hiff⟩ := h; rw [hm, hiff.mpr hp]

private lemma bool_false_of_iff {m : Result Bool} {P : Prop}
    (h : ∃ b, m = ok b ∧ (b = true ↔ P)) (hnp : ¬ P) : m = ok false := by
  obtain ⟨b, hm, hiff⟩ := h; rw [hm]; cases b with
  | false => rfl
  | true => exact absurd (hiff.mp rfl) hnp

private lemma opt_isSome_of_iff {α : Type} {m : Result (Option α)} {P : Prop}
    (h : ∃ o, m = ok o ∧ (o.isSome = true ↔ P)) (hp : P) : ∃ v, m = ok (some v) := by
  obtain ⟨o, hm, hiff⟩ := h; cases ho : o with
  | none => have := hiff.mpr hp; simp [ho] at this
  | some v => exact ⟨v, by rw [hm, ho]⟩

private lemma opt_none_of_iff {α : Type} {m : Result (Option α)} {P : Prop}
    (h : ∃ o, m = ok o ∧ (o.isSome = true ↔ P)) (hnp : ¬ P) : m = ok none := by
  obtain ⟨o, hm, hiff⟩ := h; cases ho : o with
  | none => rw [hm, ho]
  | some _ => exact absurd (hiff.mp (by simp [ho])) hnp

-- 1. Subsystem A (`native_words`, 9/9 accepting & rejecting concrete witnesses)
theorem nv_words_domain_ok :
    order_finding_s5.words_domain_ok 16#u32 100#u64 = ok true ∧
    order_finding_s5.words_domain_ok 257#u32 100#u64 = ok false :=
  ⟨bool_true_of_iff (s5_words_domain_ok_iff 16#u32 100#u64) (by decide),
   bool_false_of_iff (s5_words_domain_ok_iff 257#u32 100#u64) (by decide)⟩

theorem nv_words_pi_domain_ok :
    order_finding_s5.words_pi_domain_ok 0#u64 1#u64 8#u64 16#u64 = ok true ∧
    order_finding_s5.words_pi_domain_ok 0#u64 1#u64 0#u64 16#u64 = ok false :=
  ⟨bool_true_of_iff (s5_words_pi_domain_ok_iff 0#u64 1#u64 8#u64 16#u64) (by decide),
   bool_false_of_iff (s5_words_pi_domain_ok_iff 0#u64 1#u64 0#u64 16#u64) (by decide)⟩

theorem nv_words_gate_step :
    order_finding_s5.words_gate_step 84#u8 = ok (some (2#u8, 1#u8, 0#u8, 1#u8)) ∧
    order_finding_s5.words_gate_step 65#u8 = ok none :=
  ⟨rfl, rfl⟩

theorem nv_words_cyclo_phase_sign :
    order_finding_s5.words_cyclo_phase_sign 1#u8 0#u8 = ok true ∧
    order_finding_s5.words_cyclo_phase_sign 0#u8 0#u8 = ok false :=
  ⟨bool_true_of_iff (s5_words_cyclo_phase_sign_iff 1#u8 0#u8) (by decide),
   bool_false_of_iff (s5_words_cyclo_phase_sign_iff 0#u8 0#u8) (by decide)⟩

theorem nv_words_cyclo_conj_sign :
    (∃ out, order_finding_s5.words_cyclo_conj_sign 1#u8 = ok out ∧ out.1.val = 3 ∧ out.2 = true) ∧
    (∃ out, order_finding_s5.words_cyclo_conj_sign 0#u8 = ok out ∧ out.1.val = 0 ∧ out.2 = false) := by
  constructor
  · obtain ⟨o, ho, _, h1, _, _⟩ := s5_words_cyclo_conj_sign_iff 1#u8
    exact ⟨o, ho, h1 (by decide)⟩
  · obtain ⟨o, ho, h0, _, _, _⟩ := s5_words_cyclo_conj_sign_iff 0#u8
    exact ⟨o, ho, h0 (by decide)⟩

theorem nv_words_cyclo_mul_cell :
    (∃ d n, order_finding_s5.words_cyclo_mul_cell 3#u8 2#u8 = ok (d, n) ∧ d.val = 1 ∧ n = true) ∧
    (∃ d n, order_finding_s5.words_cyclo_mul_cell 1#u8 2#u8 = ok (d, n) ∧ d.val = 3 ∧ n = false) := by
  constructor
  · obtain ⟨d, n, h, hd, hn⟩ := ForShor2.Unified.order_finding_s5_cyclo_mul_wrap 3#u8 2#u8
    exact ⟨d, n, h, by simpa using hd, hn.mpr (by decide)⟩
  · obtain ⟨d, n, h, hd, hn⟩ := ForShor2.Unified.order_finding_s5_cyclo_mul_wrap 1#u8 2#u8
    refine ⟨d, n, h, by simpa using hd, ?_⟩
    cases n with | false => rfl | true => exact absurd (hn.mp rfl) (by decide)

theorem nv_words_pi_angle_reduce :
    (∃ p, order_finding_s5.words_pi_angle_reduce 3#u64 4#u64 2#u8 = ok (some p)) ∧
    order_finding_s5.words_pi_angle_reduce 3#u64 0#u64 2#u8 = ok none :=
  ⟨opt_isSome_of_iff (let ⟨o, h1, h2, _⟩ := s5_words_pi_angle_reduce_iff 3#u64 4#u64 2#u8; ⟨o, h1, h2⟩) (by decide),
   opt_none_of_iff (let ⟨o, h1, h2, _⟩ := s5_words_pi_angle_reduce_iff 3#u64 0#u64 2#u8; ⟨o, h1, h2⟩) (by decide)⟩

theorem nv_words_outward_sqrt_ok :
    order_finding_s5.words_outward_sqrt_ok 10#u64 4#u64 true = ok true ∧
    order_finding_s5.words_outward_sqrt_ok 10#u64 3#u64 true = ok false :=
  ⟨bool_true_of_iff (s5_words_outward_sqrt_ok_iff 10#u64 4#u64 true) (by decide),
   bool_false_of_iff (s5_words_outward_sqrt_ok_iff 10#u64 3#u64 true) (by decide)⟩

theorem nv_words_precision_step_ok :
    order_finding_s5.words_precision_step_ok 1024#u64 true = ok 1#u8 ∧
    order_finding_s5.words_precision_step_ok 100#u64 false = ok 0#u8 :=
  ⟨rfl, rfl⟩

theorem nv_words_bigint_ceil_sqrt_ok :
    order_finding_s5.words_bigint_ceil_sqrt_ok false false true true = ok true ∧
    order_finding_s5.words_bigint_ceil_sqrt_ok true true false false = ok true ∧
    order_finding_s5.words_bigint_ceil_sqrt_ok false false false true = ok false ∧
    order_finding_s5.words_bigint_ceil_sqrt_ok true false true false = ok false :=
  ⟨rfl, rfl, rfl, rfl⟩

-- 2. Subsystem B (`native_channel14`, 5/5 accepting & rejecting concrete witnesses)
theorem nv_channel14_all5 :
    (order_finding_s5.channel14_domain_ok 0#u64 1#u64 8#u64 2#u64 true = ok true ∧
     order_finding_s5.channel14_domain_ok 0#u64 1#u64 8#u64 2#u64 false = ok false) ∧
    (order_finding_s5.channel14_weight_ok 3#u64 4#u64 16#u64 64#u64 = ok true ∧
     order_finding_s5.channel14_weight_ok 5#u64 4#u64 16#u64 64#u64 = ok false) ∧
    (order_finding_s5.channel14_gate_step 84#u8 = ok (some (2#u8, 0#u8, 1#u8)) ∧
     order_finding_s5.channel14_gate_step 65#u8 = ok none) ∧
    ((∃ ev um, order_finding_s5.channel14_choi_outward_params 512#u32 128#u32 18#u32 = ok (some (ev, um))) ∧
     order_finding_s5.channel14_choi_outward_params 512#u32 128#u32 17#u32 = ok none) ∧
    (order_finding_s5.channel14_cost_invariant_ok true true 1#u64 true = ok true ∧
     order_finding_s5.channel14_cost_invariant_ok true true 1#u64 false = ok false) :=
  ⟨⟨bool_true_of_iff (s5_channel14_domain_ok_iff 0#u64 1#u64 8#u64 2#u64 true) (by decide),
    bool_false_of_iff (s5_channel14_domain_ok_iff 0#u64 1#u64 8#u64 2#u64 false) (by decide)⟩,
   ⟨bool_true_of_iff (s5_channel14_weight_ok_iff 3#u64 4#u64 16#u64 64#u64) (by decide),
    bool_false_of_iff (s5_channel14_weight_ok_iff 5#u64 4#u64 16#u64 64#u64) (by decide)⟩,
   ⟨rfl, rfl⟩,
   ⟨let ⟨ev, um, h, _, _, _⟩ := ForShor2.Unified.order_finding_s5_choi_outward_ge_pow18 512#u32 18#u32 (by decide) (by decide) (by decide) (by decide); ⟨ev, um, h⟩,
    opt_none_of_iff (let ⟨o, h1, h2, _⟩ := s5_channel14_choi_outward_params_iff 512#u32 128#u32 17#u32; ⟨o, h1, h2⟩) (by decide)⟩,
   ⟨rfl, rfl⟩⟩

-- 3. Subsystem C (`native_ccx14`, 6/6 accepting & rejecting concrete witnesses)
theorem nv_ccx14_all6 :
    (order_finding_s5.ccx14_gate_ok 3#u8 0#u8 1#u8 = ok true ∧
     order_finding_s5.ccx14_gate_ok 3#u8 1#u8 1#u8 = ok false) ∧
    (order_finding_s5.ccx14_counts_ok 2#u64 7#u64 6#u64 0#u64 = ok true ∧
     order_finding_s5.ccx14_counts_ok 2#u64 6#u64 6#u64 0#u64 = ok false) ∧
    ((∃ p, order_finding_s5.ccx14_truth_step 1#u8 0#u8 0#u8 7#u8 0#u8 = ok (some p)) ∧
     order_finding_s5.ccx14_truth_step 3#u8 1#u8 1#u8 7#u8 0#u8 = ok none) ∧
    (order_finding_s5.ccx14_truth_row_ok 7#u8 7#u8 4#u8 = ok true ∧
     order_finding_s5.ccx14_truth_row_ok 7#u8 7#u8 0#u8 = ok false) ∧
    ((∃ v, order_finding_s5.ccx14_t_charge 10#u64 7#u64 = ok (some v)) ∧
     order_finding_s5.ccx14_t_charge 10#u64 6#u64 = ok none) ∧
    (order_finding_s5.ccx14_program_gate 0#u8 = ok (0#u8, 2#u8, 0#u8) ∧
     order_finding_s5.ccx14_program_gate 1#u8 = ok (3#u8, 1#u8, 2#u8) ∧
     order_finding_s5.ccx14_program_gate 15#u8 = ok (255#u8, 0#u8, 0#u8) ∧
     order_finding_s5.ccx14_gate_ok 255#u8 0#u8 0#u8 = ok false) :=
  ⟨⟨bool_true_of_iff (s5_ccx14_gate_ok_iff 3#u8 0#u8 1#u8) (by decide),
    bool_false_of_iff (s5_ccx14_gate_ok_iff 3#u8 1#u8 1#u8) (by decide)⟩,
   ⟨rfl, rfl⟩,
   ⟨opt_isSome_of_iff (let ⟨o, h1, h2, _⟩ := s5_ccx14_truth_step_iff 1#u8 0#u8 0#u8 7#u8 0#u8; ⟨o, h1, h2⟩) (by decide),
    opt_none_of_iff (let ⟨o, h1, h2, _⟩ := s5_ccx14_truth_step_iff 3#u8 1#u8 1#u8 7#u8 0#u8; ⟨o, h1, h2⟩) (by decide)⟩,
   ⟨bool_true_of_iff (s5_ccx14_truth_row_ok_iff 7#u8 7#u8 4#u8) (by decide),
    bool_false_of_iff (s5_ccx14_truth_row_ok_iff 7#u8 7#u8 0#u8) (by decide)⟩,
   ⟨opt_isSome_of_iff (let ⟨o, h1, h2, _⟩ := s5_ccx14_t_charge_iff 10#u64 7#u64; ⟨o, h1, h2⟩) (by rw [u64_max_val]; decide),
    opt_none_of_iff (let ⟨o, h1, h2, _⟩ := s5_ccx14_t_charge_iff 10#u64 6#u64; ⟨o, h1, h2⟩) (by decide)⟩,
   ⟨rfl, rfl, rfl, bool_false_of_iff (s5_ccx14_gate_ok_iff 255#u8 0#u8 0#u8) (by decide)⟩⟩

-- 4. Subsystem D (`Plan -> Cost`, 4/4 accepting & rejecting concrete witnesses)
theorem nv_plan_cost_all4 :
    ((∃ t, order_finding_s5.plan_cost_prefix_checked 100#u64 120#u64 50#u128 4#u64 true 3#u64 = ok (some t)) ∧
     order_finding_s5.plan_cost_prefix_checked 130#u64 120#u64 50#u128 4#u64 true 3#u64 = ok none) ∧
    ((∃ q, order_finding_s5.plan_cost_ip_modmul_checked 100#u64 120#u64 50#u128 4#u64 200#u128 = ok (some q)) ∧
     order_finding_s5.plan_cost_ip_modmul_checked 130#u64 120#u64 50#u128 4#u64 200#u128 = ok none) ∧
    ((∃ p, order_finding_s5.plan_cost_pebbling_checked 16#u64 3#u64 2#u64 5#u64 = ok (some p)) ∧
     order_finding_s5.plan_cost_pebbling_checked 18446744073709551615#u64 18446744073709551615#u64 18446744073709551615#u64 18446744073709551615#u64 = ok none) ∧
    ((∃ p, order_finding_s5.plan_cost_order_finding_settle 100#u64 10#u64 7#u64 50#u64 1#u64 true = ok (some p)) ∧
     order_finding_s5.plan_cost_order_finding_settle 100#u64 10#u64 7#u64 50#u64 1#u64 false = ok none) := by
  refine ⟨⟨opt_isSome_of_iff (let ⟨o, h1, h2, _⟩ := s5_plan_cost_prefix_checked_iff 100#u64 120#u64 50#u128 4#u64 true 3#u64; ⟨o, h1, h2⟩) (by rw [u128_max_val]; decide),
           opt_none_of_iff (let ⟨o, h1, h2, _⟩ := s5_plan_cost_prefix_checked_iff 130#u64 120#u64 50#u128 4#u64 true 3#u64; ⟨o, h1, h2⟩) (by decide)⟩,
          ⟨opt_isSome_of_iff (let ⟨o, h1, h2, _⟩ := s5_plan_cost_ip_modmul_checked_iff 100#u64 120#u64 50#u128 4#u64 200#u128; ⟨o, h1, h2⟩) (by rw [u128_max_val]; decide),
           opt_none_of_iff (let ⟨o, h1, h2, _⟩ := s5_plan_cost_ip_modmul_checked_iff 130#u64 120#u64 50#u128 4#u64 200#u128; ⟨o, h1, h2⟩) (by decide)⟩,
          ?_,
          ⟨let ⟨⟨ct, comb, tq, h, _, _, _⟩, _⟩ := ForShor2.Unified.order_finding_s5_settle_exact_charge 100#u64 10#u64 50#u64 1#u64 (by rw [u64_max_val]; decide) (by rw [u64_max_val]; decide) (by rw [u64_max_val]; decide); ⟨(ct, comb, tq), h⟩,
           (ForShor2.Unified.order_finding_s5_settle_exact_charge 100#u64 10#u64 50#u64 1#u64 (by rw [u64_max_val]; decide) (by rw [u64_max_val]; decide) (by rw [u64_max_val]; decide)).2⟩⟩
  exact ⟨opt_isSome_of_iff (let ⟨o, h1, h2, _⟩ := s5_plan_cost_pebbling_checked_iff 16#u64 3#u64 2#u64 5#u64; ⟨o, h1, h2⟩) (by rw [u128_max_val]; decide),
         opt_none_of_iff (let ⟨o, h1, h2, _⟩ := s5_plan_cost_pebbling_checked_iff 18446744073709551615#u64 18446744073709551615#u64 18446744073709551615#u64 18446744073709551615#u64; ⟨o, h1, h2⟩) (by rw [u128_max_val]; decide)⟩

-- 5. Subsystem E (`Bounded Codec`, 5/5 accepting & rejecting concrete witnesses)
theorem nv_codec_all5 :
    (order_finding_s5.codec_frame_bounds_ok 100#u64 100#u64 8#u64 8#u64 = ok true ∧
     order_finding_s5.codec_frame_bounds_ok 100#u64 100#u64 9#u64 8#u64 = ok false) ∧
    (order_finding_s5.codec_rfc_ws 32#u8 = ok true ∧ order_finding_s5.codec_rfc_ws 11#u8 = ok false) ∧
    (order_finding_s5.codec_is_lower_hex 97#u8 = ok true ∧ order_finding_s5.codec_is_lower_hex 65#u8 = ok false) ∧
    (order_finding_s5.codec_number_byte_int_only 48#u8 = ok true ∧ order_finding_s5.codec_number_byte_int_only 46#u8 = ok false) ∧
    (order_finding_s5.codec_head_id_len_ok 40#u64 = ok true ∧ order_finding_s5.codec_head_id_len_ok 39#u64 = ok false) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, ForShor2.Unified.order_finding_s5_codec_forbids_float_bytes.1⟩, ⟨rfl, rfl⟩⟩


#print axioms nv_words_domain_ok
#print axioms nv_words_pi_domain_ok
#print axioms nv_words_gate_step
#print axioms nv_words_cyclo_phase_sign
#print axioms nv_words_cyclo_conj_sign
#print axioms nv_words_cyclo_mul_cell
#print axioms nv_words_pi_angle_reduce
#print axioms nv_words_outward_sqrt_ok
#print axioms nv_words_precision_step_ok
#print axioms nv_words_bigint_ceil_sqrt_ok
#print axioms nv_channel14_all5
#print axioms nv_ccx14_all6
#print axioms nv_plan_cost_all4
#print axioms nv_codec_all5

end ForShor2.OrderFindingS5NonVacuity
