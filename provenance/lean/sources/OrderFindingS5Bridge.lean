import OrderFindingS5BridgeCD

/-!
# ForShor 2.0 `order_finding_s5` Complete S5 Bridge (`OrderFindingS5Bridge.lean`)

Exports **30 / 30** total bidirectional (`↔`) / exact-value correspondence theorems directly over EVERY `pub fn`
of Charon/Aeneas-extracted `OrderFindingS5.lean` (`crates/kernel/order_finding_s5/src/lib.rs`,
Verus Crate #15, 0 erased `requires`, 100% live-called in shipped `f2_release/forshor`).
-/

open Aeneas Aeneas.Std Result order_finding_s5

namespace ForShor2.OrderFindingS5Bridge

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

-- E1: codec_frame_bounds_ok
theorem s5_codec_frame_bounds_ok_iff (len max_len depth max_depth : Std.U64) :
    ∃ ok_b, codec_frame_bounds_ok len max_len depth max_depth = ok ok_b ∧
      (ok_b = true ↔ len.val ≤ max_len.val ∧ depth.val ≤ max_depth.val) :=
  wp_to_exists (by unfold codec_frame_bounds_ok; step* <;> simp_all <;> omega)

-- E2: codec_rfc_ws
theorem s5_codec_rfc_ws_iff (b : Std.U8) :
    ∃ ok_b, codec_rfc_ws b = ok ok_b ∧
      (ok_b = true ↔ b.val = 32 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 13) :=
  wp_to_exists (by unfold codec_rfc_ws; step* <;> simp_all <;> omega)

-- E3: codec_is_lower_hex
theorem s5_codec_is_lower_hex_iff (b : Std.U8) :
    ∃ ok_b, codec_is_lower_hex b = ok ok_b ∧
      (ok_b = true ↔ (48 ≤ b.val ∧ b.val ≤ 57) ∨ (97 ≤ b.val ∧ b.val ≤ 102)) :=
  wp_to_exists (by unfold codec_is_lower_hex; step* <;> simp_all <;> omega)

-- E4: codec_number_byte_int_only
theorem s5_codec_number_byte_int_only_iff (b : Std.U8) :
    ∃ ok_b, codec_number_byte_int_only b = ok ok_b ∧
      (ok_b = true ↔ b.val = 45 ∨ (48 ≤ b.val ∧ b.val ≤ 57)) :=
  wp_to_exists (by unfold codec_number_byte_int_only; step* <;> simp_all <;> omega)

-- E5: codec_head_id_len_ok
theorem s5_codec_head_id_len_ok_iff (len : Std.U64) :
    ∃ ok_b, codec_head_id_len_ok len = ok ok_b ∧ (ok_b = true ↔ len.val = 40) :=
  wp_to_exists (by unfold codec_head_id_len_ok; step* <;> simp_all <;> omega)

-- Mandatory `#print axioms` audit for ALL 30 `order_finding_s5` correspondence theorems
#print axioms s5_words_domain_ok_iff
#print axioms s5_words_pi_domain_ok_iff
#print axioms s5_words_gate_step_iff
#print axioms s5_words_cyclo_phase_sign_iff
#print axioms s5_words_cyclo_conj_sign_iff
#print axioms s5_words_cyclo_mul_cell_iff
#print axioms s5_words_pi_angle_reduce_iff
#print axioms s5_words_outward_sqrt_ok_iff
#print axioms s5_words_precision_step_ok_iff
#print axioms s5_words_bigint_ceil_sqrt_ok_iff
#print axioms s5_channel14_domain_ok_iff
#print axioms s5_channel14_weight_ok_iff
#print axioms s5_channel14_gate_step_iff
#print axioms s5_channel14_choi_outward_params_iff
#print axioms s5_channel14_cost_invariant_ok_iff
#print axioms s5_ccx14_gate_ok_iff
#print axioms s5_ccx14_counts_ok_iff
#print axioms s5_ccx14_truth_step_iff
#print axioms s5_ccx14_truth_row_ok_iff
#print axioms s5_ccx14_t_charge_iff
#print axioms s5_ccx14_program_gate_iff
#print axioms s5_plan_cost_prefix_checked_iff
#print axioms s5_plan_cost_ip_modmul_checked_iff
#print axioms s5_plan_cost_pebbling_checked_iff
#print axioms s5_plan_cost_order_finding_settle_iff
#print axioms s5_codec_frame_bounds_ok_iff
#print axioms s5_codec_rfc_ws_iff
#print axioms s5_codec_is_lower_hex_iff
#print axioms s5_codec_number_byte_int_only_iff
#print axioms s5_codec_head_id_len_ok_iff

end ForShor2.OrderFindingS5Bridge
