import ProductKernelBridge
import ExactBudgetBridge
import WideCheckBridge
import ColumnCheckBridge
import MethodRulesBridge
import Layer1WaveANonVacuity

-- ProductKernelBridge (9 public theorems)
#print axioms ForShor2.ProductKernelBridge.s5_narrow_spec
#print axioms ForShor2.ProductKernelBridge.s5_valid_op_iff
#print axioms ForShor2.ProductKernelBridge.s5_checkpoints_spec
#print axioms ForShor2.ProductKernelBridge.s5_add_scaled_spec
#print axioms ForShor2.ProductKernelBridge.s5_exact_right_spec
#print axioms ForShor2.ProductKernelBridge.s5_multiply_spec
#print axioms ForShor2.ProductKernelBridge.s5_plan_step_spec
#print axioms ForShor2.ProductKernelBridge.s5_plan_step_range
#print axioms ForShor2.ProductKernelBridge.s5_exact_right_refuses_indivisible

-- ExactBudgetBridge (8 public theorems)
#print axioms ForShor2.ExactBudgetBridge.s5_initial_spec
#print axioms ForShor2.ExactBudgetBridge.s5_check_pool_iff
#print axioms ForShor2.ExactBudgetBridge.s5_debit_spec
#print axioms ForShor2.ExactBudgetBridge.s5_allocate_spec
#print axioms ForShor2.ExactBudgetBridge.s5_allocate_from_spec
#print axioms ForShor2.ExactBudgetBridge.s5_allocate_rat_conservation
#print axioms ForShor2.ExactBudgetBridge.s5_allocate_from_rat_conservation
#print axioms ForShor2.ExactBudgetBridge.s5_allocate_refuses_exhaustion_or_overdraw

-- WideCheckBridge (12 public theorems)
#print axioms ForShor2.WideCheckBridge.s5_wide_append_spec
#print axioms ForShor2.WideCheckBridge.s5_wide_read_spec
#print axioms ForShor2.WideCheckBridge.s5_wide_split_spec
#print axioms ForShor2.WideCheckBridge.s5_wide_product_spec
#print axioms ForShor2.WideCheckBridge.s5_wide_factor_spec
#print axioms ForShor2.WideCheckBridge.s5_wide_unit_spec
#print axioms ForShor2.WideCheckBridge.s5_wide_valid_iff
#print axioms ForShor2.WideCheckBridge.s5_wide_valid_agrees_with_product_kernel
#print axioms ForShor2.WideCheckBridge.s5_wide_initial_row_spec
#print axioms ForShor2.WideCheckBridge.wide_advance_identity
#print axioms ForShor2.WideCheckBridge.wide_magnitude_bound
#print axioms ForShor2.WideCheckBridge.wide_trimmed_zero_iff_empty

-- ColumnCheckBridge (9 public theorems)
#print axioms ForShor2.ColumnCheckBridge.s5_cell_number_spec
#print axioms ForShor2.ColumnCheckBridge.s5_cell_right_spec
#print axioms ForShor2.ColumnCheckBridge.s5_expected_spec
#print axioms ForShor2.ColumnCheckBridge.s5_instruction_spec
#print axioms ForShor2.ColumnCheckBridge.s5_restored_spec
#print axioms ForShor2.ColumnCheckBridge.s5_column_spec
#print axioms ForShor2.ColumnCheckBridge.s5_unique_iff
#print axioms ForShor2.ColumnCheckBridge.s5_column_check_certify_sound
#print axioms ForShor2.ColumnCheckBridge.s5_column_check_certify_refuses_invalid

-- MethodRulesBridge (30 public theorems)
#print axioms ForShor2.MethodRulesBridge.s5_board_ok_iff
#print axioms ForShor2.MethodRulesBridge.s5_board_ok_v2_iff
#print axioms ForShor2.MethodRulesBridge.s5_resolve_spec
#print axioms ForShor2.MethodRulesBridge.s5_twiddle_spec
#print axioms ForShor2.MethodRulesBridge.s5_readout_ok_iff
#print axioms ForShor2.MethodRulesBridge.s5_exponent_owner_spec
#print axioms ForShor2.MethodRulesBridge.s5_live_width_spec
#print axioms ForShor2.MethodRulesBridge.s5_live_width_multi_spec
#print axioms ForShor2.MethodRulesBridge.s5_active_iff
#print axioms ForShor2.MethodRulesBridge.s5_family_ok_iff
#print axioms ForShor2.MethodRulesBridge.s5_kick_ok_iff
#print axioms ForShor2.MethodRulesBridge.s5_power_index_spec
#print axioms ForShor2.MethodRulesBridge.s5_controlled_extra_spec
#print axioms ForShor2.MethodRulesBridge.s5_proper_divisor_iff
#print axioms ForShor2.MethodRulesBridge.s5_factor_event_iff
#print axioms ForShor2.MethodRulesBridge.s5_add_mass_spec
#print axioms ForShor2.MethodRulesBridge.s5_tap_budget_spec
#print axioms ForShor2.MethodRulesBridge.s5_grid_factor_spec
#print axioms ForShor2.MethodRulesBridge.s5_kick_charge_spec
#print axioms ForShor2.MethodRulesBridge.s5_merge_gradient_spec
#print axioms ForShor2.MethodRulesBridge.s5_hybrid_ok_iff
#print axioms ForShor2.MethodRulesBridge.s5_same_iff
#print axioms ForShor2.MethodRulesBridge.s5_parent_ok_iff
#print axioms ForShor2.MethodRulesBridge.s5_ceiling_iff
#print axioms ForShor2.MethodRulesBridge.s5_replace_spec
#print axioms ForShor2.MethodRulesBridge.s5_peak_spec
#print axioms ForShor2.MethodRulesBridge.s5_assemble_spec
#print axioms ForShor2.MethodRulesBridge.s5_feedback_rotations_multi_spec
#print axioms ForShor2.MethodRulesBridge.s5_tap_budget_rat_conservation
#print axioms ForShor2.MethodRulesBridge.s5_feedback_rotations_multi_conservation

-- Layer1WaveANonVacuity (5 public theorems)
#print axioms ForShor2.Layer1WaveANonVacuity.nv_product_kernel_pos_and_neg
#print axioms ForShor2.Layer1WaveANonVacuity.nv_exact_budget_pos_and_neg
#print axioms ForShor2.Layer1WaveANonVacuity.nv_column_check_toom2_pos_and_neg
#print axioms ForShor2.Layer1WaveANonVacuity.nv_wide_check_radix256_pos_and_neg
#print axioms ForShor2.Layer1WaveANonVacuity.nv_method_rules_pos_and_neg
