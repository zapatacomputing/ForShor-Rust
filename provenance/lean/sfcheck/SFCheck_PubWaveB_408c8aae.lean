import DispatchBridge
import TariffsBridge
import BorrowPrimBridge
import NativeGuardsBridge
import GuardBridge
import Layer1WaveBNonVacuity

-- DispatchBridge (4 public theorems)
#print axioms ForShor2.DispatchBridge.s5_dispatch_select_spec
#print axioms ForShor2.DispatchBridge.s5_dispatch_descending_iff
#print axioms ForShor2.DispatchBridge.s5_dispatch_tree_valid_iff
#print axioms ForShor2.DispatchBridge.s5_dispatch_tree_valid_iff_lowering_tree

-- TariffsBridge (4 public theorems)
#print axioms ForShor2.TariffsBridge.s5_tariffs_leaf_spec
#print axioms ForShor2.TariffsBridge.s5_tariffs_leaf_matches_verus_formulas
#print axioms ForShor2.TariffsBridge.s5_tariffs_negation_spec
#print axioms ForShor2.TariffsBridge.s5_tariffs_adder_spec

-- BorrowPrimBridge (7 public theorems)
#print axioms ForShor2.BorrowPrimBridge.s5_borrow_split_spec
#print axioms ForShor2.BorrowPrimBridge.s5_borrow_residue_spec
#print axioms ForShor2.BorrowPrimBridge.s5_borrow_term_spec
#print axioms ForShor2.BorrowPrimBridge.s5_borrow_term_adders_spec
#print axioms ForShor2.BorrowPrimBridge.s5_borrow_taps_spec
#print axioms ForShor2.BorrowPrimBridge.s5_borrow_compensation_spec
#print axioms ForShor2.BorrowPrimBridge.s5_borrow_triple_grid_spec

-- NativeGuardsBridge (15 public theorems)
#print axioms ForShor2.NativeGuardsBridge.s5_iqft_layer_spec
#print axioms ForShor2.NativeGuardsBridge.s5_qft_control_spec
#print axioms ForShor2.NativeGuardsBridge.s5_iqft_pairs_spec
#print axioms ForShor2.NativeGuardsBridge.s5_dyadic_work_spec
#print axioms ForShor2.NativeGuardsBridge.s5_error_fits_spec
#print axioms ForShor2.NativeGuardsBridge.s5_owner_fits_iff
#print axioms ForShor2.NativeGuardsBridge.s5_replace_capacity_spec
#print axioms ForShor2.NativeGuardsBridge.s5_phase_site_iff
#print axioms ForShor2.NativeGuardsBridge.s5_phase_observed_iff
#print axioms ForShor2.NativeGuardsBridge.s5_pair_at_spec
#print axioms ForShor2.NativeGuardsBridge.s5_primitive_at_spec
#print axioms ForShor2.NativeGuardsBridge.s5_signed_weight_spec
#print axioms ForShor2.NativeGuardsBridge.s5_charge_occurrences_spec
#print axioms ForShor2.NativeGuardsBridge.s5_rotation_uses_spec
#print axioms ForShor2.NativeGuardsBridge.s5_phase_key_spec

-- GuardBridge (17 public theorems)
#print axioms ForShor2.GuardBridge.s5_guard_compatible_spec
#print axioms ForShor2.GuardBridge.s5_guard_identical_iff
#print axioms ForShor2.GuardBridge.s5_guard_seal_spec
#print axioms ForShor2.GuardBridge.fs5Frame_injective
#print axioms ForShor2.GuardBridge.s5_guard_decimal_extend_spec
#print axioms ForShor2.GuardBridge.s5_guard_decimal_threshold_spec
#print axioms ForShor2.GuardBridge.s5_guard_working_width_spec
#print axioms ForShor2.GuardBridge.s5_guard_local_terms_spec
#print axioms ForShor2.GuardBridge.s5_guard_check_peak_iff
#print axioms ForShor2.GuardBridge.s5_guard_sum_add_spec
#print axioms ForShor2.GuardBridge.s5_guard_sum_equal_nat_iff
#print axioms ForShor2.GuardBridge.s5_guard_rooted_iff
#print axioms ForShor2.GuardBridge.rooted_reachable_from_zero
#print axioms ForShor2.GuardBridge.s5_guard_layout_check_segment_iff
#print axioms ForShor2.GuardBridge.s5_guard_cache_same_ops_iff
#print axioms ForShor2.GuardBridge.s5_guard_cache_same_points_iff
#print axioms ForShor2.GuardBridge.guard_strict_width_reconciles_unique

-- Layer1WaveBNonVacuity (5 public theorems)
#print axioms ForShor2.Layer1WaveBNonVacuity.nv_dispatch_pos_and_neg
#print axioms ForShor2.Layer1WaveBNonVacuity.nv_tariffs_pos_and_neg
#print axioms ForShor2.Layer1WaveBNonVacuity.nv_borrow_primitive_pos_and_neg
#print axioms ForShor2.Layer1WaveBNonVacuity.nv_native_guards_pos_and_neg
#print axioms ForShor2.Layer1WaveBNonVacuity.nv_guard_pos_and_neg
