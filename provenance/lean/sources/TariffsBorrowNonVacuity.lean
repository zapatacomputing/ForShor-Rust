import TariffsBridge
import BorrowPrimBridge

/-!
# Non-Vacuity Witnesses for Shipped `TariffsBridge` & `BorrowPrimBridge` (`TariffsBorrowNonVacuity.lean`)
-/

open Aeneas Aeneas.Std Result tariffs borrow_primitive ForShor2.TariffsBridge ForShor2.BorrowPrimBridge

namespace ForShor2.TariffsBorrowNonVacuity

theorem nv_tariffs_leaf_2048_pp :
    ∃ t, tariffs.leaf 2048#u32 false = ok (some t) ∧
      t.1.val = 16773120 ∧ t.2.1.val = 16380 ∧ t.2.2.val = 4096 := by
  obtain ⟨res, hok, h1, h2, h3⟩ := s5_tariffs_leaf_matches_verus_formulas 2048#u32 false (by decide) (by decide)
  refine ⟨res, hok, ?_, ?_, ?_⟩
  · rw [h1]; decide +kernel
  · rw [h2]; decide +kernel
  · rw [h3]; decide +kernel

theorem nv_tariffs_leaf_out_of_range :
    tariffs.leaf 0#u32 false = ok none ∧ tariffs.leaf 2049#u32 true = ok none := by
  constructor
  · obtain ⟨res, hok, hnone, _⟩ := s5_tariffs_leaf_spec 0#u32 false
    have : res = none := hnone.mpr (Or.inl rfl)
    rw [← this]; exact hok
  · obtain ⟨res, hok, hnone, _⟩ := s5_tariffs_leaf_spec 2049#u32 true
    have : res = none := hnone.mpr (Or.inr (by decide))
    rw [← this]; exact hok

theorem nv_tariffs_negation_table_and_2048 :
    (∃ t, tariffs.negation 4#u32 false = ok t ∧ t.val = 9) ∧
    (∃ t, tariffs.negation 2048#u32 false = ok t ∧ t.val = 24548) := by
  constructor
  · obtain ⟨t, hok, hv⟩ := s5_tariffs_negation_spec 4#u32 false
    exact ⟨t, hok, by rw [hv]; decide +kernel⟩
  · obtain ⟨t, hok, hv⟩ := s5_tariffs_negation_matches_upstream 2048#u32 (Or.inr (by decide))
    exact ⟨t, hok, by rw [hv]; decide +kernel⟩

theorem nv_borrow_term_adders_2048 :
    (∃ r, borrow_primitive.term_adders 2048#u32 false = ok r ∧ r.1.val = 8190 ∧ r.2.1.val = 0 ∧ r.2.2.val = 0) ∧
    (∃ r, borrow_primitive.term_adders 2048#u32 true = ok r ∧ r.1.val = 0 ∧ r.2.1.val = 4095 ∧ r.2.2.val = 2048) := by
  constructor
  · obtain ⟨r, hok, _, hpos⟩ := s5_borrow_term_adders_spec 2048#u32 false
    have h := hpos (by decide)
    simp only [Bool.false_eq_true, ite_false] at h
    exact ⟨r, hok, by rw [h.1]; decide, h.2.1, h.2.2⟩
  · obtain ⟨r, hok, _, hpos⟩ := s5_borrow_term_adders_spec 2048#u32 true
    have h := hpos (by decide)
    simp only [ite_true] at h
    exact ⟨r, hok, h.1, by rw [h.2.1]; decide, by rw [h.2.2]; decide⟩

end ForShor2.TariffsBorrowNonVacuity
