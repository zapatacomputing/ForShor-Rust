import HrsSignedLeafBridge

/-!
# Non-Vacuity Witnesses for `HrsSignedLeafBridge` (`HrsSignedLeafNonVacuity.lean`)
-/

open Aeneas Aeneas.Std Result hrs_signed_leaf ForShorRust.HrsSignedLeafBridge

namespace ForShorRust.HrsSignedLeafNonVacuity

theorem witness_w13 :
    ∃ res, hrs_signed_leaf.hrs_signed_leaf 13#u32 = ok res ∧
      res.1.val = 2704 ∧ res.2.val = 53 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_hrs_signed_leaf_spec 13#u32
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

theorem witness_w64 :
    ∃ res, hrs_signed_leaf.hrs_signed_leaf 64#u32 = ok res ∧
      res.1.val = 65536 ∧ res.2.val = 257 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_hrs_signed_leaf_spec 64#u32
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

theorem witness_w2048 :
    ∃ res, hrs_signed_leaf.hrs_signed_leaf 2048#u32 = ok res ∧
      res.1.val = 67108864 ∧ res.2.val = 8193 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_hrs_signed_leaf_spec 2048#u32
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

theorem witness_cma_qubits_16 :
    ∃ q, hrs_signed_leaf.cma_leaf_qubits 16#u32 16#u32 44#u32 false = ok q ∧
      q.val = 74 := by
  obtain ⟨q, hok, hq⟩ := s5_cma_leaf_qubits_spec 16#u32 16#u32 44#u32 false
  refine ⟨q, hok, ?_⟩
  rw [hq]; decide +kernel

/-- Negative control: `width = 0` charges `(0, 0)`. -/
theorem neg_width_zero :
    ∃ res, hrs_signed_leaf.hrs_signed_leaf 0#u32 = ok res ∧
      res.1.val = 0 ∧ res.2.val = 0 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_hrs_signed_leaf_spec 0#u32
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

end ForShorRust.HrsSignedLeafNonVacuity
