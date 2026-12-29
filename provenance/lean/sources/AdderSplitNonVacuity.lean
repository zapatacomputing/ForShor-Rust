import AdderSplitBridge

/-!
# Non-Vacuity Witnesses for `AdderSplitBridge` (`AdderSplitNonVacuity.lean`)
-/

open Aeneas Aeneas.Std Result adder_split ForShorRust.AdderSplitBridge

namespace ForShorRust.AdderSplitNonVacuity

theorem witness_w128 :
    ∃ res, adder_split.adder_split 128#u32 false Pool.HalfDelta = ok res ∧
      res.1.val = 1012 ∧ res.2.val = 1 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_adder_split_spec 128#u32 false Pool.HalfDelta
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

theorem witness_w2048 :
    ∃ res, adder_split.adder_split 2048#u32 false Pool.HalfDelta = ok res ∧
      res.1.val = 16372 ∧ res.2.val = 1 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_adder_split_spec 2048#u32 false Pool.HalfDelta
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

theorem witness_w16384 :
    ∃ res, adder_split.adder_split 16384#u32 false Pool.HalfDelta = ok res ∧
      res.1.val = 131060 ∧ res.2.val = 1 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_adder_split_spec 16384#u32 false Pool.HalfDelta
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

theorem witness_circuit_cuccaro_2049 :
    ∃ res, adder_split.adder_circuit 2049#u64 false = ok res ∧
      res.1.val = 4095 ∧ res.2.val = 1 := by
  obtain ⟨res, hok, hu, ha⟩ := s5_adder_circuit_spec 2049#u64 false (by decide)
  refine ⟨res, hok, ?_, ?_⟩
  · rw [hu]; decide +kernel
  · rw [ha]; decide +kernel

theorem witness_circuit_gidney_4398 :
    ∃ res, adder_split.adder_circuit 4398#u64 true = ok res ∧
      res.1.val = 4397 ∧ res.2.val = 4397 := by
  obtain ⟨res, hok, hu, ha⟩ := s5_adder_circuit_spec 4398#u64 true (by decide)
  refine ⟨res, hok, ?_, ?_⟩
  · rw [hu]; decide +kernel
  · rw [ha]; decide +kernel

/-- Negative control: `width = 1` (< 2) charges `(0, 0)`. -/
theorem neg_width_one :
    ∃ res, adder_split.adder_split 1#u32 false Pool.HalfDelta = ok res ∧
      res.1.val = 0 ∧ res.2.val = 0 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_adder_split_spec 1#u32 false Pool.HalfDelta
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

end ForShorRust.AdderSplitNonVacuity
