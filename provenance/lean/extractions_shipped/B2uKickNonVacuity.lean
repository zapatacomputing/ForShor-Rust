import B2uKickBridge

/-!
# Non-Vacuity Witnesses for `B2uKickBridge` (`B2uKickNonVacuity.lean`)
-/

open Aeneas Aeneas.Std Result b2u_kick ForShorRust.B2uKickBridge

namespace ForShorRust.B2uKickNonVacuity

/-- n = 2048 PP ancilla-free walk (`taps = 282_475_249, bits = 44`). -/
theorem witness_pp_af_n2048 :
    ∃ res, b2u_kick.b2u_kick 282475249#u64 44#u32 true = ok res ∧
      res.1.val = 46608416085 ∧ res.2.val = 41 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_b2u_kick_spec 282475249#u64 44#u32 true
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

/-- HRS B2u (`taps = 1_017_476_460, bits = 53`). -/
theorem witness_hrs_b2u_n2048 :
    ∃ res, b2u_kick.b2u_kick 1017476460#u64 53#u32 true = ok res ∧
      res.1.val = 204512768460 ∧ res.2.val = 50 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_b2u_kick_spec 1017476460#u64 53#u32 true
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

/-- Negative control: unkicked scope (`kicked = false`) charges `(0, 0)`. -/
theorem neg_unkicked_zero :
    b2u_kick.b2u_kick 1017476460#u64 53#u32 false = ok (0#u128, 0#u64) ∧
    b2u_kick.b2u_resident 53#u32 false = ok (0#u32, 0#u32) :=
  s5_b2u_carries_only_in_kicked_scopes 1017476460#u64 53#u32

/-- Negative control: `bits < 3` (`bits = 2`) charges `(0, 0)` even when kicked. -/
theorem neg_bits_below_three :
    ∃ res, b2u_kick.b2u_kick 100#u64 2#u32 true = ok res ∧
      res.1.val = 0 ∧ res.2.val = 0 := by
  obtain ⟨res, hok, ht, hq⟩ := s5_b2u_kick_spec 100#u64 2#u32 true
  refine ⟨res, hok, ?_, ?_⟩
  · rw [ht]; decide +kernel
  · rw [hq]; decide +kernel

end ForShorRust.B2uKickNonVacuity
