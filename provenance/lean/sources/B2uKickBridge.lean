import B2uKickCore
import Mathlib.Tactic

/-!
# S5 Bridge for `b2u_kick` on the Shipped Bytes (`B2uKickBridge.lean`)

Proves total correctness and exact mathematical specifications over all 4 extracted
functions in `B2uKickCore.lean`.
-/

open Aeneas Aeneas.Std Result b2u_kick

namespace ForShorRust.B2uKickBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u128_max_val : U128.max = 2 ^ 128 - 1 := by scalar_tac
private theorem u64_max_val : U64.max = 2 ^ 64 - 1 := by scalar_tac
private theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by scalar_tac

/-- 1. Exact specification of `b2u_kick`. -/
theorem s5_b2u_kick_spec (taps : Std.U64) (bits : Std.U32) (kicked : Bool) :
    ∃ res : Std.U128 × Std.U64,
      b2u_kick.b2u_kick taps bits kicked = ok res ∧
      res.1.val = (if !kicked ∨ bits.val < 3 then 0 else taps.val * (4 * (bits.val - 3) + 1)) ∧
      res.2.val = (if !kicked ∨ bits.val < 3 then 0 else bits.val - 3) :=
  wp_to_exists (by
    unfold b2u_kick.b2u_kick
    have hu128 := u128_max_val
    have hu64 := u64_max_val
    have hu32 := u32_max_val
    cases kicked with
    | false =>
      change ok (0#u128, 0#u64) ⦃ res => _ ⦄
      rw [WP.spec_ok]
      simp
    | true =>
      simp only [ite_true]
      by_cases hlt : bits < 3#u32
      · rw [ite_eq_left hlt, WP.spec_ok]
        have hb : bits.val < 3 := by scalar_tac
        simp [hb]
      · rw [ite_eq_right hlt]
        have hge : 3 ≤ bits.val := by scalar_tac
        have hnb : ¬ bits.val < 3 := by omega
        have h3 : (3#u32 : Std.U32).val = 3 := by decide
        have h4 : (4#u128 : Std.U128).val = 4 := by decide
        have h1 : (1#u128 : Std.U128).val = 1 := by decide
        apply WP.spec_bind (U32.sub_spec (y := 3#u32) (by rw [h3]; omega)); intro i ⟨hi, _⟩
        simp only [lift, bind_ok]
        have hslots : (UScalar.cast .U64 i).val = i.val := by scalar_tac
        have hi1 : (UScalar.cast .U128 (UScalar.cast .U64 i)).val = i.val := by
          have : (UScalar.cast .U128 (UScalar.cast .U64 i)).val = (UScalar.cast .U64 i).val := by scalar_tac
          rw [this, hslots]
        have ht128 : (UScalar.cast .U128 taps).val = taps.val := by scalar_tac
        have hbits_ub : bits.val < 2 ^ 32 := by scalar_tac
        have htaps_ub : taps.val < 2 ^ 64 := by scalar_tac
        apply WP.spec_bind (U128.mul_spec (by rw [h4, hi1, hi, h3]; omega)); intro i2 hi2
        apply WP.spec_bind (U128.add_spec (by rw [hi2, h4, hi1, hi, h3, h1]; omega)); intro per_site hps
        have hmul_ub : (UScalar.cast .U128 taps).val * per_site.val ≤ U128.max := by
          rw [ht128, hps, hi2, h4, hi1, hi, h3, h1, hu128]
          have hps_ub : 4 * (bits.val - 3) + 1 ≤ 2 ^ 35 := by omega
          have hprod := Nat.mul_le_mul (Nat.le_of_lt htaps_ub) hps_ub
          omega
        apply WP.spec_bind (U128.mul_spec hmul_ub); intro total_t htt
        rw [WP.spec_ok]
        simp only [Bool.not_true, Bool.false_eq_true, hnb, or_self, ite_false]
        refine ⟨?_, ?_⟩
        · rw [htt, ht128, hps, hi2, h4, hi1, hi, h3, h1]
        · rw [hslots, hi, h3])

/-- 2. Unkicked scopes carry zero T and zero resident qubits. -/
theorem s5_b2u_carries_only_in_kicked_scopes (taps : Std.U64) (bits : Std.U32) :
    b2u_kick.b2u_kick taps bits false = ok (0#u128, 0#u64) ∧
    b2u_kick.b2u_resident bits false = ok (0#u32, 0#u32) := by
  constructor
  · unfold b2u_kick.b2u_kick; rfl
  · unfold b2u_kick.b2u_resident; rfl

/-- Exact specification of `b2u_resident`. -/
theorem s5_b2u_resident_spec (bits : Std.U32) (kicked : Bool) :
    ∃ res : Std.U32 × Std.U32,
      b2u_kick.b2u_resident bits kicked = ok res ∧
      res.1.val = (if !kicked ∨ bits.val ≤ 3 then 0 else bits.val - 3) ∧
      res.2.val = res.1.val :=
  wp_to_exists (by
    unfold b2u_kick.b2u_resident
    cases kicked with
    | false =>
      change ok (0#u32, 0#u32) ⦃ res => _ ⦄
      rw [WP.spec_ok]
      simp
    | true =>
      simp only [ite_true]
      by_cases hle : bits <= 3#u32
      · rw [ite_eq_left hle, WP.spec_ok]
        have hb : bits.val ≤ 3 := by scalar_tac
        simp [hb]
      · rw [ite_eq_right hle]
        have hgt : 3 < bits.val := by scalar_tac
        have hnb : ¬ bits.val ≤ 3 := by omega
        have h3 : (3#u32 : Std.U32).val = 3 := by decide
        apply WP.spec_bind (U32.sub_spec (y := 3#u32) (by rw [h3]; omega)); intro s ⟨hs, _⟩
        rw [WP.spec_ok]
        simp only [Bool.not_true, Bool.false_eq_true, hnb, or_self, ite_false]
        exact ⟨by rw [hs, h3], trivial⟩)

/-- 3. Exact specification of `b2r_site_t`. -/
theorem s5_b2r_site_t_spec (w : Std.U32) :
    ∃ t : Std.U64,
      b2u_kick.b2r_site_t w = ok t ∧
      t.val = 4 * (w.val - 3) + 1 :=
  wp_to_exists (by
    unfold b2u_kick.b2r_site_t
    have hu64 := u64_max_val
    by_cases hle : w <= 3#u32
    · rw [ite_eq_left hle, WP.spec_ok]
      have hw : w.val ≤ 3 := by scalar_tac
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      rw [h1]; omega
    · rw [ite_eq_right hle]
      have hgt : 3 < w.val := by scalar_tac
      have hw_ub : w.val < 2 ^ 32 := by scalar_tac
      have h3 : (3#u32 : Std.U32).val = 3 := by decide
      have h4 : (4#u64 : Std.U64).val = 4 := by decide
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      apply WP.spec_bind (U32.sub_spec (y := 3#u32) (by rw [h3]; omega)); intro i ⟨hi, _⟩
      simp only [lift, bind_ok]
      have hslots : (UScalar.cast .U64 i).val = i.val := by scalar_tac
      apply WP.spec_bind (U64.mul_spec (by rw [h4, hslots, hi, h3]; omega)); intro i1 hi1
      refine WP.spec_mono (U64.add_spec (by rw [hi1, h4, hslots, hi, h3, h1]; omega)) ?_
      intro t ht
      rw [ht, hi1, h4, hslots, hi, h3, h1])

/-- 4. Exact specification of `cma_step_ands`. -/
theorem s5_cma_step_ands_spec (p w : Std.U32) :
    ∃ a : Std.U64,
      b2u_kick.cma_step_ands p w = ok a ∧
      a.val = min p.val w.val - 2 :=
  wp_to_exists (by
    unfold b2u_kick.cma_step_ands
    by_cases hpw : p < w
    · rw [ite_eq_left hpw, bind_ok]
      have hmin : min p.val w.val = p.val := Nat.min_eq_left (by scalar_tac)
      by_cases hm : p <= 2#u32
      · rw [ite_eq_left hm, WP.spec_ok, hmin]
        have hp2 : p.val ≤ 2 := by scalar_tac
        have h0 : (0#u64 : Std.U64).val = 0 := by decide
        rw [h0]; omega
      · rw [ite_eq_right hm]
        have hp2 : 2 < p.val := by scalar_tac
        have h2 : (2#u32 : Std.U32).val = 2 := by decide
        apply WP.spec_bind (U32.sub_spec (y := 2#u32) (by rw [h2]; omega)); intro i ⟨hi, _⟩
        rw [WP.spec_ok, hmin]
        have hcast : (UScalar.cast .U64 i).val = i.val := by scalar_tac
        rw [hcast, hi, h2]
    · rw [ite_eq_right hpw, bind_ok]
      have hmin : min p.val w.val = w.val := Nat.min_eq_right (by scalar_tac)
      by_cases hm : w <= 2#u32
      · rw [ite_eq_left hm, WP.spec_ok, hmin]
        have hw2 : w.val ≤ 2 := by scalar_tac
        have h0 : (0#u64 : Std.U64).val = 0 := by decide
        rw [h0]; omega
      · rw [ite_eq_right hm]
        have hw2 : 2 < w.val := by scalar_tac
        have h2 : (2#u32 : Std.U32).val = 2 := by decide
        apply WP.spec_bind (U32.sub_spec (y := 2#u32) (by rw [h2]; omega)); intro i ⟨hi, _⟩
        rw [WP.spec_ok, hmin]
        have hcast : (UScalar.cast .U64 i).val = i.val := by scalar_tac
        rw [hcast, hi, h2])

end ForShorRust.B2uKickBridge
