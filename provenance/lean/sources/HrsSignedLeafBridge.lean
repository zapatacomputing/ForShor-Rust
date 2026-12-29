import HrsSignedLeafCore
import Mathlib.Tactic

/-!
# S5 Bridge for `hrs_signed_leaf` on the Shipped Bytes (`HrsSignedLeafBridge.lean`)

Proves total correctness and exact specifications over `HrsSignedLeafCore.lean`.
-/

open Aeneas Aeneas.Std Result hrs_signed_leaf

namespace ForShorRust.HrsSignedLeafBridge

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

/-- 1. Exact specification of `hrs_signed_leaf`. -/
theorem s5_hrs_signed_leaf_spec (width : Std.U32) :
    ∃ res : Std.U128 × Std.U64,
      hrs_signed_leaf.hrs_signed_leaf width = ok res ∧
      res.1.val = (if width.val = 0 then 0 else 16 * width.val * width.val) ∧
      res.2.val = (if width.val = 0 then 0 else 4 * width.val + 1) :=
  wp_to_exists (by
    unfold hrs_signed_leaf.hrs_signed_leaf
    have hu128 := u128_max_val
    have hu64 := u64_max_val
    have hu32 := u32_max_val
    by_cases hz : width = 0#u32
    · rw [ite_eq_left hz, WP.spec_ok]
      have hw0 : width.val = 0 := by scalar_tac
      simp [hw0]
    · rw [ite_eq_right hz]
      have hpos : 0 < width.val := by scalar_tac
      have hnz : width.val ≠ 0 := by omega
      have hw_ub : width.val < 2 ^ 32 := by scalar_tac
      simp only [lift, bind_ok]
      have hw128 : (UScalar.cast .U128 width).val = width.val := by scalar_tac
      have hw64 : (UScalar.cast .U64 width).val = width.val := by scalar_tac
      have h16 : (16#u128 : Std.U128).val = 16 := by decide
      have h4 : (4#u64 : Std.U64).val = 4 := by decide
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      have hsq_ub : width.val * width.val ≤ 2 ^ 64 := by
        have := Nat.mul_le_mul (Nat.le_of_lt hw_ub) (Nat.le_of_lt hw_ub)
        omega
      apply WP.spec_bind (U128.mul_spec (by rw [hw128, hu128]; omega)); intro sq hsq
      apply WP.spec_bind (U128.mul_spec (by rw [h16, hsq, hw128, hu128]; omega)); intro t ht
      apply WP.spec_bind (U64.mul_spec (by rw [h4, hw64]; omega)); intro i hi
      apply WP.spec_bind (U64.add_spec (by rw [hi, h4, hw64, h1]; omega)); intro q hq
      rw [WP.spec_ok]
      simp only [hnz, ite_false]
      refine ⟨?_, ?_⟩
      · rw [ht, h16, hsq, hw128]; ring
      · rw [hq, hi, h4, hw64, h1])

/-- 2. `hrs_signed_leaf` qubit count exceeds the Lean 0-ancilla baseline `2w + 1` by `2w` workspace qubits. -/
theorem s5_hrs_leaf_q_at_least_lean_zero_ancilla (width : Std.U32) (res : Std.U128 × Std.U64)
    (hok : hrs_signed_leaf.hrs_signed_leaf width = ok res)
    (hpos : 0 < width.val) :
    res.2.val = (2 * width.val + 1) + 2 * width.val ∧ 2 * width.val + 1 ≤ res.2.val := by
  obtain ⟨res', hok', _, hq⟩ := s5_hrs_signed_leaf_spec width
  have heq : res = res' := Result.ok_injective (hok.symm.trans hok')
  subst heq
  have hnz : width.val ≠ 0 := by omega
  rw [hq, ite_eq_right hnz]
  omega

/-- 3. Exact specification of `cma_leaf_qubits`. -/
theorem s5_cma_leaf_qubits_spec (lx lz width : Std.U32) (controlled : Bool) :
    ∃ q : Std.U64,
      hrs_signed_leaf.cma_leaf_qubits lx lz width controlled = ok q ∧
      q.val = (lx.val + lz.val) +
        max (2 * lz.val + 1) ((if controlled then lx.val + lz.val else 0) + (width.val - 2)) :=
  wp_to_exists (by
    unfold hrs_signed_leaf.cma_leaf_qubits
    have hu64 := u64_max_val
    have hlx : lx.val < 2 ^ 32 := by scalar_tac
    have hlz : lz.val < 2 ^ 32 := by scalar_tac
    have hw : width.val < 2 ^ 32 := by scalar_tac
    simp only [lift, bind_ok]
    have hx64 : (UScalar.cast .U64 lx).val = lx.val := by scalar_tac
    have hz64 : (UScalar.cast .U64 lz).val = lz.val := by scalar_tac
    have hw64 : (UScalar.cast .U64 width).val = width.val := by scalar_tac
    have h2 : (2#u64 : Std.U64).val = 2 := by decide
    have h1 : (1#u64 : Std.U64).val = 1 := by decide
    have h0 : (0#u64 : Std.U64).val = 0 := by decide
    apply WP.spec_bind (U64.add_spec (by rw [hx64, hz64]; omega)); intro n hn
    have hctrl : ∃ cq : Std.U64, (if controlled then ok n else ok 0#u64) = ok cq ∧
        cq.val = (if controlled then lx.val + lz.val else 0) := by
      cases controlled <;> refine ⟨_, rfl, ?_⟩
      · exact h0
      · simp [hn, hx64, hz64]
    obtain ⟨cq, hcq, hcqv⟩ := hctrl
    rw [hcq, bind_ok]
    have hwsub : ∃ ws : Std.U64,
        (if UScalar.cast .U64 width >= 2#u64 then UScalar.cast .U64 width - 2#u64 else ok 0#u64) = ok ws ∧
        ws.val = width.val - 2 := by
      by_cases hge : UScalar.cast .U64 width >= 2#u64
      · rw [ite_eq_left hge]
        have hw2 : 2 ≤ width.val := by scalar_tac
        exact wp_to_exists (by
          refine WP.spec_mono (U64.sub_spec (y := 2#u64) (by rw [hw64, h2]; omega)) ?_
          intro ws ⟨hws, _⟩
          rw [hws, hw64, h2])
      · rw [ite_eq_right hge]
        have hw2 : width.val < 2 := by scalar_tac
        exact ⟨0#u64, rfl, by rw [h0]; omega⟩
    obtain ⟨ws, hws, hwsv⟩ := hwsub
    rw [hws, bind_ok]
    apply WP.spec_bind (U64.mul_spec (by rw [h2, hz64]; omega)); intro i hi
    apply WP.spec_bind (U64.add_spec (by rw [hi, h2, hz64, h1]; omega)); intro lhs hlhs
    apply WP.spec_bind (U64.add_spec (by rw [hcqv, hwsv]; cases controlled <;> simp <;> omega)); intro rhs hrhs
    by_cases hgt : lhs > rhs
    · rw [ite_eq_left hgt, bind_ok]
      refine WP.spec_mono (U64.add_spec (by rw [hn, hx64, hz64, hlhs, hi, h2, h1]; omega)) ?_
      intro q hq
      have hmax : max (2 * lz.val + 1) ((if controlled then lx.val + lz.val else 0) + (width.val - 2)) =
          2 * lz.val + 1 := by
        apply Nat.max_eq_left
        have : rhs.val < lhs.val := by scalar_tac
        rw [hlhs, hi, h2, hz64, h1, hrhs, hcqv, hwsv] at this
        omega
      rw [hq, hn, hx64, hz64, hlhs, hi, hz64, h2, h1, hmax]
    · rw [ite_eq_right hgt, bind_ok]
      refine WP.spec_mono (U64.add_spec (by rw [hn, hx64, hz64, hrhs, hcqv, hwsv]; cases controlled <;> simp <;> omega)) ?_
      intro q hq
      have hmax : max (2 * lz.val + 1) ((if controlled then lx.val + lz.val else 0) + (width.val - 2)) =
          (if controlled then lx.val + lz.val else 0) + (width.val - 2) := by
        apply Nat.max_eq_right
        have : lhs.val ≤ rhs.val := by scalar_tac
        rw [hlhs, hi, h2, hz64, h1, hrhs, hcqv, hwsv] at this
        omega
      rw [hq, hn, hx64, hz64, hrhs, hcqv, hwsv, hmax])

end ForShorRust.HrsSignedLeafBridge
