import AdderSplitCore
import Mathlib.Tactic

/-!
# S5 Bridge for `adder_split` on the Shipped Bytes (`AdderSplitBridge.lean`)

Proves total correctness and exact specifications over `AdderSplitCore.lean`.
-/

open Aeneas Aeneas.Std Result adder_split

namespace ForShorRust.AdderSplitBridge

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

/-- 1. Exact specification of `adder_split`. -/
theorem s5_adder_split_spec (width : Std.U32) (sliced : Bool) (delta : Pool) :
    ∃ res : Std.U128 × Std.U64,
      adder_split.adder_split width sliced delta = ok res ∧
      res.1.val = (if width.val < 2 then 0 else 8 * width.val - 12) ∧
      res.2.val = (if width.val < 2 then 0 else 1) :=
  wp_to_exists (by
    unfold adder_split.adder_split
    have hu128 := u128_max_val
    have hu32 := u32_max_val
    by_cases hlt : width < 2#u32
    · rw [ite_eq_left hlt, WP.spec_ok]
      have hw : width.val < 2 := by scalar_tac
      simp [hw]
    · rw [ite_eq_right hlt]
      have hge : 2 ≤ width.val := by scalar_tac
      have hnw : ¬ width.val < 2 := by omega
      have hw_ub : width.val < 2 ^ 32 := by scalar_tac
      simp only [lift, bind_ok]
      have hwcast : (UScalar.cast .U128 width).val = width.val := by scalar_tac
      have h2 : (2#u128 : Std.U128).val = 2 := by decide
      have h3 : (3#u128 : Std.U128).val = 3 := by decide
      have h4 : (4#u128 : Std.U128).val = 4 := by decide
      apply WP.spec_bind (U128.mul_spec (by rw [h2, hwcast]; omega)); intro i hi
      apply WP.spec_bind (U128.sub_spec (y := 3#u128) (by rw [hi, h2, hwcast, h3]; omega)); intro units ⟨hunits, _⟩
      apply WP.spec_bind (U128.mul_spec (by rw [h4, hunits, hi, h2, hwcast, h3]; omega)); intro t ht
      rw [WP.spec_ok]
      have h1u : (1#u64 : Std.U64).val = 1 := by decide
      simp only [hnw, ite_false, h1u, and_true]
      rw [ht, h4, hunits, hi, h2, hwcast, h3]; omega)

/-- 2. Monotonicity of `adder_split` in width. -/
theorem s5_adder_split_monotone (w1 w2 : Std.U32) (sliced : Bool) (delta : Pool)
    (r1 r2 : Std.U128 × Std.U64)
    (h1 : adder_split.adder_split w1 sliced delta = ok r1)
    (h2 : adder_split.adder_split w2 sliced delta = ok r2)
    (hle : w1.val ≤ w2.val) :
    r1.1.val ≤ r2.1.val ∧ r1.2.val ≤ r2.2.val ∧
    (1 ≤ w1.val → w1.val < w2.val → r1.1.val < r2.1.val) := by
  obtain ⟨r1', h1', ht1, hq1⟩ := s5_adder_split_spec w1 sliced delta
  obtain ⟨r2', h2', ht2, hq2⟩ := s5_adder_split_spec w2 sliced delta
  have e1 : r1 = r1' := Result.ok_injective (h1.symm.trans h1')
  have e2 : r2 = r2' := Result.ok_injective (h2.symm.trans h2')
  subst e1; subst e2
  rw [ht1, hq1, ht2, hq2]
  by_cases hw1 : w1.val < 2 <;> by_cases hw2 : w2.val < 2 <;> simp only [hw1, hw2, ite_true, ite_false]
  · refine ⟨by omega, by omega, fun _ _ => by omega⟩
  · refine ⟨by omega, by omega, fun _ _ => by omega⟩
  · omega
  · refine ⟨by omega, by omega, fun _ _ => by omega⟩

/-- 3. Additivity of `adder_split_pair`. -/
theorem s5_adder_split_additive (w1 w2 : Std.U32) (sliced : Bool) (delta : Pool) :
    ∃ (r1 r2 rp : Std.U128 × Std.U64),
      adder_split.adder_split w1 sliced delta = ok r1 ∧
      adder_split.adder_split w2 sliced delta = ok r2 ∧
      adder_split.adder_split_pair w1 w2 sliced delta = ok rp ∧
      rp.1.val = r1.1.val + r2.1.val ∧
      rp.2.val = max r1.2.val r2.2.val := by
  obtain ⟨⟨t1, q1⟩, h1, ht1, hq1⟩ := s5_adder_split_spec w1 sliced delta
  obtain ⟨⟨t2, q2⟩, h2, ht2, hq2⟩ := s5_adder_split_spec w2 sliced delta
  refine ⟨(t1, q1), (t2, q2), ?_⟩
  dsimp only at ht1 hq1 ht2 hq2
  have hu128 := u128_max_val
  have hw1_ub : w1.val < 2 ^ 32 := by scalar_tac
  have hw2_ub : w2.val < 2 ^ 32 := by scalar_tac
  have hsum_ok : t1.val + t2.val ≤ U128.max := by
    rw [ht1, ht2, hu128]
    by_cases a : w1.val < 2 <;> by_cases b : w2.val < 2 <;> simp only [a, b, ite_true, ite_false] <;> omega
  obtain ⟨rp, hrp, hp1, hp2⟩ : ∃ rp, adder_split.adder_split_pair w1 w2 sliced delta = ok rp ∧
      rp.1.val = t1.val + t2.val ∧ rp.2.val = max q1.val q2.val :=
    wp_to_exists (by
      unfold adder_split.adder_split_pair
      rw [h1, bind_ok]
      change (do
        let (t2, q2) ← adder_split.adder_split w2 sliced delta
        let q ← if q1 >= q2 then ok q1 else ok q2
        let i ← t1 + t2
        ok (i, q)) ⦃ r => r.1.val = t1.val + t2.val ∧ r.2.val = max q1.val q2.val ⦄
      rw [h2, bind_ok]
      change (do
        let q ← if q1 >= q2 then ok q1 else ok q2
        let i ← t1 + t2
        ok (i, q)) ⦃ r => r.1.val = t1.val + t2.val ∧ r.2.val = max q1.val q2.val ⦄
      by_cases hge : q1 >= q2
      · rw [ite_eq_left hge, bind_ok]
        apply WP.spec_bind (U128.add_spec hsum_ok); intro i hi
        rw [WP.spec_ok]
        have hmax : max q1.val q2.val = q1.val := Nat.max_eq_left (by scalar_tac)
        exact ⟨hi, hmax.symm⟩
      · rw [ite_eq_right hge, bind_ok]
        apply WP.spec_bind (U128.add_spec hsum_ok); intro i hi
        rw [WP.spec_ok]
        have hmax : max q1.val q2.val = q2.val := Nat.max_eq_right (by scalar_tac)
        exact ⟨hi, hmax.symm⟩)
  exact ⟨rp, h1, h2, hrp, hp1, hp2⟩

/-- 4. Exact specification of `adder_circuit` (for `e ≤ 65536`). -/
theorem s5_adder_circuit_spec (e : Std.U64) (gidney : Bool) (he : e.val ≤ 65536) :
    ∃ res : Std.U64 × Std.U64,
      adder_split.adder_circuit e gidney = ok res ∧
      res.1.val = (if e.val < 2 then 0 else if gidney then e.val - 1 else 2 * e.val - 3) ∧
      res.2.val = (if e.val < 2 then 0 else if gidney then e.val - 1 else 1) :=
  wp_to_exists (by
    unfold adder_split.adder_circuit
    have hu64 := u64_max_val
    by_cases hlt : e < 2#u64
    · rw [ite_eq_left hlt, WP.spec_ok]
      have he2 : e.val < 2 := by scalar_tac
      simp [he2]
    · rw [ite_eq_right hlt]
      have hge : 2 ≤ e.val := by scalar_tac
      have hne2 : ¬ e.val < 2 := by omega
      cases gidney with
      | true =>
        change (do let i ← e - 1#u64; ok (i, i)) ⦃ res => _ ⦄
        have h1 : (1#u64 : Std.U64).val = 1 := by decide
        apply WP.spec_bind (U64.sub_spec (y := 1#u64) (by rw [h1]; omega)); intro i ⟨hi, _⟩
        rw [WP.spec_ok]
        simp [hne2, hi, h1]
      | false =>
        change (do let i ← 2#u64 * e; let i1 ← i - 3#u64; ok (i1, 1#u64)) ⦃ res => _ ⦄
        have h1 : (1#u64 : Std.U64).val = 1 := by decide
        have h2 : (2#u64 : Std.U64).val = 2 := by decide
        have h3 : (3#u64 : Std.U64).val = 3 := by decide
        apply WP.spec_bind (U64.mul_spec (by rw [h2]; omega)); intro i hi
        apply WP.spec_bind (U64.sub_spec (y := 3#u64) (by rw [hi, h2, h3]; omega)); intro i1 ⟨hi1, _⟩
        rw [WP.spec_ok]
        simp [hne2, hi1, hi, h1, h2, h3])

end ForShorRust.AdderSplitBridge
