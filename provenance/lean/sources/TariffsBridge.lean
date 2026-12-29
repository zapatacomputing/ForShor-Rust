import TariffsCore
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `tariffs` (`TariffsBridge.lean`)

Proves FULL totality + exact mathematical specifications directly over EVERY `pub fn`
(`7 / 7`) of the Charon/Aeneas-extracted shipped Layer-1 Verus kernel `TariffsCore.lean`
(`crates/kernel/tariffs/src/lib.rs`,
SHA-256 `c59f8d777cf70ba9c0119c147a908c0fb1053f25f3e635f237d1c07072cf0b68`):

  1. `leaf`             — exact PP/PTP leaf prices on `1 ≤ w ≤ 2048` + `none` out-of-range refusal
  2. `negation`         — exact match to `cuccaroModAddToffoli` (scratch) and `onequbitUnits` (`negateToffoliGates` for `w ≤ 2 ∨ 7 ≤ w` + exact small-width table at `w ∈ {3,4,5,6}`)
  3. `negation_ancilla` — exact ancilla qubit count (`w + 1` scratch, `1` for `w ≥ 4` one-qubit, `0` otherwise)
  4. `adder`            — exact Gidney AND-pair count (sliced and unsliced)
  5. `add_circuit`      — exact `(units, ancilla)` pair for Cuccaro and Gidney adders
  6. `leaf_need`        — exact signed and unsigned 2-operand leaf qubit need
  7. `triple_leaf_need` — exact 3-operand leaf qubit need

Compiled with ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result tariffs

namespace ForShor2.TariffsBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

/-- Verus `tariffs::product(x, y) = 2xy - max(x, y)` in `ℕ`. -/
def productCost (x y : ℕ) : ℕ :=
  2 * x * y - max x y

/-- Verus `tariffs::fold(w) = 2w - 1` in `ℕ`. -/
def foldCost (w : ℕ) : ℕ :=
  w + (w - 1)

/-- Upstream `ForShor` `cuccaroModAddResources(w).toffoli = 2w - 3` (`ResourceModel.lean:193`). -/
def cuccaroModAddToffoli (w : ℕ) : ℕ :=
  2 * w - 3

/-- Upstream `ForShor` `negateToffoliGates(w)` (`ResourceModel.lean:245`). -/
def negateToffoliGates (w : ℕ) : ℕ :=
  if w % 2 = 0 then 12 * w - 28 else 10 * w - 18

/-- Shipped `tariffs::onequbit_units(w)` specification (exact table for `w ≤ 6`, upstream formula for `w ≥ 7`). -/
def onequbitUnits (w : ℕ) : ℕ :=
  if w ≤ 2 then 0
  else if w = 3 then 1
  else if w = 4 then 9
  else if w = 5 then 11
  else if w = 6 then 23
  else negateToffoliGates w

private theorem u64_max_val : U64.max = 2 ^ 64 - 1 := by scalar_tac
private theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by scalar_tac

private theorem u64_sat_sub_val (x y : Std.U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  change (BitVec.ofNat 64 (x.val - y.val)).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_sat_sub_val (x y : Std.U32) :
    (core.num.U32.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 32 := by scalar_tac
  change (BitVec.ofNat 32 (x.val - y.val)).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- 1. `tariffs::leaf`: Totality + exact PP/PTP leaf prices on `1 ≤ w ≤ 2048` and `none` out of range. -/
theorem s5_tariffs_leaf_spec (width : Std.U32) (triple : Bool) :
    ∃ res : Option (Std.U64 × Std.U64 × Std.U64),
      tariffs.leaf width triple = ok res ∧
      (res = none ↔ (width.val = 0 ∨ 2048 < width.val)) ∧
      (∀ t, res = some t →
        1 ≤ width.val ∧ width.val ≤ 2048 ∧
        if triple then
          t.1.val = 12 * width.val ^ 2 - 6 * width.val ∧
          t.2.1.val = 20 * width.val - 8 ∧
          t.2.2.val = 3 * width.val - 2
        else
          t.1.val = 4 * width.val ^ 2 - 2 * width.val ∧
          t.2.1.val = 8 * width.val - 4 ∧
          t.2.2.val = 2 * width.val) :=
  wp_to_exists (by
    unfold tariffs.leaf
    have hu64 := u64_max_val
    by_cases h0 : width = 0#u32
    · rw [ite_eq_left h0, WP.spec_ok]
      have hw0 : width.val = 0 := by rw [h0]; decide
      exact ⟨⟨fun _ => Or.inl hw0, fun _ => rfl⟩, fun t ht => by cases ht⟩
    · rw [ite_eq_right h0]
      have hw_pos : 1 ≤ width.val := by scalar_tac
      by_cases hgt : width > 2048#u32
      · rw [ite_eq_left hgt, WP.spec_ok]
        have hwgt : 2048 < width.val := by scalar_tac
        exact ⟨⟨fun _ => Or.inr hwgt, fun _ => rfl⟩, fun t ht => by cases ht⟩
      · rw [ite_eq_right hgt]
        have hwle : width.val ≤ 2048 := by scalar_tac
        simp only [lift, bind_ok]
        have hwcast : (UScalar.cast .U64 width).val = width.val := by scalar_tac
        have hsq_le : width.val * width.val ≤ 4194304 := by nlinarith
        apply WP.spec_bind (U64.mul_spec (by rw [hwcast]; omega)); intro sqv hsq
        have hsq_val : sqv.val = width.val ^ 2 := by rw [hsq, hwcast, sq]
        cases triple with
        | true =>
          simp only [ite_true]
          have h12 : (12#u64 : Std.U64).val = 12 := by decide
          have h6 : (6#u64 : Std.U64).val = 6 := by decide
          have h20 : (20#u64 : Std.U64).val = 20 := by decide
          have h8 : (8#u64 : Std.U64).val = 8 := by decide
          have h3 : (3#u64 : Std.U64).val = 3 := by decide
          have h2 : (2#u64 : Std.U64).val = 2 := by decide
          apply WP.spec_bind (U64.mul_spec (by rw [h12, hsq, hwcast]; omega)); intro i hi
          apply WP.spec_bind (U64.mul_spec (by rw [h6, hwcast]; omega)); intro i1 hi1
          apply WP.spec_bind (U64.sub_spec (by rw [hi, hi1, h12, h6, hsq, hwcast]; nlinarith)); intro i2 hi2
          apply WP.spec_bind (U64.mul_spec (by rw [h20, hwcast]; omega)); intro i3 hi3
          apply WP.spec_bind (U64.sub_spec (by rw [hi3, h20, h8, hwcast]; omega)); intro i4 hi4
          apply WP.spec_bind (U64.mul_spec (by rw [h3, hwcast]; omega)); intro i5 hi5
          apply WP.spec_bind (U64.sub_spec (by rw [hi5, h3, h2, hwcast]; omega)); intro i6 hi6
          rw [WP.spec_ok]
          refine ⟨Iff.intro (fun h => by cases h) (fun hor => by rcases hor with h | h <;> omega), fun t ht => ?_⟩
          cases ht
          refine ⟨hw_pos, hwle, ?_, ?_, ?_⟩
          · rw [hi2.1, hi, hi1, h12, h6, hsq_val, hwcast]
          · rw [hi4.1, hi3, h20, h8, hwcast]
          · rw [hi6.1, hi5, h3, h2, hwcast]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have h4 : (4#u64 : Std.U64).val = 4 := by decide
          have h2 : (2#u64 : Std.U64).val = 2 := by decide
          have h8 : (8#u64 : Std.U64).val = 8 := by decide
          apply WP.spec_bind (U64.mul_spec (by rw [h4, hsq, hwcast]; omega)); intro i hi
          apply WP.spec_bind (U64.mul_spec (by rw [h2, hwcast]; omega)); intro i1 hi1
          apply WP.spec_bind (U64.sub_spec (by rw [hi, hi1, h4, h2, hsq, hwcast]; nlinarith)); intro i2 hi2
          apply WP.spec_bind (U64.mul_spec (by rw [h8, hwcast]; omega)); intro i3 hi3
          apply WP.spec_bind (U64.sub_spec (by rw [hi3, h8, h4, hwcast]; omega)); intro i4 hi4
          rw [WP.spec_ok]
          refine ⟨Iff.intro (fun h => by cases h) (fun hor => by rcases hor with h | h <;> omega), fun t ht => ?_⟩
          cases ht
          refine ⟨hw_pos, hwle, ?_, ?_, ?_⟩
          · rw [hi2.1, hi, hi1, h4, h2, hsq_val, hwcast]
          · rw [hi4.1, hi3, h8, h4, hwcast]
          · rw [hi1, h2, hwcast])

/-- Algebraic equivalence of `tariffs::leaf` with Verus `product` / `fold` formulas. -/
theorem s5_tariffs_leaf_matches_verus_formulas (width : Std.U32) (triple : Bool)
    (hw1 : 1 ≤ width.val) (hw2 : width.val ≤ 2048) :
    ∃ res : Std.U64 × Std.U64 × Std.U64,
      tariffs.leaf width triple = ok (some res) ∧
      res.1.val = 2 * (productCost width.val width.val +
        if triple then productCost (2 * width.val) width.val else 0) ∧
      res.2.1.val = 2 * (2 * foldCost width.val +
        if triple then foldCost width.val + foldCost (2 * width.val) else 0) ∧
      res.2.2.val = if triple then 3 * width.val - 2 else 2 * width.val := by
  obtain ⟨opt, hres, hnone, hin⟩ := s5_tariffs_leaf_spec width triple
  cases opt with
  | none =>
    have := hnone.mp rfl
    omega
  | some res =>
    refine ⟨res, hres, ?_⟩
    obtain ⟨_, _, h⟩ := hin res rfl
    cases triple with
    | true =>
      simp only [ite_true] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      have hmax1 : max width.val width.val = width.val := Nat.max_self _
      have hmax2 : max (2 * width.val) width.val = 2 * width.val := Nat.max_eq_left (by omega)
      have hsq_ge : width.val ≤ width.val ^ 2 := by nlinarith
      have hprod1 : productCost width.val width.val = 2 * width.val ^ 2 - width.val := by
        unfold productCost; rw [hmax1, sq]; ring_nf
      have hprod2 : productCost (2 * width.val) width.val = 4 * width.val ^ 2 - 2 * width.val := by
        unfold productCost; rw [hmax2, sq]; ring_nf
      refine ⟨?_, ?_, h3⟩
      · rw [h1, hprod1, hprod2]; omega
      · rw [h2]; unfold foldCost; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, add_zero] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      have hmax1 : max width.val width.val = width.val := Nat.max_self _
      have hsq_ge : width.val ≤ width.val ^ 2 := by nlinarith
      have hprod1 : productCost width.val width.val = 2 * width.val ^ 2 - width.val := by
        unfold productCost; rw [hmax1, sq]; ring_nf
      refine ⟨?_, ?_, h3⟩
      · rw [h1, hprod1]; omega
      · rw [h2]; unfold foldCost; omega

/-- 2. `tariffs::negation`: Exact identity with `cuccaroModAddToffoli` (scratch) and `onequbitUnits`. -/
theorem s5_tariffs_negation_spec (width : Std.U32) (scratch : Bool) :
    ∃ t : Std.U64,
      tariffs.negation width scratch = ok t ∧
      t.val = if scratch then
        cuccaroModAddToffoli width.val
      else
        onequbitUnits width.val :=
  wp_to_exists (by
    unfold tariffs.negation
    have hu64 := u64_max_val
    have hu32 := u32_max_val
    have hw_le : width.val ≤ U32.max := by scalar_tac
    have hwcast : (UScalar.cast .U64 width).val = width.val := by scalar_tac
    simp only [lift, bind_ok]
    cases scratch with
    | true =>
      simp only [ite_true]
      have h2 : (2#u64 : Std.U64).val = 2 := by decide
      have h3 : (3#u64 : Std.U64).val = 3 := by decide
      apply WP.spec_bind (U64.mul_spec (by rw [h2, hwcast]; omega)); intro i hi
      rw [WP.spec_ok, u64_sat_sub_val, hi, h2, h3, hwcast]; rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases hw2 : UScalar.cast .U64 width <= 2#u64
      · rw [ite_eq_left hw2, WP.spec_ok]
        have : width.val ≤ 2 := by scalar_tac
        unfold onequbitUnits; rw [ite_eq_left this]; decide
      · rw [ite_eq_right hw2]
        have hgt2 : ¬ width.val ≤ 2 := by scalar_tac
        by_cases hw3 : UScalar.cast .U64 width = 3#u64
        · rw [ite_eq_left hw3, WP.spec_ok]
          have h3 : width.val = 3 := by scalar_tac
          unfold onequbitUnits; simp [h3]
        · rw [ite_eq_right hw3]
          have hne3 : width.val ≠ 3 := by scalar_tac
          by_cases hw4 : UScalar.cast .U64 width = 4#u64
          · rw [ite_eq_left hw4, WP.spec_ok]
            have h4 : width.val = 4 := by scalar_tac
            unfold onequbitUnits; simp [h4]
          · rw [ite_eq_right hw4]
            have hne4 : width.val ≠ 4 := by scalar_tac
            by_cases hw5 : UScalar.cast .U64 width = 5#u64
            · rw [ite_eq_left hw5, WP.spec_ok]
              have h5 : width.val = 5 := by scalar_tac
              unfold onequbitUnits; simp [h5]
            · rw [ite_eq_right hw5]
              have hne5 : width.val ≠ 5 := by scalar_tac
              by_cases hw6 : UScalar.cast .U64 width = 6#u64
              · rw [ite_eq_left hw6, WP.spec_ok]
                have h6 : width.val = 6 := by scalar_tac
                unfold onequbitUnits; simp [h6]
              · rw [ite_eq_right hw6]
                have hne6 : width.val ≠ 6 := by scalar_tac
                have hge7 : 7 ≤ width.val := by omega
                have h2u32 : (2#u32 : Std.U32).val = 2 := by decide
                have h2ne0 : (2#u32 : Std.U32).val ≠ 0 := by decide
                apply WP.spec_bind (U32.rem_spec width h2ne0); intro rem hrem
                have hrem_eq : rem.val = width.val % 2 := by rw [hrem, h2u32]
                by_cases heven : rem = 0#u32
                · rw [ite_eq_left heven]
                  have hmod0 : width.val % 2 = 0 := by
                    have : rem.val = 0 := by rw [heven]; decide
                    omega
                  have h12 : (12#u64 : Std.U64).val = 12 := by decide
                  have h28 : (28#u64 : Std.U64).val = 28 := by decide
                  apply WP.spec_bind (U64.mul_spec (by rw [h12, hwcast]; omega)); intro i1 hi1
                  refine WP.spec_mono (U64.sub_spec (y := 28#u64) (by rw [hi1, h12, h28, hwcast]; omega)) ?_
                  intro res ⟨hres, _⟩
                  unfold onequbitUnits negateToffoliGates
                  simp [hgt2, hne3, hne4, hne5, hne6, hmod0, hres, hi1, h12, h28, hwcast]
                · rw [ite_eq_right heven]
                  have hmod_ne0 : width.val % 2 ≠ 0 := fun hz =>
                    heven (UScalar.eq_of_val_eq (by rw [hrem_eq, hz]; decide))
                  have h10 : (10#u64 : Std.U64).val = 10 := by decide
                  have h18 : (18#u64 : Std.U64).val = 18 := by decide
                  apply WP.spec_bind (U64.mul_spec (by rw [h10, hwcast]; omega)); intro i1 hi1
                  refine WP.spec_mono (U64.sub_spec (y := 18#u64) (by rw [hi1, h10, h18, hwcast]; omega)) ?_
                  intro res ⟨hres, _⟩
                  unfold onequbitUnits negateToffoliGates
                  simp [hgt2, hne3, hne4, hne5, hne6, hmod_ne0, hres, hi1, h10, h18, hwcast])

/-- Outside `w ∈ {3,4,5,6}`, non-scratch `tariffs::negation` matches upstream `negateToffoliGates`. -/
theorem s5_tariffs_negation_matches_upstream (width : Std.U32)
    (hw : width.val ≤ 2 ∨ 7 ≤ width.val) :
    ∃ t : Std.U64,
      tariffs.negation width false = ok t ∧
      t.val = negateToffoliGates width.val := by
  obtain ⟨t, ht, hval⟩ := s5_tariffs_negation_spec width false
  refine ⟨t, ht, ?_⟩
  rw [hval]
  simp only [Bool.false_eq_true, ite_false]
  unfold onequbitUnits
  rcases hw with hle | hge
  · rw [ite_eq_left hle]
    unfold negateToffoliGates
    split_ifs <;> omega
  · simp [show ¬ width.val ≤ 2 by omega, show width.val ≠ 3 by omega,
          show width.val ≠ 4 by omega, show width.val ≠ 5 by omega,
          show width.val ≠ 6 by omega]

/-- Explicit small-width table values at `w ∈ {3,4,5,6}` (`1, 9, 11, 23` vs upstream `12, 20, 32, 44`). -/
theorem s5_tariffs_negation_small_table :
    onequbitUnits 3 = 1 ∧ negateToffoliGates 3 = 12 ∧
    onequbitUnits 4 = 9 ∧ negateToffoliGates 4 = 20 ∧
    onequbitUnits 5 = 11 ∧ negateToffoliGates 5 = 32 ∧
    onequbitUnits 6 = 23 ∧ negateToffoliGates 6 = 44 := by
  decide

/-- 3. `tariffs::negation_ancilla`: Exact ancilla qubit count (`w + 1` scratch, `1` for `w ≥ 4`, `0` otherwise). -/
theorem s5_tariffs_negation_ancilla_spec (width : Std.U32) (scratch : Bool) :
    ∃ q : Std.U64,
      tariffs.negation_ancilla width scratch = ok q ∧
      q.val = (if scratch then width.val + 1 else if 4 ≤ width.val then 1 else 0) :=
  wp_to_exists (by
    unfold tariffs.negation_ancilla
    have hu64 := u64_max_val
    have hw_ub : width.val < 2 ^ 32 := by scalar_tac
    cases scratch with
    | true =>
      simp only [ite_true, lift, bind_ok]
      have hwcast : (UScalar.cast .U64 width).val = width.val := by scalar_tac
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      refine WP.spec_mono (U64.add_spec (by rw [hwcast, h1]; omega)) ?_
      intro q hq
      rw [hq, hwcast, h1]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases hge : width >= 4#u32
      · rw [ite_eq_left hge, WP.spec_ok]
        have hw4 : 4 ≤ width.val := by scalar_tac
        simp [hw4]
      · rw [ite_eq_right hge, WP.spec_ok]
        have hw4 : ¬ 4 ≤ width.val := by scalar_tac
        simp [hw4])

/-- 4. `tariffs::adder`: Exact Gidney AND-pair count (sliced & unsliced). -/
theorem s5_tariffs_adder_spec (width shift : Std.U32) (sliced : Bool) :
    ∃ a : Std.U64,
      tariffs.adder width shift sliced = ok a ∧
      a.val = (if sliced then width.val - shift.val else width.val) - 1 :=
  wp_to_exists (by
    unfold tariffs.adder
    have h1 : (1#u32 : Std.U32).val = 1 := by decide
    cases sliced with
    | true =>
      simp only [ite_true, lift, bind_ok, WP.spec_ok]
      have hcast : (UScalar.cast .U64 (core.num.U32.saturating_sub (core.num.U32.saturating_sub width shift) 1#u32)).val =
          (core.num.U32.saturating_sub (core.num.U32.saturating_sub width shift) 1#u32).val := by scalar_tac
      rw [hcast, u32_sat_sub_val, u32_sat_sub_val, h1]
    | false =>
      simp only [Bool.false_eq_true, ite_false, lift, bind_ok, WP.spec_ok]
      have hcast : (UScalar.cast .U64 (core.num.U32.saturating_sub width 1#u32)).val =
          (core.num.U32.saturating_sub width 1#u32).val := by scalar_tac
      rw [hcast, u32_sat_sub_val, h1])

/-- 5. `tariffs::add_circuit`: Exact `(units, ancilla)` pair for Cuccaro and Gidney adders. -/
theorem s5_tariffs_add_circuit_spec (width shift : Std.U32) (sliced gidney : Bool) :
    ∃ res : Std.U64 × Std.U64,
      tariffs.add_circuit width shift sliced gidney = ok res ∧
      let e := if sliced then width.val - shift.val else width.val
      res.1.val = (if e < 2 then 0 else if gidney then e - 1 else 2 * e - 3) ∧
      res.2.val = (if e < 2 then 0 else if gidney then e - 1 else 1) :=
  wp_to_exists (by
    unfold tariffs.add_circuit
    have hu64 := u64_max_val
    have hw_ub : width.val < 2 ^ 32 := by scalar_tac
    have hw1 : ∃ w1 : Std.U32,
        (if sliced then ok (core.num.U32.saturating_sub width shift) else ok width) = ok w1 ∧
        w1.val = (if sliced then width.val - shift.val else width.val) := by
      cases sliced <;> refine ⟨_, rfl, ?_⟩
      · rfl
      · simp [u32_sat_sub_val]
    obtain ⟨w1, hw1ok, hw1v⟩ := hw1
    rw [hw1ok, bind_ok]
    simp only [lift, bind_ok]
    have hecast : (UScalar.cast .U64 w1).val = w1.val := by scalar_tac
    have hw1_ub : w1.val < 2 ^ 32 := by scalar_tac
    by_cases hlt : UScalar.cast .U64 w1 < 2#u64
    · rw [ite_eq_left hlt, WP.spec_ok]
      have he2 : w1.val < 2 := by scalar_tac
      rw [← hw1v]
      simp [he2]
    · rw [ite_eq_right hlt]
      have hge : 2 ≤ w1.val := by scalar_tac
      have hne2 : ¬ w1.val < 2 := by omega
      rw [← hw1v]
      cases gidney with
      | true =>
        change (do let i ← UScalar.cast .U64 w1 - 1#u64; ok (i, i)) ⦃ res => _ ⦄
        have h1 : (1#u64 : Std.U64).val = 1 := by decide
        apply WP.spec_bind (U64.sub_spec (y := 1#u64) (by rw [hecast, h1]; omega)); intro i ⟨hi, _⟩
        rw [WP.spec_ok]
        simp [hne2, hi, hecast, h1]
      | false =>
        change (do let i ← 2#u64 * UScalar.cast .U64 w1; let i1 ← i - 3#u64; ok (i1, 1#u64)) ⦃ res => _ ⦄
        have h1 : (1#u64 : Std.U64).val = 1 := by decide
        have h2 : (2#u64 : Std.U64).val = 2 := by decide
        have h3 : (3#u64 : Std.U64).val = 3 := by decide
        apply WP.spec_bind (U64.mul_spec (by rw [h2, hecast]; omega)); intro i hi
        apply WP.spec_bind (U64.sub_spec (y := 3#u64) (by rw [hi, h2, hecast, h3]; omega)); intro i1 ⟨hi1, _⟩
        rw [WP.spec_ok]
        simp [hne2, hi1, hi, hecast, h1, h2, h3])

/-- 6. `tariffs::leaf_need`: Exact signed and unsigned 2-operand leaf qubit need. -/
theorem s5_tariffs_leaf_need_spec (x z : Std.U32) (signed : Bool) :
    ∃ q : Std.U64,
      tariffs.leaf_need x z signed = ok q ∧
      q.val = (if signed then min (x.val + 3 * z.val) (z.val + 3 * x.val) + 1
               else x.val + z.val + 2 * max x.val z.val) :=
  wp_to_exists (by
    unfold tariffs.leaf_need
    have hu64 := u64_max_val
    have hx_ub : x.val < 2 ^ 32 := by scalar_tac
    have hz_ub : z.val < 2 ^ 32 := by scalar_tac
    simp only [lift, bind_ok]
    have hx1 : (UScalar.cast .U64 x).val = x.val := by scalar_tac
    have hz1 : (UScalar.cast .U64 z).val = z.val := by scalar_tac
    have h1 : (1#u64 : Std.U64).val = 1 := by decide
    have h2 : (2#u64 : Std.U64).val = 2 := by decide
    have h3 : (3#u64 : Std.U64).val = 3 := by decide
    cases signed with
    | true =>
      simp only [ite_true]
      apply WP.spec_bind (U64.mul_spec (by rw [h3, hz1]; omega)); intro i hi
      apply WP.spec_bind (U64.add_spec (by rw [hx1, hi, h3, hz1]; omega)); intro a ha
      apply WP.spec_bind (U64.mul_spec (by rw [h3, hx1]; omega)); intro i1 hi1
      apply WP.spec_bind (U64.add_spec (by rw [hz1, hi1, h3, hx1]; omega)); intro b hb
      by_cases hlt : a < b
      · rw [ite_eq_left hlt, bind_ok]
        refine WP.spec_mono (U64.add_spec (by rw [ha, hx1, hi, h3, hz1, h1]; omega)) ?_
        intro q hq
        have hmin : min (x.val + 3 * z.val) (z.val + 3 * x.val) = x.val + 3 * z.val := by
          apply Nat.min_eq_left
          have : a.val < b.val := by scalar_tac
          rw [ha, hb, hi, hi1, h3, hx1, hz1] at this
          omega
        rw [hq, ha, hi, h3, hx1, hz1, h1, hmin]
      · rw [ite_eq_right hlt, bind_ok]
        refine WP.spec_mono (U64.add_spec (by rw [hb, hz1, hi1, h3, hx1, h1]; omega)) ?_
        intro q hq
        have hmin : min (x.val + 3 * z.val) (z.val + 3 * x.val) = z.val + 3 * x.val := by
          apply Nat.min_eq_right
          have : b.val ≤ a.val := by scalar_tac
          rw [ha, hb, hi, hi1, h3, hx1, hz1] at this
          omega
        rw [hq, hb, hi1, h3, hx1, hz1, h1, hmin]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply WP.spec_bind (U64.add_spec (by rw [hx1, hz1]; omega)); intro i hi
      by_cases hgt : UScalar.cast .U64 x > UScalar.cast .U64 z
      · rw [ite_eq_left hgt, bind_ok]
        apply WP.spec_bind (U64.mul_spec (by rw [h2, hx1]; omega)); intro i1 hi1
        refine WP.spec_mono (U64.add_spec (by rw [hi, hx1, hz1, hi1, h2]; omega)) ?_
        intro q hq
        have hmax : max x.val z.val = x.val := Nat.max_eq_left (by scalar_tac)
        rw [hq, hi, hx1, hz1, hi1, h2, hx1, hmax]
      · rw [ite_eq_right hgt, bind_ok]
        apply WP.spec_bind (U64.mul_spec (by rw [h2, hz1]; omega)); intro i1 hi1
        refine WP.spec_mono (U64.add_spec (by rw [hi, hx1, hz1, hi1, h2]; omega)) ?_
        intro q hq
        have hmax : max x.val z.val = z.val := Nat.max_eq_right (by scalar_tac)
        rw [hq, hi, hx1, hz1, hi1, h2, hz1, hmax])

/-- 7. `tariffs::triple_leaf_need`: Exact 3-operand leaf qubit need. -/
theorem s5_tariffs_triple_leaf_need_spec (x y z : Std.U32) :
    ∃ q : Std.U64,
      tariffs.triple_leaf_need x y z = ok q ∧
      q.val = 2 * (x.val + y.val) + z.val + 2 * max (x.val + y.val) z.val :=
  wp_to_exists (by
    unfold tariffs.triple_leaf_need
    have hu64 := u64_max_val
    have hx_ub : x.val < 2 ^ 32 := by scalar_tac
    have hy_ub : y.val < 2 ^ 32 := by scalar_tac
    have hz_ub : z.val < 2 ^ 32 := by scalar_tac
    simp only [lift, bind_ok]
    have hx1 : (UScalar.cast .U64 x).val = x.val := by scalar_tac
    have hy1 : (UScalar.cast .U64 y).val = y.val := by scalar_tac
    have hz1 : (UScalar.cast .U64 z).val = z.val := by scalar_tac
    have h2 : (2#u64 : Std.U64).val = 2 := by decide
    apply WP.spec_bind (U64.add_spec (by rw [hx1, hy1]; omega)); intro xy hxy
    apply WP.spec_bind (U64.add_spec (by rw [hxy, hx1, hy1]; omega)); intro i hi
    apply WP.spec_bind (U64.add_spec (by rw [hi, hxy, hx1, hy1, hz1]; omega)); intro i1 hi1
    by_cases hgt : xy > UScalar.cast .U64 z
    · rw [ite_eq_left hgt, bind_ok]
      apply WP.spec_bind (U64.mul_spec (by rw [h2, hxy, hx1, hy1]; omega)); intro i2 hi2
      refine WP.spec_mono (U64.add_spec (by rw [hi1, hi, hxy, hx1, hy1, hz1, hi2, h2]; omega)) ?_
      intro q hq
      have hmax : max (x.val + y.val) z.val = x.val + y.val := by
        apply Nat.max_eq_left
        have : (UScalar.cast .U64 z).val < xy.val := by scalar_tac
        rw [hz1, hxy, hx1, hy1] at this
        omega
      rw [hq, hi1, hi, hi2, h2, hxy, hx1, hy1, hz1, hmax]; ring
    · rw [ite_eq_right hgt, bind_ok]
      apply WP.spec_bind (U64.mul_spec (by rw [h2, hz1]; omega)); intro i2 hi2
      refine WP.spec_mono (U64.add_spec (by rw [hi1, hi, hxy, hx1, hy1, hz1, hi2, h2]; omega)) ?_
      intro q hq
      have hmax : max (x.val + y.val) z.val = z.val := by
        apply Nat.max_eq_right
        have : xy.val ≤ (UScalar.cast .U64 z).val := by scalar_tac
        rw [hz1, hxy, hx1, hy1] at this
        omega
      rw [hq, hi1, hi, hi2, h2, hxy, hx1, hy1, hz1, hmax]; ring)

end ForShor2.TariffsBridge
