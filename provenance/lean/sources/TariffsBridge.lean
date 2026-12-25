import TariffsCore
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `tariffs` (`TariffsBridge.lean`)

Proves FULL totality + exact mathematical specifications directly over EVERY `pub fn`
(`3 / 3`) of the Charon/Aeneas-extracted shipped Layer-1 Verus kernel `TariffsCore.lean`
(`ForShor-Rust@3e03270`: `crates/kernel/tariffs/src/lib.rs`,
SHA-256 `2e19ba68eb88e0761c87363a06479c6151f7916cc27f69cd37d6f77d77533de1`):

  1. `leaf`     — exact PP/PTP leaf prices on `1 ≤ w ≤ 2048` + `(0, 0, 0)` out-of-range guard (R-03)
  2. `negation` — exact match to upstream `ForShor` `cuccaroModAddResources` / `negateToffoliGates`
  3. `adder`    — exact Gidney AND-pair count (sliced and unsliced)

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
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

/-- **WB-05 (`tariffs::leaf`, closes Refuter R-03):**
Totality + exact PP/PTP leaf prices on `1 ≤ w ≤ 2048` and explicit `(0, 0, 0)` out-of-range guard. -/
theorem s5_tariffs_leaf_spec (width : Std.U32) (triple : Bool) :
    ∃ res : Std.U64 × Std.U64 × Std.U64,
      tariffs.leaf width triple = ok res ∧
      ((width.val = 0 ∨ 2048 < width.val) → res = (0#u64, 0#u64, 0#u64)) ∧
      ((1 ≤ width.val ∧ width.val ≤ 2048) →
        if triple then
          res.1.val = 12 * width.val ^ 2 - 6 * width.val ∧
          res.2.1.val = 20 * width.val - 8 ∧
          res.2.2.val = 3 * width.val - 2
        else
          res.1.val = 4 * width.val ^ 2 - 2 * width.val ∧
          res.2.1.val = 8 * width.val - 4 ∧
          res.2.2.val = 2 * width.val) :=
  wp_to_exists (by
    unfold tariffs.leaf
    have hu64 := u64_max_val
    by_cases h0 : width = 0#u32
    · rw [ite_eq_left h0, WP.spec_ok]
      have hw0 : width.val = 0 := by rw [h0]; decide
      exact ⟨fun _ => rfl, fun ⟨h1, _⟩ => absurd h1 (by omega)⟩
    · rw [ite_eq_right h0]
      have hw_pos : 1 ≤ width.val := by
        have hne : width.val ≠ 0 := fun hz => h0 (UScalar.eq_of_val_eq (by simpa using hz))
        omega
      by_cases hgt : width > 2048#u32
      · rw [ite_eq_left hgt, WP.spec_ok]
        have hwgt : 2048 < width.val := by scalar_tac
        exact ⟨fun _ => rfl, fun ⟨_, hle⟩ => absurd hle (by omega)⟩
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
          refine ⟨fun hor => by rcases hor with h | h <;> omega, fun _ => ?_⟩
          refine ⟨?_, ?_, ?_⟩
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
          refine ⟨fun hor => by rcases hor with h | h <;> omega, fun _ => ?_⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [hi2.1, hi, hi1, h4, h2, hsq_val, hwcast]
          · rw [hi4.1, hi3, h8, h4, hwcast]
          · rw [hi1, h2, hwcast])

/-- Algebraic equivalence of `tariffs::leaf` with Verus `product` / `fold` formulas. -/
theorem s5_tariffs_leaf_matches_verus_formulas (width : Std.U32) (triple : Bool)
    (hw1 : 1 ≤ width.val) (hw2 : width.val ≤ 2048) :
    ∃ res : Std.U64 × Std.U64 × Std.U64,
      tariffs.leaf width triple = ok res ∧
      res.1.val = 2 * (productCost width.val width.val +
        if triple then productCost (2 * width.val) width.val else 0) ∧
      res.2.1.val = 2 * (2 * foldCost width.val +
        if triple then foldCost width.val + foldCost (2 * width.val) else 0) ∧
      res.2.2.val = if triple then 3 * width.val - 2 else 2 * width.val := by
  obtain ⟨res, hres, _, hin⟩ := s5_tariffs_leaf_spec width triple
  refine ⟨res, hres, ?_⟩
  have h := hin ⟨hw1, hw2⟩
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

/-- **WB-06a (`tariffs::negation` = upstream `ForShor` ResourceModel):**
Exact identity with `cuccaroModAddToffoli` (scratch) and `negateToffoliGates`
for ALL `width : Std.U32`. -/
theorem s5_tariffs_negation_spec (width : Std.U32) (scratch : Bool) :
    ∃ t : Std.U64,
      tariffs.negation width scratch = ok t ∧
      t.val = if scratch then
        cuccaroModAddToffoli width.val
      else
        negateToffoliGates width.val :=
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
        rw [WP.spec_ok, u64_sat_sub_val, hi1, h12, h28, hwcast]
        unfold negateToffoliGates
        rw [ite_eq_left hmod0]
      · rw [ite_eq_right heven]
        have hmod_ne0 : width.val % 2 ≠ 0 := fun hz =>
          heven (UScalar.eq_of_val_eq (by rw [hrem_eq, hz]; decide))
        have h10 : (10#u64 : Std.U64).val = 10 := by decide
        have h18 : (18#u64 : Std.U64).val = 18 := by decide
        apply WP.spec_bind (U64.mul_spec (by rw [h10, hwcast]; omega)); intro i1 hi1
        rw [WP.spec_ok, u64_sat_sub_val, hi1, h10, h18, hwcast]
        unfold negateToffoliGates
        rw [ite_eq_right hmod_ne0])

/-- **WB-06b (`tariffs::adder`):** Exact Gidney AND-pair count (sliced & unsliced). -/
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

end ForShor2.TariffsBridge
