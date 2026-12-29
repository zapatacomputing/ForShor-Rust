import BorrowPrimCore
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `borrow_primitive` (`BorrowPrimBridge.lean`)

Proves FULL totality + exact mathematical specifications directly over EVERY `pub fn`
(`7 / 7`) of the Charon/Aeneas-extracted shipped Layer-1 Verus kernel `BorrowPrimCore.lean`
(`crates/kernel/borrow_primitive/src/lib.rs`,
SHA-256 `fe6f886db093e6ed67a42320cbf58bcde62071ae28e5b49292921933a9ee0121`):

  1. `split`        — width conservation & strict child shrinkage on `2 ≤ k ≤ w` + `(0,0)` guard
  2. `residue`      — borrowed-carry width conservation & sign collapse
  3. `term`         — exact NAF digit active bits, static mask, Toffoli/CNOT costs
  4. `term_adders`  — Cuccaro vs Gidney active-bit adder costs
  5. `taps`         — overflow-free flush pricing for all `u32` inputs
  6. `compensation` — equal-width call-child unsigned compensation
  7. `triple_grid`  — CNOT-conjugated equal-width PTP leaf on `w ≤ 2048` + `> 2048` guard

Compiled with ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result borrow_primitive

namespace ForShor2.BorrowPrimBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by scalar_tac
private theorem u64_max_val : U64.max = 2 ^ 64 - 1 := by scalar_tac

private theorem u32_sat_sub_val (x y : Std.U32) :
    (core.num.U32.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 32 := by scalar_tac
  change (BitVec.ofNat 32 (x.val - y.val)).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- 1. `borrow_primitive::split`: Exact width conservation & strict child shrinkage on `2 ≤ k ≤ width`, plus `(0, 0)` fallback. -/
theorem s5_borrow_split_spec (width k : Std.U32) :
    ∃ r : Std.U32 × Std.U32,
      borrow_primitive.split width k = ok r ∧
      ((k.val < 2 ∨ width.val < k.val) → r = (0#u32, 0#u32)) ∧
      ((2 ≤ k.val ∧ k.val ≤ width.val) →
        r.1.val = width.val / k.val ∧
        (k.val - 1) * r.1.val + r.2.val = width.val ∧
        1 ≤ r.1.val ∧ r.1.val ≤ r.2.val ∧ r.2.val < width.val) :=
  wp_to_exists (by
    unfold borrow_primitive.split
    by_cases hklt : k < 2#u32
    · rw [ite_eq_left hklt, WP.spec_ok]
      have hk : k.val < 2 := by scalar_tac
      exact ⟨fun _ => rfl, fun ⟨h2, _⟩ => absurd h2 (by omega)⟩
    · rw [ite_eq_right hklt]
      have hk2 : 2 ≤ k.val := by scalar_tac
      by_cases hkgt : k > width
      · rw [ite_eq_left hkgt, WP.spec_ok]
        have hkw : width.val < k.val := by scalar_tac
        exact ⟨fun _ => rfl, fun ⟨_, hle⟩ => absurd hle (by omega)⟩
      · rw [ite_eq_right hkgt]
        have hkw : k.val ≤ width.val := by scalar_tac
        have hkne0 : k.val ≠ 0 := by omega
        apply WP.spec_bind (U32.div_spec width hkne0); intro low hlow
        have hlow_ge1 : 1 ≤ low.val := by
          rw [hlow]
          exact Nat.div_pos hkw (by omega)
        have hmul_le_w : k.val * low.val ≤ width.val := by
          rw [hlow, mul_comm]
          exact Nat.div_mul_le_self width.val k.val
        have h1u : (1#u32 : Std.U32).val = 1 := by decide
        apply WP.spec_bind (U32.sub_spec (by omega)); intro km1 hkm1
        have hkm1_val : km1.val = k.val - 1 := by omega
        have hkm1_mul_le : (k.val - 1) * low.val + low.val = k.val * low.val := by
          cases k_eq : k.val with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        have hprod_le_w : km1.val * low.val ≤ width.val := by
          rw [hkm1_val]; omega
        have hw_max : width.val ≤ U32.max := by scalar_tac
        apply WP.spec_bind (U32.mul_spec (by omega)); intro prod hprod
        apply WP.spec_bind (U32.sub_spec (by omega)); intro hi hhi
        rw [WP.spec_ok]
        dsimp only
        have hprod_val : prod.val = (k.val - 1) * low.val := by rw [hprod, hkm1_val]
        have hhi_val : hi.val = width.val - prod.val := hhi.1
        have hprod_ge1 : 1 ≤ prod.val := by
          rw [hprod_val]
          have : 1 ≤ k.val - 1 := by omega
          nlinarith
        refine ⟨fun hor => by rcases hor with h | h <;> omega, fun _ => ?_⟩
        refine ⟨hlow, ?_, hlow_ge1, ?_, ?_⟩
        · rw [← hprod_val, hhi_val]; omega
        · omega
        · omega)

/-- 2. `borrow_primitive::residue`: Borrowed-carry width conservation & sign collapse. -/
theorem s5_borrow_residue_spec (width : Std.U32) (signed single : Bool) :
    ∃ r : Std.U32 × Bool × Std.U32,
      borrow_primitive.residue width signed single = ok r ∧
      r.1.val + r.2.2.val = width.val ∧
      r.2.2.val = (if single ∨ width.val = 0 then 0 else 1) ∧
      r.2.1 = (single && signed) :=
  wp_to_exists (by
    unfold borrow_primitive.residue
    cases single with
    | true =>
      simp only [ite_true, Bool.true_and, WP.spec_ok, true_or]
      have h0 : (0#u32 : Std.U32).val = 0 := by decide
      exact ⟨by omega, h0, trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_and, false_or]
      by_cases hw0 : width = 0#u32
      · rw [ite_eq_left hw0, WP.spec_ok]
        have hz : width.val = 0 := by rw [hw0]; decide
        have h0 : (0#u32 : Std.U32).val = 0 := by decide
        dsimp only
        exact ⟨by omega, by simp [hz, h0], rfl⟩
      · rw [ite_eq_right hw0]
        have hnz : width.val ≠ 0 := fun hz => hw0 (UScalar.eq_of_val_eq (by simpa using hz))
        have h1 : (1#u32 : Std.U32).val = 1 := by decide
        apply WP.spec_bind (U32.sub_spec (by omega)); intro i hi
        rw [WP.spec_ok]
        dsimp only
        have hival : i.val = width.val - 1 := by omega
        exact ⟨by omega, by simp [hnz, h1], rfl⟩)

/-- 3. `borrow_primitive::term`: Exact NAF digit active bits, static mask, and Toffoli/CNOT costs. -/
theorem s5_borrow_term_spec (src : Std.U32) (signed : Bool) (md shift : Std.U32) :
    ∃ r : Std.U32 × Std.U32 × Std.U64 × Std.U64,
      borrow_primitive.term src signed md shift = ok r ∧
      let a : ℕ := min src.val (md.val - shift.val)
      r.1.val = a ∧
      r.2.1.val ≤ src.val ∧
      r.2.1.val = (if signed ∧ a = src.val ∧ src.val ≠ 0 then 1 else src.val - a) ∧
      (a = 0 → r.2.2.1.val = 0 ∧ r.2.2.2.val = 0) ∧
      (0 < a → r.2.2.1.val = 4 * a - 2 ∧ r.2.2.2.val = 8 * a - 2) :=
  wp_to_exists (by
    unfold borrow_primitive.term
    have hu64 := u64_max_val
    have hu32 := u32_max_val
    simp only [lift, bind_ok]
    set avail := core.num.U32.saturating_sub md shift
    have havail : avail.val = md.val - shift.val := u32_sat_sub_val md shift
    have ha_wp : (if avail < src then ok avail else ok src) ⦃ a => a.val = min src.val (md.val - shift.val) ⦄ := by
      by_cases hlt : avail < src
      · rw [ite_eq_left hlt, WP.spec_ok]
        have : avail.val < src.val := by scalar_tac
        omega
      · rw [ite_eq_right hlt, WP.spec_ok]
        have : src.val ≤ avail.val := by scalar_tac
        omega
    apply WP.spec_bind ha_wp; intro a ha
    by_cases ha0 : a = 0#u32
    · rw [ite_eq_left ha0, WP.spec_ok]
      have haz : a.val = 0 := by rw [ha0]; decide
      have h0u32 : (0#u32 : Std.U32).val = 0 := by decide
      have h0u64 : (0#u64 : Std.U64).val = 0 := by decide
      have hmin0 : min src.val (md.val - shift.val) = 0 := by omega
      dsimp only
      refine ⟨by omega, le_refl _, ?_, fun _ => ⟨h0u64, h0u64⟩, fun hpos => absurd hpos (by omega)⟩
      split_ifs with hc
      · exfalso; omega
      · omega
    · rw [ite_eq_right ha0]
      have hapos : 0 < a.val := by
        have hnz : a.val ≠ 0 := fun hz => ha0 (UScalar.eq_of_val_eq (by simpa using hz))
        omega
      have hale : a.val ≤ src.val := by omega
      have hsrc_pos : src.val ≠ 0 := by omega
      have hmask_wp :
          (if a = src then if signed = true then ok 1#u32 else src - a else src - a) ⦃ mask =>
            mask.val ≤ src.val ∧
            mask.val = if signed = true ∧ a.val = src.val ∧ src.val ≠ 0 then 1 else src.val - a.val ⦄ := by
        by_cases heq : a = src
        · rw [ite_eq_left heq]
          have ha_eq : a.val = src.val := congrArg UScalar.val heq
          cases signed with
          | true =>
            simp only [ite_true, WP.spec_ok, true_and]
            have h1 : (1#u32 : Std.U32).val = 1 := by decide
            exact ⟨by omega, by simp [ha_eq, hsrc_pos, h1]⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false, false_and]
            refine WP.spec_mono (U32.sub_spec hale) fun m hm => ⟨by omega, by omega⟩
        · rw [ite_eq_right heq]
          have hne : a.val ≠ src.val := fun h => heq (UScalar.eq_of_val_eq h)
          refine WP.spec_mono (U32.sub_spec hale) fun m hm => ?_
          refine ⟨by omega, ?_⟩
          rw [ite_eq_right (by tauto)]; exact hm.1
      apply WP.spec_bind hmask_wp; intro mask ⟨hmask_le, hmask_eq⟩
      have hacast : (UScalar.cast .U64 a).val = a.val := by scalar_tac
      have hale32 : a.val ≤ U32.max := by scalar_tac
      have h4 : (4#u64 : Std.U64).val = 4 := by decide
      have h8 : (8#u64 : Std.U64).val = 8 := by decide
      have h2 : (2#u64 : Std.U64).val = 2 := by decide
      apply WP.spec_bind (U64.mul_spec (by rw [h4, hacast]; omega)); intro i1 hi1
      apply WP.spec_bind (U64.sub_spec (by rw [hi1, h4, h2, hacast]; omega)); intro i2 hi2
      apply WP.spec_bind (U64.mul_spec (by rw [h8, hacast]; omega)); intro i4 hi4
      apply WP.spec_bind (U64.sub_spec (by rw [hi4, h8, h2, hacast]; omega)); intro i5 hi5
      rw [WP.spec_ok]
      dsimp only
      refine ⟨ha, hmask_le, by rw [← ha]; exact hmask_eq, fun hz => absurd hz (by omega), fun _ => ?_⟩
      exact ⟨by rw [hi2.1, hi1, h4, h2, hacast, ha], by rw [hi5.1, hi4, h8, h2, hacast, ha]⟩)

/-- 4. `borrow_primitive::term_adders`: Exact Cuccaro vs Gidney active-bit adder costs. -/
theorem s5_borrow_term_adders_spec (a : Std.U32) (gidney : Bool) :
    ∃ r : Std.U64 × Std.U64 × Std.U32,
      borrow_primitive.term_adders a gidney = ok r ∧
      (a.val = 0 → r = (0#u64, 0#u64, 0#u32)) ∧
      (0 < a.val →
        if gidney then
          r.1.val = 0 ∧ r.2.1.val = 2 * a.val - 1 ∧ r.2.2.val = a.val
        else
          r.1.val = 4 * a.val - 2 ∧ r.2.1.val = 0 ∧ r.2.2.val = 1) :=
  wp_to_exists (by
    unfold borrow_primitive.term_adders
    have hu64 := u64_max_val
    have ha_ub : a.val < 2 ^ 32 := by scalar_tac
    by_cases ha0 : a = 0#u32
    · rw [ite_eq_left ha0, WP.spec_ok]
      have haz : a.val = 0 := by scalar_tac
      exact ⟨fun _ => rfl, fun hpos => absurd hpos (by omega)⟩
    · rw [ite_eq_right ha0]
      have hapos : 0 < a.val := by scalar_tac
      have hacast : (UScalar.cast .U64 a).val = a.val := by scalar_tac
      have h0u64 : (0#u64 : Std.U64).val = 0 := by decide
      have h1u32 : (1#u32 : Std.U32).val = 1 := by decide
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      have h2 : (2#u64 : Std.U64).val = 2 := by decide
      have h4 : (4#u64 : Std.U64).val = 4 := by decide
      cases gidney with
      | true =>
        simp only [ite_true, lift, bind_ok]
        apply WP.spec_bind (U64.mul_spec (by rw [h2, hacast]; omega)); intro i1 hi1
        apply WP.spec_bind (U64.sub_spec (y := 1#u64) (by rw [hi1, h2, hacast, h1]; omega)); intro i2 ⟨hi2, _⟩
        rw [WP.spec_ok]
        refine ⟨fun hz => absurd hz (by omega), fun _ => ?_⟩
        simp only
        exact ⟨h0u64, by rw [hi2, hi1, h2, hacast, h1], trivial⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
        apply WP.spec_bind (U64.mul_spec (by rw [h4, hacast]; omega)); intro i1 hi1
        apply WP.spec_bind (U64.sub_spec (y := 2#u64) (by rw [hi1, h4, hacast, h2]; omega)); intro i2 ⟨hi2, _⟩
        rw [WP.spec_ok]
        refine ⟨fun hz => absurd hz (by omega), fun _ => ?_⟩
        simp only
        exact ⟨by rw [hi2, hi1, h4, hacast, h2], h0u64, h1u32⟩)

/-- 5. `borrow_primitive::taps`: Overflow-free flush pricing for all `u32` inputs. -/
theorem s5_borrow_taps_spec (blocks partners : Std.U32) :
    ∃ r : Std.U64 × Std.U64,
      borrow_primitive.taps blocks partners = ok r ∧
      r.1.val = blocks.val * partners.val ∧
      r.2.val = if blocks.val = 0 ∨ partners.val = 0 then 0 else blocks.val + partners.val :=
  wp_to_exists (by
    unfold borrow_primitive.taps
    have hu64 := u64_max_val
    have hu32 := u32_max_val
    have h0 : (0#u64 : Std.U64).val = 0 := by decide
    by_cases hb0 : blocks = 0#u32
    · rw [ite_eq_left hb0, WP.spec_ok]
      have hbz : blocks.val = 0 := by rw [hb0]; decide
      exact ⟨by simp [hbz, h0], by simp [hbz, h0]⟩
    · rw [ite_eq_right hb0]
      have hbnz : blocks.val ≠ 0 := fun hz => hb0 (UScalar.eq_of_val_eq (by simpa using hz))
      by_cases hp0 : partners = 0#u32
      · rw [ite_eq_left hp0, WP.spec_ok]
        have hpz : partners.val = 0 := by rw [hp0]; decide
        exact ⟨by simp [hpz, h0], by simp [hpz, h0]⟩
      · rw [ite_eq_right hp0]
        have hpnz : partners.val ≠ 0 := fun hz => hp0 (UScalar.eq_of_val_eq (by simpa using hz))
        simp only [lift, bind_ok]
        have hbcast : (UScalar.cast .U64 blocks).val = blocks.val := by scalar_tac
        have hpcast : (UScalar.cast .U64 partners).val = partners.val := by scalar_tac
        have hb_le : blocks.val ≤ 2 ^ 32 - 1 := by scalar_tac
        have hp_le : partners.val ≤ 2 ^ 32 - 1 := by scalar_tac
        have hprod_le : blocks.val * partners.val ≤ U64.max := by
          rw [hu64]
          have h1 : blocks.val * partners.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
            Nat.mul_le_mul hb_le hp_le
          exact le_trans h1 (by decide)
        apply WP.spec_bind (U64.mul_spec (by rw [hbcast, hpcast]; exact hprod_le)); intro i hi
        apply WP.spec_bind (U64.add_spec (by rw [hbcast, hpcast]; omega)); intro i1 hi1
        rw [WP.spec_ok]
        exact ⟨by rw [hi, hbcast, hpcast], by simp [hbnz, hpnz, hi1, hbcast, hpcast]⟩)

/-- 6. `borrow_primitive::compensation`: Equal-width call-child unsigned compensation. -/
theorem s5_borrow_compensation_spec (width : Std.U32) (signed : Bool) :
    ∃ r : Std.U64 × Std.U64,
      borrow_primitive.compensation width signed = ok r ∧
      ((signed ∨ width.val ≤ 1) → r = (0#u64, 0#u64)) ∧
      ((¬signed ∧ 1 < width.val) → r.1.val = 2 * (width.val - 1) ∧ r.2.val = 2 * width.val) :=
  wp_to_exists (by
    unfold borrow_primitive.compensation
    have hu64 := u64_max_val
    have hu32 := u32_max_val
    cases signed with
    | true =>
      simp only [ite_true, WP.spec_ok, true_or, not_true_eq_false, false_and]
      exact ⟨fun _ => trivial, False.elim⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, false_or, not_false_eq_true, true_and]
      by_cases hw1 : width ≤ 1#u32
      · rw [ite_eq_left hw1, WP.spec_ok]
        have hle : width.val ≤ 1 := by scalar_tac
        exact ⟨fun _ => rfl, fun hgt => absurd hgt (by omega)⟩
      · rw [ite_eq_right hw1]
        have hgt : 1 < width.val := by scalar_tac
        have h1u32 : (1#u32 : Std.U32).val = 1 := by decide
        apply WP.spec_bind (U32.sub_spec (by omega)); intro wm1 hwm1
        have hwm1_val : wm1.val = width.val - 1 := by omega
        obtain ⟨tp, htp, htp1, htp2⟩ := s5_borrow_taps_spec 1#u32 wm1
        rw [htp, bind_ok]
        have htp1_eq : tp.1.val = width.val - 1 := by rw [htp1, h1u32, one_mul, hwm1_val]
        have htp2_eq : tp.2.val = width.val := by
          rw [htp2, h1u32, hwm1_val]
          rw [ite_eq_right (by omega)]; omega
        have hw_le : width.val ≤ U32.max := by scalar_tac
        have h2u64 : (2#u64 : Std.U64).val = 2 := by decide
        apply WP.spec_bind (U64.mul_spec (by rw [h2u64, htp1_eq]; omega)); intro i1 hi1
        apply WP.spec_bind (U64.mul_spec (by rw [h2u64, htp2_eq]; omega)); intro i2 hi2
        rw [WP.spec_ok]
        exact ⟨fun hle => absurd hle (by omega), fun _ => ⟨by rw [hi1, h2u64, htp1_eq], by rw [hi2, h2u64, htp2_eq]⟩⟩)

/-- 7. `borrow_primitive::triple_grid`: CNOT-conjugated equal-width PTP leaf on `w ≤ 2048` + `> 2048` guard. -/
theorem s5_borrow_triple_grid_spec (width : Std.U32) :
    ∃ r : Std.U64 × Std.U64,
      borrow_primitive.triple_grid width = ok r ∧
      (width.val ≤ 2048 →
        r.1.val = width.val ^ 3 + 2 * width.val ^ 2 ∧
        r.2.val = 2 * width.val ^ 2) ∧
      (2048 < width.val → r = (0#u64, 0#u64)) :=
  wp_to_exists (by
    unfold borrow_primitive.triple_grid
    have hu64 := u64_max_val
    by_cases hgt : width > 2048#u32
    · rw [ite_eq_left hgt, WP.spec_ok]
      have hwgt : 2048 < width.val := by scalar_tac
      exact ⟨fun hle => absurd hle (by omega), fun _ => rfl⟩
    · rw [ite_eq_right hgt]
      have hwle : width.val ≤ 2048 := by scalar_tac
      simp only [lift, bind_ok]
      have hwcast : (UScalar.cast .U64 width).val = width.val := by scalar_tac
      have hsq_le : width.val * width.val ≤ 4194304 := by nlinarith
      apply WP.spec_bind (U64.mul_spec (by rw [hwcast]; omega)); intro sqv hsq
      have hsq_val : sqv.val = width.val ^ 2 := by rw [hsq, hwcast, sq]
      have hsq_le' : sqv.val ≤ 4194304 := by rw [hsq, hwcast]; exact hsq_le
      have hcu_le : sqv.val * width.val ≤ 8589934592 := by nlinarith
      apply WP.spec_bind (U64.mul_spec (by rw [hwcast]; omega)); intro cu hcu
      have hcu_le' : cu.val ≤ 8589934592 := by rw [hcu, hwcast]; exact hcu_le
      have h2 : (2#u64 : Std.U64).val = 2 := by decide
      apply WP.spec_bind (U64.mul_spec (by rw [h2]; omega)); intro two_sq htwo_sq
      have htwo_sq_le : two_sq.val ≤ 8388608 := by rw [htwo_sq, h2]; omega
      apply WP.spec_bind (U64.add_spec (by omega)); intro sum hsum
      rw [WP.spec_ok]
      refine ⟨fun _ => ⟨?_, ?_⟩, fun hgt' => absurd hgt' (by omega)⟩
      · rw [hsum, hcu, htwo_sq, h2, hsq_val, hwcast]; ring
      · rw [htwo_sq, h2, hsq_val])

end ForShor2.BorrowPrimBridge
