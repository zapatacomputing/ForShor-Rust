import ProductKernelCore
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `product_kernel` (`ProductKernelBridge.lean`)

Proves FULL totality + exact bidirectional (`↔`) mathematical specifications directly over
EVERY `pub fn` (`6 / 6`) of the Charon/Aeneas-extracted shipped Layer-1 Verus kernel
`ProductKernelCore.lean` (`ForShor-Rust@3e03270`: `crates/kernel/product_kernel/src/lib.rs`,
SHA-256 `e058073a356d68f6b47f8b38b492f81370d830eb956bd8381eb9657e55c0b739`):

  1. `valid_op`    — exact Toom-Cook table instruction well-formedness (`↔`)
  2. `checkpoints` — exact Toom-Cook checkpoint count (`2k - 1` binary, `3k - 2` triple, `0` if `k < 2`)
  3. `add_scaled`  — exact checked `dst + (±src) * 2^shift` with intermediate `i64` bounds (`↔`)
  4. `exact_right` — exact checked division by `2^shift` with divisibility iff (`↔`)
  5. `multiply`    — exact checked `i64 × i64 → Option i64` multiplication (`↔`)
  6. `plan_step`   — exact 3-way Toom-Cook recursion-step action partition (`0`, `1`, `2`)

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result ControlFlow product_kernel

namespace ForShor2.ProductKernelBridge

-- ============================================================================
-- 0. Internal WP & Scalar Helpers
-- ============================================================================

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem i64_min_val : I64.min = -(2 ^ 63 : ℤ) := by scalar_tac
private theorem i64_max_val : I64.max = (2 ^ 63 : ℤ) - 1 := by scalar_tac
private theorem i128_min_val : I128.min = -(2 ^ 127 : ℤ) := by scalar_tac
private theorem i128_max_val : I128.max = (2 ^ 127 : ℤ) - 1 := by scalar_tac

private theorem core_i64_min_val : core.num.I64.MIN.val = I64.min := by
  have h1 : core.num.I64.MIN.val = -(2 ^ 63 : ℤ) := by decide
  rw [h1, i64_min_val]

private theorem core_i64_max_val : core.num.I64.MAX.val = I64.max := by
  have h1 : core.num.I64.MAX.val = (2 ^ 63 : ℤ) - 1 := by decide
  rw [h1, i64_max_val]

private theorem cast_i64_to_i128_val (x : Std.I64) : (IScalar.cast .I128 x).val = x.val := by
  have hb : IScalar.min .I128 ≤ x.val ∧ x.val ≤ IScalar.max .I128 := by scalar_tac
  have hspec := IScalar.cast_inBounds_spec .I128 x hb
  simp only [lift, WP.spec_ok] at hspec
  exact hspec

private theorem cast_i128_to_i64_val (x : Std.I128) (h : I64.min ≤ x.val ∧ x.val ≤ I64.max) :
    (IScalar.cast .I64 x).val = x.val := by
  have hb : IScalar.min .I64 ≤ x.val ∧ x.val ≤ IScalar.max .I64 := by scalar_tac
  have hspec := IScalar.cast_inBounds_spec .I64 x hb
  simp only [lift, WP.spec_ok] at hspec
  exact hspec

/-- Safe `ℕ` lookup into a `List Std.U32` (zero-padded out of bounds). -/
def u32At (op : List Std.U32) (i : ℕ) : ℕ :=
  if h : i < op.length then (op[i]'h).val else 0

private theorem u32At_eq {op : List Std.U32} {i : ℕ} (h : i < op.length) :
    u32At op i = (op[i]'h).val :=
  dite_eq_left h

/-- `i64` representability predicate in `ℤ`. -/
def i64Fits (x : ℤ) : Prop :=
  I64.min ≤ x ∧ x ≤ I64.max

/-- Exact `2^n` scaling matching Verus `product_kernel::scaled`. -/
def scaledInt (x : ℤ) (n : ℕ) : ℤ :=
  x * (2 : ℤ) ^ n

/-- Exact Toom-Cook instruction well-formedness matching Verus `product_kernel::well_formed`. -/
def wellFormedOp (op : List Std.U32) (k : ℕ) : Prop :=
  2 ≤ op.length ∧ u32At op 1 < k ∧
  if u32At op 0 = 0 ∨ u32At op 0 = 1 then
    op.length = 3 ∧ u32At op 2 ≤ 4096
  else if u32At op 0 = 2 ∨ u32At op 0 = 4 then
    op.length = 2
  else
    u32At op 0 = 3 ∧ op.length = 5 ∧ u32At op 2 < k ∧
    u32At op 1 ≠ u32At op 2 ∧ u32At op 3 ≤ 1 ∧ u32At op 4 ≤ 4096

/-- Exact intermediate `i64` bound invariant for `add_scaled` over shifts `0..shift`. -/
def addScaledTermsFit (base : ℤ) (shift : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ shift → i64Fits (base * (2 : ℤ) ^ j)

-- ============================================================================
-- 1. `narrow` (private helper)
-- ============================================================================

private theorem narrow_wp (value : Std.I128) :
    narrow value ⦃ o =>
      (o.isSome ↔ i64Fits value.val) ∧
      (∀ r, o = some r → r.val = value.val) ⦄ := by
  unfold narrow
  have hmin_cast : (IScalar.cast .I128 core.num.I64.MIN).val = I64.min := by
    rw [cast_i64_to_i128_val, core_i64_min_val]
  have hmax_cast : (IScalar.cast .I128 core.num.I64.MAX).val = I64.max := by
    rw [cast_i64_to_i128_val, core_i64_max_val]
  simp only [lift, bind_ok]
  split_ifs with hlt hgt
  · rw [WP.spec_ok]
    refine ⟨⟨by simp, fun hf => ?_⟩, by simp⟩
    have hv : value.val < (IScalar.cast .I128 core.num.I64.MIN).val := by scalar_tac
    have := hf.1
    omega
  · rw [WP.spec_ok]
    refine ⟨⟨by simp, fun hf => ?_⟩, by simp⟩
    have hv : (IScalar.cast .I128 core.num.I64.MAX).val < value.val := by scalar_tac
    have := hf.2
    omega
  · rw [WP.spec_ok]
    have hlo : I64.min ≤ value.val := by
      have : ¬ value.val < (IScalar.cast .I128 core.num.I64.MIN).val := by scalar_tac
      omega
    have hhi : value.val ≤ I64.max := by
      have : ¬ (IScalar.cast .I128 core.num.I64.MAX).val < value.val := by scalar_tac
      omega
    refine ⟨⟨fun _ => ⟨hlo, hhi⟩, fun _ => rfl⟩, fun r hr => ?_⟩
    cases hr
    exact cast_i128_to_i64_val value ⟨hlo, hhi⟩

/-- Exact specification of `product_kernel::narrow`. -/
theorem s5_narrow_spec (value : Std.I128) :
    ∃ o, narrow value = ok o ∧
      (o.isSome ↔ i64Fits value.val) ∧
      (∀ r, o = some r → r.val = value.val) :=
  wp_to_exists (narrow_wp value)

-- ============================================================================
-- 2. `valid_op`
-- ============================================================================

/-- Exact bidirectional specification of `product_kernel::valid_op`. -/
theorem s5_valid_op_iff (op : Slice Std.U32) (k : Std.U8) :
    ∃ b, valid_op op k = ok b ∧ (b = true ↔ wellFormedOp op.val k.val) :=
  wp_to_exists (by
    unfold valid_op
    by_cases hlen : Slice.len op < 2#usize
    · rw [ite_eq_left hlen, WP.spec_ok]
      have hlt : op.val.length < 2 := by scalar_tac
      exact ⟨by simp, fun hw => absurd hw.1 (by omega)⟩
    · rw [ite_eq_right hlen]
      have hge2 : 2 ≤ op.val.length := by scalar_tac
      have h1lt : (1#usize : Std.Usize).val < op.val.length := by
        have : (1#usize : Std.Usize).val = 1 := by decide
        omega
      have h0lt : (0#usize : Std.Usize).val < op.val.length := by
        have : (0#usize : Std.Usize).val = 0 := by decide
        omega
      apply WP.spec_bind (Slice.index_usize_spec op 1#usize h1lt); intro op1 hop1
      simp only [lift, bind_ok]
      have hkcast : (UScalar.cast .U32 k).val = k.val := by scalar_tac
      have hop1_eq : op1.val = u32At op.val 1 := by
        have h1v : (1#usize : Std.Usize).val = 1 := by decide
        have h1b : 1 < op.val.length := by omega
        rw [u32At_eq h1b]
        simpa [h1v] using congrArg UScalar.val hop1
      by_cases hge_k : op1 ≥ UScalar.cast .U32 k
      · rw [ite_eq_left hge_k, WP.spec_ok]
        have hge : k.val ≤ u32At op.val 1 := by
          have : (UScalar.cast .U32 k).val ≤ op1.val := by scalar_tac
          omega
        exact ⟨by simp, fun hw => absurd hw.2.1 (by omega)⟩
      · rw [ite_eq_right hge_k]
        have hlt_k : u32At op.val 1 < k.val := by
          have : op1.val < (UScalar.cast .U32 k).val := by scalar_tac
          omega
        apply WP.spec_bind (Slice.index_usize_spec op 0#usize h0lt); intro op0 hop0
        have hop0_eq : op0.val = u32At op.val 0 := by
          have h0v : (0#usize : Std.Usize).val = 0 := by decide
          have h0b : 0 < op.val.length := by omega
          rw [u32At_eq h0b]
          simpa [h0v] using congrArg UScalar.val hop0
        split
        · -- op0 = 0
          have hc0 : u32At op.val 0 = 0 := by rw [← hop0_eq]; decide
          by_cases hlen3 : Slice.len op = 3#usize
          · rw [ite_eq_left hlen3]
            have hle3 : op.val.length = 3 := by scalar_tac
            have h2lt : (2#usize : Std.Usize).val < op.val.length := by
              have : (2#usize : Std.Usize).val = 2 := by decide
              omega
            apply WP.spec_bind (Slice.index_usize_spec op 2#usize h2lt); intro op2 hop2
            rw [WP.spec_ok]
            have hop2_eq : op2.val = u32At op.val 2 := by
              have h2v : (2#usize : Std.Usize).val = 2 := by decide
              rw [u32At_eq (by omega : 2 < op.val.length)]
              simpa [h2v] using congrArg UScalar.val hop2
            constructor
            · intro hle
              have hle' : u32At op.val 2 ≤ 4096 := by scalar_tac
              exact ⟨hge2, hlt_k, by simp [hc0, hle3, hle']⟩
            · intro hw
              have hspec := hw.2.2
              simp [hc0] at hspec
              have : op2.val ≤ 4096 := by omega
              scalar_tac
          · rw [ite_eq_right hlen3, WP.spec_ok]
            have hne3 : op.val.length ≠ 3 := by scalar_tac
            refine ⟨by simp, fun hw => ?_⟩
            have hspec := hw.2.2
            simp [hc0] at hspec
            exact False.elim (hne3 hspec.1)
        · -- op0 = 1
          have hc1 : u32At op.val 0 = 1 := by rw [← hop0_eq]; decide
          by_cases hlen3 : Slice.len op = 3#usize
          · rw [ite_eq_left hlen3]
            have hle3 : op.val.length = 3 := by scalar_tac
            have h2lt : (2#usize : Std.Usize).val < op.val.length := by
              have : (2#usize : Std.Usize).val = 2 := by decide
              omega
            apply WP.spec_bind (Slice.index_usize_spec op 2#usize h2lt); intro op2 hop2
            rw [WP.spec_ok]
            have hop2_eq : op2.val = u32At op.val 2 := by
              have h2v : (2#usize : Std.Usize).val = 2 := by decide
              rw [u32At_eq (by omega : 2 < op.val.length)]
              simpa [h2v] using congrArg UScalar.val hop2
            constructor
            · intro hle
              have hle' : u32At op.val 2 ≤ 4096 := by scalar_tac
              exact ⟨hge2, hlt_k, by simp [hc1, hle3, hle']⟩
            · intro hw
              have hspec := hw.2.2
              simp [hc1] at hspec
              have : op2.val ≤ 4096 := by omega
              scalar_tac
          · rw [ite_eq_right hlen3, WP.spec_ok]
            have hne3 : op.val.length ≠ 3 := by scalar_tac
            refine ⟨by simp, fun hw => ?_⟩
            have hspec := hw.2.2
            simp [hc1] at hspec
            exact False.elim (hne3 hspec.1)
        · -- op0 = 2
          have hc2 : u32At op.val 0 = 2 := by rw [← hop0_eq]; decide
          rw [WP.spec_ok]
          constructor
          · intro hlen2
            have h2 : op.val.length = 2 := by scalar_tac
            exact ⟨hge2, hlt_k, by simp [hc2, h2]⟩
          · intro hw
            have hspec := hw.2.2
            simp [hc2] at hspec
            scalar_tac
        · -- op0 = 4
          have hc4 : u32At op.val 0 = 4 := by rw [← hop0_eq]; decide
          rw [WP.spec_ok]
          constructor
          · intro hlen2
            have h2 : op.val.length = 2 := by scalar_tac
            exact ⟨hge2, hlt_k, by simp [hc4, h2]⟩
          · intro hw
            have hspec := hw.2.2
            simp [hc4] at hspec
            scalar_tac
        · -- op0 = 3
          have hc3 : u32At op.val 0 = 3 := by rw [← hop0_eq]; decide
          by_cases hlen5 : Slice.len op = 5#usize
          · rw [ite_eq_left hlen5]
            have hle5 : op.val.length = 5 := by scalar_tac
            have h2lt : (2#usize : Std.Usize).val < op.val.length := by
              have : (2#usize : Std.Usize).val = 2 := by decide
              omega
            have h3lt : (3#usize : Std.Usize).val < op.val.length := by
              have : (3#usize : Std.Usize).val = 3 := by decide
              omega
            have h4lt : (4#usize : Std.Usize).val < op.val.length := by
              have : (4#usize : Std.Usize).val = 4 := by decide
              omega
            apply WP.spec_bind (Slice.index_usize_spec op 2#usize h2lt); intro op2 hop2
            have hop2_eq : op2.val = u32At op.val 2 := by
              have h2v : (2#usize : Std.Usize).val = 2 := by decide
              rw [u32At_eq (by omega : 2 < op.val.length)]
              simpa [h2v] using congrArg UScalar.val hop2
            by_cases hne12 : op1 != op2
            · rw [ite_eq_left hne12]
              have hne : u32At op.val 1 ≠ u32At op.val 2 := by
                have : op1.val ≠ op2.val := by scalar_tac
                omega
              by_cases hlt2k : op2 < UScalar.cast .U32 k
              · rw [ite_eq_left hlt2k]
                have h2k : u32At op.val 2 < k.val := by
                  have : op2.val < (UScalar.cast .U32 k).val := by scalar_tac
                  omega
                apply WP.spec_bind (Slice.index_usize_spec op 3#usize h3lt); intro op3 hop3
                have hop3_eq : op3.val = u32At op.val 3 := by
                  have h3v : (3#usize : Std.Usize).val = 3 := by decide
                  rw [u32At_eq (by omega : 3 < op.val.length)]
                  simpa [h3v] using congrArg UScalar.val hop3
                by_cases hle3 : op3 ≤ 1#u32
                · rw [ite_eq_left hle3]
                  have h3le : u32At op.val 3 ≤ 1 := by scalar_tac
                  apply WP.spec_bind (Slice.index_usize_spec op 4#usize h4lt); intro op4 hop4
                  rw [WP.spec_ok]
                  have hop4_eq : op4.val = u32At op.val 4 := by
                    have h4v : (4#usize : Std.Usize).val = 4 := by decide
                    rw [u32At_eq (by omega : 4 < op.val.length)]
                    simpa [h4v] using congrArg UScalar.val hop4
                  constructor
                  · intro hle4
                    have h4le : u32At op.val 4 ≤ 4096 := by scalar_tac
                    exact ⟨hge2, hlt_k, by simp [hc3, hle5, h2k, hne, h3le, h4le]⟩
                  · intro hw
                    have hspec := hw.2.2
                    simp [hc3] at hspec
                    have : op4.val ≤ 4096 := by omega
                    scalar_tac
                · rw [ite_eq_right hle3, WP.spec_ok]
                  have h3gt : 1 < u32At op.val 3 := by scalar_tac
                  refine ⟨by simp, fun hw => ?_⟩
                  have hspec := hw.2.2
                  simp [hc3] at hspec
                  omega
              · rw [ite_eq_right hlt2k, WP.spec_ok]
                have h2ge : k.val ≤ u32At op.val 2 := by
                  have : ¬ op2.val < (UScalar.cast .U32 k).val := by scalar_tac
                  omega
                refine ⟨by simp, fun hw => ?_⟩
                have hspec := hw.2.2
                simp [hc3] at hspec
                omega
            · rw [ite_eq_right hne12, WP.spec_ok]
              have heq12 : u32At op.val 1 = u32At op.val 2 := by
                have : op1.val = op2.val := by scalar_tac
                omega
              refine ⟨by simp, fun hw => ?_⟩
              have hspec := hw.2.2
              simp [hc3] at hspec
              exact False.elim (hspec.2.2.1 heq12)
          · rw [ite_eq_right hlen5, WP.spec_ok]
            have hne5 : op.val.length ≠ 5 := by scalar_tac
            refine ⟨by simp, fun hw => ?_⟩
            have hspec := hw.2.2
            simp [hc3] at hspec
            exact False.elim (hne5 hspec.1)
        · -- wildcard: op0 ∉ {0,1,2,3,4}
          rename_i hne0 hne1 hne2 hne4 hne3
          rw [WP.spec_ok]
          refine ⟨by simp, fun hw => ?_⟩
          have hspec := hw.2.2
          have h0 : u32At op.val 0 ≠ 0 := fun h => hne0 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
          have h1 : u32At op.val 0 ≠ 1 := fun h => hne1 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
          have h2 : u32At op.val 0 ≠ 2 := fun h => hne2 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
          have h3 : u32At op.val 0 ≠ 3 := fun h => hne3 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
          have h4 : u32At op.val 0 ≠ 4 := fun h => hne4 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
          simp [h0, h1, h2, h4] at hspec
          exact False.elim (h3 hspec.1))

-- ============================================================================
-- 3. `checkpoints`
-- ============================================================================

/-- Exact specification of `product_kernel::checkpoints`. -/
theorem s5_checkpoints_spec (k : Std.U8) (triple : Bool) :
    ∃ count, checkpoints k triple = ok count ∧
      (2 ≤ k.val → count.val = if triple then 3 * k.val - 2 else 2 * k.val - 1) ∧
      (k.val < 2 → count.val = 0) :=
  wp_to_exists (by
    unfold checkpoints
    by_cases hlt : k < 2#u8
    · rw [ite_eq_left hlt, WP.spec_ok]
      have hk : k.val < 2 := by scalar_tac
      exact ⟨fun h => absurd hk (by omega), fun _ => by decide⟩
    · rw [ite_eq_right hlt]
      have hk : 2 ≤ k.val := by scalar_tac
      have hkmax : k.val ≤ 255 := by scalar_tac
      have husmax : 1000 ≤ Usize.max := by scalar_tac
      have hkcast : (UScalar.cast .Usize k).val = k.val := by scalar_tac
      cases triple with
      | true =>
        simp only [ite_true, lift, bind_ok]
        have h3 : (3#usize : Std.Usize).val = 3 := by decide
        have hmul_ok : (3#usize : Std.Usize).val * (UScalar.cast .Usize k).val ≤ Usize.max := by
          rw [h3, hkcast]; omega
        apply WP.spec_bind (Usize.mul_spec hmul_ok); intro m hm
        have hm_val : m.val = 3 * k.val := by rw [hm, h3, hkcast]
        have h2 : (2#usize : Std.Usize).val = 2 := by decide
        have hsub_ok : (2#usize : Std.Usize).val ≤ m.val := by omega
        refine WP.spec_mono (Usize.sub_spec hsub_ok) fun c hc => ?_
        exact ⟨fun _ => by omega, fun h => absurd hk (by omega)⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
        have h2 : (2#usize : Std.Usize).val = 2 := by decide
        have hmul_ok : (2#usize : Std.Usize).val * (UScalar.cast .Usize k).val ≤ Usize.max := by
          rw [h2, hkcast]; omega
        apply WP.spec_bind (Usize.mul_spec hmul_ok); intro m hm
        have hm_val : m.val = 2 * k.val := by rw [hm, h2, hkcast]
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hsub_ok : (1#usize : Std.Usize).val ≤ m.val := by omega
        refine WP.spec_mono (Usize.sub_spec hsub_ok) fun c hc => ?_
        exact ⟨fun _ => by omega, fun h => absurd hk (by omega)⟩)

-- ============================================================================
-- 4. `add_scaled`
-- ============================================================================

private theorem add_scaled_body_wp
    (dst : Std.I64) (shift : Std.U32) (base : ℤ) (term : Std.I128) (i : Std.U32)
    (hilt : i < shift)
    (hfit_cur : i64Fits term.val)
    (hterm : term.val = base * (2 : ℤ) ^ i.val)
    (hpref : ∀ j : ℕ, j ≤ i.val → i64Fits (base * (2 : ℤ) ^ j)) :
    add_scaled_loop.body dst shift term i ⦃ cf =>
      (cf = done none ∧ ¬ addScaledTermsFit base shift.val) ∨
      (∃ term1 i3, cf = cont (term1, i3) ∧
        i3.val = i.val + 1 ∧ i64Fits term1.val ∧
        term1.val = base * (2 : ℤ) ^ i3.val ∧
        ∀ j : ℕ, j ≤ i3.val → i64Fits (base * (2 : ℤ) ^ j)) ⦄ := by
  unfold add_scaled_loop.body
  rw [ite_eq_left hilt]
  have hilt' : i.val < shift.val := by scalar_tac
  have hmul_bounds : I128.min ≤ term.val * (2#i128 : Std.I128).val ∧
      term.val * (2#i128 : Std.I128).val ≤ I128.max := by
    have h2 : (2#i128 : Std.I128).val = 2 := by decide
    have h1 := i64_min_val
    have h2' := i64_max_val
    have h3 := i128_min_val
    have h4 := i128_max_val
    have := hfit_cur.1
    have := hfit_cur.2
    rw [h2]
    omega
  apply WP.spec_bind (I128.mul_spec hmul_bounds.1 hmul_bounds.2); intro term1 hterm1
  have h2 : (2#i128 : Std.I128).val = 2 := by decide
  have hterm1_eq : term1.val = base * (2 : ℤ) ^ (i.val + 1) := by
    rw [hterm1, h2, hterm, pow_succ]
    ring
  have hmin_cast : (IScalar.cast .I128 core.num.I64.MIN).val = I64.min := by
    rw [cast_i64_to_i128_val, core_i64_min_val]
  have hmax_cast : (IScalar.cast .I128 core.num.I64.MAX).val = I64.max := by
    rw [cast_i64_to_i128_val, core_i64_max_val]
  simp only [lift, bind_ok]
  by_cases hlo : term1 < IScalar.cast .I128 core.num.I64.MIN
  · rw [ite_eq_left hlo, WP.spec_ok]
    left
    refine ⟨rfl, fun hall => ?_⟩
    have hbad : term1.val < I64.min := by
      have : term1.val < (IScalar.cast .I128 core.num.I64.MIN).val := by scalar_tac
      omega
    have hf := hall (i.val + 1) (by omega)
    rw [← hterm1_eq] at hf
    exact absurd hf.1 (by omega)
  · rw [ite_eq_right hlo]
    by_cases hhi : term1 > IScalar.cast .I128 core.num.I64.MAX
    · rw [ite_eq_left hhi, WP.spec_ok]
      left
      refine ⟨rfl, fun hall => ?_⟩
      have hbad : I64.max < term1.val := by
        have : (IScalar.cast .I128 core.num.I64.MAX).val < term1.val := by scalar_tac
        omega
      have hf := hall (i.val + 1) (by omega)
      rw [← hterm1_eq] at hf
      exact absurd hf.2 (by omega)
    · rw [ite_eq_right hhi]
      have hfit1 : i64Fits term1.val := by
        have h1 : ¬ term1.val < (IScalar.cast .I128 core.num.I64.MIN).val := by scalar_tac
        have h2 : ¬ (IScalar.cast .I128 core.num.I64.MAX).val < term1.val := by scalar_tac
        exact ⟨by omega, by omega⟩
      have hi1_ok : i.val + (1#u32 : Std.U32).val ≤ U32.max := by
        have h1 : (1#u32 : Std.U32).val = 1 := by decide
        have hs : shift.val ≤ U32.max := by scalar_tac
        omega
      apply WP.spec_bind (U32.add_spec hi1_ok); intro i3 hi3
      rw [WP.spec_ok]
      have h1 : (1#u32 : Std.U32).val = 1 := by decide
      have hi3_val : i3.val = i.val + 1 := by omega
      right
      refine ⟨term1, i3, rfl, hi3_val, hfit1, by rw [hi3_val]; exact hterm1_eq, ?_⟩
      intro j hj
      by_cases hjeq : j = i.val + 1
      · rw [hjeq, ← hterm1_eq]; exact hfit1
      · exact hpref j (by omega)

private theorem add_scaled_body_done_wp
    (dst : Std.I64) (shift : Std.U32) (base : ℤ) (term : Std.I128) (i : Std.U32)
    (hnlt : ¬ i < shift)
    (hi : i.val ≤ shift.val)
    (hfit_cur : i64Fits term.val)
    (hterm : term.val = base * (2 : ℤ) ^ i.val) :
    add_scaled_loop.body dst shift term i ⦃ cf =>
      ∃ o, cf = done o ∧
        (o.isSome ↔ i64Fits (dst.val + base * (2 : ℤ) ^ shift.val)) ∧
        (∀ r, o = some r → r.val = dst.val + base * (2 : ℤ) ^ shift.val) ⦄ := by
  unfold add_scaled_loop.body
  rw [ite_eq_right hnlt]
  have hieq : i.val = shift.val := by scalar_tac
  simp only [lift, bind_ok]
  have hdst_cast : (IScalar.cast .I128 dst).val = dst.val := cast_i64_to_i128_val dst
  have hadd_bounds : I128.min ≤ (IScalar.cast .I128 dst).val + term.val ∧
      (IScalar.cast .I128 dst).val + term.val ≤ I128.max := by
    have hd1 : I64.min ≤ dst.val := by scalar_tac
    have hd2 : dst.val ≤ I64.max := by scalar_tac
    have h1 := i64_min_val
    have h2 := i64_max_val
    have h3 := i128_min_val
    have h4 := i128_max_val
    have := hfit_cur.1
    have := hfit_cur.2
    omega
  apply WP.spec_bind (I128.add_spec hadd_bounds.1 hadd_bounds.2); intro sum hsum
  apply WP.spec_bind (narrow_wp sum); intro o ho
  rw [WP.spec_ok]
  have hsum_eq : sum.val = dst.val + base * (2 : ℤ) ^ shift.val := by
    rw [hsum, hdst_cast, hterm, hieq]
  rw [hsum_eq] at ho
  exact ⟨o, rfl, ho.1, ho.2⟩

private theorem add_scaled_loop_wp
    (dst : Std.I64) (shift : Std.U32) (base : ℤ) (term : Std.I128) (i : Std.U32)
    (hi : i.val ≤ shift.val)
    (hfit_cur : i64Fits term.val)
    (hterm : term.val = base * (2 : ℤ) ^ i.val)
    (hpref : ∀ j : ℕ, j ≤ i.val → i64Fits (base * (2 : ℤ) ^ j)) :
    add_scaled_loop dst shift term i ⦃ o =>
      (o.isSome ↔ addScaledTermsFit base shift.val ∧ i64Fits (dst.val + base * (2 : ℤ) ^ shift.val)) ∧
      (∀ r, o = some r → r.val = dst.val + base * (2 : ℤ) ^ shift.val) ⦄ := by
  unfold add_scaled_loop
  rw [loop]
  dsimp only
  by_cases hlt : i < shift
  · apply WP.spec_bind (add_scaled_body_wp dst shift base term i hlt hfit_cur hterm hpref)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨term1, i3, rfl, hi3_val, hfit1, hterm1, hpref1⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun hall => absurd hall.1 hnot⟩, by simp⟩
    · have hdec : shift.val - i3.val < shift.val - i.val := by scalar_tac
      have ih := add_scaled_loop_wp dst shift base term1 i3 (by scalar_tac) hfit1 hterm1 hpref1
      unfold add_scaled_loop at ih
      exact ih
  · apply WP.spec_bind (add_scaled_body_done_wp dst shift base term i hlt hi hfit_cur hterm)
    intro cf ⟨o, hcf, hiff, hval⟩
    subst hcf
    rw [WP.spec_ok]
    have hieq : i.val = shift.val := by scalar_tac
    have hall : addScaledTermsFit base shift.val := fun j hj => hpref j (by omega)
    exact ⟨⟨fun hs => ⟨hall, hiff.mp hs⟩, fun ⟨_, hf⟩ => hiff.mpr hf⟩, hval⟩
termination_by shift.val - i.val

/-- Exact bidirectional specification of `product_kernel::add_scaled`. -/
theorem s5_add_scaled_spec (dst src : Std.I64) (neg : Bool) (shift : Std.U32) :
    let base : ℤ := if neg then -src.val else src.val
    ∃ o, add_scaled dst src neg shift = ok o ∧
      (o.isSome ↔ addScaledTermsFit base shift.val ∧ i64Fits (dst.val + scaledInt base shift.val)) ∧
      (∀ r, o = some r → r.val = dst.val + scaledInt base shift.val) :=
  wp_to_exists (by
    unfold add_scaled
    have hsrc_cast : (IScalar.cast .I128 src).val = src.val := cast_i64_to_i128_val src
    have hmax_cast : (IScalar.cast .I128 core.num.I64.MAX).val = I64.max := by
      rw [cast_i64_to_i128_val, core_i64_max_val]
    have hterm_wp :
        (if neg = true then do let i ← lift (IScalar.cast .I128 src); -. i
         else ok (IScalar.cast .I128 src)) ⦃ term =>
          term.val = (if neg then -src.val else src.val) ∧ I64.min ≤ term.val ⦄ := by
      cases neg with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨hsrc_cast, by rw [hsrc_cast]; scalar_tac⟩
      | true =>
        simp only [ite_true, lift, bind_ok]
        have hne_min : (IScalar.cast .I128 src).val ≠ IScalar.min .I128 := by
          have hs1 : I64.min ≤ src.val := by scalar_tac
          have h1 := i64_min_val
          have h3 : IScalar.min .I128 = -(2 ^ 127 : ℤ) := by scalar_tac
          omega
        refine WP.spec_mono (HNeg.hNeg.step (IScalar.cast .I128 src) hne_min) fun t ht => ?_
        have hs2 : src.val ≤ I64.max := by scalar_tac
        have h1 := i64_min_val
        have h2 := i64_max_val
        exact ⟨by omega, by omega⟩
    apply WP.spec_bind hterm_wp; intro term ⟨hterm_eq, hterm_lo⟩
    simp only [lift, bind_ok]
    by_cases hgt : term > IScalar.cast .I128 core.num.I64.MAX
    · rw [ite_eq_left hgt, WP.spec_ok]
      have hbad : I64.max < term.val := by
        have : (IScalar.cast .I128 core.num.I64.MAX).val < term.val := by scalar_tac
        omega
      refine ⟨⟨by simp, fun hall => ?_⟩, by simp⟩
      have hf0 := hall.1 0 (Nat.zero_le _)
      simp only [pow_zero, mul_one] at hf0
      rw [← hterm_eq] at hf0
      exact absurd hf0.2 (by omega)
    · rw [ite_eq_right hgt]
      have hfit0 : i64Fits term.val := by
        have hhi : ¬ (IScalar.cast .I128 core.num.I64.MAX).val < term.val := by scalar_tac
        exact ⟨hterm_lo, by omega⟩
      have h0 : (0#u32 : Std.U32).val = 0 := by decide
      have hpref0 : ∀ j : ℕ, j ≤ (0#u32 : Std.U32).val →
          i64Fits ((if neg then -src.val else src.val) * (2 : ℤ) ^ j) := by
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simpa [hterm_eq] using hfit0
      have hloop := add_scaled_loop_wp dst shift (if neg then -src.val else src.val)
        term 0#u32 (by omega) hfit0 (by simp [h0, hterm_eq]) hpref0
      simpa [scaledInt] using hloop)

-- ============================================================================
-- 5. `exact_right`
-- ============================================================================

private theorem exact_right_wp_aux (n : ℕ) :
    ∀ (value : Std.I64) (shift : Std.U32), shift.val = n →
      exact_right value shift ⦃ o =>
        (o.isSome ↔ shift.val = 0 ∨ (shift.val ≤ 63 ∧ ((2 : ℤ) ^ shift.val ∣ value.val))) ∧
        (∀ r, o = some r → scaledInt r.val shift.val = value.val) ⦄ := by
  induction n with
  | zero =>
    intro value shift hs
    rw [exact_right]
    have h0 : shift = 0#u32 := UScalar.eq_of_val_eq (by simpa using hs)
    rw [ite_eq_left h0, WP.spec_ok]
    exact ⟨⟨fun _ => Or.inl hs, fun _ => rfl⟩, fun r hr => by cases hr; simp [scaledInt, hs]⟩
  | succ k ih =>
    intro value shift hs
    rw [exact_right]
    have hne0 : shift ≠ 0#u32 := by
      intro h
      have h0 : shift.val = 0 := by rw [h]; decide
      omega
    rw [ite_eq_right hne0]
    by_cases hgt : shift > 63#u32
    · rw [ite_eq_left hgt, WP.spec_ok]
      have hgt63 : 63 < shift.val := by scalar_tac
      exact ⟨⟨by simp, fun h => by rcases h with h0 | ⟨hle, _⟩ <;> omega⟩, by simp⟩
    · rw [ite_eq_right hgt]
      have hle63 : shift.val ≤ 63 := by scalar_tac
      have h2ne0 : (2#i64 : Std.I64).val ≠ 0 := by decide
      have hno_ovf : ¬ (value.val = I64.min ∧ (2#i64 : Std.I64).val = -1) := by
        have : (2#i64 : Std.I64).val = 2 := by decide
        omega
      apply WP.spec_bind (I64.rem_spec value h2ne0); intro rem hrem
      have h2v : (2#i64 : Std.I64).val = 2 := by decide
      have hrem_eq : rem.val = value.val.tmod 2 := by rw [hrem, h2v]
      by_cases hrem_ne0 : rem != 0#i64
      · rw [ite_eq_left hrem_ne0, WP.spec_ok]
        have hrem_nz : value.val.tmod 2 ≠ 0 := by
          have : rem ≠ 0#i64 := by simpa using hrem_ne0
          intro hz
          apply this
          apply IScalar.eq_of_val_eq
          have h0v : (0#i64 : Std.I64).val = 0 := by decide
          omega
        have hnot_even : ¬ ((2 : ℤ) ∣ value.val) := by
          intro ⟨q, hq⟩
          have : value.val.tmod 2 = 0 := by
            rw [hq, Int.mul_tmod_right]
          exact hrem_nz this
        refine ⟨⟨by simp, fun h => ?_⟩, by simp⟩
        rcases h with h0 | ⟨_, hdvd⟩
        · omega
        · have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ shift.val := by
            rw [hs, pow_succ']; exact dvd_mul_right 2 _
          exact False.elim (hnot_even (dvd_trans h2dvd hdvd))
      · rw [ite_eq_right hrem_ne0]
        have hrem_z : value.val.tmod 2 = 0 := by
          have : rem.val = 0 := by scalar_tac
          omega
        apply WP.spec_bind (I64.div_spec h2ne0 hno_ovf); intro half hhalf
        have hhalf_eq : 2 * half.val = value.val := by
          have hdiv := Int.mul_tdiv_add_tmod value.val 2
          rw [hrem_z, add_zero] at hdiv
          rw [hhalf, h2v]
          exact hdiv
        have hsub_ok : (1#u32 : Std.U32).val ≤ shift.val := by
          have : (1#u32 : Std.U32).val = 1 := by decide
          omega
        apply WP.spec_bind (U32.sub_spec hsub_ok); intro sh1 hsh1
        have h1v : (1#u32 : Std.U32).val = 1 := by decide
        have hsh1_val : sh1.val = k := by omega
        have hrec := ih half sh1 hsh1_val
        refine WP.spec_mono hrec fun o ⟨hiff, hval⟩ => ?_
        constructor
        · constructor
          · intro hsome
            right
            refine ⟨hle63, ?_⟩
            rcases hiff.mp hsome with hk0 | ⟨_, hdvd⟩
            · rw [hs, show k = 0 by omega, pow_one]
              exact ⟨half.val, by omega⟩
            · rcases hdvd with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              rw [hs, pow_succ', mul_assoc, ← hsh1_val, ← hq, hhalf_eq]
          · intro hcond
            rcases hcond with h0 | ⟨_, ⟨q, hq⟩⟩
            · omega
            · apply hiff.mpr
              by_cases hk0 : k = 0
              · left; omega
              · right
                refine ⟨by omega, ⟨q, ?_⟩⟩
                have hmul : 2 * half.val = 2 * ((2 : ℤ) ^ k * q) := by
                  rw [hhalf_eq, hq, hs, pow_succ', mul_assoc]
                rw [hsh1_val]
                omega
        · intro r hr
          have hr_eq := hval r hr
          simp only [scaledInt] at hr_eq ⊢
          rw [hs, pow_succ', ← mul_assoc, ← hhalf_eq, ← hsh1_val]
          have : r.val * 2 * (2 : ℤ) ^ sh1.val = 2 * (r.val * (2 : ℤ) ^ sh1.val) := by ring
          rw [this, hr_eq]

/-- Exact bidirectional specification of `product_kernel::exact_right`. -/
theorem s5_exact_right_spec (value : Std.I64) (shift : Std.U32) :
    ∃ o, exact_right value shift = ok o ∧
      (o.isSome ↔ shift.val = 0 ∨ (shift.val ≤ 63 ∧ ((2 : ℤ) ^ shift.val ∣ value.val))) ∧
      (∀ r, o = some r → scaledInt r.val shift.val = value.val) :=
  wp_to_exists (exact_right_wp_aux shift.val value shift rfl)

-- ============================================================================
-- 6. `multiply`
-- ============================================================================

/-- Exact bidirectional specification of `product_kernel::multiply`. -/
theorem s5_multiply_spec (a b : Std.I64) :
    ∃ o, multiply a b = ok o ∧
      (o.isSome ↔ i64Fits (a.val * b.val)) ∧
      (∀ r, o = some r → r.val = a.val * b.val) :=
  wp_to_exists (by
    unfold multiply
    simp only [lift, bind_ok]
    have ha_cast : (IScalar.cast .I128 a).val = a.val := cast_i64_to_i128_val a
    have hb_cast : (IScalar.cast .I128 b).val = b.val := cast_i64_to_i128_val b
    have hprod_bounds : I128.min ≤ (IScalar.cast .I128 a).val * (IScalar.cast .I128 b).val ∧
        (IScalar.cast .I128 a).val * (IScalar.cast .I128 b).val ≤ I128.max := by
      rw [ha_cast, hb_cast]
      have ha1 : -(2 ^ 63 : ℤ) ≤ a.val := by scalar_tac
      have ha2 : a.val ≤ (2 ^ 63 : ℤ) - 1 := by scalar_tac
      have hb1 : -(2 ^ 63 : ℤ) ≤ b.val := by scalar_tac
      have hb2 : b.val ≤ (2 ^ 63 : ℤ) - 1 := by scalar_tac
      have h3 : I128.min = -(2 ^ 127 : ℤ) := i128_min_val
      have h4 : I128.max = (2 ^ 127 : ℤ) - 1 := i128_max_val
      rw [h3, h4]
      constructor <;> nlinarith
    apply WP.spec_bind (I128.mul_spec hprod_bounds.1 hprod_bounds.2); intro p hp
    have hp_eq : p.val = a.val * b.val := by rw [hp, ha_cast, hb_cast]
    have hnar := narrow_wp p
    rw [hp_eq] at hnar
    exact hnar)

-- ============================================================================
-- 7. `plan_step` & Algebraic Corollaries
-- ============================================================================

/-- Exact 3-way partition specification of `product_kernel::plan_step`. -/
theorem s5_plan_step_spec (width : Std.U32) (k : Std.U8) (child : Std.U32) (tree : Bool) :
    ∃ action, plan_step width k child tree = ok action ∧
      (action.val = 0 ↔ tree = true ∧ width.val ≤ child.val) ∧
      (action.val = 1 ↔ child.val < width.val ∧ (tree = true ∨ k.val ≤ width.val)) ∧
      (action.val = 2 ↔ tree = false ∧ (width.val ≤ child.val ∨ width.val < k.val)) :=
  wp_to_exists (by
    unfold plan_step
    by_cases hge : child ≥ width
    · rw [ite_eq_left hge]
      have hle : width.val ≤ child.val := by scalar_tac
      cases tree with
      | true =>
        simp only [ite_true, WP.spec_ok, true_and, true_or, Bool.true_eq_false, false_and, and_true]
        have h0 : (0#u8 : Std.U8).val = 0 := by decide
        exact ⟨⟨fun _ => hle, fun _ => h0⟩, ⟨fun h => absurd h (by omega), fun hlt => absurd hlt (by omega)⟩,
          ⟨fun h => absurd h (by omega), False.elim⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok, false_and, false_or, true_and]
        have h2 : (2#u8 : Std.U8).val = 2 := by decide
        exact ⟨⟨fun h => absurd h (by omega), False.elim⟩,
          ⟨fun h => absurd h (by omega), fun ⟨hlt, _⟩ => absurd hlt (by omega)⟩,
          ⟨fun _ => Or.inl hle, fun _ => h2⟩⟩
    · rw [ite_eq_right hge]
      have hlt : child.val < width.val := by scalar_tac
      cases tree with
      | true =>
        simp only [ite_true, WP.spec_ok, true_and, true_or, Bool.true_eq_false, false_and, and_true]
        have h1 : (1#u8 : Std.U8).val = 1 := by decide
        exact ⟨⟨fun h => absurd h (by omega), fun hle => absurd hle (by omega)⟩,
          ⟨fun _ => hlt, fun _ => h1⟩,
          ⟨fun h => absurd h (by omega), False.elim⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
        have hkcast : (UScalar.cast .U32 k).val = k.val := by scalar_tac
        by_cases hgt : UScalar.cast .U32 k > width
        · rw [ite_eq_left hgt, WP.spec_ok]
          simp only [false_and, false_or, true_and]
          have hwk : width.val < k.val := by
            have : width.val < (UScalar.cast .U32 k).val := by scalar_tac
            omega
          have h2 : (2#u8 : Std.U8).val = 2 := by decide
          exact ⟨⟨fun h => absurd h (by omega), False.elim⟩,
            ⟨fun h => absurd h (by omega), fun ⟨_, hle⟩ => absurd hle (by omega)⟩,
            ⟨fun _ => Or.inr hwk, fun _ => h2⟩⟩
        · rw [ite_eq_right hgt, WP.spec_ok]
          simp only [false_and, false_or, true_and]
          have hkw : k.val ≤ width.val := by
            have : ¬ width.val < (UScalar.cast .U32 k).val := by scalar_tac
            omega
          have h1 : (1#u8 : Std.U8).val = 1 := by decide
          exact ⟨⟨fun h => absurd h (by omega), False.elim⟩,
            ⟨fun _ => ⟨hlt, hkw⟩, fun _ => h1⟩,
            ⟨fun h => absurd h (by omega), fun hor => by rcases hor with hle | hlt' <;> omega⟩⟩)

/-- Every `plan_step` output lies strictly in `{0, 1, 2}`. -/
theorem s5_plan_step_range (width : Std.U32) (k : Std.U8) (child : Std.U32) (tree : Bool) :
    ∃ action, plan_step width k child tree = ok action ∧
      (action.val = 0 ∨ action.val = 1 ∨ action.val = 2) := by
  obtain ⟨a, ha, h0, h1, h2⟩ := s5_plan_step_spec width k child tree
  refine ⟨a, ha, ?_⟩
  by_cases hcw : width.val ≤ child.val
  · cases tree
    · exact Or.inr (Or.inr (h2.mpr ⟨rfl, Or.inl hcw⟩))
    · exact Or.inl (h0.mpr ⟨rfl, hcw⟩)
  · cases tree
    · by_cases hwk : width.val < k.val
      · exact Or.inr (Or.inr (h2.mpr ⟨rfl, Or.inr hwk⟩))
      · exact Or.inr (Or.inl (h1.mpr ⟨by omega, Or.inr (by omega)⟩))
    · exact Or.inr (Or.inl (h1.mpr ⟨by omega, Or.inl rfl⟩))

/-- `exact_right` never returns `some` when `shift > 63` or when `2^shift` fails to divide `value`. -/
theorem s5_exact_right_refuses_indivisible (value : Std.I64) (shift : Std.U32)
    (hpos : 0 < shift.val) (hbad : 63 < shift.val ∨ ¬ ((2 : ℤ) ^ shift.val ∣ value.val)) :
    exact_right value shift = ok none := by
  obtain ⟨o, ho, hiff, _⟩ := s5_exact_right_spec value shift
  cases o with
  | none => exact ho
  | some r =>
    exfalso
    rcases hiff.mp rfl with h0 | ⟨hle, hdvd⟩
    · omega
    · rcases hbad with hgt | hndvd
      · omega
      · exact hndvd hdvd

end ForShor2.ProductKernelBridge
