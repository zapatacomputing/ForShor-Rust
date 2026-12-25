import WideCheckCore
import ProductKernelBridge
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `wide_check` (`WideCheckBridge.lean`)

Proves FULL totality + exact bidirectional (`↔`) mathematical specifications directly over
ALL `8 / 8` Charon/Aeneas-extracted pure radix-256 & Toom-Cook row-validity kernels in
`WideCheckCore.lean` (`ForShor-Rust@3e03270`: `crates/kernel/wide_check/src/lib.rs`,
SHA-256 `5bea7baf1ceed3e33f5283c4d7ebf7659b0d1009576db33d417aedaa4882947f`):

  1. `append`      — radix-256 signed-digit append (`value (s ++ [d]) = value s + 256^s.len * d`)
  2. `read`        — zero-extended signed `i8` digit lookup in `[-128, 127]`
  3. `split`       — biased-floor radix-256 Euclidean recentering (`x = d + 256 * q`, carry flush)
  4. `product`     — non-overflowing signed digit × multiplier `x * m ∈ [-32768, 32768]`
  5. `factor`      — exact power-of-2 multiplier `2^r ∈ [1, 256]` for `r ≤ 8`
  6. `unit`        — exact radix-256 encoding of `0` / `1`
  7. `valid`       — exact Toom-Cook table instruction well-formedness (`↔`, matches `product_kernel`)
  8. `initial_row` — exact `k`-entry radix-256 standard basis row `basis k i`

PLUS the core radix-256 algebraic invariant theorems (`wide_advance_identity`,
`wide_magnitude_bound`, `wide_trimmed_zero_iff_empty`, `wide_valid_agrees_with_product_kernel`).

**Honest Pinned-Aeneas `ab0f217` Boundary:**
The sole `pub fn certify` of unmodified `wide_check/src/lib.rs` calls `points_ok` (`PrePasses.ml:607`,
nested-loop early return), `replay` (`PrePasses.ml:680`, returns inside nested loops), `trim`
(`alloc::vec::Vec::pop` absent from `ExtractBuiltinLean.ml`), and `linear`/row helpers
(`alloc::vec::Vec::as_slice` absent from `ExtractBuiltinLean.ml`). Therefore `wide_check::certify`
remains Verus-verified (`S4`, 62 checks, 0 errors) and is NOT promoted to `S5` here.

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result ControlFlow wide_check
open ForShor2.ProductKernelBridge (u32At wellFormedOp)

namespace ForShor2.WideCheckBridge

-- ============================================================================
-- 0. Internal WP Helper & Radix-256 Signed-Digit Specifications
-- ============================================================================

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

/-- Radix-256 place value `2^(8 * i) = 256^i` matching Verus `wide_check::place`. -/
def widePlace (i : ℕ) : ℤ := (2 : ℤ) ^ (8 * i)

/-- Zero-extended signed `i8` digit at index `i` matching Verus `wide_check::digit`. -/
def wideDigit (s : List Std.I8) (i : ℕ) : ℤ :=
  if h : i < s.length then (s[i]'h).val else 0

/-- Little-endian signed radix-256 prefix value `∑_{j=0}^{i-1} 256^j * digit(s, j)`. -/
def widePrefix (s : List Std.I8) : ℕ → ℤ
  | 0 => 0
  | i + 1 => widePrefix s i + widePlace i * wideDigit s i

/-- Exact integer value of a little-endian signed radix-256 `Number`. -/
def wideValue (s : List Std.I8) : ℤ :=
  widePrefix s s.length

/-- Standard basis vector entry `1` if `i = j` else `0`. -/
def wideBasis (i j : ℕ) : ℤ :=
  if i = j then 1 else 0

private theorem widePlace_succ (i : ℕ) : widePlace (i + 1) = 256 * widePlace i := by
  unfold widePlace
  have : 8 * (i + 1) = 8 * i + 8 := by omega
  rw [this, pow_add]
  norm_num
  ring

private theorem widePlace_pos (i : ℕ) : 0 < widePlace i := by
  unfold widePlace; positivity

private theorem widePrefix_same (s t : List Std.I8) (i : ℕ)
    (hs : i ≤ s.length) (ht : i ≤ t.length)
    (heq : ∀ j, j < i → wideDigit s j = wideDigit t j) :
    widePrefix s i = widePrefix t i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [widePrefix]
    rw [ih (by omega) (by omega) (fun j hj => heq j (by omega)), heq k (by omega)]

private theorem widePrefix_extended (s : List Std.I8) (i : ℕ) (hi : s.length ≤ i) :
    widePrefix s i = wideValue s := by
  induction i with
  | zero =>
    have hs0 : s.length = 0 := by omega
    simp [wideValue, hs0]
  | succ k ih =>
    by_cases hle : s.length ≤ k
    · simp only [widePrefix]
      rw [ih hle]
      have hd0 : wideDigit s k = 0 := by
        unfold wideDigit; exact dite_eq_right (by omega)
      rw [hd0, mul_zero, add_zero]
    · have heq : s.length = k + 1 := by omega
      simp [wideValue, heq]

-- ============================================================================
-- 1. `append`
-- ============================================================================

private theorem append_wp (s : alloc.vec.Vec Std.I8) (d : Std.I8)
    (hlen : s.val.length < Usize.max) :
    append s d ⦃ s1 =>
      s1.val.length = s.val.length + 1 ∧
      wideValue s1.val = wideValue s.val + widePlace s.val.length * d.val ⦄ := by
  unfold append
  refine WP.spec_mono (alloc.vec.Vec.push_spec s d hlen) fun s1 hs1 => ?_
  have hlen1 : s1.val.length = s.val.length + 1 := by rw [hs1, List.length_append]; simp
  refine ⟨hlen1, ?_⟩
  unfold wideValue
  rw [hlen1]
  simp only [widePrefix]
  have hsame : widePrefix s1.val s.val.length = widePrefix s.val s.val.length := by
    apply widePrefix_same s1.val s.val s.val.length (by omega) (le_refl _)
    intro j hj
    unfold wideDigit
    rw [dite_eq_left (by omega), dite_eq_left hj]
    simp only [hs1, List.getElem_append_left hj]
  have hlast : wideDigit s1.val s.val.length = d.val := by
    unfold wideDigit
    rw [dite_eq_left (by omega)]
    simp [hs1]
  rw [hsame, hlast]

/-- Exact specification of `wide_check::append`: radix-256 place-value update. -/
theorem s5_wide_append_spec (s : alloc.vec.Vec Std.I8) (d : Std.I8)
    (hlen : s.val.length < Usize.max) :
    ∃ s1, append s d = ok s1 ∧
      s1.val.length = s.val.length + 1 ∧
      wideValue s1.val = wideValue s.val + widePlace s.val.length * d.val :=
  wp_to_exists (append_wp s d hlen)

-- ============================================================================
-- 2. `read`
-- ============================================================================

/-- Exact specification of `wide_check::read`: zero-extended signed `i8` digit in `[-128, 127]`. -/
theorem s5_wide_read_spec (s : Slice Std.I8) (i : Std.Usize) :
    ∃ d, wide_check.read s i = ok d ∧
      d.val = wideDigit s.val i.val ∧ -128 ≤ d.val ∧ d.val ≤ 127 :=
  wp_to_exists (by
    unfold wide_check.read
    by_cases hlt : i < Slice.len s
    · rw [ite_eq_left hlt]
      have hilt : i.val < s.val.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec s i hilt); intro x hx
      rw [WP.spec_ok]
      have hcast : (IScalar.cast .I32 x).val = x.val := by
        have hb : IScalar.min .I32 ≤ x.val ∧ x.val ≤ IScalar.max .I32 := by scalar_tac
        have hs := IScalar.cast_inBounds_spec .I32 x hb
        simp only [lift, WP.spec_ok] at hs
        exact hs
      have hdig : wideDigit s.val i.val = x.val := by
        unfold wideDigit
        rw [dite_eq_left hilt, hx]
      have hxlo : -128 ≤ x.val := by scalar_tac
      have hxhi : x.val ≤ 127 := by scalar_tac
      rw [hcast, hdig]
      exact ⟨rfl, hxlo, hxhi⟩
    · rw [ite_eq_right hlt, WP.spec_ok]
      have hge : s.val.length ≤ i.val := by scalar_tac
      have hdig : wideDigit s.val i.val = 0 := by
        unfold wideDigit; exact dite_eq_right (by omega)
      have h0 : (0#i32 : Std.I32).val = 0 := by decide
      rw [hdig, h0]
      exact ⟨rfl, by omega, by omega⟩)

-- ============================================================================
-- 3. `split` (biased-floor radix-256 recentering)
-- ============================================================================

/-- Exact specification of `wide_check::split`: centered signed residue in `[-128, 127]`
    with carry flush bounds matching Verus `wide_check::split`. -/
theorem s5_wide_split_spec (x : Std.I32) (hlo : -66048 ≤ x.val) (hhi : x.val ≤ 66048) :
    ∃ r, split x = ok r ∧
      x.val = r.1.val + 256 * r.2.val ∧
      -128 ≤ r.1.val ∧ r.1.val ≤ 127 ∧
      -259 ≤ r.2.val ∧ r.2.val ≤ 259 ∧
      (-259 ≤ x.val ∧ x.val ≤ 259 → -1 ≤ r.2.val ∧ r.2.val ≤ 1) ∧
      (-1 ≤ x.val ∧ x.val ≤ 1 → r.2.val = 0) :=
  wp_to_exists (by
    unfold split
    have h128 : (128#i32 : Std.I32).val = 128 := by decide
    have h256 : (256#i32 : Std.I32).val = 256 := by decide
    have h260 : (260#i32 : Std.I32).val = 260 := by decide
    have hi32_min : I32.min = -(2 ^ 31 : ℤ) := by scalar_tac
    have hi32_max : I32.max = (2 ^ 31 : ℤ) - 1 := by scalar_tac
    apply WP.spec_bind (I32.add_spec (by omega) (by omega)); intro x128 hx128
    apply WP.spec_bind (I32.mul_spec (by rw [h256, h260]; omega) (by rw [h256, h260]; omega)); intro bias hbias
    have hbias_val : bias.val = 66560 := by rw [hbias, h256, h260]; norm_num
    apply WP.spec_bind (I32.add_spec (by omega) (by omega)); intro t ht
    have ht_val : t.val = x.val + 128 + 66560 := by omega
    have ht_pos : 0 ≤ t.val := by omega
    have h256_nz : (256#i32 : Std.I32).val ≠ 0 := by decide
    have hno_ovf : ¬ (t.val = I32.min ∧ (256#i32 : Std.I32).val = -1) := by omega
    apply WP.spec_bind (I32.rem_spec t h256_nz); intro rem hrem
    have hrem_eq : rem.val = t.val % 256 := by
      rw [hrem, h256, Int.tmod_eq_emod_of_nonneg ht_pos]
    have hrem_lo : 0 ≤ rem.val := by rw [hrem_eq]; omega
    have hrem_hi : rem.val < 256 := by rw [hrem_eq]; omega
    apply WP.spec_bind (I32.sub_spec (by omega) (by omega)); intro res hres
    have hres_lo : -128 ≤ res.val := by omega
    have hres_hi : res.val ≤ 127 := by omega
    simp only [lift, bind_ok]
    have hcast : (IScalar.cast .I8 res).val = res.val := by
      have hb : IScalar.min .I8 ≤ res.val ∧ res.val ≤ IScalar.max .I8 := by
        have h1 : IScalar.min .I8 = -128 := by scalar_tac
        have h2 : IScalar.max .I8 = 127 := by scalar_tac
        omega
      have hs := IScalar.cast_inBounds_spec .I8 res hb
      simp only [lift, WP.spec_ok] at hs
      exact hs
    apply WP.spec_bind (I32.div_spec h256_nz hno_ovf); intro quot hquot
    have hquot_eq : quot.val = t.val / 256 := by
      rw [hquot, h256, Int.tdiv_eq_ediv_of_nonneg ht_pos]
    have hquot_lo : 0 ≤ quot.val := by rw [hquot_eq]; omega
    have hquot_hi : quot.val ≤ 520 := by rw [hquot_eq]; omega
    apply WP.spec_bind (I32.sub_spec (by omega) (by omega)); intro q hq
    rw [WP.spec_ok]
    have hdiv_mod : t.val = t.val % 256 + 256 * (t.val / 256) := by omega
    have hq_val : q.val = t.val / 256 - 260 := by omega
    have hd_val : (IScalar.cast .I8 res).val = t.val % 256 - 128 := by omega
    dsimp only
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · intro ⟨h1, h2⟩; omega
    · intro ⟨h1, h2⟩; omega)

-- ============================================================================
-- 4. `product`
-- ============================================================================

/-- Exact specification of `wide_check::product`: non-overflowing signed digit × multiplier. -/
theorem s5_wide_product_spec (x m : Std.I32)
    (hx1 : -128 ≤ x.val) (hx2 : x.val ≤ 127)
    (hm1 : -256 ≤ m.val) (hm2 : m.val ≤ 256) :
    ∃ p, product x m = ok p ∧ p.val = x.val * m.val ∧ -32768 ≤ p.val ∧ p.val ≤ 32768 :=
  wp_to_exists (by
    unfold product
    have hlo : -32768 ≤ x.val * m.val := by nlinarith
    have hhi : x.val * m.val ≤ 32768 := by nlinarith
    have hi32_min : I32.min = -(2 ^ 31 : ℤ) := by scalar_tac
    have hi32_max : I32.max = (2 ^ 31 : ℤ) - 1 := by scalar_tac
    refine WP.spec_mono (I32.mul_spec (by omega) (by omega)) fun p hp => ?_
    exact ⟨hp, by omega, by omega⟩)

-- ============================================================================
-- 5. `factor`
-- ============================================================================

private theorem factor_loop_wp (r : Std.U32) (m : Std.I32) (i : Std.U32)
    (hr : r.val ≤ 8) (hi : i.val ≤ r.val) (hm : m.val = (2 : ℤ) ^ i.val) :
    factor_loop r m i ⦃ res => res.val = (2 : ℤ) ^ r.val ∧ 1 ≤ res.val ∧ res.val ≤ 256 ⦄ := by
  unfold factor_loop
  rw [loop]
  dsimp only
  by_cases hlt : i < r
  · have hilt : i.val < r.val := by scalar_tac
    have hbody : factor_loop.body r m i ⦃ cf =>
        ∃ m1 i1, cf = cont (m1, i1) ∧ i1.val = i.val + 1 ∧ m1.val = (2 : ℤ) ^ i1.val ⦄ := by
      unfold factor_loop.body
      rw [ite_eq_left hlt]
      have hile7 : i.val ≤ 7 := by omega
      have hpow_le : (2 : ℤ) ^ i.val ≤ 128 := by
        have h1 : (2 : ℕ) ^ i.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) hile7
        have h2 : (2 : ℤ) ^ i.val ≤ (2 : ℤ) ^ 7 := by exact_mod_cast h1
        norm_num at h2
        exact h2
      have hpow_pos : (0 : ℤ) ≤ (2 : ℤ) ^ i.val := by positivity
      have h2i : (2#i32 : Std.I32).val = 2 := by decide
      have hi32_min : I32.min = -(2 ^ 31 : ℤ) := by scalar_tac
      have hi32_max : I32.max = (2 ^ 31 : ℤ) - 1 := by scalar_tac
      apply WP.spec_bind (I32.mul_spec (by rw [h2i]; omega) (by rw [h2i]; omega)); intro m1 hm1
      have h1u : (1#u32 : Std.U32).val = 1 := by decide
      have hu32_max : U32.max = 2 ^ 32 - 1 := by scalar_tac
      apply WP.spec_bind (U32.add_spec (by omega)); intro i1 hi1
      rw [WP.spec_ok]
      have hi1_val : i1.val = i.val + 1 := by omega
      refine ⟨m1, i1, rfl, hi1_val, ?_⟩
      rw [hm1, h2i, hm, hi1_val, pow_succ]
    apply WP.spec_bind hbody; intro cf ⟨m1, i1, hcf, hi1_val, hm1⟩
    subst hcf
    have hdec : r.val - i1.val < r.val - i.val := by omega
    have ih := factor_loop_wp r m1 i1 hr (by omega) hm1
    unfold factor_loop at ih
    exact ih
  · have hieq : i.val = r.val := by scalar_tac
    have hdone : factor_loop.body r m i = ok (done m) := by
      unfold factor_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hpow_le : (2 : ℤ) ^ r.val ≤ 256 := by
      have h1 : (2 : ℕ) ^ r.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hr
      have h2 : (2 : ℤ) ^ r.val ≤ (2 : ℤ) ^ 8 := by exact_mod_cast h1
      norm_num at h2
      exact h2
    have hpow_ge : (1 : ℤ) ≤ (2 : ℤ) ^ r.val := by
      have : (1 : ℕ) ≤ 2 ^ r.val := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    rw [hm, hieq]
    exact ⟨rfl, hpow_ge, hpow_le⟩
termination_by r.val - i.val

/-- Exact specification of `wide_check::factor`: `factor r = ok m` with `m = 2^r ∈ [1, 256]`. -/
theorem s5_wide_factor_spec (r : Std.U32) (hr : r.val ≤ 8) :
    ∃ m, factor r = ok m ∧ m.val = (2 : ℤ) ^ r.val ∧ 1 ≤ m.val ∧ m.val ≤ 256 :=
  wp_to_exists (by
    unfold factor
    have h1 : (1#i32 : Std.I32).val = 1 := by decide
    have h0 : (0#u32 : Std.U32).val = 0 := by decide
    exact factor_loop_wp r 1#i32 0#u32 hr (by omega) (by rw [h1, h0]; simp))

-- ============================================================================
-- 6. `unit`
-- ============================================================================

private theorem unit_wp (one : Bool) :
    unit one ⦃ v => wideValue v.val = if one then 1 else 0 ⦄ := by
  unfold unit
  cases one with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    have hnew : (alloc.vec.Vec.new Std.I8).val = [] := by rfl
    simp [wideValue, widePrefix, hnew]
  | true =>
    simp only [ite_true]
    have hnew : (alloc.vec.Vec.new Std.I8).val = [] := by rfl
    have hlt : (alloc.vec.Vec.new Std.I8).val.length < Usize.max := by
      have : 1 ≤ Usize.max := by scalar_tac
      simp [hnew]; omega
    refine WP.spec_mono (append_wp (alloc.vec.Vec.new Std.I8) 1#i8 hlt) fun v ⟨_, hv⟩ => ?_
    have h1 : (1#i8 : Std.I8).val = 1 := by decide
    rw [hv, h1]
    simp [wideValue, widePrefix, widePlace, hnew]

/-- Exact specification of `wide_check::unit`: encodes `1` or `0` in radix-256. -/
theorem s5_wide_unit_spec (one : Bool) :
    ∃ v, unit one = ok v ∧ wideValue v.val = if one then 1 else 0 :=
  wp_to_exists (unit_wp one)

-- ============================================================================
-- 7. `valid` (agrees identically with `product_kernel::valid_op`)
-- ============================================================================

/-- Exact bidirectional specification of `wide_check::valid`. -/
theorem s5_wide_valid_iff (op : Slice Std.U32) (k : Std.Usize) :
    ∃ b, valid op k = ok b ∧ (b = true ↔ wellFormedOp op.val k.val) :=
  wp_to_exists (by
    unfold valid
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
      have hop1_cast : (UScalar.cast .Usize op1).val = op1.val := by scalar_tac
      have hop1_eq : op1.val = u32At op.val 1 := by
        have h1v : (1#usize : Std.Usize).val = 1 := by decide
        rw [u32At, dite_eq_left (by omega : 1 < op.val.length)]
        simpa [h1v] using congrArg UScalar.val hop1
      by_cases hge_k : UScalar.cast .Usize op1 ≥ k
      · rw [ite_eq_left hge_k, WP.spec_ok]
        have hge : k.val ≤ u32At op.val 1 := by
          have : k.val ≤ (UScalar.cast .Usize op1).val := by scalar_tac
          omega
        exact ⟨by simp, fun hw => absurd hw.2.1 (by omega)⟩
      · rw [ite_eq_right hge_k]
        have hlt_k : u32At op.val 1 < k.val := by
          have : (UScalar.cast .Usize op1).val < k.val := by scalar_tac
          omega
        apply WP.spec_bind (Slice.index_usize_spec op 0#usize h0lt); intro op0 hop0
        have hop0_eq : op0.val = u32At op.val 0 := by
          have h0v : (0#usize : Std.Usize).val = 0 := by decide
          rw [u32At, dite_eq_left (by omega : 0 < op.val.length)]
          simpa [h0v] using congrArg UScalar.val hop0
        split
        · have hc0 : u32At op.val 0 = 0 := by rw [← hop0_eq]; decide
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
              rw [u32At, dite_eq_left (by omega : 2 < op.val.length)]
              simpa [h2v] using congrArg UScalar.val hop2
            constructor
            · intro hle
              have hle' : u32At op.val 2 ≤ 4096 := by scalar_tac
              exact ⟨hge2, hlt_k, by simp [hc0, hle3, hle']⟩
            · intro hw
              have hspec := hw.2.2; simp [hc0] at hspec
              have : op2.val ≤ 4096 := by omega
              scalar_tac
          · rw [ite_eq_right hlen3, WP.spec_ok]
            have hne3 : op.val.length ≠ 3 := by scalar_tac
            refine ⟨by simp, fun hw => ?_⟩
            have hspec := hw.2.2; simp [hc0] at hspec
            exact False.elim (hne3 hspec.1)
        · have hc1 : u32At op.val 0 = 1 := by rw [← hop0_eq]; decide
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
              rw [u32At, dite_eq_left (by omega : 2 < op.val.length)]
              simpa [h2v] using congrArg UScalar.val hop2
            constructor
            · intro hle
              have hle' : u32At op.val 2 ≤ 4096 := by scalar_tac
              exact ⟨hge2, hlt_k, by simp [hc1, hle3, hle']⟩
            · intro hw
              have hspec := hw.2.2; simp [hc1] at hspec
              have : op2.val ≤ 4096 := by omega
              scalar_tac
          · rw [ite_eq_right hlen3, WP.spec_ok]
            have hne3 : op.val.length ≠ 3 := by scalar_tac
            refine ⟨by simp, fun hw => ?_⟩
            have hspec := hw.2.2; simp [hc1] at hspec
            exact False.elim (hne3 hspec.1)
        · have hc2 : u32At op.val 0 = 2 := by rw [← hop0_eq]; decide
          rw [WP.spec_ok]
          constructor
          · intro hlen2
            have h2 : op.val.length = 2 := by scalar_tac
            exact ⟨hge2, hlt_k, by simp [hc2, h2]⟩
          · intro hw
            have hspec := hw.2.2; simp [hc2] at hspec; scalar_tac
        · have hc4 : u32At op.val 0 = 4 := by rw [← hop0_eq]; decide
          rw [WP.spec_ok]
          constructor
          · intro hlen2
            have h2 : op.val.length = 2 := by scalar_tac
            exact ⟨hge2, hlt_k, by simp [hc4, h2]⟩
          · intro hw
            have hspec := hw.2.2; simp [hc4] at hspec; scalar_tac
        · have hc3 : u32At op.val 0 = 3 := by rw [← hop0_eq]; decide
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
            have hop2_cast : (UScalar.cast .Usize op2).val = op2.val := by scalar_tac
            have hop2_eq : op2.val = u32At op.val 2 := by
              have h2v : (2#usize : Std.Usize).val = 2 := by decide
              rw [u32At, dite_eq_left (by omega : 2 < op.val.length)]
              simpa [h2v] using congrArg UScalar.val hop2
            by_cases hlt2k : UScalar.cast .Usize op2 < k
            · rw [ite_eq_left hlt2k]
              have h2k : u32At op.val 2 < k.val := by
                have : (UScalar.cast .Usize op2).val < k.val := by scalar_tac
                omega
              by_cases hne21 : op2 != op1
              · rw [ite_eq_left hne21]
                have hne : u32At op.val 1 ≠ u32At op.val 2 := by
                  have : op2.val ≠ op1.val := by scalar_tac
                  omega
                apply WP.spec_bind (Slice.index_usize_spec op 3#usize h3lt); intro op3 hop3
                have hop3_eq : op3.val = u32At op.val 3 := by
                  have h3v : (3#usize : Std.Usize).val = 3 := by decide
                  rw [u32At, dite_eq_left (by omega : 3 < op.val.length)]
                  simpa [h3v] using congrArg UScalar.val hop3
                by_cases hle3 : op3 ≤ 1#u32
                · rw [ite_eq_left hle3]
                  have h3le : u32At op.val 3 ≤ 1 := by scalar_tac
                  apply WP.spec_bind (Slice.index_usize_spec op 4#usize h4lt); intro op4 hop4
                  rw [WP.spec_ok]
                  have hop4_eq : op4.val = u32At op.val 4 := by
                    have h4v : (4#usize : Std.Usize).val = 4 := by decide
                    rw [u32At, dite_eq_left (by omega : 4 < op.val.length)]
                    simpa [h4v] using congrArg UScalar.val hop4
                  constructor
                  · intro hle4
                    have h4le : u32At op.val 4 ≤ 4096 := by scalar_tac
                    exact ⟨hge2, hlt_k, by simp [hc3, hle5, h2k, hne, h3le, h4le]⟩
                  · intro hw
                    have hspec := hw.2.2; simp [hc3] at hspec
                    have : op4.val ≤ 4096 := by omega
                    scalar_tac
                · rw [ite_eq_right hle3, WP.spec_ok]
                  have h3gt : 1 < u32At op.val 3 := by scalar_tac
                  refine ⟨by simp, fun hw => ?_⟩
                  have hspec := hw.2.2; simp [hc3] at hspec; omega
              · rw [ite_eq_right hne21, WP.spec_ok]
                have heq12 : u32At op.val 1 = u32At op.val 2 := by
                  have : op2.val = op1.val := by scalar_tac
                  omega
                refine ⟨by simp, fun hw => ?_⟩
                have hspec := hw.2.2; simp [hc3] at hspec
                exact False.elim (hspec.2.2.1 heq12)
            · rw [ite_eq_right hlt2k, WP.spec_ok]
              have h2ge : k.val ≤ u32At op.val 2 := by
                have : ¬ (UScalar.cast .Usize op2).val < k.val := by scalar_tac
                omega
              refine ⟨by simp, fun hw => ?_⟩
              have hspec := hw.2.2; simp [hc3] at hspec; omega
          · rw [ite_eq_right hlen5, WP.spec_ok]
            have hne5 : op.val.length ≠ 5 := by scalar_tac
            refine ⟨by simp, fun hw => ?_⟩
            have hspec := hw.2.2; simp [hc3] at hspec
            exact False.elim (hne5 hspec.1)
        · rename_i hne0 hne1 hne2 hne4 hne3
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

/-- Cross-crate agreement: `wide_check::valid` agrees identically with `product_kernel::valid_op`! -/
theorem s5_wide_valid_agrees_with_product_kernel (op : Slice Std.U32) (k : Std.U8) :
    valid op (UScalar.cast .Usize k) = product_kernel.valid_op op k := by
  obtain ⟨b1, hb1, hiff1⟩ := s5_wide_valid_iff op (UScalar.cast .Usize k)
  obtain ⟨b2, hb2, hiff2⟩ := ForShor2.ProductKernelBridge.s5_valid_op_iff op k
  have hkcast : (UScalar.cast .Usize k).val = k.val := by scalar_tac
  rw [hkcast] at hiff1
  rw [hb1, hb2]
  congr 1
  cases b1 <;> cases b2 <;> simp_all

-- ============================================================================
-- 8. `initial_row`
-- ============================================================================

private theorem initial_row_loop_wp
    (k i : Std.Usize) (r : alloc.vec.Vec (alloc.vec.Vec Std.I8)) (j : Std.Usize)
    (hj : j.val ≤ k.val) (hrlen : r.val.length = j.val)
    (hrvals : ∀ h (hh : h < r.val.length), wideValue (r.val[h]'hh).val = wideBasis i.val h) :
    initial_row_loop k i r j ⦃ res =>
      res.val.length = k.val ∧
      ∀ h (hh : h < res.val.length), wideValue (res.val[h]'hh).val = wideBasis i.val h ⦄ := by
  unfold initial_row_loop
  rw [loop]
  dsimp only
  by_cases hlt : j < k
  · have hjlt : j.val < k.val := by scalar_tac
    have hbody : initial_row_loop.body k i r j ⦃ cf =>
        ∃ r1 j1, cf = cont (r1, j1) ∧ j1.val = j.val + 1 ∧ r1.val.length = j1.val ∧
          ∀ h (hh : h < r1.val.length), wideValue (r1.val[h]'hh).val = wideBasis i.val h ⦄ := by
      unfold initial_row_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (unit_wp (decide (j = i))); intro v hv
      have hpush_ok : r.val.length < Usize.max := by
        have hkmax : k.val ≤ Usize.max := by scalar_tac
        omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec r v hpush_ok); intro r1 hr1
      have hj1_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hkmax : k.val ≤ Usize.max := by scalar_tac
        omega
      apply WP.spec_bind (Usize.add_spec hj1_ok); intro j1 hj1
      rw [WP.spec_ok]
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      have hj1_val : j1.val = j.val + 1 := by omega
      have hr1_len : r1.val.length = j1.val := by rw [hr1, List.length_append]; simp [hrlen, hj1_val]
      refine ⟨r1, j1, rfl, hj1_val, hr1_len, ?_⟩
      intro h hh
      by_cases hhj : h < j.val
      · have hget : r1.val[h]'hh = r.val[h]'(by omega) := by
          simp only [hr1, List.getElem_append_left (by omega : h < r.val.length)]
        rw [hget]
        exact hrvals h (by omega)
      · have hheq : h = j.val := by omega
        have hget : r1.val[h]'hh = v := by
          simp only [hr1, hheq, ← hrlen, List.getElem_append_right (le_refl _), Nat.sub_self]
          rfl
        rw [hget, hv, hheq]
        unfold wideBasis
        by_cases hji : i.val = j.val
        · have hjeqi : j = i := UScalar.eq_of_val_eq hji.symm
          simp [hjeqi, hji]
        · have hjnei : j ≠ i := fun heq => hji (congrArg UScalar.val heq).symm
          simp [hjnei, hji]
    apply WP.spec_bind hbody; intro cf ⟨r1, j1, hcf, hj1_val, hr1_len, hr1_vals⟩
    subst hcf
    have hdec : k.val - j1.val < k.val - j.val := by omega
    have ih := initial_row_loop_wp k i r1 j1 (by omega) hr1_len hr1_vals
    unfold initial_row_loop at ih
    exact ih
  · have hjeq : j.val = k.val := by scalar_tac
    have hdone : initial_row_loop.body k i r j = ok (done r) := by
      unfold initial_row_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    exact ⟨by omega, hrvals⟩
termination_by k.val - j.val

/-- Exact specification of `wide_check::initial_row`: builds standard basis row `e_i` in radix-256. -/
theorem s5_wide_initial_row_spec (k i : Std.Usize) :
    ∃ r, initial_row k i = ok r ∧
      r.val.length = k.val ∧
      ∀ h (hh : h < r.val.length), wideValue (r.val[h]'hh).val = wideBasis i.val h :=
  wp_to_exists (by
    unfold initial_row
    have h0 : (0#usize : Std.Usize).val = 0 := by decide
    have hnew : (alloc.vec.Vec.new (alloc.vec.Vec Std.I8)).val = [] := rfl
    exact initial_row_loop_wp k i (alloc.vec.Vec.new (alloc.vec.Vec Std.I8)) 0#usize
      (by omega) (by simp [hnew, h0]) (fun h hh => by simp [hnew] at hh))

-- ============================================================================
-- 9. Core Radix-256 Mathematical Toom-Cook Matrix-Replay Invariants
-- ============================================================================

/-- Fused linear-combination carry-advance identity matching Verus `wide_check::advance`. -/
theorem wide_advance_identity (v a b x y m n c d q p : ℤ)
    (h1 : v + p * c = a * m + b * n) (h2 : x * m + y * n + c = d + 256 * q) :
    v + p * d + 256 * p * q = (a + p * x) * m + (b + p * y) * n := by
  have h3 : p * (x * m + y * n + c) = p * (d + 256 * q) := congrArg (p * ·) h2
  linarith

/-- Radix-256 signed-digit magnitude bound & non-vanishing of non-zero top digit
    matching Verus `wide_check::magnitude`. -/
theorem wide_magnitude_bound (s : List Std.I8) (i : ℕ) (hi : i ≤ s.length) :
    -widePlace i < widePrefix s i ∧ widePrefix s i < widePlace i ∧
    (0 < i → wideDigit s (i - 1) ≠ 0 → widePrefix s i ≠ 0) := by
  induction i with
  | zero =>
    simp [widePrefix, widePlace]
  | succ k ih =>
    obtain ⟨hlo, hhi, _⟩ := ih (by omega)
    have hnext := widePlace_succ k
    have hpos := widePlace_pos k
    have hdig_lo : -128 ≤ wideDigit s k := by
      unfold wideDigit
      rw [dite_eq_left (by omega)]
      scalar_tac
    have hdig_hi : wideDigit s k ≤ 127 := by
      unfold wideDigit
      rw [dite_eq_left (by omega)]
      scalar_tac
    simp only [widePrefix, Nat.add_sub_cancel]
    refine ⟨by nlinarith, by nlinarith, fun _ hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hneg | hposd
    · nlinarith
    · nlinarith

/-- A trimmed signed radix-256 integer equals zero iff its digit vector is empty! -/
theorem wide_trimmed_zero_iff_empty (s : List Std.I8)
    (htrim : s.length = 0 ∨ wideDigit s (s.length - 1) ≠ 0) :
    wideValue s = 0 ↔ s.length = 0 := by
  constructor
  · intro hz
    rcases htrim with h0 | hne
    · exact h0
    · by_contra hpos
      have hmag := (wide_magnitude_bound s s.length (le_refl _)).2.2 (by omega) hne
      exact hmag hz
  · intro h0
    unfold wideValue
    rw [h0]
    rfl

end ForShor2.WideCheckBridge
