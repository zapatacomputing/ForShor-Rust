import ToomCookFastCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# ForShor 2.0 Fast Toom-Cook & Peak-Width S5 Bridge (`ToomCookFastBridge.lean`)

Proves FULL totality + bidirectional (`↔`) correspondence specs directly over EVERY
`pub fn` (`9 / 9`) of the Charon/Aeneas-extracted shipped Layer-1 Verus S5 kernel
`ToomCookFastCore.lean` (`crates/kernel/forshor-kernel-toomcook-fast/src/lib.rs`,
verified & compiled by `verus --no-cheating --compile`), PLUS the headline Mathlib
mathematical theorems:

  1. **`s5_good_points_by_inv_implies_det_ne_zero`** (and `_rat_`):
     Whenever `good_points_by_inv_ok m_flat inv_t_flat dim scale_d = ok true`,
     `M * N = scale_d • 1` with `scale_d ≠ 0`, hence **`M.det ≠ 0`** via
     `Matrix.det_mul` + `Matrix.det_smul`!
  2. **`s5_witnessed_exact_width_iff` & `s5_witnessed_exact_width_iff_clog`**:
     `witnessed_exact_width_ok demand exp_e = ok true ↔
      exp_e ≤ 127 ∧ demand ≤ 2 ^ exp_e ∧ (exp_e = 0 ∨ 2 ^ (exp_e - 1) < demand)`
     uniquely pinpointing **`exp_e = Nat.clog 2 demand`**!
  3. **`s5_row_summary_dominates_demand_le`**:
     `PeakWitness.RowSummary` componentwise dominance implies exact demand monotonicity
     `dem_b ≤ dem_a` (and non-overflow preservation)!
  4. **`s5_flat_row_shift_r_step_divisible` & `s5_flat_identity_matrix_sound`**:
     Exact divisibility of `flat_row_shift_r_step_ok` and C4 identity soundness
     `flatToMatrix flat dim = 1` (with `.det = 1`)!

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result ControlFlow forshor_kernel_toomcook_fast
open scoped BigOperators

namespace ForShor2.ToomCookFastBridge

-- ============================================================================
-- 0. Internal WP & Scalar Shift Helpers
-- ============================================================================

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  Result.ok_injective h

private theorem i128_size_val : I128.size = 2 ^ 128 := by scalar_tac

private theorem u128_one_shl_u32_spec (k : Std.U32) (hk : k.val < 128) :
    (1#u128 <<< k) ⦃ v => v.val = 2 ^ k.val ⦄ := by
  have h1 : (1#u128 <<< k) ⦃ v => v.val = (1 * 2 ^ k.val) % 2 ^ 128 ⦄ := by step*
  refine WP.spec_mono h1 fun v hv => ?_
  have hlt : 2 ^ k.val < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) hk
  rw [hv, one_mul, Nat.mod_eq_of_lt hlt]

private theorem u128_one_shl_u64_spec (k : Std.U64) (hk : k.val < 128) :
    (1#u128 <<< k) ⦃ v => v.val = 2 ^ k.val ⦄ := by
  have h1 : (1#u128 <<< k) ⦃ v => v.val = (1 * 2 ^ k.val) % 2 ^ 128 ⦄ := by step*
  refine WP.spec_mono h1 fun v hv => ?_
  have hlt : 2 ^ k.val < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) hk
  rw [hv, one_mul, Nat.mod_eq_of_lt hlt]

private theorem i128_one_shl_u32_spec (k : Std.U32) (hk : k.val < 127) :
    (1#i128 <<< k) ⦃ v => v.val = (2 : ℤ) ^ k.val ⦄ := by
  have hlt128 : k.val < 128 := by omega
  have h1 := I128.ShiftLeft_spec (1#i128) k hlt128
  refine WP.spec_mono h1 fun v hv => ?_
  have hval := hv.1
  have h1v : (1#i128 : Std.I128).val = 1 := by decide
  rw [h1v, Int.shiftLeft_eq, one_mul, i128_size_val] at hval
  have hpow_le : (2 : ℕ) ^ k.val < 2 ^ 127 := Nat.pow_lt_pow_right (by omega) hk
  have hpow_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ k.val := by positivity
  have hpow_lt : (2 : ℤ) ^ k.val < (2 ^ 127 : ℤ) := by exact_mod_cast hpow_le
  have hbmod : Int.bmod ((2 : ℤ) ^ k.val) (2 ^ 128) = (2 : ℤ) ^ k.val := by
    rw [Int.bmod_eq_of_le] <;> norm_num <;> omega
  rw [hval, hbmod]

-- ============================================================================
-- 1. Mathematical Spec Definitions
-- ============================================================================

/-- `i128` range predicate in `ℤ`. -/
def i128Fits (x : ℤ) : Prop :=
  I128.min ≤ x ∧ x ≤ I128.max

/-- Exact integer prefix dot product `∑_{t < k} a[t] * b[t]`. -/
def dotPrefix (a b : List Std.I128) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let av : ℤ := if h : k < a.length then (a[k]'h).val else 0
      let bv : ℤ := if h : k < b.length then (b[k]'h).val else 0
      dotPrefix a b k + av * bv

/-- Exact intermediate non-overflow predicate for `mat_dot_row_checked` over `0..k`. -/
def dotNoOverflow (a b : List Std.I128) : ℕ → Prop
  | 0 => True
  | k + 1 =>
      let av : ℤ := if h : k < a.length then (a[k]'h).val else 0
      let bv : ℤ := if h : k < b.length then (b[k]'h).val else 0
      dotNoOverflow a b k ∧ i128Fits (av * bv) ∧ i128Fits (dotPrefix a b (k + 1))

/-- Exact integer prefix dot product with flat offsets `offA, offB`. -/
def flatDotPrefix (a b : List Std.I128) (offA offB : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let av : ℤ := if h : offA + k < a.length then (a[offA + k]'h).val else 0
      let bv : ℤ := if h : offB + k < b.length then (b[offB + k]'h).val else 0
      flatDotPrefix a b offA offB k + av * bv

/-- Exact intermediate non-overflow predicate for `flat_dot_checked` over `0..k`. -/
def flatDotNoOverflow (a b : List Std.I128) (offA offB : ℕ) : ℕ → Prop
  | 0 => True
  | k + 1 =>
      let av : ℤ := if h : offA + k < a.length then (a[offA + k]'h).val else 0
      let bv : ℤ := if h : offB + k < b.length then (b[offB + k]'h).val else 0
      flatDotNoOverflow a b offA offB k ∧ i128Fits (av * bv) ∧
        i128Fits (flatDotPrefix a b offA offB (k + 1))

/-- Read a flat row-major list of length `dim * dim` as a `Matrix (Fin dim) (Fin dim) ℤ`. -/
def flatToMatrix (flat : List Std.I128) (dim : ℕ) : Matrix (Fin dim) (Fin dim) ℤ :=
  fun i j =>
    if h : i.1 * dim + j.1 < flat.length then (flat[i.1 * dim + j.1]'h).val else 0

/-- Read a flat row-major `invT` list as `N = invTᵀ` (`N t j = invT[j * dim + t]`). -/
def flatInvTToMatrix (inv_t_flat : List Std.I128) (dim : ℕ) : Matrix (Fin dim) (Fin dim) ℤ :=
  fun t j =>
    if h : j.1 * dim + t.1 < inv_t_flat.length then (inv_t_flat[j.1 * dim + t.1]'h).val else 0

/-- Exact `PeakWitness.exactLeastExp_eq_iff` O(1) exponent specification. -/
def witnessedExactWidthSpec (demand exp_e : ℕ) : Prop :=
  exp_e ≤ 127 ∧ demand ≤ 2 ^ exp_e ∧ (exp_e = 0 ∨ 2 ^ (exp_e - 1) < demand)

/-- Exact `PeakWitness.RowSummary` componentwise dominance specification. -/
def rowSummaryDominatesSpec (pos_lo_a neg_lo_a top_a pos_lo_b neg_lo_b top_b : ℕ) : Prop :=
  pos_lo_b ≤ pos_lo_a ∧ neg_lo_b ≤ neg_lo_a ∧ top_b ≤ top_a

/-- Pure-`ℕ` `PeakWitness.summaryDemand` lower-side term. -/
def rowSummaryLoTerm (neg_lo top wx wz : ℕ) : ℕ :=
  neg_lo * (2 ^ wx - 1) + (if wz = 0 then 0 else top * 2 ^ (wz - 1))

/-- Pure-`ℕ` `PeakWitness.summaryDemand` upper-side term. -/
def rowSummaryHiTerm (pos_lo top wx wz : ℕ) : ℕ :=
  pos_lo * (2 ^ wx - 1) + (if wz = 0 then 0 else top * (2 ^ (wz - 1) - 1)) + 1

/-- Pure-`ℕ` `PeakWitness.summaryDemand` exact box demand. -/
def rowSummaryDemandSpec (pos_lo neg_lo top wx wz : ℕ) : ℕ :=
  max (rowSummaryLoTerm neg_lo top wx wz) (rowSummaryHiTerm pos_lo top wx wz)

/-- Exact non-overflow domain for `row_summary_demand_checked`. -/
def rowSummaryDemandFits (pos_lo neg_lo top wx wz : ℕ) : Prop :=
  wx ≤ 127 ∧ wz ≤ 128 ∧
    rowSummaryLoTerm neg_lo top wx wz ≤ U128.max ∧
    rowSummaryHiTerm pos_lo top wx wz ≤ U128.max

private theorem dotNoOverflow_mono {a b : List Std.I128} {k m : ℕ}
    (hkm : k ≤ m) (h : dotNoOverflow a b m) : dotNoOverflow a b k := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; trivial
  | succ m ih =>
    by_cases hkeq : k = m + 1
    · subst hkeq; exact h
    · exact ih (by omega) h.1

private theorem flatDotNoOverflow_mono {a b : List Std.I128} {offA offB k m : ℕ}
    (hkm : k ≤ m) (h : flatDotNoOverflow a b offA offB m) :
    flatDotNoOverflow a b offA offB k := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; trivial
  | succ m ih =>
    by_cases hkeq : k = m + 1
    · subst hkeq; exact h
    · exact ih (by omega) h.1

private theorem row_offset_le_sq {idx dim : ℕ} (h : idx < dim) :
    idx * dim + dim ≤ dim * dim := by
  have h1 : idx + 1 ≤ dim := by omega
  calc idx * dim + dim = (idx + 1) * dim := by ring
    _ ≤ dim * dim := Nat.mul_le_mul_right dim h1

theorem flatDotPrefix_eq_fin_sum (a b : List Std.I128) (offA offB dim : ℕ) :
    flatDotPrefix a b offA offB dim =
      ∑ t : Fin dim,
        (if h : offA + t.1 < a.length then (a[offA + t.1]'h).val else 0) *
        (if h : offB + t.1 < b.length then (b[offB + t.1]'h).val else 0) := by
  induction dim with
  | zero => simp [flatDotPrefix]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, flatDotPrefix, ih]
    rfl

theorem dotPrefix_eq_fin_sum (a b : List Std.I128) (n : ℕ) :
    dotPrefix a b n =
      ∑ t : Fin n,
        (if h : t.1 < a.length then (a[t.1]'h).val else 0) *
        (if h : t.1 < b.length then (b[t.1]'h).val else 0) := by
  induction n with
  | zero => simp [dotPrefix]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, dotPrefix, ih]
    rfl

-- ============================================================================
-- 2. `mat_dot_row_checked` & `good_points_inv_entry_ok`
-- ============================================================================

private theorem mat_dot_body_spec
    (m_row inv_t_row : Slice Std.I128) (n : Std.Usize) (acc : Std.I128) (t : Std.Usize)
    (hn1 : n.val = m_row.val.length) (hn2 : n.val = inv_t_row.val.length)
    (hlt : t < n)
    (hno : dotNoOverflow m_row.val inv_t_row.val t.val)
    (hacc : acc.val = dotPrefix m_row.val inv_t_row.val t.val) :
    mat_dot_row_checked_loop.body m_row inv_t_row n acc t ⦃ cf =>
      (cf = done (false, 0#i128) ∧ ¬ dotNoOverflow m_row.val inv_t_row.val n.val) ∨
      (∃ s t1, cf = cont (s, t1) ∧
        t1.val = t.val + 1 ∧
        dotNoOverflow m_row.val inv_t_row.val t1.val ∧
        s.val = dotPrefix m_row.val inv_t_row.val t1.val) ⦄ := by
  unfold mat_dot_row_checked_loop.body
  rw [ite_eq_left hlt]
  have ht_lt : t.val < n.val := by scalar_tac
  have htm : t.val < m_row.val.length := by omega
  have hti : t.val < inv_t_row.val.length := by omega
  apply WP.spec_bind (Slice.index_usize_spec m_row t htm); intro mv hmv
  apply WP.spec_bind (Slice.index_usize_spec inv_t_row t hti); intro iv hiv
  simp only [lift, bind_ok]
  have hmul_bv := I128.checked_mul_bv_spec mv iv
  change match I128.checked_mul mv iv with
    | some z => I128.min ≤ mv.val * iv.val ∧ mv.val * iv.val ≤ I128.max ∧ z.val = mv.val * iv.val ∧ z.bv = mv.bv * iv.bv
    | none => ¬ (I128.min ≤ mv.val * iv.val ∧ mv.val * iv.val ≤ I128.max) at hmul_bv
  cases hmo : I128.checked_mul mv iv with
  | none =>
    rw [hmo] at hmul_bv
    rw [WP.spec_ok]
    left
    refine ⟨rfl, fun hall => ?_⟩
    have hstep := dotNoOverflow_mono (show t.val + 1 ≤ n.val by omega) hall
    simp only [dotNoOverflow, htm, hti, _root_.dite_true, ← hmv, ← hiv, i128Fits] at hstep
    exact absurd hstep.2.1 hmul_bv
  | some p =>
    rw [hmo] at hmul_bv
    rcases hmul_bv with ⟨hpm1, hpm2, hpv, _⟩
    dsimp only
    have hadd_bv := I128.checked_add_bv_spec acc p
    change match I128.checked_add acc p with
      | some z => I128.min ≤ acc.val + p.val ∧ acc.val + p.val ≤ I128.max ∧ z.val = acc.val + p.val ∧ z.bv = acc.bv + p.bv
      | none => ¬ (I128.min ≤ acc.val + p.val ∧ acc.val + p.val ≤ I128.max) at hadd_bv
    cases hao : I128.checked_add acc p with
    | none =>
      rw [hao] at hadd_bv
      rw [WP.spec_ok]
      left
      refine ⟨rfl, fun hall => ?_⟩
      have hstep := dotNoOverflow_mono (show t.val + 1 ≤ n.val by omega) hall
      simp only [dotNoOverflow, dotPrefix, htm, hti, _root_.dite_true, ← hmv, ← hiv, ← hacc, ← hpv, i128Fits] at hstep
      exact absurd hstep.2.2 hadd_bv
    | some s =>
      rw [hao] at hadd_bv
      rcases hadd_bv with ⟨hsm1, hsm2, hsv, _⟩
      have ht1_ok : t.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hn_le : n.val ≤ Usize.max := by scalar_tac
        omega
      apply WP.spec_bind (Usize.add_spec ht1_ok); intro t1 ht1
      rw [WP.spec_ok]
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      have ht1_val : t1.val = t.val + 1 := by omega
      right
      refine ⟨s, t1, rfl, ht1_val, ?_, ?_⟩
      · rw [ht1_val]
        simp only [dotNoOverflow, dotPrefix, htm, hti, _root_.dite_true, ← hmv, ← hiv, ← hacc, ← hpv, i128Fits]
        exact ⟨hno, ⟨by rw [hpv]; exact hpm1, by rw [hpv]; exact hpm2⟩, ⟨hsm1, hsm2⟩⟩
      · rw [ht1_val]
        simp only [dotPrefix, htm, hti, _root_.dite_true, ← hmv, ← hiv, ← hacc, ← hpv]
        exact hsv

private theorem mat_dot_loop_spec
    (m_row inv_t_row : Slice Std.I128) (n : Std.Usize) (acc : Std.I128) (t : Std.Usize)
    (hn1 : n.val = m_row.val.length) (hn2 : n.val = inv_t_row.val.length)
    (ht : t.val ≤ n.val)
    (hno : dotNoOverflow m_row.val inv_t_row.val t.val)
    (hacc : acc.val = dotPrefix m_row.val inv_t_row.val t.val) :
    mat_dot_row_checked_loop m_row inv_t_row n acc t ⦃ res =>
      (res.1 = true ↔ dotNoOverflow m_row.val inv_t_row.val n.val) ∧
      (res.1 = true → res.2.val = dotPrefix m_row.val inv_t_row.val n.val) ∧
      (res.1 = false → res.2.val = 0) ⦄ := by
  unfold mat_dot_row_checked_loop
  rw [loop]
  by_cases hlt : t < n
  · apply WP.spec_bind (mat_dot_body_spec m_row inv_t_row n acc t hn1 hn2 hlt hno hacc)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨s, t1, rfl, ht1_val, hno1, hs1⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun hall => absurd hall hnot⟩, by simp, fun _ => by decide⟩
    · have hdec : n.val - t1.val < n.val - t.val := by scalar_tac
      have ih := mat_dot_loop_spec m_row inv_t_row n s t1 hn1 hn2 (by omega) hno1 hs1
      unfold mat_dot_row_checked_loop at ih
      exact ih
  · have hdone : mat_dot_row_checked_loop.body m_row inv_t_row n acc t = ok (done (true, acc)) := by
      unfold mat_dot_row_checked_loop.body; rw [ite_eq_right hlt]
    dsimp only
    rw [hdone, bind_ok, WP.spec_ok]
    have hteq : t.val = n.val := by scalar_tac
    rw [hteq] at hno hacc
    exact ⟨⟨fun _ => hno, fun _ => rfl⟩, fun _ => hacc, by simp⟩
termination_by n.val - t.val

/-- **Exact specification of `mat_dot_row_checked`.** -/
theorem s5_mat_dot_row_checked_spec (m_row inv_t_row : Slice Std.I128) :
    ∃ res, mat_dot_row_checked m_row inv_t_row = ok res ∧
      (res.1 = true ↔
        (m_row.val.length = inv_t_row.val.length ∧
          dotNoOverflow m_row.val inv_t_row.val m_row.val.length)) ∧
      (res.1 = true → res.2.val = dotPrefix m_row.val inv_t_row.val m_row.val.length) ∧
      (res.1 = false → res.2.val = 0) :=
  wp_to_exists (by
    unfold mat_dot_row_checked
    by_cases hne : Slice.len m_row != Slice.len inv_t_row
    · rw [ite_eq_left hne, WP.spec_ok]
      have hlen_ne : m_row.val.length ≠ inv_t_row.val.length := by scalar_tac
      exact ⟨⟨by simp, fun h => absurd h.1 hlen_ne⟩, by simp, fun _ => by decide⟩
    · rw [ite_eq_right hne]
      have hlen_eq : m_row.val.length = inv_t_row.val.length := by scalar_tac
      have hn1 : (Slice.len m_row).val = m_row.val.length := by scalar_tac
      have hn2 : (Slice.len m_row).val = inv_t_row.val.length := by omega
      have h0u : (0#usize : Std.Usize).val = 0 := by decide
      have h0i : (0#i128 : Std.I128).val = 0 := by decide
      have hloop := mat_dot_loop_spec m_row inv_t_row (Slice.len m_row) 0#i128 0#usize
        hn1 hn2 (by omega) (by rw [h0u]; trivial) (by rw [h0u, h0i]; rfl)
      refine WP.spec_mono hloop fun res hres => ?_
      rw [hn1] at hres
      exact ⟨⟨fun ht => ⟨hlen_eq, hres.1.mp ht⟩, fun ⟨_, hno⟩ => hres.1.mpr hno⟩,
             hres.2.1, hres.2.2⟩)

/-- **Exact bidirectional specification of `good_points_inv_entry_ok`.** -/
theorem s5_good_points_inv_entry_ok_iff
    (m_row inv_t_row : Slice Std.I128) (same_idx : Bool) (scale_d : Std.I128) :
    ∃ ok_b, good_points_inv_entry_ok m_row inv_t_row same_idx scale_d = ok ok_b ∧
      (ok_b = true ↔
        (scale_d.val ≠ 0 ∧
         1 ≤ m_row.val.length ∧
         m_row.val.length = inv_t_row.val.length ∧
         dotNoOverflow m_row.val inv_t_row.val m_row.val.length ∧
         dotPrefix m_row.val inv_t_row.val m_row.val.length =
           (if same_idx then scale_d.val else 0))) := by
  unfold good_points_inv_entry_ok
  by_cases hd0 : scale_d = 0#i128
  · rw [ite_eq_left hd0]
    refine ⟨false, rfl, ?_⟩
    have hv0 : scale_d.val = 0 := by rw [hd0]; decide
    simp [hv0]
  · rw [ite_eq_right hd0]
    have hdne : scale_d.val ≠ 0 := fun hv => hd0 (IScalar.eq_of_val_eq (by simpa using hv))
    by_cases hlen0 : Slice.len m_row = 0#usize
    · rw [ite_eq_left hlen0]
      refine ⟨false, rfl, ?_⟩
      have hl0 : m_row.val.length = 0 := by scalar_tac
      simp [hl0]
    · rw [ite_eq_right hlen0]
      have hlpos : 1 ≤ m_row.val.length := by scalar_tac
      by_cases hne : Slice.len m_row != Slice.len inv_t_row
      · rw [ite_eq_left hne]
        refine ⟨false, rfl, ?_⟩
        have hlne : m_row.val.length ≠ inv_t_row.val.length := by scalar_tac
        simp [hlne]
      · rw [ite_eq_right hne]
        have hleq : m_row.val.length = inv_t_row.val.length := by scalar_tac
        obtain ⟨⟨dot_ok, dot⟩, hdot_eq, hdot_iff, hdot_val, _⟩ :=
          s5_mat_dot_row_checked_spec m_row inv_t_row
        rw [hdot_eq, bind_ok]
        cases same_idx with
        | true =>
          simp only [↓reduceIte, bind_ok]
          cases dot_ok with
          | false =>
            refine ⟨false, rfl, ?_⟩
            simp only [Bool.false_eq_true, false_iff, not_and]
            intro _ _ _ hno _
            have := hdot_iff.mpr ⟨hleq, hno⟩
            cases this
          | true =>
            have hno : dotNoOverflow m_row.val inv_t_row.val m_row.val.length := (hdot_iff.mp rfl).2
            have hv : dot.val = dotPrefix m_row.val inv_t_row.val m_row.val.length := hdot_val rfl
            refine ⟨decide (dot = scale_d), rfl, ?_⟩
            simp only [decide_eq_true_eq]
            constructor
            · intro heq
              refine ⟨hdne, hlpos, hleq, hno, ?_⟩
              rw [← hv, heq]
            · rintro ⟨_, _, _, _, hdp⟩
              apply IScalar.eq_of_val_eq
              rw [hv, hdp]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          cases dot_ok with
          | false =>
            refine ⟨false, rfl, ?_⟩
            simp only [Bool.false_eq_true, false_iff, not_and]
            intro _ _ _ hno _
            have := hdot_iff.mpr ⟨hleq, hno⟩
            cases this
          | true =>
            have hno : dotNoOverflow m_row.val inv_t_row.val m_row.val.length := (hdot_iff.mp rfl).2
            have hv : dot.val = dotPrefix m_row.val inv_t_row.val m_row.val.length := hdot_val rfl
            refine ⟨decide (dot = 0#i128), rfl, ?_⟩
            simp only [decide_eq_true_eq]
            constructor
            · intro heq
              refine ⟨hdne, hlpos, hleq, hno, ?_⟩
              rw [← hv, heq]; decide
            · rintro ⟨_, _, _, _, hdp⟩
              apply IScalar.eq_of_val_eq
              rw [hv, hdp]; decide

-- ============================================================================
-- 3. `good_points_by_inv_ok` & Headline Matrix Determinant Theorem (`M.det ≠ 0`)
-- ============================================================================

private theorem flat_dot_body_spec
    (m_flat inv_t_flat : Slice Std.I128) (off_i off_j dim : Std.Usize)
    (acc : Std.I128) (t : Std.Usize)
    (hi_bound : off_i.val + dim.val ≤ m_flat.val.length)
    (hj_bound : off_j.val + dim.val ≤ inv_t_flat.val.length)
    (hlt : t < dim)
    (hno : flatDotNoOverflow m_flat.val inv_t_flat.val off_i.val off_j.val t.val)
    (hacc : acc.val = flatDotPrefix m_flat.val inv_t_flat.val off_i.val off_j.val t.val) :
    flat_dot_checked_loop.body m_flat inv_t_flat off_i off_j dim acc t ⦃ cf =>
      (cf = done (false, 0#i128) ∧
        ¬ flatDotNoOverflow m_flat.val inv_t_flat.val off_i.val off_j.val dim.val) ∨
      (∃ s t1, cf = cont (s, t1) ∧
        t1.val = t.val + 1 ∧
        flatDotNoOverflow m_flat.val inv_t_flat.val off_i.val off_j.val t1.val ∧
        s.val = flatDotPrefix m_flat.val inv_t_flat.val off_i.val off_j.val t1.val) ⦄ := by
  unfold flat_dot_checked_loop.body
  rw [ite_eq_left hlt]
  have ht_lt : t.val < dim.val := by scalar_tac
  have hmlen : m_flat.val.length ≤ Usize.max := m_flat.length_ineq
  have hilen : inv_t_flat.val.length ≤ Usize.max := inv_t_flat.length_ineq
  have hi_add_ok : off_i.val + t.val ≤ Usize.max := by omega
  apply WP.spec_bind (Usize.add_spec hi_add_ok); intro idx_i hidx_i
  have hidx_i_lt : idx_i.val < m_flat.val.length := by omega
  apply WP.spec_bind (Slice.index_usize_spec m_flat idx_i hidx_i_lt); intro mv hmv
  have hj_add_ok : off_j.val + t.val ≤ Usize.max := by omega
  apply WP.spec_bind (Usize.add_spec hj_add_ok); intro idx_j hidx_j
  have hidx_j_lt : idx_j.val < inv_t_flat.val.length := by omega
  apply WP.spec_bind (Slice.index_usize_spec inv_t_flat idx_j hidx_j_lt); intro iv hiv
  have htm : off_i.val + t.val < m_flat.val.length := by omega
  have hti : off_j.val + t.val < inv_t_flat.val.length := by omega
  have hmv_eq : (m_flat.val[off_i.val + t.val]'htm).val = mv.val := by
    have : m_flat.val[off_i.val + t.val]'htm = m_flat.val[idx_i.val]'hidx_i_lt := by
      congr 1; omega
    rw [this, hmv]
  have hiv_eq : (inv_t_flat.val[off_j.val + t.val]'hti).val = iv.val := by
    have : inv_t_flat.val[off_j.val + t.val]'hti = inv_t_flat.val[idx_j.val]'hidx_j_lt := by
      congr 1; omega
    rw [this, hiv]
  simp only [lift, bind_ok]
  have hmul_bv := I128.checked_mul_bv_spec mv iv
  change match I128.checked_mul mv iv with
    | some z => I128.min ≤ mv.val * iv.val ∧ mv.val * iv.val ≤ I128.max ∧ z.val = mv.val * iv.val ∧ z.bv = mv.bv * iv.bv
    | none => ¬ (I128.min ≤ mv.val * iv.val ∧ mv.val * iv.val ≤ I128.max) at hmul_bv
  cases hmo : I128.checked_mul mv iv with
  | none =>
    rw [hmo] at hmul_bv
    rw [WP.spec_ok]
    left
    refine ⟨rfl, fun hall => ?_⟩
    have hstep := flatDotNoOverflow_mono (show t.val + 1 ≤ dim.val by omega) hall
    simp only [flatDotNoOverflow, htm, hti, _root_.dite_true, hmv_eq, hiv_eq, i128Fits] at hstep
    exact absurd hstep.2.1 hmul_bv
  | some p =>
    rw [hmo] at hmul_bv
    rcases hmul_bv with ⟨hpm1, hpm2, hpv, _⟩
    dsimp only
    have hadd_bv := I128.checked_add_bv_spec acc p
    change match I128.checked_add acc p with
      | some z => I128.min ≤ acc.val + p.val ∧ acc.val + p.val ≤ I128.max ∧ z.val = acc.val + p.val ∧ z.bv = acc.bv + p.bv
      | none => ¬ (I128.min ≤ acc.val + p.val ∧ acc.val + p.val ≤ I128.max) at hadd_bv
    cases hao : I128.checked_add acc p with
    | none =>
      rw [hao] at hadd_bv
      rw [WP.spec_ok]
      left
      refine ⟨rfl, fun hall => ?_⟩
      have hstep := flatDotNoOverflow_mono (show t.val + 1 ≤ dim.val by omega) hall
      simp only [flatDotNoOverflow, flatDotPrefix, htm, hti, _root_.dite_true, hmv_eq, hiv_eq, ← hacc, ← hpv, i128Fits] at hstep
      exact absurd hstep.2.2 hadd_bv
    | some s =>
      rw [hao] at hadd_bv
      rcases hadd_bv with ⟨hsm1, hsm2, hsv, _⟩
      have ht1_ok : t.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        omega
      apply WP.spec_bind (Usize.add_spec ht1_ok); intro t1 ht1
      rw [WP.spec_ok]
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      have ht1_val : t1.val = t.val + 1 := by omega
      right
      refine ⟨s, t1, rfl, ht1_val, ?_, ?_⟩
      · rw [ht1_val]
        simp only [flatDotNoOverflow, flatDotPrefix, htm, hti, _root_.dite_true, hmv_eq, hiv_eq, ← hacc, ← hpv, i128Fits]
        exact ⟨hno, ⟨by rw [hpv]; exact hpm1, by rw [hpv]; exact hpm2⟩, ⟨hsm1, hsm2⟩⟩
      · rw [ht1_val]
        simp only [flatDotPrefix, htm, hti, _root_.dite_true, hmv_eq, hiv_eq, ← hacc, ← hpv]
        exact hsv

private theorem flat_dot_loop_spec
    (m_flat inv_t_flat : Slice Std.I128) (off_i off_j dim : Std.Usize)
    (acc : Std.I128) (t : Std.Usize)
    (hi_bound : off_i.val + dim.val ≤ m_flat.val.length)
    (hj_bound : off_j.val + dim.val ≤ inv_t_flat.val.length)
    (ht : t.val ≤ dim.val)
    (hno : flatDotNoOverflow m_flat.val inv_t_flat.val off_i.val off_j.val t.val)
    (hacc : acc.val = flatDotPrefix m_flat.val inv_t_flat.val off_i.val off_j.val t.val) :
    flat_dot_checked_loop m_flat inv_t_flat off_i off_j dim acc t ⦃ res =>
      (res.1 = true ↔ flatDotNoOverflow m_flat.val inv_t_flat.val off_i.val off_j.val dim.val) ∧
      (res.1 = true → res.2.val = flatDotPrefix m_flat.val inv_t_flat.val off_i.val off_j.val dim.val) ∧
      (res.1 = false → res.2.val = 0) ⦄ := by
  unfold flat_dot_checked_loop
  rw [loop]
  by_cases hlt : t < dim
  · apply WP.spec_bind
      (flat_dot_body_spec m_flat inv_t_flat off_i off_j dim acc t hi_bound hj_bound hlt hno hacc)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨s, t1, rfl, ht1_val, hno1, hs1⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun hall => absurd hall hnot⟩, by simp, fun _ => by decide⟩
    · have hdec : dim.val - t1.val < dim.val - t.val := by scalar_tac
      have ih := flat_dot_loop_spec m_flat inv_t_flat off_i off_j dim s t1
        hi_bound hj_bound (by omega) hno1 hs1
      unfold flat_dot_checked_loop at ih
      exact ih
  · have hdone : flat_dot_checked_loop.body m_flat inv_t_flat off_i off_j dim acc t =
        ok (done (true, acc)) := by
      unfold flat_dot_checked_loop.body; rw [ite_eq_right hlt]
    dsimp only
    rw [hdone, bind_ok, WP.spec_ok]
    have hteq : t.val = dim.val := by scalar_tac
    rw [hteq] at hno hacc
    exact ⟨⟨fun _ => hno, fun _ => rfl⟩, fun _ => hacc, by simp⟩
termination_by dim.val - t.val

private theorem flat_dot_checked_spec
    (m_flat inv_t_flat : Slice Std.I128) (off_i off_j dim : Std.Usize) :
    flat_dot_checked m_flat inv_t_flat off_i off_j dim ⦃ res =>
      (res.1 = true ↔
        (off_i.val + dim.val ≤ m_flat.val.length ∧
         off_j.val + dim.val ≤ inv_t_flat.val.length ∧
         flatDotNoOverflow m_flat.val inv_t_flat.val off_i.val off_j.val dim.val)) ∧
      (res.1 = true → res.2.val = flatDotPrefix m_flat.val inv_t_flat.val off_i.val off_j.val dim.val) ∧
      (res.1 = false → res.2.val = 0) ⦄ := by
  unfold flat_dot_checked
  by_cases h1 : off_i > Slice.len m_flat
  · rw [ite_eq_left h1, WP.spec_ok]
    have hgt : m_flat.val.length < off_i.val := by scalar_tac
    exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
  · rw [ite_eq_right h1]
    have hle1 : off_i.val ≤ (Slice.len m_flat).val := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec hle1); intro rem1 hrem1
    by_cases h2 : dim > rem1
    · rw [ite_eq_left h2, WP.spec_ok]
      have hgt : m_flat.val.length < off_i.val + dim.val := by scalar_tac
      exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
    · rw [ite_eq_right h2]
      have hbi : off_i.val + dim.val ≤ m_flat.val.length := by scalar_tac
      by_cases h3 : off_j > Slice.len inv_t_flat
      · rw [ite_eq_left h3, WP.spec_ok]
        have hgt : inv_t_flat.val.length < off_j.val := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
      · rw [ite_eq_right h3]
        have hle2 : off_j.val ≤ (Slice.len inv_t_flat).val := by scalar_tac
        apply WP.spec_bind (Usize.sub_spec hle2); intro rem2 hrem2
        by_cases h4 : dim > rem2
        · rw [ite_eq_left h4, WP.spec_ok]
          have hgt : inv_t_flat.val.length < off_j.val + dim.val := by scalar_tac
          exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
        · rw [ite_eq_right h4]
          have hbj : off_j.val + dim.val ≤ inv_t_flat.val.length := by scalar_tac
          have h0u : (0#usize : Std.Usize).val = 0 := by decide
          have h0i : (0#i128 : Std.I128).val = 0 := by decide
          have hloop := flat_dot_loop_spec m_flat inv_t_flat off_i off_j dim 0#i128 0#usize
            hbi hbj (by omega) (by rw [h0u]; trivial) (by rw [h0u, h0i]; rfl)
          refine WP.spec_mono hloop fun res hres => ?_
          exact ⟨⟨fun ht => ⟨hbi, hbj, hres.1.mp ht⟩, fun ⟨_, _, hno⟩ => hres.1.mpr hno⟩,
                 hres.2.1, hres.2.2⟩

private theorem good_points_by_inv_row_body_spec
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128)
    (i off_i j : Std.Usize)
    (hi : i.val < dim.val)
    (hsq : dim.val * dim.val ≤ Usize.max)
    (hm : m_flat.val.length = dim.val * dim.val)
    (hinv : inv_t_flat.val.length = dim.val * dim.val)
    (hoffi : off_i.val = i.val * dim.val)
    (hlt : j < dim) :
    good_points_by_inv_row_ok_loop.body m_flat inv_t_flat dim scale_d i off_i j ⦃ cf =>
      (cf = done false ∧
        ¬ (flatDotNoOverflow m_flat.val inv_t_flat.val (i.val * dim.val) (j.val * dim.val) dim.val ∧
           flatDotPrefix m_flat.val inv_t_flat.val (i.val * dim.val) (j.val * dim.val) dim.val =
             (if i.val = j.val then scale_d.val else 0))) ∨
      (∃ j1, cf = cont j1 ∧ j1.val = j.val + 1 ∧
        flatDotNoOverflow m_flat.val inv_t_flat.val (i.val * dim.val) (j.val * dim.val) dim.val ∧
        flatDotPrefix m_flat.val inv_t_flat.val (i.val * dim.val) (j.val * dim.val) dim.val =
          (if i.val = j.val then scale_d.val else 0)) ⦄ := by
  unfold good_points_by_inv_row_ok_loop.body
  rw [ite_eq_left hlt]
  have hj_lt : j.val < dim.val := by scalar_tac
  have hj_off_le : j.val * dim.val + dim.val ≤ dim.val * dim.val := row_offset_le_sq hj_lt
  have hi_off_le : off_i.val + dim.val ≤ m_flat.val.length := by
    have := row_offset_le_sq hi; omega
  have hj_mul_ok : j.val * dim.val ≤ Usize.max := by omega
  apply WP.spec_bind (Usize.mul_spec hj_mul_ok); intro off_j hoff_j
  have hj_bound : off_j.val + dim.val ≤ inv_t_flat.val.length := by omega
  apply WP.spec_bind (flat_dot_checked_spec m_flat inv_t_flat off_i off_j dim)
  intro ⟨dot_ok, dot⟩ ⟨hdot_iff, hdot_val, _⟩
  dsimp only at hdot_iff hdot_val
  have hexp_spec :
      (if i = j then ok scale_d else ok 0#i128) ⦃ exp =>
        exp.val = if i.val = j.val then scale_d.val else 0 ⦄ := by
    by_cases hij : i = j
    · rw [ite_eq_left hij, WP.spec_ok]
      have : i.val = j.val := by rw [hij]
      simp [this]
    · rw [ite_eq_right hij, WP.spec_ok]
      have : i.val ≠ j.val := fun hv => hij (UScalar.eq_of_val_eq hv)
      simp [this]
  apply WP.spec_bind hexp_spec; intro exp hexp
  cases dot_ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    left
    refine ⟨trivial, fun ⟨hno, _⟩ => ?_⟩
    rw [← hoffi, ← hoff_j] at hno
    have := hdot_iff.mpr ⟨hi_off_le, hj_bound, hno⟩
    cases this
  | true =>
    simp only [↓reduceIte]
    have hno_j : flatDotNoOverflow m_flat.val inv_t_flat.val (i.val * dim.val) (j.val * dim.val) dim.val := by
      rw [← hoffi, ← hoff_j]; exact (hdot_iff.mp rfl).2.2
    have hval_j : dot.val = flatDotPrefix m_flat.val inv_t_flat.val (i.val * dim.val) (j.val * dim.val) dim.val := by
      rw [← hoffi, ← hoff_j]; exact hdot_val rfl
    by_cases hne : dot != exp
    · rw [ite_eq_left hne, WP.spec_ok]
      have hval_ne : dot.val ≠ exp.val := fun hv => bne_iff_ne.mp hne (IScalar.eq_of_val_eq hv)
      left
      refine ⟨rfl, fun ⟨_, hdp⟩ => ?_⟩
      exact absurd (by rw [hval_j, hexp]; exact hdp) hval_ne
    · rw [ite_eq_right hne]
      have hval_eq : dot.val = exp.val := by simpa using hne
      have hj1_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have : dim.val ≤ Usize.max := by scalar_tac
        omega
      apply WP.spec_bind (Usize.add_spec hj1_ok); intro j1 hj1
      rw [WP.spec_ok]
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      right
      exact ⟨j1, rfl, by omega, hno_j, by rw [← hval_j, hval_eq, hexp]⟩

private theorem good_points_by_inv_row_loop_spec
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128)
    (i off_i j : Std.Usize)
    (hi : i.val < dim.val)
    (hsq : dim.val * dim.val ≤ Usize.max)
    (hm : m_flat.val.length = dim.val * dim.val)
    (hinv : inv_t_flat.val.length = dim.val * dim.val)
    (hoffi : off_i.val = i.val * dim.val)
    (hj : j.val ≤ dim.val) :
    good_points_by_inv_row_ok_loop m_flat inv_t_flat dim scale_d i off_i j ⦃ r =>
      r = true ↔
        ∀ c, j.val ≤ c → c < dim.val →
          flatDotNoOverflow m_flat.val inv_t_flat.val (i.val * dim.val) (c * dim.val) dim.val ∧
          flatDotPrefix m_flat.val inv_t_flat.val (i.val * dim.val) (c * dim.val) dim.val =
            (if i.val = c then scale_d.val else 0) ⦄ := by
  unfold good_points_by_inv_row_ok_loop
  rw [loop]
  by_cases hlt : j < dim
  · have hj_lt : j.val < dim.val := by scalar_tac
    apply WP.spec_bind
      (good_points_by_inv_row_body_spec m_flat inv_t_flat dim scale_d i off_i j hi hsq hm hinv hoffi hlt)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨j1, rfl, hj1_val, hno_j, hdp_j⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => absurd (hall j.val (le_refl _) hj_lt) hnot⟩
    · have hdec : dim.val - j1.val < dim.val - j.val := by omega
      have ih := good_points_by_inv_row_loop_spec m_flat inv_t_flat dim scale_d i off_i j1
        hi hsq hm hinv hoffi (by omega)
      unfold good_points_by_inv_row_ok_loop at ih
      refine WP.spec_mono ih fun r hr => ?_
      rw [hr, hj1_val]
      constructor
      · intro hrest c hc1 hc2
        by_cases hcj : c = j.val
        · subst hcj; exact ⟨hno_j, hdp_j⟩
        · exact hrest c (by omega) hc2
      · intro hall c hc1 hc2
        exact hall c (by omega) hc2
  · have hdone : good_points_by_inv_row_ok_loop.body m_flat inv_t_flat dim scale_d i off_i j =
        ok (done true) := by
      unfold good_points_by_inv_row_ok_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hjeq : j.val = dim.val := by scalar_tac
    exact ⟨fun _ c hc1 hc2 => by omega, fun _ => rfl⟩
termination_by dim.val - j.val

private theorem good_points_by_inv_row_spec
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128) (i : Std.Usize) :
    good_points_by_inv_row_ok m_flat inv_t_flat dim scale_d i ⦃ r =>
      r = true ↔
        (scale_d.val ≠ 0 ∧
         1 ≤ dim.val ∧
         i.val < dim.val ∧
         dim.val * dim.val ≤ Usize.max ∧
         m_flat.val.length = dim.val * dim.val ∧
         inv_t_flat.val.length = dim.val * dim.val ∧
         ∀ c, c < dim.val →
           flatDotNoOverflow m_flat.val inv_t_flat.val (i.val * dim.val) (c * dim.val) dim.val ∧
           flatDotPrefix m_flat.val inv_t_flat.val (i.val * dim.val) (c * dim.val) dim.val =
             (if i.val = c then scale_d.val else 0)) ⦄ := by
  unfold good_points_by_inv_row_ok
  by_cases hd0 : scale_d = 0#i128
  · rw [ite_eq_left hd0, WP.spec_ok]
    have hv0 : scale_d.val = 0 := by rw [hd0]; decide
    simp [hv0]
  · rw [ite_eq_right hd0]
    have hd : scale_d.val ≠ 0 := fun hv => hd0 (IScalar.eq_of_val_eq (by simpa using hv))
    by_cases hdim0 : dim = 0#usize
    · rw [ite_eq_left hdim0, WP.spec_ok]
      have hv0 : dim.val = 0 := by rw [hdim0]; decide
      simp [hv0]
    · rw [ite_eq_right hdim0]
      have hdim : 1 ≤ dim.val := by scalar_tac
      by_cases hige : i >= dim
      · rw [ite_eq_left hige, WP.spec_ok]
        have : dim.val ≤ i.val := by scalar_tac
        exact ⟨by simp, fun h => by omega⟩
      · rw [ite_eq_right hige]
        have hi : i.val < dim.val := by scalar_tac
        simp only [lift, bind_ok]
        have hcm := Usize.checked_mul_bv_spec dim dim
        cases hco : Usize.checked_mul dim dim with
        | none =>
          rw [hco] at hcm; rw [WP.spec_ok]
          exact ⟨by simp, fun h => by omega⟩
        | some v =>
          rw [hco] at hcm; rcases hcm with ⟨hsq, hv_eq, _⟩
          dsimp only
          by_cases hmne : Slice.len m_flat != v
          · rw [ite_eq_left hmne, WP.spec_ok]
            have : m_flat.val.length ≠ dim.val * dim.val := by scalar_tac
            exact ⟨by simp, fun h => absurd h.2.2.2.2.1 this⟩
          · rw [ite_eq_right hmne]
            have hm : m_flat.val.length = dim.val * dim.val := by scalar_tac
            by_cases hine : Slice.len inv_t_flat != v
            · rw [ite_eq_left hine, WP.spec_ok]
              have : inv_t_flat.val.length ≠ dim.val * dim.val := by scalar_tac
              exact ⟨by simp, fun h => absurd h.2.2.2.2.2.1 this⟩
            · rw [ite_eq_right hine]
              have hinv : inv_t_flat.val.length = dim.val * dim.val := by scalar_tac
              have hi_off_ok : i.val * dim.val ≤ Usize.max := by
                have := row_offset_le_sq hi; omega
              apply WP.spec_bind (Usize.mul_spec hi_off_ok); intro off_i hoff_i
              have h0u : (0#usize : Std.Usize).val = 0 := by decide
              have hloop := good_points_by_inv_row_loop_spec m_flat inv_t_flat dim scale_d i off_i 0#usize
                hi hsq hm hinv hoff_i (by omega)
              refine WP.spec_mono hloop fun r hr => ?_
              rw [hr, h0u]
              constructor
              · intro hall
                exact ⟨hd, hdim, hi, hsq, hm, hinv, fun c hc => hall c (Nat.zero_le _) hc⟩
              · rintro ⟨_, _, _, _, _, _, hall⟩ c _ hc
                exact hall c hc

private theorem good_points_by_inv_body_spec
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128) (i : Std.Usize)
    (hd : scale_d.val ≠ 0) (hdim : 1 ≤ dim.val)
    (hsq : dim.val * dim.val ≤ Usize.max)
    (hm : m_flat.val.length = dim.val * dim.val)
    (hinv : inv_t_flat.val.length = dim.val * dim.val)
    (hlt : i < dim) :
    good_points_by_inv_ok_loop.body m_flat inv_t_flat dim scale_d i ⦃ cf =>
      (cf = done false ∧
        ¬ ∀ c, c < dim.val →
          flatDotNoOverflow m_flat.val inv_t_flat.val (i.val * dim.val) (c * dim.val) dim.val ∧
          flatDotPrefix m_flat.val inv_t_flat.val (i.val * dim.val) (c * dim.val) dim.val =
            (if i.val = c then scale_d.val else 0)) ∨
      (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧
        ∀ c, c < dim.val →
          flatDotNoOverflow m_flat.val inv_t_flat.val (i.val * dim.val) (c * dim.val) dim.val ∧
          flatDotPrefix m_flat.val inv_t_flat.val (i.val * dim.val) (c * dim.val) dim.val =
            (if i.val = c then scale_d.val else 0)) ⦄ := by
  unfold good_points_by_inv_ok_loop.body
  rw [ite_eq_left hlt]
  have hi_lt : i.val < dim.val := by scalar_tac
  apply WP.spec_bind (good_points_by_inv_row_spec m_flat inv_t_flat dim scale_d i)
  intro b hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    left
    refine ⟨trivial, fun hrow => ?_⟩
    have := hb.mpr ⟨hd, hdim, hi_lt, hsq, hm, hinv, hrow⟩
    cases this
  | true =>
    simp only [↓reduceIte]
    have hrow := (hb.mp rfl).2.2.2.2.2.2
    have hi1_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      have : dim.val ≤ Usize.max := by scalar_tac
      omega
    apply WP.spec_bind (Usize.add_spec hi1_ok); intro i1 hi1
    rw [WP.spec_ok]
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    right
    exact ⟨i1, rfl, by omega, hrow⟩

private theorem good_points_by_inv_loop_spec
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128) (i : Std.Usize)
    (hd : scale_d.val ≠ 0) (hdim : 1 ≤ dim.val)
    (hsq : dim.val * dim.val ≤ Usize.max)
    (hm : m_flat.val.length = dim.val * dim.val)
    (hinv : inv_t_flat.val.length = dim.val * dim.val)
    (hi : i.val ≤ dim.val) :
    good_points_by_inv_ok_loop m_flat inv_t_flat dim scale_d i ⦃ r =>
      r = true ↔
        ∀ a c, i.val ≤ a → a < dim.val → c < dim.val →
          flatDotNoOverflow m_flat.val inv_t_flat.val (a * dim.val) (c * dim.val) dim.val ∧
          flatDotPrefix m_flat.val inv_t_flat.val (a * dim.val) (c * dim.val) dim.val =
            (if a = c then scale_d.val else 0) ⦄ := by
  unfold good_points_by_inv_ok_loop
  rw [loop]
  by_cases hlt : i < dim
  · have hi_lt : i.val < dim.val := by scalar_tac
    apply WP.spec_bind
      (good_points_by_inv_body_spec m_flat inv_t_flat dim scale_d i hd hdim hsq hm hinv hlt)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨i1, rfl, hi1_val, hrow⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => absurd (fun c hc => hall i.val c (le_refl _) hi_lt hc) hnot⟩
    · have hdec : dim.val - i1.val < dim.val - i.val := by omega
      have ih := good_points_by_inv_loop_spec m_flat inv_t_flat dim scale_d i1
        hd hdim hsq hm hinv (by omega)
      unfold good_points_by_inv_ok_loop at ih
      refine WP.spec_mono ih fun r hr => ?_
      rw [hr, hi1_val]
      constructor
      · intro hrest a c ha1 ha2 hc
        by_cases hai : a = i.val
        · subst hai; exact hrow c hc
        · exact hrest a c (by omega) ha2 hc
      · intro hall a c ha1 ha2 hc
        exact hall a c (by omega) ha2 hc
  · have hdone : good_points_by_inv_ok_loop.body m_flat inv_t_flat dim scale_d i =
        ok (done true) := by
      unfold good_points_by_inv_ok_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hieq : i.val = dim.val := by scalar_tac
    exact ⟨fun _ a _ ha1 ha2 _ => by omega, fun _ => rfl⟩
termination_by dim.val - i.val

/-- **Exact bidirectional specification of `good_points_by_inv_ok`.** -/
theorem s5_good_points_by_inv_ok_iff
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128) :
    ∃ ok_b, good_points_by_inv_ok m_flat inv_t_flat dim scale_d = ok ok_b ∧
      (ok_b = true ↔
        (scale_d.val ≠ 0 ∧
         1 ≤ dim.val ∧
         dim.val * dim.val ≤ Usize.max ∧
         m_flat.val.length = dim.val * dim.val ∧
         inv_t_flat.val.length = dim.val * dim.val ∧
         ∀ i j, i < dim.val → j < dim.val →
           flatDotNoOverflow m_flat.val inv_t_flat.val (i * dim.val) (j * dim.val) dim.val ∧
           flatDotPrefix m_flat.val inv_t_flat.val (i * dim.val) (j * dim.val) dim.val =
             (if i = j then scale_d.val else 0))) :=
  wp_to_exists (by
    unfold good_points_by_inv_ok
    by_cases hd0 : scale_d = 0#i128
    · rw [ite_eq_left hd0, WP.spec_ok]
      have hv0 : scale_d.val = 0 := by rw [hd0]; decide
      simp [hv0]
    · rw [ite_eq_right hd0]
      have hd : scale_d.val ≠ 0 := fun hv => hd0 (IScalar.eq_of_val_eq (by simpa using hv))
      by_cases hdim0 : dim = 0#usize
      · rw [ite_eq_left hdim0, WP.spec_ok]
        have hv0 : dim.val = 0 := by rw [hdim0]; decide
        simp [hv0]
      · rw [ite_eq_right hdim0]
        have hdim : 1 ≤ dim.val := by scalar_tac
        simp only [lift, bind_ok]
        have hcm := Usize.checked_mul_bv_spec dim dim
        cases hco : Usize.checked_mul dim dim with
        | none =>
          rw [hco] at hcm; rw [WP.spec_ok]
          exact ⟨by simp, fun h => by omega⟩
        | some v =>
          rw [hco] at hcm; rcases hcm with ⟨hsq, hv_eq, _⟩
          dsimp only
          by_cases hmne : Slice.len m_flat != v
          · rw [ite_eq_left hmne, WP.spec_ok]
            have : m_flat.val.length ≠ dim.val * dim.val := by scalar_tac
            exact ⟨by simp, fun h => absurd h.2.2.2.1 this⟩
          · rw [ite_eq_right hmne]
            have hm : m_flat.val.length = dim.val * dim.val := by scalar_tac
            by_cases hine : Slice.len inv_t_flat != v
            · rw [ite_eq_left hine, WP.spec_ok]
              have : inv_t_flat.val.length ≠ dim.val * dim.val := by scalar_tac
              exact ⟨by simp, fun h => absurd h.2.2.2.2.1 this⟩
            · rw [ite_eq_right hine]
              have hinv : inv_t_flat.val.length = dim.val * dim.val := by scalar_tac
              have h0u : (0#usize : Std.Usize).val = 0 := by decide
              have hloop := good_points_by_inv_loop_spec m_flat inv_t_flat dim scale_d 0#usize
                hd hdim hsq hm hinv (by omega)
              refine WP.spec_mono hloop fun r hr => ?_
              rw [hr, h0u]
              constructor
              · intro hall
                exact ⟨hd, hdim, hsq, hm, hinv, fun i j hi hj => hall i j (Nat.zero_le _) hi hj⟩
              · rintro ⟨_, _, _, _, _, hall⟩ i j _ hi hj
                exact hall i j hi hj)

/-- **Matrix equation soundness:** `good_points_by_inv_ok = ok true` implies
`M * N = scale_d • 1` over `ℤ` with `scale_d ≠ 0` and `1 ≤ dim`. -/
theorem s5_good_points_by_inv_mul_eq_smul_one
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128)
    (hok : good_points_by_inv_ok m_flat inv_t_flat dim scale_d = ok true) :
    scale_d.val ≠ 0 ∧ 1 ≤ dim.val ∧
      flatToMatrix m_flat.val dim.val * flatInvTToMatrix inv_t_flat.val dim.val =
        scale_d.val • (1 : Matrix (Fin dim.val) (Fin dim.val) ℤ) := by
  obtain ⟨b, hb, hiff⟩ := s5_good_points_by_inv_ok_iff m_flat inv_t_flat dim scale_d
  rw [hok] at hb
  have hbt : b = true := (ok_inj hb).symm
  obtain ⟨hd, hdim, _, _, _, hentries⟩ := hiff.mp hbt
  refine ⟨hd, hdim, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hdot := (hentries i.1 j.1 i.2 j.2).2
  rw [flatDotPrefix_eq_fin_sum] at hdot
  have hsum : (∑ t : Fin dim.val,
      flatToMatrix m_flat.val dim.val i t * flatInvTToMatrix inv_t_flat.val dim.val t j) =
      ∑ t : Fin dim.val,
        (if h : i.1 * dim.val + t.1 < m_flat.val.length then (m_flat.val[i.1 * dim.val + t.1]'h).val else 0) *
        (if h : j.1 * dim.val + t.1 < inv_t_flat.val.length then (inv_t_flat.val[j.1 * dim.val + t.1]'h).val else 0) := by
    rfl
  rw [hsum, hdot]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp [hij, hne]

/-- **HEADLINE THEOREM (C2 Witnessed Matrix-Inverse Determinant Non-Vanishing over `ℤ`):**
Whenever the shipped Rust/Verus S5 kernel `good_points_by_inv_ok` returns `ok true`,
the integer matrix `M = flatToMatrix m_flat dim` satisfies `M * N = scale_d • 1`
with `scale_d ≠ 0`, and therefore **`M.det ≠ 0`** (proved via `Matrix.det_mul` + `Matrix.det_smul`). -/
theorem s5_good_points_by_inv_implies_det_ne_zero
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128)
    (hok : good_points_by_inv_ok m_flat inv_t_flat dim scale_d = ok true) :
    (flatToMatrix m_flat.val dim.val).det ≠ 0 := by
  obtain ⟨hd, _, hmul⟩ := s5_good_points_by_inv_mul_eq_smul_one m_flat inv_t_flat dim scale_d hok
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  intro h0
  rw [h0, zero_mul] at hdet
  exact pow_ne_zero dim.val hd hdet.symm

/-- **C2 Determinant Non-Vanishing over `ℚ`** (direct bridge to `ToomCookFastCheck.GoodToomCookPoints`). -/
theorem s5_good_points_by_inv_implies_det_rat_ne_zero
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) (scale_d : Std.I128)
    (hok : good_points_by_inv_ok m_flat inv_t_flat dim scale_d = ok true) :
    ((flatToMatrix m_flat.val dim.val).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  have hz := s5_good_points_by_inv_implies_det_ne_zero m_flat inv_t_flat dim scale_d hok
  have hmap : ((flatToMatrix m_flat.val dim.val).map (Int.cast : ℤ → ℚ)).det =
      ((flatToMatrix m_flat.val dim.val).det : ℚ) := by
    simpa using ((Int.castRingHom ℚ).map_det (flatToMatrix m_flat.val dim.val)).symm
  rw [hmap]
  exact_mod_cast hz

/-- **Negative Control:** zero scale `scale_d = 0` is unconditionally refused. -/
theorem s5_good_points_by_inv_zero_scale_refused
    (m_flat inv_t_flat : Slice Std.I128) (dim : Std.Usize) :
    good_points_by_inv_ok m_flat inv_t_flat dim 0#i128 = ok false := by
  unfold good_points_by_inv_ok
  simp

-- ============================================================================
-- 4. `witnessed_exact_width_ok` & `Nat.clog 2 D` Uniqueness
-- ============================================================================

/-- **HEADLINE O(1) WITNESSED-EXPONENT THEOREM (exact `↔` spec):**
`witnessed_exact_width_ok demand exp_e` is total and returns `true` iff
`exp_e ≤ 127 ∧ demand ≤ 2 ^ exp_e ∧ (exp_e = 0 ∨ 2 ^ (exp_e - 1) < demand)`. -/
theorem s5_witnessed_exact_width_iff (demand : Std.U128) (exp_e : Std.U32) :
    ∃ ok_b, witnessed_exact_width_ok demand exp_e = ok ok_b ∧
      (ok_b = true ↔ witnessedExactWidthSpec demand.val exp_e.val) :=
  wp_to_exists (by
    unfold witnessed_exact_width_ok witnessedExactWidthSpec
    by_cases hgt : exp_e > 127#u32
    · rw [ite_eq_left hgt, WP.spec_ok]
      have : 127 < exp_e.val := by scalar_tac
      exact ⟨by simp, fun h => by omega⟩
    · rw [ite_eq_right hgt]
      have hle : exp_e.val ≤ 127 := by scalar_tac
      apply WP.spec_bind (u128_one_shl_u32_spec exp_e (by omega)); intro hi hhi
      by_cases hdgt : demand > hi
      · rw [ite_eq_left hdgt, WP.spec_ok]
        have : 2 ^ exp_e.val < demand.val := by scalar_tac
        exact ⟨by simp, fun h => by omega⟩
      · rw [ite_eq_right hdgt]
        have hdle : demand.val ≤ 2 ^ exp_e.val := by scalar_tac
        by_cases he0 : exp_e = 0#u32
        · rw [ite_eq_left he0, WP.spec_ok]
          have h0 : exp_e.val = 0 := by rw [he0]; decide
          exact ⟨fun _ => ⟨hle, hdle, Or.inl h0⟩, fun _ => rfl⟩
        · rw [ite_eq_right he0]
          have hpos : 1 ≤ exp_e.val := by scalar_tac
          have hsub_ok : (1#u32 : Std.U32).val ≤ exp_e.val := by
            have h1 : (1#u32 : Std.U32).val = 1 := by decide
            omega
          apply WP.spec_bind (U32.sub_spec hsub_ok); intro prev_e hprev_e
          have h1 : (1#u32 : Std.U32).val = 1 := by decide
          have hprev_val : prev_e.val = exp_e.val - 1 := by omega
          apply WP.spec_bind (u128_one_shl_u32_spec prev_e (by omega)); intro lo hlo
          rw [WP.spec_ok]
          rw [hprev_val] at hlo
          simp only [decide_eq_true_eq]
          constructor
          · intro hlt
            have hlo_lt : 2 ^ (exp_e.val - 1) < demand.val := by scalar_tac
            exact ⟨hle, hdle, Or.inr hlo_lt⟩
          · rintro ⟨_, _, h0 | hlo_lt⟩
            · omega
            · scalar_tac)

/-- Direct `= ok true ↔ ...` form of `s5_witnessed_exact_width_iff`. -/
theorem s5_witnessed_exact_width_ok_true_iff (demand : Std.U128) (exp_e : Std.U32) :
    witnessed_exact_width_ok demand exp_e = ok true ↔
      (exp_e.val ≤ 127 ∧ demand.val ≤ 2 ^ exp_e.val ∧
        (exp_e.val = 0 ∨ 2 ^ (exp_e.val - 1) < demand.val)) := by
  obtain ⟨b, hb, hiff⟩ := s5_witnessed_exact_width_iff demand exp_e
  rw [hb]
  constructor
  · intro h; exact hiff.mp (ok_inj h)
  · intro h; rw [hiff.mpr h]

/-- Pure `ℕ` characterization: `D ≤ 2^e ∧ (e = 0 ∨ 2^(e-1) < D) ↔ e = Nat.clog 2 D`. -/
theorem clog_two_eq_iff (D e : ℕ) :
    (D ≤ 2 ^ e ∧ (e = 0 ∨ 2 ^ (e - 1) < D)) ↔ e = Nat.clog 2 D := by
  constructor
  · rintro ⟨hle, hlo⟩
    have h1 : Nat.clog 2 D ≤ e := (Nat.clog_le_iff_le_pow (by omega)).mpr hle
    rcases hlo with rfl | hgt
    · omega
    · have h2 : e ≤ Nat.clog 2 D := by
        by_contra hlt
        have hlt' : Nat.clog 2 D ≤ e - 1 := by omega
        have hle' : D ≤ 2 ^ (e - 1) := (Nat.clog_le_iff_le_pow (by omega)).mp hlt'
        omega
      omega
  · rintro rfl
    refine ⟨Nat.le_pow_clog (by omega) D, ?_⟩
    by_cases h0 : Nat.clog 2 D = 0
    · exact Or.inl h0
    · right
      have hlt : Nat.clog 2 D - 1 < Nat.clog 2 D := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega)).mp hlt

/-- **Exact `Nat.clog 2` Pinning Theorem:**
`witnessed_exact_width_ok demand exp_e = ok true ↔ exp_e ≤ 127 ∧ exp_e = Nat.clog 2 demand`. -/
theorem s5_witnessed_exact_width_iff_clog (demand : Std.U128) (exp_e : Std.U32) :
    witnessed_exact_width_ok demand exp_e = ok true ↔
      (exp_e.val ≤ 127 ∧ exp_e.val = Nat.clog 2 demand.val) := by
  rw [s5_witnessed_exact_width_ok_true_iff, clog_two_eq_iff]

/-- **Uniqueness of Witnessed Exponent:** at most one `exp_e : Std.U32` satisfies
`witnessed_exact_width_ok demand exp_e = ok true`. -/
theorem s5_witnessed_exact_width_unique (demand : Std.U128) (e1 e2 : Std.U32)
    (h1 : witnessed_exact_width_ok demand e1 = ok true)
    (h2 : witnessed_exact_width_ok demand e2 = ok true) :
    e1 = e2 := by
  have hc1 := ((s5_witnessed_exact_width_iff_clog demand e1).mp h1).2
  have hc2 := ((s5_witnessed_exact_width_iff_clog demand e2).mp h2).2
  exact UScalar.eq_of_val_eq (hc1.trans hc2.symm)

-- ============================================================================
-- 5. `row_summary_dominates_ok` & `row_summary_demand_checked` Monotonicity
-- ============================================================================

/-- **Exact bidirectional specification of `row_summary_dominates_ok`.** -/
theorem s5_row_summary_dominates_ok_iff
    (pos_lo_a neg_lo_a top_a pos_lo_b neg_lo_b top_b : Std.U64) :
    ∃ ok_b, row_summary_dominates_ok pos_lo_a neg_lo_a top_a pos_lo_b neg_lo_b top_b = ok ok_b ∧
      (ok_b = true ↔
        rowSummaryDominatesSpec pos_lo_a.val neg_lo_a.val top_a.val
          pos_lo_b.val neg_lo_b.val top_b.val) :=
  wp_to_exists (by
    unfold row_summary_dominates_ok rowSummaryDominatesSpec
    step*)

/-- Reflexivity and transitivity of `row_summary_dominates_ok`. -/
theorem s5_row_summary_dominates_refl_trans
    (pa na ta pb nb tb pc nc tc : Std.U64) :
    row_summary_dominates_ok pa na ta pa na ta = ok true ∧
    (row_summary_dominates_ok pa na ta pb nb tb = ok true →
     row_summary_dominates_ok pb nb tb pc nc tc = ok true →
     row_summary_dominates_ok pa na ta pc nc tc = ok true) := by
  constructor
  · obtain ⟨b, hb, hiff⟩ := s5_row_summary_dominates_ok_iff pa na ta pa na ta
    rw [hb, hiff.mpr ⟨le_refl _, le_refl _, le_refl _⟩]
  · intro hab hbc
    obtain ⟨b1, hb1, hiff1⟩ := s5_row_summary_dominates_ok_iff pa na ta pb nb tb
    obtain ⟨b2, hb2, hiff2⟩ := s5_row_summary_dominates_ok_iff pb nb tb pc nc tc
    obtain ⟨b3, hb3, hiff3⟩ := s5_row_summary_dominates_ok_iff pa na ta pc nc tc
    rw [hab] at hb1; rw [hbc] at hb2
    obtain ⟨h1, h2, h3⟩ := hiff1.mp (ok_inj hb1).symm
    obtain ⟨h4, h5, h6⟩ := hiff2.mp (ok_inj hb2).symm
    rw [hb3, hiff3.mpr ⟨le_trans h4 h1, le_trans h5 h2, le_trans h6 h3⟩]

/-- **Exact specification of `row_summary_demand_checked`.** -/
theorem s5_row_summary_demand_checked_spec
    (pos_lo neg_lo top wx wz : Std.U64) :
    ∃ res, row_summary_demand_checked pos_lo neg_lo top wx wz = ok res ∧
      (res.1 = true ↔
        rowSummaryDemandFits pos_lo.val neg_lo.val top.val wx.val wz.val) ∧
      (res.1 = true →
        res.2.val = rowSummaryDemandSpec pos_lo.val neg_lo.val top.val wx.val wz.val) ∧
      (res.1 = false → res.2.val = 0) :=
  wp_to_exists (by
    unfold row_summary_demand_checked rowSummaryDemandFits rowSummaryDemandSpec
      rowSummaryLoTerm rowSummaryHiTerm
    by_cases hwx : wx > 127#u64
    · rw [ite_eq_left hwx, WP.spec_ok]
      have : 127 < wx.val := by scalar_tac
      exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
    · rw [ite_eq_right hwx]
      have hwx_le : wx.val ≤ 127 := by scalar_tac
      by_cases hwz : wz > 128#u64
      · rw [ite_eq_left hwz, WP.spec_ok]
        have : 128 < wz.val := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
      · rw [ite_eq_right hwz]
        have hwz_le : wz.val ≤ 128 := by scalar_tac
        apply WP.spec_bind (u128_one_shl_u64_spec wx (by omega)); intro shx hshx
        have h1_u128 : (1#u128 : Std.U128).val = 1 := by decide
        have h0_u128 : (0#u128 : Std.U128).val = 0 := by decide
        have hshx_pos : (1#u128 : Std.U128).val ≤ shx.val := by
          have : 1 ≤ 2 ^ wx.val := Nat.one_le_two_pow
          omega
        apply WP.spec_bind (U128.sub_spec hshx_pos); intro p_w hp_w
        have hpw_val : p_w.val = 2 ^ wx.val - 1 := by omega
        by_cases hwz0 : wz = 0#u64
        · rw [ite_eq_left hwz0]
          have hwz_val : wz.val = 0 := by rw [hwz0]; decide
          simp only [hwz_val, ↓reduceIte, add_zero, lift, bind_ok]
          have hneg_cast : (UScalar.cast .U128 neg_lo).val = neg_lo.val := by scalar_tac
          have hm1 := U128.checked_mul_bv_spec (UScalar.cast .U128 neg_lo) p_w
          cases ho1 : U128.checked_mul (UScalar.cast .U128 neg_lo) p_w with
          | none =>
            rw [ho1] at hm1; rw [WP.spec_ok]
            rw [hneg_cast, hpw_val] at hm1
            exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
          | some v =>
            rw [ho1] at hm1; rcases hm1 with ⟨hm1_le, hv_eq, _⟩
            rw [hneg_cast, hpw_val] at hm1_le hv_eq
            dsimp only
            have ha1 := U128.checked_add_bv_spec v 0#u128
            cases hao1 : U128.checked_add v 0#u128 with
            | none =>
              rw [hao1] at ha1; rw [WP.spec_ok]
              rw [h0_u128] at ha1; omega
            | some v1 =>
              rw [hao1] at ha1; rcases ha1 with ⟨_, hv1_eq, _⟩
              rw [h0_u128, add_zero, hv_eq] at hv1_eq
              dsimp only
              have hpos_cast : (UScalar.cast .U128 pos_lo).val = pos_lo.val := by scalar_tac
              have hm2 := U128.checked_mul_bv_spec (UScalar.cast .U128 pos_lo) p_w
              cases ho2 : U128.checked_mul (UScalar.cast .U128 pos_lo) p_w with
              | none =>
                rw [ho2] at hm2; rw [WP.spec_ok]
                rw [hpos_cast, hpw_val] at hm2
                exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
              | some v2 =>
                rw [ho2] at hm2; rcases hm2 with ⟨hm2_le, hv2_eq, _⟩
                rw [hpos_cast, hpw_val] at hm2_le hv2_eq
                dsimp only
                have ha2 := U128.checked_add_bv_spec v2 0#u128
                cases hao2 : U128.checked_add v2 0#u128 with
                | none =>
                  rw [hao2] at ha2; rw [WP.spec_ok]
                  rw [h0_u128] at ha2; omega
                | some v3 =>
                  rw [hao2] at ha2; rcases ha2 with ⟨_, hv3_eq, _⟩
                  rw [h0_u128, add_zero, hv2_eq] at hv3_eq
                  dsimp only
                  have ha3 := U128.checked_add_bv_spec v3 1#u128
                  cases hao3 : U128.checked_add v3 1#u128 with
                  | none =>
                    rw [hao3] at ha3; rw [WP.spec_ok]
                    rw [hv3_eq, h1_u128] at ha3
                    exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
                  | some v4 =>
                    rw [hao3] at ha3; rcases ha3 with ⟨ha3_le, hv4_eq, _⟩
                    rw [hv3_eq, h1_u128] at ha3_le hv4_eq
                    dsimp only
                    by_cases hcmp : v1 >= v4
                    · rw [ite_eq_left hcmp, WP.spec_ok]
                      have hge : v4.val ≤ v1.val := by scalar_tac
                      refine ⟨⟨fun _ => ⟨hwx_le, by omega, hm1_le, ha3_le⟩, fun _ => rfl⟩,
                              fun _ => by rw [hv1_eq]; rw [hv1_eq, hv4_eq] at hge; omega, by simp⟩
                    · rw [ite_eq_right hcmp, WP.spec_ok]
                      have hlt : v1.val < v4.val := by scalar_tac
                      refine ⟨⟨fun _ => ⟨hwx_le, by omega, hm1_le, ha3_le⟩, fun _ => rfl⟩,
                              fun _ => by rw [hv4_eq]; rw [hv1_eq, hv4_eq] at hlt; omega, by simp⟩
        · rw [ite_eq_right hwz0]
          have hwz_ne : wz.val ≠ 0 := fun hv => hwz0 (UScalar.eq_of_val_eq (by simpa using hv))
          simp only [hwz_ne, ↓reduceIte]
          have h1_u64 : (1#u64 : Std.U64).val = 1 := by decide
          have hsub_z_ok : (1#u64 : Std.U64).val ≤ wz.val := by omega
          apply WP.spec_bind (U64.sub_spec hsub_z_ok); intro wz_m1 hwz_m1
          have hwzm1_val : wz_m1.val = wz.val - 1 := by omega
          apply WP.spec_bind (u128_one_shl_u64_spec wz_m1 (by omega)); intro p_t hp_t
          rw [hwzm1_val] at hp_t
          have htop_cast : (UScalar.cast .U128 top).val = top.val := by scalar_tac
          simp only [lift, bind_ok]
          have hmt1 := U128.checked_mul_bv_spec (UScalar.cast .U128 top) p_t
          cases hot1 : U128.checked_mul (UScalar.cast .U128 top) p_t with
          | none =>
            rw [hot1] at hmt1; rw [WP.spec_ok]
            rw [htop_cast, hp_t] at hmt1
            exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
          | some v =>
            rw [hot1] at hmt1; rcases hmt1 with ⟨_, hv_eq, _⟩
            rw [htop_cast, hp_t] at hv_eq
            dsimp only
            have hpt_pos : (1#u128 : Std.U128).val ≤ p_t.val := by
              have : 1 ≤ 2 ^ (wz.val - 1) := Nat.one_le_two_pow
              omega
            apply WP.spec_bind (U128.sub_spec hpt_pos); intro p_t_m1 hp_t_m1
            have hptm1_val : p_t_m1.val = 2 ^ (wz.val - 1) - 1 := by omega
            have hmt2 := U128.checked_mul_bv_spec (UScalar.cast .U128 top) p_t_m1
            cases hot2 : U128.checked_mul (UScalar.cast .U128 top) p_t_m1 with
            | none =>
              rw [hot2] at hmt2; rw [WP.spec_ok]
              rw [htop_cast, hptm1_val] at hmt2
              exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
            | some v1 =>
              rw [hot2] at hmt2; rcases hmt2 with ⟨_, hv1_eq, _⟩
              rw [htop_cast, hptm1_val] at hv1_eq
              dsimp only
              have hneg_cast : (UScalar.cast .U128 neg_lo).val = neg_lo.val := by scalar_tac
              have hm2 := U128.checked_mul_bv_spec (UScalar.cast .U128 neg_lo) p_w
              cases ho2 : U128.checked_mul (UScalar.cast .U128 neg_lo) p_w with
              | none =>
                rw [ho2] at hm2; rw [WP.spec_ok]
                rw [hneg_cast, hpw_val] at hm2
                exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
              | some v2 =>
                rw [ho2] at hm2; rcases hm2 with ⟨_, hv2_eq, _⟩
                rw [hneg_cast, hpw_val] at hv2_eq
                dsimp only
                have ha2 := U128.checked_add_bv_spec v2 v
                cases hao2 : U128.checked_add v2 v with
                | none =>
                  rw [hao2] at ha2; rw [WP.spec_ok]
                  rw [hv2_eq, hv_eq] at ha2
                  exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
                | some v3 =>
                  rw [hao2] at ha2; rcases ha2 with ⟨hlo_le, hv3_eq, _⟩
                  rw [hv2_eq, hv_eq] at hlo_le hv3_eq
                  dsimp only
                  have hpos_cast : (UScalar.cast .U128 pos_lo).val = pos_lo.val := by scalar_tac
                  have hm4 := U128.checked_mul_bv_spec (UScalar.cast .U128 pos_lo) p_w
                  cases ho4 : U128.checked_mul (UScalar.cast .U128 pos_lo) p_w with
                  | none =>
                    rw [ho4] at hm4; rw [WP.spec_ok]
                    rw [hpos_cast, hpw_val] at hm4
                    exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
                  | some v4 =>
                    rw [ho4] at hm4; rcases hm4 with ⟨_, hv4_eq, _⟩
                    rw [hpos_cast, hpw_val] at hv4_eq
                    dsimp only
                    have ha5 := U128.checked_add_bv_spec v4 v1
                    cases hao5 : U128.checked_add v4 v1 with
                    | none =>
                      rw [hao5] at ha5; rw [WP.spec_ok]
                      rw [hv4_eq, hv1_eq] at ha5
                      exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
                    | some v5 =>
                      rw [hao5] at ha5; rcases ha5 with ⟨_, hv5_eq, _⟩
                      rw [hv4_eq, hv1_eq] at hv5_eq
                      dsimp only
                      have ha6 := U128.checked_add_bv_spec v5 1#u128
                      cases hao6 : U128.checked_add v5 1#u128 with
                      | none =>
                        rw [hao6] at ha6; rw [WP.spec_ok]
                        rw [hv5_eq, h1_u128] at ha6
                        exact ⟨⟨by simp, fun h => by omega⟩, by simp, fun _ => by decide⟩
                      | some v6 =>
                        rw [hao6] at ha6; rcases ha6 with ⟨hhi_le, hv6_eq, _⟩
                        rw [hv5_eq, h1_u128] at hhi_le hv6_eq
                        dsimp only
                        by_cases hcmp : v3 >= v6
                        · rw [ite_eq_left hcmp, WP.spec_ok]
                          have hge : v6.val ≤ v3.val := by scalar_tac
                          refine ⟨⟨fun _ => ⟨hwx_le, hwz_le, hlo_le, hhi_le⟩, fun _ => rfl⟩,
                                  fun _ => by rw [hv3_eq]; rw [hv3_eq, hv6_eq] at hge; omega, by simp⟩
                        · rw [ite_eq_right hcmp, WP.spec_ok]
                          have hlt : v3.val < v6.val := by scalar_tac
                          refine ⟨⟨fun _ => ⟨hwx_le, hwz_le, hlo_le, hhi_le⟩, fun _ => rfl⟩,
                                  fun _ => by rw [hv6_eq]; rw [hv3_eq, hv6_eq] at hlt; omega, by simp⟩)

/-- **HEADLINE DOMINANCE MONOTONICITY THEOREM (`PeakWitness.summaryDom_sound`):**
If `A` dominates `B` (`row_summary_dominates_ok ... = ok true`) and `A`'s demand
fits without overflow (`row_summary_demand_checked ... A ... = ok (true, dem_a)`),
then `B`'s demand ALSO fits without overflow AND satisfies **`dem_b ≤ dem_a`**! -/
theorem s5_row_summary_dominates_demand_le
    (pos_lo_a neg_lo_a top_a pos_lo_b neg_lo_b top_b wx wz : Std.U64)
    (dem_a : Std.U128)
    (hdom : row_summary_dominates_ok pos_lo_a neg_lo_a top_a pos_lo_b neg_lo_b top_b = ok true)
    (hda : row_summary_demand_checked pos_lo_a neg_lo_a top_a wx wz = ok (true, dem_a)) :
    ∃ dem_b,
      row_summary_demand_checked pos_lo_b neg_lo_b top_b wx wz = ok (true, dem_b) ∧
      dem_b.val ≤ dem_a.val := by
  obtain ⟨bd, hbd, hdom_iff⟩ :=
    s5_row_summary_dominates_ok_iff pos_lo_a neg_lo_a top_a pos_lo_b neg_lo_b top_b
  rw [hdom] at hbd
  obtain ⟨hpos, hneg, htop⟩ := hdom_iff.mp (ok_inj hbd).symm
  obtain ⟨ra, hra, hfa, hva, _⟩ := s5_row_summary_demand_checked_spec pos_lo_a neg_lo_a top_a wx wz
  rw [hda] at hra
  have hra_eq : ra = (true, dem_a) := (ok_inj hra).symm
  subst hra_eq
  obtain ⟨hwx, hwz, hlo_a_fit, hhi_a_fit⟩ := hfa.mp rfl
  have hdem_a_eq : dem_a.val =
      rowSummaryDemandSpec pos_lo_a.val neg_lo_a.val top_a.val wx.val wz.val := hva rfl
  have hlo_le : rowSummaryLoTerm neg_lo_b.val top_b.val wx.val wz.val ≤
      rowSummaryLoTerm neg_lo_a.val top_a.val wx.val wz.val := by
    unfold rowSummaryLoTerm
    have h1 := Nat.mul_le_mul_right (2 ^ wx.val - 1) hneg
    by_cases hz : wz.val = 0
    · simp only [hz, ↓reduceIte]; omega
    · simp only [hz, ↓reduceIte]
      have h2 := Nat.mul_le_mul_right (2 ^ (wz.val - 1)) htop
      omega
  have hhi_le : rowSummaryHiTerm pos_lo_b.val top_b.val wx.val wz.val ≤
      rowSummaryHiTerm pos_lo_a.val top_a.val wx.val wz.val := by
    unfold rowSummaryHiTerm
    have h1 := Nat.mul_le_mul_right (2 ^ wx.val - 1) hpos
    by_cases hz : wz.val = 0
    · simp only [hz, ↓reduceIte]; omega
    · simp only [hz, ↓reduceIte]
      have h2 := Nat.mul_le_mul_right (2 ^ (wz.val - 1) - 1) htop
      omega
  obtain ⟨⟨ok_b, dem_b⟩, hrb, hfb, hvb, _⟩ :=
    s5_row_summary_demand_checked_spec pos_lo_b neg_lo_b top_b wx wz
  dsimp only at hfb hvb
  have hok_b : ok_b = true := hfb.mpr ⟨hwx, hwz, le_trans hlo_le hlo_a_fit, le_trans hhi_le hhi_a_fit⟩
  subst hok_b
  refine ⟨dem_b, hrb, ?_⟩
  rw [hvb rfl, hdem_a_eq]
  unfold rowSummaryDemandSpec
  exact max_le_max hlo_le hhi_le

-- ============================================================================
-- 6. `flat_row_add_step_ok`, `flat_row_shift_r_step_ok`, `flat_identity_matrix_ok`
-- ============================================================================

private theorem flat_row_add_body_spec
    (dst_before src dst_after : Slice Std.I128) (sign_neg : Bool) (n j : Std.Usize)
    (hn1 : n.val = dst_before.val.length) (hn2 : n.val = src.val.length)
    (hn3 : n.val = dst_after.val.length) (hlt : j < n) :
    flat_row_add_step_ok_loop.body dst_before src dst_after sign_neg n j ⦃ cf =>
      have hjb : j.val < dst_before.val.length := by scalar_tac
      have hjs : j.val < src.val.length := by scalar_tac
      have hja : j.val < dst_after.val.length := by scalar_tac
      let stepEq :=
        (dst_after.val[j.val]'hja).val =
          (if sign_neg
           then (dst_before.val[j.val]'hjb).val - (src.val[j.val]'hjs).val
           else (dst_before.val[j.val]'hjb).val + (src.val[j.val]'hjs).val)
      (cf = done false ∧ ¬ stepEq) ∨
      (∃ j1, cf = cont j1 ∧ j1.val = j.val + 1 ∧ stepEq) ⦄ := by
  unfold flat_row_add_step_ok_loop.body
  rw [ite_eq_left hlt]
  have hj_lt : j.val < n.val := by scalar_tac
  have hjb : j.val < dst_before.val.length := by omega
  have hjs : j.val < src.val.length := by omega
  have hja : j.val < dst_after.val.length := by omega
  have hopt_spec :
      (if sign_neg then do
          let i ← Slice.index_usize dst_before j
          let i1 ← Slice.index_usize src j
          ok (I128.checked_sub i i1)
        else do
          let i ← Slice.index_usize dst_before j
          let i1 ← Slice.index_usize src j
          ok (I128.checked_add i i1)) ⦃ opt =>
        match opt with
        | some exp =>
          exp.val = if sign_neg
            then (dst_before.val[j.val]'hjb).val - (src.val[j.val]'hjs).val
            else (dst_before.val[j.val]'hjb).val + (src.val[j.val]'hjs).val
        | none =>
          ¬ i128Fits (if sign_neg
            then (dst_before.val[j.val]'hjb).val - (src.val[j.val]'hjs).val
            else (dst_before.val[j.val]'hjb).val + (src.val[j.val]'hjs).val) ⦄ := by
    cases sign_neg with
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (Slice.index_usize_spec dst_before j hjb); intro db hdb
      apply WP.spec_bind (Slice.index_usize_spec src j hjs); intro sv hsv
      rw [WP.spec_ok]
      have hsub := I128.checked_sub_bv_spec db sv
      change match I128.checked_sub db sv with
        | some z => I128.min ≤ db.val - sv.val ∧ db.val - sv.val ≤ I128.max ∧ z.val = db.val - sv.val ∧ z.bv = db.bv - sv.bv
        | none => ¬ (I128.min ≤ db.val - sv.val ∧ db.val - sv.val ≤ I128.max) at hsub
      cases hso : I128.checked_sub db sv with
      | none =>
        rw [hso] at hsub; simp only [i128Fits, ← hdb, ← hsv]; exact hsub
      | some z =>
        rw [hso] at hsub; simp only [← hdb, ← hsv]; exact hsub.2.2.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (Slice.index_usize_spec dst_before j hjb); intro db hdb
      apply WP.spec_bind (Slice.index_usize_spec src j hjs); intro sv hsv
      rw [WP.spec_ok]
      have hadd := I128.checked_add_bv_spec db sv
      change match I128.checked_add db sv with
        | some z => I128.min ≤ db.val + sv.val ∧ db.val + sv.val ≤ I128.max ∧ z.val = db.val + sv.val ∧ z.bv = db.bv + sv.bv
        | none => ¬ (I128.min ≤ db.val + sv.val ∧ db.val + sv.val ≤ I128.max) at hadd
      cases hao : I128.checked_add db sv with
      | none =>
        rw [hao] at hadd; simp only [i128Fits, ← hdb, ← hsv]; exact hadd
      | some z =>
        rw [hao] at hadd; simp only [← hdb, ← hsv]; exact hadd.2.2.1
  apply WP.spec_bind hopt_spec; intro opt hopt
  cases opt with
  | none =>
    rw [WP.spec_ok]
    left
    refine ⟨rfl, fun hstep => ?_⟩
    have hfit : i128Fits (dst_after.val[j.val]'hja).val := by
      unfold i128Fits; constructor <;> scalar_tac
    rw [hstep] at hfit
    exact absurd hfit hopt
  | some exp =>
    apply WP.spec_bind (Slice.index_usize_spec dst_after j hja); intro da hda
    by_cases hne : da != exp
    · rw [ite_eq_left hne, WP.spec_ok]
      have hval_ne : da.val ≠ exp.val := fun hv => bne_iff_ne.mp hne (IScalar.eq_of_val_eq hv)
      left
      refine ⟨rfl, fun hstep => ?_⟩
      exact absurd (by rw [hda, hstep, ← hopt]) hval_ne
    · rw [ite_eq_right hne]
      have hval_eq : da.val = exp.val := by simpa using hne
      have hj1_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have : n.val ≤ Usize.max := by scalar_tac
        omega
      apply WP.spec_bind (Usize.add_spec hj1_ok); intro j1 hj1
      rw [WP.spec_ok]
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      right
      exact ⟨j1, rfl, by omega, by rw [← hda, hval_eq, hopt]⟩

private theorem flat_row_add_loop_spec
    (dst_before src dst_after : Slice Std.I128) (sign_neg : Bool) (n j : Std.Usize)
    (hn1 : n.val = dst_before.val.length) (hn2 : n.val = src.val.length)
    (hn3 : n.val = dst_after.val.length) (hj : j.val ≤ n.val) :
    flat_row_add_step_ok_loop dst_before src dst_after sign_neg n j ⦃ r =>
      r = true ↔
        ∀ (k : ℕ) (hkb : k < dst_before.val.length) (hks : k < src.val.length)
          (hka : k < dst_after.val.length), j.val ≤ k →
          (dst_after.val[k]'hka).val =
            (if sign_neg
             then (dst_before.val[k]'hkb).val - (src.val[k]'hks).val
             else (dst_before.val[k]'hkb).val + (src.val[k]'hks).val) ⦄ := by
  unfold flat_row_add_step_ok_loop
  rw [loop]
  by_cases hlt : j < n
  · have hj_lt : j.val < n.val := by scalar_tac
    apply WP.spec_bind
      (flat_row_add_body_spec dst_before src dst_after sign_neg n j hn1 hn2 hn3 hlt)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨j1, rfl, hj1_val, hstep⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => absurd (hall j.val (by omega) (by omega) (by omega) (le_refl _)) hnot⟩
    · have hdec : n.val - j1.val < n.val - j.val := by omega
      have ih := flat_row_add_loop_spec dst_before src dst_after sign_neg n j1
        hn1 hn2 hn3 (by omega)
      unfold flat_row_add_step_ok_loop at ih
      refine WP.spec_mono ih fun r hr => ?_
      rw [hr, hj1_val]
      constructor
      · intro hrest k hkb hks hka hge
        by_cases hkj : k = j.val
        · subst hkj; exact hstep
        · exact hrest k hkb hks hka (by omega)
      · intro hall k hkb hks hka hge
        exact hall k hkb hks hka (by omega)
  · have hdone : flat_row_add_step_ok_loop.body dst_before src dst_after sign_neg n j =
        ok (done true) := by
      unfold flat_row_add_step_ok_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hjeq : j.val = n.val := by scalar_tac
    exact ⟨fun _ k hkb _ _ hge => by omega, fun _ => rfl⟩
termination_by n.val - j.val

/-- **Exact bidirectional specification of `flat_row_add_step_ok`.** -/
theorem s5_flat_row_add_step_ok_iff
    (dst_before src dst_after : Slice Std.I128) (sign_neg : Bool) :
    ∃ ok_b, flat_row_add_step_ok dst_before src dst_after sign_neg = ok ok_b ∧
      (ok_b = true ↔
        (1 ≤ dst_before.val.length ∧
         dst_before.val.length = src.val.length ∧
         dst_before.val.length = dst_after.val.length ∧
         ∀ (j : ℕ) (hjb : j < dst_before.val.length) (hjs : j < src.val.length)
           (hja : j < dst_after.val.length),
           (dst_after.val[j]'hja).val =
             (if sign_neg
              then (dst_before.val[j]'hjb).val - (src.val[j]'hjs).val
              else (dst_before.val[j]'hjb).val + (src.val[j]'hjs).val))) :=
  wp_to_exists (by
    unfold flat_row_add_step_ok
    by_cases h0 : Slice.len dst_before = 0#usize
    · rw [ite_eq_left h0, WP.spec_ok]
      have : dst_before.val.length = 0 := by scalar_tac
      exact ⟨by simp, fun h => by omega⟩
    · rw [ite_eq_right h0]
      have hpos : 1 ≤ dst_before.val.length := by scalar_tac
      by_cases hne1 : Slice.len dst_before != Slice.len src
      · rw [ite_eq_left hne1, WP.spec_ok]
        have : dst_before.val.length ≠ src.val.length := by scalar_tac
        exact ⟨by simp, fun h => absurd h.2.1 this⟩
      · rw [ite_eq_right hne1]
        have heq1 : dst_before.val.length = src.val.length := by scalar_tac
        by_cases hne2 : Slice.len dst_before != Slice.len dst_after
        · rw [ite_eq_left hne2, WP.spec_ok]
          have : dst_before.val.length ≠ dst_after.val.length := by scalar_tac
          exact ⟨by simp, fun h => absurd h.2.2.1 this⟩
        · rw [ite_eq_right hne2]
          have heq2 : dst_before.val.length = dst_after.val.length := by scalar_tac
          have hn1 : (Slice.len dst_before).val = dst_before.val.length := by scalar_tac
          have h0u : (0#usize : Std.Usize).val = 0 := by decide
          have hloop := flat_row_add_loop_spec dst_before src dst_after sign_neg
            (Slice.len dst_before) 0#usize hn1 (by omega) (by omega) (by omega)
          refine WP.spec_mono hloop fun r hr => ?_
          rw [hr, h0u]
          constructor
          · intro hall
            exact ⟨hpos, heq1, heq2, fun j hjb hjs hja => hall j hjb hjs hja (Nat.zero_le _)⟩
          · rintro ⟨_, _, _, hall⟩ j hjb hjs hja _
            exact hall j hjb hjs hja)

private theorem flat_row_shift_r_body_spec
    (row_before row_after : Slice Std.I128) (n : Std.Usize) (factor : Std.I128) (j : Std.Usize)
    (shift : ℕ) (hfac : factor.val = (2 : ℤ) ^ shift)
    (hn1 : n.val = row_before.val.length) (hn2 : n.val = row_after.val.length)
    (hlt : j < n) :
    flat_row_shift_r_step_ok_loop.body row_before row_after n factor j ⦃ cf =>
      have hjb : j.val < row_before.val.length := by scalar_tac
      have hja : j.val < row_after.val.length := by scalar_tac
      let stepEq := (row_after.val[j.val]'hja).val * (2 : ℤ) ^ shift = (row_before.val[j.val]'hjb).val
      (cf = done false ∧ ¬ stepEq) ∨
      (∃ j1, cf = cont j1 ∧ j1.val = j.val + 1 ∧ stepEq) ⦄ := by
  unfold flat_row_shift_r_step_ok_loop.body
  rw [ite_eq_left hlt]
  have hj_lt : j.val < n.val := by scalar_tac
  have hjb : j.val < row_before.val.length := by omega
  have hja : j.val < row_after.val.length := by omega
  apply WP.spec_bind (Slice.index_usize_spec row_after j hja); intro ra hra
  simp only [lift, bind_ok]
  have hmul := I128.checked_mul_bv_spec ra factor
  change match I128.checked_mul ra factor with
    | some z => I128.min ≤ ra.val * factor.val ∧ ra.val * factor.val ≤ I128.max ∧ z.val = ra.val * factor.val ∧ z.bv = ra.bv * factor.bv
    | none => ¬ (I128.min ≤ ra.val * factor.val ∧ ra.val * factor.val ≤ I128.max) at hmul
  cases hmo : I128.checked_mul ra factor with
  | none =>
    rw [hmo] at hmul; rw [WP.spec_ok]
    left
    refine ⟨rfl, fun hstep => ?_⟩
    have hfit : I128.min ≤ (row_before.val[j.val]'hjb).val ∧
        (row_before.val[j.val]'hjb).val ≤ I128.max := by
      constructor <;> scalar_tac
    rw [← hstep, ← hra, ← hfac] at hfit
    exact absurd hfit hmul
  | some prod =>
    rw [hmo] at hmul; rcases hmul with ⟨_, _, hprod_val, _⟩
    dsimp only
    apply WP.spec_bind (Slice.index_usize_spec row_before j hjb); intro rb hrb
    by_cases hne : prod != rb
    · rw [ite_eq_left hne, WP.spec_ok]
      have hval_ne : prod.val ≠ rb.val := fun hv => bne_iff_ne.mp hne (IScalar.eq_of_val_eq hv)
      left
      refine ⟨rfl, fun hstep => ?_⟩
      exact absurd (by rw [hprod_val, hra, hfac, hstep, ← hrb]) hval_ne
    · rw [ite_eq_right hne]
      have hval_eq : prod.val = rb.val := by simpa using hne
      have hj1_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have : n.val ≤ Usize.max := by scalar_tac
        omega
      apply WP.spec_bind (Usize.add_spec hj1_ok); intro j1 hj1
      rw [WP.spec_ok]
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      right
      exact ⟨j1, rfl, by omega, by rw [← hra, ← hfac, ← hprod_val, hval_eq, hrb]⟩

private theorem flat_row_shift_r_loop_spec
    (row_before row_after : Slice Std.I128) (n : Std.Usize) (factor : Std.I128) (j : Std.Usize)
    (shift : ℕ) (hfac : factor.val = (2 : ℤ) ^ shift)
    (hn1 : n.val = row_before.val.length) (hn2 : n.val = row_after.val.length)
    (hj : j.val ≤ n.val) :
    flat_row_shift_r_step_ok_loop row_before row_after n factor j ⦃ r =>
      r = true ↔
        ∀ (k : ℕ) (hkb : k < row_before.val.length) (hka : k < row_after.val.length),
          j.val ≤ k →
          (row_after.val[k]'hka).val * (2 : ℤ) ^ shift = (row_before.val[k]'hkb).val ⦄ := by
  unfold flat_row_shift_r_step_ok_loop
  rw [loop]
  by_cases hlt : j < n
  · have hj_lt : j.val < n.val := by scalar_tac
    apply WP.spec_bind
      (flat_row_shift_r_body_spec row_before row_after n factor j shift hfac hn1 hn2 hlt)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨j1, rfl, hj1_val, hstep⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => absurd (hall j.val (by omega) (by omega) (le_refl _)) hnot⟩
    · have hdec : n.val - j1.val < n.val - j.val := by omega
      have ih := flat_row_shift_r_loop_spec row_before row_after n factor j1 shift hfac
        hn1 hn2 (by omega)
      unfold flat_row_shift_r_step_ok_loop at ih
      refine WP.spec_mono ih fun r hr => ?_
      rw [hr, hj1_val]
      constructor
      · intro hrest k hkb hka hge
        by_cases hkj : k = j.val
        · subst hkj; exact hstep
        · exact hrest k hkb hka (by omega)
      · intro hall k hkb hka hge
        exact hall k hkb hka (by omega)
  · have hdone : flat_row_shift_r_step_ok_loop.body row_before row_after n factor j =
        ok (done true) := by
      unfold flat_row_shift_r_step_ok_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hjeq : j.val = n.val := by scalar_tac
    exact ⟨fun _ k hkb _ hge => by omega, fun _ => rfl⟩
termination_by n.val - j.val

/-- **Exact bidirectional specification of `flat_row_shift_r_step_ok`.** -/
theorem s5_flat_row_shift_r_step_ok_iff
    (row_before row_after : Slice Std.I128) (shift : Std.U32) :
    ∃ ok_b, flat_row_shift_r_step_ok row_before row_after shift = ok ok_b ∧
      (ok_b = true ↔
        (shift.val < 127 ∧
         1 ≤ row_before.val.length ∧
         row_before.val.length = row_after.val.length ∧
         ∀ (j : ℕ) (hjb : j < row_before.val.length) (hja : j < row_after.val.length),
           (row_after.val[j]'hja).val * (2 : ℤ) ^ shift.val =
             (row_before.val[j]'hjb).val)) :=
  wp_to_exists (by
    unfold flat_row_shift_r_step_ok
    by_cases hge : shift >= 127#u32
    · rw [ite_eq_left hge, WP.spec_ok]
      have : 127 ≤ shift.val := by scalar_tac
      exact ⟨by simp, fun h => by omega⟩
    · rw [ite_eq_right hge]
      have hsh : shift.val < 127 := by scalar_tac
      by_cases h0 : Slice.len row_before = 0#usize
      · rw [ite_eq_left h0, WP.spec_ok]
        have : row_before.val.length = 0 := by scalar_tac
        exact ⟨by simp, fun h => by omega⟩
      · rw [ite_eq_right h0]
        have hpos : 1 ≤ row_before.val.length := by scalar_tac
        by_cases hne : Slice.len row_before != Slice.len row_after
        · rw [ite_eq_left hne, WP.spec_ok]
          have : row_before.val.length ≠ row_after.val.length := by scalar_tac
          exact ⟨by simp, fun h => absurd h.2.2.1 this⟩
        · rw [ite_eq_right hne]
          have heq : row_before.val.length = row_after.val.length := by scalar_tac
          apply WP.spec_bind (i128_one_shl_u32_spec shift hsh); intro factor hfac
          have hn1 : (Slice.len row_before).val = row_before.val.length := by scalar_tac
          have h0u : (0#usize : Std.Usize).val = 0 := by decide
          have hloop := flat_row_shift_r_loop_spec row_before row_after (Slice.len row_before)
            factor 0#usize shift.val hfac hn1 (by omega) (by omega)
          refine WP.spec_mono hloop fun r hr => ?_
          rw [hr, h0u]
          constructor
          · intro hall
            exact ⟨hsh, hpos, heq, fun j hjb hja => hall j hjb hja (Nat.zero_le _)⟩
          · rintro ⟨_, _, _, hall⟩ j hjb hja _
            exact hall j hjb hja)

/-- **Exact Divisibility Corollary for `flat_row_shift_r_step_ok`:**
every entry in `row_before` is divisible by `2 ^ shift` with exact quotient `row_after[j]`. -/
theorem s5_flat_row_shift_r_step_divisible
    (row_before row_after : Slice Std.I128) (shift : Std.U32)
    (hok : flat_row_shift_r_step_ok row_before row_after shift = ok true) :
    shift.val < 127 ∧ row_before.val.length = row_after.val.length ∧
      ∀ (j : ℕ) (hjb : j < row_before.val.length) (hja : j < row_after.val.length),
        ((2 : ℤ) ^ shift.val ∣ (row_before.val[j]'hjb).val) ∧
        (row_before.val[j]'hjb).val / (2 : ℤ) ^ shift.val = (row_after.val[j]'hja).val ∧
        (row_before.val[j]'hjb).val % (2 : ℤ) ^ shift.val = 0 := by
  obtain ⟨b, hb, hiff⟩ := s5_flat_row_shift_r_step_ok_iff row_before row_after shift
  rw [hok] at hb
  obtain ⟨hsh, _, hlen, hall⟩ := hiff.mp (ok_inj hb).symm
  refine ⟨hsh, hlen, fun j hjb hja => ?_⟩
  have heq := hall j hjb hja
  have hpow_ne : (2 : ℤ) ^ shift.val ≠ 0 := pow_ne_zero shift.val (by norm_num)
  refine ⟨⟨(row_after.val[j]'hja).val, by rw [← heq, mul_comm]⟩, ?_, ?_⟩
  · rw [← heq, Int.mul_ediv_cancel _ hpow_ne]
  · rw [← heq, Int.mul_emod_left]

private theorem flat_identity_row_body_spec
    (flat : Slice Std.I128) (dim i off_i j : Std.Usize)
    (hi : i.val < dim.val)
    (hsq : dim.val * dim.val ≤ Usize.max)
    (hflen : flat.val.length = dim.val * dim.val)
    (hoffi : off_i.val = i.val * dim.val)
    (hlt : j < dim) :
    flat_identity_row_ok_loop.body flat dim i off_i j ⦃ cf =>
      have hidx_lt : i.val * dim.val + j.val < flat.val.length := by
        have := row_offset_le_sq hi; scalar_tac
      let stepEq := (flat.val[i.val * dim.val + j.val]'hidx_lt).val = (if i.val = j.val then 1 else 0)
      (cf = done false ∧ ¬ stepEq) ∨
      (∃ j1, cf = cont j1 ∧ j1.val = j.val + 1 ∧ stepEq) ⦄ := by
  unfold flat_identity_row_ok_loop.body
  rw [ite_eq_left hlt]
  have hj_lt : j.val < dim.val := by scalar_tac
  have hexp_spec :
      (if i = j then ok 1#i128 else ok 0#i128) ⦃ exp =>
        exp.val = if i.val = j.val then 1 else 0 ⦄ := by
    by_cases hij : i = j
    · rw [ite_eq_left hij, WP.spec_ok]
      have : i.val = j.val := by rw [hij]
      simp [this]
    · rw [ite_eq_right hij, WP.spec_ok]
      have : i.val ≠ j.val := fun hv => hij (UScalar.eq_of_val_eq hv)
      simp [this]
  apply WP.spec_bind hexp_spec; intro exp hexp
  have hidx_ok : off_i.val + j.val ≤ Usize.max := by
    have := row_offset_le_sq hi; omega
  apply WP.spec_bind (Usize.add_spec hidx_ok); intro idx hidx
  have hidx_lt : idx.val < flat.val.length := by
    have := row_offset_le_sq hi; omega
  apply WP.spec_bind (Slice.index_usize_spec flat idx hidx_lt); intro fv hfv
  have hj_flat_lt : i.val * dim.val + j.val < flat.val.length := by
    have := row_offset_le_sq hi; omega
  have hfv_eq : (flat.val[i.val * dim.val + j.val]'hj_flat_lt).val = fv.val := by
    have : flat.val[i.val * dim.val + j.val]'hj_flat_lt = flat.val[idx.val]'hidx_lt := by
      congr 1; omega
    rw [this, hfv]
  by_cases hne : fv != exp
  · rw [ite_eq_left hne, WP.spec_ok]
    have hval_ne : fv.val ≠ exp.val := fun hv => bne_iff_ne.mp hne (IScalar.eq_of_val_eq hv)
    left
    refine ⟨rfl, fun hstep => ?_⟩
    exact absurd (by rw [← hfv_eq, hstep, ← hexp]) hval_ne
  · rw [ite_eq_right hne]
    have hval_eq : fv.val = exp.val := by simpa using hne
    have hj1_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      have : dim.val ≤ Usize.max := by scalar_tac
      omega
    apply WP.spec_bind (Usize.add_spec hj1_ok); intro j1 hj1
    rw [WP.spec_ok]
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    right
    exact ⟨j1, rfl, by omega, by rw [hfv_eq, hval_eq, hexp]⟩

private theorem flat_identity_row_loop_spec
    (flat : Slice Std.I128) (dim i off_i j : Std.Usize)
    (hi : i.val < dim.val)
    (hsq : dim.val * dim.val ≤ Usize.max)
    (hflen : flat.val.length = dim.val * dim.val)
    (hoffi : off_i.val = i.val * dim.val)
    (hj : j.val ≤ dim.val) :
    flat_identity_row_ok_loop flat dim i off_i j ⦃ r =>
      r = true ↔
        ∀ (c : ℕ), c < dim.val → ∀ (hflt : i.val * dim.val + c < flat.val.length),
          j.val ≤ c →
          (flat.val[i.val * dim.val + c]'hflt).val = (if i.val = c then 1 else 0) ⦄ := by
  unfold flat_identity_row_ok_loop
  rw [loop]
  by_cases hlt : j < dim
  · have hj_lt : j.val < dim.val := by scalar_tac
    apply WP.spec_bind (flat_identity_row_body_spec flat dim i off_i j hi hsq hflen hoffi hlt)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨j1, rfl, hj1_val, hstep⟩
    · rw [WP.spec_ok]
      have hflt : i.val * dim.val + j.val < flat.val.length := by
        have := row_offset_le_sq hi; omega
      exact ⟨by simp, fun hall => absurd (hall j.val hj_lt hflt (le_refl _)) hnot⟩
    · have hdec : dim.val - j1.val < dim.val - j.val := by omega
      have ih := flat_identity_row_loop_spec flat dim i off_i j1 hi hsq hflen hoffi (by omega)
      unfold flat_identity_row_ok_loop at ih
      refine WP.spec_mono ih fun r hr => ?_
      rw [hr, hj1_val]
      constructor
      · intro hrest c hc hflt hge
        by_cases hcj : c = j.val
        · subst hcj; exact hstep
        · exact hrest c hc hflt (by omega)
      · intro hall c hc hflt hge
        exact hall c hc hflt (by omega)
  · have hdone : flat_identity_row_ok_loop.body flat dim i off_i j = ok (done true) := by
      unfold flat_identity_row_ok_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hjeq : j.val = dim.val := by scalar_tac
    exact ⟨fun _ c hc _ hge => by omega, fun _ => rfl⟩
termination_by dim.val - j.val

private theorem flat_identity_row_spec
    (flat : Slice Std.I128) (dim i : Std.Usize) :
    flat_identity_row_ok flat dim i ⦃ r =>
      r = true ↔
        (1 ≤ dim.val ∧
         i.val < dim.val ∧
         dim.val * dim.val ≤ Usize.max ∧
         flat.val.length = dim.val * dim.val ∧
         ∀ (c : ℕ), c < dim.val → ∀ (hflt : i.val * dim.val + c < flat.val.length),
           (flat.val[i.val * dim.val + c]'hflt).val = (if i.val = c then 1 else 0)) ⦄ := by
  unfold flat_identity_row_ok
  by_cases hdim0 : dim = 0#usize
  · rw [ite_eq_left hdim0, WP.spec_ok]
    have : dim.val = 0 := by rw [hdim0]; decide
    simp [this]
  · rw [ite_eq_right hdim0]
    have hdim : 1 ≤ dim.val := by scalar_tac
    by_cases hige : i >= dim
    · rw [ite_eq_left hige, WP.spec_ok]
      have : dim.val ≤ i.val := by scalar_tac
      exact ⟨by simp, fun h => by omega⟩
    · rw [ite_eq_right hige]
      have hi : i.val < dim.val := by scalar_tac
      simp only [lift, bind_ok]
      have hcm := Usize.checked_mul_bv_spec dim dim
      cases hco : Usize.checked_mul dim dim with
      | none =>
        rw [hco] at hcm; rw [WP.spec_ok]
        exact ⟨by simp, fun h => by omega⟩
      | some v =>
        rw [hco] at hcm; rcases hcm with ⟨hsq, hv_eq, _⟩
        dsimp only
        by_cases hfne : Slice.len flat != v
        · rw [ite_eq_left hfne, WP.spec_ok]
          have : flat.val.length ≠ dim.val * dim.val := by scalar_tac
          exact ⟨by simp, fun h => absurd h.2.2.2.1 this⟩
        · rw [ite_eq_right hfne]
          have hflen : flat.val.length = dim.val * dim.val := by scalar_tac
          have hi_off_ok : i.val * dim.val ≤ Usize.max := by
            have := row_offset_le_sq hi; omega
          apply WP.spec_bind (Usize.mul_spec hi_off_ok); intro off_i hoff_i
          have h0u : (0#usize : Std.Usize).val = 0 := by decide
          have hloop := flat_identity_row_loop_spec flat dim i off_i 0#usize
            hi hsq hflen hoff_i (by omega)
          refine WP.spec_mono hloop fun r hr => ?_
          rw [hr, h0u]
          constructor
          · intro hall
            exact ⟨hdim, hi, hsq, hflen, fun c hc hflt => hall c hc hflt (Nat.zero_le _)⟩
          · rintro ⟨_, _, _, _, hall⟩ c hc hflt _
            exact hall c hc hflt

private theorem flat_identity_matrix_body_spec
    (flat : Slice Std.I128) (dim i : Std.Usize)
    (hdim : 1 ≤ dim.val) (hsq : dim.val * dim.val ≤ Usize.max)
    (hflen : flat.val.length = dim.val * dim.val) (hlt : i < dim) :
    flat_identity_matrix_ok_loop.body flat dim i ⦃ cf =>
      (cf = done false ∧
        ¬ ∀ (c : ℕ), c < dim.val → ∀ (hflt : i.val * dim.val + c < flat.val.length),
          (flat.val[i.val * dim.val + c]'hflt).val = (if i.val = c then 1 else 0)) ∨
      (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧
        ∀ (c : ℕ), c < dim.val → ∀ (hflt : i.val * dim.val + c < flat.val.length),
          (flat.val[i.val * dim.val + c]'hflt).val = (if i.val = c then 1 else 0)) ⦄ := by
  unfold flat_identity_matrix_ok_loop.body
  rw [ite_eq_left hlt]
  have hi_lt : i.val < dim.val := by scalar_tac
  apply WP.spec_bind (flat_identity_row_spec flat dim i); intro b hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    left
    refine ⟨trivial, fun hrow => ?_⟩
    have := hb.mpr ⟨hdim, hi_lt, hsq, hflen, hrow⟩
    cases this
  | true =>
    simp only [↓reduceIte]
    have hrow := (hb.mp rfl).2.2.2.2
    have hi1_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      have : dim.val ≤ Usize.max := by scalar_tac
      omega
    apply WP.spec_bind (Usize.add_spec hi1_ok); intro i1 hi1
    rw [WP.spec_ok]
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    right
    exact ⟨i1, rfl, by omega, hrow⟩

private theorem flat_identity_matrix_loop_spec
    (flat : Slice Std.I128) (dim i : Std.Usize)
    (hdim : 1 ≤ dim.val) (hsq : dim.val * dim.val ≤ Usize.max)
    (hflen : flat.val.length = dim.val * dim.val) (hi : i.val ≤ dim.val) :
    flat_identity_matrix_ok_loop flat dim i ⦃ r =>
      r = true ↔
        ∀ (a c : ℕ), a < dim.val → c < dim.val →
          ∀ (hflt : a * dim.val + c < flat.val.length), i.val ≤ a →
          (flat.val[a * dim.val + c]'hflt).val = (if a = c then 1 else 0) ⦄ := by
  unfold flat_identity_matrix_ok_loop
  rw [loop]
  by_cases hlt : i < dim
  · have hi_lt : i.val < dim.val := by scalar_tac
    apply WP.spec_bind (flat_identity_matrix_body_spec flat dim i hdim hsq hflen hlt)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨i1, rfl, hi1_val, hrow⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => absurd (fun c hc hflt => hall i.val c hi_lt hc hflt (le_refl _)) hnot⟩
    · have hdec : dim.val - i1.val < dim.val - i.val := by omega
      have ih := flat_identity_matrix_loop_spec flat dim i1 hdim hsq hflen (by omega)
      unfold flat_identity_matrix_ok_loop at ih
      refine WP.spec_mono ih fun r hr => ?_
      rw [hr, hi1_val]
      constructor
      · intro hrest a c ha hc hflt hge
        by_cases hai : a = i.val
        · subst hai; exact hrow c hc hflt
        · exact hrest a c ha hc hflt (by omega)
      · intro hall a c ha hc hflt hge
        exact hall a c ha hc hflt (by omega)
  · have hdone : flat_identity_matrix_ok_loop.body flat dim i = ok (done true) := by
      unfold flat_identity_matrix_ok_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hieq : i.val = dim.val := by scalar_tac
    exact ⟨fun _ a _ ha _ _ hge => by omega, fun _ => rfl⟩
termination_by dim.val - i.val

/-- **Exact bidirectional specification of `flat_identity_matrix_ok`.** -/
theorem s5_flat_identity_matrix_ok_iff (flat : Slice Std.I128) (dim : Std.Usize) :
    ∃ ok_b, flat_identity_matrix_ok flat dim = ok ok_b ∧
      (ok_b = true ↔
        (1 ≤ dim.val ∧
         dim.val * dim.val ≤ Usize.max ∧
         flat.val.length = dim.val * dim.val ∧
         ∀ (i j : ℕ), i < dim.val → j < dim.val →
           ∀ (hflt : i * dim.val + j < flat.val.length),
           (flat.val[i * dim.val + j]'hflt).val = (if i = j then 1 else 0))) :=
  wp_to_exists (by
    unfold flat_identity_matrix_ok
    by_cases hdim0 : dim = 0#usize
    · rw [ite_eq_left hdim0, WP.spec_ok]
      have : dim.val = 0 := by rw [hdim0]; decide
      simp [this]
    · rw [ite_eq_right hdim0]
      have hdim : 1 ≤ dim.val := by scalar_tac
      simp only [lift, bind_ok]
      have hcm := Usize.checked_mul_bv_spec dim dim
      cases hco : Usize.checked_mul dim dim with
      | none =>
        rw [hco] at hcm; rw [WP.spec_ok]
        exact ⟨by simp, fun h => by omega⟩
      | some v =>
        rw [hco] at hcm; rcases hcm with ⟨hsq, hv_eq, _⟩
        dsimp only
        by_cases hfne : Slice.len flat != v
        · rw [ite_eq_left hfne, WP.spec_ok]
          have : flat.val.length ≠ dim.val * dim.val := by scalar_tac
          exact ⟨by simp, fun h => absurd h.2.2.1 this⟩
        · rw [ite_eq_right hfne]
          have hflen : flat.val.length = dim.val * dim.val := by scalar_tac
          have h0u : (0#usize : Std.Usize).val = 0 := by decide
          have hloop := flat_identity_matrix_loop_spec flat dim 0#usize hdim hsq hflen (by omega)
          refine WP.spec_mono hloop fun r hr => ?_
          rw [hr, h0u]
          constructor
          · intro hall
            exact ⟨hdim, hsq, hflen, fun i j hi hj hflt => hall i j hi hj hflt (Nat.zero_le _)⟩
          · rintro ⟨_, _, _, hall⟩ i j hi hj hflt _
            exact hall i j hi hj hflt)

/-- **HEADLINE C4 IDENTITY SOUNDNESS THEOREM:**
Whenever `flat_identity_matrix_ok flat dim = ok true`, `flatToMatrix flat dim` equals
the exact Mathlib identity matrix `(1 : Matrix (Fin dim) (Fin dim) ℤ)`. -/
theorem s5_flat_identity_matrix_sound (flat : Slice Std.I128) (dim : Std.Usize)
    (hok : flat_identity_matrix_ok flat dim = ok true) :
    1 ≤ dim.val ∧ flatToMatrix flat.val dim.val = (1 : Matrix (Fin dim.val) (Fin dim.val) ℤ) := by
  obtain ⟨b, hb, hiff⟩ := s5_flat_identity_matrix_ok_iff flat dim
  rw [hok] at hb
  obtain ⟨hdim, _, hflen, hall⟩ := hiff.mp (ok_inj hb).symm
  refine ⟨hdim, ?_⟩
  ext i j
  unfold flatToMatrix
  have hlt : i.1 * dim.val + j.1 < flat.val.length := by
    have := row_offset_le_sq i.2; omega
  rw [dite_eq_left hlt, hall i.1 j.1 i.2 j.2 hlt, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp [hij, hne]

/-- **C4 Identity Determinant Corollary:** `flat_identity_matrix_ok flat dim = ok true` implies
`(flatToMatrix flat dim).det = 1`. -/
theorem s5_flat_identity_matrix_det_one (flat : Slice Std.I128) (dim : Std.Usize)
    (hok : flat_identity_matrix_ok flat dim = ok true) :
    (flatToMatrix flat.val dim.val).det = 1 := by
  rw [(s5_flat_identity_matrix_sound flat dim hok).2, Matrix.det_one]

end ForShor2.ToomCookFastBridge
