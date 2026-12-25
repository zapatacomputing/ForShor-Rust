import ToomCookFastBridge

/-!
# Concrete Non-Vacuity Witnesses for `ToomCookFastCore` & `ToomCookFastBridge` (`ToomCookFastNonVacuity.lean`)

Provides concrete, zero-placeholder ground witnesses instantiating ALL major theorems of
`ToomCookFastBridge` directly over the Charon/Aeneas-extracted shipped Layer-1 Verus S5 kernel
`ToomCookFastCore`:

  1. **`nv_toom2_vandermonde_3x3_det_ne_zero`**: Concrete Toom-2 (`k = 2`, `3 × 3`) Vandermonde
     matrix at `{0, 1, -1}` with integer inverse certificate (`scale_d = 2`), proving
     `good_points_by_inv_ok = ok true`, `M * N = 2 • 1`, `M.det ≠ 0` (over `ℤ` and `ℚ`).
  2. **`nv_toom3_vandermonde_5x5_det_ne_zero`**: Concrete Toom-3 (`k = 3`, `5 × 5`) interpolation
     matrix at `{0, 1, -1, 2, ∞}` with integer inverse certificate (`scale_d = 6`), proving
     `good_points_by_inv_ok = ok true`, `M * N = 6 • 1`, `M.det ≠ 0` (over `ℤ` and `ℚ`).
  3. **`nv_witnessed_exact_width_2048_and_row_summary_dominance`**: Concrete `n = 2048`
     `witnessed_exact_width_ok` witnesses (`D = 2048 ↦ e = 11`, `D = 2049 ↦ e = 12`, boundary
     `D = 0, 1 ↦ e = 0`, wrong-exponent refusals) plus `PeakWitness.RowSummary` dominance
     `A = (5, 3, 2) ≥ B = (4, 2, 1)` at `wx = 32, wz = 32` with exact `dem_b ≤ dem_a`.
  4. **`nv_flat_row_steps_and_c4_identity`**: Concrete `flat_row_add_step_ok` (`+` and `-`),
     `flat_row_shift_r_step_ok` (`shift = 1`), and C4 `3 × 3` `flat_identity_matrix_ok`
     proving `flatToMatrix id3 3 = 1` and `(flatToMatrix id3 3).det = 1`.
  5. **`nv_negative_refusal_witnesses`**: Concrete refusals for `scale_d = 0`, wrong inverse
     matrix, non-divisible right shift, `shift = 127`, `exp_e = 128`, and non-identity matrix.

Compiled with `-DwarningAsError=true`; ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

namespace ForShor2.ToomCookFastNonVacuity

open Aeneas Aeneas.Std Result forshor_kernel_toomcook_fast
open ForShor2.ToomCookFastBridge

-- ============================================================================
-- 0. Ground Witness Helpers (Zero `native_decide`)
-- ============================================================================

private theorem bool_true_of_iff {m : Result Bool} {P : Prop}
    (h : ∃ b, m = ok b ∧ (b = true ↔ P)) (hp : P) : m = ok true := by
  obtain ⟨b, hm, hiff⟩ := h
  rw [hm, hiff.mpr hp]

private theorem bool_false_of_iff {m : Result Bool} {P : Prop}
    (h : ∃ b, m = ok b ∧ (b = true ↔ P)) (hnp : ¬ P) : m = ok false := by
  obtain ⟨b, hm, hiff⟩ := h
  rw [hm]
  cases b with
  | false => rfl
  | true => exact absurd (hiff.mp rfl) hnp

private theorem i128Fits_of_small {x : ℤ} (hlo : -1000000 ≤ x) (hhi : x ≤ 1000000) :
    i128Fits x := by
  unfold i128Fits
  have hmin : I128.min = -(2 ^ 127 : ℤ) := by scalar_tac
  have hmax : I128.max = (2 ^ 127 : ℤ) - 1 := by scalar_tac
  rw [hmin, hmax]
  norm_num at *
  omega

private theorem usize_max_ge_100 : 100 ≤ Usize.max := by scalar_tac

/-- Concrete `k = 2` Toom-2 (`3 × 3`) Vandermonde matrix at `{0, 1, -1}`. -/
def toom2MList : List Std.I128 :=
  [ 1#i128,    0#i128, 0#i128,
    1#i128,    1#i128, 1#i128,
    1#i128, (-1)#i128, 1#i128 ]

/-- Transposed integer inverse `invT = M_invᵀ` for `toom2MList` with `scale_d = 2`. -/
def toom2InvTList : List Std.I128 :=
  [ 2#i128,    0#i128, (-2)#i128,
    0#i128,    1#i128,    1#i128,
    0#i128, (-1)#i128,    1#i128 ]

/-- Corrupted inverse matrix (entry `(0,0)` perturbed `2 → 3`) for negative control. -/
def toom2BadInvTList : List Std.I128 :=
  [ 3#i128,    0#i128, (-2)#i128,
    0#i128,    1#i128,    1#i128,
    0#i128, (-1)#i128,    1#i128 ]

def toom2MSlice : Slice Std.I128 :=
  Slice.from toom2MList (by have := usize_max_ge_100; simp [toom2MList]; omega)

def toom2InvTSlice : Slice Std.I128 :=
  Slice.from toom2InvTList (by have := usize_max_ge_100; simp [toom2InvTList]; omega)

def toom2BadInvTSlice : Slice Std.I128 :=
  Slice.from toom2BadInvTList (by have := usize_max_ge_100; simp [toom2BadInvTList]; omega)

/-- Concrete `k = 3` Toom-3 (`5 × 5`) interpolation matrix at `{0, 1, -1, 2, ∞}`. -/
def toom3MList : List Std.I128 :=
  [ 1#i128,    0#i128, 0#i128,    0#i128,  0#i128,
    1#i128,    1#i128, 1#i128,    1#i128,  1#i128,
    1#i128, (-1)#i128, 1#i128, (-1)#i128,  1#i128,
    1#i128,    2#i128, 4#i128,    8#i128, 16#i128,
    0#i128,    0#i128, 0#i128,    0#i128,  1#i128 ]

/-- Transposed integer inverse `invT = M_invᵀ` for `toom3MList` with `scale_d = 6`. -/
def toom3InvTList : List Std.I128 :=
  [ 6#i128, (-3)#i128, (-6)#i128,    3#i128, 0#i128,
    0#i128,    6#i128,    3#i128, (-3)#i128, 0#i128,
    0#i128, (-2)#i128,    3#i128, (-1)#i128, 0#i128,
    0#i128, (-1)#i128,    0#i128,    1#i128, 0#i128,
    0#i128,   12#i128, (-6)#i128, (-12)#i128, 6#i128 ]

def toom3MSlice : Slice Std.I128 :=
  Slice.from toom3MList (by have := usize_max_ge_100; simp [toom3MList]; omega)

def toom3InvTSlice : Slice Std.I128 :=
  Slice.from toom3InvTList (by have := usize_max_ge_100; simp [toom3InvTList]; omega)

/-- Concrete `3 × 3` flat row-major identity matrix. -/
def id3List : List Std.I128 :=
  [ 1#i128, 0#i128, 0#i128,
    0#i128, 1#i128, 0#i128,
    0#i128, 0#i128, 1#i128 ]

def id3Slice : Slice Std.I128 :=
  Slice.from id3List (by have := usize_max_ge_100; simp [id3List]; omega)

/-- Pure-kernel decidable checker verifying `flatDotNoOverflow` and `flatDotPrefix` for small entries. -/
private def checkSmallDot (a b : List ℤ) (offA offB : ℕ) : ℕ → Bool × ℤ
  | 0 => (true, 0)
  | k + 1 =>
      let (okPrev, sumPrev) := checkSmallDot a b offA offB k
      let av := a.getD (offA + k) 0
      let bv := b.getD (offB + k) 0
      let prod := av * bv
      let next := sumPrev + prod
      let fits := (-1000000 ≤ prod) && (prod ≤ 1000000) && (-1000000 ≤ next) && (next ≤ 1000000)
      (okPrev && fits, next)

private theorem checkSmallDot_sound (a b : List Std.I128) (offA offB : ℕ) :
    ∀ k,
      let r := checkSmallDot (a.map (·.val)) (b.map (·.val)) offA offB k
      r.2 = flatDotPrefix a b offA offB k ∧
      (r.1 = true → flatDotNoOverflow a b offA offB k)
  | 0 => ⟨rfl, fun _ => trivial⟩
  | k + 1 => by
      have ih := checkSmallDot_sound a b offA offB k
      dsimp only [checkSmallDot, flatDotPrefix, flatDotNoOverflow]
      have ha : (a.map (·.val)).getD (offA + k) 0 =
          if h : offA + k < a.length then (a[offA + k]'h).val else 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        by_cases h : offA + k < a.length
        · simp [h]
        · simp [h]
      have hb : (b.map (·.val)).getD (offB + k) 0 =
          if h : offB + k < b.length then (b[offB + k]'h).val else 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        by_cases h : offB + k < b.length
        · simp [h]
        · simp [h]
      rw [ha, hb, ih.1]
      refine ⟨rfl, fun hok => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hprev, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := hok
      exact ⟨ih.2 hprev, i128Fits_of_small h1 h2, i128Fits_of_small h3 h4⟩

private def checkSmallMatInv (a b : List ℤ) (dim : ℕ) (d : ℤ) : Bool :=
  (List.range dim).all fun i =>
    (List.range dim).all fun j =>
      let r := checkSmallDot a b (i * dim) (j * dim) dim
      r.1 && (r.2 == if i == j then d else 0)

private theorem checkSmallMatInv_sound (a b : List Std.I128) (dim : ℕ) (d : ℤ)
    (hok : checkSmallMatInv (a.map (·.val)) (b.map (·.val)) dim d = true) :
    ∀ i j, i < dim → j < dim →
      flatDotNoOverflow a b (i * dim) (j * dim) dim ∧
      flatDotPrefix a b (i * dim) (j * dim) dim = if i = j then d else 0 := by
  unfold checkSmallMatInv at hok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hok
  intro i j hi hj
  obtain ⟨h1, h2⟩ := hok i hi j hj
  have hs := checkSmallDot_sound a b (i * dim) (j * dim) dim
  refine ⟨hs.2 h1, ?_⟩
  rw [← hs.1, h2]

-- ============================================================================
-- 1. Concrete Toom-2 (`3 × 3`) Vandermonde Certificate Witness
-- ============================================================================

/-- **Witness 1 (`k = 2`, `3 × 3` Toom-2 Vandermonde):**
Extracted Rust `good_points_by_inv_ok` accepts `(toom2M, toom2InvT, dim = 3, d = 2)`,
certifying `M * N = 2 • 1` and `M.det ≠ 0` over both `ℤ` and `ℚ`. -/
theorem nv_toom2_vandermonde_3x3_det_ne_zero :
    good_points_by_inv_ok toom2MSlice toom2InvTSlice 3#usize 2#i128 = ok true ∧
    flatToMatrix toom2MSlice.val 3 * flatInvTToMatrix toom2InvTSlice.val 3 =
      (2 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
    (flatToMatrix toom2MSlice.val 3).det ≠ 0 ∧
    ((flatToMatrix toom2MSlice.val 3).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  have hchk : checkSmallMatInv (toom2MList.map (·.val)) (toom2InvTList.map (·.val)) 3 2 = true := by
    decide
  have hok : good_points_by_inv_ok toom2MSlice toom2InvTSlice 3#usize 2#i128 = ok true := by
    refine bool_true_of_iff
      (s5_good_points_by_inv_ok_iff toom2MSlice toom2InvTSlice 3#usize 2#i128) ?_
    have hdim : (3#usize : Std.Usize).val = 3 := by decide
    have hd : (2#i128 : Std.I128).val = 2 := by decide
    have hmax := usize_max_ge_100
    refine ⟨by omega, by omega, by rw [hdim]; omega, ?_, ?_, ?_⟩
    · simp [toom2MSlice, toom2MList, hdim]
    · simp [toom2InvTSlice, toom2InvTList, hdim]
    · intro i j hi hj
      rw [hdim, hd] at *
      simp only [toom2MSlice, toom2InvTSlice, Slice.from_val]
      exact checkSmallMatInv_sound toom2MList toom2InvTList 3 2 hchk i j hi hj
  have hmul := (s5_good_points_by_inv_mul_eq_smul_one toom2MSlice toom2InvTSlice 3#usize 2#i128 hok).2.2
  have hdetZ := s5_good_points_by_inv_implies_det_ne_zero toom2MSlice toom2InvTSlice 3#usize 2#i128 hok
  have hdetQ := s5_good_points_by_inv_implies_det_rat_ne_zero toom2MSlice toom2InvTSlice 3#usize 2#i128 hok
  exact ⟨hok, hmul, hdetZ, hdetQ⟩

-- ============================================================================
-- 2. Concrete Toom-3 (`5 × 5`) Vandermonde Certificate Witness
-- ============================================================================

/-- **Witness 2 (`k = 3`, `5 × 5` Toom-3 `{0, 1, -1, 2, ∞}`):**
Extracted Rust `good_points_by_inv_ok` accepts `(toom3M, toom3InvT, dim = 5, d = 6)`,
certifying `M * N = 6 • 1` and `M.det ≠ 0` over both `ℤ` and `ℚ`. -/
theorem nv_toom3_vandermonde_5x5_det_ne_zero :
    good_points_by_inv_ok toom3MSlice toom3InvTSlice 5#usize 6#i128 = ok true ∧
    flatToMatrix toom3MSlice.val 5 * flatInvTToMatrix toom3InvTSlice.val 5 =
      (6 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) ∧
    (flatToMatrix toom3MSlice.val 5).det ≠ 0 ∧
    ((flatToMatrix toom3MSlice.val 5).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  have hchk : checkSmallMatInv (toom3MList.map (·.val)) (toom3InvTList.map (·.val)) 5 6 = true := by
    decide
  have hok : good_points_by_inv_ok toom3MSlice toom3InvTSlice 5#usize 6#i128 = ok true := by
    refine bool_true_of_iff
      (s5_good_points_by_inv_ok_iff toom3MSlice toom3InvTSlice 5#usize 6#i128) ?_
    have hdim : (5#usize : Std.Usize).val = 5 := by decide
    have hd : (6#i128 : Std.I128).val = 6 := by decide
    have hmax := usize_max_ge_100
    refine ⟨by omega, by omega, by rw [hdim]; omega, ?_, ?_, ?_⟩
    · simp [toom3MSlice, toom3MList, hdim]
    · simp [toom3InvTSlice, toom3InvTList, hdim]
    · intro i j hi hj
      rw [hdim, hd] at *
      simp only [toom3MSlice, toom3InvTSlice, Slice.from_val]
      exact checkSmallMatInv_sound toom3MList toom3InvTList 5 6 hchk i j hi hj
  have hmul := (s5_good_points_by_inv_mul_eq_smul_one toom3MSlice toom3InvTSlice 5#usize 6#i128 hok).2.2
  have hdetZ := s5_good_points_by_inv_implies_det_ne_zero toom3MSlice toom3InvTSlice 5#usize 6#i128 hok
  have hdetQ := s5_good_points_by_inv_implies_det_rat_ne_zero toom3MSlice toom3InvTSlice 5#usize 6#i128 hok
  exact ⟨hok, hmul, hdetZ, hdetQ⟩

-- ============================================================================
-- 3. Concrete `n = 2048` O(1) Width & `RowSummary` Dominance Witnesses
-- ============================================================================

/-- **Witness 3 (`n = 2048` O(1) Witnessed Width & `RowSummary` Dominance):**
Certifies `witnessed_exact_width_ok` on `2048 ↦ 11`, `2049 ↦ 12`, `0 ↦ 0`, `1 ↦ 0`,
refusal of off-by-one exponents (`10` and `12` for `2048`), AND `RowSummary` dominance
`A = (5, 3, 2) ≥ B = (4, 2, 1)` at `(wx = 32, wz = 32)` with exact `dem_b ≤ dem_a`. -/
theorem nv_witnessed_exact_width_2048_and_row_summary_dominance :
    witnessed_exact_width_ok 2048#u128 11#u32 = ok true ∧
    Nat.clog 2 2048 = 11 ∧
    witnessed_exact_width_ok 2049#u128 12#u32 = ok true ∧
    witnessed_exact_width_ok 2048#u128 10#u32 = ok false ∧
    witnessed_exact_width_ok 2048#u128 12#u32 = ok false ∧
    witnessed_exact_width_ok 0#u128 0#u32 = ok true ∧
    witnessed_exact_width_ok 1#u128 0#u32 = ok true ∧
    row_summary_dominates_ok 5#u64 3#u64 2#u64 4#u64 2#u64 1#u64 = ok true ∧
    (∃ dem_a dem_b,
      row_summary_demand_checked 5#u64 3#u64 2#u64 32#u64 32#u64 = ok (true, dem_a) ∧
      row_summary_demand_checked 4#u64 2#u64 1#u64 32#u64 32#u64 = ok (true, dem_b) ∧
      dem_a.val = 25769803770 ∧
      dem_b.val = 19327352828 ∧
      dem_b.val ≤ dem_a.val ∧
      witnessed_exact_width_ok dem_a 35#u32 = ok true) := by
  have hw2048 : witnessed_exact_width_ok 2048#u128 11#u32 = ok true :=
    (s5_witnessed_exact_width_ok_true_iff 2048#u128 11#u32).mpr (by decide)
  have hclog2048 : Nat.clog 2 2048 = 11 :=
    ((s5_witnessed_exact_width_iff_clog 2048#u128 11#u32).mp hw2048).2.symm
  have hw2049 : witnessed_exact_width_ok 2049#u128 12#u32 = ok true :=
    (s5_witnessed_exact_width_ok_true_iff 2049#u128 12#u32).mpr (by decide)
  have hw2048_10 : witnessed_exact_width_ok 2048#u128 10#u32 = ok false :=
    bool_false_of_iff (s5_witnessed_exact_width_iff 2048#u128 10#u32) (by
      unfold witnessedExactWidthSpec; decide)
  have hw2048_12 : witnessed_exact_width_ok 2048#u128 12#u32 = ok false :=
    bool_false_of_iff (s5_witnessed_exact_width_iff 2048#u128 12#u32) (by
      unfold witnessedExactWidthSpec; decide)
  have hw0 : witnessed_exact_width_ok 0#u128 0#u32 = ok true :=
    (s5_witnessed_exact_width_ok_true_iff 0#u128 0#u32).mpr (by decide)
  have hw1 : witnessed_exact_width_ok 1#u128 0#u32 = ok true :=
    (s5_witnessed_exact_width_ok_true_iff 1#u128 0#u32).mpr (by decide)
  have hdom : row_summary_dominates_ok 5#u64 3#u64 2#u64 4#u64 2#u64 1#u64 = ok true :=
    bool_true_of_iff
      (s5_row_summary_dominates_ok_iff 5#u64 3#u64 2#u64 4#u64 2#u64 1#u64) (by
        unfold rowSummaryDominatesSpec; decide)
  obtain ⟨⟨oka, dem_a⟩, hra, hfa, hva, _⟩ :=
    s5_row_summary_demand_checked_spec 5#u64 3#u64 2#u64 32#u64 32#u64
  dsimp only at hfa hva
  have hoka : oka = true := hfa.mpr (by
    unfold rowSummaryDemandFits rowSummaryLoTerm rowSummaryHiTerm
    have hmax : U128.max = 2 ^ 128 - 1 := by scalar_tac
    rw [hmax]; decide)
  subst hoka
  have hda_val : dem_a.val = 25769803770 := by
    rw [hva rfl]; unfold rowSummaryDemandSpec rowSummaryLoTerm rowSummaryHiTerm; decide
  obtain ⟨dem_b, hrb, hle⟩ :=
    s5_row_summary_dominates_demand_le 5#u64 3#u64 2#u64 4#u64 2#u64 1#u64 32#u64 32#u64 dem_a hdom hra
  obtain ⟨rb, hrb', _, hvb', _⟩ :=
    s5_row_summary_demand_checked_spec 4#u64 2#u64 1#u64 32#u64 32#u64
  rw [hrb] at hrb'
  have hrb_eq : rb = (true, dem_b) := (Result.ok_injective hrb').symm
  subst hrb_eq
  have hdb_val : dem_b.val = 19327352828 := by
    rw [hvb' rfl]; unfold rowSummaryDemandSpec rowSummaryLoTerm rowSummaryHiTerm; decide
  have hw_dem_a : witnessed_exact_width_ok dem_a 35#u32 = ok true := by
    refine (s5_witnessed_exact_width_ok_true_iff dem_a 35#u32).mpr ?_
    rw [hda_val]; decide
  exact ⟨hw2048, hclog2048, hw2049, hw2048_10, hw2048_12, hw0, hw1, hdom,
         ⟨dem_a, dem_b, hra, hrb, hda_val, hdb_val, hle, hw_dem_a⟩⟩

-- ============================================================================
-- 4. Concrete Flat-Row Steps & C4 Return-to-Identity Witness
-- ============================================================================

def rowA : Slice Std.I128 :=
  Slice.from [4#i128, (-6)#i128, 2#i128] (by have := usize_max_ge_100; simp; omega)

def rowB : Slice Std.I128 :=
  Slice.from [1#i128, 3#i128, (-2)#i128] (by have := usize_max_ge_100; simp; omega)

def rowAdd : Slice Std.I128 :=
  Slice.from [5#i128, (-3)#i128, 0#i128] (by have := usize_max_ge_100; simp; omega)

def rowSub : Slice Std.I128 :=
  Slice.from [3#i128, (-9)#i128, 4#i128] (by have := usize_max_ge_100; simp; omega)

def rowHalf : Slice Std.I128 :=
  Slice.from [2#i128, (-3)#i128, 1#i128] (by have := usize_max_ge_100; simp; omega)

/-- **Witness 4 (Flat-Row Add/Sub/ShiftR Steps & C4 Identity Soundness):**
Verifies exact checked flat-row addition, subtraction, exact right-shift divisibility,
and C4 `3 × 3` identity soundness (`flatToMatrix id3 3 = 1` and `.det = 1`). -/
theorem nv_flat_row_steps_and_c4_identity :
    flat_row_add_step_ok rowA rowB rowAdd false = ok true ∧
    flat_row_add_step_ok rowA rowB rowSub true = ok true ∧
    flat_row_shift_r_step_ok rowA rowHalf 1#u32 = ok true ∧
    flat_identity_matrix_ok id3Slice 3#usize = ok true ∧
    flatToMatrix id3Slice.val 3 = (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
    (flatToMatrix id3Slice.val 3).det = 1 := by
  have hadd : flat_row_add_step_ok rowA rowB rowAdd false = ok true := by
    refine bool_true_of_iff (s5_flat_row_add_step_ok_iff rowA rowB rowAdd false) ?_
    refine ⟨by simp [rowA], by simp [rowA, rowB], by simp [rowA, rowAdd], fun j hjb hjs hja => ?_⟩
    simp only [rowA, rowB, rowAdd, Slice.from_val, List.length_cons, List.length_nil] at hjb hjs hja ⊢
    interval_cases j <;> (dsimp; decide)
  have hsub : flat_row_add_step_ok rowA rowB rowSub true = ok true := by
    refine bool_true_of_iff (s5_flat_row_add_step_ok_iff rowA rowB rowSub true) ?_
    refine ⟨by simp [rowA], by simp [rowA, rowB], by simp [rowA, rowSub], fun j hjb hjs hja => ?_⟩
    simp only [rowA, rowB, rowSub, Slice.from_val, List.length_cons, List.length_nil] at hjb hjs hja ⊢
    interval_cases j <;> (dsimp; decide)
  have hshr : flat_row_shift_r_step_ok rowA rowHalf 1#u32 = ok true := by
    refine bool_true_of_iff (s5_flat_row_shift_r_step_ok_iff rowA rowHalf 1#u32) ?_
    refine ⟨by decide, by simp [rowA], by simp [rowA, rowHalf], fun j hjb hja => ?_⟩
    simp only [rowA, rowHalf, Slice.from_val, List.length_cons, List.length_nil] at hjb hja ⊢
    interval_cases j <;> (dsimp; decide)
  have hid : flat_identity_matrix_ok id3Slice 3#usize = ok true := by
    refine bool_true_of_iff (s5_flat_identity_matrix_ok_iff id3Slice 3#usize) ?_
    have hdim : (3#usize : Std.Usize).val = 3 := by decide
    have hmax := usize_max_ge_100
    refine ⟨by omega, by rw [hdim]; omega, by simp [id3Slice, id3List, hdim], fun i j hi hj hflt => ?_⟩
    rw [hdim] at hi hj
    simp only [id3Slice, id3List, Slice.from_val, hdim] at hflt ⊢
    interval_cases i <;> interval_cases j <;> (dsimp; decide)
  have hmat := (s5_flat_identity_matrix_sound id3Slice 3#usize hid).2
  have hdet := s5_flat_identity_matrix_det_one id3Slice 3#usize hid
  exact ⟨hadd, hsub, hshr, hid, hmat, hdet⟩

-- ============================================================================
-- 5. Negative Controls (Zero Scale, Wrong Inverse, Non-Divisible Shift, OOB)
-- ============================================================================

def rowOdd : Slice Std.I128 :=
  Slice.from [3#i128, 2#i128] (by have := usize_max_ge_100; simp; omega)

def rowOddHalf : Slice Std.I128 :=
  Slice.from [1#i128, 1#i128] (by have := usize_max_ge_100; simp; omega)

/-- **Witness 5 (Negative Controls / Anti-Spoofing Refusals):**
Confirms sound refusal of:
  - `scale_d = 0` inverse certificate,
  - perturbed/wrong inverse matrix (`toom2BadInvTSlice`),
  - non-divisible right-shift (`[3, 2] >> 1 ≠ [1, 1]`),
  - out-of-range shift (`shift = 127`) and exponent (`exp_e = 128`),
  - non-identity matrix (`toom2MSlice`). -/
theorem nv_negative_refusal_witnesses :
    good_points_by_inv_ok toom2MSlice toom2InvTSlice 3#usize 0#i128 = ok false ∧
    good_points_by_inv_ok toom2MSlice toom2BadInvTSlice 3#usize 2#i128 = ok false ∧
    flat_row_shift_r_step_ok rowOdd rowOddHalf 1#u32 = ok false ∧
    flat_row_shift_r_step_ok rowA rowHalf 127#u32 = ok false ∧
    witnessed_exact_width_ok 1#u128 128#u32 = ok false ∧
    flat_identity_matrix_ok toom2MSlice 3#usize = ok false := by
  have hzero : good_points_by_inv_ok toom2MSlice toom2InvTSlice 3#usize 0#i128 = ok false :=
    s5_good_points_by_inv_zero_scale_refused toom2MSlice toom2InvTSlice 3#usize
  have hbadinv : good_points_by_inv_ok toom2MSlice toom2BadInvTSlice 3#usize 2#i128 = ok false := by
    refine bool_false_of_iff
      (s5_good_points_by_inv_ok_iff toom2MSlice toom2BadInvTSlice 3#usize 2#i128) ?_
    intro h
    have h00 := (h.2.2.2.2.2 0 0 (by decide) (by decide)).2
    have hdim : (3#usize : Std.Usize).val = 3 := by decide
    have hd : (2#i128 : Std.I128).val = 2 := by decide
    rw [hdim, hd] at h00
    simp only [toom2MSlice, toom2BadInvTSlice, Slice.from_val, toom2MList, toom2BadInvTList] at h00
    have hne : flatDotPrefix toom2MList toom2BadInvTList 0 0 3 ≠ 2 := by
      unfold toom2MList toom2BadInvTList flatDotPrefix; decide
    exact hne (by simpa [toom2MList, toom2BadInvTList] using h00)
  have hodd : flat_row_shift_r_step_ok rowOdd rowOddHalf 1#u32 = ok false := by
    refine bool_false_of_iff (s5_flat_row_shift_r_step_ok_iff rowOdd rowOddHalf 1#u32) ?_
    intro h
    have h0 := h.2.2.2 0 (by simp [rowOdd]) (by simp [rowOddHalf])
    simp only [rowOdd, rowOddHalf, Slice.from_val] at h0
    revert h0; decide
  have hsh127 : flat_row_shift_r_step_ok rowA rowHalf 127#u32 = ok false := by
    refine bool_false_of_iff (s5_flat_row_shift_r_step_ok_iff rowA rowHalf 127#u32) ?_
    intro h
    have : (127#u32 : Std.U32).val = 127 := by decide
    have := h.1; omega
  have hexp128 : witnessed_exact_width_ok 1#u128 128#u32 = ok false := by
    refine bool_false_of_iff (s5_witnessed_exact_width_iff 1#u128 128#u32) ?_
    unfold witnessedExactWidthSpec; decide
  have hnonid : flat_identity_matrix_ok toom2MSlice 3#usize = ok false := by
    refine bool_false_of_iff (s5_flat_identity_matrix_ok_iff toom2MSlice 3#usize) ?_
    intro h
    have h10 := h.2.2.2 1 0 (by decide) (by decide) (by simp [toom2MSlice, toom2MList])
    have hdim : (3#usize : Std.Usize).val = 3 := by decide
    simp only [toom2MSlice, toom2MList, Slice.from_val, hdim] at h10
    dsimp at h10
    revert h10; decide
  exact ⟨hzero, hbadinv, hodd, hsh127, hexp128, hnonid⟩

end ForShor2.ToomCookFastNonVacuity
