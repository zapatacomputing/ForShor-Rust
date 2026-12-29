import ExactLedgerBridge

namespace NVWitness

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result exact_ledger ForShor2.ExactLedgerBridge

private theorem usize_60_val : (60#usize : Std.Usize).val = 60 := by decide

def mk60 (l : List Std.U8) (h : l.length = 60 := by decide) : Array Std.U8 60#usize :=
  Array.from l (h.trans usize_60_val.symm)

@[simp] theorem mk60_val (l : List Std.U8) (h : l.length = 60) :
    (mk60 l h).val = l :=
  Array.from_val l _

private theorem usize_max_ge_100 : 100 ≤ Usize.max := by scalar_tac

def mkSlice (l : List LedgerItem) (h : l.length ≤ 100 := by decide) : Slice LedgerItem :=
  Slice.from l (le_trans h usize_max_ge_100)

@[simp] theorem mkSlice_val (l : List LedgerItem) (h : l.length ≤ 100) :
    (mkSlice l h).val = l :=
  Slice.from_val l _

def dZero : Array Std.U8 60#usize :=
  mk60 (List.replicate 60 0#u8) (by decide)

def dHalfDeltaMinus1 : Array Std.U8 60#usize :=
  mk60 ([0#u8, 0#u8, 4#u8] ++ List.replicate 57 9#u8) (by decide)

def dHalfDelta : Array Std.U8 60#usize :=
  mk60 ([0#u8, 0#u8, 5#u8] ++ List.replicate 57 0#u8) (by decide)

def dDeltaMinus2 : Array Std.U8 60#usize :=
  mk60 ([0#u8, 0#u8] ++ List.replicate 57 9#u8 ++ [8#u8]) (by decide)

def dDeltaMinus1 : Array Std.U8 60#usize :=
  mk60 ([0#u8, 0#u8] ++ List.replicate 58 9#u8) (by decide)

def dDelta : Array Std.U8 60#usize :=
  mk60 ([0#u8, 1#u8] ++ List.replicate 58 0#u8) (by decide)

def dAllNines : Array Std.U8 60#usize :=
  mk60 (List.replicate 60 9#u8) (by decide)

def dBadCol10 : Array Std.U8 60#usize :=
  mk60 (10#u8 :: List.replicate 59 0#u8) (by decide)

private theorem digitsOk_of_decide {l : List Std.U8} (h : l.all (fun d => decide (d.val ≤ 9)) = true) :
    DigitsOk l := by
  intro d hd
  have := List.all_eq_true.mp h d hd
  exact of_decide_eq_true this

private theorem not_digitsOk_of_decide {l : List Std.U8} (h : l.all (fun d => decide (d.val ≤ 9)) = false) :
    ¬ DigitsOk l := by
  intro hok
  have hall : l.all (fun d => decide (d.val ≤ 9)) = true :=
    List.all_eq_true.mpr (fun d hd => decide_eq_true (hok d hd))
  rw [h] at hall
  cases hall

/-- 1. `HalfDelta` pool, `OperatorNorm`: `5·10^57 - 1` accepted, `5·10^57` refused. -/
theorem witness_halfDelta_operatorNorm :
    (∃ t, weighted_total (mkSlice [⟨dHalfDeltaMinus1, .OperatorNorm⟩] (by decide)) .HalfDelta = ok (some t) ∧
      decVal t.val = 5 * 10 ^ 57 - 1 ∧
      accept t .HalfDelta = ok true) ∧
    accept dHalfDelta .HalfDelta = ok false := by
  have hd1 : DigitsOk dHalfDeltaMinus1.val := by unfold dHalfDeltaMinus1; rw [mk60_val]; exact digitsOk_of_decide (by decide +kernel)
  have hv1 : decVal dHalfDeltaMinus1.val = 5 * 10 ^ 57 - 1 := by unfold dHalfDeltaMinus1; rw [mk60_val]; decide +kernel
  have hv2 : decVal dHalfDelta.val = 5 * 10 ^ 57 := by unfold dHalfDelta; rw [mk60_val]; decide +kernel
  have hsum : ledgerSum [⟨dHalfDeltaMinus1, .OperatorNorm⟩] .HalfDelta = 5 * 10 ^ 57 - 1 := by
    simp [ledgerSum, itemUnits, weighsHalf, hv1]
  have hall : AllDigits [⟨dHalfDeltaMinus1, .OperatorNorm⟩] := by
    intro it hit; simp only [List.mem_singleton] at hit; subst hit; exact hd1
  constructor
  · obtain ⟨r, hr, hiff, hval⟩ := weighted_total_spec (mkSlice [⟨dHalfDeltaMinus1, .OperatorNorm⟩] (by decide)) .HalfDelta
    rw [mkSlice_val] at hiff hval
    have hlt60 : ledgerSum [⟨dHalfDeltaMinus1, .OperatorNorm⟩] .HalfDelta < 10 ^ 60 := by
      rw [hsum]; decide +kernel
    have his : r.isSome = true := hiff.mpr ⟨hall, hlt60⟩
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨ht_dig, ht_val⟩ := hval t rfl
    obtain ⟨b, hb, hb_iff⟩ := accept_spec t .HalfDelta
    have hbt : b = true := hb_iff.mpr ⟨ht_dig, by rw [ht_val, hsum]; unfold poolValue; decide +kernel⟩
    subst hbt
    exact ⟨t, hr, by rw [ht_val, hsum], hb⟩
  · obtain ⟨b, hb, hb_iff⟩ := accept_spec dHalfDelta .HalfDelta
    cases b with
    | false => exact hb
    | true =>
      exfalso
      have hlt := (hb_iff.mp rfl).2
      rw [hv2] at hlt
      simp [poolValue] at hlt

/-- 2. `Delta` pool: `10^58 - 1` accepted, `10^58` refused. -/
theorem witness_delta_pool :
    accept dDeltaMinus1 .Delta = ok true ∧
    accept dDelta .Delta = ok false := by
  have hd1 : DigitsOk dDeltaMinus1.val := by unfold dDeltaMinus1; rw [mk60_val]; exact digitsOk_of_decide (by decide +kernel)
  have hv1 : decVal dDeltaMinus1.val = 10 ^ 58 - 1 := by unfold dDeltaMinus1; rw [mk60_val]; decide +kernel
  have hv2 : decVal dDelta.val = 10 ^ 58 := by unfold dDelta; rw [mk60_val]; decide +kernel
  constructor
  · obtain ⟨b, hb, hb_iff⟩ := accept_spec dDeltaMinus1 .Delta
    have hbt : b = true := hb_iff.mpr ⟨hd1, by rw [hv1]; unfold poolValue; decide +kernel⟩
    rwa [hbt] at hb
  · obtain ⟨b, hb, hb_iff⟩ := accept_spec dDelta .Delta
    cases b with
    | false => exact hb
    | true =>
      exfalso
      have hlt := (hb_iff.mp rfl).2
      rw [hv2] at hlt
      simp [poolValue] at hlt

/-- 3. Half-diamond weighting (`HalfDiamond` under `HalfDelta` vs `Delta`). -/
theorem witness_halfDiamond_weighting :
    (∃ t, weighted_total (mkSlice [⟨dDeltaMinus2, .HalfDiamond⟩] (by decide)) .HalfDelta = ok (some t) ∧
      decVal t.val = 5 * 10 ^ 57 - 1 ∧
      accept t .HalfDelta = ok true) ∧
    (∃ t, weighted_total (mkSlice [⟨dDeltaMinus1, .HalfDiamond⟩] (by decide)) .HalfDelta = ok (some t) ∧
      decVal t.val = 5 * 10 ^ 57 ∧
      accept t .HalfDelta = ok false) ∧
    (∃ t, weighted_total (mkSlice [⟨dDeltaMinus2, .HalfDiamond⟩] (by decide)) .Delta = ok (some t) ∧
      accept t .Delta = ok true) ∧
    (∃ t, weighted_total (mkSlice [⟨dDelta, .HalfDiamond⟩] (by decide)) .Delta = ok (some t) ∧
      accept t .Delta = ok false) := by
  have hd_m2 : DigitsOk dDeltaMinus2.val := by unfold dDeltaMinus2; rw [mk60_val]; exact digitsOk_of_decide (by decide +kernel)
  have hv_m2 : decVal dDeltaMinus2.val = 10 ^ 58 - 2 := by unfold dDeltaMinus2; rw [mk60_val]; decide +kernel
  have hd_m1 : DigitsOk dDeltaMinus1.val := by unfold dDeltaMinus1; rw [mk60_val]; exact digitsOk_of_decide (by decide +kernel)
  have hv_m1 : decVal dDeltaMinus1.val = 10 ^ 58 - 1 := by unfold dDeltaMinus1; rw [mk60_val]; decide +kernel
  have hd_d : DigitsOk dDelta.val := by unfold dDelta; rw [mk60_val]; exact digitsOk_of_decide (by decide +kernel)
  have hv_d : decVal dDelta.val = 10 ^ 58 := by unfold dDelta; rw [mk60_val]; decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : ledgerSum [⟨dDeltaMinus2, .HalfDiamond⟩] .HalfDelta = 5 * 10 ^ 57 - 1 := by
      simp [ledgerSum, itemUnits, weighsHalf, halfUp, hv_m2]
    have hall : AllDigits [⟨dDeltaMinus2, .HalfDiamond⟩] := by
      intro it hit; simp only [List.mem_singleton] at hit; subst hit; exact hd_m2
    obtain ⟨r, hr, hiff, hval⟩ := weighted_total_spec (mkSlice [⟨dDeltaMinus2, .HalfDiamond⟩] (by decide)) .HalfDelta
    rw [mkSlice_val] at hiff hval
    have his : r.isSome = true := hiff.mpr ⟨hall, by rw [hsum]; decide +kernel⟩
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨ht_dig, ht_val⟩ := hval t rfl
    obtain ⟨b, hb, hb_iff⟩ := accept_spec t .HalfDelta
    have hbt : b = true := hb_iff.mpr ⟨ht_dig, by rw [ht_val, hsum]; unfold poolValue; decide +kernel⟩
    subst hbt
    exact ⟨t, hr, by rw [ht_val, hsum], hb⟩
  · have hsum : ledgerSum [⟨dDeltaMinus1, .HalfDiamond⟩] .HalfDelta = 5 * 10 ^ 57 := by
      simp [ledgerSum, itemUnits, weighsHalf, halfUp, hv_m1]
    have hall : AllDigits [⟨dDeltaMinus1, .HalfDiamond⟩] := by
      intro it hit; simp only [List.mem_singleton] at hit; subst hit; exact hd_m1
    obtain ⟨r, hr, hiff, hval⟩ := weighted_total_spec (mkSlice [⟨dDeltaMinus1, .HalfDiamond⟩] (by decide)) .HalfDelta
    rw [mkSlice_val] at hiff hval
    have his : r.isSome = true := hiff.mpr ⟨hall, by rw [hsum]; decide +kernel⟩
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨_, ht_val⟩ := hval t rfl
    obtain ⟨b, hb, hb_iff⟩ := accept_spec t .HalfDelta
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true =>
        exfalso
        have hlt := (hb_iff.mp rfl).2
        rw [ht_val, hsum] at hlt; simp [poolValue] at hlt
    subst hbf
    exact ⟨t, hr, by rw [ht_val, hsum], hb⟩
  · have hsum : ledgerSum [⟨dDeltaMinus2, .HalfDiamond⟩] .Delta = 10 ^ 58 - 2 := by
      simp [ledgerSum, itemUnits, weighsHalf, hv_m2]
    have hall : AllDigits [⟨dDeltaMinus2, .HalfDiamond⟩] := by
      intro it hit; simp only [List.mem_singleton] at hit; subst hit; exact hd_m2
    obtain ⟨r, hr, hiff, hval⟩ := weighted_total_spec (mkSlice [⟨dDeltaMinus2, .HalfDiamond⟩] (by decide)) .Delta
    rw [mkSlice_val] at hiff hval
    have his : r.isSome = true := hiff.mpr ⟨hall, by rw [hsum]; decide +kernel⟩
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨ht_dig, ht_val⟩ := hval t rfl
    obtain ⟨b, hb, hb_iff⟩ := accept_spec t .Delta
    have hbt : b = true := hb_iff.mpr ⟨ht_dig, by rw [ht_val, hsum]; unfold poolValue; decide +kernel⟩
    subst hbt
    exact ⟨t, hr, hb⟩
  · have hsum : ledgerSum [⟨dDelta, .HalfDiamond⟩] .Delta = 10 ^ 58 := by
      simp [ledgerSum, itemUnits, weighsHalf, hv_d]
    have hall : AllDigits [⟨dDelta, .HalfDiamond⟩] := by
      intro it hit; simp only [List.mem_singleton] at hit; subst hit; exact hd_d
    obtain ⟨r, hr, hiff, hval⟩ := weighted_total_spec (mkSlice [⟨dDelta, .HalfDiamond⟩] (by decide)) .Delta
    rw [mkSlice_val] at hiff hval
    have his : r.isSome = true := hiff.mpr ⟨hall, by rw [hsum]; decide +kernel⟩
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨_, ht_val⟩ := hval t rfl
    obtain ⟨b, hb, hb_iff⟩ := accept_spec t .Delta
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true =>
        exfalso
        have hlt := (hb_iff.mp rfl).2
        rw [ht_val, hsum] at hlt; simp [poolValue] at hlt
    subst hbf
    exact ⟨t, hr, hb⟩

/-- 4. Overflow refusal, bad digit refusal, and empty ledger acceptance. -/
theorem witness_overflow_baddigit_and_empty :
    weighted_total (mkSlice [⟨dAllNines, .OperatorNorm⟩, ⟨dAllNines, .OperatorNorm⟩] (by decide)) .Delta = ok none ∧
    ledgerSum [⟨dAllNines, .OperatorNorm⟩, ⟨dAllNines, .OperatorNorm⟩] .Delta = 2 * 10 ^ 60 - 2 ∧
    weighted_total (mkSlice [⟨dBadCol10, .OperatorNorm⟩] (by decide)) .Delta = ok none ∧
    (∃ t, weighted_total (mkSlice [] (by decide)) .HalfDelta = ok (some t) ∧
      decVal t.val = 0 ∧
      accept t .HalfDelta = ok true ∧
      accept t .Delta = ok true) := by
  have hv9 : decVal dAllNines.val = 10 ^ 60 - 1 := by unfold dAllNines; rw [mk60_val]; decide +kernel
  have hsum9 : ledgerSum [⟨dAllNines, .OperatorNorm⟩, ⟨dAllNines, .OperatorNorm⟩] .Delta = 2 * 10 ^ 60 - 2 := by
    simp [ledgerSum, itemUnits, weighsHalf, hv9]
  have hbad10 : ¬ DigitsOk dBadCol10.val := by unfold dBadCol10; rw [mk60_val]; exact not_digitsOk_of_decide (by decide +kernel)
  refine ⟨?_, hsum9, ?_, ?_⟩
  · obtain ⟨r, hr, hiff, _⟩ := weighted_total_spec (mkSlice [⟨dAllNines, .OperatorNorm⟩, ⟨dAllNines, .OperatorNorm⟩] (by decide)) .Delta
    rw [mkSlice_val] at hiff
    cases r with
    | none => exact hr
    | some t =>
      exfalso
      have hlt := (hiff.mp rfl).2
      rw [hsum9] at hlt
      have : ¬ (2 * 10 ^ 60 - 2 < 10 ^ 60) := by decide +kernel
      exact this hlt
  · obtain ⟨r, hr, hiff, _⟩ := weighted_total_spec (mkSlice [⟨dBadCol10, .OperatorNorm⟩] (by decide)) .Delta
    rw [mkSlice_val] at hiff
    cases r with
    | none => exact hr
    | some t =>
      exfalso
      have hall := (hiff.mp rfl).1
      exact hbad10 (hall ⟨dBadCol10, .OperatorNorm⟩ (by simp))
  · have hke := ledger_kernel_eq_spec
    obtain ⟨r, hr, hiff, hval⟩ := hke.1 (mkSlice [] (by decide)) .HalfDelta
    rw [mkSlice_val] at hiff hval
    have hall : AllDigits [] := by intro _ h; cases h
    have hsum0 : ledgerSum [] .HalfDelta = 0 := by simp [ledgerSum]
    have his : r.isSome = true := hiff.mpr ⟨hall, by rw [hsum0]; decide +kernel⟩
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨ht_dig, ht_val⟩ := hval t rfl
    rw [hsum0] at ht_val
    obtain ⟨b1, hb1, hb1_iff⟩ := hke.2.1 t .HalfDelta
    obtain ⟨b2, hb2, hb2_iff⟩ := hke.2.1 t .Delta
    have hb1t : b1 = true := hb1_iff.mpr ⟨ht_dig, by rw [ht_val]; unfold poolValue; decide +kernel⟩
    have hb2t : b2 = true := hb2_iff.mpr ⟨ht_dig, by rw [ht_val]; unfold poolValue; decide +kernel⟩
    subst hb1t; subst hb2t
    exact ⟨t, hr, ht_val, hb1, hb2⟩

end NVWitness
