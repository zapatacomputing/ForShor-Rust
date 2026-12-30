-- Lean S5 specification bridge for `QuotientCensusCore.lean` (`quotient_width`
-- kernel and `Shor.AF.Quotient.Census` link).
import QuotientCensusCore
import Mathlib.Tactic

open Aeneas Aeneas.Std Result ControlFlow quotient_width

namespace ForShor2.QuotientCensusBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u64_max_val : U64.max = 2 ^ 64 - 1 := by scalar_tac

/-- Pure natural-number mirror of `Shor.AF.Quotient.Census.indexWidth`. -/
def indexWidthSpec (m : Nat) : Nat :=
  if m = 0 then 1 else Nat.log2 m + 1

/-- Scratch-free clean workspace peak `2 + indexWidth work` of Steps 3 and 4. -/
def quotientCleanPeakSpec (work : Nat) : Nat :=
  2 + indexWidthSpec work

/-- Persistent registers of the scratch-free quotient-stream layout. -/
def quotientRegistersSpec (n work controlWires : Nat) : Nat :=
  (n + 1) + work + 1 + 1 + controlWires

/-- Total live width of a single-wire `quotient_stream` run with no extra
    Fourier catalyst: `quotientRegistersSpec n work 1 + quotientCleanPeakSpec work`. -/
def quotientLiveWidthSpec (n work : Nat) : Nat :=
  quotientRegistersSpec n work 1 + quotientCleanPeakSpec work

/-- Eliminated scratch register width `n + work + 3`. -/
def scratchWidthSpec (n work : Nat) : Nat :=
  n + work + 3

/-- Split-step compare half widths `(splitLo, splitHi)` of `scratch = n + work + 3`. -/
def splitHiSpec (n work : Nat) : Nat :=
  max (scratchWidthSpec n work / 2) 2

def splitLoSpec (n work : Nat) : Nat :=
  max (scratchWidthSpec n work - splitHiSpec n work) 2

/-- Persistent registers of `split_step_compare` including `split_carry`. -/
def splitRegistersSpec (n work controlWires : Nat) : Nat :=
  (n + 1) + work + scratchWidthSpec n work + 1 + 1 + controlWires

/-- Live width of `split_step_compare` with sequential Step-4 half lifetimes. -/
def splitLiveWidthSpec (n work controlWires halfLoPeak halfHiPeak otherLiveExtra : Nat) : Nat :=
  let step4Peak := max halfLoPeak halfHiPeak
  let liveExtra := max otherLiveExtra (max step4Peak 3)
  splitRegistersSpec n work controlWires + liveExtra

private theorem log2_lt_self (n : ℕ) (h : 0 < n) : Nat.log2 n < n := by
  have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hlt : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
  omega

private theorem index_width_loop_wp (cur acc : Std.U64)
    (hcur : 1 ≤ cur.val) (hub : acc.val + Nat.log2 cur.val ≤ 64) :
    index_width_loop cur acc ⦃ out => out.val = acc.val + Nat.log2 cur.val ⦄ := by
  unfold index_width_loop
  rw [loop]
  dsimp only
  have hu64 := u64_max_val
  by_cases hgt : cur > 1#u64
  · have hcur2 : 2 ≤ cur.val := by scalar_tac
    have hbody : index_width_loop.body cur acc ⦃ cf =>
        ∃ cur1 acc1, cf = cont (cur1, acc1) ∧ cur1.val = cur.val / 2 ∧ acc1.val = acc.val + 1 ⦄ := by
      unfold index_width_loop.body
      rw [ite_eq_left hgt]
      have h2nz : (2#u64 : Std.U64).val ≠ 0 := by decide
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      apply WP.spec_bind (U64.div_spec cur h2nz); intro cur1 hcur1
      apply WP.spec_bind (U64.add_spec (by rw [h1, hu64]; omega)); intro acc1 hacc1
      rw [WP.spec_ok]
      have h2 : (2#u64 : Std.U64).val = 2 := by decide
      exact ⟨cur1, acc1, rfl, by rw [hcur1, h2], by rw [hacc1, h1]⟩
    apply WP.spec_bind hbody; intro cf hcf
    obtain ⟨cur1, acc1, rfl, hcur1, hacc1⟩ := hcf
    have hlog_step : Nat.log2 cur.val = Nat.log2 cur1.val + 1 := by
      rw [hcur1, Nat.log2_def, ite_eq_left hcur2]
    have hdec : cur1.val < cur.val := by omega
    have ih := index_width_loop_wp cur1 acc1 (by omega) (by omega)
    unfold index_width_loop at ih
    refine WP.spec_mono ih ?_
    intro out hout
    omega
  · have hdone : index_width_loop.body cur acc = ok (done acc) := by
      unfold index_width_loop.body; rw [ite_eq_right hgt]
    have hcur1 : cur.val = 1 := by scalar_tac
    have hlog1 : Nat.log2 1 = 0 := by decide
    rw [hdone, bind_ok, WP.spec_ok, hcur1, hlog1, Nat.add_zero]
termination_by cur.val

/-- S5 total specification of `quotient_width::index_width` over the shipped Aeneas extraction. -/
theorem s5_index_width_spec (m : Std.U64) :
    ∃ out : Std.U64,
      quotient_width.index_width m = ok out ∧
      out.val = indexWidthSpec m.val ∧
      1 ≤ out.val ∧ out.val ≤ 64 :=
  wp_to_exists (by
    unfold quotient_width.index_width
    by_cases hm0 : m = 0#u64
    · rw [ite_eq_left hm0, WP.spec_ok]
      have hz : m.val = 0 := by scalar_tac
      unfold indexWidthSpec
      rw [ite_eq_left hz]
      exact ⟨by decide, by decide, by decide⟩
    · rw [ite_eq_right hm0]
      have hpos : 1 ≤ m.val := by scalar_tac
      have hnz : m.val ≠ 0 := by omega
      have hm_lt : m.val < 2 ^ 64 := by scalar_tac
      have hlog_le : Nat.log2 m.val ≤ 63 := by
        by_contra hgt
        have h64 : 64 ≤ Nat.log2 m.val := by omega
        have hpow : 2 ^ 64 ≤ 2 ^ Nat.log2 m.val := Nat.pow_le_pow_right (by decide) h64
        have hself : 2 ^ Nat.log2 m.val ≤ m.val := Nat.log2_self_le hnz
        omega
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      refine WP.spec_mono (index_width_loop_wp m 1#u64 hpos (by rw [h1]; omega)) ?_
      intro out hout
      unfold indexWidthSpec
      rw [ite_eq_right hnz, hout, h1]
      exact ⟨by omega, by omega, by omega⟩)

theorem nv_quotient_index_width_2347 :
    ∃ out, quotient_width.index_width 2347#u64 = ok out ∧ out.val = 12 := by
  obtain ⟨out, hok, hv, _, _⟩ := s5_index_width_spec 2347#u64
  exact ⟨out, hok, by rw [hv]; decide⟩

theorem nv_quotient_clean_peak_2347 : quotientCleanPeakSpec 2347 = 14 := by decide

theorem nv_quotient_live_width_2048 : quotientLiveWidthSpec 2048 2347 = 4413 := by decide

theorem nv_split_half_widths_2048 :
    (splitLoSpec 2048 2347, splitHiSpec 2048 2347) = (2199, 2199) := by decide

theorem nv_split_live_width_2048_grow :
    splitLiveWidthSpec 2048 2347 1 898 898 1709 = 10506 := by decide

theorem nv_split_live_width_2048_af :
    splitLiveWidthSpec 2048 2347 1 0 0 148 = 8945 := by decide

end ForShor2.QuotientCensusBridge
