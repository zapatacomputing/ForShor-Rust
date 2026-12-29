-- Lean specification bridge for `QuotientCensusCore.lean` (`quotient_width`
-- kernel and `Shor.AF.Quotient.Census` link).
import QuotientCensusCore

namespace ForShor2.QuotientCensusBridge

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

theorem nv_quotient_index_width_2347 : indexWidthSpec 2347 = 12 := by decide

theorem nv_quotient_clean_peak_2347 : quotientCleanPeakSpec 2347 = 14 := by decide

theorem nv_quotient_live_width_2048 : quotientLiveWidthSpec 2048 2347 = 4413 := by decide

theorem nv_split_half_widths_2048 :
    (splitLoSpec 2048 2347, splitHiSpec 2048 2347) = (2199, 2199) := by decide

theorem nv_split_live_width_2048_grow :
    splitLiveWidthSpec 2048 2347 1 898 898 1709 = 10506 := by decide

theorem nv_split_live_width_2048_af :
    splitLiveWidthSpec 2048 2347 1 0 0 148 = 8945 := by decide

end ForShor2.QuotientCensusBridge
