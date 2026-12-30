-- Lean S5 specification bridge for `DesignDecodeCore.lean` (`design_decode` kernel).
import DesignDecodeCore
import Mathlib.Tactic

open Aeneas Aeneas.Std Result ControlFlow design_decode

namespace ForShor2.DesignDecodeBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

/-- Pure mathematical specification of `is_measured_overlay_form`: forms `0` (`b3`)
    and `4` (`hwp`) are measured overlays. -/
def isMeasuredOverlayFormSpec (form : ℕ) : Bool :=
  decide (form = 0 ∨ form = 4)

/-- S5 total specification of `design_decode::is_measured_overlay_form` over the
    shipped Aeneas extraction. -/
theorem s5_is_measured_overlay_form_spec (form : Std.U32) :
    ∃ b : Bool,
      design_decode.is_measured_overlay_form form = ok b ∧
      b = isMeasuredOverlayFormSpec form.val :=
  wp_to_exists (by
    unfold design_decode.is_measured_overlay_form isMeasuredOverlayFormSpec
    by_cases hf0 : form = 0#u32
    · have hf0' : form.val = 0 := by scalar_tac
      rw [ite_eq_left hf0, WP.spec_ok]
      simp [hf0']
    · have hf0' : form.val ≠ 0 := by scalar_tac
      rw [ite_eq_right hf0, WP.spec_ok]
      by_cases hf4 : form = 4#u32
      · have hf4' : form.val = 4 := by scalar_tac
        have hd : decide (form = 4#u32) = true := decide_eq_true hf4
        rw [hd]
        simp [hf4']
      · have hf4' : form.val ≠ 4 := by scalar_tac
        have hd : decide (form = 4#u32) = false := decide_eq_false hf4
        rw [hd]
        simp [hf0', hf4'])

/-- Concrete witnesses: `is_measured_overlay_form 0#u32 = ok true` (`b3`) and
    `is_measured_overlay_form 4#u32 = ok true` (`hwp`), whereas
    `is_measured_overlay_form 1#u32 = ok false` (`cma`). -/
theorem nv_measured_overlay_forms :
    design_decode.is_measured_overlay_form 0#u32 = ok true ∧
    design_decode.is_measured_overlay_form 4#u32 = ok true ∧
    design_decode.is_measured_overlay_form 1#u32 = ok false := by
  unfold design_decode.is_measured_overlay_form
  exact ⟨rfl, rfl, rfl⟩

/-- S5 guard specification: `well_formed_with_nodes` rejects `len > 1024` with `ok false`. -/
theorem s5_well_formed_with_nodes_rejects_oversize
    (tokens : Array Std.U32 1024#usize) (len : Std.Usize) (nodes : Slice NodeFlags)
    (hlen : 1024 < len.val) :
    design_decode.well_formed_with_nodes tokens len nodes = ok false := by
  unfold design_decode.well_formed_with_nodes
  have hgt : len > 1024#usize := by scalar_tac
  rw [ite_eq_left hgt]

/-- S5 guard specification: `well_formed_slice` rejects `len = 0` with `ok false`. -/
theorem s5_well_formed_slice_rejects_empty
    (tokens : Slice Std.U32) (nodes : Slice NodeFlags) :
    design_decode.well_formed_slice tokens 0#usize nodes = ok false := by
  unfold design_decode.well_formed_slice
  simp

#print axioms s5_is_measured_overlay_form_spec
#print axioms nv_measured_overlay_forms
#print axioms s5_well_formed_with_nodes_rejects_oversize
#print axioms s5_well_formed_slice_rejects_empty

end ForShor2.DesignDecodeBridge
