import ColumnCheckCore
import ProductKernelBridge
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `column_check` (`ColumnCheckBridge.lean`)

Proves FULL totality + exact Toom-Cook column-replay mathematical specifications directly over
EVERY `pub fn` (`1 / 1`: `certify`) and ALL transitive helpers (`Cell.number`, `Cell.right`,
`expected`, `instruction`, `restored`, `column`, `fresh`, `unique`) of the Charon/Aeneas-extracted
shipped Layer-1 Verus kernel `ColumnCheckCore.lean` (`ForShor-Rust@3e03270`:
`crates/kernel/column_check/src/lib.rs`,
SHA-256 `df342910ffcee77ca83c60b0585c358f4e4517ec7cfbf2b6dead98e8fbbabd5e`):

  - Links the transitive `product_kernel.*` calls directly to `ProductKernelBridge`
  - Proves `Cell.number`, `Cell.right`, `expected`, `instruction`, `restored`, `column`,
    `fresh`, `unique` (`↔`), and `certify` (totality + full soundness `certify = ok true → colAdmissible`)
  - Certifies that every accepted Toom-Cook schedule produces a valid integer state tr
    across all `k` columns (`2 ≤ k ≤ 64`) starting and ending at the `k × k` identity basis
    while visiting all `2k - 1` (binary) or `3k - 2` (triple) pairwise-distinct projective
    Vandermonde checkpoints!

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result ControlFlow column_check_core
open ForShor2.ProductKernelBridge (u32At wellFormedOp scaledInt)

namespace ForShor2.ColumnCheckBridge

-- ============================================================================
-- 0. Internal WP Helpers & Cross-Crate Definitional Equality with `product_kernel`
-- ============================================================================

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem cc_valid_op_eq :
    column_check_core.product_kernel.valid_op = _root_.product_kernel.valid_op := rfl

private theorem cc_checkpoints_eq :
    column_check_core.product_kernel.checkpoints = _root_.product_kernel.checkpoints := rfl

private theorem cc_multiply_eq :
    column_check_core.product_kernel.multiply = _root_.product_kernel.multiply := rfl

private theorem cc_add_scaled_eq :
    column_check_core.product_kernel.add_scaled = _root_.product_kernel.add_scaled := rfl

private theorem cc_exact_right_wp (value : Std.I64) (shift : Std.U32) :
    column_check_core.product_kernel.exact_right value shift ⦃ o =>
      ∀ r, o = some r → scaledInt r.val shift.val = value.val ⦄ := by
  have haux : ∀ n (v : Std.I64) (s : Std.U32), s.val = n →
      column_check_core.product_kernel.exact_right v s = _root_.product_kernel.exact_right v s := by
    intro n
    induction n with
    | zero =>
      intro v s hs
      rw [column_check_core.product_kernel.exact_right, _root_.product_kernel.exact_right]
      have h0 : s = 0#u32 := UScalar.eq_of_val_eq (by simpa using hs)
      rw [ite_eq_left h0, ite_eq_left h0]
    | succ k ih =>
      intro v s hs
      rw [column_check_core.product_kernel.exact_right, _root_.product_kernel.exact_right]
      have hne0 : s ≠ 0#u32 := by
        intro h; have : s.val = 0 := by rw [h]; decide
        omega
      rw [ite_eq_right hne0, ite_eq_right hne0]
      by_cases hgt : s > 63#u32
      · rw [ite_eq_left hgt, ite_eq_left hgt]
      · rw [ite_eq_right hgt, ite_eq_right hgt]
        have h2ne0 : (2#i64 : Std.I64).val ≠ 0 := by decide
        obtain ⟨rem, hrem_eq, _⟩ := wp_to_exists (I64.rem_spec v h2ne0)
        rw [hrem_eq, bind_ok, bind_ok]
        by_cases hr : rem != 0#i64
        · rw [ite_eq_left hr, ite_eq_left hr]
        · rw [ite_eq_right hr, ite_eq_right hr]
          have hno_ovf : ¬ (v.val = I64.min ∧ (2#i64 : Std.I64).val = -1) := by
            have : (2#i64 : Std.I64).val = 2 := by decide
            omega
          obtain ⟨half, hhalf_eq, _⟩ := wp_to_exists (I64.div_spec h2ne0 hno_ovf)
          rw [hhalf_eq, bind_ok, bind_ok]
          have h1 : (1#u32 : Std.U32).val = 1 := by decide
          obtain ⟨sh1, hsh1_eq, hsh1_val⟩ := wp_to_exists (U32.sub_spec (show (1#u32 : Std.U32).val ≤ s.val by omega))
          rw [hsh1_eq, bind_ok, bind_ok]
          exact ih half sh1 (by omega)
  rw [haux shift.val value shift rfl]
  obtain ⟨o, ho, _, hval⟩ := ForShor2.ProductKernelBridge.s5_exact_right_spec value shift
  rw [ho, WP.spec_ok]
  exact hval

-- ============================================================================
-- 1. Mathematical Specifications for `column_check`
-- ============================================================================

/-- Exact mathematical integer value of a deferred-shift `Cell`: `base * 2^shift`. -/
def cellVal (c : Cell) : ℤ :=
  scaledInt c.base.val c.shift.val

/-- Exact Vandermonde / projective checkpoint entry for point `(is_recip, val)` at column `j` of `k`. -/
def entryVal (p : Bool × Std.I64) (k j : ℕ) : ℤ :=
  p.2.val ^ (if p.1 then k - 1 - j else j)

/-- Standard basis column vector `e_j` of dimension `k` (`1` at row `j`, `0` elsewhere). -/
def colBasis (k j : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin k => if i.1 = j then (1 : ℤ) else 0)

/-- Abstract mathematical state of a single column replay. -/
structure ColState where
  cells : List ℤ
  seen : ℕ

/-- Projective point coincidence predicate matching Verus `column_check::same`. -/
def samePt (a b : Bool × Std.I64) : Prop :=
  a.2.val = b.2.val ∧ (a.1 = b.1 ∨ a.2.val = 1 ∨ a.2.val = -1)

/-- Pairwise projective point distinctness on prefix `0..n` matching Verus `column_check::distinct`. -/
def distinctPts (pts : List (Bool × Std.I64)) (n : ℕ) : Prop :=
  ∀ i j, i < n → j < n → ∀ (hil : i < pts.length) (hjl : j < pts.length),
    i < j → ¬ samePt (pts[i]'hil) (pts[j]'hjl)

/-- Extract the abstract `k`-entry `ColState` from a 64-cell register array. -/
def regsState (regs : Array Cell 64#usize) (k : ℕ) (hk : k ≤ 64) (seen : ℕ) : ColState :=
  have hlen : regs.val.length = 64 := by
    have h64 : (64#usize : Std.Usize).val = 64 := by decide
    have := regs.property
    omega
  { cells := List.ofFn (fun i : Fin k => cellVal (regs.val[i.1]'(by omega)))
    seen := seen }

/-- Exact single-instruction transition relation matching Verus `column_check::follows`. -/
def colFollows (a b : ColState) (op : List Std.U32) (pts : List (Bool × Std.I64)) (k j : ℕ) : Prop :=
  let d := u32At op 1
  wellFormedOp op k ∧
  a.cells.length = k ∧ b.cells.length = k ∧
  if u32At op 0 = 4 then
    a.seen < pts.length ∧ b.seen = a.seen + 1 ∧ a.cells = b.cells ∧
    ∀ (hd : d < a.cells.length) (hs : a.seen < pts.length),
      a.cells[d]'hd = entryVal (pts[a.seen]'hs) k j
  else
    a.seen = b.seen ∧
    (∀ h (ha : h < a.cells.length) (hb : h < b.cells.length), h ≠ d → b.cells[h]'hb = a.cells[h]'ha) ∧
    ∀ (hd_a : d < a.cells.length) (hd_b : d < b.cells.length),
      if u32At op 0 = 0 then
        b.cells[d]'hd_b = scaledInt (a.cells[d]'hd_a) (u32At op 2)
      else if u32At op 0 = 1 then
        scaledInt (b.cells[d]'hd_b) (u32At op 2) = a.cells[d]'hd_a
      else if u32At op 0 = 2 then
        b.cells[d]'hd_b = -(a.cells[d]'hd_a)
      else
        ∀ (hs_a : u32At op 2 < a.cells.length),
          let src := a.cells[u32At op 2]'hs_a
          b.cells[d]'hd_b =
            a.cells[d]'hd_a + scaledInt (if u32At op 3 = 1 then -src else src) (u32At op 4)

/-- Complete tr validity for column `j` matching Verus `column_check::history`. -/
def colHistory (ops : List (alloc.vec.Vec Std.U32)) (pts : List (Bool × Std.I64))
    (k j : ℕ) (tr : List ColState) : Prop :=
  tr.length = ops.length + 1 ∧
  (∃ h0 : 0 < tr.length, (tr[0]'h0).cells = colBasis k j ∧ (tr[0]'h0).seen = 0) ∧
  (∃ hl : ops.length < tr.length,
    (tr[ops.length]'hl).cells = colBasis k j ∧ (tr[ops.length]'hl).seen = pts.length) ∧
  ∀ i (hi : i < ops.length) (h1 : i < tr.length) (h2 : i + 1 < tr.length),
    colFollows (tr[i]'h1) (tr[i + 1]'h2) (ops[i]'hi).val pts k j

/-- Existential column replay certificate matching Verus `column_check::column_ok`. -/
def colOk (ops : List (alloc.vec.Vec Std.U32)) (pts : List (Bool × Std.I64)) (k j : ℕ) : Prop :=
  ∃ tr : List ColState, colHistory ops pts k j tr

/-- Complete Toom-Cook table admissibility matching Verus `column_check::admissible`. -/
def colAdmissible (k : ℕ) (triple : Bool) (pts : List (Bool × Std.I64))
    (ops : List (alloc.vec.Vec Std.U32)) : Prop :=
  2 ≤ k ∧ k ≤ 64 ∧
  pts.length = (if triple then 3 * k - 2 else 2 * k - 1) ∧
  distinctPts pts pts.length ∧
  ∀ j, j < k → colOk ops pts k j

private theorem scaledInt_compose (x : ℤ) (a b : ℕ) :
    scaledInt (scaledInt x a) b = scaledInt x (a + b) := by
  unfold scaledInt
  rw [pow_add]
  ring

private theorem regsState_len (regs : Array Cell 64#usize) (k : ℕ) (hk : k ≤ 64) (seen : ℕ) :
    (regsState regs k hk seen).cells.length = k := by
  simp [regsState]

private theorem regsState_get (regs : Array Cell 64#usize) (k : ℕ) (hk : k ≤ 64) (seen : ℕ)
    (i : ℕ) (_hi : i < k) (hc : i < (regsState regs k hk seen).cells.length)
    (hr : i < regs.val.length) :
    (regsState regs k hk seen).cells[i]'hc = cellVal (regs.val[i]'hr) := by
  simp [regsState]

-- ============================================================================
-- 2. `Cell.number`, `Cell.right`, `expected`
-- ============================================================================

private theorem cell_number_wp (c : Cell) :
    Cell.number c ⦃ o => ∀ r, o = some r → r.val = cellVal c ⦄ := by
  unfold Cell.number
  by_cases hgt : c.shift > 63#u32
  · rw [ite_eq_left hgt, WP.spec_ok]; simp
  · rw [ite_eq_right hgt, cc_add_scaled_eq]
    obtain ⟨o, ho, _, hval⟩ :=
      ForShor2.ProductKernelBridge.s5_add_scaled_spec 0#i64 c.base false c.shift
    rw [ho, WP.spec_ok]
    intro r hr
    have h0 : (0#i64 : Std.I64).val = 0 := by decide
    have hr' := hval r hr
    simp only [Bool.false_eq_true, ite_false, h0, zero_add] at hr'
    exact hr'

/-- Exact soundness & totality of `column_check::Cell::number`. -/
theorem s5_cell_number_spec (c : Cell) :
    ∃ o, Cell.number c = ok o ∧ ∀ r, o = some r → r.val = cellVal c :=
  wp_to_exists (cell_number_wp c)

private theorem cell_right_wp (c : Cell) (n : Std.U32) :
    Cell.right c n ⦃ o => ∀ c', o = some c' → scaledInt (cellVal c') n.val = cellVal c ⦄ := by
  unfold Cell.right
  by_cases hle : n ≤ c.shift
  · rw [ite_eq_left hle]
    have hsub_ok : n.val ≤ c.shift.val := by scalar_tac
    apply WP.spec_bind (U32.sub_spec hsub_ok); intro sh hsh
    rw [WP.spec_ok]
    intro c' hc'
    cases hc'
    simp only [cellVal]
    rw [scaledInt_compose]
    have : sh.val + n.val = c.shift.val := by omega
    rw [this]
  · rw [ite_eq_right hle]
    have hlt : c.shift.val < n.val := by scalar_tac
    apply WP.spec_bind (U32.sub_spec (show c.shift.val ≤ n.val by omega)); intro diff hdiff
    apply WP.spec_bind (cc_exact_right_wp c.base diff); intro o ho
    cases o with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        bind_ok, WP.spec_ok]
      simp
    | some x =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, WP.spec_ok]
      intro c' hc'
      cases hc'
      have hx := ho x rfl
      have h0 : (0#u32 : Std.U32).val = 0 := by decide
      simp only [cellVal, h0, scaledInt, pow_zero, mul_one] at hx ⊢
      have hadd : diff.val + c.shift.val = n.val := by omega
      rw [← hadd, pow_add, ← mul_assoc, hx]

/-- Exact soundness & totality of `column_check::Cell::right`. -/
theorem s5_cell_right_spec (c : Cell) (n : Std.U32) :
    ∃ o, Cell.right c n = ok o ∧ ∀ c', o = some c' → scaledInt (cellVal c') n.val = cellVal c :=
  wp_to_exists (cell_right_wp c n)

private theorem expected_loop_wp (x : Std.I64) (n i : Std.Usize) (v : Std.I64)
    (hi : i.val ≤ n.val) (hv : v.val = x.val ^ i.val) :
    expected_loop x n i v ⦃ o => ∀ r, o = some r → r.val = x.val ^ n.val ⦄ := by
  unfold expected_loop
  rw [loop]
  dsimp only
  by_cases hlt : i < n
  · have hilt : i.val < n.val := by scalar_tac
    have hbody : expected_loop.body x n i v ⦃ cf =>
        cf = done none ∨
        ∃ i2 v2, cf = cont (i2, v2) ∧ i2.val = i.val + 1 ∧ v2.val = x.val ^ i2.val ⦄ := by
      unfold expected_loop.body
      rw [ite_eq_left hlt, cc_multiply_eq]
      obtain ⟨o, ho, _, hval⟩ := ForShor2.ProductKernelBridge.s5_multiply_spec x v
      rw [ho, bind_ok]
      cases o with
      | none =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          bind_ok, WP.spec_ok]
        exact Or.inl trivial
      | some v2 =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
        have hi2_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have hn : n.val ≤ Usize.max := by scalar_tac
          omega
        apply WP.spec_bind (Usize.add_spec hi2_ok); intro i2 hi2
        rw [WP.spec_ok]
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hi2_val : i2.val = i.val + 1 := by omega
        have hv2 : v2.val = x.val ^ i2.val := by
          rw [hval v2 rfl, hv, hi2_val, pow_succ']
        exact Or.inr ⟨i2, v2, rfl, hi2_val, hv2⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with rfl | ⟨i2, v2, rfl, hi2_val, hv2⟩
    · rw [WP.spec_ok]; simp
    · have hdec : n.val - i2.val < n.val - i.val := by omega
      have ih := expected_loop_wp x n i2 v2 (by omega) hv2
      unfold expected_loop at ih
      exact ih
  · have hieq : i.val = n.val := by scalar_tac
    have hdone : expected_loop.body x n i v = ok (done (some v)) := by
      unfold expected_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    intro r hr; cases hr; rw [hv, hieq]
termination_by n.val - i.val

private theorem expected_wp (p : Bool × Std.I64) (k j : Std.Usize) (hjk : j.val < k.val) :
    expected p k j ⦃ o => ∀ r, o = some r → r.val = entryVal p k.val j.val ⦄ := by
  unfold expected
  rcases p with ⟨b, x⟩
  have hn_wp : (if b = true then do let i1 ← k - 1#usize; i1 - j else ok j) ⦃ n =>
      n.val = if b then k.val - 1 - j.val else j.val ⦄ := by
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    | true =>
      simp only [ite_true]
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      apply WP.spec_bind (Usize.sub_spec (show (1#usize : Std.Usize).val ≤ k.val by omega)); intro k1 hk1
      refine WP.spec_mono (Usize.sub_spec (show j.val ≤ k1.val by omega)) fun n hn => ?_
      omega
  apply WP.spec_bind hn_wp; intro n hn
  have h0 : (0#usize : Std.Usize).val = 0 := by decide
  have h1 : (1#i64 : Std.I64).val = 1 := by decide
  have hloop := expected_loop_wp x n 0#usize 1#i64 (by omega) (by rw [h0, h1, pow_zero])
  refine WP.spec_mono hloop fun o ho => ?_
  intro r hr
  rw [ho r hr, hn]
  rfl

/-- Exact soundness & totality of `column_check::expected`. -/
theorem s5_expected_spec (p : Bool × Std.I64) (k j : Std.Usize) (hjk : j.val < k.val) :
    ∃ o, expected p k j = ok o ∧ ∀ r, o = some r → r.val = entryVal p k.val j.val :=
  wp_to_exists (expected_wp p k j hjk)

-- ============================================================================
-- 3. `instruction`
-- ============================================================================

private theorem instruction_wp
    (regs : Array Cell 64#usize) (seen : Std.Usize) (k : Std.U8) (j : Std.Usize)
    (op : Slice Std.U32) (points : Slice (Bool × Std.I64))
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hjk : j.val < k.val) :
    instruction regs seen k j op points ⦃ res =>
      res.1 = some () →
      colFollows (regsState regs k.val hk64 seen.val)
        (regsState res.2.1 k.val hk64 res.2.2.val) op.val points.val k.val j.val ⦄ := by
  unfold instruction
  rw [cc_valid_op_eq]
  obtain ⟨bv, hbv, hbv_iff⟩ := ForShor2.ProductKernelBridge.s5_valid_op_iff op k
  rw [hbv, bind_ok]
  cases bv with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; simp
  | true =>
    simp only [ite_true]
    have hwf : wellFormedOp op.val k.val := hbv_iff.mp rfl
    have hlen_ge2 : 2 ≤ op.val.length := hwf.1
    have hd_lt_k : u32At op.val 1 < k.val := hwf.2.1
    have h1lt : (1#usize : Std.Usize).val < op.val.length := by
      have : (1#usize : Std.Usize).val = 1 := by decide
      omega
    have h0lt : (0#usize : Std.Usize).val < op.val.length := by
      have : (0#usize : Std.Usize).val = 0 := by decide
      omega
    apply WP.spec_bind (Slice.index_usize_spec op 1#usize h1lt); intro op1 hop1
    simp only [lift, bind_ok]
    have hd_eq : (UScalar.cast .Usize op1).val = u32At op.val 1 := by
      have hc : (UScalar.cast .Usize op1).val = op1.val := by scalar_tac
      have h1v : (1#usize : Std.Usize).val = 1 := by decide
      rw [hc, u32At, dite_eq_left (by omega : 1 < op.val.length)]
      simpa [h1v] using congrArg UScalar.val hop1
    have hregs_len : regs.val.length = 64 := by
      have h64 : (64#usize : Std.Usize).val = 64 := by decide
      have := regs.property
      omega
    have hd_lt_regs : (UScalar.cast .Usize op1).val < regs.length := by
      have : regs.length = regs.val.length := rfl
      omega
    apply WP.spec_bind (Array.index_usize_spec regs (UScalar.cast .Usize op1) hd_lt_regs); intro old_cell hold
    apply WP.spec_bind (Slice.index_usize_spec op 0#usize h0lt); intro op0 hop0
    have hop0_eq : op0.val = u32At op.val 0 := by
      have h0v : (0#usize : Std.Usize).val = 0 := by decide
      rw [u32At, dite_eq_left (by omega : 0 < op.val.length)]
      simpa [h0v] using congrArg UScalar.val hop0
    split
    · -- op0 = 0 (left shift)
      have hc0 : u32At op.val 0 = 0 := by rw [← hop0_eq]; decide
      have hspec := hwf.2.2; simp [hc0] at hspec
      have h2lt : (2#usize : Std.Usize).val < op.val.length := by
        have : (2#usize : Std.Usize).val = 2 := by decide
        omega
      apply WP.spec_bind (Slice.index_usize_spec op 2#usize h2lt); intro sh hsh
      have hsh_eq : sh.val = u32At op.val 2 := by
        have h2v : (2#usize : Std.Usize).val = 2 := by decide
        rw [u32At, dite_eq_left (by omega : 2 < op.val.length)]
        simpa [h2v] using congrArg UScalar.val hsh
      have humax : core.num.U32.MAX.val = U32.max := by
        have h1 : core.num.U32.MAX.val = 2 ^ 32 - 1 := by decide
        have h2 : U32.max = 2 ^ 32 - 1 := by scalar_tac
        omega
      have hsh_le_max : sh.val ≤ core.num.U32.MAX.val := by scalar_tac
      apply WP.spec_bind (U32.sub_spec hsh_le_max); intro lim hlim
      by_cases hovf : old_cell.shift > lim
      · rw [ite_eq_left hovf, WP.spec_ok]; simp
      · rw [ite_eq_right hovf]
        have hadd_ok : old_cell.shift.val + sh.val ≤ U32.max := by
          have : old_cell.shift.val ≤ lim.val := by scalar_tac
          omega
        apply WP.spec_bind (U32.add_spec hadd_ok); intro new_sh hnew_sh
        apply WP.spec_bind (Array.update_spec regs (UScalar.cast .Usize op1)
          { old_cell with shift := new_sh } hd_lt_regs); intro regs1 hregs1
        rw [WP.spec_ok]; intro _
        refine ⟨hwf, regsState_len _ _ _ _, regsState_len _ _ _ _, ?_⟩
        simp only [hc0, ite_true]
        refine ⟨rfl, ?_, ?_⟩
        · intro h ha hb hne
          have hhk : h < k.val := by rw [regsState_len] at ha; exact ha
          rw [regsState_get regs1 _ hk64 _ h (by omega) hb (by rw [hregs1, Array.set_val_eq, List.length_set]; omega),
              regsState_get regs _ hk64 _ h (by omega) ha (by omega)]
          simp only [hregs1, Array.set_val_eq]
          rw [List.getElem_set_ne (by omega)]
        · intro hda hdb
          rw [regsState_get regs1 _ hk64 _ _ hd_lt_k hdb (by rw [hregs1, Array.set_val_eq, List.length_set]; omega),
              regsState_get regs _ hk64 _ _ hd_lt_k hda (by omega)]
          have hset_eq : regs1.val[u32At op.val 1]'(by rw [hregs1, Array.set_val_eq, List.length_set]; omega) =
              { old_cell with shift := new_sh } := by
            simp only [hregs1, Array.set_val_eq, ← hd_eq]
            rw [List.getElem_set_self (by rw [List.length_set, hregs_len]; omega)]
          have hold_eq : regs.val[u32At op.val 1]'(by omega) = old_cell := by
            rw [hold]; simp [hd_eq]
          rw [hset_eq, hold_eq]
          simp only [cellVal, hnew_sh, hsh_eq, scaledInt_compose]
    · -- op0 = 1 (exact right shift)
      have hc1 : u32At op.val 0 = 1 := by rw [← hop0_eq]; decide
      have hspec := hwf.2.2; simp [hc1] at hspec
      have h2lt : (2#usize : Std.Usize).val < op.val.length := by
        have : (2#usize : Std.Usize).val = 2 := by decide
        omega
      apply WP.spec_bind (Slice.index_usize_spec op 2#usize h2lt); intro sh hsh
      have hsh_eq : sh.val = u32At op.val 2 := by
        have h2v : (2#usize : Std.Usize).val = 2 := by decide
        rw [u32At, dite_eq_left (by omega : 2 < op.val.length)]
        simpa [h2v] using congrArg UScalar.val hsh
      apply WP.spec_bind (cell_right_wp old_cell sh); intro o ho
      cases o with
      | none =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          bind_ok, WP.spec_ok]; simp
      | some new_cell =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
        apply WP.spec_bind (Array.update_spec regs (UScalar.cast .Usize op1) new_cell hd_lt_regs); intro regs1 hregs1
        rw [WP.spec_ok]; intro _
        refine ⟨hwf, regsState_len _ _ _ _, regsState_len _ _ _ _, ?_⟩
        simp only [hc1, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
        refine ⟨rfl, ?_, ?_⟩
        · intro h ha hb hne
          have hhk : h < k.val := by rw [regsState_len] at ha; exact ha
          rw [regsState_get regs1 _ hk64 _ h (by omega) hb (by rw [hregs1, Array.set_val_eq, List.length_set]; omega),
              regsState_get regs _ hk64 _ h (by omega) ha (by omega)]
          simp only [hregs1, Array.set_val_eq]
          rw [List.getElem_set_ne (by omega)]
        · intro hda hdb
          rw [regsState_get regs1 _ hk64 _ _ hd_lt_k hdb (by rw [hregs1, Array.set_val_eq, List.length_set]; omega),
              regsState_get regs _ hk64 _ _ hd_lt_k hda (by omega)]
          have hset_eq : regs1.val[u32At op.val 1]'(by rw [hregs1, Array.set_val_eq, List.length_set]; omega) = new_cell := by
            simp only [hregs1, Array.set_val_eq, ← hd_eq]
            rw [List.getElem_set_self (by rw [List.length_set, hregs_len]; omega)]
          have hold_eq : regs.val[u32At op.val 1]'(by omega) = old_cell := by
            rw [hold]; simp [hd_eq]
          rw [hset_eq, hold_eq, ← hsh_eq]
          exact ho new_cell rfl
    · -- op0 = 2 (negate)
      have hc2 : u32At op.val 0 = 2 := by rw [← hop0_eq]; decide
      apply WP.spec_bind (cell_number_wp old_cell); intro o ho
      cases o with
      | none =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          bind_ok, WP.spec_ok]; simp
      | some v =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, cc_add_scaled_eq]
        obtain ⟨o1, ho1, _, ho1_val⟩ := ForShor2.ProductKernelBridge.s5_add_scaled_spec 0#i64 v true 0#u32
        rw [ho1, bind_ok]
        cases o1 with
        | none =>
          simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            bind_ok, WP.spec_ok]; simp
        | some y =>
          simp only [bind_ok]
          apply WP.spec_bind (Array.update_spec regs (UScalar.cast .Usize op1)
            ({ base := y, shift := 0#u32 } : Cell) hd_lt_regs); intro regs1 hregs1
          rw [WP.spec_ok]; intro _
          refine ⟨hwf, regsState_len _ _ _ _, regsState_len _ _ _ _, ?_⟩
          simp only [hc2, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
          refine ⟨rfl, ?_, ?_⟩
          · intro h ha hb hne
            have hhk : h < k.val := by rw [regsState_len] at ha; exact ha
            rw [regsState_get regs1 _ hk64 _ h (by omega) hb (by rw [hregs1, Array.set_val_eq, List.length_set]; omega),
                regsState_get regs _ hk64 _ h (by omega) ha (by omega)]
            simp only [hregs1, Array.set_val_eq]
            rw [List.getElem_set_ne (by omega)]
          · intro hda hdb
            rw [regsState_get regs1 _ hk64 _ _ hd_lt_k hdb (by rw [hregs1, Array.set_val_eq, List.length_set]; omega),
                regsState_get regs _ hk64 _ _ hd_lt_k hda (by omega)]
            have hset_eq : regs1.val[u32At op.val 1]'(by rw [hregs1, Array.set_val_eq, List.length_set]; omega) =
                { base := y, shift := 0#u32 } := by
              simp only [hregs1, Array.set_val_eq, ← hd_eq]
              rw [List.getElem_set_self (by rw [List.length_set, hregs_len]; omega)]
            have hold_eq : regs.val[u32At op.val 1]'(by omega) = old_cell := by
              rw [hold]; simp [hd_eq]
            rw [hset_eq, hold_eq]
            have h0i : (0#i64 : Std.I64).val = 0 := by decide
            have h0u : (0#u32 : Std.U32).val = 0 := by decide
            have hy := ho1_val y rfl
            simp only [ite_true, h0i, h0u, scaledInt, pow_zero, mul_one, zero_add] at hy
            simp only [cellVal, h0u, scaledInt, pow_zero, mul_one]
            rw [hy, ho v rfl]
            rfl
    · -- op0 = 3 (add_scaled)
      have hc3 : u32At op.val 0 = 3 := by rw [← hop0_eq]; decide
      have hspec := hwf.2.2; simp [hc3] at hspec
      have h2lt : (2#usize : Std.Usize).val < op.val.length := by
        have : (2#usize : Std.Usize).val = 2 := by decide
        omega
      have h3lt : (3#usize : Std.Usize).val < op.val.length := by
        have : (3#usize : Std.Usize).val = 3 := by decide
        omega
      have h4lt : (4#usize : Std.Usize).val < op.val.length := by
        have : (4#usize : Std.Usize).val = 4 := by decide
        omega
      apply WP.spec_bind (cell_number_wp old_cell); intro o ho
      cases o with
      | none =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          bind_ok, WP.spec_ok]; simp
      | some dstv =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
        apply WP.spec_bind (Slice.index_usize_spec op 2#usize h2lt); intro op2 hop2
        have hs_eq : (UScalar.cast .Usize op2).val = u32At op.val 2 := by
          have hc : (UScalar.cast .Usize op2).val = op2.val := by scalar_tac
          have h2v : (2#usize : Std.Usize).val = 2 := by decide
          rw [hc, u32At, dite_eq_left (by omega : 2 < op.val.length)]
          simpa [h2v] using congrArg UScalar.val hop2
        have hs_lt_regs : (UScalar.cast .Usize op2).val < regs.length := by
          have : regs.length = regs.val.length := rfl
          omega
        apply WP.spec_bind (Array.index_usize_spec regs (UScalar.cast .Usize op2) hs_lt_regs); intro src_cell hsrc_cell
        apply WP.spec_bind (cell_number_wp src_cell); intro o1 ho1
        cases o1 with
        | none =>
          simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            bind_ok, WP.spec_ok]; simp
        | some srcv =>
          simp only [bind_ok]
          apply WP.spec_bind (Slice.index_usize_spec op 3#usize h3lt); intro op3 hop3
          apply WP.spec_bind (Slice.index_usize_spec op 4#usize h4lt); intro op4 hop4
          have hop3_eq : op3.val = u32At op.val 3 := by
            have h3v : (3#usize : Std.Usize).val = 3 := by decide
            rw [u32At, dite_eq_left (by omega : 3 < op.val.length)]
            simpa [h3v] using congrArg UScalar.val hop3
          have hop4_eq : op4.val = u32At op.val 4 := by
            have h4v : (4#usize : Std.Usize).val = 4 := by decide
            rw [u32At, dite_eq_left (by omega : 4 < op.val.length)]
            simpa [h4v] using congrArg UScalar.val hop4
          rw [cc_add_scaled_eq]
          obtain ⟨o2, ho2, _, ho2_val⟩ :=
            ForShor2.ProductKernelBridge.s5_add_scaled_spec dstv srcv (decide (op3 = 1#u32)) op4
          rw [ho2, bind_ok]
          cases o2 with
          | none =>
            simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
              bind_ok, WP.spec_ok]; simp
          | some y =>
            simp only [bind_ok]
            apply WP.spec_bind (Array.update_spec regs (UScalar.cast .Usize op1)
              ({ base := y, shift := 0#u32 } : Cell) hd_lt_regs); intro regs1 hregs1
            rw [WP.spec_ok]; intro _
            refine ⟨hwf, regsState_len _ _ _ _, regsState_len _ _ _ _, ?_⟩
            simp only [hc3, show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 0 by decide,
              show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false]
            refine ⟨rfl, ?_, ?_⟩
            · intro h ha hb hne
              have hhk : h < k.val := by rw [regsState_len] at ha; exact ha
              rw [regsState_get regs1 _ hk64 _ h (by omega) hb (by rw [hregs1, Array.set_val_eq, List.length_set]; omega),
                  regsState_get regs _ hk64 _ h (by omega) ha (by omega)]
              simp only [hregs1, Array.set_val_eq]
              rw [List.getElem_set_ne (by omega)]
            · intro hda hdb hsa
              rw [regsState_get regs1 _ hk64 _ _ hd_lt_k hdb (by rw [hregs1, Array.set_val_eq, List.length_set]; omega),
                  regsState_get regs _ hk64 _ _ hd_lt_k hda (by omega),
                  regsState_get regs _ hk64 _ _ hspec.2.1 hsa (by omega)]
              have hset_eq : regs1.val[u32At op.val 1]'(by rw [hregs1, Array.set_val_eq, List.length_set]; omega) =
                  { base := y, shift := 0#u32 } := by
                simp only [hregs1, Array.set_val_eq, ← hd_eq]
                rw [List.getElem_set_self (by rw [List.length_set, hregs_len]; omega)]
              have hold_eq : regs.val[u32At op.val 1]'(by omega) = old_cell := by
                rw [hold]; simp [hd_eq]
              have hsc_eq : regs.val[u32At op.val 2]'(by omega) = src_cell := by
                rw [hsrc_cell]; simp [hs_eq]
              rw [hset_eq, hold_eq, hsc_eq]
              have h0u : (0#u32 : Std.U32).val = 0 := by decide
              have hy := ho2_val y rfl
              simp only [cellVal, h0u, scaledInt, pow_zero, mul_one]
              rw [hy, ho dstv rfl, ho1 srcv rfl, hop4_eq]
              have hdec_iff : decide (op3 = 1#u32) = true ↔ u32At op.val 3 = 1 := by
                have h1u : (1#u32 : Std.U32).val = 1 := by decide
                constructor
                · intro h; have heq : op3 = 1#u32 := of_decide_eq_true h; rw [← hop3_eq, heq, h1u]
                · intro h; exact decide_eq_true (UScalar.eq_of_val_eq (by omega))
              by_cases h3eq : u32At op.val 3 = 1
              · rw [ite_eq_left h3eq, ite_eq_left (hdec_iff.mpr h3eq)]; rfl
              · have hnf : ¬ (decide (op3 = 1#u32) = true) := fun h => h3eq (hdec_iff.mp h)
                rw [ite_eq_right h3eq, ite_eq_right hnf]; rfl
    · -- wildcard: since `wellFormedOp`, `op0` MUST be `4` (checkpoint)
      rename_i hne0 hne1 hne2 hne3
      have hc4 : u32At op.val 0 = 4 := by
        have h0 : u32At op.val 0 ≠ 0 := fun h => hne0 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
        have h1 : u32At op.val 0 ≠ 1 := fun h => hne1 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
        have h2 : u32At op.val 0 ≠ 2 := fun h => hne2 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
        have h3 : u32At op.val 0 ≠ 3 := fun h => hne3 (UScalar.eq_of_val_eq (by rw [hop0_eq, h]; decide))
        have hspec := hwf.2.2
        by_contra h4
        simp [h0, h1, h2, h4] at hspec
        exact h3 hspec.1
      by_cases hge_pts : seen ≥ Slice.len points
      · rw [ite_eq_left hge_pts, WP.spec_ok]; simp
      · rw [ite_eq_right hge_pts]
        have hs_lt : seen.val < points.val.length := by scalar_tac
        apply WP.spec_bind (Slice.index_usize_spec points seen hs_lt); intro p hp
        apply WP.spec_bind (cell_number_wp old_cell); intro o ho
        cases o with
        | none =>
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            bind_ok, WP.spec_ok]; simp
        | some v =>
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
          have hkcast : (UScalar.cast .Usize k).val = k.val := by scalar_tac
          apply WP.spec_bind (expected_wp p (UScalar.cast .Usize k) j (by omega)); intro o1 ho1
          cases o1 with
          | none =>
            simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
              bind_ok, WP.spec_ok]; simp
          | some expv =>
            simp only [bind_ok]
            by_cases hne_v : v != expv
            · rw [ite_eq_left hne_v, WP.spec_ok]; simp
            · rw [ite_eq_right hne_v]
              have hveq : v.val = expv.val := by scalar_tac
              have hs1_ok : seen.val + (1#usize : Std.Usize).val ≤ Usize.max := by
                have h1 : (1#usize : Std.Usize).val = 1 := by decide
                have hplen : points.val.length ≤ Usize.max := by scalar_tac
                omega
              apply WP.spec_bind (Usize.add_spec hs1_ok); intro seen1 hseen1
              rw [WP.spec_ok]; intro _
              have h1 : (1#usize : Std.Usize).val = 1 := by decide
              refine ⟨hwf, regsState_len _ _ _ _, regsState_len _ _ _ _, ?_⟩
              simp only [hc4, ite_true]
              refine ⟨hs_lt, by simp only [regsState]; omega, rfl, fun hd hs => ?_⟩
              rw [regsState_get regs _ hk64 _ _ hd_lt_k hd (by omega)]
              have hold_eq : regs.val[u32At op.val 1]'(by omega) = old_cell := by
                rw [hold]; simp [hd_eq]
              rw [hold_eq, ← ho v rfl, hveq, ho1 expv rfl, hkcast]
              simp only [regsState, hp]

/-- Exact soundness & totality of `column_check::instruction`. -/
theorem s5_instruction_spec
    (regs : Array Cell 64#usize) (seen : Std.Usize) (k : Std.U8) (j : Std.Usize)
    (op : Slice Std.U32) (points : Slice (Bool × Std.I64))
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hjk : j.val < k.val) :
    ∃ res, instruction regs seen k j op points = ok res ∧
      (res.1 = some () →
        colFollows (regsState regs k.val hk64 seen.val)
          (regsState res.2.1 k.val hk64 res.2.2.val) op.val points.val k.val j.val) :=
  wp_to_exists (instruction_wp regs seen k j op points hk2 hk64 hjk)

-- ============================================================================
-- 4. `restored` & `column`
-- ============================================================================

private theorem restored_loop_wp
    (regs : Array Cell 64#usize) (k : Std.U8) (j h : Std.Usize)
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hjk : j.val < k.val) (hh : h.val ≤ k.val)
    (hpref : ∀ a, a < h.val → ∀ (hr : a < regs.val.length),
      cellVal (regs.val[a]'hr) = if a = j.val then 1 else 0) :
    restored_loop regs k j h ⦃ o =>
      o = some () →
      ∀ a, a < k.val → ∀ (hr : a < regs.val.length),
        cellVal (regs.val[a]'hr) = if a = j.val then 1 else 0 ⦄ := by
  unfold restored_loop
  rw [loop]
  have hkcast : (UScalar.cast .Usize k).val = k.val := by scalar_tac
  by_cases hlt : h < UScalar.cast .Usize k
  · have hhlt : h.val < k.val := by
      have : h.val < (UScalar.cast .Usize k).val := by scalar_tac
      omega
    have hbody : restored_loop.body regs k j h ⦃ cf =>
        cf = done none ∨
        ∃ h1, cf = cont h1 ∧ h1.val = h.val + 1 ∧
          ∀ a (ha : a < h1.val) (hr : a < regs.val.length),
            cellVal (regs.val[a]'hr) = if a = j.val then 1 else 0 ⦄ := by
      unfold restored_loop.body
      simp only [lift, bind_ok]
      rw [ite_eq_left hlt]
      have hw_wp : (if h = j then ok 1#i64 else ok 0#i64) ⦃ w =>
          w.val = if h.val = j.val then 1 else 0 ⦄ := by
        by_cases heq : h = j
        · rw [ite_eq_left heq, WP.spec_ok, heq, ite_eq_left rfl]; decide
        · rw [ite_eq_right heq, WP.spec_ok]
          have hne : h.val ≠ j.val := fun hv => heq (UScalar.eq_of_val_eq hv)
          rw [ite_eq_right hne]; decide
      apply WP.spec_bind hw_wp; intro w hw
      have hregs_len : regs.val.length = 64 := by
        have h64 : (64#usize : Std.Usize).val = 64 := by decide
        have := regs.property
        omega
      have hh_lt_regs : h.val < regs.length := by
        have : regs.length = regs.val.length := rfl
        omega
      apply WP.spec_bind (Array.index_usize_spec regs h hh_lt_regs); intro c hc
      apply WP.spec_bind (cell_number_wp c); intro o ho
      cases o with
      | none =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          bind_ok, WP.spec_ok]; exact Or.inl trivial
      | some v =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
        by_cases hne : v != w
        · rw [ite_eq_left hne, WP.spec_ok]; exact Or.inl rfl
        · rw [ite_eq_right hne]
          have hveq : v.val = w.val := by scalar_tac
          have hh1_ok : h.val + (1#usize : Std.Usize).val ≤ Usize.max := by
            have h1 : (1#usize : Std.Usize).val = 1 := by decide
            have : 64 ≤ Usize.max := by scalar_tac
            omega
          apply WP.spec_bind (Usize.add_spec hh1_ok); intro h1 hh1
          rw [WP.spec_ok]
          have h1v : (1#usize : Std.Usize).val = 1 := by decide
          have hh1_val : h1.val = h.val + 1 := by omega
          refine Or.inr ⟨h1, rfl, hh1_val, fun a ha hr => ?_⟩
          by_cases hal : a < h.val
          · exact hpref a hal hr
          · have haeq : a = h.val := by omega
            subst haeq
            have hceq : regs.val[h.val]'hr = c := hc.symm
            rw [hceq, ← ho v rfl, hveq, hw]
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with rfl | ⟨h1, rfl, hh1_val, hpref1⟩
    · rw [WP.spec_ok]; simp
    · have hdec : k.val - h1.val < k.val - h.val := by omega
      have ih := restored_loop_wp regs k j h1 hk2 hk64 hjk (by omega) hpref1
      unfold restored_loop at ih
      exact ih
  · have hheq : h.val = k.val := by
      have : ¬ h.val < (UScalar.cast .Usize k).val := by scalar_tac
      omega
    have hdone : restored_loop.body regs k j h = ok (done (some ())) := by
      unfold restored_loop.body; simp only [lift, bind_ok]; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    intro _; rw [← hheq]; exact hpref
termination_by k.val - h.val

private theorem restored_wp
    (regs : Array Cell 64#usize) (k : Std.U8) (j seen count : Std.Usize)
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hjk : j.val < k.val) :
    restored regs k j seen count ⦃ o =>
      o = some () →
      seen.val = count.val ∧ (regsState regs k.val hk64 seen.val).cells = colBasis k.val j.val ⦄ := by
  unfold restored
  by_cases hne : seen != count
  · rw [ite_eq_left hne, WP.spec_ok]; simp
  · rw [ite_eq_right hne]
    have hseq : seen.val = count.val := by scalar_tac
    have h0 : (0#usize : Std.Usize).val = 0 := by decide
    have hloop := restored_loop_wp regs k j 0#usize hk2 hk64 hjk (by omega) (fun a ha _ => by omega)
    refine WP.spec_mono hloop fun o ho => fun hs => ?_
    refine ⟨hseq, ?_⟩
    have hvals := ho hs
    apply List.ext_getElem
    · simp [regsState, colBasis]
    · intro a ha1 ha2
      have hak : a < k.val := by simpa [regsState] using ha1
      have hregs_len : regs.val.length = 64 := by
        have h64 : (64#usize : Std.Usize).val = 64 := by decide
        have := regs.property
        omega
      rw [regsState_get regs _ hk64 _ a hak ha1 (by omega), hvals a hak (by omega)]
      simp [colBasis]

/-- Exact soundness & totality of `column_check::restored`. -/
theorem s5_restored_spec
    (regs : Array Cell 64#usize) (k : Std.U8) (j seen count : Std.Usize)
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hjk : j.val < k.val) :
    ∃ o, restored regs k j seen count = ok o ∧
      (o = some () →
        seen.val = count.val ∧ (regsState regs k.val hk64 seen.val).cells = colBasis k.val j.val) :=
  wp_to_exists (restored_wp regs k j seen count hk2 hk64 hjk)

private theorem column_loop_wp
    (ops : Slice (alloc.vec.Vec Std.U32)) (pts : Slice (Bool × Std.I64))
    (k : Std.U8) (j : Std.Usize) (regs : Array Cell 64#usize) (seen i : Std.Usize)
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hjk : j.val < k.val)
    (hi : i.val ≤ ops.val.length)
    (tr : List ColState)
    (htlen : tr.length = i.val + 1)
    (ht0 : ∃ h0 : 0 < tr.length, (tr[0]'h0).cells = colBasis k.val j.val ∧ (tr[0]'h0).seen = 0)
    (htlast : tr[i.val]'(by omega) = regsState regs k.val hk64 seen.val)
    (htsteps : ∀ a (ha : a < i.val) (h1 : a < tr.length) (h2 : a + 1 < tr.length),
      colFollows (tr[a]'h1) (tr[a + 1]'h2) (ops.val[a]'(by omega)).val pts.val k.val j.val) :
    column_loop ops pts k j regs seen i ⦃ o => o = some () → colOk ops.val pts.val k.val j.val ⦄ := by
  unfold column_loop
  rw [loop]
  dsimp only
  by_cases hlt : i < Slice.len ops
  · have hilt : i.val < ops.val.length := by scalar_tac
    have hbody : column_loop.body ops pts k j regs seen i ⦃ cf =>
        cf = done none ∨
        ∃ regs1 seen1 i2, cf = cont (regs1, seen1, i2) ∧ i2.val = i.val + 1 ∧
          colFollows (regsState regs k.val hk64 seen.val)
            (regsState regs1 k.val hk64 seen1.val) (ops.val[i.val]'hilt).val pts.val k.val j.val ⦄ := by
      unfold column_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec ops i hilt); intro v hv
      apply WP.spec_bind (instruction_wp regs seen k j (alloc.vec.Vec.deref v) pts hk2 hk64 hjk)
      intro res hinst
      rcases res with ⟨o, regs1, seen1⟩
      change (do
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 ← i + 1#usize
          ok (cont (regs1, seen1, i2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let result ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
              Unit residual
          ok (done result)) ⦃ _ ⦄
      cases o with
      | none =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          bind_ok, WP.spec_ok]
        exact Or.inl trivial
      | some u =>
        cases u
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
        have hi2_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have hlen : ops.val.length ≤ Usize.max := by scalar_tac
          omega
        apply WP.spec_bind (Usize.add_spec hi2_ok); intro i2 hi2
        rw [WP.spec_ok]
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hi2_val : i2.val = i.val + 1 := by omega
        have hderef : (alloc.vec.Vec.deref v).val = (ops.val[i.val]'hilt).val := by
          rw [hv]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
        have hfol := hinst rfl
        rw [hderef] at hfol
        exact Or.inr ⟨regs1, seen1, i2, rfl, hi2_val, hfol⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with rfl | ⟨regs1, seen1, i2, rfl, hi2_val, hfol⟩
    · rw [WP.spec_ok]; simp
    · let tr1 := tr ++ [regsState regs1 k.val hk64 seen1.val]
      have ht1len : tr1.length = i2.val + 1 := by
        simp [tr1, htlen, hi2_val]
      have ht10 : ∃ h0 : 0 < tr1.length, (tr1[0]'h0).cells = colBasis k.val j.val ∧ (tr1[0]'h0).seen = 0 := by
        obtain ⟨h0, hc0, hs0⟩ := ht0
        refine ⟨by omega, ?_, ?_⟩
        · simp only [tr1, List.getElem_append_left h0]; exact hc0
        · simp only [tr1, List.getElem_append_left h0]; exact hs0
      have ht1last : tr1[i2.val]'(by omega) = regsState regs1 k.val hk64 seen1.val := by
        simp [tr1, hi2_val, ← htlen]
      have ht1steps : ∀ a (ha : a < i2.val) (h1 : a < tr1.length) (h2 : a + 1 < tr1.length),
          colFollows (tr1[a]'h1) (tr1[a + 1]'h2) (ops.val[a]'(by omega)).val pts.val k.val j.val := by
        intro a ha h1 h2
        by_cases hal : a < i.val
        · have ha1 : a < tr.length := by omega
          have ha2 : a + 1 < tr.length := by omega
          simp only [tr1, List.getElem_append_left ha1, List.getElem_append_left ha2]
          exact htsteps a hal ha1 ha2
        · have haeq : a = i.val := by omega
          subst haeq
          have hleft : tr1[i.val]'h1 = regsState regs k.val hk64 seen.val := by
            simp only [tr1, List.getElem_append_left (by omega : i.val < tr.length)]
            exact htlast
          have hright : tr1[i.val + 1]'h2 = regsState regs1 k.val hk64 seen1.val := by
            simp [tr1, ← htlen]
          rw [hleft, hright]
          exact hfol
      have hdec : ops.val.length - i2.val < ops.val.length - i.val := by omega
      have ih := column_loop_wp ops pts k j regs1 seen1 i2 hk2 hk64 hjk (by omega)
        tr1 ht1len ht10 ht1last ht1steps
      unfold column_loop at ih
      exact ih
  · have hieq : i.val = ops.val.length := by scalar_tac
    have hbody_done : column_loop.body ops pts k j regs seen i ⦃ cf =>
        ∃ o, cf = done o ∧ (o = some () →
          seen.val = pts.val.length ∧ (regsState regs k.val hk64 seen.val).cells = colBasis k.val j.val) ⦄ := by
      unfold column_loop.body
      rw [ite_eq_right hlt]
      apply WP.spec_bind (restored_wp regs k j seen (Slice.len pts) hk2 hk64 hjk); intro o ho
      rw [WP.spec_ok]
      exact ⟨o, rfl, fun hs => by
        obtain ⟨hs1, hs2⟩ := ho hs
        have hplen : (Slice.len pts).val = pts.val.length := by scalar_tac
        exact ⟨by omega, hs2⟩⟩
    apply WP.spec_bind hbody_done; intro cf ⟨o, hcf, ho⟩
    subst hcf
    rw [WP.spec_ok]
    intro hs
    obtain ⟨hseen_eq, hcells_eq⟩ := ho hs
    refine ⟨tr, by omega, ht0, ⟨by omega, ?_, ?_⟩, ?_⟩
    · have hl : tr[ops.val.length]'(by omega) = regsState regs k.val hk64 seen.val := by
        simpa [hieq] using htlast
      rw [hl]; exact hcells_eq
    · have hl : tr[ops.val.length]'(by omega) = regsState regs k.val hk64 seen.val := by
        simpa [hieq] using htlast
      rw [hl]; simp [regsState, hseen_eq]
    · intro a ha h1 h2
      exact htsteps a (by omega) h1 h2
termination_by ops.val.length - i.val

private theorem column_wp
    (ops : Slice (alloc.vec.Vec Std.U32)) (pts : Slice (Bool × Std.I64))
    (k : Std.U8) (j : Std.Usize)
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hjk : j.val < k.val) :
    column ops pts k j ⦃ o => o = some () → colOk ops.val pts.val k.val j.val ⦄ := by
  unfold column
  have h64 : (64#usize : Std.Usize).val = 64 := by decide
  have hj_lt : j.val < (Array.repeat 64#usize ({ base := 0#i64, shift := 0#u32 } : Cell)).length := by
    simp [Array.repeat_val, h64]; omega
  apply WP.spec_bind (Array.update_spec _ j ({ base := 1#i64, shift := 0#u32 } : Cell) hj_lt); intro a ha
  have h0u : (0#usize : Std.Usize).val = 0 := by decide
  have hcells0 : (regsState a k.val hk64 0).cells = colBasis k.val j.val := by
    apply List.ext_getElem
    · simp [regsState, colBasis]
    · intro idx h1 h2
      have hidx : idx < k.val := by simpa [regsState] using h1
      have halen : a.val.length = 64 := by
        rw [ha, Array.set_val_eq, List.length_set, Array.repeat_val, List.length_replicate, h64]
      rw [regsState_get a _ hk64 _ idx hidx h1 (by omega)]
      have haset : a.val = (List.replicate 64 ({ base := 0#i64, shift := 0#u32 } : Cell)).set j.val
          { base := 1#i64, shift := 0#u32 } := by
        rw [ha, Array.set_val_eq, Array.repeat_val, h64]
      by_cases hij : idx = j.val
      · subst hij
        have hget : a.val[j.val]'(by omega) = { base := 1#i64, shift := 0#u32 } := by
          simp only [haset]; rw [List.getElem_set_self (by simp; omega)]
        rw [hget]
        simp only [cellVal, scaledInt, colBasis, List.getElem_ofFn, ite_true]
        have h1i : (1#i64 : Std.I64).val = 1 := by decide
        have h0s : (0#u32 : Std.U32).val = 0 := by decide
        rw [h1i, h0s, pow_zero, mul_one]
      · have hget : a.val[idx]'(by omega) = { base := 0#i64, shift := 0#u32 } := by
          simp only [haset, List.getElem_set_ne (Ne.symm hij), List.getElem_replicate]
        rw [hget]
        simp only [cellVal, scaledInt, colBasis, List.getElem_ofFn, ite_eq_right hij]
        have h0i : (0#i64 : Std.I64).val = 0 := by decide
        have h0s : (0#u32 : Std.U32).val = 0 := by decide
        rw [h0i, h0s, pow_zero, mul_one]
  exact column_loop_wp ops pts k j a 0#usize 0#usize hk2 hk64 hjk (by omega)
    [regsState a k.val hk64 0] (by simp [h0u])
    ⟨by simp, by simpa using hcells0, by simp [regsState]⟩
    (by simp [h0u]) (fun _ ha _ _ => by omega)

/-- Exact soundness & totality of `column_check::column`. -/
theorem s5_column_spec
    (ops : Slice (alloc.vec.Vec Std.U32)) (pts : Slice (Bool × Std.I64))
    (k : Std.U8) (j : Std.Usize)
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hjk : j.val < k.val) :
    ∃ o, column ops pts k j = ok o ∧ (o = some () → colOk ops.val pts.val k.val j.val) :=
  wp_to_exists (column_wp ops pts k j hk2 hk64 hjk)

-- ============================================================================
-- 5. `fresh`, `unique` (`↔`), and `certify`
-- ============================================================================

private theorem fresh_loop_wp (pts : Slice (Bool × Std.I64)) (j : Std.Usize)
    (a : Bool × Std.I64) (i : Std.Usize)
    (hj : j.val < pts.val.length) (hi : i.val ≤ j.val)
    (hpref : ∀ h, h < i.val → ∀ (hl : h < pts.val.length), ¬ samePt (pts.val[h]'hl) a) :
    fresh_loop pts j a i ⦃ pass =>
      pass = true ↔ ∀ h, h < j.val → ∀ (hl : h < pts.val.length), ¬ samePt (pts.val[h]'hl) a ⦄ := by
  unfold fresh_loop
  rw [loop]
  by_cases hlt : i < j
  · have hilt : i.val < j.val := by scalar_tac
    have hbody : fresh_loop.body pts j a i ⦃ cf =>
        (cf = done false ∧ ∃ h, ∃ (_ : h < j.val), ∃ (hl : h < pts.val.length), samePt (pts.val[h]'hl) a) ∨
        (∃ i3, cf = cont i3 ∧ i3.val = i.val + 1 ∧
          ∀ h (hh : h < i3.val) (hl : h < pts.val.length), ¬ samePt (pts.val[h]'hl) a) ⦄ := by
      unfold fresh_loop.body
      rw [ite_eq_left hlt]
      have hilt_p : i.val < pts.length := by
        have : pts.length = pts.val.length := rfl
        omega
      apply WP.spec_bind (Slice.index_usize_spec pts i hilt_p); intro b hb
      rcases a with ⟨b1, i1⟩
      rcases b with ⟨b2, i2⟩
      change (if i1 = i2 then
        if b1 = b2 then ok (done false)
        else if i1 = 1#i64 then ok (done false)
        else if i1 = (-1)#i64 then ok (done false)
        else do let i3 ← i + 1#usize; ok (cont i3)
      else do let i3 ← i + 1#usize; ok (cont i3)) ⦃ _ ⦄
      have hi3_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hplen : pts.val.length ≤ Usize.max := by scalar_tac
        omega
      by_cases heqv : i1 = i2
      · rw [ite_eq_left heqv]
        by_cases heqb : b1 = b2
        · rw [ite_eq_left heqb, WP.spec_ok]
          left
          refine ⟨rfl, i.val, hilt, by omega, ?_⟩
          rw [← hb]; exact ⟨congrArg IScalar.val heqv.symm, Or.inl heqb.symm⟩
        · rw [ite_eq_right heqb]
          by_cases h1i : i1 = 1#i64
          · rw [ite_eq_left h1i, WP.spec_ok]
            left
            refine ⟨rfl, i.val, hilt, by omega, ?_⟩
            rw [← hb]
            have h1v : (1#i64 : Std.I64).val = 1 := by decide
            exact ⟨congrArg IScalar.val heqv.symm, Or.inr (Or.inl (by rw [← heqv, h1i, h1v]))⟩
          · rw [ite_eq_right h1i]
            by_cases hm1i : i1 = (-1)#i64
            · rw [ite_eq_left hm1i, WP.spec_ok]
              left
              refine ⟨rfl, i.val, hilt, by omega, ?_⟩
              rw [← hb]
              have hm1v : ((-1)#i64 : Std.I64).val = -1 := by decide
              exact ⟨congrArg IScalar.val heqv.symm, Or.inr (Or.inr (by rw [← heqv, hm1i, hm1v]))⟩
            · rw [ite_eq_right hm1i]
              apply WP.spec_bind (Usize.add_spec hi3_ok); intro i3 hi3
              rw [WP.spec_ok]
              have h1u : (1#usize : Std.Usize).val = 1 := by decide
              have hi3_val : i3.val = i.val + 1 := by omega
              right
              refine ⟨i3, rfl, hi3_val, fun h hh hl => ?_⟩
              by_cases hhi : h < i.val
              · exact hpref h hhi hl
              · have heq : h = i.val := by omega
                subst heq
                rw [← hb]
                intro ⟨_, hor⟩
                rcases hor with hbe | h1e | hm1e
                · exact heqb hbe.symm
                · apply h1i; apply IScalar.eq_of_val_eq
                  have h1v : (1#i64 : Std.I64).val = 1 := by decide
                  rw [heqv, h1e, h1v]
                · apply hm1i; apply IScalar.eq_of_val_eq
                  have hm1v : ((-1)#i64 : Std.I64).val = -1 := by decide
                  rw [heqv, hm1e, hm1v]
      · rw [ite_eq_right heqv]
        apply WP.spec_bind (Usize.add_spec hi3_ok); intro i3 hi3
        rw [WP.spec_ok]
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        have hi3_val : i3.val = i.val + 1 := by omega
        right
        refine ⟨i3, rfl, hi3_val, fun h hh hl => ?_⟩
        by_cases hhi : h < i.val
        · exact hpref h hhi hl
        · have heq : h = i.val := by omega
          subst heq
          rw [← hb]
          intro ⟨hve, _⟩
          exact heqv (IScalar.eq_of_val_eq hve.symm)
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, h, hhj, hl, hsame⟩ | ⟨i3, rfl, hi3_val, hpref1⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => absurd hsame (hall h hhj hl)⟩
    · have hdec : j.val - i3.val < j.val - i.val := by omega
      have ih := fresh_loop_wp pts j a i3 hj (by omega) hpref1
      unfold fresh_loop at ih
      exact ih
  · have hieq : i.val = j.val := by scalar_tac
    have hdone : fresh_loop.body pts j a i = ok (done true) := by
      unfold fresh_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hieq] at hpref
    exact ⟨fun _ => hpref, fun _ => rfl⟩
termination_by j.val - i.val

private theorem fresh_wp (pts : Slice (Bool × Std.I64)) (j : Std.Usize) (hj : j.val < pts.val.length) :
    fresh pts j ⦃ pass =>
      pass = true ↔ ∀ h, h < j.val → ∀ (hl : h < pts.val.length),
        ¬ samePt (pts.val[h]'hl) (pts.val[j.val]'hj) ⦄ := by
  unfold fresh
  apply WP.spec_bind (Slice.index_usize_spec pts j hj); intro a ha
  have h0 : (0#usize : Std.Usize).val = 0 := by decide
  rw [ha]
  exact fresh_loop_wp pts j (pts.val[j.val]'hj) 0#usize hj (by omega) (fun _ _hh _ => by omega)

private theorem unique_loop_wp (pts : Slice (Bool × Std.I64)) (j : Std.Usize)
    (hj : j.val ≤ pts.val.length) (hpref : distinctPts pts.val j.val) :
    unique_loop pts j ⦃ pass => pass = true ↔ distinctPts pts.val pts.val.length ⦄ := by
  unfold unique_loop
  rw [loop]
  by_cases hlt : j < Slice.len pts
  · have hjlt : j.val < pts.val.length := by scalar_tac
    have hbody : unique_loop.body pts j ⦃ cf =>
        (cf = done false ∧ ¬ distinctPts pts.val pts.val.length) ∨
        (∃ j1, cf = cont j1 ∧ j1.val = j.val + 1 ∧ distinctPts pts.val j1.val) ⦄ := by
      unfold unique_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (fresh_wp pts j hjlt); intro b hb
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        left
        refine ⟨trivial, fun hdist => ?_⟩
        have hbad : false = true := hb.mpr (fun h hh hl => hdist h j.val (by omega) hjlt hl hjlt hh)
        cases hbad
      | true =>
        simp only [ite_true]
        have hj1_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have hplen : pts.val.length ≤ Usize.max := by scalar_tac
          omega
        apply WP.spec_bind (Usize.add_spec hj1_ok); intro j1 hj1
        rw [WP.spec_ok]
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hj1_val : j1.val = j.val + 1 := by omega
        right
        refine ⟨j1, rfl, hj1_val, fun a b ha hb' hal hbl hab => ?_⟩
        by_cases hbj : b < j.val
        · exact hpref a b (by omega) hbj hal hbl hab
        · have hbeq : b = j.val := by omega
          subst hbeq
          exact hb.mp rfl a hab hal
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨j1, rfl, hj1_val, hpref1⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hd => absurd hd hnot⟩
    · have hdec : pts.val.length - j1.val < pts.val.length - j.val := by omega
      have ih := unique_loop_wp pts j1 (by omega) hpref1
      unfold unique_loop at ih
      exact ih
  · have hjeq : j.val = pts.val.length := by scalar_tac
    have hdone : unique_loop.body pts j = ok (done true) := by
      unfold unique_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hjeq] at hpref
    exact ⟨fun _ => hpref, fun _ => rfl⟩
termination_by pts.val.length - j.val

/-- Exact bidirectional specification of `column_check::unique`: pairwise projective distinctness. -/
theorem s5_unique_iff (pts : Slice (Bool × Std.I64)) :
    ∃ pass, unique pts = ok pass ∧ (pass = true ↔ distinctPts pts.val pts.val.length) :=
  wp_to_exists (by
    unfold unique
    have h0 : (0#usize : Std.Usize).val = 0 := by decide
    exact unique_loop_wp pts 0#usize (by omega) (fun _ _ ha _ _ _ _ => by omega))

private theorem certify_loop_wp (k : Std.U8) (pts : Slice (Bool × Std.I64))
    (ops : Slice (alloc.vec.Vec Std.U32)) (j : Std.Usize)
    (hk2 : 2 ≤ k.val) (hk64 : k.val ≤ 64) (hj : j.val ≤ k.val)
    (hpref : ∀ c, c < j.val → colOk ops.val pts.val k.val c) :
    certify_loop k pts ops j ⦃ pass =>
      pass = true → ∀ c, c < k.val → colOk ops.val pts.val k.val c ⦄ := by
  unfold certify_loop
  rw [loop]
  have hkcast : (UScalar.cast .Usize k).val = k.val := by scalar_tac
  by_cases hlt : j < UScalar.cast .Usize k
  · have hjlt : j.val < k.val := by
      have : j.val < (UScalar.cast .Usize k).val := by scalar_tac
      omega
    have hbody : certify_loop.body k pts ops j ⦃ cf =>
        cf = done false ∨
        ∃ j1, cf = cont j1 ∧ j1.val = j.val + 1 ∧
          ∀ c, c < j1.val → colOk ops.val pts.val k.val c ⦄ := by
      unfold certify_loop.body
      simp only [lift, bind_ok]
      rw [ite_eq_left hlt]
      apply WP.spec_bind (column_wp ops pts k j hk2 hk64 hjlt); intro o ho
      cases o with
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ite_true, WP.spec_ok]
        exact Or.inl trivial
      | some u =>
        cases u
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false]
        have hj1_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have : 64 ≤ Usize.max := by scalar_tac
          omega
        apply WP.spec_bind (Usize.add_spec hj1_ok); intro j1 hj1
        rw [WP.spec_ok]
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hj1_val : j1.val = j.val + 1 := by omega
        refine Or.inr ⟨j1, rfl, hj1_val, fun c hc => ?_⟩
        by_cases hcj : c < j.val
        · exact hpref c hcj
        · have hceq : c = j.val := by omega
          subst hceq
          exact ho rfl
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with rfl | ⟨j1, rfl, hj1_val, hpref1⟩
    · rw [WP.spec_ok]; simp
    · have hdec : k.val - j1.val < k.val - j.val := by omega
      have ih := certify_loop_wp k pts ops j1 hk2 hk64 (by omega) hpref1
      unfold certify_loop at ih
      exact ih
  · have hjeq : j.val = k.val := by
      have : ¬ j.val < (UScalar.cast .Usize k).val := by scalar_tac
      omega
    have hdone : certify_loop.body k pts ops j = ok (done true) := by
      unfold certify_loop.body; simp only [lift, bind_ok]; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    intro _ c hc
    exact hpref c (by omega)
termination_by k.val - j.val

/-- **Headline S5 Soundness & Totality of `column_check::certify`:**
    `certify` ALWAYS terminates cleanly without panicking, and whenever it returns `ok true`,
    the Toom-Cook table `(k, triple, pts, ops)` satisfies `colAdmissible k.val triple pts.val ops.val`! -/
theorem s5_column_check_certify_sound
    (k : Std.U8) (triple : Bool) (pts : Slice (Bool × Std.I64))
    (ops : Slice (alloc.vec.Vec Std.U32)) :
    ∃ pass, certify k triple pts ops = ok pass ∧
      (pass = true → colAdmissible k.val triple pts.val ops.val) :=
  wp_to_exists (by
    unfold certify
    by_cases hk2 : k < 2#u8
    · rw [ite_eq_left hk2, WP.spec_ok]; simp
    · rw [ite_eq_right hk2]
      have hk_ge2 : 2 ≤ k.val := by scalar_tac
      by_cases hk64 : k > 64#u8
      · rw [ite_eq_left hk64, WP.spec_ok]; simp
      · rw [ite_eq_right hk64]
        have hk_le64 : k.val ≤ 64 := by scalar_tac
        rw [cc_checkpoints_eq]
        obtain ⟨cnt, hcnt, hcnt_ge, _⟩ := ForShor2.ProductKernelBridge.s5_checkpoints_spec k triple
        rw [hcnt, bind_ok]
        by_cases hne_cnt : Slice.len pts != cnt
        · rw [ite_eq_left hne_cnt, WP.spec_ok]; simp
        · rw [ite_eq_right hne_cnt]
          have hpts_len : pts.val.length = if triple then 3 * k.val - 2 else 2 * k.val - 1 := by
            have : pts.val.length = cnt.val := by scalar_tac
            rw [this, hcnt_ge hk_ge2]
          obtain ⟨uok, huok, huok_iff⟩ := s5_unique_iff pts
          rw [huok, bind_ok]
          cases uok with
          | false =>
            simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; simp
          | true =>
            simp only [ite_true]
            have hdist : distinctPts pts.val pts.val.length := huok_iff.mp rfl
            have h0 : (0#usize : Std.Usize).val = 0 := by decide
            have hloop := certify_loop_wp k pts ops 0#usize hk_ge2 hk_le64 (by omega) (fun _ hc => by omega)
            refine WP.spec_mono hloop fun pass hpass => fun hp => ?_
            exact ⟨hk_ge2, hk_le64, hpts_len, hdist, hpass hp⟩)

/-- Negative-control refusal theorem: `column_check::certify` strictly returns `ok false`
    whenever `k ∉ [2, 64]`, checkpoint count mismatches, or projective points are not distinct. -/
theorem s5_column_check_certify_refuses_invalid
    (k : Std.U8) (triple : Bool) (pts : Slice (Bool × Std.I64))
    (ops : Slice (alloc.vec.Vec Std.U32))
    (hbad : k.val < 2 ∨ 64 < k.val ∨
      pts.val.length ≠ (if triple then 3 * k.val - 2 else 2 * k.val - 1) ∨
      ¬ distinctPts pts.val pts.val.length) :
    certify k triple pts ops = ok false := by
  obtain ⟨pass, hpass, hsound⟩ := s5_column_check_certify_sound k triple pts ops
  cases pass with
  | false => exact hpass
  | true =>
    exfalso
    have hadm := hsound rfl
    have hk_lo := hadm.1
    have hk_hi := hadm.2.1
    rcases hbad with h1 | h2 | h3 | h4
    · omega
    · omega
    · exact h3 hadm.2.2.1
    · exact h4 hadm.2.2.2.1

end ForShor2.ColumnCheckBridge
