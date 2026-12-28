import DesignFoldCore

/-!
# The design-tree fold: Lean specification mirror (`DesignFoldSpec.lean`)

A Lean 4 mirror of the specification layer of the Verus kernel
`crates/kernel/design_fold` (`src/grammar.rs`): the preorder token grammar, the
composition law (Par max law, tree-node frame, repeat multiplier), the fold, the
single root-level rounding, and the occurrence count.

The mirror is written over the types of the Charon/Aeneas extraction
`DesignFoldCore.lean` (`design_fold.NodeCost`, `design_fold.FoldOut`,
`design_fold.fold`, `design_fold.occurrences`), and the reading functions
`ofTokens`, `ofCosts`, `ofOut` carry the extraction's machine values into it.

The parser-shaped grammar here is intended to agree with the Verus predicate
`grammar::one`; that equivalence is not yet proved, so `grammarOne` is this
file's own reading of the token grammar, not a restatement of `grammar::one`.

What this file proves: the connector laws, as laws of the composition the fold
performs. The equivalence theorems between `design_fold.fold` and `specFold`
are not in this file; nothing here is stated about the extracted loop.

Compiled with `-DwarningAsError=true`; zero `sorry`, zero `native_decide`;
axioms `propext`, `Classical.choice`, `Quot.sound` only.
-/

namespace ForShor.Lowering.Tree.Kernel

open Aeneas Aeneas.Std Result design_fold

/-! ### Token grammar (mirror of `grammar::{hdr_len, arity, pair64, aux, header, one, forest}`) -/

/-- Tokens of the header at `i`, the tag included (`grammar::hdr_len`). -/
def hdrLen (t : List Nat) (i : Nat) : Nat :=
  match t[i]? with
  | some 4 => 1
  | some 5 => 3
  | some 7 => 3
  | some 9 => 3
  | some 6 => 4
  | _      => 2

/-- Children the header at `i` declares (`grammar::arity`). -/
def arity (t : List Nat) (i : Nat) : Nat :=
  match t[i]? with
  | some 0 => 0
  | some 1 => (t[i+1]?).getD 0
  | some 2 => (t[i+1]?).getD 0
  | some 6 => 2 * (t[i+1]?).getD 0
  | _      => 1

/-- A `u64` payload carried as two tokens, low half first (`grammar::pair64`). -/
def pair64 (t : List Nat) (lo : Nat) : Nat :=
  (t[lo]?).getD 0 + (t[lo+1]?).getD 0 * 4294967296

/-- Repeat count of `Repeat`/`WindowStep`, frame of `TreeNode`, else 0 (`grammar::aux`). -/
def aux (t : List Nat) (i : Nat) : Nat :=
  match t[i]? with
  | some 5 => pair64 t (i+1)
  | some 7 => pair64 t (i+1)
  | some 6 => pair64 t (i+2)
  | _      => 0

/-- One well-formed header at `i` against a cost table of `n` nodes (`grammar::header`). -/
def header (n : Nat) (t : List Nat) (i : Nat) : Prop :=
  ∃ tag, t[i]? = some tag ∧ tag ≤ 9 ∧ i + hdrLen t i ≤ t.length ∧
    (tag = 0 → (t[i+1]?).getD 0 < n) ∧
    (tag = 1 ∨ tag = 2 ∨ tag = 3 → 1 ≤ (t[i+1]?).getD 0) ∧
    ((tag = 5 ∨ tag = 7) → 1 ≤ aux t i) ∧
    (tag = 6 → 2 ≤ (t[i+1]?).getD 0)

/-! ### The composition law (mirror of `grammar::{combine, finish}`) -/

/-- The five totals a subtree carries (`grammar::Cost4`); `dep` is connector nesting. -/
structure C4 where
  t_num : Nat
  toffoli : Nat
  peak : Nat
  live : Nat
  dep : Nat
  deriving DecidableEq, Repr

def C4.zero : C4 := ⟨0, 0, 0, 0, 0⟩

/-- Fold one finished child into an open connector (`grammar::combine`); tag 2 is the Par MAX law. -/
def combine (tag : Nat) (a v : C4) : C4 :=
  if tag = 2 then
    { t_num := a.t_num + v.t_num, toffoli := a.toffoli + v.toffoli,
      peak := max (a.peak + v.live) (v.peak + a.live), live := a.live + v.live,
      dep := max a.dep v.dep }
  else
    { t_num := a.t_num + v.t_num, toffoli := a.toffoli + v.toffoli,
      peak := max a.peak v.peak, live := max a.live v.live, dep := max a.dep v.dep }

/-- Close an open connector over the children it read (`grammar::finish`). -/
def finish (tag : Nat) (x : Nat) (a : C4) : C4 :=
  if tag = 5 ∨ tag = 7 then
    { a with t_num := a.t_num * x, toffoli := a.toffoli * x, dep := a.dep + 1 }
  else if tag = 6 then
    { a with peak := a.peak + x, live := a.live + x, dep := a.dep + 1 }
  else
    { a with dep := a.dep + 1 }

/-- A node's cost row, as the spec reads it (`design_fold::NodeCost` without the machine types). -/
structure NC where
  t_num : Nat
  toffoli : Nat
  peak : Nat
  live : Nat
  deriving DecidableEq, Repr

def NC.leaf (c : List NC) (idx : Nat) : C4 :=
  match c[idx]? with
  | some r => ⟨r.t_num, r.toffoli, r.peak, r.live, 0⟩
  | none   => C4.zero

/-! ### The fold itself, as a parser returning the cost and the end index -/

mutual

/-- Cost of exactly one tree starting at `i`, and the index just past it. -/
def treeCost (n : Nat) (t : List Nat) (c : List NC) : (i : Nat) → (fuel : Nat) → Option (C4 × Nat)
  | _, 0 => none
  | i, fuel + 1 => do
    let tag ← t[i]?
    if tag > 9 then none
    else if i + hdrLen t i > t.length then none
    else if tag = 0 then
      let idx := (t[i+1]?).getD 0
      if idx < n then some (NC.leaf c idx, i + 2) else none
    else
      if (tag = 1 ∨ tag = 2 ∨ tag = 3) ∧ (t[i+1]?).getD 0 = 0 then none
      else if (tag = 5 ∨ tag = 7) ∧ aux t i = 0 then none
      else if tag = 6 ∧ (t[i+1]?).getD 0 < 2 then none
      else do
        let (acc, j) ← forestCost n t c (i + hdrLen t i) (arity t i) tag C4.zero fuel
        some (finish tag (aux t i) acc, j)

/-- Cost of `count` consecutive trees from `i`, folded left into `acc` under connector `tag`. -/
def forestCost (n : Nat) (t : List Nat) (c : List NC) :
    (i count tag : Nat) → (acc : C4) → (fuel : Nat) → Option (C4 × Nat)
  | i, 0, _, acc, _ => some (acc, i)
  | _, _, _, _, 0 => none
  | i, count + 1, tag, acc, fuel + 1 => do
    let (v, j) ← treeCost n t c i fuel
    forestCost n t c j count tag (combine tag acc v) fuel

end

/-- Fuel for the parsers: each nesting level spends two units (one tree call, one forest call),
and a one-token header (Adj) nests with one token, so `2 * length + 2` covers every tree. -/
def fuelFor (t : List Nat) : Nat := 2 * t.length + 2

/-! ### Structural validity, independent of the cost values -/

mutual

/-- Index just past exactly one well-formed tree starting at `i` (`grammar::one`). -/
def parseTree (n : Nat) (t : List Nat) : (i fuel : Nat) → Option Nat
  | _, 0 => none
  | i, fuel + 1 => do
    let tag ← t[i]?
    if tag > 9 then none
    else if i + hdrLen t i > t.length then none
    else if tag = 0 then
      (if (t[i+1]?).getD 0 < n then some (i + 2) else none)
    else if (tag = 1 ∨ tag = 2 ∨ tag = 3) ∧ (t[i+1]?).getD 0 = 0 then none
    else if (tag = 5 ∨ tag = 7) ∧ aux t i = 0 then none
    else if tag = 6 ∧ (t[i+1]?).getD 0 < 2 then none
    else parseForest n t (i + hdrLen t i) (arity t i) fuel

/-- Index just past `count` consecutive well-formed trees (`grammar::forest`). -/
def parseForest (n : Nat) (t : List Nat) : (i count fuel : Nat) → Option Nat
  | i, 0, _ => some i
  | _, _, 0 => none
  | i, count + 1, fuel + 1 => do
    let j ← parseTree n t i fuel
    parseForest n t j count fuel

end

/-- The whole slice is exactly one tree, with no tokens left over. -/
def grammarOne (n : Nat) (t : List Nat) : Prop :=
  parseTree n t 0 (fuelFor t) = some t.length

/-- Connector nesting of the whole slice, `0` when it is not one tree. -/
def treeDepth (n : Nat) (t : List Nat) (c : List NC) : Nat :=
  match treeCost n t c 0 (fuelFor t) with
  | some (v, _) => v.dep
  | none        => 0

/-- `a / d` rounded up (`grammar::ceil_div`), as a rational ceiling. -/
def ceilDiv (a d : Nat) : Nat := if a % d = 0 then a / d else a / d + 1

/-- What `fold` reports (`grammar::FoldSpec`). -/
structure FSpec where
  t_num : Nat
  t_ceil : Nat
  toffoli : Nat
  peak : Nat
  live : Nat
  deriving DecidableEq, Repr

/-- Every total lands inside the machine types (`grammar::fits`). -/
def fits (v : C4) : Prop :=
  v.t_num ≤ 2 ^ 128 - 1 ∧ v.toffoli ≤ 2 ^ 128 - 1 ∧ v.peak ≤ 2 ^ 64 - 1 ∧ v.live ≤ 2 ^ 64 - 1

instance (v : C4) : Decidable (fits v) := by unfold fits; infer_instance

/-- The specification `fold` meets (`grammar::spec_fold`): `none` when the slice is not one tree
or when a total does not fit the machine types. -/
def specFold (t : List Nat) (c : List NC) (den : Nat) : Option FSpec :=
  match treeCost c.length t c 0 (fuelFor t) with
  | none => none
  | some (v, e) =>
    if e = t.length ∧ fits v then
      some ⟨v.t_num, ceilDiv v.t_num den, v.toffoli, v.peak, v.live⟩
    else none

/-- Node `j` counted once per occurrence, weighted by the enclosing repeats (`grammar::spec_occ`). -/
def indicator (n j : Nat) : List NC :=
  (List.range n).map (fun i => ⟨if i = j then 1 else 0, 0, 0, 0⟩)

def specOcc (n : Nat) (t : List Nat) (j : Nat) : Nat :=
  match treeCost n t (indicator n j) 0 (fuelFor t) with
  | some (v, _) => v.t_num
  | none        => 0

/-! ### Reading the extraction's machine values as spec values -/

def ofTokens (s : Slice Std.U32) : List Nat := s.val.map (·.val)
def ofCosts (s : Slice NodeCost) : List NC :=
  s.val.map (fun r => ⟨r.t_num.val, r.toffoli.val, r.peak.val, r.live.val⟩)
def ofOut (o : FoldOut) : FSpec :=
  ⟨o.t_num.val, o.t_ceil.val, o.toffoli.val, o.peak.val, o.live.val⟩

/-! ### The connector laws -/


/-- The Par max law, on the composition law the fold uses. -/
theorem spec_par_peak_max (a b : C4) :
    (combine 2 a b).peak = max (a.peak + b.live) (b.peak + a.live) ∧
    (combine 2 a b).live = a.live + b.live ∧
    (combine 2 a b).t_num = a.t_num + b.t_num ∧
    (combine 2 a b).toffoli = a.toffoli + b.toffoli := by
  simp [combine]

/-- Seq (tag 1) and every non-Par connector take the max of peaks and of live widths. -/
theorem spec_seq_peak_max (tag : Nat) (h : tag ≠ 2) (a b : C4) :
    (combine tag a b).peak = max a.peak b.peak ∧
    (combine tag a b).live = max a.live b.live := by
  simp [combine, h]

/-- The identity connectors: Ctrl, Adj, Module and Overlay are the identity on all four fields. -/
theorem spec_overlay_identity (tag x : Nat) (h3 : tag = 3 ∨ tag = 4 ∨ tag = 8 ∨ tag = 9) (a : C4) :
    (finish tag x a).t_num = a.t_num ∧ (finish tag x a).toffoli = a.toffoli ∧
    (finish tag x a).peak = a.peak ∧ (finish tag x a).live = a.live := by
  rcases h3 with h | h | h | h <;> subst h <;> simp [finish]

/-- The tree-node frame: a tree node adds its frame to the peak and to the live width. -/
theorem spec_treenode_peak (x : Nat) (a : C4) :
    (finish 6 x a).peak = a.peak + x ∧ (finish 6 x a).live = a.live + x ∧
    (finish 6 x a).t_num = a.t_num ∧ (finish 6 x a).toffoli = a.toffoli := by
  simp [finish]


end ForShor.Lowering.Tree.Kernel
