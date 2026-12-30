import DesignFoldBridge

namespace NVWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result design_fold ForShor.Lowering.Tree.Kernel

private theorem usize_max_ge_100 : 100 ≤ Usize.max := by scalar_tac

def mkTokSlice (l : List Std.U32) (h : l.length ≤ 100 := by decide) : Slice Std.U32 :=
  Slice.from l (le_trans h usize_max_ge_100)

@[simp] theorem mkTokSlice_val (l : List Std.U32) (h : l.length ≤ 100) :
    (mkTokSlice l h).val = l :=
  Slice.from_val l _

def mkCostSlice (l : List NodeCost) (h : l.length ≤ 100 := by decide) : Slice NodeCost :=
  Slice.from l (le_trans h usize_max_ge_100)

@[simp] theorem mkCostSlice_val (l : List NodeCost) (h : l.length ≤ 100) :
    (mkCostSlice l h).val = l :=
  Slice.from_val l _

def mixedCostsU : List NodeCost :=
  [ { t_num := 6000#u128, toffoli := 100#u128, peak := 50#u64, live := 20#u64 },
    { t_num := 84#u128, toffoli := 3#u128, peak := 8#u64, live := 4#u64 },
    { t_num := 0#u128, toffoli := 40#u128, peak := 41#u64, live := 41#u64 },
    { t_num := 2#u128, toffoli := 0#u128, peak := 5#u64, live := 5#u64 },
    { t_num := 123#u128, toffoli := 5#u128, peak := 9#u64, live := 9#u64 } ]

def sMixedCosts : Slice NodeCost := mkCostSlice mixedCostsU (by decide)

theorem sMixedCosts_len : sMixedCosts.val.length = 5 := by
  simp [sMixedCosts, mixedCostsU]

theorem ofCosts_sMixedCosts : ofCosts sMixedCosts =
    [⟨6000,100,50,20⟩, ⟨84,3,8,4⟩, ⟨0,40,41,41⟩, ⟨2,0,5,5⟩, ⟨123,5,9,9⟩] := by
  simp [ofCosts, sMixedCosts, mixedCostsU]

def sMixedTokens : Slice Std.U32 :=
  mkTokSlice [1#u32,4#u32, 5#u32,3#u32,0#u32, 0#u32,0#u32, 3#u32,1#u32, 0#u32,1#u32,
              6#u32,4#u32,0#u32,0#u32, 0#u32,2#u32, 0#u32,3#u32, 0#u32,3#u32, 0#u32,3#u32,
              4#u32, 0#u32,4#u32] (by decide)

theorem ofTokens_sMixedTokens : ofTokens sMixedTokens =
    [1,4, 5,3,0, 0,0, 3,1, 0,1, 6,4,0,0, 0,2, 0,3, 0,3, 0,3, 4, 0,4] := by
  simp [ofTokens, sMixedTokens]

def outMixed : FoldOut :=
  { t_num := 18213#u128, t_ceil := 3036#u128, toffoli := 348#u128, peak := 50#u64, live := 41#u64 }

/-- 1. Positive control: the 26-token mixed tree folded by `design_fold.fold` produces `outMixed`
    and satisfies `fold_ceil_once`. -/
theorem witness_mixed_tree_fold :
    design_fold.fold sMixedTokens sMixedCosts 6#u128 = ok (.Ok outMixed) ∧
    outMixed.t_ceil.val = ceilDiv outMixed.t_num.val (6#u128 : Std.U128).val ∧
    outMixed.t_num.val ≤ (6#u128 : Std.U128).val * outMixed.t_ceil.val ∧
    (6#u128 : Std.U128).val * outMixed.t_ceil.val < outMixed.t_num.val + (6#u128 : Std.U128).val := by
  have hok : design_fold.fold sMixedTokens sMixedCosts 6#u128 = ok (.Ok outMixed) := by
    rw [fold_ok_iff_spec sMixedTokens sMixedCosts 6#u128 (by decide) outMixed]
    rw [sMixedCosts_len, ofTokens_sMixedTokens, ofCosts_sMixedCosts]
    have h6 : (6#u128 : Std.U128).val = 6 := by decide
    have hout : ofOut outMixed = ⟨18213, 3036, 348, 50, 41⟩ := by
      unfold ofOut outMixed; decide +kernel
    rw [h6, hout]
    unfold grammarOne
    decide +kernel
  have hceil := fold_ceil_once sMixedTokens sMixedCosts 6#u128 (by decide) outMixed hok
  exact ⟨hok, hceil⟩

def sParOverlayTokens : Slice Std.U32 :=
  mkTokSlice [2#u32,2#u32, 0#u32,0#u32, 9#u32,0#u32,0#u32, 0#u32,1#u32] (by decide)

def outParOverlay : FoldOut :=
  { t_num := 6084#u128, t_ceil := 1014#u128, toffoli := 103#u128, peak := 54#u64, live := 24#u64 }

/-- 2. Positive control: Overlay + Par max-law vector on `design_fold.fold`. -/
theorem witness_overlay_par_fold :
    design_fold.fold sParOverlayTokens sMixedCosts 6#u128 = ok (.Ok outParOverlay) := by
  rw [fold_ok_iff_spec sParOverlayTokens sMixedCosts 6#u128 (by decide) outParOverlay]
  have htok : ofTokens sParOverlayTokens = [2,2, 0,0, 9,0,0, 0,1] := by
    simp [ofTokens, sParOverlayTokens]
  have h6 : (6#u128 : Std.U128).val = 6 := by decide
  have hout : ofOut outParOverlay = ⟨6084, 1014, 103, 54, 24⟩ := by
    unfold ofOut outParOverlay; decide +kernel
  rw [sMixedCosts_len, htok, ofCosts_sMixedCosts, h6, hout]
  unfold grammarOne
  decide +kernel

def sTreeNodeTokens : Slice Std.U32 :=
  mkTokSlice [6#u32,4#u32,7#u32,0#u32, 0#u32,2#u32, 0#u32,3#u32, 0#u32,3#u32, 0#u32,3#u32] (by decide)

def outTreeNode : FoldOut :=
  { t_num := 6#u128, t_ceil := 1#u128, toffoli := 40#u128, peak := 48#u64, live := 48#u64 }

/-- 3. Positive control: TreeNode with arity 4 and frame 7 on `design_fold.fold`. -/
theorem witness_treenode_fold :
    design_fold.fold sTreeNodeTokens sMixedCosts 6#u128 = ok (.Ok outTreeNode) := by
  rw [fold_ok_iff_spec sTreeNodeTokens sMixedCosts 6#u128 (by decide) outTreeNode]
  have htok : ofTokens sTreeNodeTokens = [6,4,7,0, 0,2, 0,3, 0,3, 0,3] := by
    simp [ofTokens, sTreeNodeTokens]
  have h6 : (6#u128 : Std.U128).val = 6 := by decide
  have hout : ofOut outTreeNode = ⟨6, 1, 40, 48, 48⟩ := by
    unfold ofOut outTreeNode; decide +kernel
  rw [sMixedCosts_len, htok, ofCosts_sMixedCosts, h6, hout]
  unfold grammarOne
  decide +kernel

def sMalformedTokens : Slice Std.U32 :=
  mkTokSlice [1#u32,2#u32, 0#u32,0#u32] (by decide)

/-- 4. Negative control: Malformed sequence `[1, 2, 0, 0]` is rejected by `design_fold.fold`. -/
theorem witness_malformed_err :
    ∃ e : FoldError, design_fold.fold sMalformedTokens sMixedCosts 6#u128 = ok (.Err e) := by
  rw [fold_err_iff sMalformedTokens sMixedCosts 6#u128 (by decide)]
  have htok : ofTokens sMalformedTokens = [1, 2, 0, 0] := by
    simp [ofTokens, sMalformedTokens]
  rw [sMixedCosts_len, htok]
  rintro ⟨hg, _, _⟩
  unfold grammarOne at hg
  revert hg
  decide +kernel

end NVWitness
