import DesignFoldSpec

/-!
# Non-vacuity witnesses for the design-tree fold specification

Concrete positive and negative controls for `DesignFoldSpec.lean`, every one
evaluated by `decide` (no `native_decide`): the mixed 26-token tree of the
kernel's acceptance suite, its occurrence vector, the overlay/Par max-law tree,
the tight-window Par tree, the tree-node frame tree, and a malformed slice.
-/

namespace ForShor.Lowering.Tree.Kernel

/-- The mixed tree: Seq(4) over Repeat(3)[node0], Ctrl[node1], TreeNode(radix 2,
frame 0)[node2, node3, node3, node3], Adj[node4]. -/
def mixedTokens : List Nat :=
  [1,4, 5,3,0, 0,0, 3,1, 0,1, 6,2,0,0, 0,2, 0,3, 0,3, 0,3, 4, 0,4]

/-- The five node cost rows: `(t_num, toffoli, peak, live)`. -/
def mixedCosts : List NC :=
  [⟨6000,100,50,20⟩, ⟨84,3,8,4⟩, ⟨0,40,41,41⟩, ⟨2,0,5,5⟩, ⟨123,5,9,9⟩]

/-- Positive control: the mixed tree prices to the kernel's acceptance vector,
with the T count rounded up once at the root (`t_den = 6`). -/
theorem nv_mixed_tree_exact :
    specFold mixedTokens mixedCosts 6 = some ⟨18213, 3036, 348, 50, 41⟩ := by decide

/-- Positive control: occurrences are the product of the enclosing repeat counts,
summed over occurrences. -/
theorem nv_mixed_occurrences :
    (List.range 5).map (fun j => specOcc 5 mixedTokens j) = [3, 1, 1, 3, 1] := by decide

/-- Positive control (R5): Overlay is the identity and Par takes the MAX law —
`peak = max (50 + 4) (8 + 20) = 54`, `live = 20 + 4 = 24`. -/
theorem nv_overlay_identity_par_max_law :
    specFold [2,2, 0,0, 9,0,0, 0,1] mixedCosts 6 = some ⟨6084, 1014, 103, 54, 24⟩ := by decide

/-- Positive control (R5): with both children tight (`live = peak`) the Par law is
the plain sum of peaks, `41 + 5 = 46`. -/
theorem nv_par_sum_when_tight :
    specFold [2,2, 0,2, 0,3] mixedCosts 6 = some ⟨2, 1, 40, 46, 46⟩ := by decide

/-- Positive control (R3): a tree node adds its frame to both widths —
`peak = max 41 5 + 7 = 48`, `live = 41 + 7 = 48`. -/
theorem nv_treenode_frame :
    specFold [6,2,7,0, 0,2, 0,3, 0,3, 0,3] mixedCosts 6 = some ⟨6, 1, 40, 48, 48⟩ := by decide

/-- Negative control: a sequence that declares two children and carries one is
malformed — it is not one tree, and it has no price. -/
theorem nv_malformed_sequence :
    ¬ grammarOne 5 [1,2, 0,0] ∧ specFold [1,2, 0,0] mixedCosts 6 = none := by
  refine ⟨?_, by decide⟩
  simp only [grammarOne]
  decide

end ForShor.Lowering.Tree.Kernel
