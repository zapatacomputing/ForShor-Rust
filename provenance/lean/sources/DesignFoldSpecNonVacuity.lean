import DesignFoldSpec

/-!
# Non-vacuity witnesses for the design-tree fold specification

Concrete positive and negative controls for `DesignFoldSpec.lean`, every one
evaluated by `decide` (no `native_decide`): the mixed 26-token tree of the
kernel's acceptance suite, its occurrence vector, the overlay/Par max-law tree,
the tight-window Par tree, the tree-node frame tree, nested one-token (Adj)
headers, the remaining acceptance vectors (headroom and overflow, the occurrence
scaling vector, the depth boundary at 256 nested connectors), and every malformed
vector of the acceptance suite.
-/

namespace ForShor.Lowering.Tree.Kernel

/-- The mixed tree: Seq(4) over Repeat(3)[node0], Ctrl[node1], TreeNode(arity 4,
frame 0)[node2, node3, node3, node3], Adj[node4]. -/
def mixedTokens : List Nat :=
  [1,4, 5,3,0, 0,0, 3,1, 0,1, 6,4,0,0, 0,2, 0,3, 0,3, 0,3, 4, 0,4]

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

/-- Positive control (fixed vector): Overlay is the identity and Par takes the MAX law —
`peak = max (50 + 4) (8 + 20) = 54`, `live = 20 + 4 = 24`. -/
theorem nv_overlay_identity_par_max_law :
    specFold [2,2, 0,0, 9,0,0, 0,1] mixedCosts 6 = some ⟨6084, 1014, 103, 54, 24⟩ := by decide

/-- Positive control (fixed vector): with both children tight (`live = peak`) the Par law is
the plain sum of peaks, `41 + 5 = 46`. -/
theorem nv_par_sum_when_tight :
    specFold [2,2, 0,2, 0,3] mixedCosts 6 = some ⟨2, 1, 40, 46, 46⟩ := by decide

/-- Positive control (tree-node frame): a tree node adds its frame to both widths —
`peak = max 41 5 + 7 = 48`, `live = 41 + 7 = 48`. -/
theorem nv_treenode_frame :
    specFold [6,4,7,0, 0,2, 0,3, 0,3, 0,3] mixedCosts 6 = some ⟨6, 1, 40, 48, 48⟩ := by decide

/-- Negative control: a sequence that declares two children and carries one is
malformed — it is not one tree, and it has no price. -/
theorem nv_malformed_sequence :
    ¬ grammarOne 5 [1,2, 0,0] ∧ specFold [1,2, 0,0] mixedCosts 6 = none := by
  refine ⟨?_, by decide⟩
  simp only [grammarOne]
  decide

/-- Positive controls: nested one-token headers. Each Adj level costs one token
but two parser steps, so these pin the fuel bound. -/
theorem nv_nested_adj :
    grammarOne 1 [4,4,0,0] ∧ grammarOne 1 [4,4,4,0,0] ∧ grammarOne 2 [3,1,4,4,0,0] ∧
    grammarOne 1 [4,4,4,4,4,4,4,4,0,0] := by
  simp only [grammarOne]; decide

/-- `k` nested sequences of arity one around node 0. -/
def deepSeq (k : Nat) : List Nat := (List.replicate k [1, 1]).flatten ++ [0, 0]

/-- Positive controls: the remaining acceptance vectors of the kernel's
`tests/fold.rs` and two more shapes — a sequence of three leaves, a Module over
a Ctrl over a leaf, and the Repeat(3) over Par(node 0, WindowStep(5)(node 0))
occurrence vector (`3 * (1 + 5) = 18`). -/
theorem nv_kernel_vectors :
    specFold [1,3, 0,0, 0,1, 0,2] mixedCosts 6 = some ⟨6084, 1014, 143, 50, 41⟩ ∧
    specFold [8,7, 3,2, 0,4] mixedCosts 6 = some ⟨123, 21, 5, 9, 9⟩ ∧
    (List.range 5).map (fun j => specOcc 5 [5,3,0, 2,2, 0,0, 7,5,0, 0,0] j) = [18, 0, 0, 0, 0] := by
  decide

/-- Headroom: a 32768-round repeat over `t_num = 2^100` fits; over `2^120` it
does not, and the specification has no price for it. -/
theorem nv_headroom_and_overflow :
    (specFold [5, 32768, 0, 0, 0] [⟨2 ^ 100, 1, 1, 1⟩] 1).isSome = true ∧
    specFold [5, 32768, 0, 0, 0] [⟨2 ^ 120, 1, 1, 1⟩] 1 = none := by
  decide

/-- Negative controls: every malformed vector of the kernel's acceptance suite. -/
theorem nv_malformed_vectors :
    [[], [1,2,0,0], [0,9], [5,0,0,0,0], [0,0,0,0], [6,1,0,0,0,0], [6,3,0,0,0,0,0,0], [9,0,0], [2,0]].all
      (fun t => (specFold t mixedCosts 1).isNone) = true := by
  decide

set_option maxRecDepth 100000 in
/-- The depth bound counts connectors: 256 nested sequences have depth 256, 257
have depth 257 (the fold refuses the second as too deep). -/
theorem nv_depth_boundary :
    treeDepth 5 (deepSeq 256) mixedCosts = 256 ∧ treeDepth 5 (deepSeq 257) mixedCosts = 257 := by
  decide +kernel

/-- Positive control: a tree node's arity is its declared child count and may be
odd — arity 5 over five leaves, frame 3: `peak = max 50 8 41 5 9 + 3 = 53`,
`live = max 20 4 41 5 9 + 3 = 44`. -/
theorem nv_treenode_odd_arity :
    specFold [6,5,3,0, 0,0, 0,1, 0,2, 0,3, 0,4] mixedCosts 6 = some ⟨6209, 1035, 148, 53, 44⟩ := by
  decide

end ForShor.Lowering.Tree.Kernel
