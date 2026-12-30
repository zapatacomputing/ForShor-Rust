import DesignFoldSpec
import Mathlib.Tactic

namespace ForShor.Lowering.Tree.Kernel

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Aeneas Aeneas.Std Result design_fold

/-! ### Fuel-free parse relations -/

/-- `Tr n t c i v j`: a tree at `i` costs `v` and ends at `j` (for some fuel). -/
def sf_Tr (n : Nat) (t : List Nat) (c : List NC) (i : Nat) (v : C4) (j : Nat) : Prop :=
  ∃ F, treeCost n t c i F = some (v, j)

/-- `Fo n t c i k tag acc v j`: `k` consecutive trees from `i`, folded into `acc`. -/
def sf_Fo (n : Nat) (t : List Nat) (c : List NC) (i k tag : Nat) (acc : C4) (v : C4) (j : Nat) :
    Prop :=
  ∃ F, forestCost n t c i k tag acc F = some (v, j)

/-! ### N1: fuel monotonicity -/

section N1
variable {n : Nat} {t : List Nat} {c : List NC}

private theorem sf_N1_both_mono (F : Nat) :
    (∀ (i F' : Nat) (r : C4 × Nat),
      treeCost n t c i F = some r → F ≤ F' → treeCost n t c i F' = some r) ∧
    (∀ (i k tag : Nat) (acc : C4) (F' : Nat) (r : C4 × Nat),
      forestCost n t c i k tag acc F = some r → F ≤ F' →
      forestCost n t c i k tag acc F' = some r) := by
  induction F with
  | zero =>
    constructor
    · intro _ _ _ h _; nomatch h
    · intro i k tag acc F' r h _
      cases k with
      | zero =>
        simp only [forestCost] at h ⊢
        exact h
      | succ k' => nomatch h
  | succ F ih =>
    refine ⟨?_, ?_⟩
    · intro i F' r h hF
      cases F' with
      | zero => omega
      | succ F'' =>
        have hle : F ≤ F'' := by omega
        unfold treeCost at h ⊢
        cases hti : t[i]? with
        | none => rw [hti] at h; nomatch h
        | some tag =>
          rw [hti] at h
          dsimp only [Bind.bind, Option.bind] at h ⊢
          split_ifs at h ⊢
          · exact h
          · cases hfo : forestCost n t c (i + hdrLen t i) (arity t i) tag C4.zero F with
            | none => rw [hfo] at h; nomatch h
            | some p =>
              rw [hfo] at h
              rw [ih.2 _ _ _ _ _ _ hfo hle]
              exact h
    · intro i k tag acc F' r h hF
      cases k with
      | zero =>
        simp only [forestCost] at h ⊢
        exact h
      | succ k' =>
        cases F' with
        | zero => omega
        | succ F'' =>
          have hle : F ≤ F'' := by omega
          unfold forestCost at h ⊢
          dsimp only [Bind.bind, Option.bind] at h ⊢
          cases htr : treeCost n t c i F with
          | none => rw [htr] at h; nomatch h
          | some p =>
            rw [htr] at h
            rw [ih.1 _ _ _ htr hle]
            exact ih.2 _ _ _ _ _ _ h hle

theorem sf_N1_treeCost_mono {i F F' : Nat} {r : C4 × Nat}
    (h : treeCost n t c i F = some r) (hF : F ≤ F') : treeCost n t c i F' = some r :=
  (sf_N1_both_mono F).1 i F' r h hF

theorem sf_N1_forestCost_mono {i k tag : Nat} {acc : C4} {F F' : Nat} {r : C4 × Nat}
    (h : forestCost n t c i k tag acc F = some r) (hF : F ≤ F') :
    forestCost n t c i k tag acc F' = some r :=
  (sf_N1_both_mono F).2 i k tag acc F' r h hF

end N1

/-! ### N2: `Tr`/`Fo` calculus -/

section N2
variable {n : Nat} {t : List Nat} {c : List NC}

theorem sf_N2_Tr_leaf {i : Nat} {v : C4} {j : Nat} (h0 : t[i]? = some 0) :
    sf_Tr n t c i v j ↔
      header n t i ∧ v = NC.leaf c ((t[i+1]?).getD 0) ∧ j = i + 2 := by
  constructor
  · rintro ⟨F, hF⟩
    cases F with
    | zero => nomatch hF
    | succ F =>
      unfold treeCost at hF
      rw [h0] at hF
      dsimp only [Bind.bind, Option.bind] at hF
      rw [ite_eq_left rfl] at hF
      split_ifs at hF with h1 h2 h4
      injection hF with hpair
      have hv : v = NC.leaf c ((t[i+1]?).getD 0) := (Prod.ext_iff.mp hpair).1.symm
      have hj : j = i + 2 := (Prod.ext_iff.mp hpair).2.symm
      refine ⟨⟨0, h0, by omega, by omega, fun _ => h4, ?_, ?_, ?_⟩, hv, hj⟩
      · rintro (h | h | h) <;> omega
      · rintro (h | h) <;> omega
      · intro h; omega
  · rintro ⟨⟨tag, hti, htag9, hlen, hidx, _, _, _⟩, rfl, rfl⟩
    have htag0 : tag = 0 := Option.some.inj (hti.symm.trans h0)
    subst htag0
    refine ⟨1, ?_⟩
    unfold treeCost
    rw [h0]
    dsimp only [Bind.bind, Option.bind]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (hidx rfl)]

theorem sf_N2_Tr_node {i : Nat} {v : C4} {j tag : Nat} (htag : t[i]? = some tag) (h0 : tag ≠ 0) :
    sf_Tr n t c i v j ↔
      header n t i ∧ ∃ acc, sf_Fo n t c (i + hdrLen t i) (arity t i) tag C4.zero acc j ∧
        v = finish tag (aux t i) acc := by
  constructor
  · rintro ⟨F, hF⟩
    cases F with
    | zero => nomatch hF
    | succ F =>
      unfold treeCost at hF
      rw [htag] at hF
      dsimp only [Bind.bind, Option.bind] at hF
      rw [ite_eq_right h0] at hF
      split_ifs at hF with h1 h2 h3 h4 h5
      cases hfo : forestCost n t c (i + hdrLen t i) (arity t i) tag C4.zero F with
      | none => rw [hfo] at hF; nomatch hF
      | some p =>
        rw [hfo] at hF
        injection hF with hpair
        have hv : v = finish tag (aux t i) p.1 := (Prod.ext_iff.mp hpair).1.symm
        have hj : j = p.2 := (Prod.ext_iff.mp hpair).2.symm
        subst hj
        refine ⟨⟨tag, htag, by omega, by omega, fun h => absurd h h0, ?_, ?_, ?_⟩,
          p.1, ⟨F, hfo⟩, hv⟩
        · intro h123; by_contra hle; exact h3 ⟨h123, by omega⟩
        · intro h57; by_contra hle; exact h4 ⟨h57, by omega⟩
        · intro h6; by_contra hle; exact h5 ⟨h6, by omega⟩
  · rintro ⟨⟨tag', hti, htag9, hlen, _, h123, h57, h6⟩, acc, ⟨F, hfo⟩, rfl⟩
    have heq : tag' = tag := Option.some.inj (hti.symm.trans htag)
    subst heq
    refine ⟨F + 1, ?_⟩
    unfold treeCost
    rw [htag]
    dsimp only [Bind.bind, Option.bind]
    have nh3 : ¬ ((tag' = 1 ∨ tag' = 2 ∨ tag' = 3) ∧ (t[i+1]?).getD 0 = 0) :=
      fun ⟨h, hz⟩ => by have := h123 h; omega
    have nh4 : ¬ ((tag' = 5 ∨ tag' = 7) ∧ aux t i = 0) :=
      fun ⟨h, hz⟩ => by have := h57 h; omega
    have nh5 : ¬ (tag' = 6 ∧ (t[i+1]?).getD 0 < 2) :=
      fun ⟨h, hz⟩ => by have := h6 h; omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h0,
        ite_eq_right nh3, ite_eq_right nh4, ite_eq_right nh5, hfo]

theorem sf_N2_Fo_zero {i tag : Nat} {acc v : C4} {j : Nat} :
    sf_Fo n t c i 0 tag acc v j ↔ v = acc ∧ j = i := by
  constructor
  · rintro ⟨F, hF⟩
    simp only [forestCost, Option.some.injEq, Prod.mk.injEq] at hF
    exact ⟨hF.1.symm, hF.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, rfl⟩

theorem sf_N2_Fo_succ {i k tag : Nat} {acc v : C4} {j : Nat} :
    sf_Fo n t c i (k + 1) tag acc v j ↔
      ∃ w m, sf_Tr n t c i w m ∧ sf_Fo n t c m k tag (combine tag acc w) v j := by
  constructor
  · rintro ⟨F, hF⟩
    cases F with
    | zero => nomatch hF
    | succ F =>
      unfold forestCost at hF
      dsimp only [Bind.bind, Option.bind] at hF
      cases htr : treeCost n t c i F with
      | none => rw [htr] at hF; nomatch hF
      | some p =>
        rw [htr] at hF
        exact ⟨p.1, p.2, ⟨F, htr⟩, ⟨F, hF⟩⟩
  · rintro ⟨w, m, ⟨F₁, h₁⟩, ⟨F₂, h₂⟩⟩
    refine ⟨max F₁ F₂ + 1, ?_⟩
    unfold forestCost
    dsimp only [Bind.bind, Option.bind]
    rw [sf_N1_treeCost_mono h₁ (Nat.le_max_left _ _)]
    exact sf_N1_forestCost_mono h₂ (Nat.le_max_right _ _)

theorem sf_N2_Tr_det {i : Nat} {v v' : C4} {j j' : Nat}
    (h : sf_Tr n t c i v j) (h' : sf_Tr n t c i v' j') : v = v' ∧ j = j' := by
  rcases h with ⟨F₁, h₁⟩
  rcases h' with ⟨F₂, h₂⟩
  have e₁ := sf_N1_treeCost_mono h₁ (Nat.le_max_left F₁ F₂)
  have e₂ := sf_N1_treeCost_mono h₂ (Nat.le_max_right F₁ F₂)
  rw [e₁] at e₂
  exact Prod.mk.inj (Option.some.inj e₂)

theorem sf_N2_Fo_det {i k tag : Nat} {acc v v' : C4} {j j' : Nat}
    (h : sf_Fo n t c i k tag acc v j) (h' : sf_Fo n t c i k tag acc v' j') :
    v = v' ∧ j = j' := by
  rcases h with ⟨F₁, h₁⟩
  rcases h' with ⟨F₂, h₂⟩
  have e₁ := sf_N1_forestCost_mono h₁ (Nat.le_max_left F₁ F₂)
  have e₂ := sf_N1_forestCost_mono h₂ (Nat.le_max_right F₁ F₂)
  rw [e₁] at e₂
  exact Prod.mk.inj (Option.some.inj e₂)

private theorem hdrLen_pos (t : List Nat) (i : Nat) : 1 ≤ hdrLen t i := by
  unfold hdrLen
  split <;> omega

private theorem arity_pos_of_header {i tag : Nat} (htag : t[i]? = some tag) (h0 : tag ≠ 0)
    (hh : header n t i) : 1 ≤ arity t i := by
  rcases hh with ⟨tag', hti, h9, _, _, h123, _, h6⟩
  have heq : tag' = tag := Option.some.inj (hti.symm.trans htag)
  subst heq
  unfold arity
  rw [htag]
  have hcases : tag' = 1 ∨ tag' = 2 ∨ tag' = 3 ∨ tag' = 4 ∨ tag' = 5 ∨
      tag' = 6 ∨ tag' = 7 ∨ tag' = 8 ∨ tag' = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h123 (Or.inl rfl)
  · exact h123 (Or.inr (Or.inl rfl))
  · change 1 ≤ 1; decide
  · change 1 ≤ 1; decide
  · change 1 ≤ 1; decide
  · have := h6 rfl; change 1 ≤ (t[i + 1]?).getD 0; omega
  · change 1 ≤ 1; decide
  · change 1 ≤ 1; decide
  · change 1 ≤ 1; decide

private theorem sf_N2_span_both (F : Nat) :
    (∀ (i : Nat) (v : C4) (j : Nat),
      treeCost n t c i F = some (v, j) →
      i + 2 ≤ j ∧ j ≤ t.length ∧ ∃ tag, t[i]? = some tag ∧ tag ≤ 9) ∧
    (∀ (i k tag : Nat) (acc v : C4) (j : Nat),
      forestCost n t c i k tag acc F = some (v, j) →
      i + 2 * k ≤ j ∧ (0 < k → j ≤ t.length)) := by
  induction F with
  | zero =>
    constructor
    · intro _ _ _ h; nomatch h
    · intro i k tag acc v j h
      cases k with
      | zero =>
        simp only [forestCost, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact ⟨by omega, fun hpos => absurd hpos (by omega)⟩
      | succ k' => nomatch h
  | succ F ih =>
    refine ⟨?_, ?_⟩
    · intro i v j h
      have htr : sf_Tr n t c i v j := ⟨F + 1, h⟩
      unfold treeCost at h
      cases hti : t[i]? with
      | none => rw [hti] at h; nomatch h
      | some tag =>
        by_cases h0 : tag = 0
        · subst h0
          obtain ⟨⟨_, _, _, hlen, _, _, _, _⟩, _, rfl⟩ := (sf_N2_Tr_leaf hti).mp htr
          have hhl : hdrLen t i = 2 := by unfold hdrLen; rw [hti]; rfl
          exact ⟨by omega, by omega, 0, rfl, by omega⟩
        · rw [hti] at h
          dsimp only [Bind.bind, Option.bind] at h
          rw [ite_eq_right h0] at h
          split_ifs at h with h1 h2 h3 h4 h5
          cases hfo : forestCost n t c (i + hdrLen t i) (arity t i) tag C4.zero F with
          | none => rw [hfo] at h; nomatch h
          | some p =>
            rw [hfo] at h
            injection h with hpair
            have hj : j = p.2 := (Prod.ext_iff.mp hpair).2.symm
            subst hj
            obtain ⟨hhdr, _⟩ := (sf_N2_Tr_node hti h0).mp htr
            have har : 1 ≤ arity t i := arity_pos_of_header hti h0 hhdr
            have hhl : 1 ≤ hdrLen t i := hdrLen_pos t i
            obtain ⟨hfo1, hfo2⟩ := ih.2 _ _ _ _ _ _ hfo
            exact ⟨by omega, hfo2 (by omega), tag, rfl, by omega⟩
    · intro i k tag acc v j h
      cases k with
      | zero =>
        simp only [forestCost, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact ⟨by omega, fun hpos => absurd hpos (by omega)⟩
      | succ k' =>
        unfold forestCost at h
        dsimp only [Bind.bind, Option.bind] at h
        cases htr : treeCost n t c i F with
        | none => rw [htr] at h; nomatch h
        | some p =>
          rw [htr] at h
          obtain ⟨ht1, ht2, _⟩ := ih.1 _ _ _ htr
          obtain ⟨hf1, hf2⟩ := ih.2 _ _ _ _ _ _ h
          refine ⟨by omega, fun _ => ?_⟩
          cases k' with
          | zero =>
            simp only [forestCost, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact ht2
          | succ k'' => exact hf2 (by omega)

theorem sf_N2_Tr_span {i : Nat} {v : C4} {j : Nat} (h : sf_Tr n t c i v j) :
    i + 2 ≤ j ∧ j ≤ t.length ∧ ∃ tag, t[i]? = some tag ∧ tag ≤ 9 := by
  rcases h with ⟨F, hF⟩
  exact (sf_N2_span_both F).1 i v j hF

theorem sf_N2_Fo_span {i k tag : Nat} {acc v : C4} {j : Nat} (h : sf_Fo n t c i k tag acc v j) :
    i + 2 * k ≤ j ∧ (0 < k → j ≤ t.length) := by
  rcases h with ⟨F, hF⟩
  exact (sf_N2_span_both F).2 i k tag acc v j hF

end N2

/-! ### N3: fuel adequacy -/

section N3
variable {n : Nat} {t : List Nat} {c : List NC}

private theorem sf_N3_both_fuel (F : Nat) :
    (∀ (i : Nat) (v : C4) (j : Nat),
      treeCost n t c i F = some (v, j) →
      treeCost n t c i (2 * (j - i)) = some (v, j)) ∧
    (∀ (i k tag : Nat) (acc v : C4) (j : Nat),
      forestCost n t c i k tag acc F = some (v, j) →
      forestCost n t c i k tag acc (2 * (j - i) + 1) = some (v, j)) := by
  induction F with
  | zero =>
    constructor
    · intro _ _ _ h; nomatch h
    · intro i k tag acc v j h
      cases k with
      | zero =>
        simp only [forestCost] at h ⊢
        exact h
      | succ k' => nomatch h
  | succ F ih =>
    refine ⟨?_, ?_⟩
    · intro i v j h
      have hspan := (sf_N2_span_both (F + 1)).1 i v j h
      have hpos : 2 * (j - i) = (2 * (j - i) - 1) + 1 := by omega
      rw [hpos]
      unfold treeCost at h ⊢
      cases hti : t[i]? with
      | none => rw [hti] at h; nomatch h
      | some tag =>
        rw [hti] at h
        dsimp only [Bind.bind, Option.bind] at h ⊢
        split_ifs at h ⊢
        · exact h
        · cases hfo : forestCost n t c (i + hdrLen t i) (arity t i) tag C4.zero F with
          | none => rw [hfo] at h; nomatch h
          | some p =>
            rw [hfo] at h
            injection h with hpair
            have hv : v = finish tag (aux t i) p.1 := (Prod.ext_iff.mp hpair).1.symm
            have hj : j = p.2 := (Prod.ext_iff.mp hpair).2.symm
            subst hj; subst hv
            have hfo_span := (sf_N2_span_both F).2 _ _ _ _ _ _ hfo
            have hhl : 1 ≤ hdrLen t i := hdrLen_pos t i
            have hfo_ih := ih.2 _ _ _ _ _ _ hfo
            have hle : 2 * (p.2 - (i + hdrLen t i)) + 1 ≤ 2 * (p.2 - i) - 1 := by omega
            rw [sf_N1_forestCost_mono hfo_ih hle]
    · intro i k tag acc v j h
      cases k with
      | zero =>
        simp only [forestCost] at h ⊢
        exact h
      | succ k' =>
        unfold forestCost at h ⊢
        dsimp only [Bind.bind, Option.bind] at h ⊢
        cases htr : treeCost n t c i F with
        | none => rw [htr] at h; nomatch h
        | some p =>
          rw [htr] at h
          have ht_span := (sf_N2_span_both F).1 _ _ _ htr
          have hf_span := (sf_N2_span_both F).2 _ _ _ _ _ _ h
          have ht_ih := ih.1 _ _ _ htr
          have hf_ih := ih.2 _ _ _ _ _ _ h
          rw [sf_N1_treeCost_mono ht_ih (by omega)]
          exact sf_N1_forestCost_mono hf_ih (by omega)

theorem sf_N3_Tr_fuel {i : Nat} {v : C4} {j : Nat} (h : sf_Tr n t c i v j) :
    treeCost n t c i (2 * (j - i)) = some (v, j) := by
  rcases h with ⟨F, hF⟩
  exact (sf_N3_both_fuel F).1 i v j hF

theorem sf_N3_Fo_fuel {i k tag : Nat} {acc v : C4} {j : Nat} (h : sf_Fo n t c i k tag acc v j) :
    forestCost n t c i k tag acc (2 * (j - i) + 1) = some (v, j) := by
  rcases h with ⟨F, hF⟩
  exact (sf_N3_both_fuel F).2 i k tag acc v j hF

theorem sf_N3_Tr_fuelFor {i : Nat} {v : C4} {j : Nat} (h : sf_Tr n t c i v j) :
    treeCost n t c i (fuelFor t) = some (v, j) := by
  have hspan := sf_N2_Tr_span h
  have hfuel := sf_N3_Tr_fuel h
  apply sf_N1_treeCost_mono hfuel
  unfold fuelFor
  omega

end N3

/-! ### N4: relocation (shift) and right extension -/

section N4
variable {n : Nat} {c : List NC}

private theorem getElem?_shift (pre s : List Nat) (i : Nat) :
    (pre ++ s)[pre.length + i]? = s[i]? := by
  rw [List.getElem?_append_right (by omega)]
  congr 1; omega

private theorem hdrLen_shift (pre s : List Nat) (i : Nat) :
    hdrLen (pre ++ s) (pre.length + i) = hdrLen s i := by
  unfold hdrLen
  rw [getElem?_shift]

private theorem arity_shift (pre s : List Nat) (i : Nat) :
    arity (pre ++ s) (pre.length + i) = arity s i := by
  unfold arity
  rw [getElem?_shift, show pre.length + i + 1 = pre.length + (i + 1) by omega, getElem?_shift]

private theorem pair64_shift (pre s : List Nat) (i : Nat) :
    pair64 (pre ++ s) (pre.length + i) = pair64 s i := by
  unfold pair64
  rw [getElem?_shift, show pre.length + i + 1 = pre.length + (i + 1) by omega, getElem?_shift]

private theorem aux_shift (pre s : List Nat) (i : Nat) :
    aux (pre ++ s) (pre.length + i) = aux s i := by
  unfold aux
  rw [getElem?_shift,
      show pre.length + i + 1 = pre.length + (i + 1) by omega,
      show pre.length + i + 2 = pre.length + (i + 2) by omega,
      pair64_shift, pair64_shift]

private theorem sf_N4_shift_both (pre s : List Nat) (F : Nat) :
    (∀ (i : Nat),
      treeCost n (pre ++ s) c (pre.length + i) F =
        (treeCost n s c i F).map (fun p => (p.1, pre.length + p.2))) ∧
    (∀ (i k tag : Nat) (acc : C4),
      forestCost n (pre ++ s) c (pre.length + i) k tag acc F =
        (forestCost n s c i k tag acc F).map (fun p => (p.1, pre.length + p.2))) := by
  induction F with
  | zero =>
    refine ⟨fun _ => rfl, fun i k tag acc => ?_⟩
    cases k <;> rfl
  | succ F ih =>
    refine ⟨?_, ?_⟩
    · intro i
      unfold treeCost
      rw [getElem?_shift]
      cases hti : s[i]? with
      | none => rfl
      | some tag =>
        dsimp only [Bind.bind, Option.bind]
        rw [hdrLen_shift, List.length_append,
            show pre.length + i + 1 = pre.length + (i + 1) by omega, getElem?_shift,
            aux_shift, arity_shift]
        have hlen_iff : (pre.length + i + hdrLen s i > pre.length + s.length) ↔
            (i + hdrLen s i > s.length) := by omega
        by_cases h1 : tag > 9
        · rw [if_pos h1, if_pos h1]; rfl
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : i + hdrLen s i > s.length
          · rw [if_pos (hlen_iff.mpr h2), if_pos h2]; rfl
          · rw [if_neg (mt hlen_iff.mp h2), if_neg h2]
            by_cases h0 : tag = 0
            · rw [if_pos h0, if_pos h0]
              split_ifs
              · simp [Nat.add_assoc]
              · rfl
            · rw [if_neg h0, if_neg h0]
              split_ifs
              · rfl
              · rfl
              · rfl
              · rw [show pre.length + i + hdrLen s i = pre.length + (i + hdrLen s i) by omega,
                    ih.2 (i + hdrLen s i) (arity s i) tag C4.zero]
                cases forestCost n s c (i + hdrLen s i) (arity s i) tag C4.zero F <;> rfl
    · intro i k tag acc
      cases k with
      | zero => rfl
      | succ k' =>
        unfold forestCost
        dsimp only [Bind.bind, Option.bind]
        rw [ih.1 i]
        cases treeCost n s c i F with
        | none => rfl
        | some p =>
          dsimp only [Option.map]
          exact ih.2 p.2 k' tag (combine tag acc p.1)

theorem sf_N4_treeCost_shift (pre s : List Nat) (i F : Nat) :
    treeCost n (pre ++ s) c (pre.length + i) F =
      (treeCost n s c i F).map (fun p => (p.1, pre.length + p.2)) :=
  (sf_N4_shift_both pre s F).1 i

theorem sf_N4_forestCost_shift (pre s : List Nat) (i k tag : Nat) (acc : C4) (F : Nat) :
    forestCost n (pre ++ s) c (pre.length + i) k tag acc F =
      (forestCost n s c i k tag acc F).map (fun p => (p.1, pre.length + p.2)) :=
  (sf_N4_shift_both pre s F).2 i k tag acc

private theorem getElem?_extend (s post : List Nat) {i : Nat} (hi : i < s.length) :
    (s ++ post)[i]? = s[i]? :=
  List.getElem?_append_left hi

private theorem hdrLen_extend (s post : List Nat) {i : Nat} (hi : i < s.length) :
    hdrLen (s ++ post) i = hdrLen s i := by
  unfold hdrLen
  rw [getElem?_extend s post hi]

private theorem arity_extend (s post : List Nat) {i : Nat} (hi : i + 1 < s.length) :
    arity (s ++ post) i = arity s i := by
  unfold arity
  rw [getElem?_extend s post (by omega), getElem?_extend s post hi]

private theorem pair64_extend (s post : List Nat) {lo : Nat} (hlo : lo + 1 < s.length) :
    pair64 (s ++ post) lo = pair64 s lo := by
  unfold pair64
  rw [getElem?_extend s post (by omega), getElem?_extend s post hlo]

private theorem aux_extend (s post : List Nat) {i : Nat} (hi : i + hdrLen s i ≤ s.length) :
    aux (s ++ post) i = aux s i := by
  have h1 : 1 ≤ hdrLen s i := hdrLen_pos s i
  unfold aux
  rw [getElem?_extend s post (by omega)]
  cases hti : s[i]? with
  | none => rfl
  | some tag =>
    rcases Decidable.eq_or_ne tag 5 with rfl | h5
    · have hhl : hdrLen s i = 3 := by unfold hdrLen; rw [hti]; rfl
      exact pair64_extend s post (by omega)
    · rcases Decidable.eq_or_ne tag 7 with rfl | h7
      · have hhl : hdrLen s i = 3 := by unfold hdrLen; rw [hti]; rfl
        exact pair64_extend s post (by omega)
      · rcases Decidable.eq_or_ne tag 6 with rfl | h6
        · have hhl : hdrLen s i = 4 := by unfold hdrLen; rw [hti]; rfl
          exact pair64_extend s post (by omega)
        · split
          · rename_i heq; injection heq with h; exact absurd h h5
          · rename_i heq; injection heq with h; exact absurd h h7
          · rename_i heq; injection heq with h; exact absurd h h6
          · rfl

private theorem sf_N4_extend_both (s post : List Nat) (F : Nat) :
    (∀ (i : Nat) (r : C4 × Nat),
      treeCost n s c i F = some r → treeCost n (s ++ post) c i F = some r) ∧
    (∀ (i k tag : Nat) (acc : C4) (r : C4 × Nat),
      forestCost n s c i k tag acc F = some r →
      forestCost n (s ++ post) c i k tag acc F = some r) := by
  induction F with
  | zero =>
    constructor
    · intro _ _ h; nomatch h
    · intro i k tag acc r h
      cases k with
      | zero => exact h
      | succ k' => nomatch h
  | succ F ih =>
    refine ⟨?_, ?_⟩
    · intro i r h
      have hspan := (sf_N2_span_both (F + 1)).1 i r.1 r.2 h
      have hi_lt : i < s.length := by omega
      unfold treeCost at h ⊢
      rw [getElem?_extend s post hi_lt]
      cases hti : s[i]? with
      | none => rw [hti] at h; nomatch h
      | some tag =>
        rw [hti] at h
        dsimp only [Bind.bind, Option.bind] at h ⊢
        rw [hdrLen_extend s post hi_lt]
        by_cases h1 : tag > 9
        · rw [ite_eq_left h1] at h; nomatch h
        · rw [ite_eq_right h1] at h ⊢
          by_cases h2 : i + hdrLen s i > s.length
          · rw [ite_eq_left h2] at h; nomatch h
          · rw [ite_eq_right h2] at h
            have hlen_ok : i + hdrLen s i ≤ s.length := by omega
            have hlen_post : ¬ (i + hdrLen s i > (s ++ post).length) := by
              rw [List.length_append]; omega
            rw [ite_eq_right hlen_post]
            by_cases h0 : tag = 0
            · subst h0
              have hhl : hdrLen s i = 2 := by unfold hdrLen; rw [hti]; rfl
              rw [ite_eq_left rfl, getElem?_extend s post (by omega)]
              rw [ite_eq_left rfl] at h
              exact h
            · rw [ite_eq_right h0] at h ⊢
              rw [aux_extend s post hlen_ok]
              have h123_ext : (tag = 1 ∨ tag = 2 ∨ tag = 3) ∨ tag = 6 → i + 1 < s.length := by
                intro htag
                have : 2 ≤ hdrLen s i := by
                  unfold hdrLen; rw [hti]
                  rcases htag with (rfl | rfl | rfl) | rfl <;> decide
                omega
              by_cases h3 : (tag = 1 ∨ tag = 2 ∨ tag = 3) ∧ (s[i+1]?).getD 0 = 0
              · rw [ite_eq_left h3] at h; nomatch h
              · have h3' : ¬ ((tag = 1 ∨ tag = 2 ∨ tag = 3) ∧ ((s ++ post)[i+1]?).getD 0 = 0) := by
                  rintro ⟨ht, hz⟩
                  rw [getElem?_extend s post (h123_ext (Or.inl ht))] at hz
                  exact h3 ⟨ht, hz⟩
                rw [ite_eq_right h3] at h
                rw [ite_eq_right h3']
                split_ifs at h with h4 h5
                have h5' : ¬ (tag = 6 ∧ ((s ++ post)[i+1]?).getD 0 < 2) := by
                  rintro ⟨ht, hz⟩
                  rw [getElem?_extend s post (h123_ext (Or.inr ht))] at hz
                  exact h5 ⟨ht, hz⟩
                rw [ite_eq_right h4, ite_eq_right h5']
                have har_ext : arity (s ++ post) i = arity s i := by
                  unfold arity
                  rw [getElem?_extend s post hi_lt, hti]
                  rcases Decidable.eq_or_ne tag 1 with rfl | hn1
                  · rw [getElem?_extend s post (h123_ext (Or.inl (Or.inl rfl)))]
                  · rcases Decidable.eq_or_ne tag 2 with rfl | hn2
                    · rw [getElem?_extend s post (h123_ext (Or.inl (Or.inr (Or.inl rfl))))]
                    · rcases Decidable.eq_or_ne tag 6 with rfl | hn6
                      · rw [getElem?_extend s post (h123_ext (Or.inr rfl))]
                      · split
                        · rfl
                        · rename_i heq; injection heq with h; exact absurd h hn1
                        · rename_i heq; injection heq with h; exact absurd h hn2
                        · rename_i heq; injection heq with h; exact absurd h hn6
                        · rfl
                rw [har_ext]
                cases hfo : forestCost n s c (i + hdrLen s i) (arity s i) tag C4.zero F with
                | none => rw [hfo] at h; nomatch h
                | some p =>
                  rw [hfo] at h
                  rw [ih.2 _ _ _ _ _ hfo]
                  exact h
    · intro i k tag acc r h
      cases k with
      | zero => exact h
      | succ k' =>
        unfold forestCost at h ⊢
        dsimp only [Bind.bind, Option.bind] at h ⊢
        cases htr : treeCost n s c i F with
        | none => rw [htr] at h; nomatch h
        | some p =>
          rw [htr] at h
          rw [ih.1 i p htr]
          exact ih.2 p.2 k' tag (combine tag acc p.1) r h

theorem sf_N4_treeCost_extend (s post : List Nat) (i F : Nat) (r : C4 × Nat)
    (h : treeCost n s c i F = some r) : treeCost n (s ++ post) c i F = some r :=
  (sf_N4_extend_both s post F).1 i r h

theorem sf_N4_forestCost_extend (s post : List Nat) (i k tag : Nat) (acc : C4) (F : Nat)
    (r : C4 × Nat) (h : forestCost n s c i k tag acc F = some r) :
    forestCost n (s ++ post) c i k tag acc F = some r :=
  (sf_N4_extend_both s post F).2 i k tag acc r h

theorem sf_N4_Tr_embed (pre ta post : List Nat) (v : C4)
    (h : sf_Tr n ta c 0 v ta.length) :
    sf_Tr n (pre ++ ta ++ post) c pre.length v (pre.length + ta.length) := by
  rcases h with ⟨F, hF⟩
  refine ⟨F, ?_⟩
  have h1 := sf_N4_treeCost_extend ta post 0 F (v, ta.length) hF
  have h2 := sf_N4_treeCost_shift (n := n) (c := c) pre (ta ++ post) 0 F
  rw [Nat.add_zero, h1, ← List.append_assoc] at h2
  exact h2

end N4

/-! ### N5: monotonicity chain -/

def sf_le4 (a b : C4) : Prop :=
  a.t_num ≤ b.t_num ∧ a.toffoli ≤ b.toffoli ∧ a.peak ≤ b.peak ∧ a.live ≤ b.live ∧ a.dep ≤ b.dep

theorem sf_le4_refl (a : C4) : sf_le4 a a :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem sf_le4_trans {a b c : C4} (h1 : sf_le4 a b) (h2 : sf_le4 b c) : sf_le4 a c :=
  ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, le_trans h1.2.2.1 h2.2.2.1,
   le_trans h1.2.2.2.1 h2.2.2.2.1, le_trans h1.2.2.2.2 h2.2.2.2.2⟩

theorem sf_N5_combine_ge_left (tag : Nat) (a v : C4) : sf_le4 a (combine tag a v) := by
  unfold combine sf_le4
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem sf_N5_combine_ge_right (tag : Nat) (a v : C4) : sf_le4 v (combine tag a v) := by
  unfold combine sf_le4
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem sf_N5_combine_mono (tag : Nat) {a a' v v' : C4} (ha : sf_le4 a a') (hv : sf_le4 v v') :
    sf_le4 (combine tag a v) (combine tag a' v') := by
  rcases ha with ⟨ha1, ha2, ha3, ha4, ha5⟩
  rcases hv with ⟨hv1, hv2, hv3, hv4, hv5⟩
  unfold combine sf_le4
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem sf_N5_finish_ge (tag x : Nat) (a : C4) (hx : (tag = 5 ∨ tag = 7) → 1 ≤ x) :
    sf_le4 a (finish tag x a) := by
  unfold finish sf_le4
  split_ifs with h57 h6 <;> dsimp only
  · have hx1 := hx h57
    refine ⟨Nat.le_mul_of_pos_right _ hx1, Nat.le_mul_of_pos_right _ hx1, le_rfl, le_rfl, by omega⟩
  · refine ⟨le_rfl, le_rfl, by omega, by omega, by omega⟩
  · refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, by omega⟩

theorem sf_N5_finish_mono (tag x : Nat) {a a' : C4} (ha : sf_le4 a a') :
    sf_le4 (finish tag x a) (finish tag x a') := by
  rcases ha with ⟨ha1, ha2, ha3, ha4, ha5⟩
  unfold finish sf_le4
  split_ifs <;> dsimp only
  · exact ⟨Nat.mul_le_mul_right x ha1, Nat.mul_le_mul_right x ha2, ha3, ha4, by omega⟩
  · exact ⟨ha1, ha2, by omega, by omega, by omega⟩
  · exact ⟨ha1, ha2, ha3, ha4, by omega⟩

theorem sf_N5_dep_finish (tag x : Nat) (a : C4) : (finish tag x a).dep = a.dep + 1 := by
  unfold finish; split_ifs <;> rfl

theorem sf_N5_dep_combine (tag : Nat) (a v : C4) : (combine tag a v).dep = max a.dep v.dep := by
  unfold combine; split_ifs <;> rfl

theorem sf_N5_fits_antitone {a b : C4} (hab : sf_le4 a b) (hb : fits b) : fits a := by
  rcases hab with ⟨h1, h2, h3, h4, _⟩
  rcases hb with ⟨b1, b2, b3, b4⟩
  exact ⟨le_trans h1 b1, le_trans h2 b2, le_trans h3 b3, le_trans h4 b4⟩

section N5Fo
variable {n : Nat} {t : List Nat} {c : List NC}

theorem sf_N5_Fo_ge {i k tag : Nat} {acc V : C4} {j : Nat}
    (h : sf_Fo n t c i k tag acc V j) : sf_le4 acc V := by
  induction k generalizing i acc with
  | zero =>
    obtain ⟨rfl, _⟩ := sf_N2_Fo_zero.mp h
    exact sf_le4_refl V
  | succ k' ih =>
    obtain ⟨w, m, _, hfo⟩ := sf_N2_Fo_succ.mp h
    exact sf_le4_trans (sf_N5_combine_ge_left tag acc w) (ih hfo)

end N5Fo

/-! ### N6: the denotation of a machine state (`Close`/`Den`) and its step lemmas -/

structure sf_FrameS where
  tag : Nat
  aux : Nat
  rem : Nat
  acc : C4

def sf_Close (n : Nat) (t : List Nat) (c : List NC) (fr : Nat → sf_FrameS) :
    Nat → C4 × Nat → C4 × Nat → Prop
  | 0, p, R => R = p
  | d + 1, (v, i), R =>
    ∃ acc' acc'' j, acc' = combine (fr d).tag (fr d).acc v ∧
      sf_Fo n t c i (fr d).rem (fr d).tag acc' acc'' j ∧
      sf_Close n t c fr d (finish (fr d).tag (fr d).aux acc'', j) R

def sf_DenAbs (n : Nat) (t : List Nat) (c : List NC) (fr : Nat → sf_FrameS) (d : Nat)
    (v : C4) (i : Nat) (R : C4 × Nat) : Prop :=
  sf_Close n t c fr d (v, i) R

def sf_DenNA (n : Nat) (t : List Nat) (c : List NC) (fr : Nat → sf_FrameS) :
    Nat → Nat → C4 × Nat → Prop
  | 0, i, R => sf_Tr n t c i R.1 R.2
  | d + 1, i, R =>
    ∃ acc'' j, sf_Fo n t c i (fr d).rem (fr d).tag (fr d).acc acc'' j ∧
      sf_Close n t c fr d (finish (fr d).tag (fr d).aux acc'', j) R

def sf_Den (n : Nat) (t : List Nat) (c : List NC) (fr : Nat → sf_FrameS) (d : Nat)
    (absorbing : Bool) (v : C4) (i : Nat) (R : C4 × Nat) : Prop :=
  if absorbing then sf_DenAbs n t c fr d v i R else sf_DenNA n t c fr d i R

def sf_upd (fr : Nat → sf_FrameS) (k : Nat) (x : sf_FrameS) : Nat → sf_FrameS :=
  fun m => if m = k then x else fr m

def sf_decRem (fr : Nat → sf_FrameS) (d : Nat) : Nat → sf_FrameS :=
  if d = 0 then fr else sf_upd fr (d - 1) { fr (d - 1) with rem := (fr (d - 1)).rem - 1 }

section N6
variable {n : Nat} {t : List Nat} {c : List NC}

theorem sf_N6_close_zero {fr : Nat → sf_FrameS} {p R : C4 × Nat} :
    sf_Close n t c fr 0 p R ↔ R = p := Iff.rfl

theorem sf_N6_Close_congr {fr fr' : Nat → sf_FrameS} {d : Nat}
    (h : ∀ k, k < d → fr k = fr' k) {p R : C4 × Nat} :
    sf_Close n t c fr d p R ↔ sf_Close n t c fr' d p R := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rcases p with ⟨v, i⟩
    simp only [sf_Close, h d (Nat.lt_succ_self d)]
    constructor
    · rintro ⟨acc', acc'', j, rfl, hfo, hcl⟩
      exact ⟨_, acc'', j, rfl, hfo, (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))).mp hcl⟩
    · rintro ⟨acc', acc'', j, rfl, hfo, hcl⟩
      exact ⟨_, acc'', j, rfl, hfo, (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))).mpr hcl⟩

theorem sf_N5_Close_ge {fr : Nat → sf_FrameS} {d : Nat}
    (hfr : ∀ k, k < d → (fr k).tag ≤ 9 ∧ 1 ≤ (fr k).tag ∧
      (((fr k).tag = 5 ∨ (fr k).tag = 7) → 1 ≤ (fr k).aux))
    {v : C4} {i : Nat} {V : C4} {J : Nat}
    (h : sf_Close n t c fr d (v, i) (V, J)) : sf_le4 v V ∧ v.dep + d ≤ V.dep := by
  induction d generalizing v i with
  | zero =>
    injection h with hV hJ
    subst hV
    exact ⟨sf_le4_refl _, by omega⟩
  | succ d ih =>
    rcases h with ⟨acc', acc'', j, rfl, hfo, hcl⟩
    have hd := hfr d (Nat.lt_succ_self d)
    have h1 : sf_le4 v (combine (fr d).tag (fr d).acc v) :=
      sf_N5_combine_ge_right (fr d).tag (fr d).acc v
    have h2 : sf_le4 (combine (fr d).tag (fr d).acc v) acc'' := sf_N5_Fo_ge hfo
    have h3 : sf_le4 acc'' (finish (fr d).tag (fr d).aux acc'') :=
      sf_N5_finish_ge (fr d).tag (fr d).aux acc'' hd.2.2
    obtain ⟨h4, hdep⟩ := ih (fun k hk => hfr k (Nat.lt_succ_of_lt hk)) hcl
    have hle := sf_le4_trans h1 (sf_le4_trans h2 (sf_le4_trans h3 h4))
    have hdep_fin : (finish (fr d).tag (fr d).aux acc'').dep = acc''.dep + 1 :=
      sf_N5_dep_finish _ _ _
    have hdep_le : v.dep ≤ acc''.dep := (sf_le4_trans h1 h2).2.2.2.2
    exact ⟨hle, by omega⟩

theorem sf_N6_den_leaf {fr : Nat → sf_FrameS} {d i : Nat} {R : C4 × Nat}
    (hrem : 0 < d → 1 ≤ (fr (d - 1)).rem) (h0 : t[i]? = some 0) (hh : header n t i) :
    sf_DenNA n t c fr d i R ↔
      sf_Close n t c (sf_decRem fr d) d (NC.leaf c ((t[i+1]?).getD 0), i + 2) R := by
  cases d with
  | zero =>
    simp only [sf_DenNA, sf_Close, sf_N2_Tr_leaf h0, Prod.ext_iff]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hh, h1, h2⟩⟩
  | succ d =>
    have hr1 : 1 ≤ (fr d).rem := hrem (Nat.succ_pos d)
    have hrem_eq : (fr d).rem = ((fr d).rem - 1) + 1 := by omega
    have hdec_d : sf_decRem fr (d + 1) d = { fr d with rem := (fr d).rem - 1 } := by
      simp [sf_decRem, sf_upd]
    have hdec_lt : ∀ k < d, sf_decRem fr (d + 1) k = fr k := by
      intro k hk
      simp [sf_decRem, sf_upd, Nat.ne_of_lt hk]
    simp only [sf_DenNA, sf_Close, hdec_d]
    constructor
    · rintro ⟨acc'', j, hfo, hcl⟩
      rw [hrem_eq] at hfo
      obtain ⟨w, m, htr, hfo'⟩ := sf_N2_Fo_succ.mp hfo
      obtain ⟨_, rfl, rfl⟩ := (sf_N2_Tr_leaf h0).mp htr
      exact ⟨_, acc'', j, rfl, hfo', (sf_N6_Close_congr hdec_lt).mpr hcl⟩
    · rintro ⟨acc', acc'', j, rfl, hfo', hcl⟩
      refine ⟨acc'', j, ?_, (sf_N6_Close_congr hdec_lt).mp hcl⟩
      rw [hrem_eq]
      exact sf_N2_Fo_succ.mpr ⟨_, _, (sf_N2_Tr_leaf h0).mpr ⟨hh, rfl, rfl⟩, hfo'⟩

theorem sf_N6_den_push {fr : Nat → sf_FrameS} {d i tag : Nat} {R : C4 × Nat}
    (hrem : 0 < d → 1 ≤ (fr (d - 1)).rem) (htag : t[i]? = some tag) (h0 : tag ≠ 0)
    (hh : header n t i) :
    sf_DenNA n t c fr d i R ↔
      sf_DenNA n t c
        (sf_upd (sf_decRem fr d) d ⟨tag, aux t i, arity t i, C4.zero⟩) (d + 1)
        (i + hdrLen t i) R := by
  set fr1 := sf_upd (sf_decRem fr d) d ⟨tag, aux t i, arity t i, C4.zero⟩
  have hfr1_d : fr1 d = ⟨tag, aux t i, arity t i, C4.zero⟩ := by simp [fr1, sf_upd]
  have hfr1_lt : ∀ k < d, fr1 k = sf_decRem fr d k := by
    intro k hk; simp [fr1, sf_upd, Nat.ne_of_lt hk]
  cases d with
  | zero =>
    simp only [sf_DenNA, hfr1_d, sf_Close, sf_N2_Tr_node htag h0, Prod.ext_iff]
    constructor
    · rintro ⟨_, acc, hfo, hv⟩
      exact ⟨acc, R.2, hfo, hv, rfl⟩
    · rintro ⟨acc, j, hfo, hv, hj⟩
      subst hj
      exact ⟨hh, acc, hfo, hv⟩
  | succ d =>
    have hr1 : 1 ≤ (fr d).rem := hrem (Nat.succ_pos d)
    have hrem_eq : (fr d).rem = ((fr d).rem - 1) + 1 := by omega
    have hdec_d : sf_decRem fr (d + 1) d = { fr d with rem := (fr d).rem - 1 } := by
      simp [sf_decRem, sf_upd]
    have hdec_lt : ∀ k < d, sf_decRem fr (d + 1) k = fr k := by
      intro k hk; simp [sf_decRem, sf_upd, Nat.ne_of_lt hk]
    simp only [sf_DenNA, hfr1_d]
    constructor
    · rintro ⟨acc'', j, hfo, hcl⟩
      rw [hrem_eq] at hfo
      obtain ⟨w, m, htr, hfo'⟩ := sf_N2_Fo_succ.mp hfo
      obtain ⟨_, acc, hfo_child, rfl⟩ := (sf_N2_Tr_node htag h0).mp htr
      refine ⟨acc, m, hfo_child, ?_⟩
      rw [sf_N6_Close_congr hfr1_lt]
      simp only [sf_Close, hdec_d]
      exact ⟨_, acc'', j, rfl, hfo', (sf_N6_Close_congr hdec_lt).mpr hcl⟩
    · rintro ⟨acc, m, hfo_child, hcl1⟩
      rw [sf_N6_Close_congr hfr1_lt] at hcl1
      simp only [sf_Close, hdec_d] at hcl1
      rcases hcl1 with ⟨acc', acc'', j, rfl, hfo', hcl⟩
      refine ⟨acc'', j, ?_, (sf_N6_Close_congr hdec_lt).mp hcl⟩
      rw [hrem_eq]
      exact sf_N2_Fo_succ.mpr ⟨_, m, (sf_N2_Tr_node htag h0).mpr ⟨hh, acc, hfo_child, rfl⟩, hfo'⟩

theorem sf_N6_den_pop_finish {fr : Nat → sf_FrameS} {d i : Nat} {v : C4} {R : C4 × Nat}
    (h : (fr d).rem = 0) :
    sf_Close n t c fr (d + 1) (v, i) R ↔
      sf_Close n t c fr d
        (finish (fr d).tag (fr d).aux (combine (fr d).tag (fr d).acc v), i) R := by
  simp only [sf_Close, h, sf_N2_Fo_zero]
  constructor
  · rintro ⟨acc', acc'', j, rfl, ⟨rfl, rfl⟩, hcl⟩
    exact hcl
  · intro hcl
    exact ⟨_, _, i, rfl, ⟨rfl, rfl⟩, hcl⟩

theorem sf_N6_den_pop_keep {fr : Nat → sf_FrameS} {d i : Nat} {v : C4} {R : C4 × Nat}
    (h : 0 < (fr d).rem) :
    sf_Close n t c fr (d + 1) (v, i) R ↔
      sf_DenNA n t c (sf_upd fr d { fr d with acc := combine (fr d).tag (fr d).acc v })
        (d + 1) i R := by
  set fr' := sf_upd fr d { fr d with acc := combine (fr d).tag (fr d).acc v }
  have hfr'_d : fr' d = { fr d with acc := combine (fr d).tag (fr d).acc v } := by
    simp [fr', sf_upd]
  have hfr'_lt : ∀ k < d, fr' k = fr k := by
    intro k hk; simp [fr', sf_upd, Nat.ne_of_lt hk]
  simp only [sf_Close, sf_DenNA, hfr'_d]
  constructor
  · rintro ⟨acc', acc'', j, rfl, hfo, hcl⟩
    exact ⟨acc'', j, hfo, (sf_N6_Close_congr hfr'_lt).mpr hcl⟩
  · rintro ⟨acc'', j, hfo, hcl⟩
    exact ⟨_, acc'', j, rfl, hfo, (sf_N6_Close_congr hfr'_lt).mp hcl⟩

end N6

/-! ### N16 (pure spec part), N17, N19, N20, N21, N22 -/

section N16Spec
variable {n : Nat} {t : List Nat}

private theorem sf_N16_parse_both (c : List NC) (F : Nat) :
    (∀ (i : Nat), parseTree n t i F = (treeCost n t c i F).map Prod.snd) ∧
    (∀ (i k tag : Nat) (acc : C4),
      parseForest n t i k F = (forestCost n t c i k tag acc F).map Prod.snd) := by
  induction F with
  | zero =>
    refine ⟨fun _ => rfl, fun i k tag acc => ?_⟩
    cases k <;> rfl
  | succ F ih =>
    refine ⟨?_, ?_⟩
    · intro i
      unfold parseTree treeCost
      cases hti : t[i]? with
      | none => rfl
      | some tag =>
        dsimp only [Bind.bind, Option.bind]
        split_ifs
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rw [ih.2 (i + hdrLen t i) (arity t i) tag C4.zero]
          cases forestCost n t c (i + hdrLen t i) (arity t i) tag C4.zero F <;> rfl
    · intro i k tag acc
      cases k with
      | zero => rfl
      | succ k' =>
        unfold parseForest forestCost
        dsimp only [Bind.bind, Option.bind]
        rw [ih.1 i]
        cases treeCost n t c i F with
        | none => rfl
        | some p =>
          dsimp only [Option.map]
          exact ih.2 p.2 k' tag (combine tag acc p.1)

theorem sf_N16_parseTree_eq (c : List NC) (i F : Nat) :
    parseTree n t i F = (treeCost n t c i F).map Prod.snd :=
  (sf_N16_parse_both c F).1 i

theorem sf_N16_grammarOne_iff (c : List NC) :
    grammarOne n t ↔ ∃ V, sf_Tr n t c 0 V t.length := by
  unfold grammarOne
  rw [sf_N16_parseTree_eq c]
  constructor
  · intro h
    cases htc : treeCost n t c 0 (fuelFor t) with
    | none => rw [htc] at h; nomatch h
    | some p =>
      rcases p with ⟨V, j⟩
      rw [htc] at h
      injection h with hj
      subst hj
      exact ⟨V, fuelFor t, htc⟩
  · rintro ⟨V, htr⟩
    rw [sf_N3_Tr_fuelFor htr]
    rfl

theorem sf_N16_treeDepth_eq {c : List NC} {V : C4} (h : sf_Tr n t c 0 V t.length) :
    treeDepth n t c = V.dep := by
  unfold treeDepth
  rw [sf_N3_Tr_fuelFor h]

theorem sf_N16_specFold_of_Tr {c : List NC} {V : C4} (hn : n = c.length)
    (h : sf_Tr n t c 0 V t.length) (den : Nat) :
    specFold t c den =
      if fits V then some ⟨V.t_num, ceilDiv V.t_num den, V.toffoli, V.peak, V.live⟩ else none := by
  subst hn
  unfold specFold
  rw [sf_N3_Tr_fuelFor h]
  simp

theorem sf_N16_specFold_none {c : List NC} (hn : n = c.length)
    (h : ¬ ∃ V, sf_Tr n t c 0 V t.length) (den : Nat) : specFold t c den = none := by
  subst hn
  unfold specFold
  cases htc : treeCost c.length t c 0 (fuelFor t) with
  | none => rfl
  | some p =>
    rcases p with ⟨V, e⟩
    dsimp only
    split_ifs with he
    · exfalso
      exact h ⟨V, fuelFor t, he.1 ▸ htc⟩
    · rfl

end N16Spec

theorem sf_N17_ceilDiv_bounds (a d : Nat) (hd : 1 ≤ d) :
    ceilDiv a d = (a + d - 1) / d ∧ a ≤ d * ceilDiv a d ∧ d * ceilDiv a d < a + d := by
  unfold ceilDiv
  have hdm : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hlt : a % d < d := Nat.mod_lt a (by omega)
  by_cases h0 : a % d = 0
  · rw [if_pos h0]
    have ha_eq : a = (a / d) * d := by rw [Nat.mul_comm]; omega
    have hdiv : (a + d - 1) / d = a / d := by
      have : a + d - 1 = (d - 1) + (a / d) * d := by omega
      rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    exact ⟨hdiv.symm, by omega, by omega⟩
  · rw [if_neg h0]
    have hdiv : (a + d - 1) / d = a / d + 1 := by
      have : a + d - 1 = (a % d - 1) + (a / d + 1) * d := by
        calc a + d - 1 = d * (a / d) + a % d + d - 1 := by rw [hdm]
          _ = (a % d - 1) + (a / d + 1) * d := by
            have : d * (a / d) + d = (a / d + 1) * d := by ring
            omega
      rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    refine ⟨hdiv.symm, ?_, ?_⟩
    · have : d * (a / d + 1) = d * (a / d) + d := by ring
      omega
    · have : d * (a / d + 1) = d * (a / d) + d := by ring
      omega

theorem sf_N18_specOcc_eq {n : Nat} {t : List Nat} {j : Nat} {V : C4}
    (h : sf_Tr n t (indicator n j) 0 V t.length) : specOcc n t j = V.t_num := by
  unfold specOcc
  rw [sf_N3_Tr_fuelFor h]

theorem sf_N19_Fo_of_children (n : Nat) (c : List NC) (tag : Nat) (pre post : List Nat)
    (ts : List (List Nat)) (vs : List C4)
    (h : List.Forall₂ (fun ta v => sf_Tr n ta c 0 v ta.length) ts vs) (acc : C4) :
    sf_Fo n (pre ++ ts.flatten ++ post) c pre.length ts.length tag acc
      (vs.foldl (combine tag) acc) (pre.length + ts.flatten.length) := by
  induction h generalizing pre acc with
  | nil =>
    simp only [List.flatten_nil, List.append_nil, List.length_nil, List.foldl_nil, Nat.add_zero]
    exact sf_N2_Fo_zero.mpr ⟨rfl, rfl⟩
  | @cons ta v ts vs htr hrest ih =>
    simp only [List.flatten_cons, List.length_cons, List.length_append, List.foldl_cons]
    rw [sf_N2_Fo_succ]
    refine ⟨v, pre.length + ta.length, ?_, ?_⟩
    · rw [show pre ++ (ta ++ ts.flatten) ++ post = pre ++ ta ++ (ts.flatten ++ post) by
        simp [List.append_assoc]]
      exact sf_N4_Tr_embed pre ta (ts.flatten ++ post) v htr
    · have hih := ih (pre ++ ta) (combine tag acc v)
      simp only [List.length_append, List.append_assoc] at hih ⊢
      rw [show pre.length + (ta.length + ts.flatten.length) =
          pre.length + ta.length + ts.flatten.length by omega]
      exact hih

theorem sf_N20_binary_Tr (n : Nat) (c : List NC) (tag : Nat) (htag : tag = 1 ∨ tag = 2)
    (ta tb : List Nat) (va vb : C4)
    (ha : sf_Tr n ta c 0 va ta.length) (hb : sf_Tr n tb c 0 vb tb.length) :
    sf_Tr n ([tag, 2] ++ ta ++ tb) c 0
      (finish tag 0 (combine tag (combine tag C4.zero va) vb)) (2 + ta.length + tb.length) := by
  have h0 : tag ≠ 0 := by rcases htag with rfl | rfl <;> decide
  have hti : ([tag, 2] ++ ta ++ tb)[0]? = some tag := rfl
  have hhl : hdrLen ([tag, 2] ++ ta ++ tb) 0 = 2 := by
    unfold hdrLen; rcases htag with rfl | rfl <;> rfl
  have har : arity ([tag, 2] ++ ta ++ tb) 0 = 2 := by
    unfold arity; rcases htag with rfl | rfl <;> rfl
  have haux : aux ([tag, 2] ++ ta ++ tb) 0 = 0 := by
    unfold aux; rcases htag with rfl | rfl <;> rfl
  have hhdr : header n ([tag, 2] ++ ta ++ tb) 0 := by
    refine ⟨tag, hti, by rcases htag with rfl | rfl <;> omega, ?_,
      fun h => absurd h h0, fun _ => by simp, ?_, ?_⟩
    · rw [hhl]; simp [List.length_append]
    · rintro (h | h) <;> rcases htag with rfl | rfl <;> contradiction
    · intro h; rcases htag with rfl | rfl <;> contradiction
  rw [sf_N2_Tr_node hti h0]
  refine ⟨hhdr, combine tag (combine tag C4.zero va) vb, ?_, by rw [haux]⟩
  rw [Nat.zero_add, hhl, har]
  have hfo := sf_N19_Fo_of_children n c tag [tag, 2] [] [ta, tb] [va, vb]
    (List.Forall₂.cons ha (List.Forall₂.cons hb List.Forall₂.nil)) C4.zero
  simpa [List.append_assoc, Nat.add_assoc] using hfo

theorem sf_N20_seq_fields (a b : C4) :
    (finish 1 0 (combine 1 (combine 1 C4.zero a) b)).t_num = a.t_num + b.t_num ∧
    (finish 1 0 (combine 1 (combine 1 C4.zero a) b)).toffoli = a.toffoli + b.toffoli ∧
    (finish 1 0 (combine 1 (combine 1 C4.zero a) b)).peak = max a.peak b.peak ∧
    (finish 1 0 (combine 1 (combine 1 C4.zero a) b)).live = max a.live b.live := by
  simp [finish, combine, C4.zero]

theorem sf_N20_par_exact_fields (a b : C4) :
    (finish 2 0 (combine 2 (combine 2 C4.zero a) b)).t_num = a.t_num + b.t_num ∧
    (finish 2 0 (combine 2 (combine 2 C4.zero a) b)).toffoli = a.toffoli + b.toffoli ∧
    (finish 2 0 (combine 2 (combine 2 C4.zero a) b)).peak =
      max (max a.peak a.live + b.live) (b.peak + a.live) ∧
    (finish 2 0 (combine 2 (combine 2 C4.zero a) b)).live = a.live + b.live := by
  simp [finish, combine, C4.zero, Nat.max_comm]

theorem sf_N21_overlay_Tr (n : Nat) (c : List NC) (scope form : Nat) (ta : List Nat) (va : C4)
    (ha : sf_Tr n ta c 0 va ta.length) :
    sf_Tr n ([9, scope, form] ++ ta) c 0 (finish 9 0 (combine 9 C4.zero va))
      (3 + ta.length) := by
  have hti : ([9, scope, form] ++ ta)[0]? = some 9 := rfl
  have hhl : hdrLen ([9, scope, form] ++ ta) 0 = 3 := rfl
  have har : arity ([9, scope, form] ++ ta) 0 = 1 := rfl
  have haux : aux ([9, scope, form] ++ ta) 0 = 0 := rfl
  have hhdr : header n ([9, scope, form] ++ ta) 0 := by
    refine ⟨9, hti, by omega, by rw [hhl]; simp, ?_, ?_, ?_, ?_⟩
    · intro h; nomatch h
    · rintro (h | h | h) <;> contradiction
    · rintro (h | h) <;> contradiction
    · intro h; nomatch h
  rw [sf_N2_Tr_node hti (by decide)]
  refine ⟨hhdr, combine 9 C4.zero va, ?_, by rw [haux]⟩
  rw [Nat.zero_add, hhl, har]
  have hfo := sf_N19_Fo_of_children n c 9 [9, scope, form] [] [ta] [va]
    (List.Forall₂.cons ha List.Forall₂.nil) C4.zero
  simpa [List.append_assoc] using hfo

theorem sf_N21_overlay_fields (a : C4) :
    (finish 9 0 (combine 9 C4.zero a)).t_num = a.t_num ∧
    (finish 9 0 (combine 9 C4.zero a)).toffoli = a.toffoli ∧
    (finish 9 0 (combine 9 C4.zero a)).peak = a.peak ∧
    (finish 9 0 (combine 9 C4.zero a)).live = a.live := by
  simp [finish, combine, C4.zero]

theorem sf_N22_treenode_Tr (n : Nat) (c : List NC) (a lo hi : Nat) (ha : 2 ≤ a)
    (ts : List (List Nat)) (vs : List C4) (hcs : ts.length = a)
    (h : List.Forall₂ (fun ta v => sf_Tr n ta c 0 v ta.length) ts vs) :
    sf_Tr n ([6, a, lo, hi] ++ ts.flatten) c 0
      (finish 6 (lo + hi * 4294967296) (vs.foldl (combine 6) C4.zero))
      (4 + ts.flatten.length) := by
  subst hcs
  have hti : ([6, ts.length, lo, hi] ++ ts.flatten)[0]? = some 6 := rfl
  have hhl : hdrLen ([6, ts.length, lo, hi] ++ ts.flatten) 0 = 4 := rfl
  have har : arity ([6, ts.length, lo, hi] ++ ts.flatten) 0 = ts.length := rfl
  have haux : aux ([6, ts.length, lo, hi] ++ ts.flatten) 0 = lo + hi * 4294967296 := rfl
  have hhdr : header n ([6, ts.length, lo, hi] ++ ts.flatten) 0 := by
    refine ⟨6, hti, by omega, by rw [hhl]; simp, ?_, ?_, ?_, fun _ => ha⟩
    · intro hc; nomatch hc
    · rintro (hc | hc | hc) <;> contradiction
    · rintro (hc | hc) <;> contradiction
  rw [sf_N2_Tr_node hti (by decide)]
  refine ⟨hhdr, vs.foldl (combine 6) C4.zero, ?_, by rw [haux]⟩
  rw [Nat.zero_add, hhl, har]
  have hfo := sf_N19_Fo_of_children n c 6 [6, ts.length, lo, hi] [] ts vs h C4.zero
  rw [List.append_nil] at hfo
  exact hfo

private theorem foldl_combine6 (vs : List C4) (acc : C4) :
    (vs.foldl (combine 6) acc).t_num = acc.t_num + (vs.map (·.t_num)).sum ∧
    (vs.foldl (combine 6) acc).toffoli = acc.toffoli + (vs.map (·.toffoli)).sum ∧
    (vs.foldl (combine 6) acc).peak = (vs.map (·.peak)).foldl max acc.peak ∧
    (vs.foldl (combine 6) acc).live = (vs.map (·.live)).foldl max acc.live := by
  induction vs generalizing acc with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    obtain ⟨h1, h2, h3, h4⟩ := ih (combine 6 acc v)
    rw [h1, h2, h3, h4]
    have hc : combine 6 acc v =
      { t_num := acc.t_num + v.t_num, toffoli := acc.toffoli + v.toffoli,
        peak := max acc.peak v.peak, live := max acc.live v.live,
        dep := max acc.dep v.dep } := rfl
    rw [hc]
    dsimp only
    exact ⟨by omega, by omega, rfl, rfl⟩

theorem sf_N22_treenode_fields (x : Nat) (vs : List C4) :
    (finish 6 x (vs.foldl (combine 6) C4.zero)).t_num = (vs.map (·.t_num)).sum ∧
    (finish 6 x (vs.foldl (combine 6) C4.zero)).toffoli = (vs.map (·.toffoli)).sum ∧
    (finish 6 x (vs.foldl (combine 6) C4.zero)).peak = (vs.map (·.peak)).foldl max 0 + x ∧
    (finish 6 x (vs.foldl (combine 6) C4.zero)).live = (vs.map (·.live)).foldl max 0 + x := by
  obtain ⟨h1, h2, h3, h4⟩ := foldl_combine6 vs C4.zero
  have hz : C4.zero.t_num = 0 ∧ C4.zero.toffoli = 0 ∧ C4.zero.peak = 0 ∧ C4.zero.live = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [hz.1, zero_add] at h1
  rw [hz.2.1, zero_add] at h2
  rw [hz.2.2.1] at h3
  rw [hz.2.2.2] at h4
  simp [finish, h1, h2, h3, h4]


/-! ### N7: representation, invariant, measure -/

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

@[ext] theorem C4.ext {a b : C4}
    (h1 : a.t_num = b.t_num) (h2 : a.toffoli = b.toffoli)
    (h3 : a.peak = b.peak) (h4 : a.live = b.live) (h5 : a.dep = b.dep) : a = b := by
  cases a; cases b; simp_all

private theorem u32_max_val : U32.max = 4294967295 := by scalar_tac
private theorem u64_max_val : U64.max = 18446744073709551615 := by scalar_tac
private theorem u128_max_val : U128.max = 340282366920938463463374607431768211455 := by scalar_tac

private theorem cast_u32_usize_val (x : Std.U32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val ≤ U32.max := by scalar_tac
  rw [u32_max_val] at hx
  cases h : System.Platform.numBits_eq with
  | inl h32 => simp [UScalarTy.numBits, h32]
  | inr h64 => simp [UScalarTy.numBits, h64]; omega

private theorem cast_u32_u64_val (x : Std.U32) :
    (UScalar.cast .U64 x).val = x.val :=
  U32.cast_U64_val_eq x

private theorem cast_u64_u128_val (x : Std.U64) :
    (UScalar.cast .U128 x).val = x.val :=
  U64.cast_U128_val_eq x

def sf_valC4 (v : Val) : C4 :=
  ⟨v.t_num.val, v.toffoli.val, v.peak.val, v.live.val, v.dep.val⟩

theorem sf_valC4_fits (v : Val) : fits (sf_valC4 v) := by
  unfold fits sf_valC4
  have h1 : v.t_num.val ≤ U128.max := by scalar_tac
  have h2 : v.toffoli.val ≤ U128.max := by scalar_tac
  have h3 : v.peak.val ≤ U64.max := by scalar_tac
  have h4 : v.live.val ≤ U64.max := by scalar_tac
  rw [u128_max_val] at h1 h2
  rw [u64_max_val] at h3 h4
  have p128 : 2 ^ 128 - 1 = 340282366920938463463374607431768211455 := by norm_num
  have p64 : 2 ^ 64 - 1 = 18446744073709551615 := by norm_num
  exact ⟨by omega, by omega, by omega, by omega⟩

def sf_frameS (f : Frame) : sf_FrameS :=
  ⟨f.tag.val, f.aux.val, f.rem.val, sf_valC4 f.acc⟩

def sf_fr (frames : Array Frame 256#usize) (k : Nat) : sf_FrameS :=
  ((frames.val[k]?).map sf_frameS).getD ⟨0, 0, 0, C4.zero⟩

def sf_Inv (n : Nat) (t : List Nat) (c : List NC) (frames : Array Frame 256#usize)
    (d i : Nat) (absorbing : Bool) (v1 : Val) : Prop :=
  i ≤ t.length ∧ d ≤ 256 ∧
  (∀ k, k < d → 1 ≤ (sf_fr frames k).tag ∧ (sf_fr frames k).tag ≤ 9 ∧
      (((sf_fr frames k).tag = 5 ∨ (sf_fr frames k).tag = 7) → 1 ≤ (sf_fr frames k).aux) ∧
      (sf_fr frames k).acc.dep + k + 1 ≤ 256) ∧
  (absorbing = false → 0 < d → 1 ≤ (sf_fr frames (d - 1)).rem) ∧
  (absorbing = true → v1.dep.val + d ≤ 256) ∧
  (∀ R : C4 × Nat, sf_Tr n t c 0 R.1 R.2 ↔
      sf_Den n t c (sf_fr frames) d absorbing (sf_valC4 v1) i R)

def sf_mu (len d i : Nat) (absorbing : Bool) : Nat :=
  (len - i) * 600 + 2 * d + (if absorbing then 1 else 0)

def sf_LeafOK (costs : Slice NodeCost) (n ind : Std.Usize) (c : List NC) : Prop :=
  ∀ idx : Std.Usize, idx.val < n.val →
    ∃ r, leaf_val costs n ind idx = ok r ∧ sf_valC4 r = NC.leaf c idx.val

def sf_CorePost (n : Nat) (t : List Nat) (c : List NC) (den : Nat) :
    core.result.Result FoldOut FoldError → Prop
  | .Ok o => ∃ V, sf_Tr n t c 0 V t.length ∧ V.dep ≤ 256 ∧ fits V ∧
      o.t_num.val = V.t_num ∧ o.t_ceil.val = ceilDiv V.t_num den ∧
      o.toffoli.val = V.toffoli ∧ o.peak.val = V.peak ∧ o.live.val = V.live
  | .Err .Malformed => ¬ ∃ V, sf_Tr n t c 0 V t.length
  | .Err .TooDeep => (¬ ∃ V, sf_Tr n t c 0 V t.length) ∨
      ∀ V, sf_Tr n t c 0 V t.length → 256 < V.dep
  | .Err .Overflow => ¬ ∃ V, sf_Tr n t c 0 V t.length ∧ fits V

/-! ### N8: `read_header` -/

private theorem lift_wp {α : Type} (x : α) : lift x ⦃ r => r = x ⦄ := by
  simp [lift, WP.spec_ok]

private theorem ofTokens_len (tokens : Slice Std.U32) :
    (ofTokens tokens).length = tokens.val.length := by
  simp [ofTokens]

private theorem ofTokens_getElem? (tokens : Slice Std.U32) {i : Nat} (hi : i < tokens.val.length) :
    (ofTokens tokens)[i]? = some (tokens.val[i]'hi).val ∧
    ((ofTokens tokens)[i]?).getD 0 = (tokens.val[i]'hi).val := by
  simp [ofTokens, List.getElem?_eq_getElem hi]

private theorem read_header_wp (tokens : Slice Std.U32) (n_nodes i : Std.Usize)
    (hi : i.val < (ofTokens tokens).length) :
    read_header tokens n_nodes i ⦃ o =>
      (o = none → ¬ header n_nodes.val (ofTokens tokens) i.val) ∧
      (∀ h ar ax, o = some (h, ar, ax) →
        header n_nodes.val (ofTokens tokens) i.val ∧
        h.val = hdrLen (ofTokens tokens) i.val ∧
        ar.val = arity (ofTokens tokens) i.val ∧
        ax.val = aux (ofTokens tokens) i.val) ⦄ := by
  unfold read_header
  have hi_tok : i.val < tokens.length := by
    have : tokens.length = tokens.val.length := rfl
    rw [this, ← ofTokens_len]; exact hi
  have hi_val : i.val < tokens.val.length := by rw [← ofTokens_len]; exact hi
  apply WP.spec_bind (Slice.index_usize_spec tokens i hi_tok); intro tag htag
  have hti : (ofTokens tokens)[i.val]? = some tag.val := by
    rw [(ofTokens_getElem? tokens hi_val).1, htag]
  by_cases ht4 : tag = 4#u32
  · rw [ite_eq_left ht4, WP.spec_ok]
    have htv : tag.val = 4 := by rw [ht4]; decide
    have hhl : hdrLen (ofTokens tokens) i.val = 1 := by unfold hdrLen; rw [hti, htv]; rfl
    have har : arity (ofTokens tokens) i.val = 1 := by unfold arity; rw [hti, htv]; rfl
    have haux : aux (ofTokens tokens) i.val = 0 := by unfold aux; rw [hti, htv]; rfl
    refine ⟨by simp, fun h ar ax heq => ?_⟩
    injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    have h1u : (1#usize : Std.Usize).val = 1 := by decide
    have h1_64 : (1#u64 : Std.U64).val = 1 := by decide
    have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
    refine ⟨⟨4, by rw [hti, htv], by omega, by omega, ?_, ?_, ?_, ?_⟩,
      by omega, by omega, by omega⟩
    · intro hc; nomatch hc
    · rintro (hc | hc | hc) <;> contradiction
    · rintro (hc | hc) <;> contradiction
    · intro hc; nomatch hc
  · rw [ite_eq_right ht4]
    have htv_ne4 : tag.val ≠ 4 := fun h => ht4 (UScalar.eq_of_val_eq h)
    by_cases ht9 : tag > 9#u32
    · rw [ite_eq_left ht9, WP.spec_ok]
      have htv9 : 9 < tag.val := by scalar_tac
      refine ⟨fun _ ⟨t', ht', hle9, _⟩ => ?_, by simp⟩
      rw [hti] at ht'; injection ht' with ht'; omega
    · rw [ite_eq_right ht9]
      have htv9 : tag.val ≤ 9 := by scalar_tac
      have hsub_ok : i.val ≤ (Slice.len tokens).val := by scalar_tac
      apply WP.spec_bind (Usize.sub_spec hsub_ok); intro avail havail
      have havail_eq : avail.val = (ofTokens tokens).length - i.val := by
        rw [ofTokens_len]; scalar_tac
      have hhl_ge2 : 2 ≤ hdrLen (ofTokens tokens) i.val := by
        unfold hdrLen; rw [hti]
        split
        · rename_i heq; injection heq with h; exact absurd h htv_ne4
        · omega
        · omega
        · omega
        · omega
        · omega
      by_cases hav2 : avail < 2#usize
      · rw [ite_eq_left hav2, WP.spec_ok]
        have : avail.val < 2 := by scalar_tac
        refine ⟨fun _ ⟨_, _, _, hlen, _⟩ => by omega, by simp⟩
      · rw [ite_eq_right hav2]
        have hav_ge2 : 2 ≤ avail.val := by scalar_tac
        have hi1_lt : i.val + 1 < (ofTokens tokens).length := by omega
        have hi1_val : i.val + 1 < tokens.val.length := by rw [← ofTokens_len]; exact hi1_lt
        have hadd1_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
        apply WP.spec_bind (Usize.add_spec hadd1_ok); intro i2 hi2
        have hi2_eq : i2.val = i.val + 1 := by
          have : (1#usize : Std.Usize).val = 1 := by decide
          omega
        have hi2_tok : i2.val < tokens.length := by
          have : tokens.length = tokens.val.length := rfl
          omega
        have hi2_val : i2.val < tokens.val.length := by omega
        apply WP.spec_bind (Slice.index_usize_spec tokens i2 hi2_tok); intro p1 hp1
        have hp1_get : ((ofTokens tokens)[i.val + 1]?).getD 0 = p1.val := by
          rw [← hi2_eq, (ofTokens_getElem? tokens hi2_val).2, hp1]
        by_cases ht0 : tag = 0#u32
        · rw [ite_eq_left ht0]
          simp only [lift, bind_ok]
          have htv0 : tag.val = 0 := by rw [ht0]; decide
          have hi3_val : (UScalar.cast .Usize p1).val = p1.val := cast_u32_usize_val p1
          have hhl : hdrLen (ofTokens tokens) i.val = 2 := by unfold hdrLen; rw [hti, htv0]; rfl
          have har : arity (ofTokens tokens) i.val = 0 := by unfold arity; rw [hti, htv0]; rfl
          have haux : aux (ofTokens tokens) i.val = 0 := by unfold aux; rw [hti, htv0]; rfl
          by_cases hlt_n : UScalar.cast .Usize p1 < n_nodes
          · rw [ite_eq_left hlt_n, WP.spec_ok]
            have hp1_lt : p1.val < n_nodes.val := by scalar_tac
            refine ⟨by simp, fun h ar ax heq => ?_⟩
            injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            have h2u : (2#usize : Std.Usize).val = 2 := by decide
            have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
            refine ⟨⟨0, by rw [hti, htv0], by omega, by omega, ?_, ?_, ?_, ?_⟩,
              by omega, by omega, by omega⟩
            · intro _; rw [hp1_get]; exact hp1_lt
            · rintro (hc | hc | hc) <;> contradiction
            · rintro (hc | hc) <;> contradiction
            · intro hc; nomatch hc
          · rw [ite_eq_right hlt_n, WP.spec_ok]
            have hp1_ge : n_nodes.val ≤ p1.val := by scalar_tac
            refine ⟨fun _ ⟨t', ht', _, _, h0_lt, _⟩ => ?_, by simp⟩
            rw [hti, htv0] at ht'; injection ht' with ht'
            have := h0_lt ht'.symm
            rw [hp1_get] at this; omega
        · rw [ite_eq_right ht0]
          have htv_ne0 : tag.val ≠ 0 := fun h => ht0 (UScalar.eq_of_val_eq h)
          by_cases ht1 : tag = 1#u32
          · rw [ite_eq_left ht1]
            have htv1 : tag.val = 1 := by rw [ht1]; decide
            have hhl : hdrLen (ofTokens tokens) i.val = 2 := by unfold hdrLen; rw [hti, htv1]; rfl
            have har : arity (ofTokens tokens) i.val = p1.val := by
              unfold arity; rw [hti, htv1, hp1_get]; rfl
            have haux : aux (ofTokens tokens) i.val = 0 := by unfold aux; rw [hti, htv1]; rfl
            by_cases hp1_ge1 : p1 >= 1#u32
            · rw [ite_eq_left hp1_ge1]
              simp only [lift, bind_ok, WP.spec_ok]
              have hp1_pos : 1 ≤ p1.val := by scalar_tac
              refine ⟨by simp, fun h ar ax heq => ?_⟩
              injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
              have h2u : (2#usize : Std.Usize).val = 2 := by decide
              have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
              have hcast : (UScalar.cast .U64 p1).val = p1.val := cast_u32_u64_val p1
              refine ⟨⟨1, by rw [hti, htv1], by omega, by omega, ?_, ?_, ?_, ?_⟩,
                by omega, by omega, by omega⟩
              · intro hc; nomatch hc
              · intro _; rw [hp1_get]; exact hp1_pos
              · rintro (hc | hc) <;> contradiction
              · intro hc; nomatch hc
            · rw [ite_eq_right hp1_ge1, WP.spec_ok]
              have hp1_0 : p1.val < 1 := by scalar_tac
              refine ⟨fun _ ⟨t', ht', _, _, _, h123, _⟩ => ?_, by simp⟩
              rw [hti, htv1] at ht'; injection ht' with ht'; subst ht'
              have := h123 (Or.inl rfl); rw [hp1_get] at this; omega
          · rw [ite_eq_right ht1]
            have htv_ne1 : tag.val ≠ 1 := fun h => ht1 (UScalar.eq_of_val_eq h)
            by_cases ht2 : tag = 2#u32
            · rw [ite_eq_left ht2]
              have htv2 : tag.val = 2 := by rw [ht2]; decide
              have hhl : hdrLen (ofTokens tokens) i.val = 2 := by unfold hdrLen; rw [hti, htv2]; rfl
              have har : arity (ofTokens tokens) i.val = p1.val := by
                unfold arity; rw [hti, htv2, hp1_get]; rfl
              have haux : aux (ofTokens tokens) i.val = 0 := by unfold aux; rw [hti, htv2]; rfl
              by_cases hp1_ge1 : p1 >= 1#u32
              · rw [ite_eq_left hp1_ge1]
                simp only [lift, bind_ok, WP.spec_ok]
                have hp1_pos : 1 ≤ p1.val := by scalar_tac
                refine ⟨by simp, fun h ar ax heq => ?_⟩
                injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                have h2u : (2#usize : Std.Usize).val = 2 := by decide
                have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
                have hcast : (UScalar.cast .U64 p1).val = p1.val := cast_u32_u64_val p1
                refine ⟨⟨2, by rw [hti, htv2], by omega, by omega, ?_, ?_, ?_, ?_⟩,
                  by omega, by omega, by omega⟩
                · intro hc; nomatch hc
                · intro _; rw [hp1_get]; exact hp1_pos
                · rintro (hc | hc) <;> contradiction
                · intro hc; nomatch hc
              · rw [ite_eq_right hp1_ge1, WP.spec_ok]
                have hp1_0 : p1.val < 1 := by scalar_tac
                refine ⟨fun _ ⟨t', ht', _, _, _, h123, _⟩ => ?_, by simp⟩
                rw [hti, htv2] at ht'; injection ht' with ht'; subst ht'
                have := h123 (Or.inr (Or.inl rfl)); rw [hp1_get] at this; omega
            · rw [ite_eq_right ht2]
              have htv_ne2 : tag.val ≠ 2 := fun h => ht2 (UScalar.eq_of_val_eq h)
              by_cases ht3 : tag = 3#u32
              · rw [ite_eq_left ht3]
                have htv3 : tag.val = 3 := by rw [ht3]; decide
                have hhl : hdrLen (ofTokens tokens) i.val = 2 := by unfold hdrLen; rw [hti, htv3]; rfl
                have har : arity (ofTokens tokens) i.val = 1 := by unfold arity; rw [hti, htv3]; rfl
                have haux : aux (ofTokens tokens) i.val = 0 := by unfold aux; rw [hti, htv3]; rfl
                by_cases hp1_ge1 : p1 >= 1#u32
                · rw [ite_eq_left hp1_ge1, WP.spec_ok]
                  have hp1_pos : 1 ≤ p1.val := by scalar_tac
                  refine ⟨by simp, fun h ar ax heq => ?_⟩
                  injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                  have h2u : (2#usize : Std.Usize).val = 2 := by decide
                  have h1_64 : (1#u64 : Std.U64).val = 1 := by decide
                  have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
                  refine ⟨⟨3, by rw [hti, htv3], by omega, by omega, ?_, ?_, ?_, ?_⟩,
                    by omega, by omega, by omega⟩
                  · intro hc; nomatch hc
                  · intro _; rw [hp1_get]; exact hp1_pos
                  · rintro (hc | hc) <;> contradiction
                  · intro hc; nomatch hc
                · rw [ite_eq_right hp1_ge1, WP.spec_ok]
                  have hp1_0 : p1.val < 1 := by scalar_tac
                  refine ⟨fun _ ⟨t', ht', _, _, _, h123, _⟩ => ?_, by simp⟩
                  rw [hti, htv3] at ht'; injection ht' with ht'; subst ht'
                  have := h123 (Or.inr (Or.inr rfl)); rw [hp1_get] at this; omega
              · rw [ite_eq_right ht3]
                have htv_ne3 : tag.val ≠ 3 := fun h => ht3 (UScalar.eq_of_val_eq h)
                by_cases ht8 : tag = 8#u32
                · rw [ite_eq_left ht8, WP.spec_ok]
                  have htv8 : tag.val = 8 := by rw [ht8]; decide
                  have hhl : hdrLen (ofTokens tokens) i.val = 2 := by unfold hdrLen; rw [hti, htv8]; rfl
                  have har : arity (ofTokens tokens) i.val = 1 := by unfold arity; rw [hti, htv8]; rfl
                  have haux : aux (ofTokens tokens) i.val = 0 := by unfold aux; rw [hti, htv8]; rfl
                  refine ⟨by simp, fun h ar ax heq => ?_⟩
                  injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                  have h2u : (2#usize : Std.Usize).val = 2 := by decide
                  have h1_64 : (1#u64 : Std.U64).val = 1 := by decide
                  have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
                  refine ⟨⟨8, by rw [hti, htv8], by omega, by omega, ?_, ?_, ?_, ?_⟩,
                    by omega, by omega, by omega⟩
                  · intro hc; nomatch hc
                  · rintro (hc | hc | hc) <;> contradiction
                  · rintro (hc | hc) <;> contradiction
                  · intro hc; nomatch hc
                · rw [ite_eq_right ht8]
                  have htv_ne8 : tag.val ≠ 8 := fun h => ht8 (UScalar.eq_of_val_eq h)
                  by_cases ht5 : tag = 5#u32
                  · rw [ite_eq_left ht5]
                    have htv5 : tag.val = 5 := by rw [ht5]; decide
                    have hhl : hdrLen (ofTokens tokens) i.val = 3 := by unfold hdrLen; rw [hti, htv5]; rfl
                    have har : arity (ofTokens tokens) i.val = 1 := by unfold arity; rw [hti, htv5]; rfl
                    by_cases hav3 : avail < 3#usize
                    · rw [ite_eq_left hav3, WP.spec_ok]
                      have : avail.val < 3 := by scalar_tac
                      refine ⟨fun _ ⟨_, _, _, hlen, _⟩ => by omega, by simp⟩
                    · rw [ite_eq_right hav3]
                      have hav_ge3 : 3 ≤ avail.val := by scalar_tac
                      have hi2_lt : i.val + 2 < (ofTokens tokens).length := by omega
                      have hi2_val' : i.val + 2 < tokens.val.length := by rw [← ofTokens_len]; exact hi2_lt
                      have hadd2_ok : i.val + (2#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
                      apply WP.spec_bind (Usize.add_spec hadd2_ok); intro i3 hi3
                      have hi3_eq : i3.val = i.val + 2 := by
                        have : (2#usize : Std.Usize).val = 2 := by decide
                        omega
                      have hi3_tok : i3.val < tokens.length := by
                        have : tokens.length = tokens.val.length := rfl
                        omega
                      have hi3_val : i3.val < tokens.val.length := by omega
                      apply WP.spec_bind (Slice.index_usize_spec tokens i3 hi3_tok); intro i4 hi4
                      simp only [lift, bind_ok]
                      have hi4_get : ((ofTokens tokens)[i.val + 1 + 1]?).getD 0 = i4.val := by
                        rw [show i.val + 1 + 1 = i3.val by omega, (ofTokens_getElem? tokens hi3_val).2, hi4]
                      have hhi_val : (UScalar.cast .U64 i4).val = i4.val := cast_u32_u64_val i4
                      have hi5_val : (UScalar.cast .U64 p1).val = p1.val := cast_u32_u64_val p1
                      have hi4_max : i4.val ≤ U32.max := by scalar_tac
                      have hp1_max : p1.val ≤ U32.max := by scalar_tac
                      rw [u32_max_val] at hi4_max hp1_max
                      have h429 : (4294967296#u64 : Std.U64).val = 4294967296 := by decide
                      have hmul_ok : (UScalar.cast .U64 i4).val * (4294967296#u64 : Std.U64).val ≤ U64.max := by
                        rw [hhi_val, h429, u64_max_val]; omega
                      apply WP.spec_bind (U64.mul_spec hmul_ok); intro i6 hi6
                      have haddk_ok : (UScalar.cast .U64 p1).val + i6.val ≤ U64.max := by
                        rw [hi5_val, hi6, hhi_val, h429, u64_max_val]; omega
                      apply WP.spec_bind (U64.add_spec haddk_ok); intro k hk
                      have hk_aux : k.val = aux (ofTokens tokens) i.val := by
                        unfold aux pair64
                        rw [hti, htv5, hp1_get, hi4_get, hk, hi5_val, hi6, hhi_val, h429]; rfl
                      by_cases hk1 : k >= 1#u64
                      · rw [ite_eq_left hk1, WP.spec_ok]
                        have hk_pos : 1 ≤ k.val := by scalar_tac
                        refine ⟨by simp, fun h ar ax heq => ?_⟩
                        injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                        have h3u : (3#usize : Std.Usize).val = 3 := by decide
                        have h1_64 : (1#u64 : Std.U64).val = 1 := by decide
                        refine ⟨⟨5, by rw [hti, htv5], by omega, by omega, ?_, ?_, ?_, ?_⟩,
                          by omega, by omega, hk_aux⟩
                        · intro hc; nomatch hc
                        · rintro (hc | hc | hc) <;> contradiction
                        · intro _; omega
                        · intro hc; nomatch hc
                      · rw [ite_eq_right hk1, WP.spec_ok]
                        have hk_0 : k.val < 1 := by scalar_tac
                        refine ⟨fun _ ⟨t', ht', _, _, _, _, h57, _⟩ => ?_, by simp⟩
                        rw [hti, htv5] at ht'; injection ht' with ht'; subst ht'
                        have := h57 (Or.inl rfl); omega
                  · rw [ite_eq_right ht5]
                    have htv_ne5 : tag.val ≠ 5 := fun h => ht5 (UScalar.eq_of_val_eq h)
                    by_cases ht7 : tag = 7#u32
                    · rw [ite_eq_left ht7]
                      have htv7 : tag.val = 7 := by rw [ht7]; decide
                      have hhl : hdrLen (ofTokens tokens) i.val = 3 := by unfold hdrLen; rw [hti, htv7]; rfl
                      have har : arity (ofTokens tokens) i.val = 1 := by unfold arity; rw [hti, htv7]; rfl
                      by_cases hav3 : avail < 3#usize
                      · rw [ite_eq_left hav3, WP.spec_ok]
                        have : avail.val < 3 := by scalar_tac
                        refine ⟨fun _ ⟨_, _, _, hlen, _⟩ => by omega, by simp⟩
                      · rw [ite_eq_right hav3]
                        have hav_ge3 : 3 ≤ avail.val := by scalar_tac
                        have hi2_lt : i.val + 2 < (ofTokens tokens).length := by omega
                        have hadd2_ok : i.val + (2#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
                        apply WP.spec_bind (Usize.add_spec hadd2_ok); intro i3 hi3
                        have hi3_eq : i3.val = i.val + 2 := by
                          have : (2#usize : Std.Usize).val = 2 := by decide
                          omega
                        have hi3_tok : i3.val < tokens.length := by
                          have : tokens.length = tokens.val.length := rfl
                          rw [this, ← ofTokens_len]; omega
                        have hi3_val : i3.val < tokens.val.length := by rw [← ofTokens_len]; omega
                        apply WP.spec_bind (Slice.index_usize_spec tokens i3 hi3_tok); intro i4 hi4
                        simp only [lift, bind_ok]
                        have hi4_get : ((ofTokens tokens)[i.val + 1 + 1]?).getD 0 = i4.val := by
                          rw [show i.val + 1 + 1 = i3.val by omega, (ofTokens_getElem? tokens hi3_val).2, hi4]
                        have hhi_val : (UScalar.cast .U64 i4).val = i4.val := cast_u32_u64_val i4
                        have hi5_val : (UScalar.cast .U64 p1).val = p1.val := cast_u32_u64_val p1
                        have hi4_max : i4.val ≤ U32.max := by scalar_tac
                        have hp1_max : p1.val ≤ U32.max := by scalar_tac
                        rw [u32_max_val] at hi4_max hp1_max
                        have h429 : (4294967296#u64 : Std.U64).val = 4294967296 := by decide
                        have hmul_ok : (UScalar.cast .U64 i4).val * (4294967296#u64 : Std.U64).val ≤ U64.max := by
                          rw [hhi_val, h429, u64_max_val]; omega
                        apply WP.spec_bind (U64.mul_spec hmul_ok); intro i6 hi6
                        have haddk_ok : (UScalar.cast .U64 p1).val + i6.val ≤ U64.max := by
                          rw [hi5_val, hi6, hhi_val, h429, u64_max_val]; omega
                        apply WP.spec_bind (U64.add_spec haddk_ok); intro k hk
                        have hk_aux : k.val = aux (ofTokens tokens) i.val := by
                          unfold aux pair64
                          rw [hti, htv7, hp1_get, hi4_get, hk, hi5_val, hi6, hhi_val, h429]; rfl
                        by_cases hk1 : k >= 1#u64
                        · rw [ite_eq_left hk1, WP.spec_ok]
                          have hk_pos : 1 ≤ k.val := by scalar_tac
                          refine ⟨by simp, fun h ar ax heq => ?_⟩
                          injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                          have h3u : (3#usize : Std.Usize).val = 3 := by decide
                          have h1_64 : (1#u64 : Std.U64).val = 1 := by decide
                          refine ⟨⟨7, by rw [hti, htv7], by omega, by omega, ?_, ?_, ?_, ?_⟩,
                            by omega, by omega, hk_aux⟩
                          · intro hc; nomatch hc
                          · rintro (hc | hc | hc) <;> contradiction
                          · intro _; omega
                          · intro hc; nomatch hc
                        · rw [ite_eq_right hk1, WP.spec_ok]
                          have hk_0 : k.val < 1 := by scalar_tac
                          refine ⟨fun _ ⟨t', ht', _, _, _, _, h57, _⟩ => ?_, by simp⟩
                          rw [hti, htv7] at ht'; injection ht' with ht'; subst ht'
                          have := h57 (Or.inr rfl); omega
                    · rw [ite_eq_right ht7]
                      have htv_ne7 : tag.val ≠ 7 := fun h => ht7 (UScalar.eq_of_val_eq h)
                      by_cases ht9' : tag = 9#u32
                      · rw [ite_eq_left ht9']
                        have htv9' : tag.val = 9 := by rw [ht9']; decide
                        have hhl : hdrLen (ofTokens tokens) i.val = 3 := by unfold hdrLen; rw [hti, htv9']; rfl
                        have har : arity (ofTokens tokens) i.val = 1 := by unfold arity; rw [hti, htv9']; rfl
                        have haux : aux (ofTokens tokens) i.val = 0 := by unfold aux; rw [hti, htv9']; rfl
                        by_cases hav3 : avail < 3#usize
                        · rw [ite_eq_left hav3, WP.spec_ok]
                          have : avail.val < 3 := by scalar_tac
                          refine ⟨fun _ ⟨_, _, _, hlen, _⟩ => by omega, by simp⟩
                        · rw [ite_eq_right hav3, WP.spec_ok]
                          have : 3 ≤ avail.val := by scalar_tac
                          refine ⟨by simp, fun h ar ax heq => ?_⟩
                          injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                          have h3u : (3#usize : Std.Usize).val = 3 := by decide
                          have h1_64 : (1#u64 : Std.U64).val = 1 := by decide
                          have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
                          refine ⟨⟨9, by rw [hti, htv9'], by omega, by omega, ?_, ?_, ?_, ?_⟩,
                            by omega, by omega, by omega⟩
                          · intro hc; nomatch hc
                          · rintro (hc | hc | hc) <;> contradiction
                          · rintro (hc | hc) <;> contradiction
                          · intro hc; nomatch hc
                      · rw [ite_eq_right ht9']
                        have htv_ne9 : tag.val ≠ 9 := fun h => ht9' (UScalar.eq_of_val_eq h)
                        have htv6 : tag.val = 6 := by omega
                        have hhl : hdrLen (ofTokens tokens) i.val = 4 := by unfold hdrLen; rw [hti, htv6]; rfl
                        have har : arity (ofTokens tokens) i.val = p1.val := by
                          unfold arity; rw [hti, htv6, hp1_get]; rfl
                        by_cases hav4 : avail < 4#usize
                        · rw [ite_eq_left hav4, WP.spec_ok]
                          have : avail.val < 4 := by scalar_tac
                          refine ⟨fun _ ⟨_, _, _, hlen, _⟩ => by omega, by simp⟩
                        · rw [ite_eq_right hav4]
                          have hav_ge4 : 4 ≤ avail.val := by scalar_tac
                          by_cases hp1_lt2 : p1 < 2#u32
                          · rw [ite_eq_left hp1_lt2, WP.spec_ok]
                            have : p1.val < 2 := by scalar_tac
                            refine ⟨fun _ ⟨t', ht', _, _, _, _, _, h6⟩ => ?_, by simp⟩
                            rw [hti, htv6] at ht'; injection ht' with ht'; subst ht'
                            have := h6 rfl; rw [hp1_get] at this; omega
                          · rw [ite_eq_right hp1_lt2]
                            have hp1_ge2 : 2 ≤ p1.val := by scalar_tac
                            have hi3_lt : i.val + 3 < (ofTokens tokens).length := by omega
                            have hi2_lt : i.val + 2 < (ofTokens tokens).length := by omega
                            have hadd3_ok : i.val + (3#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
                            apply WP.spec_bind (Usize.add_spec hadd3_ok); intro i3 hi3
                            have hi3_eq : i3.val = i.val + 3 := by
                              have : (3#usize : Std.Usize).val = 3 := by decide
                              omega
                            have hi3_tok : i3.val < tokens.length := by
                              have : tokens.length = tokens.val.length := rfl
                              rw [this, ← ofTokens_len]; omega
                            have hi3_val : i3.val < tokens.val.length := by rw [← ofTokens_len]; omega
                            apply WP.spec_bind (Slice.index_usize_spec tokens i3 hi3_tok); intro i4 hi4
                            simp only [lift, bind_ok]
                            have hadd2_ok : i.val + (2#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
                            apply WP.spec_bind (Usize.add_spec hadd2_ok); intro i5 hi5
                            have hi5_eq : i5.val = i.val + 2 := by
                              have : (2#usize : Std.Usize).val = 2 := by decide
                              omega
                            have hi5_tok : i5.val < tokens.length := by
                              have : tokens.length = tokens.val.length := rfl
                              rw [this, ← ofTokens_len]; omega
                            have hi5_val : i5.val < tokens.val.length := by rw [← ofTokens_len]; omega
                            apply WP.spec_bind (Slice.index_usize_spec tokens i5 hi5_tok); intro i6 hi6
                            have hi6_get : ((ofTokens tokens)[i.val + 2]?).getD 0 = i6.val := by
                              rw [← hi5_eq, (ofTokens_getElem? tokens hi5_val).2, hi6]
                            have hi4_get : ((ofTokens tokens)[i.val + 2 + 1]?).getD 0 = i4.val := by
                              rw [show i.val + 2 + 1 = i3.val by omega, (ofTokens_getElem? tokens hi3_val).2, hi4]
                            have hhi_val : (UScalar.cast .U64 i4).val = i4.val := cast_u32_u64_val i4
                            have hi7_val : (UScalar.cast .U64 i6).val = i6.val := cast_u32_u64_val i6
                            have hi9_val : (UScalar.cast .U64 p1).val = p1.val := cast_u32_u64_val p1
                            have hi4_max : i4.val ≤ U32.max := by scalar_tac
                            have hi6_max : i6.val ≤ U32.max := by scalar_tac
                            rw [u32_max_val] at hi4_max hi6_max
                            have h429 : (4294967296#u64 : Std.U64).val = 4294967296 := by decide
                            have hmul_ok : (UScalar.cast .U64 i4).val * (4294967296#u64 : Std.U64).val ≤ U64.max := by
                              rw [hhi_val, h429, u64_max_val]; omega
                            apply WP.spec_bind (U64.mul_spec hmul_ok); intro i8 hi8
                            have haddfr_ok : (UScalar.cast .U64 i6).val + i8.val ≤ U64.max := by
                              rw [hi7_val, hi8, hhi_val, h429, u64_max_val]; omega
                            apply WP.spec_bind (U64.add_spec haddfr_ok); intro fr hfr
                            rw [WP.spec_ok]
                            have hfr_aux : fr.val = aux (ofTokens tokens) i.val := by
                              unfold aux pair64
                              rw [hti, htv6, hi6_get, hi4_get, hfr, hi7_val, hi8, hhi_val, h429]; rfl
                            constructor
                            · intro h; nomatch h
                            · intro h ar ax heq
                              injection heq with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                              have h4u : (4#usize : Std.Usize).val = 4 := by decide
                              refine ⟨⟨6, by rw [hti, htv6], by omega, by omega, ?_, ?_, ?_, ?_⟩,
                                by omega, by omega, hfr_aux⟩
                              · intro hc; nomatch hc
                              · rintro (hc | hc | hc) <;> contradiction
                              · rintro (hc | hc) <;> contradiction
                              · intro _; rw [hp1_get]; exact hp1_ge2

/-! ### N9: `leaf_val` against the two cost tables -/

theorem sf_N9_leaf_val_fold (costs : Slice NodeCost) (n ind idx : Std.Usize)
    (hn : n.val = costs.val.length) (hind : ind.val = n.val) (hidx : idx.val < n.val) :
    ∃ r, leaf_val costs n ind idx = ok r ∧ sf_valC4 r = NC.leaf (ofCosts costs) idx.val := by
  refine wp_to_exists ?_
  unfold leaf_val
  have hnot_lt : ¬ (ind < n) := by scalar_tac
  rw [ite_eq_right hnot_lt]
  have hidx_len : idx.val < costs.length := by
    have : costs.length = costs.val.length := rfl
    omega
  have hidx_val : idx.val < costs.val.length := by omega
  apply WP.spec_bind (Slice.index_usize_spec costs idx hidx_len)
  intro c hc
  rw [WP.spec_ok]
  unfold sf_valC4 NC.leaf ofCosts
  rw [List.getElem?_map, List.getElem?_eq_getElem hidx_val, ← hc]
  have : (0#u32 : Std.U32).val = 0 := by decide
  simp [this]

theorem sf_N9_leaf_val_occ (costs : Slice NodeCost) (n ind idx : Std.Usize)
    (hind : ind.val < n.val) (hidx : idx.val < n.val) :
    ∃ r, leaf_val costs n ind idx = ok r ∧
      sf_valC4 r = NC.leaf (indicator n.val ind.val) idx.val := by
  refine wp_to_exists ?_
  unfold leaf_val
  have hlt : ind < n := by scalar_tac
  rw [ite_eq_left hlt]
  have hind_get : (indicator n.val ind.val)[idx.val]? =
      some ⟨if idx.val = ind.val then 1 else 0, 0, 0, 0⟩ := by
    unfold indicator
    rw [List.getElem?_map, List.getElem?_range hidx]
    rfl
  have h1_128 : (1#u128 : Std.U128).val = 1 := by decide
  have h0_128 : (0#u128 : Std.U128).val = 0 := by decide
  have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
  have h0_32 : (0#u32 : Std.U32).val = 0 := by decide
  by_cases heq : idx = ind
  · rw [ite_eq_left heq, WP.spec_ok]
    have hval_eq : idx.val = ind.val := congrArg UScalar.val heq
    unfold NC.leaf sf_valC4
    rw [hind_get, ite_eq_left hval_eq]
    simp [h1_128, h0_128, h0_64, h0_32]
  · rw [ite_eq_right heq, WP.spec_ok]
    have hval_ne : idx.val ≠ ind.val := fun h => heq (UScalar.eq_of_val_eq h)
    unfold NC.leaf sf_valC4
    rw [hind_get, ite_eq_right hval_ne]
    simp [h0_128, h0_64, h0_32]

/-! ### N10 & N11: `combine_exec` and `finish_exec` -/

private theorem u128_checked_add_wp (x y : Std.U128) :
    lift (U128.checked_add x y) ⦃ o =>
      (o = none → 2 ^ 128 - 1 < x.val + y.val) ∧
      (∀ z, o = some z → x.val + y.val ≤ 2 ^ 128 - 1 ∧ z.val = x.val + y.val) ⦄ := by
  simp only [lift, WP.spec_ok]
  have h := U128.checked_add_bv_spec x y
  have p128 : 2 ^ 128 - 1 = U128.max := by rw [u128_max_val]; norm_num
  cases hca : U128.checked_add x y with
  | none =>
    rw [hca] at h
    exact ⟨fun _ => by omega, by simp⟩
  | some z =>
    rw [hca] at h
    exact ⟨by simp, fun r hr => by injection hr with hr; subst hr; exact ⟨by omega, h.2.1⟩⟩

private theorem u64_checked_add_wp (x y : Std.U64) :
    lift (U64.checked_add x y) ⦃ o =>
      (o = none → 2 ^ 64 - 1 < x.val + y.val) ∧
      (∀ z, o = some z → x.val + y.val ≤ 2 ^ 64 - 1 ∧ z.val = x.val + y.val) ⦄ := by
  simp only [lift, WP.spec_ok]
  have h := U64.checked_add_bv_spec x y
  have p64 : 2 ^ 64 - 1 = U64.max := by rw [u64_max_val]; norm_num
  cases hca : U64.checked_add x y with
  | none =>
    rw [hca] at h
    exact ⟨fun _ => by omega, by simp⟩
  | some z =>
    rw [hca] at h
    exact ⟨by simp, fun r hr => by injection hr with hr; subst hr; exact ⟨by omega, h.2.1⟩⟩

private theorem u128_checked_mul_wp (x y : Std.U128) :
    lift (U128.checked_mul x y) ⦃ o =>
      (o = none → 2 ^ 128 - 1 < x.val * y.val) ∧
      (∀ z, o = some z → x.val * y.val ≤ 2 ^ 128 - 1 ∧ z.val = x.val * y.val) ⦄ := by
  simp only [lift, WP.spec_ok]
  have h := U128.checked_mul_bv_spec x y
  have p128 : 2 ^ 128 - 1 = U128.max := by rw [u128_max_val]; norm_num
  cases hcm : U128.checked_mul x y with
  | none =>
    rw [hcm] at h
    exact ⟨fun _ => by omega, by simp⟩
  | some z =>
    rw [hcm] at h
    exact ⟨by simp, fun r hr => by injection hr with hr; subst hr; exact ⟨by omega, h.2.1⟩⟩

private theorem combine_exec_wp (tag : Std.U32) (a v : Val) :
    combine_exec tag a v ⦃ o =>
      (o = none → ¬ fits (combine tag.val (sf_valC4 a) (sf_valC4 v))) ∧
      (∀ r, o = some r →
        sf_valC4 r = combine tag.val (sf_valC4 a) (sf_valC4 v) ∧
        fits (sf_valC4 r)) ⦄ := by
  unfold combine_exec
  apply WP.spec_bind (u128_checked_add_wp a.t_num v.t_num)
  rintro (_ | x) ⟨hn0, hs0⟩
  · rw [WP.spec_ok]
    have hgt := hn0 rfl
    refine ⟨fun _ hf => ?_, by simp⟩
    unfold fits combine sf_valC4 at hf
    split_ifs at hf <;> (dsimp only at hf; omega)
  · obtain ⟨_, hx⟩ := hs0 x rfl
    apply WP.spec_bind (u128_checked_add_wp a.toffoli v.toffoli)
    rintro (_ | x1) ⟨hn1, hs1⟩
    · rw [WP.spec_ok]
      have hgt := hn1 rfl
      refine ⟨fun _ hf => ?_, by simp⟩
      unfold fits combine sf_valC4 at hf
      split_ifs at hf <;> (dsimp only at hf; omega)
    · obtain ⟨_, hx1⟩ := hs1 x1 rfl
      have hdep_wp : (if a.dep >= v.dep then ok a.dep else ok v.dep) ⦃ dep =>
          dep.val = max a.dep.val v.dep.val ⦄ := by
        split_ifs with hd <;> rw [WP.spec_ok]
        · have : v.dep.val ≤ a.dep.val := by scalar_tac
          omega
        · have : a.dep.val < v.dep.val := by scalar_tac
          omega
      apply WP.spec_bind hdep_wp; intro dep hdep
      by_cases ht2 : tag = 2#u32
      · rw [ite_eq_left ht2]
        have htv2 : tag.val = 2 := by rw [ht2]; decide
        apply WP.spec_bind (u64_checked_add_wp a.peak v.live)
        rintro (_ | x2) ⟨hn2, hs2⟩
        · rw [WP.spec_ok]
          have hgt := hn2 rfl
          refine ⟨fun _ hf => ?_, by simp⟩
          unfold fits combine sf_valC4 at hf
          rw [ite_eq_left htv2] at hf
          dsimp only at hf; omega
        · obtain ⟨_, hx2⟩ := hs2 x2 rfl
          apply WP.spec_bind (u64_checked_add_wp v.peak a.live)
          rintro (_ | x3) ⟨hn3, hs3⟩
          · rw [WP.spec_ok]
            have hgt := hn3 rfl
            refine ⟨fun _ hf => ?_, by simp⟩
            unfold fits combine sf_valC4 at hf
            rw [ite_eq_left htv2] at hf
            dsimp only at hf; omega
          · obtain ⟨_, hx3⟩ := hs3 x3 rfl
            apply WP.spec_bind (u64_checked_add_wp a.live v.live)
            rintro (_ | x4) ⟨hn4, hs4⟩
            · rw [WP.spec_ok]
              have hgt := hn4 rfl
              refine ⟨fun _ hf => ?_, by simp⟩
              unfold fits combine sf_valC4 at hf
              rw [ite_eq_left htv2] at hf
              dsimp only at hf; omega
            · obtain ⟨_, hx4⟩ := hs4 x4 rfl
              dsimp only
              split_ifs with hx23 <;> rw [WP.spec_ok]
              · have : x3.val ≤ x2.val := by scalar_tac
                refine ⟨by simp, fun r hr => ?_⟩
                injection hr with hr; subst hr
                refine ⟨?_, sf_valC4_fits _⟩
                unfold sf_valC4 combine
                rw [ite_eq_left htv2]
                ext <;> dsimp only <;> omega
              · have : x2.val < x3.val := by scalar_tac
                refine ⟨by simp, fun r hr => ?_⟩
                injection hr with hr; subst hr
                refine ⟨?_, sf_valC4_fits _⟩
                unfold sf_valC4 combine
                rw [ite_eq_left htv2]
                ext <;> dsimp only <;> omega
      · rw [ite_eq_right ht2]
        have htv_ne2 : tag.val ≠ 2 := fun h => ht2 (UScalar.eq_of_val_eq h)
        have hpeak_wp : (if a.peak >= v.peak then ok a.peak else ok v.peak) ⦃ pk =>
            pk.val = max a.peak.val v.peak.val ⦄ := by
          split_ifs with hp <;> rw [WP.spec_ok]
          · have : v.peak.val ≤ a.peak.val := by scalar_tac
            omega
          · have : a.peak.val < v.peak.val := by scalar_tac
            omega
        apply WP.spec_bind hpeak_wp; intro pk hpk
        split_ifs with hlv <;> rw [WP.spec_ok]
        · have : v.live.val ≤ a.live.val := by scalar_tac
          refine ⟨by simp, fun r hr => ?_⟩
          injection hr with hr; subst hr
          refine ⟨?_, sf_valC4_fits _⟩
          unfold sf_valC4 combine
          rw [ite_eq_right htv_ne2]
          ext <;> dsimp only <;> omega
        · have : a.live.val < v.live.val := by scalar_tac
          refine ⟨by simp, fun r hr => ?_⟩
          injection hr with hr; subst hr
          refine ⟨?_, sf_valC4_fits _⟩
          unfold sf_valC4 combine
          rw [ite_eq_right htv_ne2]
          ext <;> dsimp only <;> omega

private theorem finish_exec_wp (tag : Std.U32) (x : Std.U64) (a : Val)
    (hdep : a.dep.val + 1 ≤ 256) :
    finish_exec tag x a ⦃ o =>
      (o = none → ¬ fits (finish tag.val x.val (sf_valC4 a))) ∧
      (∀ r, o = some r →
        sf_valC4 r = finish tag.val x.val (sf_valC4 a) ∧
        fits (sf_valC4 r)) ⦄ := by
  unfold finish_exec
  have h1_32 : (1#u32 : Std.U32).val = 1 := by decide
  have hdep_ok : a.dep.val + (1#u32 : Std.U32).val ≤ U32.max := by
    rw [h1_32, u32_max_val]; omega
  apply WP.spec_bind (U32.add_spec hdep_ok); intro dep hdep_eq
  rw [h1_32] at hdep_eq
  have hx128 : (UScalar.cast .U128 x).val = x.val := cast_u64_u128_val x
  by_cases ht5 : tag = 5#u32
  · rw [ite_eq_left ht5]
    have htv5 : tag.val = 5 := by rw [ht5]; decide
    apply WP.spec_bind (lift_wp (UScalar.cast .U128 x)); rintro _ rfl
    apply WP.spec_bind (u128_checked_mul_wp a.t_num (UScalar.cast .U128 x))
    rintro (_ | y) ⟨hn0, hs0⟩
    · rw [WP.spec_ok]
      have hgt := hn0 rfl; rw [hx128] at hgt
      refine ⟨fun _ hf => ?_, by simp⟩
      unfold fits finish sf_valC4 at hf
      rw [ite_eq_left (Or.inl htv5)] at hf
      dsimp only at hf; omega
    · obtain ⟨_, hy⟩ := hs0 y rfl; rw [hx128] at hy
      apply WP.spec_bind (lift_wp (UScalar.cast .U128 x)); rintro _ rfl
      apply WP.spec_bind (u128_checked_mul_wp a.toffoli (UScalar.cast .U128 x))
      rintro (_ | y1) ⟨hn1, hs1⟩
      · rw [WP.spec_ok]
        have hgt := hn1 rfl; rw [hx128] at hgt
        refine ⟨fun _ hf => ?_, by simp⟩
        unfold fits finish sf_valC4 at hf
        rw [ite_eq_left (Or.inl htv5)] at hf
        dsimp only at hf; omega
      · obtain ⟨_, hy1⟩ := hs1 y1 rfl; rw [hx128] at hy1
        rw [WP.spec_ok]
        refine ⟨by simp, fun r hr => ?_⟩
        injection hr with hr; subst hr
        refine ⟨?_, sf_valC4_fits _⟩
        unfold sf_valC4 finish
        rw [ite_eq_left (Or.inl htv5)]
        ext <;> dsimp only <;> omega
  · rw [ite_eq_right ht5]
    have htv_ne5 : tag.val ≠ 5 := fun h => ht5 (UScalar.eq_of_val_eq h)
    by_cases ht7 : tag = 7#u32
    · rw [ite_eq_left ht7]
      have htv7 : tag.val = 7 := by rw [ht7]; decide
      apply WP.spec_bind (lift_wp (UScalar.cast .U128 x)); rintro _ rfl
      apply WP.spec_bind (u128_checked_mul_wp a.t_num (UScalar.cast .U128 x))
      rintro (_ | y) ⟨hn0, hs0⟩
      · rw [WP.spec_ok]
        have hgt := hn0 rfl; rw [hx128] at hgt
        refine ⟨fun _ hf => ?_, by simp⟩
        unfold fits finish sf_valC4 at hf
        rw [ite_eq_left (Or.inr htv7)] at hf
        dsimp only at hf; omega
      · obtain ⟨_, hy⟩ := hs0 y rfl; rw [hx128] at hy
        apply WP.spec_bind (lift_wp (UScalar.cast .U128 x)); rintro _ rfl
        apply WP.spec_bind (u128_checked_mul_wp a.toffoli (UScalar.cast .U128 x))
        rintro (_ | y1) ⟨hn1, hs1⟩
        · rw [WP.spec_ok]
          have hgt := hn1 rfl; rw [hx128] at hgt
          refine ⟨fun _ hf => ?_, by simp⟩
          unfold fits finish sf_valC4 at hf
          rw [ite_eq_left (Or.inr htv7)] at hf
          dsimp only at hf; omega
        · obtain ⟨_, hy1⟩ := hs1 y1 rfl; rw [hx128] at hy1
          rw [WP.spec_ok]
          refine ⟨by simp, fun r hr => ?_⟩
          injection hr with hr; subst hr
          refine ⟨?_, sf_valC4_fits _⟩
          unfold sf_valC4 finish
          rw [ite_eq_left (Or.inr htv7)]
          ext <;> dsimp only <;> omega
    · rw [ite_eq_right ht7]
      have htv_ne7 : tag.val ≠ 7 := fun h => ht7 (UScalar.eq_of_val_eq h)
      have htv_ne57 : ¬ (tag.val = 5 ∨ tag.val = 7) := by tauto
      by_cases ht6 : tag = 6#u32
      · rw [ite_eq_left ht6]
        have htv6 : tag.val = 6 := by rw [ht6]; decide
        apply WP.spec_bind (u64_checked_add_wp a.peak x)
        rintro (_ | y) ⟨hn0, hs0⟩
        · rw [WP.spec_ok]
          have hgt := hn0 rfl
          refine ⟨fun _ hf => ?_, by simp⟩
          unfold fits finish sf_valC4 at hf
          rw [ite_eq_right htv_ne57, ite_eq_left htv6] at hf
          dsimp only at hf; omega
        · obtain ⟨_, hy⟩ := hs0 y rfl
          apply WP.spec_bind (u64_checked_add_wp a.live x)
          rintro (_ | y1) ⟨hn1, hs1⟩
          · rw [WP.spec_ok]
            have hgt := hn1 rfl
            refine ⟨fun _ hf => ?_, by simp⟩
            unfold fits finish sf_valC4 at hf
            rw [ite_eq_right htv_ne57, ite_eq_left htv6] at hf
            dsimp only at hf; omega
          · obtain ⟨_, hy1⟩ := hs1 y1 rfl
            rw [WP.spec_ok]
            refine ⟨by simp, fun r hr => ?_⟩
            injection hr with hr; subst hr
            refine ⟨?_, sf_valC4_fits _⟩
            unfold sf_valC4 finish
            rw [ite_eq_right htv_ne57, ite_eq_left htv6]
            ext <;> dsimp only <;> omega
      · rw [ite_eq_right ht6, WP.spec_ok]
        have htv_ne6 : tag.val ≠ 6 := fun h => ht6 (UScalar.eq_of_val_eq h)
        refine ⟨by simp, fun r hr => ?_⟩
        injection hr with hr; subst hr
        refine ⟨?_, sf_valC4_fits _⟩
        unfold sf_valC4 finish
        rw [ite_eq_right htv_ne57, ite_eq_right htv_ne6]
        ext <;> dsimp only
        omega


/-! ### N12 & N13: `core_loop.body` (all 5 branches) -/

open ControlFlow

private theorem frames_len (frames : Array Frame 256#usize) : frames.val.length = 256 := by
  have h256 : (256#usize : Std.Usize).val = 256 := by decide
  have := frames.property
  omega

private theorem sf_fr_index (frames : Array Frame 256#usize) (k : Std.Usize) (f : Frame)
    (hk : k.val < 256) (hf : f = frames.val[k.val]'(by rw [frames_len]; exact hk)) :
    sf_fr frames k.val = sf_frameS f := by
  unfold sf_fr
  have hlen : k.val < frames.val.length := by rw [frames_len]; exact hk
  rw [List.getElem?_eq_getElem hlen, ← hf]
  rfl

private theorem sf_fr_set (frames : Array Frame 256#usize) (k : Std.Usize) (f : Frame)
    (hk : k.val < 256) :
    sf_fr (frames.set k f) = sf_upd (sf_fr frames) k.val (sf_frameS f) := by
  funext m
  unfold sf_fr sf_upd
  rw [Array.set_val_eq]
  have hlen : k.val < frames.val.length := by rw [frames_len]; exact hk
  by_cases hm : m = k.val
  · subst hm
    rw [ite_eq_left rfl, List.getElem?_set_self hlen]
    rfl
  · rw [ite_eq_right hm, List.getElem?_set_ne (Ne.symm hm)]

private theorem sf_DenNA_first_Tr {n : Nat} {t : List Nat} {c : List NC}
    {fr : Nat → sf_FrameS} {d i : Nat} {R : C4 × Nat}
    (hrem : 0 < d → 1 ≤ (fr (d - 1)).rem)
    (hden : sf_DenNA n t c fr d i R) :
    ∃ v j, sf_Tr n t c i v j := by
  cases d with
  | zero => exact ⟨R.1, R.2, hden⟩
  | succ k =>
    rcases hden with ⟨acc'', j, hfo, _⟩
    have hr1 : 1 ≤ (fr k).rem := hrem (Nat.succ_pos k)
    have hrem_eq : (fr k).rem = ((fr k).rem - 1) + 1 := by omega
    rw [hrem_eq] at hfo
    obtain ⟨w, m, htr, _⟩ := sf_N2_Fo_succ.mp hfo
    exact ⟨w, m, htr⟩

private theorem sf_Tr_requires_header {n : Nat} {t : List Nat} {c : List NC}
    {i : Nat} {v : C4} {j : Nat} (htr : sf_Tr n t c i v j) :
    header n t i := by
  obtain ⟨_, _, tag, hti, _⟩ := sf_N2_Tr_span htr
  by_cases h0 : tag = 0
  · subst h0; exact ((sf_N2_Tr_leaf hti).mp htr).1
  · exact ((sf_N2_Tr_node hti h0).mp htr).1

theorem sf_N13_body_spec (v : Val) (tokens : Slice Std.U32) (n : Std.Usize)
    (costs : Slice NodeCost) (ind : Std.Usize) (den : Std.U128)
    (frames : Array Frame 256#usize) (d i : Std.Usize) (absorbing : Bool) (v1 : Val)
    (c : List NC) (hden : 1 ≤ den.val) (hv : sf_valC4 v = C4.zero)
    (hLeaf : sf_LeafOK costs n ind c)
    (hInv : sf_Inv n.val (ofTokens tokens) c frames d.val i.val absorbing v1) :
    ∃ x, core_loop.body v tokens n costs ind den frames d i absorbing v1 = ok x ∧
      (match x with
       | .done r => sf_CorePost n.val (ofTokens tokens) c den.val r
       | .cont (frames', d', i', absorbing', v1') =>
           sf_Inv n.val (ofTokens tokens) c frames' d'.val i'.val absorbing' v1' ∧
           sf_mu (ofTokens tokens).length d'.val i'.val absorbing' <
             sf_mu (ofTokens tokens).length d.val i.val absorbing) := by
  refine wp_to_exists ?_
  unfold core_loop.body
  cases absorbing with
  | true =>
    simp only [ite_true]
    by_cases hd0 : d = 0#usize
    · rw [ite_eq_left hd0]
      have hd_val : d.val = 0 := by rw [hd0]; decide
      rcases hInv with ⟨hi_le, _, _, _, hv1_dep, hiff⟩
      rw [hd_val] at hv1_dep hiff
      by_cases hne : i != Slice.len tokens
      · rw [ite_eq_left hne, WP.spec_ok]
        have hi_ne : i.val ≠ (ofTokens tokens).length := by
          rw [ofTokens_len]; scalar_tac
        rintro ⟨V, htr⟩
        have hcl := (hiff (V, (ofTokens tokens).length)).mp htr
        simp only [sf_Den, ite_true, sf_DenAbs, sf_Close, Prod.mk.injEq] at hcl
        exact hi_ne hcl.2.symm
      · rw [ite_eq_right hne]
        have hi_eq : i.val = (ofTokens tokens).length := by
          rw [ofTokens_len]; scalar_tac
        have htr_v1 : sf_Tr n.val (ofTokens tokens) c 0 (sf_valC4 v1) (ofTokens tokens).length := by
          apply (hiff (sf_valC4 v1, (ofTokens tokens).length)).mpr
          simp [sf_Den, sf_DenAbs, sf_Close, hi_eq]
        have hfits_v1 : fits (sf_valC4 v1) := sf_valC4_fits v1
        have hdep_v1 : (sf_valC4 v1).dep ≤ 256 := by
          have := hv1_dep rfl
          change v1.dep.val ≤ 256
          omega
        by_cases ht0 : v1.t_num = 0#u128
        · rw [ite_eq_left ht0, WP.spec_ok]
          have htv0 : v1.t_num.val = 0 := by rw [ht0]; decide
          have h0_128 : (0#u128 : Std.U128).val = 0 := by decide
          refine ⟨sf_valC4 v1, htr_v1, hdep_v1, hfits_v1, rfl, ?_, rfl, rfl, rfl⟩
          unfold ceilDiv sf_valC4
          dsimp only
          rw [htv0, h0_128, Nat.zero_mod, ite_eq_left rfl, Nat.zero_div]
        · rw [ite_eq_right ht0]
          have htv_pos : 0 < v1.t_num.val := by
            rcases Nat.eq_zero_or_pos v1.t_num.val with hz | hp
            · exfalso; apply ht0; scalar_tac
            · exact hp
          have hden_nz : den.val ≠ 0 := by omega
          apply WP.spec_bind (U128.div_spec v1.t_num hden_nz); intro q hq
          apply WP.spec_bind (U128.rem_spec v1.t_num hden_nz); intro r0 hr0
          by_cases hr0_z : r0 = 0#u128
          · rw [ite_eq_left hr0_z, WP.spec_ok]
            have hr0_val : r0.val = 0 := by rw [hr0_z]; decide
            refine ⟨sf_valC4 v1, htr_v1, hdep_v1, hfits_v1, rfl, ?_, rfl, rfl, rfl⟩
            unfold ceilDiv sf_valC4
            dsimp only
            rw [← hr0, hr0_val, ite_eq_left rfl, hq]
          · rw [ite_eq_right hr0_z]
            have hr0_pos : 0 < r0.val := by
              rcases Nat.eq_zero_or_pos r0.val with hz | hp
              · exfalso; apply hr0_z; scalar_tac
              · exact hp
            have hden_ge2 : 2 ≤ den.val := by
              by_contra hlt2
              have hd1 : den.val = 1 := by omega
              rw [hd1, Nat.mod_one] at hr0
              omega
            have hq_lt : q.val < v1.t_num.val := by
              rw [hq]
              exact Nat.div_lt_self htv_pos hden_ge2
            have hv1_max : v1.t_num.val ≤ U128.max := by scalar_tac
            have h1_128 : (1#u128 : Std.U128).val = 1 := by decide
            have hadd_ok : q.val + (1#u128 : Std.U128).val ≤ U128.max := by omega
            apply WP.spec_bind (U128.add_spec hadd_ok); intro t_ceil ht_ceil
            rw [WP.spec_ok]
            refine ⟨sf_valC4 v1, htr_v1, hdep_v1, hfits_v1, rfl, ?_, rfl, rfl, rfl⟩
            unfold ceilDiv sf_valC4
            dsimp only
            rw [← hr0, ite_eq_right (by omega), ht_ceil, hq, h1_128]
    · rw [ite_eq_right hd0]
      rcases hInv with ⟨hi_le, hd_le, hfr_inv, _, hv1_dep, hiff⟩
      have hd_pos : 0 < d.val := by scalar_tac
      have h1u : (1#usize : Std.Usize).val = 1 := by decide
      apply WP.spec_bind (Usize.sub_spec (show (1#usize : Std.Usize).val ≤ d.val by omega))
      intro k hk
      have hk_eq : k.val + 1 = d.val := by omega
      have hk_lt : k.val < 256 := by omega
      have hk_len : k.val < frames.length := by
        have : frames.length = frames.val.length := rfl
        rw [this, frames_len]; exact hk_lt
      apply WP.spec_bind (Array.index_usize_spec frames k hk_len); intro f hf
      have hfr_k : sf_fr frames k.val = sf_frameS f := sf_fr_index frames k f hk_lt hf
      have hk_inv := hfr_inv k.val (by omega)
      have hfr_cl : ∀ m < k.val,
          (sf_fr frames m).tag ≤ 9 ∧ 1 ≤ (sf_fr frames m).tag ∧
          (((sf_fr frames m).tag = 5 ∨ (sf_fr frames m).tag = 7) → 1 ≤ (sf_fr frames m).aux) := by
        intro m hm
        have := hfr_inv m (by omega)
        exact ⟨this.2.1, this.1, this.2.2.1⟩
      apply WP.spec_bind (combine_exec_wp f.tag f.acc v1)
      rintro (_ | x) ⟨hn_comb, hs_comb⟩
      · rw [WP.spec_ok]
        have hnot_fits := hn_comb rfl
        rintro ⟨V, htr, hfitsV⟩
        have hcl := (hiff (V, (ofTokens tokens).length)).mp htr
        simp only [sf_Den, ite_true, sf_DenAbs, ← hk_eq, sf_Close, hfr_k] at hcl
        rcases hcl with ⟨acc', acc'', j, rfl, hfo, hcl'⟩
        have hle1 : sf_le4 (combine (sf_frameS f).tag (sf_frameS f).acc (sf_valC4 v1)) acc'' :=
          sf_N5_Fo_ge hfo
        have hle2 : sf_le4 acc'' (finish (sf_frameS f).tag (sf_frameS f).aux acc'') := by
          apply sf_N5_finish_ge
          rw [← hfr_k]; exact hk_inv.2.2.1
        have hle3 : sf_le4 (finish (sf_frameS f).tag (sf_frameS f).aux acc'') V :=
          (sf_N5_Close_ge hfr_cl hcl').1
        exact hnot_fits (sf_N5_fits_antitone (sf_le4_trans hle1 (sf_le4_trans hle2 hle3)) hfitsV)
      · obtain ⟨hx_val, _⟩ := hs_comb x rfl
        dsimp only
        by_cases hrem0 : f.rem = 0#u64
        · rw [ite_eq_left hrem0]
          have hrem_z : (sf_fr frames k.val).rem = 0 := by
            rw [hfr_k]; change f.rem.val = 0; rw [hrem0]; decide
          have hx_dep : x.dep.val + k.val + 1 ≤ 256 := by
            have h1 : x.dep.val = (sf_valC4 x).dep := rfl
            rw [h1, hx_val, sf_N5_dep_combine]
            have h2 : (sf_valC4 f.acc).dep + k.val + 1 ≤ 256 := by
              rw [hfr_k] at hk_inv; exact hk_inv.2.2.2
            have h3 := hv1_dep rfl
            have hv1_d : (sf_valC4 v1).dep = v1.dep.val := rfl
            omega
          apply WP.spec_bind (finish_exec_wp f.tag f.aux x (by omega))
          rintro (_ | x1) ⟨hn_fin, hs_fin⟩
          · rw [WP.spec_ok]
            have hnot_fits := hn_fin rfl
            rintro ⟨V, htr, hfitsV⟩
            have hcl := (hiff (V, (ofTokens tokens).length)).mp htr
            simp only [sf_Den, ite_true, sf_DenAbs, ← hk_eq] at hcl
            rw [sf_N6_den_pop_finish hrem_z] at hcl
            have hle : sf_le4 (finish (sf_fr frames k.val).tag (sf_fr frames k.val).aux
                (combine (sf_fr frames k.val).tag (sf_fr frames k.val).acc (sf_valC4 v1))) V :=
              (sf_N5_Close_ge hfr_cl hcl).1
            rw [hfr_k] at hle
            unfold sf_frameS at hle
            rw [← hx_val] at hle
            exact hnot_fits (sf_N5_fits_antitone hle hfitsV)
          · obtain ⟨hx1_val, _⟩ := hs_fin x1 rfl
            rw [WP.spec_ok]
            refine ⟨⟨hi_le, by omega, fun m hm => hfr_inv m (by omega),
              ?_, fun _ => ?_, fun R => ?_⟩, ?_⟩
            · intro hc; nomatch hc
            · have h1 : x1.dep.val = (sf_valC4 x1).dep := rfl
              rw [h1, hx1_val, sf_N5_dep_finish]
              have h2 : (sf_valC4 x).dep = x.dep.val := rfl
              omega
            · rw [hiff R]
              simp only [sf_Den, ite_true, sf_DenAbs, ← hk_eq]
              rw [sf_N6_den_pop_finish hrem_z, hfr_k]
              unfold sf_frameS
              rw [← hx_val, ← hx1_val]
            · simp only [sf_mu, ite_true, Bool.false_eq_true, ite_false]; omega
        · rw [ite_eq_right hrem0]
          have hrem_pos : 0 < (sf_fr frames k.val).rem := by
            rw [hfr_k]; unfold sf_frameS
            rcases Nat.eq_zero_or_pos f.rem.val with hz | hp
            · exfalso; apply hrem0; scalar_tac
            · exact hp
          apply WP.spec_bind (Array.update_spec frames k { f with acc := x } hk_len)
          intro a ha
          rw [WP.spec_ok]
          have ha_fr : sf_fr a =
              sf_upd (sf_fr frames) k.val { sf_fr frames k.val with acc := sf_valC4 x } := by
            rw [ha, sf_fr_set frames k { f with acc := x } hk_lt, hfr_k]
            rfl
          refine ⟨⟨hi_le, hd_le, fun m hm => ?_, fun _ _ => ?_, ?_, fun R => ?_⟩, ?_⟩
          · rw [ha_fr]; unfold sf_upd
            by_cases hmk : m = k.val
            · subst hmk
              rw [ite_eq_left rfl]
              have hdep_x : (sf_valC4 x).dep + k.val + 1 ≤ 256 := by
                rw [hx_val, sf_N5_dep_combine]
                have h2 : (sf_valC4 f.acc).dep + k.val + 1 ≤ 256 := by
                  rw [hfr_k] at hk_inv; exact hk_inv.2.2.2
                have h3 := hv1_dep rfl
                have hv1_d : (sf_valC4 v1).dep = v1.dep.val := rfl
                omega
              exact ⟨hk_inv.1, hk_inv.2.1, hk_inv.2.2.1, hdep_x⟩
            · rw [ite_eq_right hmk]
              exact hfr_inv m hm
          · have hsub : d.val - 1 = k.val := by omega
            rw [hsub, ha_fr]; simp [sf_upd]; omega
          · intro hc; nomatch hc
          · rw [hiff R]
            simp only [sf_Den, ite_true, Bool.false_eq_true, ite_false, sf_DenAbs, ← hk_eq]
            rw [sf_N6_den_pop_keep hrem_pos, ha_fr, hx_val, hfr_k]
            rfl
          · simp only [sf_mu, ite_true, Bool.false_eq_true, ite_false]; omega
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rcases hInv with ⟨hi_le, hd_le, hfr_inv, hrem_inv, _, hiff⟩
    have hrem_pos : 0 < d.val → 1 ≤ (sf_fr frames (d.val - 1)).rem := hrem_inv rfl
    by_cases hi_ge : i >= Slice.len tokens
    · rw [ite_eq_left hi_ge, WP.spec_ok]
      have hi_eq_len : i.val = (ofTokens tokens).length := by
        have : (ofTokens tokens).length ≤ i.val := by rw [ofTokens_len]; scalar_tac
        omega
      rintro ⟨V, htr⟩
      have hden_na := (hiff (V, (ofTokens tokens).length)).mp htr
      simp only [sf_Den, Bool.false_eq_true, ite_false] at hden_na
      obtain ⟨w, m, htr_i⟩ := sf_DenNA_first_Tr hrem_pos hden_na
      have hspan := sf_N2_Tr_span htr_i
      omega
    · rw [ite_eq_right hi_ge]
      have hi_lt : i.val < (ofTokens tokens).length := by
        rw [ofTokens_len]; scalar_tac
      have hi_tok : i.val < tokens.length := by
        have : tokens.length = tokens.val.length := rfl
        rw [this, ← ofTokens_len]; exact hi_lt
      have hi_val : i.val < tokens.val.length := by rw [← ofTokens_len]; exact hi_lt
      apply WP.spec_bind (read_header_wp tokens n i hi_lt)
      rintro (_ | ⟨h, ar, ax⟩) ⟨hn_hdr, hs_hdr⟩
      · rw [WP.spec_ok]
        have hnot_hdr := hn_hdr rfl
        rintro ⟨V, htr⟩
        have hden_na := (hiff (V, (ofTokens tokens).length)).mp htr
        simp only [sf_Den, Bool.false_eq_true, ite_false] at hden_na
        obtain ⟨w, m, htr_i⟩ := sf_DenNA_first_Tr hrem_pos hden_na
        exact hnot_hdr (sf_Tr_requires_header htr_i)
      · obtain ⟨hhdr, hh_val, har_val, hax_val⟩ := hs_hdr h ar ax rfl
        dsimp only
        apply WP.spec_bind (Slice.index_usize_spec tokens i hi_tok); intro tag htag
        have hti : (ofTokens tokens)[i.val]? = some tag.val := by
          rw [(ofTokens_getElem? tokens hi_val).1, htag]
        have hframes1_wp :
            (if d > 0#usize then do
              let i2 ← d - 1#usize
              let f0 ← Array.index_usize frames i2
              let i3 ← f0.rem - 1#u64
              Array.update frames i2 { f0 with rem := i3 }
             else ok frames) ⦃ frames1 =>
              sf_fr frames1 = sf_decRem (sf_fr frames) d.val ⦄ := by
          by_cases hd_gt0 : d > 0#usize
          · rw [ite_eq_left hd_gt0]
            have hd_pos' : 0 < d.val := by scalar_tac
            have h1u : (1#usize : Std.Usize).val = 1 := by decide
            apply WP.spec_bind (Usize.sub_spec (show (1#usize : Std.Usize).val ≤ d.val by omega))
            intro i2 hi2
            have hi2_eq : i2.val = d.val - 1 := by omega
            have hi2_lt : i2.val < 256 := by omega
            have hi2_len : i2.val < frames.length := by
              have : frames.length = frames.val.length := rfl
              rw [this, frames_len]; exact hi2_lt
            apply WP.spec_bind (Array.index_usize_spec frames i2 hi2_len); intro f0 hf0
            have hfr_i2 : sf_fr frames i2.val = sf_frameS f0 := sf_fr_index frames i2 f0 hi2_lt hf0
            have hrem1 : 1 ≤ f0.rem.val := by
              have := hrem_pos hd_pos'
              rw [← hi2_eq, hfr_i2] at this
              exact this
            have h1_64 : (1#u64 : Std.U64).val = 1 := by decide
            apply WP.spec_bind (U64.sub_spec (show (1#u64 : Std.U64).val ≤ f0.rem.val by omega))
            intro i3 hi3
            rw [h1_64] at hi3
            refine WP.spec_mono (Array.update_spec frames i2 { f0 with rem := i3 } hi2_len) ?_
            intro frames1 hframes1
            rw [hframes1, sf_fr_set frames i2 _ hi2_lt]
            unfold sf_decRem
            rw [ite_eq_right (by omega), ← hi2_eq, hfr_i2]
            congr 1
            unfold sf_frameS
            dsimp only
            congr 1
            omega
          · rw [ite_eq_right hd_gt0, WP.spec_ok]
            have hd0' : d.val = 0 := by scalar_tac
            unfold sf_decRem
            rw [ite_eq_left hd0']
        apply WP.spec_bind hframes1_wp; intro frames1 hframes1
        have hfr1_inv : ∀ k < d.val,
            1 ≤ (sf_fr frames1 k).tag ∧ (sf_fr frames1 k).tag ≤ 9 ∧
            (((sf_fr frames1 k).tag = 5 ∨ (sf_fr frames1 k).tag = 7) → 1 ≤ (sf_fr frames1 k).aux) ∧
            (sf_fr frames1 k).acc.dep + k + 1 ≤ 256 := by
          intro k hk
          rw [hframes1]; unfold sf_decRem
          split_ifs with hd0'
          · exact hfr_inv k hk
          · unfold sf_upd
            split_ifs with hkd
            · subst hkd; dsimp only; exact hfr_inv _ hk
            · exact hfr_inv k hk
        by_cases ht0 : tag = 0#u32
        · rw [ite_eq_left ht0]
          have htv0 : tag.val = 0 := by rw [ht0]; decide
          have hti0 : (ofTokens tokens)[i.val]? = some 0 := by rw [hti, htv0]
          have hhl2 : hdrLen (ofTokens tokens) i.val = 2 := by unfold hdrLen; rw [hti0]; rfl
          have hi2_le : i.val + 2 ≤ (ofTokens tokens).length := by
            rcases hhdr with ⟨_, _, _, hlen, _⟩; omega
          have hi1_lt : i.val + 1 < (ofTokens tokens).length := by omega
          have hadd1_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
            rw [ofTokens_len] at hi1_lt; scalar_tac
          apply WP.spec_bind (Usize.add_spec hadd1_ok); intro i2 hi2
          have hi2_eq : i2.val = i.val + 1 := by
            have : (1#usize : Std.Usize).val = 1 := by decide
            omega
          have hi2_tok : i2.val < tokens.length := by
            have : tokens.length = tokens.val.length := rfl
            rw [this, ← ofTokens_len]; omega
          have hi2_val : i2.val < tokens.val.length := by rw [← ofTokens_len]; omega
          apply WP.spec_bind (Slice.index_usize_spec tokens i2 hi2_tok); intro i3 hi3
          apply WP.spec_bind (lift_wp (UScalar.cast .Usize i3)); rintro i4 rfl
          have hi4_val : (UScalar.cast .Usize i3).val = ((ofTokens tokens)[i.val + 1]?).getD 0 := by
            rw [cast_u32_usize_val, ← hi2_eq, (ofTokens_getElem? tokens hi2_val).2, hi3]
          have hi4_lt_n : (UScalar.cast .Usize i3).val < n.val := by
            rcases hhdr with ⟨t', ht', _, _, h0_lt, _⟩
            rw [hti0] at ht'; injection ht' with ht'
            rw [hi4_val]; exact h0_lt ht'.symm
          obtain ⟨leaf, hleaf_ok, hleaf_val⟩ := hLeaf (UScalar.cast .Usize i3) hi4_lt_n
          rw [hleaf_ok, bind_ok]
          have hadd2_ok : i.val + (2#usize : Std.Usize).val ≤ Usize.max := by
            rw [ofTokens_len] at hi2_le; scalar_tac
          apply WP.spec_bind (Usize.add_spec hadd2_ok); intro i5 hi5
          rw [WP.spec_ok]
          have hi5_eq : i5.val = i.val + 2 := by
            have : (2#usize : Std.Usize).val = 2 := by decide
            omega
          have hleaf_dep0 : leaf.dep.val = 0 := by
            have : (sf_valC4 leaf).dep = (NC.leaf c (UScalar.cast .Usize i3).val).dep :=
              congrArg C4.dep hleaf_val
            unfold sf_valC4 NC.leaf at this
            split at this <;> exact this
          refine ⟨⟨by omega, hd_le, hfr1_inv, ?_, fun _ => by omega, fun R => ?_⟩, ?_⟩
          · intro hc; nomatch hc
          · rw [hiff R]
            simp only [sf_Den, Bool.false_eq_true, ite_false, ite_true, sf_DenAbs]
            rw [sf_N6_den_leaf hrem_pos hti0 hhdr, hframes1, hleaf_val, hi4_val, hi5_eq]
          · simp only [sf_mu, ite_true, Bool.false_eq_true, ite_false]; omega
        · rw [ite_eq_right ht0]
          have htv_ne0 : tag.val ≠ 0 := fun h => ht0 (UScalar.eq_of_val_eq h)
          by_cases hd256 : d = 256#usize
          · rw [ite_eq_left hd256, WP.spec_ok]
            have hd_eq256 : d.val = 256 := by rw [hd256]; decide
            right
            intro V htr
            have hden_na := (hiff (V, (ofTokens tokens).length)).mp htr
            simp only [sf_Den, Bool.false_eq_true, ite_false, hd_eq256] at hden_na
            have hrem256 : 0 < 256 → 1 ≤ (sf_fr frames (256 - 1)).rem := by
              rw [← hd_eq256]; exact hrem_pos
            rw [sf_N6_den_push hrem256 hti htv_ne0 hhdr] at hden_na
            set fr' := sf_upd (sf_decRem (sf_fr frames) 256) 256
              ⟨tag.val, aux (ofTokens tokens) i.val, arity (ofTokens tokens) i.val, C4.zero⟩
            rcases hden_na with ⟨acc'', j, _, hcl⟩
            have hfr'_cl : ∀ k < 256,
                (fr' k).tag ≤ 9 ∧ 1 ≤ (fr' k).tag ∧
                (((fr' k).tag = 5 ∨ (fr' k).tag = 7) → 1 ≤ (fr' k).aux) := by
              intro k hk
              have hlt : fr' k = sf_decRem (sf_fr frames) 256 k := by
                simp [fr', sf_upd, Nat.ne_of_lt hk]
              rw [hlt, ← hd_eq256, ← hframes1]
              have h := hfr1_inv k (by omega)
              exact ⟨h.2.1, h.1, h.2.2.1⟩
            have hdep_le := (sf_N5_Close_ge hfr'_cl hcl).2
            have hfr'_top : fr' 256 =
                ⟨tag.val, aux (ofTokens tokens) i.val, arity (ofTokens tokens) i.val, C4.zero⟩ := by
              simp [fr', sf_upd]
            rw [hfr'_top, sf_N5_dep_finish] at hdep_le
            omega
          · rw [ite_eq_right hd256]
            have hd_lt256 : d.val < 256 := by scalar_tac
            have hd_len : d.val < frames1.length := by
              have : frames1.length = frames1.val.length := rfl
              rw [this, frames_len]; exact hd_lt256
            apply WP.spec_bind (Array.update_spec frames1 d
              ({ tag, aux := ax, rem := ar, acc := v } : Frame) hd_len)
            intro a ha
            have hadd_d_ok : d.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
            apply WP.spec_bind (Usize.add_spec hadd_d_ok); intro d1 hd1
            have hd1_eq : d1.val = d.val + 1 := by
              have : (1#usize : Std.Usize).val = 1 := by decide
              omega
            have hi_h_le : i.val + h.val ≤ (ofTokens tokens).length := by
              rcases hhdr with ⟨_, _, _, hlen, _⟩; omega
            have hadd_i_ok : i.val + h.val ≤ Usize.max := by
              rw [ofTokens_len] at hi_h_le; scalar_tac
            apply WP.spec_bind (Usize.add_spec hadd_i_ok); intro i2 hi2
            rw [WP.spec_ok]
            have hhl_pos : 1 ≤ h.val := by rw [hh_val]; exact hdrLen_pos _ _
            have har_pos : 1 ≤ ar.val := by
              rw [har_val]; exact arity_pos_of_header hti htv_ne0 hhdr
            have htag_le9 : tag.val ≤ 9 := by
              rcases hhdr with ⟨t', ht', h9, _⟩
              rw [hti] at ht'; injection ht' with ht'; omega
            have htag_ge1 : 1 ≤ tag.val := by omega
            have hax_57 : (tag.val = 5 ∨ tag.val = 7) → 1 ≤ ax.val := by
              intro h57
              rcases hhdr with ⟨t', ht', _, _, _, _, h57', _⟩
              rw [hti] at ht'; injection ht' with ht'; subst ht'
              rw [hax_val]; exact h57' h57
            have ha_fr : sf_fr a = sf_upd (sf_decRem (sf_fr frames) d.val) d.val
                ⟨tag.val, aux (ofTokens tokens) i.val, arity (ofTokens tokens) i.val, C4.zero⟩ := by
              rw [ha, sf_fr_set frames1 d _ hd_lt256, hframes1]
              congr 1
              unfold sf_frameS
              rw [hax_val, har_val, hv]
            refine ⟨⟨by omega, by omega, fun k hk => ?_, fun _ _ => ?_, ?_, fun R => ?_⟩, ?_⟩
            · rw [ha_fr]; unfold sf_upd
              by_cases hkd : k = d.val
              · subst hkd
                rw [ite_eq_left rfl]
                dsimp only
                rw [← hax_val]
                exact ⟨htag_ge1, htag_le9, hax_57, by simp [C4.zero]; omega⟩
              · rw [ite_eq_right hkd]
                rw [← hframes1]
                exact hfr1_inv k (by omega)
            · have hsub : d1.val - 1 = d.val := by omega
              rw [hsub, ha_fr]; simp [sf_upd, ← har_val]; exact har_pos
            · intro hc; nomatch hc
            · rw [hiff R]
              simp only [sf_Den, Bool.false_eq_true, ite_false]
              rw [sf_N6_den_push hrem_pos hti htv_ne0 hhdr, ha_fr, hd1_eq, hi2, hh_val]
            · simp only [sf_mu, ite_true, Bool.false_eq_true, ite_false]; omega

/-! ### N14 & N15: `core_loop` and `core` -/

theorem sf_N14_core_loop_spec (v : Val) (tokens : Slice Std.U32) (n : Std.Usize)
    (costs : Slice NodeCost) (ind : Std.Usize) (den : Std.U128)
    (frames : Array Frame 256#usize) (d i : Std.Usize) (absorbing : Bool) (v1 : Val)
    (c : List NC) (hden : 1 ≤ den.val) (hv : sf_valC4 v = C4.zero)
    (hLeaf : sf_LeafOK costs n ind c)
    (hInv : sf_Inv n.val (ofTokens tokens) c frames d.val i.val absorbing v1) :
    ∃ r, core_loop v tokens n costs ind den frames d i absorbing v1 = ok r ∧
      sf_CorePost n.val (ofTokens tokens) c den.val r := by
  obtain ⟨x, hx, hpost⟩ :=
    sf_N13_body_spec v tokens n costs ind den frames d i absorbing v1 c hden hv hLeaf hInv
  unfold core_loop
  rw [loop]
  dsimp only
  rw [hx, bind_ok]
  cases x with
  | done r =>
    exact ⟨r, rfl, hpost⟩
  | cont s =>
    rcases s with ⟨frames', d', i', absorbing', v1'⟩
    have hdec : sf_mu (ofTokens tokens).length d'.val i'.val absorbing' <
        sf_mu (ofTokens tokens).length d.val i.val absorbing := hpost.2
    have ih := sf_N14_core_loop_spec v tokens n costs ind den frames' d' i' absorbing' v1'
      c hden hv hLeaf hpost.1
    unfold core_loop at ih
    exact ih
termination_by sf_mu (ofTokens tokens).length d.val i.val absorbing

theorem sf_N15_core_run_spec (tokens : Slice Std.U32) (n : Std.Usize) (costs : Slice NodeCost)
    (ind : Std.Usize) (den : Std.U128) (c : List NC) (hden : 1 ≤ den.val)
    (hLeaf : sf_LeafOK costs n ind c) :
    ∃ r, design_fold.core tokens n costs ind den = ok r ∧
      sf_CorePost n.val (ofTokens tokens) c den.val r := by
  unfold design_fold.core zero_val
  rw [bind_ok]
  let v0 : Val := { t_num := 0#u128, toffoli := 0#u128, peak := 0#u64, live := 0#u64, dep := 0#u32 }
  have hv0 : sf_valC4 v0 = C4.zero := by
    unfold sf_valC4 v0 C4.zero
    have h0_128 : (0#u128 : Std.U128).val = 0 := by decide
    have h0_64 : (0#u64 : Std.U64).val = 0 := by decide
    have h0_32 : (0#u32 : Std.U32).val = 0 := by decide
    simp [h0_128, h0_64, h0_32]
  have h0u : (0#usize : Std.Usize).val = 0 := by decide
  have hInv0 : sf_Inv n.val (ofTokens tokens) c
      (Array.repeat 256#usize { tag := 1#u32, aux := 0#u64, rem := 0#u64, acc := v0 })
      (0#usize : Std.Usize).val (0#usize : Std.Usize).val false v0 := by
    rw [h0u]
    refine ⟨by omega, by omega, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun _ h => absurd h (Nat.not_lt_zero 0), ?_, fun R => Iff.rfl⟩
    intro hc; nomatch hc
  exact sf_N14_core_loop_spec v0 tokens n costs ind den _ 0#usize 0#usize false v0 c hden hv0 hLeaf hInv0

/-! ### N16: C1..C4 (`fold`) -/

theorem sf_N16_fold_run (tokens : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) :
    ∃ r, design_fold.fold tokens costs den = ok r ∧
      sf_CorePost costs.val.length (ofTokens tokens) (ofCosts costs) den.val r := by
  unfold design_fold.fold
  have hleaf : sf_LeafOK costs (Slice.len costs) (Slice.len costs) (ofCosts costs) :=
    fun idx hidx => sf_N9_leaf_val_fold costs (Slice.len costs) (Slice.len costs) idx rfl rfl hidx
  exact sf_N15_core_run_spec tokens (Slice.len costs) costs (Slice.len costs) den (ofCosts costs) hden hleaf

theorem fold_total (tokens : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) :
    ∃ r : core.result.Result FoldOut FoldError, design_fold.fold tokens costs den = ok r := by
  obtain ⟨r, hr, _⟩ := sf_N16_fold_run tokens costs den hden
  exact ⟨r, hr⟩

private theorem ofCosts_len (costs : Slice NodeCost) :
    (ofCosts costs).length = costs.val.length := by
  simp [ofCosts]

theorem fold_ok_iff_spec (tokens : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) (o : FoldOut) :
    design_fold.fold tokens costs den = ok (.Ok o) ↔
      (grammarOne costs.val.length (ofTokens tokens) ∧
       treeDepth costs.val.length (ofTokens tokens) (ofCosts costs) ≤ 256 ∧
       specFold (ofTokens tokens) (ofCosts costs) den.val = some (ofOut o)) := by
  obtain ⟨r, hr, hpost⟩ := sf_N16_fold_run tokens costs den hden
  have hclen : costs.val.length = (ofCosts costs).length := (ofCosts_len costs).symm
  constructor
  · intro hok
    have heq : r = .Ok o := Result.ok_injective (hr.symm.trans hok)
    subst heq
    rcases hpost with ⟨V, htr, hdep, hfits, ht_num, ht_ceil, htof, hpeak, hlive⟩
    refine ⟨(sf_N16_grammarOne_iff (ofCosts costs)).mpr ⟨V, htr⟩, ?_, ?_⟩
    · rw [sf_N16_treeDepth_eq htr]; exact hdep
    · rw [sf_N16_specFold_of_Tr hclen htr den.val, ite_eq_left hfits]
      congr 1
      unfold ofOut
      rw [ht_num, ht_ceil, htof, hpeak, hlive]
  · rintro ⟨hg, hdep, hspec⟩
    obtain ⟨V, htr⟩ := (sf_N16_grammarOne_iff (ofCosts costs)).mp hg
    rw [sf_N16_treeDepth_eq htr] at hdep
    rw [sf_N16_specFold_of_Tr hclen htr den.val] at hspec
    split_ifs at hspec with hfits
    injection hspec with hspec_eq
    cases r with
    | Ok o' =>
      rcases hpost with ⟨V', htr', _, _, ht_num', ht_ceil', htof', hpeak', hlive'⟩
      obtain ⟨rfl, _⟩ := sf_N2_Tr_det htr htr'
      rw [hr]
      congr 2
      unfold ofOut at hspec_eq
      injection hspec_eq with e1 e2 e3 e4 e5
      cases o; cases o'
      dsimp only at ht_num' ht_ceil' htof' hpeak' hlive' e1 e2 e3 e4 e5
      congr 1 <;> apply UScalar.eq_of_val_eq <;> omega
    | Err e =>
      exfalso
      cases e with
      | Malformed => exact hpost ⟨V, htr⟩
      | TooDeep =>
        rcases hpost with hno | hdeep
        · exact hno ⟨V, htr⟩
        · have := hdeep V htr; omega
      | Overflow => exact hpost ⟨V, htr, hfits⟩

theorem fold_err_iff (tokens : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) :
    (∃ e : FoldError, design_fold.fold tokens costs den = ok (.Err e)) ↔
      ¬ (grammarOne costs.val.length (ofTokens tokens) ∧
         treeDepth costs.val.length (ofTokens tokens) (ofCosts costs) ≤ 256 ∧
         (specFold (ofTokens tokens) (ofCosts costs) den.val).isSome) := by
  obtain ⟨r, hr, _⟩ := sf_N16_fold_run tokens costs den hden
  constructor
  · rintro ⟨e, he⟩ ⟨hg, hdep, his⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp his
    have hclen : costs.val.length = (ofCosts costs).length := (ofCosts_len costs).symm
    obtain ⟨V, htr⟩ := (sf_N16_grammarOne_iff (ofCosts costs)).mp hg
    have hsf := sf_N16_specFold_of_Tr hclen htr den.val
    rw [hsf] at hs
    split_ifs at hs with hfits
    rcases r with o | e'
    · have hbad := Result.ok_injective (hr.symm.trans he)
      nomatch hbad
    · obtain ⟨_, hr', hpost⟩ := sf_N16_fold_run tokens costs den hden
      have heq := Result.ok_injective (hr'.symm.trans he)
      subst heq
      cases e with
      | Malformed => exact hpost ⟨V, htr⟩
      | TooDeep =>
        rw [sf_N16_treeDepth_eq htr] at hdep
        rcases hpost with hno | hdeep
        · exact hno ⟨V, htr⟩
        · have := hdeep V htr; omega
      | Overflow => exact hpost ⟨V, htr, hfits⟩
  · intro hnot
    cases r with
    | Err e => exact ⟨e, hr⟩
    | Ok o =>
      exfalso
      obtain ⟨hg, hdep, hspec⟩ := (fold_ok_iff_spec tokens costs den hden o).mp hr
      exact hnot ⟨hg, hdep, by rw [hspec]; rfl⟩

theorem fold_err_kind (tokens : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) (e : FoldError)
    (h : design_fold.fold tokens costs den = ok (.Err e)) :
    match e with
    | .Malformed => ¬ grammarOne costs.val.length (ofTokens tokens)
    | .TooDeep => ¬ grammarOne costs.val.length (ofTokens tokens) ∨
        256 < treeDepth costs.val.length (ofTokens tokens) (ofCosts costs)
    | .Overflow => ¬ grammarOne costs.val.length (ofTokens tokens) ∨
        specFold (ofTokens tokens) (ofCosts costs) den.val = none := by
  obtain ⟨r, hr, hpost⟩ := sf_N16_fold_run tokens costs den hden
  have heq : r = .Err e := Result.ok_injective (hr.symm.trans h)
  subst heq
  have hclen : costs.val.length = (ofCosts costs).length := (ofCosts_len costs).symm
  cases e with
  | Malformed =>
    intro hg
    exact hpost ((sf_N16_grammarOne_iff (ofCosts costs)).mp hg)
  | TooDeep =>
    by_cases hg : grammarOne costs.val.length (ofTokens tokens)
    · right
      obtain ⟨V, htr⟩ := (sf_N16_grammarOne_iff (ofCosts costs)).mp hg
      rw [sf_N16_treeDepth_eq htr]
      rcases hpost with hno | hdeep
      · exfalso; exact hno ⟨V, htr⟩
      · exact hdeep V htr
    · exact Or.inl hg
  | Overflow =>
    by_cases hg : grammarOne costs.val.length (ofTokens tokens)
    · right
      obtain ⟨V, htr⟩ := (sf_N16_grammarOne_iff (ofCosts costs)).mp hg
      rw [sf_N16_specFold_of_Tr hclen htr den.val]
      have hnf : ¬ fits V := fun hf => hpost ⟨V, htr, hf⟩
      rw [ite_eq_right hnf]
    · exact Or.inl hg

theorem sf_N16_fold_ok_Tr (tokens : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) (o : FoldOut)
    (h : design_fold.fold tokens costs den = ok (.Ok o)) :
    ∃ V, sf_Tr costs.val.length (ofTokens tokens) (ofCosts costs) 0 V (ofTokens tokens).length ∧
      V.dep ≤ 256 ∧ fits V ∧
      ofOut o = ⟨V.t_num, ceilDiv V.t_num den.val, V.toffoli, V.peak, V.live⟩ := by
  obtain ⟨r, hr, hpost⟩ := sf_N16_fold_run tokens costs den hden
  have heq : r = .Ok o := Result.ok_injective (hr.symm.trans h)
  subst heq
  rcases hpost with ⟨V, htr, hdep, hfits, ht_num, ht_ceil, htof, hpeak, hlive⟩
  refine ⟨V, htr, hdep, hfits, ?_⟩
  unfold ofOut
  rw [ht_num, ht_ceil, htof, hpeak, hlive]

/-! ### N17: C5 (`fold_ceil_once`) -/

theorem fold_ceil_once (tokens : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) (o : FoldOut)
    (hok : design_fold.fold tokens costs den = ok (.Ok o)) :
    o.t_ceil.val = ceilDiv o.t_num.val den.val ∧
      o.t_num.val ≤ den.val * o.t_ceil.val ∧
      den.val * o.t_ceil.val < o.t_num.val + den.val := by
  obtain ⟨V, _, _, _, hout⟩ := sf_N16_fold_ok_Tr tokens costs den hden o hok
  unfold ofOut at hout
  injection hout with e1 e2 _ _ _
  have hb := sf_N17_ceilDiv_bounds o.t_num.val den.val hden
  rw [← e1] at e2
  rw [e2]
  exact ⟨rfl, hb.2.1, hb.2.2⟩

/-! ### N18: C6 (`occurrences`) -/

theorem sf_N18_occurrences_loop_spec (tokens : Slice Std.U32) (n : Std.Usize)
    (occ : Slice Std.U128) (empty : Array NodeCost 0#usize) (j : Std.Usize)
    (occ' : Slice Std.U128) (hjn : j.val ≤ n.val) (hlen : occ.val.length = n.val)
    (hinv : ∀ k, k < j.val → (occ.val[k]?.map (·.val)) = some (specOcc n.val (ofTokens tokens) k))
    (h : occurrences_loop tokens n occ empty j = ok (core.result.Result.Ok (), occ')) :
    occ'.val.length = n.val ∧
      ∀ k, k < n.val → (occ'.val[k]?.map (·.val)) = some (specOcc n.val (ofTokens tokens) k) := by
  unfold occurrences_loop at h
  rw [loop] at h
  dsimp only at h
  rw [occurrences_loop.body] at h
  by_cases hjlt : j < n
  · rw [ite_eq_left hjlt] at h
    simp only [lift, bind_ok] at h
    have hj_lt : j.val < n.val := by scalar_tac
    have hleaf_occ : sf_LeafOK (Array.to_slice empty) n j (indicator n.val j.val) :=
      fun idx hidx => sf_N9_leaf_val_occ (Array.to_slice empty) n j idx hj_lt hidx
    obtain ⟨r, hr, hpost⟩ :=
      sf_N15_core_run_spec tokens n (Array.to_slice empty) j 1#u128
        (indicator n.val j.val) (by decide) hleaf_occ
    rw [hr, bind_ok] at h
    cases r with
    | Err e =>
      dsimp only at h
      rw [bind_ok] at h
      injection Result.ok_injective h with heq _
      nomatch heq
    | Ok o =>
      dsimp only at h
      rcases hpost with ⟨V, htr, _, _, ht_num, _⟩
      have hj_len : j.val < occ.length := by
        have : occ.length = occ.val.length := rfl
        omega
      obtain ⟨s1, hs1_ok, hs1_eq⟩ := wp_to_exists (Slice.update_spec occ j o.t_num hj_len)
      rw [hs1_ok, bind_ok] at h
      have hadd_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨j1, hj1_ok, hj1_eq⟩ := wp_to_exists (Usize.add_spec hadd_ok)
      rw [hj1_ok, bind_ok, bind_ok] at h
      have hj1_val : j1.val = j.val + 1 := by
        have : (1#usize : Std.Usize).val = 1 := by decide
        omega
      have hs1_len : s1.val.length = n.val := by
        rw [hs1_eq, Slice.set_val_eq, List.length_set, hlen]
      have hinv1 : ∀ k < j1.val,
          (s1.val[k]?.map (·.val)) = some (specOcc n.val (ofTokens tokens) k) := by
        intro k hk
        rw [hs1_eq, Slice.set_val_eq]
        by_cases hkj : k = j.val
        · subst hkj
          rw [List.getElem?_set_self (by omega)]
          dsimp only [Option.map]
          rw [ht_num, sf_N18_specOcc_eq htr]
        · rw [List.getElem?_set_ne (Ne.symm hkj)]
          exact hinv k (by omega)
      have hdec : n.val - j1.val < n.val - j.val := by omega
      change occurrences_loop tokens n s1 empty j1 = ok (core.result.Result.Ok (), occ') at h
      exact sf_N18_occurrences_loop_spec tokens n s1 empty j1 occ' (by omega) hs1_len hinv1 h
  · rw [ite_eq_right hjlt, bind_ok] at h
    have hj_eq : j.val = n.val := by scalar_tac
    injection Result.ok_injective h with _ hocc
    subst hocc
    rw [hj_eq] at hinv
    exact ⟨hlen, hinv⟩
termination_by n.val - j.val

theorem occurrences_eq_spec (tokens : Slice Std.U32) (n : Std.Usize) (occ : Slice Std.U128)
    (hlen : occ.val.length = n.val) (occ' : Slice Std.U128)
    (h : design_fold.occurrences tokens n occ = ok (.Ok (), occ')) :
    ∀ j, j < n.val → (occ'.val[j]?.map (·.val)) = some (specOcc n.val (ofTokens tokens) j) := by
  unfold design_fold.occurrences at h
  by_cases hn0 : n = 0#usize
  · have hnv0 : n.val = 0 := by rw [hn0]; decide
    intro j hj; omega
  · rw [ite_eq_right hn0] at h
    have h0u : (0#usize : Std.Usize).val = 0 := by decide
    exact (sf_N18_occurrences_loop_spec tokens n occ (Std.Array.empty NodeCost) 0#usize occ'
      (by omega) hlen (fun k hk => by rw [h0u] at hk; omega) h).2

/-! ### N20, N21, N22: Connector claims C7..C11 -/

theorem fold_seq_peak_max (t ta tb : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) (ht : ofTokens t = [1, 2] ++ ofTokens ta ++ ofTokens tb)
    (o oa ob : FoldOut)
    (ha : design_fold.fold ta costs den = ok (.Ok oa))
    (hb : design_fold.fold tb costs den = ok (.Ok ob))
    (h : design_fold.fold t costs den = ok (.Ok o)) :
    o.t_num.val = oa.t_num.val + ob.t_num.val ∧ o.toffoli.val = oa.toffoli.val + ob.toffoli.val ∧
    o.peak.val = max oa.peak.val ob.peak.val ∧ o.live.val = max oa.live.val ob.live.val := by
  obtain ⟨va, htra, _, _, houta⟩ := sf_N16_fold_ok_Tr ta costs den hden oa ha
  obtain ⟨vb, htrb, _, _, houtb⟩ := sf_N16_fold_ok_Tr tb costs den hden ob hb
  obtain ⟨vt, htrt, _, _, houtt⟩ := sf_N16_fold_ok_Tr t costs den hden o h
  have htr_comb := sf_N20_binary_Tr costs.val.length (ofCosts costs) 1 (Or.inl rfl)
    (ofTokens ta) (ofTokens tb) va vb htra htrb
  have hlen_t : (ofTokens t).length = 2 + (ofTokens ta).length + (ofTokens tb).length := by
    rw [ht]; simp [List.length_append]; omega
  rw [← ht, ← hlen_t] at htr_comb
  obtain ⟨rfl, _⟩ := sf_N2_Tr_det htrt htr_comb
  have hf := sf_N20_seq_fields va vb
  unfold ofOut at houta houtb houtt
  injection houta with ea1 _ ea3 ea4 ea5
  injection houtb with eb1 _ eb3 eb4 eb5
  injection houtt with et1 _ et3 et4 et5
  omega

theorem fold_par_peak_exact (t ta tb : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) (ht : ofTokens t = [2, 2] ++ ofTokens ta ++ ofTokens tb)
    (o oa ob : FoldOut)
    (ha : design_fold.fold ta costs den = ok (.Ok oa))
    (hb : design_fold.fold tb costs den = ok (.Ok ob))
    (h : design_fold.fold t costs den = ok (.Ok o)) :
    o.t_num.val = oa.t_num.val + ob.t_num.val ∧ o.toffoli.val = oa.toffoli.val + ob.toffoli.val ∧
    o.peak.val = max (max oa.peak.val oa.live.val + ob.live.val) (ob.peak.val + oa.live.val) ∧
    o.live.val = oa.live.val + ob.live.val := by
  obtain ⟨va, htra, _, _, houta⟩ := sf_N16_fold_ok_Tr ta costs den hden oa ha
  obtain ⟨vb, htrb, _, _, houtb⟩ := sf_N16_fold_ok_Tr tb costs den hden ob hb
  obtain ⟨vt, htrt, _, _, houtt⟩ := sf_N16_fold_ok_Tr t costs den hden o h
  have htr_comb := sf_N20_binary_Tr costs.val.length (ofCosts costs) 2 (Or.inr rfl)
    (ofTokens ta) (ofTokens tb) va vb htra htrb
  have hlen_t : (ofTokens t).length = 2 + (ofTokens ta).length + (ofTokens tb).length := by
    rw [ht]; simp [List.length_append]; omega
  rw [← ht, ← hlen_t] at htr_comb
  obtain ⟨rfl, _⟩ := sf_N2_Tr_det htrt htr_comb
  have hf := sf_N20_par_exact_fields va vb
  unfold ofOut at houta houtb houtt
  injection houta with ea1 _ ea3 ea4 ea5
  injection houtb with eb1 _ eb3 eb4 eb5
  injection houtt with et1 _ et3 et4 et5
  omega

theorem fold_par_peak_max (t ta tb : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) (ht : ofTokens t = [2, 2] ++ ofTokens ta ++ ofTokens tb)
    (o oa ob : FoldOut)
    (ha : design_fold.fold ta costs den = ok (.Ok oa))
    (hb : design_fold.fold tb costs den = ok (.Ok ob))
    (hla : oa.live.val ≤ oa.peak.val)
    (h : design_fold.fold t costs den = ok (.Ok o)) :
    o.t_num.val = oa.t_num.val + ob.t_num.val ∧ o.toffoli.val = oa.toffoli.val + ob.toffoli.val ∧
    o.peak.val = max (oa.peak.val + ob.live.val) (ob.peak.val + oa.live.val) ∧
    o.live.val = oa.live.val + ob.live.val := by
  have hex := fold_par_peak_exact t ta tb costs den hden ht o oa ob ha hb h
  rw [Nat.max_eq_left hla] at hex
  exact hex

theorem fold_overlay_identity (t ta : Slice Std.U32) (costs : Slice NodeCost) (den : Std.U128)
    (hden : 1 ≤ den.val) (scope form : Nat)
    (ht : ofTokens t = [9, scope, form] ++ ofTokens ta)
    (o oa : FoldOut)
    (ha : design_fold.fold ta costs den = ok (.Ok oa))
    (h : design_fold.fold t costs den = ok (.Ok o)) :
    ofOut o = ofOut oa := by
  obtain ⟨va, htra, _, _, houta⟩ := sf_N16_fold_ok_Tr ta costs den hden oa ha
  obtain ⟨vt, htrt, _, _, houtt⟩ := sf_N16_fold_ok_Tr t costs den hden o h
  have htr_ov := sf_N21_overlay_Tr costs.val.length (ofCosts costs) scope form (ofTokens ta) va htra
  have hlen_t : (ofTokens t).length = 3 + (ofTokens ta).length := by
    rw [ht]; simp [List.length_append]; omega
  rw [← ht, ← hlen_t] at htr_ov
  obtain ⟨rfl, _⟩ := sf_N2_Tr_det htrt htr_ov
  obtain ⟨f1, f2, f3, f4⟩ := sf_N21_overlay_fields va
  rw [houtt, houta, f1, f2, f3, f4]

private theorem forall2_fold_ok_Tr (costs : Slice NodeCost) (den : Std.U128) (hden : 1 ≤ den.val) :
    ∀ (cs : List (Slice Std.U32)) (outs : List FoldOut),
      List.Forall₂ (fun c oc => design_fold.fold c costs den = ok (.Ok oc)) cs outs →
      ∃ vs : List C4,
        List.Forall₂ (fun ta v => sf_Tr costs.val.length ta (ofCosts costs) 0 v ta.length)
          (cs.map ofTokens) vs ∧
        vs.map (·.t_num) = outs.map (·.t_num.val) ∧
        vs.map (·.toffoli) = outs.map (·.toffoli.val) ∧
        vs.map (·.peak) = outs.map (·.peak.val) ∧
        vs.map (·.live) = outs.map (·.live.val)
  | [], [], .nil => ⟨[], .nil, rfl, rfl, rfl, rfl⟩
  | c :: cs, oc :: outs, .cons hc hrest => by
    obtain ⟨v, htr, _, _, hout⟩ := sf_N16_fold_ok_Tr c costs den hden oc hc
    obtain ⟨vs, hvs, ht_num, htof, hpeak, hlive⟩ := forall2_fold_ok_Tr costs den hden cs outs hrest
    unfold ofOut at hout
    injection hout with e1 _ e3 e4 e5
    refine ⟨v :: vs, .cons htr hvs, ?_, ?_, ?_, ?_⟩ <;> simp [e1, e3, e4, e5, ht_num, htof, hpeak, hlive]

theorem fold_treenode_peak (t : Slice Std.U32) (cs : List (Slice Std.U32)) (costs : Slice NodeCost)
    (den : Std.U128) (hden : 1 ≤ den.val) (a lo hi : Nat) (ha : 2 ≤ a)
    (hcs : cs.length = a)
    (ht : ofTokens t = [6, a, lo, hi] ++ (cs.map ofTokens).flatten)
    (o : FoldOut) (outs : List FoldOut)
    (hout : List.Forall₂ (fun c oc => design_fold.fold c costs den = ok (.Ok oc)) cs outs)
    (h : design_fold.fold t costs den = ok (.Ok o)) :
    o.t_num.val = (outs.map (·.t_num.val)).sum ∧
    o.toffoli.val = (outs.map (·.toffoli.val)).sum ∧
    o.peak.val = (outs.map (·.peak.val)).foldl max 0 + (lo + hi * 4294967296) ∧
    o.live.val = (outs.map (·.live.val)).foldl max 0 + (lo + hi * 4294967296) := by
  obtain ⟨vt, htrt, _, _, houtt⟩ := sf_N16_fold_ok_Tr t costs den hden o h
  obtain ⟨vs, hvs, ht_num, htof, hpeak, hlive⟩ := forall2_fold_ok_Tr costs den hden cs outs hout
  have htr_tn := sf_N22_treenode_Tr costs.val.length (ofCosts costs) a lo hi ha
    (cs.map ofTokens) vs (by simp [hcs]) hvs
  have hlen_t : (ofTokens t).length = 4 + (cs.map ofTokens).flatten.length := by
    rw [ht]; simp [List.length_append]; omega
  rw [← ht, ← hlen_t] at htr_tn
  obtain ⟨rfl, _⟩ := sf_N2_Tr_det htrt htr_tn
  obtain ⟨f1, f2, f3, f4⟩ := sf_N22_treenode_fields (lo + hi * 4294967296) vs
  unfold ofOut at houtt
  injection houtt with et1 _ et3 et4 et5
  rw [et1, et3, et4, et5, f1, f2, f3, f4, ht_num, htof, hpeak, hlive]
  exact ⟨rfl, rfl, rfl, rfl⟩

end ForShor.Lowering.Tree.Kernel
