import DispatchCore
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `dispatch` (`DispatchBridge.lean`)

Proves FULL totality + exact bidirectional (`↔`) mathematical specifications directly over
EVERY `pub fn` (`3 / 3`) of the Charon/Aeneas-extracted shipped Layer-1 Verus kernel
`DispatchCore.lean` (`ForShor-Rust@3e03270`: `crates/kernel/dispatch/src/lib.rs`,
SHA-256 `55d9f0c38e33b860ae6ffdc0c93d4f50727cb1d64c171b1985d76738c061de38`):

  1. `select`     — totality + exact first-eligible index (`List.findIdx?`), even unsorted (`WB-01`)
  2. `descending` — totality + `0 < thresholds.length ∧ IsChain (· > ·)` (closes Refuter `R-01`, `WB-02`)
  3. `tree_valid` — totality via Aeneas platform bound `Usize.max ≤ 2^64 - 1` + exact equivalence
                    with half-open preorder grammar `grammarOne` AND constructive bijection with
                    `LoweringTree` mirroring upstream `Shor.ShorLoweringTree` (closes Refuter `R-02`, `WB-03`)

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result ControlFlow dispatch

namespace ForShor2.DispatchBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have h1 : (ok a : Result α) ⦃ x => x = a ⦄ := by rw [WP.spec_ok]
  rw [h, WP.spec_ok] at h1
  exact h1.symm

/-- Platform pointer-width upper bound (`System.Platform.numBits ∈ {32, 64}` → `Usize.max ≤ 2^64 - 1`, closes R-02). -/
private theorem usize_max_le_u64_max : Usize.max ≤ 2 ^ 64 - 1 := by
  have h := Usize.cMax_bound
  cases System.Platform.numBits_eq with
  | inl h32 => rw [h32] at h; omega
  | inr h64 => rw [h64] at h; omega

private theorem u128_max_val : U128.max = 2 ^ 128 - 1 := by scalar_tac
private theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by scalar_tac

-- ============================================================================
-- 1. `dispatch::select` (`WB-01`)
-- ============================================================================

private theorem select_loop_wp
    (thresholds : Slice Std.U64) (width : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ thresholds.val.length)
    (hprev : ∀ j (hj : j < i.val), width.val < (thresholds.val[j]'(by omega)).val) :
    select_loop thresholds width i ⦃ res =>
      match res with
      | some idx =>
          ∃ (hlt : idx.val < thresholds.val.length),
            (thresholds.val[idx.val]'hlt).val ≤ width.val ∧
            ∀ j (hj : j < idx.val), width.val < (thresholds.val[j]'(by omega)).val
      | none =>
          ∀ j (hj : j < thresholds.val.length), width.val < (thresholds.val[j]'hj).val ⦄ := by
  unfold select_loop
  rw [loop]
  by_cases hlt : i < Slice.len thresholds
  · have hilt : i.val < thresholds.val.length := by scalar_tac
    have hbody : select_loop.body thresholds width i ⦃ cf =>
        (cf = done (some i) ∧ (thresholds.val[i.val]'hilt).val ≤ width.val) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧ width.val < (thresholds.val[i.val]'hilt).val) ⦄ := by
      unfold select_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec thresholds i hilt); intro x hx
      by_cases hle : x ≤ width
      · rw [ite_eq_left hle, WP.spec_ok]
        have hle' : (thresholds.val[i.val]'hilt).val ≤ width.val := by
          have : x.val ≤ width.val := by scalar_tac
          rw [← hx]; exact this
        exact Or.inl ⟨rfl, hle'⟩
      · rw [ite_eq_right hle]
        have hgt' : width.val < (thresholds.val[i.val]'hilt).val := by
          have : width.val < x.val := by scalar_tac
          rw [← hx]; exact this
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        have hlen_le : thresholds.val.length ≤ Usize.max := by scalar_tac
        apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
        rw [WP.spec_ok]
        exact Or.inr ⟨i1, rfl, by omega, hgt'⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hle⟩ | ⟨i1, rfl, hi1, hgt⟩
    · rw [WP.spec_ok]
      exact ⟨hilt, hle, hprev⟩
    · have hprev1 : ∀ j (hj : j < i1.val), width.val < (thresholds.val[j]'(by omega)).val := by
        intro j hj
        by_cases hji : j < i.val
        · exact hprev j hji
        · have heq : j = i.val := by omega
          subst heq; exact hgt
      have hdec : thresholds.val.length - i1.val < thresholds.val.length - i.val := by omega
      have ih := select_loop_wp thresholds width i1 (by omega) hprev1
      unfold select_loop at ih
      exact ih
  · have hieq : i.val = thresholds.val.length := by scalar_tac
    have hdone : select_loop.body thresholds width i = ok (done none) := by
      unfold select_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    intro j hj
    exact hprev j (by omega)
termination_by thresholds.val.length - i.val

/-- **WB-01 (`dispatch::select`):** Totality and exact first-eligible index (`List.findIdx?`),
even when `thresholds` is unsorted (`dispatch/src/lib.rs:9-31`). -/
theorem s5_dispatch_select_spec (thresholds : Slice Std.U64) (width : Std.U64) :
    ∃ res : Option Std.Usize,
      dispatch.select thresholds width = ok res ∧
      (match res with
       | some i =>
           ∃ (hlt : i.val < thresholds.val.length),
             (thresholds.val[i.val]'hlt).val ≤ width.val ∧
             ∀ j (hj : j < i.val), width.val < (thresholds.val[j]'(by omega)).val
       | none =>
           ∀ j (hj : j < thresholds.val.length), width.val < (thresholds.val[j]'hj).val) ∧
      res.map (·.val) = (thresholds.val.map (·.val)).findIdx? (fun t => decide (t ≤ width.val)) := by
  have h0 : (0#usize : Std.Usize).val = 0 := by decide
  obtain ⟨res, hres, hspec⟩ := wp_to_exists
    (select_loop_wp thresholds width 0#usize (by omega) (fun j hj => by omega))
  refine ⟨res, hres, hspec, ?_⟩
  cases res with
  | none =>
    simp only [Option.map_none]
    symm
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩
    rw [List.mem_iff_getElem] at hu
    rcases hu with ⟨j, hj, rfl⟩
    have hgt := hspec j hj
    simp [Nat.not_le.mpr hgt]
  | some idx =>
    obtain ⟨hlt, hle, hprev⟩ := hspec
    simp only [Option.map_some]
    symm
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp [hlt], by simp [hle], fun j hj => ?_⟩
    simpa using hprev j hj

-- ============================================================================
-- 2. `dispatch::descending` (`WB-02`, closes Refuter R-01)
-- ============================================================================

private theorem descending_loop_wp
    (thresholds : Slice Std.U64) (i : Std.Usize)
    (hi1 : 1 ≤ i.val) (hi : i.val ≤ thresholds.val.length)
    (hprev : ∀ j (hj1 : 1 ≤ j) (hj : j < i.val),
      (thresholds.val[j]'(by omega)).val < (thresholds.val[j - 1]'(by omega)).val) :
    descending_loop thresholds i ⦃ b =>
      b = true ↔ ∀ j (hj1 : 1 ≤ j) (hj : j < thresholds.val.length),
        (thresholds.val[j]'hj).val < (thresholds.val[j - 1]'(by omega)).val ⦄ := by
  unfold descending_loop
  rw [loop]
  by_cases hlt : i < Slice.len thresholds
  · have hilt : i.val < thresholds.val.length := by scalar_tac
    have hbody : descending_loop.body thresholds i ⦃ cf =>
        (cf = done false ∧ (thresholds.val[i.val - 1]'(by omega)).val ≤ (thresholds.val[i.val]'hilt).val) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧
          (thresholds.val[i.val]'hilt).val < (thresholds.val[i.val - 1]'(by omega)).val) ⦄ := by
      unfold descending_loop.body
      rw [ite_eq_left hlt]
      have h1u : (1#usize : Std.Usize).val = 1 := by decide
      apply WP.spec_bind (Usize.sub_spec (by omega)); intro im1 him1
      have him1_val : im1.val = i.val - 1 := by omega
      apply WP.spec_bind (Slice.index_usize_spec thresholds im1 (by rw [Slice.length]; omega)); intro prev hprev_eq
      apply WP.spec_bind (Slice.index_usize_spec thresholds i hilt); intro cur hcur_eq
      have hprev_e : prev = thresholds.val[i.val - 1]'(by omega) := by simpa [him1_val] using hprev_eq
      by_cases hle : prev ≤ cur
      · rw [ite_eq_left hle, WP.spec_ok]
        have : prev.val ≤ cur.val := by scalar_tac
        rw [hprev_e, hcur_eq] at this
        exact Or.inl ⟨rfl, this⟩
      · rw [ite_eq_right hle]
        have hgt : cur.val < prev.val := by scalar_tac
        rw [hprev_e, hcur_eq] at hgt
        have hlen_le : thresholds.val.length ≤ Usize.max := by scalar_tac
        apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
        rw [WP.spec_ok]
        exact Or.inr ⟨i1, rfl, by omega, hgt⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hle⟩ | ⟨i1, rfl, hi1_val, hgt⟩
    · rw [WP.spec_ok]
      constructor
      · intro hf; cases hf
      · intro hall
        have := hall i.val hi1 hilt
        omega
    · have hprev1 : ∀ j (hj1 : 1 ≤ j) (hj : j < i1.val),
          (thresholds.val[j]'(by omega)).val < (thresholds.val[j - 1]'(by omega)).val := by
        intro j hj1 hj
        by_cases hji : j < i.val
        · exact hprev j hj1 hji
        · have heq : j = i.val := by omega
          subst heq; exact hgt
      have hdec : thresholds.val.length - i1.val < thresholds.val.length - i.val := by omega
      have ih := descending_loop_wp thresholds i1 (by omega) (by omega) hprev1
      unfold descending_loop at ih
      exact ih
  · have hieq : i.val = thresholds.val.length := by scalar_tac
    have hdone : descending_loop.body thresholds i = ok (done true) := by
      unfold descending_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    exact ⟨fun _ j hj1 hj => hprev j hj1 (by omega), fun _ => rfl⟩
termination_by thresholds.val.length - i.val

/-- **WB-02 (`dispatch::descending`, closes Refuter R-01):**
Exact bidirectional characterization WITH mandatory non-emptiness conjunct `0 < thresholds.length`
(`dispatch::descending(&[]) = false`, whereas `List.IsChain (· > ·) [] = True`). -/
theorem s5_dispatch_descending_iff (thresholds : Slice Std.U64) :
    ∃ b : Bool,
      dispatch.descending thresholds = ok b ∧
      (b = true ↔
        0 < thresholds.val.length ∧
        (thresholds.val.map (·.val)).IsChain (· > ·)) :=
  wp_to_exists (by
    unfold dispatch.descending
    apply WP.spec_bind (core.slice.Slice.is_empty_spec thresholds); intro empty hempty
    cases empty with
    | true =>
      rw [ite_eq_left rfl, WP.spec_ok]
      have h0 : thresholds.val.length = 0 := by simpa [Slice.length] using hempty
      exact ⟨by simp, fun ⟨hpos, _⟩ => absurd hpos (by omega)⟩
    | false =>
      rw [ite_eq_right (by decide : ¬ false = true)]
      have hpos : 0 < thresholds.val.length := by
        have hne : thresholds.val.length ≠ 0 := by simpa [Slice.length] using hempty
        omega
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      refine WP.spec_mono (descending_loop_wp thresholds 1#usize (by omega) (by omega)
        (fun j hj1 hj => by omega)) fun b hb => ?_
      rw [hb]
      constructor
      · intro hall
        refine ⟨hpos, ?_⟩
        rw [List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact hall (i + 1) (by omega) hi
      · intro ⟨_, hchain⟩ j hj1 hj
        rw [List.isChain_iff_getElem] at hchain
        have hstep := hchain (j - 1) (by simp; omega)
        simp only [List.getElem_map] at hstep
        have heq : j - 1 + 1 = j := by omega
        simpa [heq] using hstep)

-- ============================================================================
-- 3. `dispatch::tree_valid` (`WB-03`, closes Refuter R-02)
-- ============================================================================

/-- Header predicate mirroring `dispatch/src/grammar.rs:11-17`. -/
def nodeHeaderSpec (r : List ℕ) (t : List ℕ) (i : ℕ) : Prop :=
  i + 3 ≤ t.length ∧
  t[i]? = some 2 ∧
  ∃ band k arity,
    t[i + 1]? = some band ∧
    r[band]? = some k ∧
    2 ≤ k ∧
    t[i + 2]? = some arity ∧
    arity = 2 * k - 1

mutual
  /-- Half-open preorder single-tree grammar (`dispatch/src/grammar.rs:19-30`). -/
  def grammarOne (r t : List ℕ) (s e : ℕ) : Prop :=
    if h : s < e ∧ e ≤ t.length then
      if t[s]? = some 0 ∨ t[s]? = some 1 then
        e = s + 1
      else if _ : s + 3 ≤ e then
        nodeHeaderSpec r t s ∧
        ∃ arity, t[s + 2]? = some arity ∧ grammarForest r t (s + 3) e arity
      else False
    else False
  termination_by (e - s, 0)

  /-- Half-open preorder forest grammar (`dispatch/src/grammar.rs:32-43`). -/
  def grammarForest (r t : List ℕ) (s e count : ℕ) : Prop :=
    if _ : s ≤ e ∧ e ≤ t.length then
      match count with
      | 0 => s = e
      | c + 1 => ∃ mid, ∃ (_ : s < mid ∧ mid ≤ e), grammarOne r t s mid ∧ grammarForest r t mid e c
    else False
  termination_by (e - s, 1)
end

private theorem grammarOne_iff (r t : List ℕ) (s e : ℕ) :
    grammarOne r t s e ↔
      s < e ∧ e ≤ t.length ∧
      if t[s]? = some 0 ∨ t[s]? = some 1 then
        e = s + 1
      else
        nodeHeaderSpec r t s ∧ s + 3 ≤ e ∧
        ∃ arity, t[s + 2]? = some arity ∧ grammarForest r t (s + 3) e arity := by
  rw [grammarOne]
  by_cases h : s < e ∧ e ≤ t.length
  · rw [dite_eq_left h]
    by_cases hleaf : t[s]? = some 0 ∨ t[s]? = some 1
    · rw [ite_eq_left hleaf, ite_eq_left hleaf]
      exact ⟨fun heq => ⟨h.1, h.2, heq⟩, fun ⟨_, _, heq⟩ => heq⟩
    · rw [ite_eq_right hleaf, ite_eq_right hleaf]
      by_cases h3 : s + 3 ≤ e
      · rw [dite_eq_left h3]
        exact ⟨fun ⟨hhdr, rest⟩ => ⟨h.1, h.2, hhdr, h3, rest⟩, fun ⟨_, _, hhdr, _, rest⟩ => ⟨hhdr, rest⟩⟩
      · rw [dite_eq_right h3]
        exact ⟨False.elim, fun ⟨_, _, _, h3', _⟩ => h3 h3'⟩
  · rw [dite_eq_right h]
    exact ⟨False.elim, fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩⟩

private theorem grammarForest_zero (r t : List ℕ) (s e : ℕ) :
    grammarForest r t s e 0 ↔ s ≤ e ∧ e ≤ t.length ∧ s = e := by
  rw [grammarForest]
  by_cases h : s ≤ e ∧ e ≤ t.length
  · rw [dite_eq_left h]; exact ⟨fun heq => ⟨h.1, h.2, heq⟩, fun ⟨_, _, heq⟩ => heq⟩
  · rw [dite_eq_right h]; exact ⟨False.elim, fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩⟩

private theorem grammarForest_succ (r t : List ℕ) (s e c : ℕ) :
    grammarForest r t s e (c + 1) ↔
      s ≤ e ∧ e ≤ t.length ∧ ∃ mid, s < mid ∧ mid ≤ e ∧ grammarOne r t s mid ∧ grammarForest r t mid e c := by
  rw [grammarForest]
  by_cases h : s ≤ e ∧ e ≤ t.length
  · rw [dite_eq_left h]
    exact ⟨fun ⟨mid, hm, h1, h2⟩ => ⟨h.1, h.2, mid, hm.1, hm.2, h1, h2⟩,
      fun ⟨_, _, mid, h1, h2, h3, h4⟩ => ⟨mid, ⟨h1, h2⟩, h3, h4⟩⟩
  · rw [dite_eq_right h]
    exact ⟨False.elim, fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩⟩

private theorem grammar_concatenate (r t : List ℕ) :
    ∀ (left : ℕ) (s e right : ℕ), s ≤ e → e ≤ t.length →
      (grammarForest r t s e (left + right) ↔
        ∃ cut, s ≤ cut ∧ cut ≤ e ∧ grammarForest r t s cut left ∧ grammarForest r t cut e right) := by
  intro left
  induction left with
  | zero =>
    intro s e right hse he
    simp only [Nat.zero_add]
    constructor
    · intro hf
      exact ⟨s, le_refl _, hse, (grammarForest_zero r t s s).mpr ⟨le_refl _, by omega, rfl⟩, hf⟩
    · rintro ⟨cut, _, _, h0, hright⟩
      obtain ⟨_, _, hsc⟩ := (grammarForest_zero r t s cut).mp h0
      subst hsc; exact hright
  | succ l ih =>
    intro s e right hse he
    have heq : l + 1 + right = (l + right) + 1 := by omega
    rw [heq, grammarForest_succ]
    constructor
    · rintro ⟨_, _, mid, hsm, hme, hone, hrest⟩
      obtain ⟨cut, hmc, hce, hfl, hfr⟩ := (ih mid e right hme he).mp hrest
      refine ⟨cut, by omega, hce, ?_, hfr⟩
      rw [grammarForest_succ]
      exact ⟨by omega, by omega, mid, hsm, hmc, hone, hfl⟩
    · rintro ⟨cut, hsc, hce, hfl1, hfr⟩
      obtain ⟨_, _, mid, hsm, hmc, hone, hfl⟩ := (grammarForest_succ r t s cut l).mp hfl1
      refine ⟨hse, he, mid, hsm, by omega, hone, ?_⟩
      exact (ih mid e right (by omega) he).mpr ⟨cut, hmc, hce, hfl, hfr⟩

private theorem grammar_singleton (r t : List ℕ) :
    grammarOne r t 0 t.length ↔ grammarForest r t 0 t.length 1 := by
  rw [grammarForest_succ]
  constructor
  · intro hone
    obtain ⟨hpos, _, _⟩ := (grammarOne_iff r t 0 t.length).mp hone
    exact ⟨Nat.zero_le _, le_refl _, t.length, hpos, le_refl _, hone,
      (grammarForest_zero r t t.length t.length).mpr ⟨le_refl _, le_refl _, rfl⟩⟩
  · rintro ⟨_, _, mid, _, _, hone, h0⟩
    obtain ⟨_, _, hmeq⟩ := (grammarForest_zero r t mid t.length).mp h0
    subst hmeq; exact hone

private theorem grammar_finished (r t : List ℕ) (i n : ℕ) (hi : i ≤ t.length) (hstop : i = t.length ∨ n = 0) :
    grammarForest r t i t.length n ↔ i = t.length ∧ n = 0 := by
  cases n with
  | zero =>
    rw [grammarForest_zero]
    exact ⟨fun ⟨_, _, heq⟩ => ⟨heq, rfl⟩, fun ⟨heq, _⟩ => ⟨hi, le_refl _, heq⟩⟩
  | succ c =>
    rw [grammarForest_succ]
    rcases hstop with heq | hc
    · subst heq
      constructor
      · rintro ⟨_, _, mid, hlt, hle, _, _⟩; omega
      · rintro ⟨_, h0⟩; omega
    · omega

private theorem grammar_step (r t : List ℕ) (i n : ℕ) (hi : i < t.length) (hn : 0 < n) :
    grammarForest r t i t.length n ↔
      if t[i]? = some 0 ∨ t[i]? = some 1 then
        grammarForest r t (i + 1) t.length (n - 1)
      else
        nodeHeaderSpec r t i ∧
        ∃ arity, t[i + 2]? = some arity ∧ grammarForest r t (i + 3) t.length (arity + (n - 1)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcsub : c + 1 - 1 = c := by omega
  rw [hcsub, grammarForest_succ]
  by_cases hleaf : t[i]? = some 0 ∨ t[i]? = some 1
  · rw [ite_eq_left hleaf]
    constructor
    · rintro ⟨_, _, mid, hlt, hle, hone, hrest⟩
      obtain ⟨_, _, hmid⟩ := (grammarOne_iff r t i mid).mp hone
      rw [ite_eq_left hleaf] at hmid
      subst hmid; exact hrest
    · intro hrest
      refine ⟨by omega, le_refl _, i + 1, by omega, by omega, ?_, hrest⟩
      rw [grammarOne_iff, ite_eq_left hleaf]
      exact ⟨by omega, by omega, rfl⟩
  · rw [ite_eq_right hleaf]
    constructor
    · rintro ⟨_, _, mid, hlt, hle, hone, hrest⟩
      obtain ⟨_, _, hbody⟩ := (grammarOne_iff r t i mid).mp hone
      rw [ite_eq_right hleaf] at hbody
      obtain ⟨hhdr, hi3, arity, har, hch⟩ := hbody
      refine ⟨hhdr, arity, har, ?_⟩
      exact (grammar_concatenate r t arity (i + 3) t.length c (by omega) (le_refl _)).mpr
        ⟨mid, hi3, hle, hch, hrest⟩
    · rintro ⟨hhdr, arity, har, hcat⟩
      have hi3 : i + 3 ≤ t.length := hhdr.1
      obtain ⟨cut, hic, hcle, hch, hrest⟩ :=
        (grammar_concatenate r t arity (i + 3) t.length c hi3 (le_refl _)).mp hcat
      refine ⟨by omega, le_refl _, cut, by omega, hcle, ?_, hrest⟩
      rw [grammarOne_iff, ite_eq_right hleaf]
      exact ⟨by omega, hcle, hhdr, hic, arity, har, hch⟩

private theorem tree_valid_loop_wp
    (radices : Slice Std.U8) (tree : Slice Std.U32) (i : Std.Usize) (pending : Std.U128)
    (hi : i.val ≤ tree.val.length)
    (hpend : pending.val ≤ 1 + 508 * i.val) :
    tree_valid_loop radices tree i pending ⦃ b =>
      b = true ↔ grammarForest (radices.val.map (·.val)) (tree.val.map (·.val)) i.val tree.val.length pending.val ⦄ := by
  unfold tree_valid_loop
  rw [loop]
  dsimp only
  set r := radices.val.map (·.val)
  set t := tree.val.map (·.val)
  have htlen : t.length = tree.val.length := List.length_map _
  have hrlen : r.length = radices.val.length := List.length_map _
  have hus_le : Usize.max ≤ 2 ^ 64 - 1 := usize_max_le_u64_max
  have hu128 : U128.max = 2 ^ 128 - 1 := u128_max_val
  have hu32 : U32.max = 2 ^ 32 - 1 := u32_max_val
  have htree_max : tree.val.length ≤ Usize.max := by scalar_tac
  have htree_len_val : (Slice.len tree).val = tree.val.length := by scalar_tac
  by_cases hlt : i < Slice.len tree
  · have hilt : i.val < tree.val.length := by scalar_tac
    by_cases hpos : pending > 0#u128
    · have hp_pos : 0 < pending.val := by scalar_tac
      have hstep := grammar_step r t i.val pending.val (by omega) hp_pos
      rw [htlen] at hstep
      have hget_t : ∀ (k : ℕ) (hk : k < tree.val.length), t[k]? = some (tree.val[k]'hk).val := by
        intro k hk
        simp only [t, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
      have hget_r : ∀ (k : ℕ) (hk : k < radices.val.length), r[k]? = some (radices.val[k]'hk).val := by
        intro k hk
        simp only [r, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
      have hbody : tree_valid_loop.body radices tree i pending ⦃ cf =>
          (cf = done false ∧ ¬ grammarForest r t i.val tree.val.length pending.val) ∨
          (∃ i' p', cf = cont (i', p') ∧
            i.val < i'.val ∧ i'.val ≤ tree.val.length ∧ p'.val ≤ 1 + 508 * i'.val ∧
            (grammarForest r t i.val tree.val.length pending.val ↔
              grammarForest r t i'.val tree.val.length p'.val)) ⦄ := by
        unfold tree_valid_loop.body
        rw [ite_eq_left hlt, ite_eq_left hpos]
        apply WP.spec_bind (Slice.index_usize_spec tree i hilt); intro tag htag
        have h1u128 : (1#u128 : Std.U128).val = 1 := by decide
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        have h2u : (2#usize : Std.Usize).val = 2 := by decide
        have h3u : (3#usize : Std.Usize).val = 3 := by decide
        apply WP.spec_bind (U128.sub_spec (by omega)); intro pending1 hpending1
        have hp1_val : pending1.val = pending.val - 1 := by omega
        have htag_t : t[i.val]? = some tag.val := by rw [hget_t i.val hilt, htag]
        by_cases htag0 : tag = 0#u32
        · rw [ite_eq_left htag0]
          have ht0 : t[i.val]? = some 0 := by rw [htag_t, htag0]; decide
          apply WP.spec_bind (Usize.add_spec (by omega)); intro i2 hi2
          rw [WP.spec_ok]
          right
          refine ⟨i2, pending1, rfl, by omega, by omega, by omega, ?_⟩
          rw [hstep, ite_eq_left (Or.inl ht0), hp1_val]
          have : i2.val = i.val + 1 := by omega
          rw [this]
        · rw [ite_eq_right htag0]
          have hne0 : tag.val ≠ 0 := fun h => htag0 (UScalar.eq_of_val_eq (by simpa using h))
          by_cases htag1 : tag = 1#u32
          · rw [ite_eq_left htag1]
            have ht1 : t[i.val]? = some 1 := by rw [htag_t, htag1]; decide
            apply WP.spec_bind (Usize.add_spec (by omega)); intro i2 hi2
            rw [WP.spec_ok]
            right
            refine ⟨i2, pending1, rfl, by omega, by omega, by omega, ?_⟩
            rw [hstep, ite_eq_left (Or.inr ht1), hp1_val]
            have : i2.val = i.val + 1 := by omega
            rw [this]
          · rw [ite_eq_right htag1]
            have hne1 : tag.val ≠ 1 := fun h => htag1 (UScalar.eq_of_val_eq (by simpa using h))
            have hnotleaf : ¬ (t[i.val]? = some 0 ∨ t[i.val]? = some 1) := by
              rw [htag_t]; simp [hne0, hne1]
            rw [ite_eq_right hnotleaf] at hstep
            by_cases htag2 : tag != 2#u32
            · rw [ite_eq_left htag2, WP.spec_ok]
              left
              refine ⟨rfl, ?_⟩
              rw [hstep]; rintro ⟨hhdr, _⟩
              have h2 : tag.val ≠ 2 := by scalar_tac
              have heq2 := hhdr.2.1
              rw [htag_t] at heq2
              injection heq2 with heq2'
              exact h2 heq2'
            · rw [ite_eq_right htag2]
              have ht2 : tag.val = 2 := by scalar_tac
              apply WP.spec_bind (Usize.sub_spec (by rw [htree_len_val]; omega)); intro rem hrem
              have hrem_val : rem.val = tree.val.length - i.val := by rw [hrem.1, htree_len_val]
              by_cases hrem3 : rem < 3#usize
              · rw [ite_eq_left hrem3, WP.spec_ok]
                have hlt3 : tree.val.length - i.val < 3 := by
                  have : rem.val < 3 := by scalar_tac
                  omega
                left
                refine ⟨rfl, ?_⟩
                rw [hstep]; rintro ⟨hhdr, _⟩
                have := hhdr.1; omega
              · rw [ite_eq_right hrem3]
                have hge3 : i.val + 3 ≤ tree.val.length := by
                  have : 3 ≤ rem.val := by scalar_tac
                  omega
                apply WP.spec_bind (Usize.add_spec (by omega)); intro i4 hi4
                have hi4_val : i4.val = i.val + 1 := by omega
                apply WP.spec_bind (Slice.index_usize_spec tree i4 (by rw [Slice.length]; omega)); intro i5 hi5
                simp only [lift, bind_ok]
                have hband_cast : (UScalar.cast .Usize i5).val = i5.val := by scalar_tac
                have hi5_t : t[i.val + 1]? = some i5.val := by
                  rw [hget_t (i.val + 1) (by omega)]
                  congr 1; simpa [hi4_val] using congrArg UScalar.val hi5.symm
                by_cases hband_ge : UScalar.cast .Usize i5 ≥ Slice.len radices
                · rw [ite_eq_left hband_ge, WP.spec_ok]
                  have hge_r : radices.val.length ≤ i5.val := by
                    have : radices.val.length ≤ (UScalar.cast .Usize i5).val := by scalar_tac
                    omega
                  left
                  refine ⟨rfl, ?_⟩
                  rw [hstep]; rintro ⟨hhdr, _⟩
                  rcases hhdr.2.2 with ⟨band, k, arity, hb, hrb, _⟩
                  rw [hi5_t] at hb; injection hb with hbeq; subst hbeq
                  have hlt_r : i5.val < r.length := by
                    by_contra hge'; push Not at hge'
                    rw [List.getElem?_eq_none hge'] at hrb; cases hrb
                  omega
                · rw [ite_eq_right hband_ge]
                  have hband_lt : (UScalar.cast .Usize i5).val < radices.val.length := by scalar_tac
                  apply WP.spec_bind (Slice.index_usize_spec radices (UScalar.cast .Usize i5) hband_lt); intro i7 hi7
                  have hk_cast : (UScalar.cast .U32 i7).val = i7.val := by scalar_tac
                  have hi7_r : r[i5.val]? = some i7.val := by
                    rw [hget_r i5.val (by omega)]
                    congr 1; simpa [hband_cast] using congrArg UScalar.val hi7.symm
                  apply WP.spec_bind (Usize.add_spec (by omega)); intro i8 hi8
                  have hi8_val : i8.val = i.val + 2 := by omega
                  apply WP.spec_bind (Slice.index_usize_spec tree i8 (by rw [Slice.length]; omega)); intro arity harity
                  have har_t : t[i.val + 2]? = some arity.val := by
                    rw [hget_t (i.val + 2) (by omega)]
                    congr 1; simpa [hi8_val] using congrArg UScalar.val harity.symm
                  by_cases hklt2 : UScalar.cast .U32 i7 < 2#u32
                  · rw [ite_eq_left hklt2, WP.spec_ok]
                    have hk2 : i7.val < 2 := by
                      have : (UScalar.cast .U32 i7).val < 2 := by scalar_tac
                      omega
                    left
                    refine ⟨rfl, ?_⟩
                    rw [hstep]; rintro ⟨hhdr, _⟩
                    rcases hhdr.2.2 with ⟨band, k, ar, hb, hrb, hkge, _⟩
                    rw [hi5_t] at hb; injection hb with hbeq; subst hbeq
                    rw [hi7_r] at hrb; injection hrb with hkeq; subst hkeq
                    omega
                  · rw [ite_eq_right hklt2]
                    have hkge2 : 2 ≤ i7.val := by
                      have : 2 ≤ (UScalar.cast .U32 i7).val := by scalar_tac
                      omega
                    have hi7_le : i7.val ≤ 255 := by scalar_tac
                    have h2u32 : (2#u32 : Std.U32).val = 2 := by decide
                    have h1u32 : (1#u32 : Std.U32).val = 1 := by decide
                    apply WP.spec_bind (U32.mul_spec (by rw [h2u32, hk_cast]; omega)); intro i9 hi9
                    apply WP.spec_bind (U32.sub_spec (by rw [hi9, h2u32, hk_cast, h1u32]; omega)); intro i10 hi10
                    have hi10_val : i10.val = 2 * i7.val - 1 := by rw [hi10.1, hi9, h2u32, hk_cast, h1u32]
                    by_cases har_ne : arity != i10
                    · rw [ite_eq_left har_ne, WP.spec_ok]
                      have hne_ar : arity.val ≠ 2 * i7.val - 1 := by
                        have : arity.val ≠ i10.val := by scalar_tac
                        omega
                      left
                      refine ⟨rfl, ?_⟩
                      rw [hstep]; rintro ⟨hhdr, _⟩
                      rcases hhdr.2.2 with ⟨band, k, ar, hb, hrb, _, har', hform⟩
                      rw [hi5_t] at hb; injection hb with hbeq; subst hbeq
                      rw [hi7_r] at hrb; injection hrb with hkeq; subst hkeq
                      rw [har_t] at har'; injection har' with hareq; subst hareq
                      exact hne_ar hform
                    · rw [ite_eq_right har_ne]
                      have har_eq : arity.val = 2 * i7.val - 1 := by
                        have : arity.val = i10.val := by scalar_tac
                        omega
                      have har_le : arity.val ≤ 509 := by omega
                      have har_cast : (UScalar.cast .U128 arity).val = arity.val := by scalar_tac
                      have hp2_no_ovf : pending1.val + (UScalar.cast .U128 arity).val ≤ U128.max := by
                        rw [har_cast, hu128]; omega
                      apply WP.spec_bind (U128.add_spec hp2_no_ovf); intro pending2 hpending2
                      apply WP.spec_bind (Usize.add_spec (by omega)); intro i12 hi12
                      rw [WP.spec_ok]
                      right
                      have hi12_val : i12.val = i.val + 3 := by omega
                      have hp2_val : pending2.val = arity.val + (pending.val - 1) := by
                        rw [hpending2, har_cast, hp1_val]; omega
                      refine ⟨i12, pending2, rfl, by omega, by omega, by omega, ?_⟩
                      rw [hstep]
                      have hhdr : nodeHeaderSpec r t i.val := by
                        refine ⟨by omega, by rw [htag_t, ht2], i5.val, i7.val, arity.val, hi5_t, hi7_r, hkge2, har_t, har_eq⟩
                      constructor
                      · rintro ⟨_, ar', har', hfor⟩
                        rw [har_t] at har'; injection har' with heq; subst heq
                        rwa [hi12_val, hp2_val]
                      · intro hfor
                        rw [hi12_val, hp2_val] at hfor
                        exact ⟨hhdr, arity.val, har_t, hfor⟩
      apply WP.spec_bind hbody; intro cf hcf
      rcases hcf with ⟨rfl, hnot⟩ | ⟨i', p', rfl, hinc, hle', hp', hiff⟩
      · rw [WP.spec_ok]
        exact ⟨by simp, fun hf => absurd hf hnot⟩
      · have hdec : tree.val.length - i'.val < tree.val.length - i.val := by omega
        have ih := tree_valid_loop_wp radices tree i' p' hle' hp'
        unfold tree_valid_loop at ih
        refine WP.spec_mono ih fun b hb => ?_
        rw [hb, hiff]
    · -- i < len, pending = 0
      have hp0 : pending.val = 0 := by scalar_tac
      have hne_len : i ≠ Slice.len tree := fun heq => by
        have : i.val = tree.val.length := by rw [heq, htree_len_val]
        omega
      have hdone : tree_valid_loop.body radices tree i pending = ok (done false) := by
        unfold tree_valid_loop.body
        rw [ite_eq_left hlt, ite_eq_right hpos, ite_eq_right hne_len]
      rw [hdone, bind_ok, WP.spec_ok]
      have hfin := grammar_finished r t i.val pending.val (by omega) (Or.inr hp0)
      rw [htlen] at hfin
      rw [hfin]
      exact ⟨by simp, fun ⟨heq, _⟩ => by omega⟩
  · -- i = len
    have hieq : i.val = tree.val.length := by scalar_tac
    have hi_eq_len : i = Slice.len tree := UScalar.eq_of_val_eq (by rw [hieq, htree_len_val])
    have hdone : tree_valid_loop.body radices tree i pending = ok (done (decide (pending = 0#u128))) := by
      unfold tree_valid_loop.body
      rw [ite_eq_right hlt, ite_eq_left hi_eq_len]
    rw [hdone, bind_ok, WP.spec_ok]
    have hfin := grammar_finished r t i.val pending.val (by omega) (Or.inl (by omega))
    rw [htlen] at hfin
    rw [hfin]
    constructor
    · intro hdec
      have hp0 : pending = 0#u128 := of_decide_eq_true hdec
      exact ⟨hieq, by rw [hp0]; decide⟩
    · rintro ⟨_, hp0⟩
      apply decide_eq_true
      exact UScalar.eq_of_val_eq (by simpa using hp0)
termination_by tree.val.length - i.val

/-- **WB-03a (`dispatch::tree_valid`, closes Refuter R-02):**
Totality (using Aeneas platform bound `Usize.max ≤ 2^64 - 1` so `pending ≤ 1 + 508 * i < 2^128`)
and exact equivalence with full-span `grammarOne`. -/
theorem s5_dispatch_tree_valid_iff (radices : Slice Std.U8) (tree : Slice Std.U32) :
    ∃ b : Bool,
      dispatch.tree_valid radices tree = ok b ∧
      (b = true ↔
        grammarOne (radices.val.map (·.val)) (tree.val.map (·.val)) 0 tree.val.length) :=
  wp_to_exists (by
    unfold dispatch.tree_valid
    have h0 : (0#usize : Std.Usize).val = 0 := by decide
    have h1 : (1#u128 : Std.U128).val = 1 := by decide
    refine WP.spec_mono (tree_valid_loop_wp radices tree 0#usize 1#u128 (by omega) (by omega)) fun b hb => ?_
    rw [hb, h0, h1]
    have hsing := grammar_singleton (radices.val.map (·.val)) (tree.val.map (·.val))
    rw [List.length_map] at hsing
    exact hsing.symm)

-- ============================================================================
-- 4. Constructive Correspondence with `LoweringTree` (mirrors `Shor.ShorLoweringTree`)
-- ============================================================================

/-- Finite lowering tree mirroring upstream `Shor.ShorLoweringTree` (`Framework/Policy.lean:423`). -/
inductive LoweringTree where
  | leaf : LoweringTree
  | bands : LoweringTree
  | node (band arity : ℕ) (children : Fin arity → LoweringTree) : LoweringTree

/-- Preorder serialization of `LoweringTree`. -/
def encodePreorder : LoweringTree → List ℕ
  | .leaf => [0]
  | .bands => [1]
  | .node band arity children =>
      [2, band, arity] ++ ((List.finRange arity).flatMap fun i => encodePreorder (children i))

/-- Structural radix consistency between `LoweringTree` and a `radices` table. -/
def treeMatchesRadices (r : List ℕ) : LoweringTree → Prop
  | .leaf => True
  | .bands => True
  | .node band arity children =>
      (∃ k, r[band]? = some k ∧ 2 ≤ k ∧ arity = 2 * k - 1) ∧
      ∀ i : Fin arity, treeMatchesRadices r (children i)

/-- Slice of list `t` on half-open interval `[s, e)`. -/
def subList (t : List ℕ) (s e : ℕ) : List ℕ :=
  (t.drop s).take (e - s)

private theorem subList_length (t : List ℕ) (s e : ℕ) (hse : s ≤ e) (he : e ≤ t.length) :
    (subList t s e).length = e - s := by
  unfold subList
  rw [List.length_take, List.length_drop]
  omega

private theorem subList_getElem? (t : List ℕ) (s e k : ℕ) (hk : k < e - s) :
    (subList t s e)[k]? = t[s + k]? := by
  unfold subList
  rw [List.getElem?_take_of_lt hk, List.getElem?_drop]

private theorem subList_append (t : List ℕ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    subList t a b ++ subList t b c = subList t a c := by
  unfold subList
  have h1 : t.drop b = (t.drop a).drop (b - a) := by
    rw [List.drop_drop]; congr 1; omega
  rw [h1]
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h2, List.take_add]

private theorem subList_singleton (t : List ℕ) (s x : ℕ) (hx : t[s]? = some x) :
    subList t s (s + 1) = [x] := by
  have hlt : s < t.length := by
    by_contra hge; push Not at hge
    rw [List.getElem?_eq_none hge] at hx; cases hx
  have hlen : (subList t s (s + 1)).length = 1 := by
    rw [subList_length t s (s + 1) (by omega) (by omega)]; omega
  have h0 : (subList t s (s + 1))[0]? = some x := by
    rw [subList_getElem? t s (s + 1) 0 (by omega), Nat.add_zero]; exact hx
  cases hs : subList t s (s + 1) with
  | nil => simp [hs] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hs] at h0; rw [h0]
    | cons _ _ => simp [hs] at hlen

private theorem subList_triple (t : List ℕ) (s a b c : ℕ)
    (ha : t[s]? = some a) (hb : t[s + 1]? = some b) (hc : t[s + 2]? = some c) :
    subList t s (s + 3) = [a, b, c] := by
  rw [← subList_append t s (s + 1) (s + 3) (by omega) (by omega),
      ← subList_append t (s + 1) (s + 2) (s + 3) (by omega) (by omega),
      subList_singleton t s a ha,
      subList_singleton t (s + 1) b hb,
      subList_singleton t (s + 2) c hc]
  rfl

private theorem subList_full (t : List ℕ) : subList t 0 t.length = t := by
  unfold subList; simp

private theorem encodePreorder_nonempty (tr : LoweringTree) : 0 < (encodePreorder tr).length := by
  cases tr with
  | leaf => simp [encodePreorder]
  | bands => simp [encodePreorder]
  | node b a ch => simp [encodePreorder]

private theorem grammarOne_of_encode (r : List ℕ) :
    ∀ (tr : LoweringTree) (t : List ℕ) (s e : ℕ),
      s ≤ e → e ≤ t.length →
      subList t s e = encodePreorder tr →
      treeMatchesRadices r tr →
      grammarOne r t s e := by
  intro tr
  induction tr with
  | leaf =>
    intro t s e hse he hsub _
    have hlen : e - s = 1 := by
      have := congrArg List.length hsub
      rw [subList_length t s e hse he] at this
      simpa [encodePreorder] using this
    have ht0 : t[s]? = some 0 := by
      have h := subList_getElem? t s e 0 (by omega)
      rw [hsub, Nat.add_zero] at h; simpa [encodePreorder] using h.symm
    rw [grammarOne_iff, ite_eq_left (Or.inl ht0)]
    exact ⟨by omega, he, by omega⟩
  | bands =>
    intro t s e hse he hsub _
    have hlen : e - s = 1 := by
      have := congrArg List.length hsub
      rw [subList_length t s e hse he] at this
      simpa [encodePreorder] using this
    have ht1 : t[s]? = some 1 := by
      have h := subList_getElem? t s e 0 (by omega)
      rw [hsub, Nat.add_zero] at h; simpa [encodePreorder] using h.symm
    rw [grammarOne_iff, ite_eq_left (Or.inr ht1)]
    exact ⟨by omega, he, by omega⟩
  | node band arity children ih =>
    intro t s e hse he hsub ⟨⟨k, hrb, hk2, har⟩, hch⟩
    have hlen_ge3 : 3 ≤ e - s := by
      have := congrArg List.length hsub
      rw [subList_length t s e hse he] at this
      simp [encodePreorder] at this
      omega
    have ht0 : t[s]? = some 2 := by
      have h := subList_getElem? t s e 0 (by omega)
      rw [hsub, Nat.add_zero] at h; simpa [encodePreorder] using h.symm
    have ht1 : t[s + 1]? = some band := by
      have h := subList_getElem? t s e 1 (by omega)
      rw [hsub] at h; simpa [encodePreorder] using h.symm
    have ht2 : t[s + 2]? = some arity := by
      have h := subList_getElem? t s e 2 (by omega)
      rw [hsub] at h; simpa [encodePreorder] using h.symm
    have hnotleaf : ¬ (t[s]? = some 0 ∨ t[s]? = some 1) := by rw [ht0]; simp
    have hhdr : nodeHeaderSpec r t s :=
      ⟨by omega, ht0, band, k, arity, ht1, hrb, hk2, ht2, har⟩
    have htail_eq : subList t (s + 3) e =
        (List.finRange arity).flatMap fun i => encodePreorder (children i) := by
      have hsp := subList_append t s (s + 3) e (by omega) (by omega)
      rw [hsub, subList_triple t s 2 band arity ht0 ht1 ht2] at hsp
      simp only [encodePreorder, List.cons_append, List.nil_append, List.cons.injEq, true_and] at hsp
      exact hsp
    have hfor_gen : ∀ (l : List (Fin arity)) (a : ℕ),
        a ≤ e → subList t a e = l.flatMap (fun i => encodePreorder (children i)) →
        grammarForest r t a e l.length := by
      intro l
      induction l with
      | nil =>
        intro a ha hsub_a
        have hlen0 : e - a = 0 := by
          have := congrArg List.length hsub_a
          rw [subList_length t a e ha he] at this
          simpa using this
        exact (grammarForest_zero r t a e).mpr ⟨ha, he, by omega⟩
      | cons idx rest ihr =>
        intro a ha hsub_a
        simp only [List.flatMap_cons, List.length_cons] at hsub_a ⊢
        set d := (encodePreorder (children idx)).length
        have hd_pos : 0 < d := encodePreorder_nonempty (children idx)
        have hle_len : d ≤ e - a := by
          have := congrArg List.length hsub_a
          rw [subList_length t a e ha he, List.length_append] at this
          omega
        have hsp := subList_append t a (a + d) e (by omega) (by omega)
        rw [hsub_a] at hsp
        have hlen_l : (subList t a (a + d)).length = (encodePreorder (children idx)).length := by
          rw [subList_length t a (a + d) (by omega) (by omega)]; omega
        obtain ⟨h1, h2⟩ := List.append_inj hsp hlen_l
        rw [grammarForest_succ]
        refine ⟨ha, he, a + d, by omega, by omega,
          ih idx t a (a + d) (by omega) (by omega) h1 (hch idx),
          ihr (a + d) (by omega) h2⟩
    have hfor := hfor_gen (List.finRange arity) (s + 3) (by omega) htail_eq
    rw [List.length_finRange] at hfor
    rw [grammarOne_iff, ite_eq_right hnotleaf]
    exact ⟨by omega, he, hhdr, by omega, arity, ht2, hfor⟩

private theorem decode_of_grammar (r t : List ℕ) :
    ∀ (m : ℕ),
      (∀ s e, e - s ≤ m → grammarOne r t s e →
        ∃ tr : LoweringTree, encodePreorder tr = subList t s e ∧ treeMatchesRadices r tr) ∧
      (∀ s e c, e - s ≤ m → grammarForest r t s e c →
        ∃ ch : Fin c → LoweringTree,
          ((List.finRange c).flatMap fun i => encodePreorder (ch i)) = subList t s e ∧
          ∀ i : Fin c, treeMatchesRadices r (ch i)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hone_m : ∀ s e, e - s ≤ m → grammarOne r t s e →
        ∃ tr : LoweringTree, encodePreorder tr = subList t s e ∧ treeMatchesRadices r tr := by
      intro s e hle hone
      obtain ⟨hse, he, hbody⟩ := (grammarOne_iff r t s e).mp hone
      by_cases hleaf : t[s]? = some 0 ∨ t[s]? = some 1
      · rw [ite_eq_left hleaf] at hbody
        subst hbody
        rcases hleaf with h0 | h1
        · exact ⟨.leaf, by rw [subList_singleton t s 0 h0]; rfl, trivial⟩
        · exact ⟨.bands, by rw [subList_singleton t s 1 h1]; rfl, trivial⟩
      · rw [ite_eq_right hleaf] at hbody
        obtain ⟨hhdr, hi3, arity, har, hfor⟩ := hbody
        rcases hhdr with ⟨_, ht0, band, k, ar', ht1, hrb, hk2, ht2, har_eq⟩
        rw [har] at ht2; injection ht2 with heq; subst heq
        have hlt_m : e - (s + 3) < m := by omega
        obtain ⟨ch, hch_enc, hch_ok⟩ := (ih (e - (s + 3)) hlt_m).2 (s + 3) e arity (le_refl _) hfor
        refine ⟨.node band arity ch, ?_, ⟨⟨k, hrb, hk2, har_eq⟩, hch_ok⟩⟩
        unfold encodePreorder
        rw [hch_enc, ← subList_triple t s 2 band arity ht0 ht1 har,
            subList_append t s (s + 3) e (by omega) hi3]
    refine ⟨hone_m, ?_⟩
    intro s e c hle hfor
    induction c generalizing s with
    | zero =>
      obtain ⟨_, he, heq⟩ := (grammarForest_zero r t s e).mp hfor
      subst heq
      refine ⟨fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
      have hlen0 : (subList t s s).length = 0 := by
        rw [subList_length t s s (le_refl _) he]; omega
      rw [List.length_eq_zero_iff.mp hlen0]; rfl
    | succ c ihc =>
      obtain ⟨hse, he, mid, hsm, hme, hone, hrest⟩ := (grammarForest_succ r t s e c).mp hfor
      obtain ⟨tr0, htr0_enc, htr0_ok⟩ := hone_m s mid (by omega) hone
      obtain ⟨chr, hchr_enc, hchr_ok⟩ := ihc mid (by omega) hrest
      refine ⟨Fin.cons tr0 chr, ?_, ?_⟩
      · rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [htr0_enc, hchr_enc, subList_append t s mid e (by omega) hme]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa using htr0_ok
        · intro j; simpa using hchr_ok j

/-- **WB-03b (`dispatch::tree_valid` ↔ `LoweringTree` mirroring upstream `Shor.ShorLoweringTree`):**
Exact constructive correspondence between accepted preorder token arrays and well-formed
`LoweringTree` values (`Framework/Policy.lean:423-434`). -/
theorem s5_dispatch_tree_valid_iff_lowering_tree (radices : Slice Std.U8) (tree : Slice Std.U32) :
    dispatch.tree_valid radices tree = ok true ↔
      ∃ t : LoweringTree,
        encodePreorder t = tree.val.map (·.val) ∧
        treeMatchesRadices (radices.val.map (·.val)) t := by
  obtain ⟨b, hb, hiff⟩ := s5_dispatch_tree_valid_iff radices tree
  rw [hb]
  constructor
  · intro hok
    have hbt : b = true := ok_inj hok
    have hgram := hiff.mp hbt
    have hlen : (tree.val.map (·.val)).length = tree.val.length := List.length_map _
    obtain ⟨tr, henc, hok'⟩ :=
      (decode_of_grammar (radices.val.map (·.val)) (tree.val.map (·.val)) tree.val.length).1
        0 tree.val.length (by omega) hgram
    rw [← hlen, subList_full] at henc
    exact ⟨tr, henc, hok'⟩
  · rintro ⟨tr, henc, hok'⟩
    congr 1
    apply hiff.mpr
    have hlen : (tree.val.map (·.val)).length = tree.val.length := List.length_map _
    apply grammarOne_of_encode (radices.val.map (·.val)) tr (tree.val.map (·.val)) 0 tree.val.length
      (Nat.zero_le _) (by omega)
    · rw [← hlen, subList_full]; exact henc.symm
    · exact hok'

end ForShor2.DispatchBridge
