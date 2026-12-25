import GadgetDagCore

/-!
# ForShor 2.0 Declarative Participant Gadget-DAG S5 Bridge (`GadgetDagS5Bridge.lean`)

Proves **7 / 7 FULL totality + bidirectional (`↔`)** correspondence theorems directly over EVERY
`pub fn` of the Charon/Aeneas-extracted shipped Rust crate `GadgetDagCore.lean`
(`workspace/crates/kernel/gadget_dag_core/src/lib.rs`, compiled directly by `verus --no-cheating`
into the shipped unified `forshor` CLI binary):

  1. `s5_dag_op_admissible_iff`
  1b. `s5_dag_op_context_admissible_iff`
  2. `s5_dag_ordered_two_ctrl_distinct_iff`
  3. `s5_dag_wire_disjoint_slices_iff`
  4. `s5_dag_ancilla_balance_ok_iff`
  5. `s5_dag_edge_topological_ok_iff`
  6. `s5_dag_live_peak_and_t_arith_iff`

Zero `sorry`, zero custom axioms, compiled with `-DwarningAsError=true`.
-/

open Aeneas Aeneas.Std Result ControlFlow gadget_dag_core

namespace ForShor2.GadgetDagS5Bridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u64_max_val : U64.max = 18446744073709551615 := by scalar_tac
private theorem u128_max_val : U128.max = 340282366920938463463374607431768211455 := by scalar_tac

/-- Exact operation-admissibility predicate matching `gadget_dag_core::dag_op_admissible`
(blocking BOTH `OP_MEASURE_RESET = 9` and measurement-based `OP_AND_DAGGER = 2` under coherent control per Li A24). -/
def dagOpAdmissibleSpec (op_code num_controls num_targets : ℕ) (under_control : Bool) : Prop :=
  op_code ≤ 10 ∧
  1 ≤ num_targets ∧
  ¬ (under_control = true ∧ (op_code = 9 ∨ op_code = 2)) ∧
  (if op_code = 0 ∨ op_code = 1 ∨ op_code = 2 then num_controls = 2 ∧ num_targets = 1
   else if op_code = 3 then num_controls = 1 ∧ num_targets = 2
   else if op_code = 9 then num_controls = 0 ∧ 1 ≤ num_targets
   else True)

/-- Extended Li A24 + OF-09 N2 context-algebra admissibility predicate matching
`gadget_dag_core::dag_op_context_admissible` (`B3 / R0.3`). -/
def dagOpContextAdmissibleSpec
    (op_code num_controls num_targets : ℕ)
    (under_control uses_mx global_phase_exact : Bool) : Prop :=
  ¬ (under_control = true ∧ (uses_mx = true ∨ global_phase_exact = false)) ∧
  dagOpAdmissibleSpec op_code num_controls num_targets under_control

/-- Exact duplicate-free slice predicate matching `gadget_dag_core::slice_no_dup`. -/
def sliceNoDupSpec (s : List Std.U64) : Prop :=
  ∀ (i j : ℕ) (hi : i < s.length) (hj : j < s.length), i ≠ j → (s[i]'hi).val ≠ (s[j]'hj).val

/-- Exact pairwise-disjoint slices predicate matching `gadget_dag_core::slices_disjoint`. -/
def slicesDisjointSpec (a b : List Std.U64) : Prop :=
  ∀ (i j : ℕ) (hi : i < a.length) (hj : j < b.length), (a[i]'hi).val ≠ (b[j]'hj).val

/-- Exact 4-role node wire disjointness & duplicate-freedom predicate matching
`gadget_dag_core::dag_wire_disjoint_slices`. -/
def dagWireDisjointSpec (controls targets clean_ancs dirty_ancs : List Std.U64) : Prop :=
  sliceNoDupSpec controls ∧
  sliceNoDupSpec targets ∧
  sliceNoDupSpec clean_ancs ∧
  sliceNoDupSpec dirty_ancs ∧
  slicesDisjointSpec controls targets ∧
  slicesDisjointSpec controls clean_ancs ∧
  slicesDisjointSpec controls dirty_ancs ∧
  slicesDisjointSpec targets clean_ancs ∧
  slicesDisjointSpec targets dirty_ancs ∧
  slicesDisjointSpec clean_ancs dirty_ancs

-- =========================================================================
-- 1. `dag_op_admissible`
-- =========================================================================

theorem s5_dag_op_admissible_iff
    (op_code : Std.U8) (num_controls num_targets : Std.U64) (under_control : Bool) :
    ∃ ok_b, dag_op_admissible op_code num_controls num_targets under_control = ok ok_b ∧
      (ok_b = true ↔ dagOpAdmissibleSpec op_code.val num_controls.val num_targets.val under_control) :=
  wp_to_exists (by
    unfold dag_op_admissible dagOpAdmissibleSpec
    cases under_control <;> (step* <;> simp_all <;> try omega)
    constructor
    · intro h; subst h; refine ⟨by omega, by decide, by omega⟩
    · intro h; apply UScalar.eq_of_val_eq; have h0 : (0#u64 : Std.U64).val = 0 := by decide
      rw [h.2.1, h0])

-- =========================================================================
-- 1b. `dag_op_context_admissible` (`B3 / R0.3`: Li A24 + OF-09 N2)
-- =========================================================================

theorem s5_dag_op_context_admissible_iff
    (op_code : Std.U8) (num_controls num_targets : Std.U64)
    (under_control uses_mx global_phase_exact : Bool) :
    ∃ ok_b, dag_op_context_admissible op_code num_controls num_targets under_control uses_mx global_phase_exact = ok ok_b ∧
      (ok_b = true ↔ dagOpContextAdmissibleSpec op_code.val num_controls.val num_targets.val under_control uses_mx global_phase_exact) := by
  unfold dag_op_context_admissible dagOpContextAdmissibleSpec
  cases under_control with
  | false =>
    obtain ⟨ok_b, hok, hiff⟩ := s5_dag_op_admissible_iff op_code num_controls num_targets false
    refine ⟨ok_b, by simpa using hok, ?_⟩
    simpa using hiff
  | true =>
    cases uses_mx with
    | true =>
      exact ⟨false, by simp, by simp⟩
    | false =>
      cases global_phase_exact with
      | false =>
        exact ⟨false, by simp, by simp⟩
      | true =>
        obtain ⟨ok_b, hok, hiff⟩ := s5_dag_op_admissible_iff op_code num_controls num_targets true
        refine ⟨ok_b, by simpa using hok, ?_⟩
        simpa using hiff

-- =========================================================================
-- 2. `dag_ordered_two_ctrl_distinct`
-- =========================================================================

theorem s5_dag_ordered_two_ctrl_distinct_iff (c0 c1 target : Std.U64) :
    ∃ ok_b, dag_ordered_two_ctrl_distinct c0 c1 target = ok ok_b ∧
      (ok_b = true ↔ (c0.val ≠ c1.val ∧ c0.val ≠ target.val ∧ c1.val ≠ target.val)) :=
  wp_to_exists (by
    unfold dag_ordered_two_ctrl_distinct
    step*)

-- =========================================================================
-- 3. `dag_wire_disjoint_slices` (nested loops over slices)
-- =========================================================================

private theorem check_no_dup_inner_body_spec (s : Slice Std.U64) (n : Std.Usize)
    (ok1 : Bool) (i j : Std.Usize)
    (hn : n.val = s.val.length) (hi : i.val < s.val.length) (hlt : j < n) :
    check_no_dup_loop0_loop0.body s n i ok1 j ⦃ cf =>
      ∃ ok2 j1,
        cf = cont (ok2, j1) ∧
        j1.val = j.val + 1 ∧
        (ok2 = true ↔ (ok1 = true ∧ ∀ (hj_lt : j.val < s.val.length),
          (s.val[i.val]'hi).val ≠ (s.val[j.val]'hj_lt).val)) ⦄ := by
  unfold check_no_dup_loop0_loop0.body
  rw [ite_eq_left hlt]
  have hj_lt : j.val < s.val.length := by scalar_tac
  apply WP.spec_bind (Slice.index_usize_spec s i hi); intro si hsi
  apply WP.spec_bind (Slice.index_usize_spec s j hj_lt); intro sj hsj
  have hok2_spec :
      (if si = sj then ok false else ok ok1) ⦃ ok2 =>
        ok2 = true ↔ (ok1 = true ∧ ∀ (hj' : j.val < s.val.length),
          (s.val[i.val]'hi).val ≠ (s.val[j.val]'hj').val) ⦄ := by
    by_cases heq : si = sj
    · rw [ite_eq_left heq, WP.spec_ok]
      have hv : (s.val[i.val]'hi).val = (s.val[j.val]'hj_lt).val := by rw [← hsi, ← hsj, heq]
      simp [hv, hj_lt]
    · rw [ite_eq_right heq, WP.spec_ok]
      have hne : (s.val[i.val]'hi).val ≠ (s.val[j.val]'hj_lt).val := by
        intro hv; apply heq; apply UScalar.eq_of_val_eq; rw [hsi, hsj]; exact hv
      simp [hne]
  apply WP.spec_bind hok2_spec; intro ok2 hok2
  have hadd_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
    have hlen_le : s.val.length ≤ Usize.max := s.length_ineq
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  apply WP.spec_bind (Usize.add_spec hadd_ok); intro j1 hj1
  rw [WP.spec_ok]
  have hj1_val : j1.val = j.val + 1 := by
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  exact ⟨ok2, j1, rfl, hj1_val, hok2⟩

private theorem check_no_dup_inner_spec (s : Slice Std.U64) (n : Std.Usize)
    (ok1 : Bool) (i j : Std.Usize)
    (hn : n.val = s.val.length) (hi : i.val < s.val.length) (hj : j.val ≤ s.val.length) :
    check_no_dup_loop0_loop0 s n ok1 i j ⦃ r =>
      r = true ↔
        (ok1 = true ∧ ∀ (q : ℕ) (hq : q < s.val.length), j.val ≤ q →
          (s.val[i.val]'hi).val ≠ (s.val[q]'hq).val) ⦄ := by
  unfold check_no_dup_loop0_loop0
  rw [loop]
  by_cases hlt : j < n
  · have hj_lt : j.val < s.val.length := by scalar_tac
    apply WP.spec_bind (check_no_dup_inner_body_spec s n ok1 i j hn hi hlt)
    intro cf hcf
    rcases hcf with ⟨ok2, j1, rfl, hj1_val, hok2⟩
    have hdec : n.val - j1.val < n.val - j.val := by omega
    have ih := check_no_dup_inner_spec s n ok2 i j1 hn hi (by omega)
    unfold check_no_dup_loop0_loop0 at ih
    refine WP.spec_mono ih ?_
    intro r hr
    rw [hr, hok2, hj1_val]
    constructor
    · rintro ⟨⟨hok1', hneq_j⟩, hrest⟩
      refine ⟨hok1', fun q hq hge => ?_⟩
      by_cases hqj : q = j.val
      · subst hqj; exact hneq_j hq
      · exact hrest q hq (by omega)
    · rintro ⟨hok1', hall⟩
      exact ⟨⟨hok1', fun hj' => hall j.val hj' (Nat.le_refl _)⟩, fun q hq hge => hall q hq (by omega)⟩
  · have hdone : check_no_dup_loop0_loop0.body s n i ok1 j = ok (done ok1) := by
      unfold check_no_dup_loop0_loop0.body; rw [ite_eq_right hlt]
    dsimp only
    rw [hdone, bind_ok, WP.spec_ok]
    have hj_ge : s.val.length ≤ j.val := by scalar_tac
    constructor
    · intro h; exact ⟨h, fun q hq hge => by omega⟩
    · intro h; exact h.1
termination_by n.val - j.val
decreasing_by exact hdec

private theorem check_no_dup_outer_body_spec (s : Slice Std.U64) (n : Std.Usize)
    (ok1 : Bool) (i : Std.Usize)
    (hn : n.val = s.val.length) (hlt : i < n) :
    check_no_dup_loop0.body s n ok1 i ⦃ cf =>
      ∃ ok2 i1,
        cf = cont (ok2, i1) ∧
        i1.val = i.val + 1 ∧
        (ok2 = true ↔ (ok1 = true ∧ ∀ (hi_lt : i.val < s.val.length) (q : ℕ) (hq : q < s.val.length),
          i.val < q → (s.val[i.val]'hi_lt).val ≠ (s.val[q]'hq).val)) ⦄ := by
  unfold check_no_dup_loop0.body
  rw [ite_eq_left hlt]
  have hi_lt : i.val < s.val.length := by scalar_tac
  have hadd_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
    have hlen_le : s.val.length ≤ Usize.max := s.length_ineq
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  apply WP.spec_bind (Usize.add_spec hadd_ok); intro j hj
  have hj_val : j.val = i.val + 1 := by
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  apply WP.spec_bind (check_no_dup_inner_spec s n ok1 i j hn hi_lt (by omega)); intro ok2 hok2
  apply WP.spec_bind (Usize.add_spec hadd_ok); intro i1 hi1
  rw [WP.spec_ok]
  have hi1_val : i1.val = i.val + 1 := by
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  refine ⟨ok2, i1, rfl, hi1_val, ?_⟩
  rw [hok2, hj_val]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ q hq hlt' => h2 q hq (by omega)⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun q hq hge => h2 hi_lt q hq (by omega)⟩⟩

private theorem check_no_dup_outer_spec (s : Slice Std.U64) (n : Std.Usize)
    (ok1 : Bool) (i : Std.Usize)
    (hn : n.val = s.val.length) (hi : i.val ≤ s.val.length) :
    check_no_dup_loop0 s n ok1 i ⦃ r =>
      r = true ↔
        (ok1 = true ∧ ∀ (p q : ℕ) (hp : p < s.val.length) (hq : q < s.val.length),
          i.val ≤ p → p < q → (s.val[p]'hp).val ≠ (s.val[q]'hq).val) ⦄ := by
  unfold check_no_dup_loop0
  rw [loop]
  by_cases hlt : i < n
  · have hi_lt : i.val < s.val.length := by scalar_tac
    apply WP.spec_bind (check_no_dup_outer_body_spec s n ok1 i hn hlt)
    intro cf hcf
    rcases hcf with ⟨ok2, i1, rfl, hi1_val, hok2⟩
    have hdec : n.val - i1.val < n.val - i.val := by omega
    have ih := check_no_dup_outer_spec s n ok2 i1 hn (by omega)
    unfold check_no_dup_loop0 at ih
    refine WP.spec_mono ih ?_
    intro r hr
    rw [hr, hok2, hi1_val]
    constructor
    · rintro ⟨⟨hok1', hrow⟩, hrest⟩
      refine ⟨hok1', fun p q hp hq hge hpq => ?_⟩
      by_cases hpi : p = i.val
      · subst hpi; exact hrow hp q hq hpq
      · exact hrest p q hp hq (by omega) hpq
    · rintro ⟨hok1', hall⟩
      refine ⟨⟨hok1', fun hi' q hq hlt' => hall i.val q hi' hq (Nat.le_refl _) hlt'⟩,
        fun p q hp hq hge hpq => hall p q hp hq (by omega) hpq⟩
  · have hdone : check_no_dup_loop0.body s n ok1 i = ok (done ok1) := by
      unfold check_no_dup_loop0.body; rw [ite_eq_right hlt]
    dsimp only
    rw [hdone, bind_ok, WP.spec_ok]
    have hi_ge : s.val.length ≤ i.val := by scalar_tac
    constructor
    · intro h; exact ⟨h, fun p q hp _ hge _ => by omega⟩
    · intro h; exact h.1
termination_by n.val - i.val
decreasing_by exact hdec

theorem check_no_dup_spec (s : Slice Std.U64) :
    check_no_dup s ⦃ r => r = true ↔ sliceNoDupSpec s.val ⦄ := by
  unfold check_no_dup
  have hn : (Slice.len s).val = s.val.length := by scalar_tac
  have h0 : (0#usize : Std.Usize).val ≤ s.val.length := by scalar_tac
  refine WP.spec_mono (check_no_dup_outer_spec s (Slice.len s) true 0#usize hn h0) ?_
  intro r hr
  rw [hr]
  unfold sliceNoDupSpec
  have h0v : (0#usize : Std.Usize).val = 0 := by decide
  rw [h0v]
  constructor
  · rintro ⟨_, hall⟩ i j hi hj hne
    by_cases hlt : i < j
    · exact hall i j hi hj (Nat.zero_le _) hlt
    · exact fun heq => hall j i hj hi (Nat.zero_le _) (by omega) heq.symm
  · intro h
    exact ⟨rfl, fun p q hp hq _ hpq => h p q hp hq (by omega)⟩

private theorem check_pair_disjoint_inner_body_spec (a b : Slice Std.U64) (nb : Std.Usize)
    (ok1 : Bool) (i j : Std.Usize)
    (hnb : nb.val = b.val.length) (hi : i.val < a.val.length) (hlt : j < nb) :
    check_pair_disjoint_loop0_loop0.body a b nb i ok1 j ⦃ cf =>
      ∃ ok2 j1,
        cf = cont (ok2, j1) ∧
        j1.val = j.val + 1 ∧
        (ok2 = true ↔ (ok1 = true ∧ ∀ (hj_lt : j.val < b.val.length),
          (a.val[i.val]'hi).val ≠ (b.val[j.val]'hj_lt).val)) ⦄ := by
  unfold check_pair_disjoint_loop0_loop0.body
  rw [ite_eq_left hlt]
  have hj_lt : j.val < b.val.length := by scalar_tac
  apply WP.spec_bind (Slice.index_usize_spec a i hi); intro ai hai
  apply WP.spec_bind (Slice.index_usize_spec b j hj_lt); intro bj hbj
  have hok2_spec :
      (if ai = bj then ok false else ok ok1) ⦃ ok2 =>
        ok2 = true ↔ (ok1 = true ∧ ∀ (hj' : j.val < b.val.length),
          (a.val[i.val]'hi).val ≠ (b.val[j.val]'hj').val) ⦄ := by
    by_cases heq : ai = bj
    · rw [ite_eq_left heq, WP.spec_ok]
      have hv : (a.val[i.val]'hi).val = (b.val[j.val]'hj_lt).val := by rw [← hai, ← hbj, heq]
      simp [hv, hj_lt]
    · rw [ite_eq_right heq, WP.spec_ok]
      have hne : (a.val[i.val]'hi).val ≠ (b.val[j.val]'hj_lt).val := by
        intro hv; apply heq; apply UScalar.eq_of_val_eq; rw [hai, hbj]; exact hv
      simp [hne]
  apply WP.spec_bind hok2_spec; intro ok2 hok2
  have hadd_ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by
    have hlen_le : b.val.length ≤ Usize.max := b.length_ineq
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  apply WP.spec_bind (Usize.add_spec hadd_ok); intro j1 hj1
  rw [WP.spec_ok]
  have hj1_val : j1.val = j.val + 1 := by
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  exact ⟨ok2, j1, rfl, hj1_val, hok2⟩

private theorem check_pair_disjoint_inner_spec (a b : Slice Std.U64) (nb : Std.Usize)
    (ok1 : Bool) (i j : Std.Usize)
    (hnb : nb.val = b.val.length) (hi : i.val < a.val.length) (hj : j.val ≤ b.val.length) :
    check_pair_disjoint_loop0_loop0 a b nb ok1 i j ⦃ r =>
      r = true ↔
        (ok1 = true ∧ ∀ (q : ℕ) (hq : q < b.val.length), j.val ≤ q →
          (a.val[i.val]'hi).val ≠ (b.val[q]'hq).val) ⦄ := by
  unfold check_pair_disjoint_loop0_loop0
  rw [loop]
  by_cases hlt : j < nb
  · have hj_lt : j.val < b.val.length := by scalar_tac
    apply WP.spec_bind (check_pair_disjoint_inner_body_spec a b nb ok1 i j hnb hi hlt)
    intro cf hcf
    rcases hcf with ⟨ok2, j1, rfl, hj1_val, hok2⟩
    have hdec : nb.val - j1.val < nb.val - j.val := by omega
    have ih := check_pair_disjoint_inner_spec a b nb ok2 i j1 hnb hi (by omega)
    unfold check_pair_disjoint_loop0_loop0 at ih
    refine WP.spec_mono ih ?_
    intro r hr
    rw [hr, hok2, hj1_val]
    constructor
    · rintro ⟨⟨hok1', hneq_j⟩, hrest⟩
      refine ⟨hok1', fun q hq hge => ?_⟩
      by_cases hqj : q = j.val
      · subst hqj; exact hneq_j hq
      · exact hrest q hq (by omega)
    · rintro ⟨hok1', hall⟩
      exact ⟨⟨hok1', fun hj' => hall j.val hj' (Nat.le_refl _)⟩, fun q hq hge => hall q hq (by omega)⟩
  · have hdone : check_pair_disjoint_loop0_loop0.body a b nb i ok1 j = ok (done ok1) := by
      unfold check_pair_disjoint_loop0_loop0.body; rw [ite_eq_right hlt]
    dsimp only
    rw [hdone, bind_ok, WP.spec_ok]
    have hj_ge : b.val.length ≤ j.val := by scalar_tac
    constructor
    · intro h; exact ⟨h, fun q hq hge => by omega⟩
    · intro h; exact h.1
termination_by nb.val - j.val
decreasing_by exact hdec

private theorem check_pair_disjoint_outer_body_spec (a b : Slice Std.U64) (na nb : Std.Usize)
    (ok1 : Bool) (i : Std.Usize)
    (hna : na.val = a.val.length) (hnb : nb.val = b.val.length) (hlt : i < na) :
    check_pair_disjoint_loop0.body a b na nb ok1 i ⦃ cf =>
      ∃ ok2 i1,
        cf = cont (ok2, i1) ∧
        i1.val = i.val + 1 ∧
        (ok2 = true ↔ (ok1 = true ∧ ∀ (hi_lt : i.val < a.val.length) (q : ℕ) (hq : q < b.val.length),
          (a.val[i.val]'hi_lt).val ≠ (b.val[q]'hq).val)) ⦄ := by
  unfold check_pair_disjoint_loop0.body
  rw [ite_eq_left hlt]
  have hi_lt : i.val < a.val.length := by scalar_tac
  have h0le : (0#usize : Std.Usize).val ≤ b.val.length := by scalar_tac
  apply WP.spec_bind (check_pair_disjoint_inner_spec a b nb ok1 i 0#usize hnb hi_lt h0le); intro ok2 hok2
  have hadd_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
    have hlen_le : a.val.length ≤ Usize.max := a.length_ineq
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  apply WP.spec_bind (Usize.add_spec hadd_ok); intro i1 hi1
  rw [WP.spec_ok]
  have hi1_val : i1.val = i.val + 1 := by
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  have h0v : (0#usize : Std.Usize).val = 0 := by decide
  refine ⟨ok2, i1, rfl, hi1_val, ?_⟩
  rw [hok2, h0v]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ q hq => h2 q hq (Nat.zero_le _)⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun q hq _ => h2 hi_lt q hq⟩⟩

private theorem check_pair_disjoint_outer_spec (a b : Slice Std.U64) (na nb : Std.Usize)
    (ok1 : Bool) (i : Std.Usize)
    (hna : na.val = a.val.length) (hnb : nb.val = b.val.length) (hi : i.val ≤ a.val.length) :
    check_pair_disjoint_loop0 a b na nb ok1 i ⦃ r =>
      r = true ↔
        (ok1 = true ∧ ∀ (p q : ℕ) (hp : p < a.val.length) (hq : q < b.val.length),
          i.val ≤ p → (a.val[p]'hp).val ≠ (b.val[q]'hq).val) ⦄ := by
  unfold check_pair_disjoint_loop0
  rw [loop]
  by_cases hlt : i < na
  · have hi_lt : i.val < a.val.length := by scalar_tac
    apply WP.spec_bind (check_pair_disjoint_outer_body_spec a b na nb ok1 i hna hnb hlt)
    intro cf hcf
    rcases hcf with ⟨ok2, i1, rfl, hi1_val, hok2⟩
    have hdec : na.val - i1.val < na.val - i.val := by omega
    have ih := check_pair_disjoint_outer_spec a b na nb ok2 i1 hna hnb (by omega)
    unfold check_pair_disjoint_loop0 at ih
    refine WP.spec_mono ih ?_
    intro r hr
    rw [hr, hok2, hi1_val]
    constructor
    · rintro ⟨⟨hok1', hrow⟩, hrest⟩
      refine ⟨hok1', fun p q hp hq hge => ?_⟩
      by_cases hpi : p = i.val
      · subst hpi; exact hrow hp q hq
      · exact hrest p q hp hq (by omega)
    · rintro ⟨hok1', hall⟩
      refine ⟨⟨hok1', fun hi' q hq => hall i.val q hi' hq (Nat.le_refl _)⟩,
        fun p q hp hq hge => hall p q hp hq (by omega)⟩
  · have hdone : check_pair_disjoint_loop0.body a b na nb ok1 i = ok (done ok1) := by
      unfold check_pair_disjoint_loop0.body; rw [ite_eq_right hlt]
    dsimp only
    rw [hdone, bind_ok, WP.spec_ok]
    have hi_ge : a.val.length ≤ i.val := by scalar_tac
    constructor
    · intro h; exact ⟨h, fun p _ hp _ hge => by omega⟩
    · intro h; exact h.1
termination_by na.val - i.val
decreasing_by exact hdec

theorem check_pair_disjoint_spec (a b : Slice Std.U64) :
    check_pair_disjoint a b ⦃ r => r = true ↔ slicesDisjointSpec a.val b.val ⦄ := by
  unfold check_pair_disjoint
  have hna : (Slice.len a).val = a.val.length := by scalar_tac
  have hnb : (Slice.len b).val = b.val.length := by scalar_tac
  have h0 : (0#usize : Std.Usize).val ≤ a.val.length := by scalar_tac
  refine WP.spec_mono (check_pair_disjoint_outer_spec a b (Slice.len a) (Slice.len b) true 0#usize hna hnb h0) ?_
  intro r hr
  rw [hr]
  unfold slicesDisjointSpec
  have h0v : (0#usize : Std.Usize).val = 0 := by decide
  rw [h0v]
  exact ⟨fun h i j hi hj => h.2 i j hi hj (Nat.zero_le _), fun h => ⟨rfl, fun p q hp hq _ => h p q hp hq⟩⟩

private theorem bind_and_check {m : Result Bool} {k : Result Bool} {P Q : Prop}
    (hm : m ⦃ b => b = true ↔ P ⦄) (hk : k ⦃ b => b = true ↔ Q ⦄) :
    (do let b ← m; if b then k else ok false) ⦃ r => r = true ↔ (P ∧ Q) ⦄ := by
  apply WP.spec_bind hm
  intro b hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨False.elim, fun ⟨hp, _⟩ => Bool.noConfusion (hb.mpr hp)⟩
  · simp only [↓reduceIte]
    refine WP.spec_mono hk ?_
    intro r hr
    rw [hr]
    exact ⟨fun hq => ⟨hb.mp rfl, hq⟩, fun ⟨_, hq⟩ => hq⟩

theorem s5_dag_wire_disjoint_slices_iff
    (controls targets clean_ancs dirty_ancs : Slice Std.U64) :
    ∃ ok_b, dag_wire_disjoint_slices controls targets clean_ancs dirty_ancs = ok ok_b ∧
      (ok_b = true ↔ dagWireDisjointSpec controls.val targets.val clean_ancs.val dirty_ancs.val) :=
  wp_to_exists (by
    unfold dag_wire_disjoint_slices dagWireDisjointSpec
    exact
      bind_and_check (check_no_dup_spec controls) <|
      bind_and_check (check_no_dup_spec targets) <|
      bind_and_check (check_no_dup_spec clean_ancs) <|
      bind_and_check (check_no_dup_spec dirty_ancs) <|
      bind_and_check (check_pair_disjoint_spec controls targets) <|
      bind_and_check (check_pair_disjoint_spec controls clean_ancs) <|
      bind_and_check (check_pair_disjoint_spec controls dirty_ancs) <|
      bind_and_check (check_pair_disjoint_spec targets clean_ancs) <|
      bind_and_check (check_pair_disjoint_spec targets dirty_ancs) <|
      check_pair_disjoint_spec clean_ancs dirty_ancs)

-- =========================================================================
-- 4. `dag_ancilla_balance_ok`
-- =========================================================================

theorem s5_dag_ancilla_balance_ok_iff
    (and_allocs and_uncomputes clean_alloc_wires clean_freed_wires : Std.U64) :
    ∃ ok_b, dag_ancilla_balance_ok and_allocs and_uncomputes clean_alloc_wires clean_freed_wires = ok ok_b ∧
      (ok_b = true ↔ (and_allocs.val = and_uncomputes.val ∧ clean_alloc_wires.val = clean_freed_wires.val)) :=
  wp_to_exists (by
    unfold dag_ancilla_balance_ok
    step*)

-- =========================================================================
-- 5. `dag_edge_topological_ok`
-- =========================================================================

theorem s5_dag_edge_topological_ok_iff (src_pos dst_pos : Std.U64) :
    ∃ ok_b, dag_edge_topological_ok src_pos dst_pos = ok ok_b ∧
      (ok_b = true ↔ src_pos.val < dst_pos.val) :=
  wp_to_exists (by
    unfold dag_edge_topological_ok
    step*)

-- =========================================================================
-- 6. `dag_live_peak_and_t_arith`
-- =========================================================================

theorem s5_dag_live_peak_and_t_arith_iff
    (base_q peak_clean_anc dirty_q toffoli_count and_count : Std.U64) :
    ∃ out, dag_live_peak_and_t_arith base_q peak_clean_anc dirty_q toffoli_count and_count = ok out ∧
      (out.isSome ↔ (
        base_q.val ≤ 16777216 ∧
        peak_clean_anc.val ≤ 16777216 ∧
        dirty_q.val ≤ 16777216 ∧
        toffoli_count.val ≤ 1000000000000 ∧
        and_count.val ≤ 1000000000000)) ∧
      (∀ live_q t_arith, out = some (live_q, t_arith) →
        live_q.val = base_q.val + peak_clean_anc.val + dirty_q.val ∧
        t_arith.val = 4 * (toffoli_count.val + and_count.val)) :=
  wp_to_exists (by
    unfold dag_live_peak_and_t_arith
    have h64 := u64_max_val
    have h128 := u128_max_val
    step*; simp_all)

-- Mandatory `#print axioms` audit for ALL 7 Gadget-DAG S5 correspondence theorems
#print axioms s5_dag_op_admissible_iff
#print axioms s5_dag_op_context_admissible_iff
#print axioms s5_dag_ordered_two_ctrl_distinct_iff
#print axioms s5_dag_wire_disjoint_slices_iff
#print axioms s5_dag_ancilla_balance_ok_iff
#print axioms s5_dag_edge_topological_ok_iff
#print axioms s5_dag_live_peak_and_t_arith_iff

end ForShor2.GadgetDagS5Bridge
