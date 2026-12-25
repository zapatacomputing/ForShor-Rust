import MethodRulesCore
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `method_rules` (`MethodRulesBridge.lean`)

Proves FULL totality + exact bidirectional (`↔`) mathematical specifications directly over
ALL `28 / 28` Charon/Aeneas-extracted `pub fn`s (plus private `aggregate`) of the shipped
Layer-1 Verus kernel `MethodRulesCore.lean` (`ForShor-Rust@3e03270`:
`crates/kernel/method_rules/src/lib.rs`,
SHA-256 `6522c26d1a7a07b5734756fa0445344139c952391e9d13bf887bf9e91e0fc0b3`):

  1. `board_ok`                 — G1 board/arity/tree/scratch/shave admission (`↔`)
  2. `resolve`                  — hierarchical rotation method resolution (`site → leaf → global → 1`)
  3. `twiddle`                  — native-QFT product twiddle selector (B2 family tag `9` rule)
  4. `readout_ok`               — measured recycling causal isolation & restoration (`↔`)
  5. `exponent_owner`           — coherent exponent register owner resolution
  6. `live_width`               — single-register live qubit width & peak workspace (`↔`)
  7. `active`                   — QFT role activity predicate (`0..4`, `↔`)
  8. `family_ok`                — QFT family catalytic/method admission (`↔`)
  9. `kick_ok`                  — phase-kickback step & bit-width bounds (`↔`)
  10. `power_index`             — causal exponent-bit indexing (`↔`)
  11. `controlled_extra`        — totalized controlled-product workspace formula
  12. `proper_divisor`          — exact nontrivial divisor check `1 < d < n ∧ d ∣ n` (`↔`)
  13. `factor_event`            — strict/minimal factoring event verification (`↔`)
  14. `add_mass`                — checked probability-mass partition addition (`↔`)
  15. `tap_budget`              — exact F1 tap rotation pool split & `(2*rem+rnd+prep)*200 = den` (`↔`)
  16. `grid_factor`             — exact rational grid tolerance factors `(17600*R, 7*D)` (`↔`)
  17. `kick_charge`             — exact `4*(bits-1)` T-count formula for phase kickback
  18. `merge_gradient`          — conditional gradient-register width monotonicity
  19. `hybrid_ok`               — hybrid-topology field admission (`↔`)
  20. `same`                    — exact byte-slice equality (`a.val = b.val`, `↔`)
  21. `parent_ok`               — pinned release origination & inheritance check (`↔`)
  22. `ceiling`                 — canonical positive ASCII decimal coefficient check (`↔`)
  23. `replace`                 — checked inclusive term replacement `total - old + per_call * calls` (`↔`)
  24. `peak`                    — shared workspace high-water mark + persistent catalyst (`↔`)
  25. `assemble`                — coherent vs measured single-register template assembly (`↔`)
  26. `board_ok_v2`             — Phase U1 extended 6-board admission (`0..5`, `↔`)
  27. `live_width_multi`        — Phase U1 multi-register live width (`↔`)
  28. `feedback_rotations_multi`— Phase U1 exact `M - d` intra-register feedback rotation count (`↔`)

**Honest Pinned-Aeneas `ab0f217` Boundary (`3 / 31` `pub fn`s blocked on unmodified `.rs`):**
  - `multi_power_index`: `InterpLoopsFixedPoint.ml:158` (`loop_fixed_point_max_num_iters = 2`)
  - `verify_interleaved_schedule`: `PrePasses.ml:670` (`Breaks to outer loops`)
  - `assemble_multi`: `PrePasses.ml:607` / `InterpLoops.ml:169` (`Early returns inside of loops`)
Those 3 functions remain Verus-verified (`S4`, 55 checks, 0 errors) and are NOT promoted to `S5` here.

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result ControlFlow method_rules

namespace ForShor2.MethodRulesBridge

-- ============================================================================
-- 0. Internal WP & List Sum Helpers
-- ============================================================================

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u64_max_val : core.num.U64.MAX.val = U64.max := by
  have h1 : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
  have h2 : U64.max = 2 ^ 64 - 1 := by scalar_tac
  omega

/-- Exact `ℕ` prefix sum `∑_{j=0}^{n-1} xs[j]` over a `List Std.U64`. -/
def sumU64 (xs : List Std.U64) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      let v : ℕ := if h : n < xs.length then (xs[n]'h).val else 0
      sumU64 xs n + v

/-- Every entry in `xs[0..n)` is strictly positive. -/
def allPosU64 (xs : List Std.U64) : ℕ → Prop
  | 0 => True
  | n + 1 =>
      (if h : n < xs.length then 0 < (xs[n]'h).val else False) ∧ allPosU64 xs n

private theorem sumU64_mono (xs : List Std.U64) {a b : ℕ} (hab : a ≤ b) :
    sumU64 xs a ≤ sumU64 xs b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    by_cases h : a = k + 1
    · subst h; exact le_refl _
    · have hle := ih (by omega)
      simp only [sumU64]
      omega

private theorem sumU64_ge_elem (xs : List Std.U64) {i : ℕ} (hi : i < xs.length) :
    (xs[i]'hi).val ≤ sumU64 xs xs.length := by
  have h1 : (xs[i]'hi).val ≤ sumU64 xs (i + 1) := by
    simp only [sumU64, dite_eq_left hi]; omega
  exact le_trans h1 (sumU64_mono xs (by omega))

private theorem sumU64_ge_len (xs : List Std.U64) (n : ℕ) (hn : n ≤ xs.length)
    (hpos : allPosU64 xs n) : n ≤ sumU64 xs n := by
  induction n with
  | zero => simp [sumU64]
  | succ k ih =>
    simp only [allPosU64, dite_eq_left (show k < xs.length by omega)] at hpos
    simp only [sumU64, dite_eq_left (show k < xs.length by omega)]
    have hk := ih (by omega) hpos.2
    omega

private theorem allPosU64_mono {xs : List Std.U64} {a b : ℕ} (hab : a ≤ b)
    (h : allPosU64 xs b) : allPosU64 xs a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; trivial
  | succ k ih =>
    by_cases heq : a = k + 1
    · subst heq; exact h
    · exact ih (by omega) h.2

-- ============================================================================
-- 1. `board_ok`, `board_ok_v2`, `resolve`, `twiddle`, `readout_ok`, `exponent_owner`
-- ============================================================================

/-- Exact bidirectional specification of `method_rules::board_ok`. -/
theorem s5_board_ok_iff (board : Std.U8) (triple tree scratch_negation sliced shave : Bool) :
    ∃ okb, board_ok board triple tree scratch_negation sliced shave = ok okb ∧
      (okb = true ↔
        board.val ≤ 2 ∧
        (triple = true ↔ board.val = 1) ∧
        ¬ (triple = true ∧ tree = true) ∧
        ¬ (board.val = 2 ∧ scratch_negation = true) ∧
        ¬ (scratch_negation = true ∧ sliced = true) ∧
        ¬ (shave = true ∧ (tree = true ∨ scratch_negation = true ∨ sliced = true))) :=
  wp_to_exists (by
    unfold board_ok
    by_cases hgt : board > 2#u8
    · rw [ite_eq_left hgt, WP.spec_ok]
      have : 2 < board.val := by scalar_tac
      exact ⟨by simp, fun h => by omega⟩
    · rw [ite_eq_right hgt]
      have hle2 : board.val ≤ 2 := by scalar_tac
      by_cases hb1 : board = 1#u8
      · cases triple <;> cases tree <;> cases scratch_negation <;> cases sliced <;> cases shave <;>
          simp [hb1, WP.spec_ok]
      · have hb1v : board.val ≠ 1 := fun h => hb1 (UScalar.eq_of_val_eq (by rw [h]; decide))
        by_cases hb2 : board = 2#u8
        · cases triple <;> cases tree <;> cases scratch_negation <;> cases sliced <;> cases shave <;>
            simp [hb2, WP.spec_ok]
        · have hb2v : board.val ≠ 2 := fun h => hb2 (UScalar.eq_of_val_eq (by rw [h]; decide))
          cases triple <;> cases tree <;> cases scratch_negation <;> cases sliced <;> cases shave <;>
            simp [hb1, hb1v, hb2, hb2v, hle2, WP.spec_ok])

/-- Exact bidirectional specification of `method_rules::board_ok_v2` (Phase U1 boards `0..5`). -/
theorem s5_board_ok_v2_iff (board : Std.U8) (triple tree scratch_negation sliced shave : Bool) :
    ∃ okb, board_ok_v2 board triple tree scratch_negation sliced shave = ok okb ∧
      (okb = true ↔
        board.val ≤ 5 ∧
        (triple = true ↔ board.val = 1) ∧
        ¬ (triple = true ∧ tree = true) ∧
        ¬ (2 ≤ board.val ∧ scratch_negation = true) ∧
        ¬ (scratch_negation = true ∧ sliced = true) ∧
        ¬ (shave = true ∧ (tree = true ∨ scratch_negation = true ∨ sliced = true))) :=
  wp_to_exists (by
    unfold board_ok_v2
    by_cases hgt : board > 5#u8
    · rw [ite_eq_left hgt, WP.spec_ok]
      have : 5 < board.val := by scalar_tac
      exact ⟨by simp, fun h => by omega⟩
    · rw [ite_eq_right hgt]
      have hle5 : board.val ≤ 5 := by scalar_tac
      by_cases hb1 : board = 1#u8
      · cases triple <;> cases tree <;> cases scratch_negation <;> cases sliced <;> cases shave <;>
          simp [hb1, WP.spec_ok]
      · have hb1v : board.val ≠ 1 := fun h => hb1 (UScalar.eq_of_val_eq (by rw [h]; decide))
        by_cases hbge2 : board ≥ 2#u8
        · have hbge2v : 2 ≤ board.val := by scalar_tac
          cases triple <;> cases tree <;> cases scratch_negation <;> cases sliced <;> cases shave <;>
            simp [hb1, hb1v, hbge2, hbge2v, hle5, WP.spec_ok]
        · have hblt2v : ¬ (2 ≤ board.val) := by scalar_tac
          cases triple <;> cases tree <;> cases scratch_negation <;> cases sliced <;> cases shave <;>
            simp [hb1, hb1v, hbge2, hblt2v, hle5, WP.spec_ok])

/-- Exact specification of `method_rules::resolve`. -/
theorem s5_resolve_spec (site leaf global : Std.U8) :
    ∃ m, resolve site leaf global = ok m ∧
      m.val ≠ 0 ∧
      (site.val ≠ 0 → m.val = site.val) ∧
      (site.val = 0 → leaf.val ≠ 0 → m.val = leaf.val) ∧
      (site.val = 0 → leaf.val = 0 → global.val ≠ 0 → m.val = global.val) ∧
      (site.val = 0 → leaf.val = 0 → global.val = 0 → m.val = 1) :=
  wp_to_exists (by
    unfold resolve
    by_cases hs : site != 0#u8
    · rw [ite_eq_left hs, WP.spec_ok]
      have hsv : site.val ≠ 0 := by scalar_tac
      exact ⟨hsv, fun _ => rfl, fun h => absurd h hsv, fun h => absurd h hsv, fun h => absurd h hsv⟩
    · rw [ite_eq_right hs]
      have hsv : site.val = 0 := by scalar_tac
      by_cases hl : leaf != 0#u8
      · rw [ite_eq_left hl, WP.spec_ok]
        have hlv : leaf.val ≠ 0 := by scalar_tac
        exact ⟨hlv, fun h => absurd hsv h, fun _ _ => rfl, fun _ h => absurd h hlv, fun _ h => absurd h hlv⟩
      · rw [ite_eq_right hl]
        have hlv : leaf.val = 0 := by scalar_tac
        by_cases hg : global != 0#u8
        · rw [ite_eq_left hg, WP.spec_ok]
          have hgv : global.val ≠ 0 := by scalar_tac
          exact ⟨hgv, fun h => absurd hsv h, fun _ h => absurd hlv h, fun _ _ _ => rfl, fun _ _ h => absurd h hgv⟩
        · rw [ite_eq_right hg, WP.spec_ok]
          have hgv : global.val = 0 := by scalar_tac
          have h1 : (1#u8 : Std.U8).val = 1 := by decide
          exact ⟨by omega, fun h => absurd hsv h, fun _ h => absurd hlv h, fun _ _ h => absurd hgv h, fun _ _ _ => h1⟩)

/-- Exact specification of `method_rules::twiddle`. -/
theorem s5_twiddle_spec (site leaf global : Std.U8) :
    ∃ m, twiddle site leaf global = ok m ∧
      (leaf.val = 9 ∧ site.val ≤ 1 → m.val = 9) ∧
      (1 < site.val → m.val = site.val) ∧
      (site.val = 1 ∧ leaf.val ≠ 9 → m.val = 1) ∧
      (site.val = 0 ∧ leaf.val ≠ 0 → m.val = leaf.val) ∧
      (site.val = 0 ∧ leaf.val = 0 → m.val = if global.val = 0 then 1 else global.val) :=
  wp_to_exists (by
    unfold twiddle
    obtain ⟨mr, hmr, _, hms, hml, hmg, hmd⟩ := s5_resolve_spec site leaf global
    by_cases hl9 : leaf = 9#u8
    · rw [ite_eq_left hl9]
      have hl9v : leaf.val = 9 := by rw [hl9]; decide
      by_cases hs1 : site ≤ 1#u8
      · rw [ite_eq_left hs1, WP.spec_ok]
        have hs1v : site.val ≤ 1 := by scalar_tac
        have h9 : (9#u8 : Std.U8).val = 9 := by decide
        exact ⟨fun _ => h9, fun h => by omega, fun ⟨_, hne⟩ => absurd hl9v hne,
          fun _ => by omega, fun ⟨_, hl0⟩ => by omega⟩
      · rw [ite_eq_right hs1, hmr, WP.spec_ok]
        have hsgt : 1 < site.val := by scalar_tac
        exact ⟨fun ⟨_, hle⟩ => by omega, fun _ => hms (by omega), fun ⟨h1, _⟩ => by omega,
          fun ⟨h0, _⟩ => by omega, fun ⟨h0, _⟩ => by omega⟩
    · rw [ite_eq_right hl9, hmr, WP.spec_ok]
      have hlne9 : leaf.val ≠ 9 := fun h => hl9 (UScalar.eq_of_val_eq (by rw [h]; decide))
      refine ⟨fun ⟨h9, _⟩ => absurd h9 hlne9, fun h => hms (by omega), fun ⟨h1, _⟩ => by rw [hms (by omega), h1],
        fun ⟨h0, hlnz⟩ => hml h0 hlnz, fun ⟨h0, hl0⟩ => ?_⟩
      by_cases hg0 : global.val = 0
      · rw [ite_eq_left hg0]; exact hmd h0 hl0 hg0
      · rw [ite_eq_right hg0]; exact hmg h0 hl0 hg0)

/-- Exact bidirectional specification of `method_rules::readout_ok`. -/
theorem s5_readout_ok_iff (measured has_exponent_choice restored uses_other_exponents feedback_ready : Bool) :
    ∃ okb, readout_ok measured has_exponent_choice restored uses_other_exponents feedback_ready = ok okb ∧
      (okb = true ↔
        restored = true ∧
        (measured = true → has_exponent_choice = false ∧ uses_other_exponents = false ∧ feedback_ready = true)) :=
  wp_to_exists (by
    unfold readout_ok
    cases measured <;> cases has_exponent_choice <;> cases restored <;>
      cases uses_other_exponents <;> cases feedback_ready <;> simp [WP.spec_ok])

/-- Exact specification of `method_rules::exponent_owner`. -/
theorem s5_exponent_owner_spec (measured : Bool) (site leaf global : Std.U8) :
    ∃ o, exponent_owner measured site leaf global = ok o ∧
      (o.isNone ↔ measured = true) ∧
      (measured = false → ∃ v, o = some v ∧ v.val ≠ 0 ∧
        (site.val ≠ 0 → v.val = site.val) ∧
        (site.val = 0 → 5 ≤ leaf.val → v.val = leaf.val) ∧
        (site.val = 0 → leaf.val < 5 → v.val = if global.val = 0 then 1 else global.val)) :=
  wp_to_exists (by
    unfold exponent_owner
    have hshell_wp : (if leaf >= 5#u8 then ok leaf else ok 0#u8) ⦃ sh =>
        (5 ≤ leaf.val → sh.val = leaf.val) ∧ (leaf.val < 5 → sh.val = 0) ⦄ := by
      by_cases h5 : leaf ≥ 5#u8
      · rw [ite_eq_left h5, WP.spec_ok]
        have h5v : 5 ≤ leaf.val := by scalar_tac
        exact ⟨fun _ => rfl, fun h => by omega⟩
      · rw [ite_eq_right h5, WP.spec_ok]
        have hlt5 : leaf.val < 5 := by scalar_tac
        have h0 : (0#u8 : Std.U8).val = 0 := by decide
        exact ⟨fun h => by omega, fun _ => h0⟩
    apply WP.spec_bind hshell_wp; intro sh ⟨hsh_ge, hsh_lt⟩
    cases measured with
    | true =>
      simp only [ite_true, WP.spec_ok]; simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨mr, hmr, hnz, hms, hml, hmg, hmd⟩ := s5_resolve_spec site sh global
      rw [hmr, bind_ok, WP.spec_ok]
      refine ⟨by simp, fun _ => ⟨mr, rfl, hnz, hms, ?_, ?_⟩⟩
      · intro hs0 hl5
        have hshv := hsh_ge hl5
        rw [hml hs0 (by omega), hshv]
      · intro hs0 hlt5
        have hsh0 := hsh_lt hlt5
        by_cases hg0 : global.val = 0
        · rw [ite_eq_left hg0]; exact hmd hs0 hsh0 hg0
        · rw [ite_eq_right hg0]; exact hmg hs0 hsh0 hg0)

-- ============================================================================
-- 2. `live_width`, `live_width_multi`, `active`, `family_ok`, `kick_ok`, `power_index`
-- ============================================================================

/-- Exact bidirectional specification of `method_rules::live_width`. -/
theorem s5_live_width_spec (body rounds body_extra iqft_extra : Std.U64) (measured : Bool) :
    let exp : ℕ := if measured then 1 else rounds.val
    let pk : ℕ := if measured = true ∨ iqft_extra.val ≤ body_extra.val then body_extra.val else iqft_extra.val
    ∃ o, live_width body rounds body_extra iqft_extra measured = ok o ∧
      (o.isSome ↔ 1 < rounds.val ∧ body.val + exp + pk ≤ U64.max) ∧
      (∀ r, o = some r → r.1.val = body.val + exp ∧ r.2.val = pk) :=
  wp_to_exists (by
    unfold live_width
    have humax := u64_max_val
    by_cases hr2 : rounds < 2#u64
    · rw [ite_eq_left hr2, WP.spec_ok]
      have : rounds.val < 2 := by scalar_tac
      exact ⟨⟨by simp, fun ⟨h, _⟩ => by omega⟩, by simp⟩
    · rw [ite_eq_right hr2]
      have hr_gt1 : 1 < rounds.val := by scalar_tac
      have hexp_wp : (if measured = true then ok 1#u64 else ok rounds) ⦃ e =>
          e.val = if measured then 1 else rounds.val ⦄ := by
        cases measured <;> simp [WP.spec_ok]
      apply WP.spec_bind hexp_wp; intro exp hexp
      have hsub1_ok : exp.val ≤ core.num.U64.MAX.val := by scalar_tac
      apply WP.spec_bind (U64.sub_spec hsub1_ok); intro lim1 hlim1
      by_cases hov1 : body > lim1
      · rw [ite_eq_left hov1, WP.spec_ok]
        have : lim1.val < body.val := by scalar_tac
        exact ⟨⟨by simp, fun ⟨_, hle⟩ => by omega⟩, by simp⟩
      · rw [ite_eq_right hov1]
        have hadd1_ok : body.val + exp.val ≤ U64.max := by
          have : body.val ≤ lim1.val := by scalar_tac
          omega
        apply WP.spec_bind (U64.add_spec hadd1_ok); intro regs hregs
        have hpk_wp :
            (if measured = true then ok body_extra
             else if body_extra >= iqft_extra then ok body_extra else ok iqft_extra) ⦃ pk =>
              pk.val = if measured = true ∨ iqft_extra.val ≤ body_extra.val then body_extra.val else iqft_extra.val ⦄ := by
          cases measured with
          | true => simp [WP.spec_ok]
          | false =>
            simp only [Bool.false_eq_true, ite_false, false_or]
            by_cases hge : body_extra ≥ iqft_extra
            · rw [ite_eq_left hge, WP.spec_ok]
              have hgev : iqft_extra.val ≤ body_extra.val := by scalar_tac
              rw [ite_eq_left hgev]
            · rw [ite_eq_right hge, WP.spec_ok]
              have hltv : ¬ (iqft_extra.val ≤ body_extra.val) := by scalar_tac
              rw [ite_eq_right hltv]
        apply WP.spec_bind hpk_wp; intro pk hpk
        have hsub2_ok : regs.val ≤ core.num.U64.MAX.val := by scalar_tac
        apply WP.spec_bind (U64.sub_spec hsub2_ok); intro lim2 hlim2
        by_cases hov2 : pk > lim2
        · rw [ite_eq_left hov2, WP.spec_ok]
          have : lim2.val < pk.val := by scalar_tac
          exact ⟨⟨by simp, fun ⟨_, hle⟩ => by omega⟩, by simp⟩
        · rw [ite_eq_right hov2, WP.spec_ok]
          have hle2 : pk.val ≤ lim2.val := by scalar_tac
          refine ⟨⟨fun _ => ⟨hr_gt1, by omega⟩, fun _ => rfl⟩, fun r hr => ?_⟩
          cases hr
          dsimp only
          exact ⟨by omega, hpk⟩)

/-- Exact bidirectional specification of `method_rules::live_width_multi` (Phase U1). -/
theorem s5_live_width_multi_spec
    (body total_rounds num_regs control_wires body_extra max_iqft_extra : Std.U64)
    (measured : Bool) :
    let pk : ℕ := if measured = true ∨ max_iqft_extra.val ≤ body_extra.val then body_extra.val else max_iqft_extra.val
    ∃ o, live_width_multi body total_rounds num_regs control_wires body_extra max_iqft_extra measured = ok o ∧
      (o.isSome ↔
        0 < num_regs.val ∧ num_regs.val ≤ total_rounds.val ∧
        (measured = false → control_wires.val = total_rounds.val) ∧
        (measured = true → 0 < control_wires.val ∧ control_wires.val ≤ num_regs.val) ∧
        body.val + control_wires.val + pk ≤ U64.max) ∧
      (∀ r, o = some r → r.1.val = body.val + control_wires.val ∧ r.2.val = pk) :=
  wp_to_exists (by
    unfold live_width_multi
    have humax := u64_max_val
    by_cases hnr0 : num_regs = 0#u64
    · rw [ite_eq_left hnr0, WP.spec_ok]
      have : num_regs.val = 0 := by rw [hnr0]; decide
      exact ⟨⟨by simp, fun ⟨h, _⟩ => by omega⟩, by simp⟩
    · rw [ite_eq_right hnr0]
      have hnr_pos : 0 < num_regs.val := by
        have hne : num_regs.val ≠ 0 := fun h => hnr0 (UScalar.eq_of_val_eq (by rw [h]; decide))
        omega
      by_cases htr : total_rounds < num_regs
      · rw [ite_eq_left htr, WP.spec_ok]
        have : total_rounds.val < num_regs.val := by scalar_tac
        exact ⟨⟨by simp, fun ⟨_, h, _⟩ => by omega⟩, by simp⟩
      · rw [ite_eq_right htr]
        have htr_ge : num_regs.val ≤ total_rounds.val := by scalar_tac
        by_cases hcw0 : control_wires = 0#u64
        · rw [ite_eq_left hcw0, WP.spec_ok]
          have hcwv : control_wires.val = 0 := by rw [hcw0]; decide
          cases measured with
          | true => exact ⟨⟨by simp, fun ⟨_, _, _, hm, _⟩ => by have := (hm rfl).1; omega⟩, by simp⟩
          | false => exact ⟨⟨by simp, fun ⟨_, _, hc, _, _⟩ => by have := hc rfl; omega⟩, by simp⟩
        · rw [ite_eq_right hcw0]
          have hcw_pos : 0 < control_wires.val := by
            have hne : control_wires.val ≠ 0 := fun h => hcw0 (UScalar.eq_of_val_eq (by rw [h]; decide))
            omega
          cases measured with
          | true =>
            simp only [ite_true]
            by_cases hcw_gt : control_wires > num_regs
            · rw [ite_eq_left hcw_gt, WP.spec_ok]
              have : num_regs.val < control_wires.val := by scalar_tac
              exact ⟨⟨by simp, fun ⟨_, _, _, hm, _⟩ => by have := (hm trivial).2; omega⟩, by simp⟩
            · rw [ite_eq_right hcw_gt]
              have hcw_le : control_wires.val ≤ num_regs.val := by scalar_tac
              apply WP.spec_bind (U64.sub_spec (show control_wires.val ≤ core.num.U64.MAX.val by scalar_tac))
              intro lim1 hlim1
              by_cases hov1 : body > lim1
              · rw [ite_eq_left hov1, WP.spec_ok]
                have : lim1.val < body.val := by scalar_tac
                exact ⟨⟨by simp, fun ⟨_, _, _, _, hle⟩ => by omega⟩, by simp⟩
              · rw [ite_eq_right hov1]
                have hadd_ok : body.val + control_wires.val ≤ U64.max := by
                  have : body.val ≤ lim1.val := by scalar_tac
                  omega
                apply WP.spec_bind (U64.add_spec hadd_ok); intro regs hregs
                simp only [bind_ok]
                apply WP.spec_bind (U64.sub_spec (show regs.val ≤ core.num.U64.MAX.val by scalar_tac))
                intro lim2 hlim2
                by_cases hov2 : body_extra > lim2
                · rw [ite_eq_left hov2, WP.spec_ok]
                  have : lim2.val < body_extra.val := by scalar_tac
                  exact ⟨⟨by simp, fun ⟨_, _, _, _, hle⟩ => by simp only [true_or, ite_true] at hle; omega⟩, by simp⟩
                · rw [ite_eq_right hov2, WP.spec_ok]
                  have hle2 : body_extra.val ≤ lim2.val := by scalar_tac
                  refine ⟨⟨fun _ => ⟨hnr_pos, htr_ge, (fun hf => by cases hf), fun _ => ⟨hcw_pos, hcw_le⟩,
                    (by simp only [true_or, ite_true]; omega)⟩, fun _ => rfl⟩, fun r hr => ?_⟩
                  cases hr
                  dsimp only
                  exact ⟨hregs, by simp⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            by_cases hne : control_wires != total_rounds
            · rw [ite_eq_left hne, WP.spec_ok]
              have hnev : control_wires.val ≠ total_rounds.val := by scalar_tac
              exact ⟨⟨by simp, fun ⟨_, _, hc, _, _⟩ => absurd (hc trivial) hnev⟩, by simp⟩
            · rw [ite_eq_right hne]
              have hcw_eq : control_wires.val = total_rounds.val := by scalar_tac
              apply WP.spec_bind (U64.sub_spec (show control_wires.val ≤ core.num.U64.MAX.val by scalar_tac))
              intro lim1 hlim1
              by_cases hov1 : body > lim1
              · rw [ite_eq_left hov1, WP.spec_ok]
                have : lim1.val < body.val := by scalar_tac
                exact ⟨⟨by simp, fun ⟨_, _, _, _, hle⟩ => by omega⟩, by simp⟩
              · rw [ite_eq_right hov1]
                have hadd_ok : body.val + control_wires.val ≤ U64.max := by
                  have : body.val ≤ lim1.val := by scalar_tac
                  omega
                apply WP.spec_bind (U64.add_spec hadd_ok); intro regs hregs
                have hpk_wp : (if body_extra >= max_iqft_extra then ok body_extra else ok max_iqft_extra) ⦃ pk =>
                    pk.val = if False ∨ max_iqft_extra.val ≤ body_extra.val then body_extra.val else max_iqft_extra.val ⦄ := by
                  by_cases hge : body_extra ≥ max_iqft_extra
                  · rw [ite_eq_left hge, WP.spec_ok]
                    have hgev : max_iqft_extra.val ≤ body_extra.val := by scalar_tac
                    simp [hgev]
                  · rw [ite_eq_right hge, WP.spec_ok]
                    have hltv : ¬ (max_iqft_extra.val ≤ body_extra.val) := by scalar_tac
                    simp [hltv]
                apply WP.spec_bind hpk_wp; intro pk hpk
                apply WP.spec_bind (U64.sub_spec (show regs.val ≤ core.num.U64.MAX.val by scalar_tac))
                intro lim2 hlim2
                by_cases hov2 : pk > lim2
                · rw [ite_eq_left hov2, WP.spec_ok]
                  have : lim2.val < pk.val := by scalar_tac
                  exact ⟨⟨by simp, fun ⟨_, _, _, _, hle⟩ => by omega⟩, by simp⟩
                · rw [ite_eq_right hov2, WP.spec_ok]
                  have hle2 : pk.val ≤ lim2.val := by scalar_tac
                  refine ⟨⟨fun _ => ⟨hnr_pos, htr_ge, fun _ => hcw_eq, (fun ht => by cases ht), by omega⟩,
                    fun _ => rfl⟩, fun r hr => ?_⟩
                  cases hr
                  dsimp only
                  exact ⟨hregs, hpk⟩)

/-- Exact bidirectional specification of `method_rules::active`. -/
theorem s5_active_iff (role : Std.U8) (measured hybrid : Bool) :
    ∃ yes, active role measured hybrid = ok yes ∧
      (yes = true ↔
        role.val < 2 ∨
        (role.val = 2 ∧ hybrid = false) ∨
        (role.val = 3 ∧ hybrid = true) ∨
        (role.val = 4 ∧ measured = false)) :=
  wp_to_exists (by
    unfold active
    split
    · rw [WP.spec_ok]; cases hybrid <;> cases measured <;> decide
    · rw [WP.spec_ok]; cases hybrid <;> cases measured <;> decide
    · rw [WP.spec_ok]; cases hybrid <;> cases measured <;> decide
    · rw [WP.spec_ok]; cases hybrid <;> cases measured <;> decide
    · rw [WP.spec_ok]; cases hybrid <;> cases measured <;> decide
    · rename_i h0 h1 h2 h3 h4
      rw [WP.spec_ok]
      have hn0 : role.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; decide))
      have hn1 : role.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; decide))
      have hn2 : role.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq (by rw [h]; decide))
      have hn3 : role.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq (by rw [h]; decide))
      have hn4 : role.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq (by rw [h]; decide))
      simp; omega)

/-- Exact bidirectional specification of `method_rules::family_ok`. -/
theorem s5_family_ok_iff (role : Std.U8) (measured hybrid catalytic : Bool) (method : Std.U8) :
    ∃ valid, family_ok role measured hybrid catalytic method = ok valid ∧
      (valid = true ↔
        (role.val < 2 ∨ (role.val = 2 ∧ hybrid = false) ∨
          (role.val = 3 ∧ hybrid = true) ∨ (role.val = 4 ∧ measured = false)) ∧
        ¬ (catalytic = true ∧ 1 < method.val) ∧ method.val ≤ 4) :=
  wp_to_exists (by
    unfold family_ok
    obtain ⟨b, hb, hb_iff⟩ := s5_active_iff role measured hybrid
    rw [hb, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨by simp, fun ⟨ha, _, _⟩ => absurd (hb_iff.mpr ha) (by simp)⟩
    | true =>
      simp only [ite_true]
      have ha := hb_iff.mp rfl
      cases catalytic with
      | true =>
        simp only [ite_true]
        by_cases hm1 : method ≤ 1#u8
        · rw [ite_eq_left hm1, WP.spec_ok]
          have h1 : method.val ≤ 1 := by scalar_tac
          have h4 : decide (method ≤ 4#u8) = true := decide_eq_true (by scalar_tac)
          simp only [h4, ha, true_and]
          exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => trivial⟩
        · rw [ite_eq_right hm1, WP.spec_ok]
          have hgt1 : 1 < method.val := by scalar_tac
          simp [hgt1]
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        constructor
        · intro hle
          have h4 : method.val ≤ 4 := by scalar_tac
          exact ⟨ha, fun ⟨hf, _⟩ => hf, h4⟩
        · intro ⟨_, _, h4⟩; scalar_tac)

/-- Exact bidirectional specification of `method_rules::kick_ok`. -/
theorem s5_kick_ok_iff (step : Std.U8) (bits : Std.U32) :
    ∃ valid, kick_ok step bits = ok valid ∧
      (valid = true ↔ (step.val = 1 ∨ step.val = 2 ∨ step.val = 4 ∨ step.val = 5) ∧
        4 ≤ bits.val ∧ bits.val ≤ 32) :=
  wp_to_exists (by
    unfold kick_ok
    have hbits_wp : (if bits >= 4#u32 then ok (decide (bits ≤ 32#u32)) else ok false) ⦃ v =>
        v = true ↔ 4 ≤ bits.val ∧ bits.val ≤ 32 ⦄ := by
      by_cases h4 : bits ≥ 4#u32
      · rw [ite_eq_left h4, WP.spec_ok]
        have h4v : 4 ≤ bits.val := by scalar_tac
        constructor
        · intro h32
          have h32v : bits.val ≤ 32 := by scalar_tac
          exact ⟨h4v, h32v⟩
        · intro ⟨_, h32v⟩; scalar_tac
      · rw [ite_eq_right h4, WP.spec_ok]
        have hlt4 : bits.val < 4 := by scalar_tac
        exact ⟨by simp, fun ⟨h4v, _⟩ => by omega⟩
    by_cases hs1 : step = 1#u8
    · rw [ite_eq_left hs1]
      have hs1v : step.val = 1 := by rw [hs1]; decide
      refine WP.spec_mono hbits_wp fun v hv => ?_
      rw [hv]; simp [hs1v]
    · rw [ite_eq_right hs1]
      have hne1 : step.val ≠ 1 := fun h => hs1 (UScalar.eq_of_val_eq (by rw [h]; decide))
      by_cases hs2 : step = 2#u8
      · rw [ite_eq_left hs2]
        have hs2v : step.val = 2 := by rw [hs2]; decide
        refine WP.spec_mono hbits_wp fun v hv => ?_
        rw [hv]; simp [hs2v]
      · rw [ite_eq_right hs2]
        have hne2 : step.val ≠ 2 := fun h => hs2 (UScalar.eq_of_val_eq (by rw [h]; decide))
        by_cases hs4 : step = 4#u8
        · rw [ite_eq_left hs4]
          have hs4v : step.val = 4 := by rw [hs4]; decide
          refine WP.spec_mono hbits_wp fun v hv => ?_
          rw [hv]; simp [hs4v]
        · rw [ite_eq_right hs4]
          have hne4 : step.val ≠ 4 := fun h => hs4 (UScalar.eq_of_val_eq (by rw [h]; decide))
          by_cases hs5 : step = 5#u8
          · rw [ite_eq_left hs5]
            have hs5v : step.val = 5 := by rw [hs5]; decide
            refine WP.spec_mono hbits_wp fun v hv => ?_
            rw [hv]; simp [hs5v]
          · rw [ite_eq_right hs5, WP.spec_ok]
            have hne5 : step.val ≠ 5 := fun h => hs5 (UScalar.eq_of_val_eq (by rw [h]; decide))
            simp [hne1, hne2, hne4, hne5])

/-- Exact bidirectional specification of `method_rules::power_index`. -/
theorem s5_power_index_spec (rounds position : Std.U32) (descending measured : Bool) :
    ∃ r, power_index rounds position descending measured = ok r ∧
      (r.isSome ↔ position.val < rounds.val ∧ (measured = false ∨ descending = true)) ∧
      (∀ v, r = some v → v.val < rounds.val ∧
        (descending = true → v.val + position.val + 1 = rounds.val) ∧
        (descending = false → v.val = position.val)) :=
  wp_to_exists (by
    unfold power_index
    by_cases hge : position ≥ rounds
    · rw [ite_eq_left hge, WP.spec_ok]
      have : rounds.val ≤ position.val := by scalar_tac
      exact ⟨⟨by simp, fun ⟨hlt, _⟩ => by omega⟩, by simp⟩
    · rw [ite_eq_right hge]
      have hlt : position.val < rounds.val := by scalar_tac
      have h1 : (1#u32 : Std.U32).val = 1 := by decide
      cases measured <;> cases descending <;> simp only [ite_true, Bool.false_eq_true, ite_false]
      · -- false, false
        rw [WP.spec_ok]
        exact ⟨⟨fun _ => ⟨hlt, Or.inl trivial⟩, fun _ => rfl⟩,
          fun v hv => by cases hv; exact ⟨hlt, (fun h => by cases h), fun _ => rfl⟩⟩
      · -- false, true
        apply WP.spec_bind (U32.sub_spec (show (1#u32 : Std.U32).val ≤ rounds.val by omega)); intro r1 hr1
        apply WP.spec_bind (U32.sub_spec (show position.val ≤ r1.val by omega)); intro v hv
        rw [WP.spec_ok]
        exact ⟨⟨fun _ => ⟨hlt, Or.inl trivial⟩, fun _ => rfl⟩,
          fun w hw => by cases hw; exact ⟨by omega, fun _ => by omega, (fun h => by cases h)⟩⟩
      · -- true, false
        rw [WP.spec_ok]
        exact ⟨⟨by simp, fun ⟨_, hor⟩ => by rcases hor with h | h <;> cases h⟩, by simp⟩
      · -- true, true
        apply WP.spec_bind (U32.sub_spec (show (1#u32 : Std.U32).val ≤ rounds.val by omega)); intro r1 hr1
        apply WP.spec_bind (U32.sub_spec (show position.val ≤ r1.val by omega)); intro v hv
        rw [WP.spec_ok]
        exact ⟨⟨fun _ => ⟨hlt, Or.inr trivial⟩, fun _ => rfl⟩,
          fun w hw => by cases hw; exact ⟨by omega, fun _ => by omega, (fun h => by cases h)⟩⟩)

-- ============================================================================
-- 3. `controlled_extra`, `proper_divisor`, `factor_event`, `add_mass`, `tap_budget`,
--    `grid_factor`, `kick_charge`, `merge_gradient`, `hybrid_ok`
-- ============================================================================

/-- Exact specification of `method_rules::controlled_extra` (totalized with zero erased `requires`). -/
theorem s5_controlled_extra_spec (width right gradient : Std.U32) :
    ∃ extra, controlled_extra width right gradient = ok extra ∧
      ((width.val = 0 ∨ right.val = 0 ∨ width.val < right.val ∨ gradient.val = 0 ∨ 32 < gradient.val) →
        extra.val = 0) ∧
      ((0 < width.val ∧ 0 < right.val ∧ right.val ≤ width.val ∧ 1 ≤ gradient.val ∧ gradient.val ≤ 32) →
        extra.val = width.val + max (2 * right.val + 1) (width.val + gradient.val - 1)) :=
  wp_to_exists (by
    unfold controlled_extra
    by_cases hw0 : width = 0#u32
    · rw [ite_eq_left hw0, WP.spec_ok]; have : width.val = 0 := by rw [hw0]; decide
      exact ⟨fun _ => by decide, fun ⟨h, _⟩ => by omega⟩
    · rw [ite_eq_right hw0]; have hwpos : 0 < width.val := by
        have : width.val ≠ 0 := fun h => hw0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
      by_cases hr0 : right = 0#u32
      · rw [ite_eq_left hr0, WP.spec_ok]; have : right.val = 0 := by rw [hr0]; decide
        exact ⟨fun _ => by decide, fun ⟨_, h, _⟩ => by omega⟩
      · rw [ite_eq_right hr0]; have hrpos : 0 < right.val := by
          have : right.val ≠ 0 := fun h => hr0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
        by_cases hrgt : right > width
        · rw [ite_eq_left hrgt, WP.spec_ok]; have : width.val < right.val := by scalar_tac
          exact ⟨fun _ => by decide, fun ⟨_, _, h, _⟩ => by omega⟩
        · rw [ite_eq_right hrgt]; have hrle : right.val ≤ width.val := by scalar_tac
          by_cases hg0 : gradient = 0#u32
          · rw [ite_eq_left hg0, WP.spec_ok]; have : gradient.val = 0 := by rw [hg0]; decide
            exact ⟨fun _ => by decide, fun ⟨_, _, _, h, _⟩ => by omega⟩
          · rw [ite_eq_right hg0]; have hgpos : 0 < gradient.val := by
              have : gradient.val ≠ 0 := fun h => hg0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
            by_cases hggt : gradient > 32#u32
            · rw [ite_eq_left hggt, WP.spec_ok]; have : 32 < gradient.val := by scalar_tac
              exact ⟨fun _ => by decide, fun ⟨_, _, _, _, h⟩ => by omega⟩
            · rw [ite_eq_right hggt]
              have hgle : gradient.val ≤ 32 := by scalar_tac
              have hwmax : width.val ≤ 2 ^ 32 - 1 := by scalar_tac
              have hrmax : right.val ≤ 2 ^ 32 - 1 := by scalar_tac
              have hu64max : U64.max = 2 ^ 64 - 1 := by scalar_tac
              simp only [lift, bind_ok]
              have hnc : (UScalar.cast .U64 width).val = width.val := by scalar_tac
              have hrc : (UScalar.cast .U64 right).val = right.val := by scalar_tac
              have hgc : (UScalar.cast .U64 gradient).val = gradient.val := by scalar_tac
              have h2 : (2#u64 : Std.U64).val = 2 := by decide
              have h1 : (1#u64 : Std.U64).val = 1 := by decide
              apply WP.spec_bind (U64.mul_spec (by rw [h2, hrc]; omega)); intro r2 hr2
              apply WP.spec_bind (U64.add_spec (by rw [hr2, h2, hrc, h1]; omega)); intro shell hshell
              apply WP.spec_bind (U64.add_spec (by rw [hnc, hgc]; omega)); intro ng hng
              apply WP.spec_bind (U64.sub_spec (by rw [hng, hnc, hgc, h1]; omega)); intro sh hsh
              have hmax_wp : (if shell >= sh then ok shell else ok sh) ⦃ m =>
                  m.val = max (2 * right.val + 1) (width.val + gradient.val - 1) ⦄ := by
                have hsval : shell.val = 2 * right.val + 1 := by rw [hshell, hr2, h2, hrc, h1]
                have hshval : sh.val = width.val + gradient.val - 1 := by omega
                by_cases hge : shell ≥ sh
                · rw [ite_eq_left hge, WP.spec_ok]
                  have : sh.val ≤ shell.val := by scalar_tac
                  omega
                · rw [ite_eq_right hge, WP.spec_ok]
                  have : shell.val < sh.val := by scalar_tac
                  omega
              apply WP.spec_bind hmax_wp; intro m hm
              refine WP.spec_mono (U64.add_spec (by rw [hnc, hm]; omega)) fun extra hextra => ?_
              exact ⟨fun hbad => by rcases hbad with h | h | h | h | h <;> omega,
                fun _ => by rw [hextra, hnc, hm]⟩)

/-- Exact bidirectional specification of `method_rules::proper_divisor`. -/
theorem s5_proper_divisor_iff (n d : Std.U64) :
    ∃ okb, proper_divisor n d = ok okb ∧ (okb = true ↔ 1 < d.val ∧ d.val < n.val ∧ d.val ∣ n.val) :=
  wp_to_exists (by
    unfold proper_divisor
    by_cases hd1 : d > 1#u64
    · rw [ite_eq_left hd1]
      have hd_gt1 : 1 < d.val := by scalar_tac
      by_cases hdn : d < n
      · rw [ite_eq_left hdn]
        have hd_lt_n : d.val < n.val := by scalar_tac
        apply WP.spec_bind (U64.rem_spec n (show d.val ≠ 0 by omega)); intro rem hrem
        rw [WP.spec_ok]
        have h0 : (0#u64 : Std.U64).val = 0 := by decide
        constructor
        · intro hz
          have hrv : rem.val = 0 := by rw [of_decide_eq_true hz, h0]
          have hmod : n.val % d.val = 0 := by omega
          exact ⟨hd_gt1, hd_lt_n, Nat.dvd_of_mod_eq_zero hmod⟩
        · intro ⟨_, _, hdvd⟩
          have hmod : n.val % d.val = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact decide_eq_true (UScalar.eq_of_val_eq (by omega))
      · rw [ite_eq_right hdn, WP.spec_ok]
        have : n.val ≤ d.val := by scalar_tac
        exact ⟨by simp, fun ⟨_, hlt, _⟩ => by omega⟩
    · rw [ite_eq_right hd1, WP.spec_ok]
      have : d.val ≤ 1 := by scalar_tac
      exact ⟨by simp, fun ⟨hgt, _, _⟩ => by omega⟩)

/-- Exact bidirectional specification of `method_rules::factor_event`. -/
theorem s5_factor_event_iff (strict minimal : Bool) (n d : Std.U64) :
    ∃ okb, factor_event strict minimal n d = ok okb ∧
      (okb = true ↔ (strict = true → minimal = true) ∧ 1 < d.val ∧ d.val < n.val ∧ d.val ∣ n.val) :=
  wp_to_exists (by
    unfold factor_event
    obtain ⟨okp, hokp, hokp_iff⟩ := s5_proper_divisor_iff n d
    cases strict with
    | false =>
      simp only [Bool.false_eq_true, ite_false, hokp, WP.spec_ok]
      rw [hokp_iff]; simp
    | true =>
      simp only [ite_true]
      cases minimal with
      | true =>
        simp only [ite_true, hokp, WP.spec_ok]
        rw [hokp_iff]; simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        simp)

/-- Exact bidirectional specification of `method_rules::add_mass`. -/
theorem s5_add_mass_spec (sum next total : Std.U128) :
    ∃ r, add_mass sum next total = ok r ∧
      (r.isSome ↔ sum.val + next.val ≤ total.val) ∧
      (∀ v, r = some v → v.val = sum.val + next.val) :=
  wp_to_exists (by
    unfold add_mass
    by_cases hgt : sum > total
    · rw [ite_eq_left hgt, WP.spec_ok]
      have : total.val < sum.val := by scalar_tac
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right hgt]
      have hle : sum.val ≤ total.val := by scalar_tac
      apply WP.spec_bind (U128.sub_spec hle); intro rem hrem
      by_cases hgt2 : next > rem
      · rw [ite_eq_left hgt2, WP.spec_ok]
        have : rem.val < next.val := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right hgt2]
        have hle2 : next.val ≤ rem.val := by scalar_tac
        have htot_max : total.val ≤ U128.max := by scalar_tac
        apply WP.spec_bind (U128.add_spec (by omega)); intro v hv
        rw [WP.spec_ok]
        exact ⟨⟨fun _ => by omega, fun _ => rfl⟩, fun w hw => by cases hw; exact hv⟩)

/-- Exact bidirectional specification & rational budget conservation of `method_rules::tap_budget`. -/
theorem s5_tap_budget_spec (rotations taps : Std.U64) :
    ∃ plan, tap_budget rotations taps = ok plan ∧
      (plan.isSome ↔ 0 < rotations.val ∧ rotations.val ≤ U64.max / 400 ∧ 3 * taps.val ≤ rotations.val) ∧
      (∀ rem rnd prep den, plan = some (rem, rnd, prep, den) →
        rem.val + 3 * taps.val = rotations.val ∧
        rnd.val = 3 * taps.val ∧ prep.val = rnd.val ∧
        den.val = 400 * rotations.val ∧
        (2 * rem.val + rnd.val + prep.val) * 200 = den.val) :=
  wp_to_exists (by
    unfold tap_budget
    have humax := u64_max_val
    by_cases hr0 : rotations = 0#u64
    · rw [ite_eq_left hr0, WP.spec_ok]
      have : rotations.val = 0 := by rw [hr0]; decide
      exact ⟨⟨by simp, fun ⟨h, _⟩ => by omega⟩, by simp⟩
    · rw [ite_eq_right hr0]
      have hrpos : 0 < rotations.val := by
        have : rotations.val ≠ 0 := fun h => hr0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
      have h400 : (400#u64 : Std.U64).val = 400 := by decide
      apply WP.spec_bind (U64.div_spec core.num.U64.MAX (show (400#u64 : Std.U64).val ≠ 0 by decide))
      intro lim hlim
      have hlim_eq : lim.val = U64.max / 400 := by rw [hlim, humax, h400]
      by_cases hgt : rotations > lim
      · rw [ite_eq_left hgt, WP.spec_ok]
        have : lim.val < rotations.val := by scalar_tac
        exact ⟨⟨by simp, fun ⟨_, hle, _⟩ => by omega⟩, by simp⟩
      · rw [ite_eq_right hgt]
        have hr_le : rotations.val ≤ U64.max / 400 := by
          have : rotations.val ≤ lim.val := by scalar_tac
          omega
        have h3 : (3#u64 : Std.U64).val = 3 := by decide
        apply WP.spec_bind (U64.div_spec rotations (show (3#u64 : Std.U64).val ≠ 0 by decide))
        intro tlim htlim
        have htlim_eq : tlim.val = rotations.val / 3 := by rw [htlim, h3]
        by_cases htgt : taps > tlim
        · rw [ite_eq_left htgt, WP.spec_ok]
          have : tlim.val < taps.val := by scalar_tac
          exact ⟨⟨by simp, fun ⟨_, _, h3t⟩ => by omega⟩, by simp⟩
        · rw [ite_eq_right htgt]
          have h3t_le : 3 * taps.val ≤ rotations.val := by
            have : taps.val ≤ tlim.val := by scalar_tac
            omega
          have hrot_le : rotations.val ≤ U64.max := by scalar_tac
          apply WP.spec_bind (U64.mul_spec (show (3#u64 : Std.U64).val * taps.val ≤ U64.max by rw [h3]; omega))
          intro removed hremoved
          have hrem_eq : removed.val = 3 * taps.val := by rw [hremoved, h3]
          apply WP.spec_bind (U64.sub_spec (show removed.val ≤ rotations.val by omega)); intro rem hrem
          apply WP.spec_bind (U64.mul_spec (show (400#u64 : Std.U64).val * rotations.val ≤ U64.max by rw [h400]; omega))
          intro den hden
          rw [WP.spec_ok]
          refine ⟨⟨fun _ => ⟨hrpos, hr_le, h3t_le⟩, fun _ => rfl⟩, fun a b c d heq => ?_⟩
          cases heq
          have hden_eq : den.val = 400 * rotations.val := by rw [hden, h400]
          exact ⟨by omega, hrem_eq, rfl, hden_eq, by omega⟩)

/-- Exact specification of `method_rules::grid_factor`. -/
theorem s5_grid_factor_spec (rotations denominator : Std.U64) :
    ∃ out, grid_factor rotations denominator = ok out ∧
      (out.isSome ↔ 0 < rotations.val ∧ 0 < denominator.val) ∧
      (∀ a b, out = some (a, b) → a.val = 17600 * rotations.val ∧ b.val = 7 * denominator.val) :=
  wp_to_exists (by
    unfold grid_factor
    by_cases hr0 : rotations = 0#u64
    · rw [ite_eq_left hr0, WP.spec_ok]
      have : rotations.val = 0 := by rw [hr0]; decide
      exact ⟨⟨by simp, fun ⟨h, _⟩ => by omega⟩, by simp⟩
    · rw [ite_eq_right hr0]
      have hrpos : 0 < rotations.val := by
        have : rotations.val ≠ 0 := fun h => hr0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
      by_cases hd0 : denominator = 0#u64
      · rw [ite_eq_left hd0, WP.spec_ok]
        have : denominator.val = 0 := by rw [hd0]; decide
        exact ⟨⟨by simp, fun ⟨_, h⟩ => by omega⟩, by simp⟩
      · rw [ite_eq_right hd0]
        have hdpos : 0 < denominator.val := by
          have : denominator.val ≠ 0 := fun h => hd0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
        simp only [lift, bind_ok]
        have hrc : (UScalar.cast .U128 rotations).val = rotations.val := by scalar_tac
        have hdc : (UScalar.cast .U128 denominator).val = denominator.val := by scalar_tac
        have hrmax : rotations.val ≤ 2 ^ 64 - 1 := by scalar_tac
        have hdmax : denominator.val ≤ 2 ^ 64 - 1 := by scalar_tac
        have hu128max : U128.max = 2 ^ 128 - 1 := by scalar_tac
        have h17600 : (17600#u128 : Std.U128).val = 17600 := by decide
        have h7 : (7#u128 : Std.U128).val = 7 := by decide
        apply WP.spec_bind (U128.mul_spec (by rw [h17600, hrc]; omega)); intro a ha
        apply WP.spec_bind (U128.mul_spec (by rw [h7, hdc]; omega)); intro b hb
        rw [WP.spec_ok]
        refine ⟨⟨fun _ => ⟨hrpos, hdpos⟩, fun _ => rfl⟩, fun x y hxy => ?_⟩
        cases hxy
        exact ⟨by rw [ha, h17600, hrc], by rw [hb, h7, hdc]⟩)

/-- Exact specification of `method_rules::kick_charge`. -/
theorem s5_kick_charge_spec (bits : Std.U32) :
    ∃ t, kick_charge bits = ok t ∧
      (bits.val = 0 → t.val = 0) ∧ (0 < bits.val → t.val = 4 * (bits.val - 1)) :=
  wp_to_exists (by
    unfold kick_charge
    by_cases hb0 : bits = 0#u32
    · rw [ite_eq_left hb0, WP.spec_ok]
      have : bits.val = 0 := by rw [hb0]; decide
      exact ⟨fun _ => by decide, fun h => by omega⟩
    · rw [ite_eq_right hb0]
      have hbpos : 0 < bits.val := by
        have : bits.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
      have h1 : (1#u32 : Std.U32).val = 1 := by decide
      apply WP.spec_bind (U32.sub_spec (show (1#u32 : Std.U32).val ≤ bits.val by omega)); intro b1 hb1
      simp only [lift, bind_ok]
      have hbc : (UScalar.cast .U64 b1).val = b1.val := by scalar_tac
      have hb1max : b1.val ≤ 2 ^ 32 - 1 := by scalar_tac
      have hu64max : U64.max = 2 ^ 64 - 1 := by scalar_tac
      have h4 : (4#u64 : Std.U64).val = 4 := by decide
      refine WP.spec_mono (U64.mul_spec (by rw [h4, hbc]; omega)) fun t ht => ?_
      exact ⟨fun h => by omega, fun _ => by rw [ht, h4, hbc]; omega⟩)

/-- Exact specification of `method_rules::merge_gradient`. -/
theorem s5_merge_gradient_spec (current bits : Std.U32) (uses : Std.U64) :
    ∃ w, merge_gradient current bits uses = ok w ∧
      current.val ≤ w.val ∧
      (0 < uses.val → bits.val ≤ w.val) ∧
      w.val = if uses.val = 0 ∨ bits.val ≤ current.val then current.val else bits.val :=
  wp_to_exists (by
    unfold merge_gradient
    by_cases hu : uses > 0#u64
    · rw [ite_eq_left hu]
      have hupos : 0 < uses.val := by scalar_tac
      by_cases hgt : bits > current
      · rw [ite_eq_left hgt, WP.spec_ok]
        have hlt : current.val < bits.val := by scalar_tac
        exact ⟨by omega, fun _ => le_refl _, by rw [ite_eq_right (by omega)]⟩
      · rw [ite_eq_right hgt, WP.spec_ok]
        have hle : bits.val ≤ current.val := by scalar_tac
        exact ⟨le_refl _, fun _ => hle, by rw [ite_eq_left (Or.inr hle)]⟩
    · rw [ite_eq_right hu, WP.spec_ok]
      have hu0 : uses.val = 0 := by scalar_tac
      exact ⟨le_refl _, fun h => by omega, by rw [ite_eq_left (Or.inl hu0)]⟩)

/-- Exact bidirectional specification of `method_rules::hybrid_ok`. -/
theorem s5_hybrid_ok_iff (hybrid has_step3 has_cuts route_b : Bool) :
    ∃ valid, hybrid_ok hybrid has_step3 has_cuts route_b = ok valid ∧
      (valid = true ↔ hybrid = true ∨ (has_step3 = false ∧ has_cuts = false ∧ route_b = false)) :=
  wp_to_exists (by
    unfold hybrid_ok
    cases hybrid <;> cases has_step3 <;> cases has_cuts <;> cases route_b <;> simp [WP.spec_ok])

-- ============================================================================
-- 4. `same`, `parent_ok`, `ceiling`
-- ============================================================================

private theorem same_loop_wp (a b : Slice Std.U8) (i : Std.Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length)
    (hpref : ∀ j, j < i.val → ∀ (hj2 : j < a.val.length) (hj3 : j < b.val.length),
      a.val[j]'hj2 = b.val[j]'hj3) :
    same_loop a b i ⦃ eqb => eqb = true ↔ a.val = b.val ⦄ := by
  unfold same_loop
  rw [loop]
  by_cases hlt : i < Slice.len a
  · have hilt : i.val < a.val.length := by scalar_tac
    have hbody : same_loop.body a b i ⦃ cf =>
        (cf = done false ∧ a.val ≠ b.val) ∨
        (∃ i4, cf = cont i4 ∧ i4.val = i.val + 1 ∧
          ∀ j, j < i4.val → ∀ (hj2 : j < a.val.length) (hj3 : j < b.val.length),
            a.val[j]'hj2 = b.val[j]'hj3) ⦄ := by
      unfold same_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec a i hilt); intro ai hai
      have hilt_b : i.val < b.length := by have : b.length = b.val.length := rfl; omega
      apply WP.spec_bind (Slice.index_usize_spec b i hilt_b); intro bi hbi
      by_cases hne : ai != bi
      · rw [ite_eq_left hne, WP.spec_ok]
        left
        refine ⟨rfl, fun heq => ?_⟩
        have hnev : ai.val ≠ bi.val := by scalar_tac
        apply hnev
        rw [hai, hbi]
        congr 1
        simp [heq]
      · rw [ite_eq_right hne]
        have heq_ab : ai = bi := UScalar.eq_of_val_eq (by scalar_tac)
        have hi4_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have : a.val.length ≤ Usize.max := by scalar_tac
          omega
        apply WP.spec_bind (Usize.add_spec hi4_ok); intro i4 hi4
        rw [WP.spec_ok]
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hi4_val : i4.val = i.val + 1 := by omega
        right
        refine ⟨i4, rfl, hi4_val, fun j hj hj2 hj3 => ?_⟩
        by_cases hji : j < i.val
        · exact hpref j hji hj2 hj3
        · have hjeq : j = i.val := by omega
          subst hjeq
          rw [← hai, ← hbi, heq_ab]
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hne⟩ | ⟨i4, rfl, hi4_val, hpref1⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun heq => absurd heq hne⟩
    · have hdec : a.val.length - i4.val < a.val.length - i.val := by omega
      have ih := same_loop_wp a b i4 hlen (by omega) hpref1
      unfold same_loop at ih
      exact ih
  · have hieq : i.val = a.val.length := by scalar_tac
    have hdone : same_loop.body a b i = ok (done true) := by
      unfold same_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    exact ⟨fun _ => List.ext_getElem hlen (fun j h1 h2 => hpref j (by omega) h1 h2), fun _ => rfl⟩
termination_by a.val.length - i.val

/-- Exact bidirectional specification of `method_rules::same`. -/
theorem s5_same_iff (a b : Slice Std.U8) :
    ∃ eqb, same a b = ok eqb ∧ (eqb = true ↔ a.val = b.val) :=
  wp_to_exists (by
    unfold same
    by_cases hne : Slice.len a != Slice.len b
    · rw [ite_eq_left hne, WP.spec_ok]
      have hlene : a.val.length ≠ b.val.length := by scalar_tac
      exact ⟨by simp, fun heq => absurd (congrArg List.length heq) hlene⟩
    · rw [ite_eq_right hne]
      have hlen : a.val.length = b.val.length := by scalar_tac
      have h0 : (0#usize : Std.Usize).val = 0 := by decide
      exact same_loop_wp a b 0#usize hlen (by omega) (fun _ hj _ _ => by omega))

/-- Exact bidirectional specification of `method_rules::parent_ok`. -/
theorem s5_parent_ok_iff (published pair : Bool)
    (requested registered chosen inherited : Slice Std.U8) :
    ∃ okb, parent_ok published pair requested registered chosen inherited = ok okb ∧
      (okb = true ↔ published = true ∧ pair = true ∧
        requested.val = registered.val ∧ chosen.val = inherited.val) :=
  wp_to_exists (by
    unfold parent_ok
    obtain ⟨b1, hb1, hb1_iff⟩ := s5_same_iff requested registered
    obtain ⟨b2, hb2, hb2_iff⟩ := s5_same_iff chosen inherited
    cases published with
    | false => simp [WP.spec_ok]
    | true =>
      simp only [ite_true]
      cases pair with
      | false => simp [WP.spec_ok]
      | true =>
        simp only [ite_true, hb1, bind_ok]
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          exact ⟨by simp, fun ⟨_, _, hreq, _⟩ => absurd (hb1_iff.mpr hreq) (by simp)⟩
        | true =>
          simp only [ite_true, hb2, WP.spec_ok]
          have hreq := hb1_iff.mp rfl
          rw [hb2_iff]
          simp [hreq])

private theorem ceiling_loop_wp (digits : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ digits.val.length)
    (hpref : ∀ j, j < i.val → ∀ (hj : j < digits.val.length),
      48 ≤ (digits.val[j]'hj).val ∧ (digits.val[j]'hj).val ≤ 57) :
    ceiling_loop digits i ⦃ okb =>
      okb = true ↔ ∀ j (hj : j < digits.val.length),
        48 ≤ (digits.val[j]'hj).val ∧ (digits.val[j]'hj).val ≤ 57 ⦄ := by
  unfold ceiling_loop
  rw [loop]
  by_cases hlt : i < Slice.len digits
  · have hilt : i.val < digits.val.length := by scalar_tac
    have hbody : ceiling_loop.body digits i ⦃ cf =>
        (cf = done false ∧ ∃ j, ∃ (hj : j < digits.val.length),
          ¬ (48 ≤ (digits.val[j]'hj).val ∧ (digits.val[j]'hj).val ≤ 57)) ∨
        (∃ i3, cf = cont i3 ∧ i3.val = i.val + 1 ∧
          ∀ j, j < i3.val → ∀ (hj : j < digits.val.length),
            48 ≤ (digits.val[j]'hj).val ∧ (digits.val[j]'hj).val ≤ 57) ⦄ := by
      unfold ceiling_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec digits i hilt); intro d hd
      by_cases hlo : d < 48#u8
      · rw [ite_eq_left hlo, WP.spec_ok]
        have hlt48 : d.val < 48 := by scalar_tac
        left; refine ⟨rfl, i.val, hilt, fun ⟨hge, _⟩ => ?_⟩
        rw [← hd] at hge; omega
      · rw [ite_eq_right hlo]
        have hge48 : 48 ≤ d.val := by scalar_tac
        by_cases hhi : d > 57#u8
        · rw [ite_eq_left hhi, WP.spec_ok]
          have hgt57 : 57 < d.val := by scalar_tac
          left; refine ⟨rfl, i.val, hilt, fun ⟨_, hle⟩ => ?_⟩
          rw [← hd] at hle; omega
        · rw [ite_eq_right hhi]
          have hle57 : d.val ≤ 57 := by scalar_tac
          have hi3_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
            have h1 : (1#usize : Std.Usize).val = 1 := by decide
            have : digits.val.length ≤ Usize.max := by scalar_tac
            omega
          apply WP.spec_bind (Usize.add_spec hi3_ok); intro i3 hi3
          rw [WP.spec_ok]
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have hi3_val : i3.val = i.val + 1 := by omega
          right
          refine ⟨i3, rfl, hi3_val, fun j hj hj2 => ?_⟩
          by_cases hji : j < i.val
          · exact hpref j hji hj2
          · have hjeq : j = i.val := by omega
            subst hjeq
            rw [← hd]; exact ⟨hge48, hle57⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, j, hj, hbad⟩ | ⟨i3, rfl, hi3_val, hpref1⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => absurd (hall j hj) hbad⟩
    · have hdec : digits.val.length - i3.val < digits.val.length - i.val := by omega
      have ih := ceiling_loop_wp digits i3 (by omega) hpref1
      unfold ceiling_loop at ih
      exact ih
  · have hieq : i.val = digits.val.length := by scalar_tac
    have hdone : ceiling_loop.body digits i = ok (done true) := by
      unfold ceiling_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    exact ⟨fun _ j hj => hpref j (by omega) hj, fun _ => rfl⟩
termination_by digits.val.length - i.val

/-- Exact bidirectional specification of `method_rules::ceiling`. -/
theorem s5_ceiling_iff (digits : Slice Std.U8) (scale : Std.U32) :
    ∃ valid, ceiling digits scale = ok valid ∧
      (valid = true ↔
        1 ≤ scale.val ∧ scale.val ≤ 60 ∧
        0 < digits.val.length ∧ digits.val.length ≤ scale.val ∧
        (∀ h0 : 0 < digits.val.length, (digits.val[0]'h0).val ≠ 48) ∧
        (∀ j (hj : j < digits.val.length), 48 ≤ (digits.val[j]'hj).val ∧ (digits.val[j]'hj).val ≤ 57)) :=
  wp_to_exists (by
    unfold ceiling
    by_cases hs0 : scale = 0#u32
    · rw [ite_eq_left hs0, WP.spec_ok]
      have : scale.val = 0 := by rw [hs0]; decide
      exact ⟨by simp, fun ⟨h, _⟩ => by omega⟩
    · rw [ite_eq_right hs0]
      have hs_ge1 : 1 ≤ scale.val := by
        have : scale.val ≠ 0 := fun h => hs0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
      by_cases hs60 : scale > 60#u32
      · rw [ite_eq_left hs60, WP.spec_ok]
        have : 60 < scale.val := by scalar_tac
        exact ⟨by simp, fun ⟨_, h, _⟩ => by omega⟩
      · rw [ite_eq_right hs60]
        have hs_le60 : scale.val ≤ 60 := by scalar_tac
        by_cases hl0 : Slice.len digits = 0#usize
        · rw [ite_eq_left hl0, WP.spec_ok]
          have : digits.val.length = 0 := by scalar_tac
          exact ⟨by simp, fun ⟨_, _, h, _⟩ => by omega⟩
        · rw [ite_eq_right hl0]
          have hl_pos : 0 < digits.val.length := by
            have : digits.val.length ≠ 0 := by scalar_tac
            omega
          simp only [lift, bind_ok]
          have hsc : (UScalar.cast .Usize scale).val = scale.val := by scalar_tac
          by_cases hlgt : Slice.len digits > UScalar.cast .Usize scale
          · rw [ite_eq_left hlgt, WP.spec_ok]
            have : scale.val < digits.val.length := by
              have : (UScalar.cast .Usize scale).val < digits.val.length := by scalar_tac
              omega
            exact ⟨by simp, fun ⟨_, _, _, h, _⟩ => by omega⟩
          · rw [ite_eq_right hlgt]
            have hl_le : digits.val.length ≤ scale.val := by
              have : digits.val.length ≤ (UScalar.cast .Usize scale).val := by scalar_tac
              omega
            have h0u : (0#usize : Std.Usize).val = 0 := by decide
            have h0lt_d : (0#usize : Std.Usize).val < digits.length := by
              have : digits.length = digits.val.length := rfl
              omega
            apply WP.spec_bind (Slice.index_usize_spec digits 0#usize h0lt_d); intro d0 hd0
            by_cases hd0_48 : d0 = 48#u8
            · rw [ite_eq_left hd0_48, WP.spec_ok]
              have h48 : (digits.val[0]'hl_pos).val = 48 := by
                have h48v : (48#u8 : Std.U8).val = 48 := by decide
                have := congrArg UScalar.val hd0
                simp only [h0u] at this
                rw [← this, hd0_48, h48v]
              exact ⟨by simp, fun ⟨_, _, _, _, hne48, _⟩ => absurd h48 (hne48 hl_pos)⟩
            · rw [ite_eq_right hd0_48]
              have hne48 : ∀ h0 : 0 < digits.val.length, (digits.val[0]'h0).val ≠ 48 := by
                intro _ heq
                apply hd0_48
                apply UScalar.eq_of_val_eq
                have h48v : (48#u8 : Std.U8).val = 48 := by decide
                have := congrArg UScalar.val hd0
                simp only [h0u] at this
                rw [this, heq, h48v]
              have hloop := ceiling_loop_wp digits 0#usize (by omega) (fun _ hj _ => by omega)
              refine WP.spec_mono hloop fun okb hokb => ?_
              rw [hokb]
              exact ⟨fun hall => ⟨hs_ge1, hs_le60, hl_pos, hl_le, hne48, hall⟩, fun ⟨_, _, _, _, _, hall⟩ => hall⟩)

-- ============================================================================
-- 5. `aggregate`, `replace`, `peak`, `assemble`, `feedback_rotations_multi`
-- ============================================================================

private theorem aggregate_loop_wp (xs : Slice Std.U64) (i : Std.Usize) (total : Std.U64)
    (hi : i.val ≤ xs.val.length) (htot : total.val = sumU64 xs.val i.val) :
    aggregate_loop xs i total ⦃ o =>
      (o.isSome ↔ sumU64 xs.val xs.val.length ≤ U64.max) ∧
      (∀ r, o = some r → r.val = sumU64 xs.val xs.val.length) ⦄ := by
  unfold aggregate_loop
  rw [loop]
  dsimp only
  have humax := u64_max_val
  by_cases hlt : i < Slice.len xs
  · have hilt : i.val < xs.val.length := by scalar_tac
    have hbody : aggregate_loop.body xs i total ⦃ cf =>
        (cf = done none ∧ U64.max < sumU64 xs.val xs.val.length) ∨
        (∃ i4 tot1, cf = cont (i4, tot1) ∧ i4.val = i.val + 1 ∧ tot1.val = sumU64 xs.val i4.val) ⦄ := by
      unfold aggregate_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec xs i hilt); intro x hx
      apply WP.spec_bind (U64.sub_spec (show x.val ≤ core.num.U64.MAX.val by scalar_tac)); intro lim hlim
      by_cases hov : total > lim
      · rw [ite_eq_left hov, WP.spec_ok]
        have : lim.val < total.val := by scalar_tac
        have hstep : sumU64 xs.val (i.val + 1) = total.val + x.val := by
          simp only [sumU64, dite_eq_left hilt, htot, hx]
        have hmono := sumU64_mono xs.val (show i.val + 1 ≤ xs.val.length by omega)
        exact Or.inl ⟨rfl, by omega⟩
      · rw [ite_eq_right hov]
        have hadd_ok : total.val + x.val ≤ U64.max := by
          have : total.val ≤ lim.val := by scalar_tac
          omega
        apply WP.spec_bind (U64.add_spec hadd_ok); intro tot1 htot1
        have hi4_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have : xs.val.length ≤ Usize.max := by scalar_tac
          omega
        apply WP.spec_bind (Usize.add_spec hi4_ok); intro i4 hi4
        rw [WP.spec_ok]
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hi4_val : i4.val = i.val + 1 := by omega
        have htot1_eq : tot1.val = sumU64 xs.val i4.val := by
          rw [hi4_val]; simp only [sumU64, dite_eq_left hilt, htot1, htot, hx]
        exact Or.inr ⟨i4, tot1, rfl, hi4_val, htot1_eq⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hgt⟩ | ⟨i4, tot1, rfl, hi4_val, htot1_eq⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun hle => by omega⟩, by simp⟩
    · have hdec : xs.val.length - i4.val < xs.val.length - i.val := by omega
      have ih := aggregate_loop_wp xs i4 tot1 (by omega) htot1_eq
      unfold aggregate_loop at ih
      exact ih
  · have hieq : i.val = xs.val.length := by scalar_tac
    have hdone : aggregate_loop.body xs i total = ok (done (some total)) := by
      unfold aggregate_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hmax : total.val ≤ U64.max := by scalar_tac
    rw [hieq] at htot
    exact ⟨⟨fun _ => by omega, fun _ => rfl⟩, fun r hr => by cases hr; exact htot⟩
termination_by xs.val.length - i.val

private theorem aggregate_wp (xs : Slice Std.U64) :
    aggregate xs ⦃ o =>
      (o.isSome ↔ sumU64 xs.val xs.val.length ≤ U64.max) ∧
      (∀ r, o = some r → r.val = sumU64 xs.val xs.val.length) ⦄ := by
  unfold aggregate
  have h0u : (0#usize : Std.Usize).val = 0 := by decide
  have h064 : (0#u64 : Std.U64).val = 0 := by decide
  exact aggregate_loop_wp xs 0#usize 0#u64 (by omega) (by rw [h0u, h064]; rfl)

/-- Exact bidirectional specification of `method_rules::replace`. -/
theorem s5_replace_spec (total old per_call calls : Std.U64) :
    ∃ out, replace total old per_call calls = ok out ∧
      (out.isSome ↔ 0 < calls.val ∧ old.val ≤ total.val ∧
        total.val - old.val + per_call.val * calls.val ≤ U64.max) ∧
      (∀ r, out = some r → r.val = total.val - old.val + per_call.val * calls.val) :=
  wp_to_exists (by
    unfold replace
    have humax := u64_max_val
    by_cases hc0 : calls = 0#u64
    · rw [ite_eq_left hc0, WP.spec_ok]
      have : calls.val = 0 := by rw [hc0]; decide
      exact ⟨⟨by simp, fun ⟨h, _⟩ => by omega⟩, by simp⟩
    · rw [ite_eq_right hc0]
      have hcpos : 0 < calls.val := by
        have : calls.val ≠ 0 := fun h => hc0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
      by_cases hlt : total < old
      · rw [ite_eq_left hlt, WP.spec_ok]
        have : total.val < old.val := by scalar_tac
        exact ⟨⟨by simp, fun ⟨_, h, _⟩ => by omega⟩, by simp⟩
      · rw [ite_eq_right hlt]
        have hge : old.val ≤ total.val := by scalar_tac
        simp only [lift, bind_ok]
        have hpc : (UScalar.cast .U128 per_call).val = per_call.val := by scalar_tac
        have hcc : (UScalar.cast .U128 calls).val = calls.val := by scalar_tac
        have hmul_ok : (UScalar.cast .U128 per_call).val * (UScalar.cast .U128 calls).val ≤ U128.max := by
          rw [hpc, hcc]
          have hp : per_call.val ≤ 2 ^ 64 - 1 := by scalar_tac
          have hc : calls.val ≤ 2 ^ 64 - 1 := by scalar_tac
          have hm : U128.max = 2 ^ 128 - 1 := by scalar_tac
          have hmul_le : per_call.val * calls.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul hp hc
          omega
        apply WP.spec_bind (U128.mul_spec hmul_ok); intro added hadded
        have hadded_eq : added.val = per_call.val * calls.val := by rw [hadded, hpc, hcc]
        apply WP.spec_bind (U64.sub_spec hge); intro kept hkept
        apply WP.spec_bind (U64.sub_spec (show kept.val ≤ core.num.U64.MAX.val by scalar_tac)); intro lim hlim
        have hlimc : (UScalar.cast .U128 lim).val = lim.val := by scalar_tac
        by_cases hov : added > UScalar.cast .U128 lim
        · rw [ite_eq_left hov, WP.spec_ok]
          have : lim.val < added.val := by
            have : (UScalar.cast .U128 lim).val < added.val := by scalar_tac
            omega
          exact ⟨⟨by simp, fun ⟨_, _, hle⟩ => by omega⟩, by simp⟩
        · rw [ite_eq_right hov]
          have hle : added.val ≤ lim.val := by
            have : added.val ≤ (UScalar.cast .U128 lim).val := by scalar_tac
            omega
          have hadd64 : (UScalar.cast .U64 added).val = added.val := by
            have hb : added.val ≤ UScalar.max .U64 := by
              have : UScalar.max .U64 = U64.max := by scalar_tac
              omega
            have hs := UScalar.cast_inBounds_spec .U64 added hb
            simp only [lift, WP.spec_ok] at hs
            exact hs
          apply WP.spec_bind (U64.add_spec (by omega)); intro res hres
          rw [WP.spec_ok]
          refine ⟨⟨fun _ => ⟨hcpos, hge, by omega⟩, fun _ => rfl⟩, fun r hr => ?_⟩
          cases hr; omega)

/-- Exact bidirectional specification of `method_rules::peak`. -/
theorem s5_peak_spec (original registers workspace catalyst : Std.U64) :
    ∃ out, peak original registers workspace catalyst = ok out ∧
      (out.isSome ↔ registers.val ≤ original.val ∧
        max original.val (registers.val + workspace.val) + catalyst.val ≤ U64.max) ∧
      (∀ r, out = some r → r.val = max original.val (registers.val + workspace.val) + catalyst.val) :=
  wp_to_exists (by
    unfold peak
    have humax := u64_max_val
    by_cases hgt : registers > original
    · rw [ite_eq_left hgt, WP.spec_ok]
      have : original.val < registers.val := by scalar_tac
      exact ⟨⟨by simp, fun ⟨h, _⟩ => by omega⟩, by simp⟩
    · rw [ite_eq_right hgt]
      have hreg_le : registers.val ≤ original.val := by scalar_tac
      apply WP.spec_bind (U64.sub_spec (show registers.val ≤ core.num.U64.MAX.val by scalar_tac)); intro lim1 hlim1
      by_cases hov1 : workspace > lim1
      · rw [ite_eq_left hov1, WP.spec_ok]
        have : lim1.val < workspace.val := by scalar_tac
        exact ⟨⟨by simp, fun ⟨_, hle⟩ => by omega⟩, by simp⟩
      · rw [ite_eq_right hov1]
        have hws_ok : registers.val + workspace.val ≤ U64.max := by
          have : workspace.val ≤ lim1.val := by scalar_tac
          omega
        apply WP.spec_bind (U64.add_spec hws_ok); intro site hsite
        have hhigh_wp : (if site > original then ok site else ok original) ⦃ hi =>
            hi.val = max original.val (registers.val + workspace.val) ⦄ := by
          by_cases hso : site > original
          · rw [ite_eq_left hso, WP.spec_ok]
            have : original.val < site.val := by scalar_tac
            omega
          · rw [ite_eq_right hso, WP.spec_ok]
            have : site.val ≤ original.val := by scalar_tac
            omega
        apply WP.spec_bind hhigh_wp; intro high hhigh
        apply WP.spec_bind (U64.sub_spec (show catalyst.val ≤ core.num.U64.MAX.val by scalar_tac)); intro lim2 hlim2
        by_cases hov2 : high > lim2
        · rw [ite_eq_left hov2, WP.spec_ok]
          have : lim2.val < high.val := by scalar_tac
          exact ⟨⟨by simp, fun ⟨_, hle⟩ => by omega⟩, by simp⟩
        · rw [ite_eq_right hov2]
          have hadd2_ok : high.val + catalyst.val ≤ U64.max := by
            have : high.val ≤ lim2.val := by scalar_tac
            omega
          apply WP.spec_bind (U64.add_spec hadd2_ok); intro res hres
          rw [WP.spec_ok]
          refine ⟨⟨fun _ => ⟨hreg_le, by omega⟩, fun _ => rfl⟩, fun r hr => ?_⟩
          cases hr; omega)

/-- Exact soundness & totality of `method_rules::assemble` (coherent vs measured single-register template). -/
theorem s5_assemble_spec
    (bases rotations : Slice Std.U64) (iqft : Std.Usize)
    (rounds registers extra : Std.U64) (measured : Bool) :
    ∃ out, assemble bases rotations iqft rounds registers extra measured = ok out ∧
      (∀ b r q, out = some (b, r, q) →
        1 < rounds.val ∧ rounds.val ≤ registers.val ∧
        bases.val.length = rotations.val.length ∧ iqft.val < bases.val.length ∧
        ∃ (hb : iqft.val < bases.val.length) (hr : iqft.val < rotations.val.length),
          b.val = sumU64 bases.val bases.val.length - (if measured then (bases.val[iqft.val]'hb).val else 0) ∧
          r.val + (if measured then (rotations.val[iqft.val]'hr).val else 0) =
            sumU64 rotations.val rotations.val.length + (if measured then rounds.val - 1 else 0) ∧
          q.val + (if measured then rounds.val - 1 else 0) = registers.val + extra.val) :=
  wp_to_exists (by
    unfold assemble
    have humax := u64_max_val
    by_cases hlen : Slice.len bases != Slice.len rotations
    · rw [ite_eq_left hlen, WP.spec_ok]; simp
    · rw [ite_eq_right hlen]
      have hlen_eq : bases.val.length = rotations.val.length := by scalar_tac
      by_cases hiq : iqft ≥ Slice.len bases
      · rw [ite_eq_left hiq, WP.spec_ok]; simp
      · rw [ite_eq_right hiq]
        have hiq_lt : iqft.val < bases.val.length := by scalar_tac
        by_cases hr2 : rounds < 2#u64
        · rw [ite_eq_left hr2, WP.spec_ok]; simp
        · rw [ite_eq_right hr2]
          have hr_gt1 : 1 < rounds.val := by scalar_tac
          by_cases hrr : rounds > registers
          · rw [ite_eq_left hrr, WP.spec_ok]; simp
          · rw [ite_eq_right hrr]
            have hr_le : rounds.val ≤ registers.val := by scalar_tac
            apply WP.spec_bind (U64.sub_spec (show registers.val ≤ core.num.U64.MAX.val by scalar_tac))
            intro lim hlim
            by_cases hex : extra > lim
            · rw [ite_eq_left hex, WP.spec_ok]; simp
            · rw [ite_eq_right hex]
              have hq_ok : registers.val + extra.val ≤ U64.max := by
                have : extra.val ≤ lim.val := by scalar_tac
                omega
              apply WP.spec_bind (aggregate_wp bases); intro ob ⟨_, hob⟩
              cases ob with
              | none =>
                simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
                  bind_ok, WP.spec_ok]; simp
              | some bv =>
                simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
                have hbv := hob bv rfl
                apply WP.spec_bind (aggregate_wp rotations); intro orot ⟨_, hor⟩
                cases orot with
                | none =>
                  simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
                    bind_ok, WP.spec_ok]; simp
                | some rv =>
                  simp only [bind_ok]
                  have hrv := hor rv rfl
                  apply WP.spec_bind (U64.add_spec hq_ok); intro qv hqv
                  cases measured with
                  | false =>
                    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
                    intro b r q heq; cases heq
                    exact ⟨hr_gt1, hr_le, hlen_eq, hiq_lt, hiq_lt, by omega, by omega, by omega, by omega⟩
                  | true =>
                    simp only [ite_true]
                    apply WP.spec_bind (Slice.index_usize_spec bases iqft hiq_lt); intro bi hbi
                    by_cases hblt : bv < bi
                    · rw [ite_eq_left hblt, WP.spec_ok]; simp
                    · rw [ite_eq_right hblt]
                      have hbi_le : bi.val ≤ bv.val := by scalar_tac
                      have hiq_r : iqft.val < rotations.length := by
                        have : rotations.length = rotations.val.length := rfl
                        omega
                      apply WP.spec_bind (Slice.index_usize_spec rotations iqft hiq_r); intro ri hri
                      by_cases hrlt : rv < ri
                      · rw [ite_eq_left hrlt, WP.spec_ok]; simp
                      · rw [ite_eq_right hrlt]
                        have hri_le : ri.val ≤ rv.val := by scalar_tac
                        apply WP.spec_bind (U64.sub_spec hri_le); intro rsub hrsub
                        have h1 : (1#u64 : Std.U64).val = 1 := by decide
                        apply WP.spec_bind (U64.sub_spec (show (1#u64 : Std.U64).val ≤ rounds.val by omega)); intro rm1 hrm1
                        apply WP.spec_bind (U64.sub_spec (show rm1.val ≤ core.num.U64.MAX.val by scalar_tac)); intro rlim hrlim
                        by_cases hrov : rsub > rlim
                        · rw [ite_eq_left hrov, WP.spec_ok]; simp
                        · rw [ite_eq_right hrov]
                          have hadd_r_ok : rsub.val + rm1.val ≤ U64.max := by
                            have : rsub.val ≤ rlim.val := by scalar_tac
                            omega
                          apply WP.spec_bind (U64.sub_spec hbi_le); intro bfin hbfin
                          apply WP.spec_bind (U64.sub_spec hri_le); intro rsub2 hrsub2
                          apply WP.spec_bind (U64.add_spec (by omega)); intro rfin hrfin
                          apply WP.spec_bind (U64.sub_spec (show rm1.val ≤ qv.val by omega)); intro qfin hqfin
                          rw [WP.spec_ok]
                          intro b r q heq; cases heq
                          refine ⟨hr_gt1, hr_le, hlen_eq, hiq_lt, hiq_lt, by omega, ?_, ?_, ?_⟩
                          · rw [← hbi]; omega
                          · rw [← hri]; omega
                          · omega)

private theorem feedback_rotations_multi_loop_wp
    (widths : Slice Std.U64) (measured : Bool) (i : Std.Usize) (total : Std.U64)
    (hi : i.val ≤ widths.val.length)
    (hpos : allPosU64 widths.val i.val)
    (htot : total.val = sumU64 widths.val i.val) :
    feedback_rotations_multi_loop widths measured i total ⦃ out =>
      (out.isSome ↔ allPosU64 widths.val widths.val.length ∧ sumU64 widths.val widths.val.length ≤ U64.max) ∧
      (∀ t fb, out = some (t, fb) →
        t.val = sumU64 widths.val widths.val.length ∧
        fb.val = if measured then sumU64 widths.val widths.val.length - widths.val.length else 0) ⦄ := by
  unfold feedback_rotations_multi_loop
  rw [loop]
  dsimp only
  have humax := u64_max_val
  by_cases hlt : i < Slice.len widths
  · have hilt : i.val < widths.val.length := by scalar_tac
    have hbody : feedback_rotations_multi_loop.body widths measured i total ⦃ cf =>
        (cf = done none ∧ ¬ (allPosU64 widths.val widths.val.length ∧ sumU64 widths.val widths.val.length ≤ U64.max)) ∨
        (∃ i4 tot1, cf = cont (i4, tot1) ∧ i4.val = i.val + 1 ∧
          allPosU64 widths.val i4.val ∧ tot1.val = sumU64 widths.val i4.val) ⦄ := by
      unfold feedback_rotations_multi_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec widths i hilt); intro w hw
      by_cases hw0 : w = 0#u64
      · rw [ite_eq_left hw0, WP.spec_ok]
        have hwv : (widths.val[i.val]'hilt).val = 0 := by
          have h0 : (0#u64 : Std.U64).val = 0 := by decide
          rw [← hw, hw0, h0]
        left
        refine ⟨rfl, fun ⟨hall, _⟩ => ?_⟩
        have hstep := allPosU64_mono (show i.val + 1 ≤ widths.val.length by omega) hall
        simp only [allPosU64, dite_eq_left hilt] at hstep
        omega
      · rw [ite_eq_right hw0]
        have hwpos : 0 < w.val := by
          have : w.val ≠ 0 := fun h => hw0 (UScalar.eq_of_val_eq (by rw [h]; decide)); omega
        apply WP.spec_bind (U64.sub_spec (show w.val ≤ core.num.U64.MAX.val by scalar_tac)); intro lim hlim
        by_cases hov : total > lim
        · rw [ite_eq_left hov, WP.spec_ok]
          have : lim.val < total.val := by scalar_tac
          have hstep : sumU64 widths.val (i.val + 1) = total.val + w.val := by
            simp only [sumU64, dite_eq_left hilt, htot, hw]
          have hmono := sumU64_mono widths.val (show i.val + 1 ≤ widths.val.length by omega)
          exact Or.inl ⟨rfl, fun ⟨_, hle⟩ => by omega⟩
        · rw [ite_eq_right hov]
          have hadd_ok : total.val + w.val ≤ U64.max := by
            have : total.val ≤ lim.val := by scalar_tac
            omega
          apply WP.spec_bind (U64.add_spec hadd_ok); intro tot1 htot1
          have hi4_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
            have h1 : (1#usize : Std.Usize).val = 1 := by decide
            have : widths.val.length ≤ Usize.max := by scalar_tac
            omega
          apply WP.spec_bind (Usize.add_spec hi4_ok); intro i4 hi4
          rw [WP.spec_ok]
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have hi4_val : i4.val = i.val + 1 := by omega
          right
          refine ⟨i4, tot1, rfl, hi4_val, ?_, ?_⟩
          · rw [hi4_val]; simp only [allPosU64, dite_eq_left hilt, ← hw]; exact ⟨hwpos, hpos⟩
          · rw [hi4_val]; simp only [sumU64, dite_eq_left hilt, htot1, htot, hw]
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨i4, tot1, rfl, hi4_val, hpos1, htot1_eq⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun h => absurd h hnot⟩, by simp⟩
    · have hdec : widths.val.length - i4.val < widths.val.length - i.val := by omega
      have ih := feedback_rotations_multi_loop_wp widths measured i4 tot1 (by omega) hpos1 htot1_eq
      unfold feedback_rotations_multi_loop at ih
      exact ih
  · have hieq : i.val = widths.val.length := by scalar_tac
    rw [hieq] at hpos htot
    have hge_len := sumU64_ge_len widths.val widths.val.length (le_refl _) hpos
    have htot_max : total.val ≤ U64.max := by scalar_tac
    have hbody_done : feedback_rotations_multi_loop.body widths measured i total ⦃ cf =>
        ∃ o, cf = done o ∧
          (o.isSome ↔ True) ∧
          (∀ t fb, o = some (t, fb) →
            t.val = sumU64 widths.val widths.val.length ∧
            fb.val = if measured then sumU64 widths.val widths.val.length - widths.val.length else 0) ⦄ := by
      unfold feedback_rotations_multi_loop.body
      rw [ite_eq_right hlt]
      cases measured with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨some (total, 0#u64), rfl, by simp, fun t fb heq => ?_⟩
        cases heq
        exact ⟨htot, by decide⟩
      | true =>
        simp only [ite_true, lift, bind_ok]
        have hlc : (UScalar.cast .U64 (Slice.len widths)).val = widths.val.length := by
          have hb : (Slice.len widths).val ≤ UScalar.max .U64 := by
            have : (Slice.len widths).val = widths.val.length := by scalar_tac
            have : UScalar.max .U64 = U64.max := by scalar_tac
            omega
          have hs := UScalar.cast_inBounds_spec .U64 (Slice.len widths) hb
          simp only [lift, WP.spec_ok] at hs
          have : (Slice.len widths).val = widths.val.length := by scalar_tac
          omega
        apply WP.spec_bind (U64.sub_spec (show (UScalar.cast .U64 (Slice.len widths)).val ≤ total.val by omega))
        intro fb hfb
        rw [WP.spec_ok]
        refine ⟨some (total, fb), rfl, by simp, fun t f heq => ?_⟩
        cases heq
        exact ⟨htot, by omega⟩
    apply WP.spec_bind hbody_done; intro cf ⟨o, hcf, htrue, hval⟩
    subst hcf
    rw [WP.spec_ok]
    exact ⟨⟨fun _ => ⟨hpos, by omega⟩, fun _ => htrue.mpr trivial⟩, hval⟩
termination_by widths.val.length - i.val

/-- Exact bidirectional specification of `method_rules::feedback_rotations_multi`:
    intra-register feedback rotation count is `M - d` when measured (`0` when coherent). -/
theorem s5_feedback_rotations_multi_spec (widths : Slice Std.U64) (measured : Bool) :
    ∃ out, feedback_rotations_multi widths measured = ok out ∧
      (out.isSome ↔ 0 < widths.val.length ∧
        allPosU64 widths.val widths.val.length ∧
        sumU64 widths.val widths.val.length ≤ U64.max) ∧
      (∀ t fb, out = some (t, fb) →
        t.val = sumU64 widths.val widths.val.length ∧
        fb.val = if measured then sumU64 widths.val widths.val.length - widths.val.length else 0) :=
  wp_to_exists (by
    unfold feedback_rotations_multi
    by_cases hl0 : Slice.len widths = 0#usize
    · rw [ite_eq_left hl0, WP.spec_ok]
      have : widths.val.length = 0 := by scalar_tac
      exact ⟨⟨by simp, fun ⟨h, _⟩ => by omega⟩, by simp⟩
    · rw [ite_eq_right hl0]
      have hlpos : 0 < widths.val.length := by
        have : widths.val.length ≠ 0 := by scalar_tac
        omega
      have h0u : (0#usize : Std.Usize).val = 0 := by decide
      have h064 : (0#u64 : Std.U64).val = 0 := by decide
      have hloop := feedback_rotations_multi_loop_wp widths measured 0#usize 0#u64
        (by omega) (by rw [h0u]; trivial) (by rw [h0u, h064]; rfl)
      refine WP.spec_mono hloop fun out ⟨hiff, hval⟩ => ?_
      exact ⟨⟨fun hs => ⟨hlpos, (hiff.mp hs).1, (hiff.mp hs).2⟩, fun ⟨_, ha, hle⟩ => hiff.mpr ⟨ha, hle⟩⟩, hval⟩)

-- ============================================================================
-- 6. Rational & Feedback-Rotation Soundness Corollaries
-- ============================================================================

/-- Exact `ℚ` error-pool conservation of `method_rules::tap_budget`:
    `2 * rem / (400 R) + rnd / (400 R) + prep / (400 R) = 1 / 200` (= `0.005`)! -/
theorem s5_tap_budget_rat_conservation (rotations taps rem rnd prep den : Std.U64)
    (h : tap_budget rotations taps = ok (some (rem, rnd, prep, den))) :
    (2 * (rem.val : ℚ) + (rnd.val : ℚ) + (prep.val : ℚ)) / (den.val : ℚ) = (1 : ℚ) / 200 := by
  obtain ⟨o, ho, hiff, hval⟩ := s5_tap_budget_spec rotations taps
  have heq : o = some (rem, rnd, prep, den) := Result.ok_injective (ho.symm.trans h)
  have hpos : 0 < rotations.val := (hiff.mp (by rw [heq]; rfl)).1
  obtain ⟨_, _, _, hden, hcons⟩ := hval rem rnd prep den heq
  have hden_ne : (den.val : ℚ) ≠ 0 := by
    have : 0 < den.val := by omega
    exact_mod_cast (show den.val ≠ 0 by omega)
  have hcons_q : (2 * (rem.val : ℚ) + (rnd.val : ℚ) + (prep.val : ℚ)) * 200 = (den.val : ℚ) := by
    exact_mod_cast hcons
  field_simp [hden_ne]
  linarith

/-- Whenever `feedback_rotations_multi` succeeds on a measured multi-register run,
    `fb + d = M` (every register has `w_i - 1` feedback rotations summing to `M - d`). -/
theorem s5_feedback_rotations_multi_conservation (widths : Slice Std.U64) (t fb : Std.U64)
    (h : feedback_rotations_multi widths true = ok (some (t, fb))) :
    fb.val + widths.val.length = t.val ∧ widths.val.length ≤ t.val := by
  obtain ⟨o, ho, hiff, hval⟩ := s5_feedback_rotations_multi_spec widths true
  have heq : o = some (t, fb) := Result.ok_injective (ho.symm.trans h)
  have hall := (hiff.mp (by rw [heq]; rfl)).2.1
  have hge := sumU64_ge_len widths.val widths.val.length (le_refl _) hall
  obtain ⟨ht, hfb⟩ := hval t fb heq
  simp only [ite_true] at hfb
  omega

end ForShor2.MethodRulesBridge
