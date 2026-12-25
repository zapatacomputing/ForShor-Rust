import ExactBudgetCore
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `exact_budget` (`ExactBudgetBridge.lean`)

Proves FULL totality + exact bidirectional (`↔`) mathematical specifications directly over
EVERY `pub fn` (`3 / 3`) and private helper (`2 / 2`) of the Charon/Aeneas-extracted shipped
Layer-1 Verus kernel `ExactBudgetCore.lean` (`ForShor-Rust@3e03270`:
`crates/kernel/exact_budget/src/lib.rs`,
SHA-256 `96c67de4b788c5139c72dd6c3847e90fd1886cde192a1d8ca11276efe110af55`):

  1. `initial`       — exact `.005 = 5 × 10^57 / 10^60` initial pool construction
  2. `debit`         — exact 60-digit big-endian decimal borrow subtraction (`↔`)
  3. `allocate`      — exact `.005` synthesis pool allocation (`↔`)
  4. `check_pool`    — exact arbitrary 60-digit pool validity predicate (`↔`)
  5. `allocate_from` — exact allocation from any verified 60-digit pool (`↔`)

PLUS exact rational (`ℚ`) error-pool conservation, strict residual positivity,
non-negativity, and exact exhaustion/overdraw refusal theorems.

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result ControlFlow exact_budget

namespace ForShor2.ExactBudgetBridge

-- ============================================================================
-- 0. Internal WP Helper & Mathematical Decimal Specifications
-- ============================================================================

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

/-- Decimal radix `10^n` matching Verus `exact_budget::radix`. -/
def decRadix (n : ℕ) : ℕ := 10 ^ n

/-- Default `.005` synthesis error pool in units of `10^(-60)`: `5 * 10^57`. -/
def poolNat : ℕ := 5 * decRadix 57

/-- Safe digit value at index `i` of a `List Std.U8`. -/
def u8At (d : List Std.U8) (i : ℕ) : ℕ :=
  if h : i < d.length then (d[i]'h).val else 0

private theorem u8At_eq {d : List Std.U8} {i : ℕ} (h : i < d.length) :
    u8At d i = (d[i]'h).val :=
  dite_eq_left h

/-- Big-endian 60-digit suffix value `∑_{j=i}^{59} d[j] * 10^(59 - j)` (0 if `d.length ≠ 60`). -/
def decVal (d : List Std.U8) (i : ℕ) : ℕ :=
  if i < 60 ∧ d.length = 60 then
    u8At d i * decRadix (59 - i) + decVal d (i + 1)
  else 0
termination_by 60 - i

/-- Every digit in a 60-digit array lies in `0..9`. -/
def decDigits (d : List Std.U8) : Prop :=
  d.length = 60 ∧ ∀ j : ℕ, j < 60 → u8At d j ≤ 9

/-- A valid 60-digit decimal reservation/pool: 60 decimal digits and strictly positive value. -/
def decValid (d : List Std.U8) : Prop :=
  decDigits d ∧ 0 < decVal d 0

/-- Exact sum of reservation values over `terms[i..]`. -/
def termsTotal (terms : List (alloc.vec.Vec Std.U8)) (i : ℕ) : ℕ :=
  if h : i < terms.length then
    decVal (terms[i]'h).val 0 + termsTotal terms (i + 1)
  else 0
termination_by terms.length - i

/-- All reservations in `terms[i..]` are valid 60-digit positive decimals. -/
def termsAllValid (terms : List (alloc.vec.Vec Std.U8)) (i : ℕ) : Prop :=
  if h : i < terms.length then
    decValid (terms[i]'h).val ∧ termsAllValid terms (i + 1)
  else True
termination_by terms.length - i

/-- Exact rational embedding of units of `10^(-60)` into `ℚ`. -/
def toRat60 (n : ℕ) : ℚ := (n : ℚ) / (10 : ℚ) ^ 60

private theorem decRadix_pos (n : ℕ) : 0 < decRadix n := by
  unfold decRadix; positivity

private theorem decVal_ge_60 (d : List Std.U8) {i : ℕ} (hi : 60 ≤ i) : decVal d i = 0 := by
  rw [decVal]
  have hnot : ¬ (i < 60 ∧ d.length = 60) := by omega
  rw [ite_eq_right hnot]

private theorem decVal_step (d : List Std.U8) {i : ℕ} (hi : i < 60) (hlen : d.length = 60) :
    decVal d i = u8At d i * decRadix (59 - i) + decVal d (i + 1) := by
  rw [decVal, ite_eq_left ⟨hi, hlen⟩]

private theorem decVal_suffix_agrees (a b : List Std.U8) (ha : a.length = 60) (hb : b.length = 60)
    (i : ℕ) (hi : i ≤ 60) (hag : ∀ j, i ≤ j → j < 60 → u8At a j = u8At b j) :
    decVal a i = decVal b i := by
  by_cases hlt : i < 60
  · rw [decVal_step a hlt ha, decVal_step b hlt hb, hag i (le_refl _) hlt]
    have ih := decVal_suffix_agrees a b ha hb (i + 1) (by omega)
      (fun j hj1 hj2 => hag j (by omega) hj2)
    rw [ih]
  · have heq : i = 60 := by omega
    rw [heq, decVal_ge_60 a (le_refl _), decVal_ge_60 b (le_refl _)]
termination_by 60 - i

private theorem decVal_zero_suffix (d : List Std.U8) (hd : d.length = 60)
    (i : ℕ) (hi : i ≤ 60) (hz : ∀ j, i ≤ j → j < 60 → u8At d j = 0) :
    decVal d i = 0 := by
  by_cases hlt : i < 60
  · rw [decVal_step d hlt hd, hz i (le_refl _) hlt, zero_mul, zero_add]
    exact decVal_zero_suffix d hd (i + 1) (by omega) (fun j hj1 hj2 => hz j (by omega) hj2)
  · exact decVal_ge_60 d (by omega)
termination_by 60 - i

private theorem decVal_lt_radix (d : List Std.U8) (hd : d.length = 60)
    (i : ℕ) (hi : i ≤ 60) (hdig : ∀ j, i ≤ j → j < 60 → u8At d j ≤ 9) :
    decVal d i < decRadix (60 - i) := by
  by_cases hlt : i < 60
  · rw [decVal_step d hlt hd]
    have ih := decVal_lt_radix d hd (i + 1) (by omega) (fun j hj1 hj2 => hdig j (by omega) hj2)
    have hdi : u8At d i ≤ 9 := hdig i (le_refl _) hlt
    have hsub : 60 - i = (59 - i) + 1 := by omega
    have hsub2 : 60 - (i + 1) = 59 - i := by omega
    rw [hsub2] at ih
    rw [hsub]
    unfold decRadix at ih ⊢
    rw [pow_succ']
    nlinarith
  · rw [decVal_ge_60 d (by omega)]
    exact decRadix_pos (60 - i)
termination_by 60 - i

private theorem termsTotal_ge (terms : List (alloc.vec.Vec Std.U8)) {i : ℕ}
    (hi : terms.length ≤ i) : termsTotal terms i = 0 := by
  rw [termsTotal, dite_eq_right (by omega)]

private theorem termsTotal_step (terms : List (alloc.vec.Vec Std.U8)) {i : ℕ}
    (hi : i < terms.length) :
    termsTotal terms i = decVal (terms[i]'hi).val 0 + termsTotal terms (i + 1) := by
  rw [termsTotal, dite_eq_left hi]

private theorem termsAllValid_ge (terms : List (alloc.vec.Vec Std.U8)) {i : ℕ}
    (hi : terms.length ≤ i) : termsAllValid terms i := by
  rw [termsAllValid, dite_eq_right (by omega)]
  trivial

private theorem termsAllValid_step (terms : List (alloc.vec.Vec Std.U8)) {i : ℕ}
    (hi : i < terms.length) :
    termsAllValid terms i ↔ decValid (terms[i]'hi).val ∧ termsAllValid terms (i + 1) := by
  rw [termsAllValid, dite_eq_left hi]

-- ============================================================================
-- 1. `initial`
-- ============================================================================

private theorem initial_wp :
    initial ⦃ b => decValid b.val ∧ decVal b.val 0 = poolNat ⦄ := by
  unfold initial
  have h2lt : (2#usize : Std.Usize).val < (Array.repeat 60#usize 0#u8).length := by
    have h2 : (2#usize : Std.Usize).val = 2 := by decide
    have h60 : (60#usize : Std.Usize).val = 60 := by decide
    simp [Array.repeat_val, h2, h60]
  refine WP.spec_mono (Array.update_spec (Array.repeat 60#usize 0#u8) 2#usize 5#u8 h2lt) ?_
  intro b hb
  subst hb
  have h60 : (60#usize : Std.Usize).val = 60 := by decide
  have h2 : (2#usize : Std.Usize).val = 2 := by decide
  have h0u : (0#u8 : Std.U8).val = 0 := by decide
  have h5u : (5#u8 : Std.U8).val = 5 := by decide
  have hlen : ((Array.repeat 60#usize 0#u8).set 2#usize 5#u8).val.length = 60 := by
    simp [Array.set_val_eq, Array.repeat_val, h60]
  have hat : ∀ j : ℕ, j < 60 →
      u8At ((Array.repeat 60#usize 0#u8).set 2#usize 5#u8).val j = if j = 2 then 5 else 0 := by
    intro j hj
    rw [u8At_eq (by omega)]
    have hset : ((Array.repeat 60#usize 0#u8).set 2#usize 5#u8).val =
        (List.replicate 60 0#u8).set 2 5#u8 := by
      rw [Array.set_val_eq, Array.repeat_val, h60, h2]
    by_cases hj2 : j = 2
    · subst hj2
      simp [hset, h5u]
    · simp only [hset, List.getElem_set_ne (Ne.symm hj2), List.getElem_replicate, h0u,
        ite_eq_right hj2]
  have hval0 : decVal ((Array.repeat 60#usize 0#u8).set 2#usize 5#u8).val 0 = poolNat := by
    rw [decVal_step _ (by omega) hlen, decVal_step _ (by omega) hlen, decVal_step _ (by omega) hlen]
    have hz3 : decVal ((Array.repeat 60#usize 0#u8).set 2#usize 5#u8).val 3 = 0 := by
      apply decVal_zero_suffix _ hlen 3 (by omega)
      intro j hj1 hj2
      rw [hat j hj2, ite_eq_right (by omega)]
    rw [hz3, hat 0 (by omega), hat 1 (by omega), hat 2 (by omega)]
    simp [poolNat]
  refine ⟨⟨⟨hlen, fun j hj => ?_⟩, ?_⟩, hval0⟩
  · rw [hat j hj]; split_ifs <;> omega
  · rw [hval0]; unfold poolNat; have := decRadix_pos 57; omega

/-- Exact specification of `exact_budget::initial`. -/
theorem s5_initial_spec :
    ∃ b, initial = ok b ∧ decValid b.val ∧ decVal b.val 0 = poolNat :=
  wp_to_exists initial_wp

-- ============================================================================
-- 2. `check_pool`
-- ============================================================================

private theorem check_pool_body_wp
    (p : Array Std.U8 60#usize) (i : Std.Usize) (nonzero : Bool)
    (hi_pos : i > 0#usize) (hi_le : i.val ≤ 60)
    (hdig : ∀ j, i.val ≤ j → j < 60 → u8At p.val j ≤ 9)
    (hnz : nonzero = true ↔ 0 < decVal p.val i.val) :
    check_pool_loop.body p i nonzero ⦃ cf =>
      (cf = done false ∧ ¬ decValid p.val) ∨
      (∃ i1 nz1, cf = cont (i1, nz1) ∧
        i1.val + 1 = i.val ∧
        (∀ j, i1.val ≤ j → j < 60 → u8At p.val j ≤ 9) ∧
        (nz1 = true ↔ 0 < decVal p.val i1.val)) ⦄ := by
  unfold check_pool_loop.body
  rw [ite_eq_left hi_pos]
  have hp_len : p.val.length = 60 := by
    have h60 : (60#usize : Std.Usize).val = 60 := by decide
    have := p.property
    omega
  have hi_gt0 : 0 < i.val := by scalar_tac
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  have hsub_ok : (1#usize : Std.Usize).val ≤ i.val := by omega
  apply WP.spec_bind (Usize.sub_spec hsub_ok); intro i1 hi1
  have hi1_val : i1.val + 1 = i.val := by omega
  have hi1_lt : i1.val < p.length := by
    have : p.length = p.val.length := rfl
    omega
  apply WP.spec_bind (Array.index_usize_spec p i1 hi1_lt); intro d hd
  have hd_eq : d.val = u8At p.val i1.val := by
    rw [u8At_eq (by omega)]
    exact congrArg UScalar.val hd
  by_cases hgt9 : d > 9#u8
  · rw [ite_eq_left hgt9, WP.spec_ok]
    left
    refine ⟨rfl, fun hv => ?_⟩
    have h9 : 9 < u8At p.val i1.val := by
      have : 9 < d.val := by scalar_tac
      omega
    have hle9 := hv.1.2 i1.val (by omega)
    omega
  · rw [ite_eq_right hgt9]
    have hd_le9 : u8At p.val i1.val ≤ 9 := by
      have : d.val ≤ 9 := by scalar_tac
      omega
    have hdig1 : ∀ j, i1.val ≤ j → j < 60 → u8At p.val j ≤ 9 := by
      intro j hj1 hj2
      by_cases hjeq : j = i1.val
      · rw [hjeq]; exact hd_le9
      · exact hdig j (by omega) hj2
    have hstep : decVal p.val i1.val = u8At p.val i1.val * decRadix (59 - i1.val) + decVal p.val i.val := by
      rw [decVal_step p.val (by omega) hp_len, hi1_val]
    have hrad : 0 < decRadix (59 - i1.val) := decRadix_pos (59 - i1.val)
    cases nonzero with
    | true =>
      simp only [ite_true, WP.spec_ok]
      right
      refine ⟨i1, true, rfl, hi1_val, hdig1, ?_⟩
      have hpos : 0 < decVal p.val i.val := hnz.mp rfl
      exact ⟨fun _ => by omega, fun _ => rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      right
      refine ⟨i1, d != 0#u8, rfl, hi1_val, hdig1, ?_⟩
      have hiz : decVal p.val i.val = 0 := by
        by_contra hne
        have : false = true := hnz.mpr (by omega)
        cases this
      have hne0_iff : (d != 0#u8) = true ↔ 0 < u8At p.val i1.val := by
        constructor
        · intro hne
          have : d.val ≠ 0 := by scalar_tac
          omega
        · intro hpos
          have : d.val ≠ 0 := by omega
          have h0u : (0#u8 : Std.U8).val = 0 := by decide
          simp only [bne_iff_ne, ne_eq]
          intro heq
          apply this
          rw [heq, h0u]
      rw [hne0_iff, hstep, hiz, add_zero]
      exact ⟨fun hpos => Nat.mul_pos hpos hrad, fun hpos => by
        by_contra hle0
        have hz : u8At p.val i1.val = 0 := by omega
        rw [hz, zero_mul] at hpos
        omega⟩

private theorem check_pool_loop_wp
    (p : Array Std.U8 60#usize) (i : Std.Usize) (nonzero : Bool)
    (hi_le : i.val ≤ 60)
    (hdig : ∀ j, i.val ≤ j → j < 60 → u8At p.val j ≤ 9)
    (hnz : nonzero = true ↔ 0 < decVal p.val i.val) :
    check_pool_loop p i nonzero ⦃ okb => okb = true ↔ decValid p.val ⦄ := by
  unfold check_pool_loop
  rw [loop]
  dsimp only
  by_cases hgt : i > 0#usize
  · apply WP.spec_bind (check_pool_body_wp p i nonzero hgt hi_le hdig hnz)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨i1, nz1, rfl, hi1_val, hdig1, hnz1⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hv => absurd hv hnot⟩
    · have hdec : i1.val < i.val := by omega
      have ih := check_pool_loop_wp p i1 nz1 (by omega) hdig1 hnz1
      unfold check_pool_loop at ih
      exact ih
  · have hi0 : i.val = 0 := by scalar_tac
    have hp_len : p.val.length = 60 := by
      have h60 : (60#usize : Std.Usize).val = 60 := by decide
      have := p.property
      omega
    have hdone : check_pool_loop.body p i nonzero = ok (done (if nonzero = true then true else false)) := by
      unfold check_pool_loop.body
      rw [ite_eq_right hgt]
      cases nonzero <;> rfl
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hi0] at hdig hnz
    cases nonzero with
    | true =>
      simp only [ite_true]
      exact ⟨fun _ => ⟨⟨hp_len, fun j hj => hdig j (Nat.zero_le _) hj⟩, hnz.mp rfl⟩, fun _ => trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨by simp, fun hv => absurd (hnz.mpr hv.2) (by simp)⟩
termination_by i.val

/-- Exact bidirectional specification of `exact_budget::check_pool`. -/
theorem s5_check_pool_iff (p : Array Std.U8 60#usize) :
    ∃ okb, check_pool p = ok okb ∧ (okb = true ↔ decValid p.val) :=
  wp_to_exists (by
    unfold check_pool
    have h60 : (60#usize : Std.Usize).val = 60 := by decide
    exact check_pool_loop_wp p 60#usize false (by omega)
      (fun j hj1 hj2 => by omega)
      (by rw [h60, decVal_ge_60 p.val (le_refl _)]; simp))

-- ============================================================================
-- 3. `debit` (60-digit exact decimal subtraction with borrow conservation)
-- ============================================================================

private theorem u8_bne_zero_iff (x : Std.U8) : (x != 0#u8) = true ↔ x.val ≠ 0 := by
  have h0u : (0#u8 : Std.U8).val = 0 := by decide
  constructor
  · intro h; scalar_tac
  · intro h
    by_contra hnb
    have heq : x = 0#u8 := by
      cases hx : (x == 0#u8) with
      | true => exact beq_iff_eq.mp hx
      | false =>
        exfalso; apply hnb
        simp [bne, hx]
    apply h; rw [heq, h0u]

private theorem debit_column_arith (a b digit incoming outgoing w : ℕ)
    (heq : a + 10 * outgoing = b + incoming + digit)
    (hd : digit ≤ 9) (hw : 0 < w) :
    a * w + outgoing * (10 * w) = b * w + incoming * w + digit * w ∧
    digit * w + w ≤ 10 * w ∧
    (digit * w = 0 ↔ digit = 0) ∧
    (b * w = 0 ↔ b = 0) := by
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · constructor
    · intro h
      rcases Nat.mul_eq_zero.mp h with hz | hzw
      · exact hz
      · omega
    · intro hz; rw [hz, zero_mul]
  · constructor
    · intro h
      rcases Nat.mul_eq_zero.mp h with hz | hzw
      · exact hz
      · omega
    · intro hz; rw [hz, zero_mul]

private theorem debit_body_wp
    (balance : Array Std.U8 60#usize) (term : alloc.vec.Vec Std.U8)
    (out : Array Std.U8 60#usize) (i : Std.Usize) (borrow : Std.U8)
    (nonzero_term nonzero_out : Bool)
    (hbal : decValid balance.val) (htlen : term.val.length = 60)
    (hi_pos : i > 0#usize) (hi_le : i.val ≤ 60) (hbor : borrow.val ≤ 1)
    (htdig : ∀ j, i.val ≤ j → j < 60 → u8At term.val j ≤ 9)
    (hodig : ∀ j, i.val ≤ j → j < 60 → u8At out.val j ≤ 9)
    (hnzt : nonzero_term = true ↔ 0 < decVal term.val i.val)
    (hnzo : nonzero_out = true ↔ 0 < decVal out.val i.val)
    (hcons : decVal balance.val i.val + borrow.val * decRadix (60 - i.val) =
             decVal term.val i.val + decVal out.val i.val) :
    debit_loop.body balance term out i borrow nonzero_term nonzero_out ⦃ cf =>
      (cf = done none ∧ ¬ decValid term.val) ∨
      (∃ out1 i1 bor1 nzt1 nzo1, cf = cont (out1, i1, bor1, nzt1, nzo1) ∧
        i1.val + 1 = i.val ∧ bor1.val ≤ 1 ∧
        (∀ j, i1.val ≤ j → j < 60 → u8At term.val j ≤ 9) ∧
        (∀ j, i1.val ≤ j → j < 60 → u8At out1.val j ≤ 9) ∧
        (nzt1 = true ↔ 0 < decVal term.val i1.val) ∧
        (nzo1 = true ↔ 0 < decVal out1.val i1.val) ∧
        decVal balance.val i1.val + bor1.val * decRadix (60 - i1.val) =
          decVal term.val i1.val + decVal out1.val i1.val) ⦄ := by
  unfold debit_loop.body
  rw [ite_eq_left hi_pos]
  have hbal_len : balance.val.length = 60 := hbal.1.1
  have hout_len : out.val.length = 60 := by
    have h60 : (60#usize : Std.Usize).val = 60 := by decide
    have := out.property; omega
  have hi_gt0 : 0 < i.val := by scalar_tac
  have h1u : (1#usize : Std.Usize).val = 1 := by decide
  apply WP.spec_bind (Usize.sub_spec (show (1#usize : Std.Usize).val ≤ i.val by omega)); intro i1 hi1
  have hi1_val : i1.val + 1 = i.val := by omega
  rw [alloc.vec.Vec.index_slice_index]
  have hi1_lt_t : i1.val < term.length := by
    have : term.length = term.val.length := rfl
    omega
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec term i1 hi1_lt_t); intro b hb
  have hb_eq : b.val = u8At term.val i1.val := by
    rw [u8At_eq (by omega)]
    exact congrArg UScalar.val hb
  by_cases hb9 : b > 9#u8
  · rw [ite_eq_left hb9, WP.spec_ok]
    left
    refine ⟨rfl, fun hv => ?_⟩
    have hgt : 9 < u8At term.val i1.val := by
      have : 9 < b.val := by scalar_tac
      omega
    have hle := hv.1.2 i1.val (by omega)
    omega
  · rw [ite_eq_right hb9]
    have hb_le9 : b.val ≤ 9 := by scalar_tac
    have hi1_lt_b : i1.val < balance.length := by
      have : balance.length = balance.val.length := rfl
      omega
    apply WP.spec_bind (Array.index_usize_spec balance i1 hi1_lt_b); intro a ha
    have ha_eq : a.val = u8At balance.val i1.val := by
      rw [u8At_eq (by omega)]
      exact congrArg UScalar.val ha
    have ha_le9 : a.val ≤ 9 := by
      have := hbal.1.2 i1.val (by omega)
      omega
    have hsub_ok : b.val + borrow.val ≤ U8.max := by
      have : U8.max = 255 := by scalar_tac
      omega
    apply WP.spec_bind (U8.add_spec hsub_ok); intro sub hsub
    have hnext_wp : (if a < sub then ok 1#u8 else ok 0#u8) ⦃ next =>
        next.val ≤ 1 ∧ (next.val = 1 ↔ a.val < sub.val) ∧ (next.val = 0 ↔ sub.val ≤ a.val) ⦄ := by
      by_cases hlt : a < sub
      · rw [ite_eq_left hlt, WP.spec_ok]
        have hlt' : a.val < sub.val := by scalar_tac
        have h1 : (1#u8 : Std.U8).val = 1 := by decide
        exact ⟨by omega, ⟨fun _ => hlt', fun _ => h1⟩, ⟨fun h => absurd h (by omega), fun h => absurd hlt' (by omega)⟩⟩
      · rw [ite_eq_right hlt, WP.spec_ok]
        have hle' : sub.val ≤ a.val := by scalar_tac
        have h0 : (0#u8 : Std.U8).val = 0 := by decide
        exact ⟨by omega, ⟨fun h => absurd h (by omega), fun h => absurd hle' (by omega)⟩, ⟨fun _ => hle', fun _ => h0⟩⟩
    apply WP.spec_bind hnext_wp; intro next ⟨hnext_le1, hnext1, hnext0⟩
    have h10 : (10#u8 : Std.U8).val = 10 := by decide
    have hmul_ok : (10#u8 : Std.U8).val * next.val ≤ U8.max := by
      have : U8.max = 255 := by scalar_tac
      rw [h10]; omega
    apply WP.spec_bind (U8.mul_spec hmul_ok); intro ten_next hten_next
    have hten_eq : ten_next.val = 10 * next.val := by rw [hten_next, h10]
    have hadd_ok : a.val + ten_next.val ≤ U8.max := by
      have : U8.max = 255 := by scalar_tac
      omega
    apply WP.spec_bind (U8.add_spec hadd_ok); intro a10 ha10
    have hsub2_ok : sub.val ≤ a10.val := by
      rcases Nat.eq_zero_or_pos next.val with hz | hpos
      · have := hnext0.mp hz; omega
      · have h1 : next.val = 1 := by omega
        omega
    apply WP.spec_bind (U8.sub_spec hsub2_ok); intro digit hdigit
    have hdigit_le9 : digit.val ≤ 9 := by
      rcases Nat.eq_zero_or_pos next.val with hz | hpos
      · have := hnext0.mp hz; omega
      · have h1 : next.val = 1 := by omega
        have := hnext1.mp h1; omega
    have hcol_eq : a.val + 10 * next.val = b.val + borrow.val + digit.val := by omega
    have hi1_lt_o : i1.val < out.length := by
      have : out.length = out.val.length := rfl
      omega
    apply WP.spec_bind (Array.index_mut_usize_spec out i1 hi1_lt_o); intro ⟨_, back⟩ ⟨_, hback⟩
    subst hback
    let out1 := out.set i1 digit
    have hout1_len : out1.val.length = 60 := by
      simp [out1, Array.set_val_eq, hout_len]
    have hout1_at_i1 : u8At out1.val i1.val = digit.val := by
      rw [u8At_eq (by omega)]
      simp only [out1, Array.set_val_eq]
      rw [List.getElem_set_self (by rw [List.length_set, hout_len]; omega)]
    have hout1_at_ne : ∀ j, j < 60 → j ≠ i1.val → u8At out1.val j = u8At out.val j := by
      intro j hj hne
      rw [u8At_eq (by omega), u8At_eq (by omega)]
      simp only [out1, Array.set_val_eq]
      rw [List.getElem_set_ne (Ne.symm hne)]
    have hsuf_eq : decVal out1.val i.val = decVal out.val i.val := by
      apply decVal_suffix_agrees out1.val out.val hout1_len hout_len i.val hi_le
      intro j hj1 hj2
      exact hout1_at_ne j hj2 (by omega)
    have hrad : 0 < decRadix (59 - i1.val) := decRadix_pos (59 - i1.val)
    have hrad_step : decRadix (60 - i1.val) = 10 * decRadix (59 - i1.val) := by
      have : 60 - i1.val = (59 - i1.val) + 1 := by omega
      rw [this]; unfold decRadix; rw [pow_succ']
    have hrad_prev : 60 - i.val = 59 - i1.val := by omega
    have hcol := debit_column_arith a.val b.val digit.val borrow.val next.val
      (decRadix (59 - i1.val)) hcol_eq hdigit_le9 hrad
    have hcons1 : decVal balance.val i1.val + next.val * decRadix (60 - i1.val) =
        decVal term.val i1.val + decVal out1.val i1.val := by
      rw [decVal_step balance.val (by omega) hbal_len,
          decVal_step term.val (by omega) htlen,
          decVal_step out1.val (by omega) hout1_len,
          hi1_val, hsuf_eq, ← ha_eq, ← hb_eq, hout1_at_i1, hrad_step]
      rw [hrad_prev] at hcons
      linarith [hcol.1]
    have htdig1 : ∀ j, i1.val ≤ j → j < 60 → u8At term.val j ≤ 9 := by
      intro j hj1 hj2
      by_cases hjeq : j = i1.val
      · rw [hjeq, ← hb_eq]; exact hb_le9
      · exact htdig j (by omega) hj2
    have hodig1 : ∀ j, i1.val ≤ j → j < 60 → u8At out1.val j ≤ 9 := by
      intro j hj1 hj2
      by_cases hjeq : j = i1.val
      · rw [hjeq, hout1_at_i1]; exact hdigit_le9
      · rw [hout1_at_ne j hj2 hjeq]; exact hodig j (by omega) hj2
    have hnzt_wp : (if nonzero_term = true then ok true else ok (b != 0#u8)) ⦃ nzt1 =>
        nzt1 = true ↔ 0 < decVal term.val i1.val ⦄ := by
      have htstep : decVal term.val i1.val = b.val * decRadix (59 - i1.val) + decVal term.val i.val := by
        rw [decVal_step term.val (by omega) htlen, hi1_val, ← hb_eq]
      cases nonzero_term with
      | true =>
        simp only [ite_true, WP.spec_ok]
        have hpos : 0 < decVal term.val i.val := hnzt.mp rfl
        exact ⟨fun _ => by omega, fun _ => trivial⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        have hz : decVal term.val i.val = 0 := by
          by_contra hne; cases hnzt.mpr (by omega)
        rw [htstep, hz, add_zero, u8_bne_zero_iff]
        have := hcol.2.2.2
        omega
    apply WP.spec_bind hnzt_wp; intro nzt1 hnzt1
    have hostep : decVal out1.val i1.val = digit.val * decRadix (59 - i1.val) + decVal out.val i.val := by
      rw [decVal_step out1.val (by omega) hout1_len, hi1_val, hsuf_eq, hout1_at_i1]
    cases nonzero_out with
    | true =>
      simp only [ite_true, WP.spec_ok]
      right
      have hpos : 0 < decVal out.val i.val := hnzo.mp rfl
      exact ⟨out1, i1, next, nzt1, true, rfl, hi1_val, hnext_le1, htdig1, hodig1, hnzt1,
        ⟨fun _ => by omega, fun _ => rfl⟩, hcons1⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      right
      have hz : decVal out.val i.val = 0 := by
        by_contra hne; cases hnzo.mpr (by omega)
      have hnzo1 : (digit != 0#u8) = true ↔ 0 < decVal out1.val i1.val := by
        rw [u8_bne_zero_iff, hostep, hz, add_zero]
        have := hcol.2.2.1
        omega
      exact ⟨out1, i1, next, nzt1, digit != 0#u8, rfl, hi1_val, hnext_le1, htdig1, hodig1, hnzt1, hnzo1, hcons1⟩

private theorem debit_loop_wp
    (balance : Array Std.U8 60#usize) (term : alloc.vec.Vec Std.U8)
    (out : Array Std.U8 60#usize) (i : Std.Usize) (borrow : Std.U8)
    (nonzero_term nonzero_out : Bool)
    (hbal : decValid balance.val) (htlen : term.val.length = 60)
    (hi_le : i.val ≤ 60) (hbor : borrow.val ≤ 1)
    (htdig : ∀ j, i.val ≤ j → j < 60 → u8At term.val j ≤ 9)
    (hodig : ∀ j, i.val ≤ j → j < 60 → u8At out.val j ≤ 9)
    (hnzt : nonzero_term = true ↔ 0 < decVal term.val i.val)
    (hnzo : nonzero_out = true ↔ 0 < decVal out.val i.val)
    (hcons : decVal balance.val i.val + borrow.val * decRadix (60 - i.val) =
             decVal term.val i.val + decVal out.val i.val) :
    debit_loop balance term out i borrow nonzero_term nonzero_out ⦃ o =>
      (o.isSome ↔ decValid term.val ∧ decVal term.val 0 < decVal balance.val 0) ∧
      (∀ r, o = some r → decValid r.val ∧ decVal r.val 0 + decVal term.val 0 = decVal balance.val 0) ⦄ := by
  unfold debit_loop
  rw [loop]
  dsimp only
  by_cases hgt : i > 0#usize
  · apply WP.spec_bind (debit_body_wp balance term out i borrow nonzero_term nonzero_out
      hbal htlen hgt hi_le hbor htdig hodig hnzt hnzo hcons)
    intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨out1, i1, bor1, nzt1, nzo1, rfl, hi1_val, hbor1, htdig1, hodig1, hnzt1, hnzo1, hcons1⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun ⟨hv, _⟩ => absurd hv hnot⟩, by simp⟩
    · have hdec : i1.val < i.val := by omega
      have ih := debit_loop_wp balance term out1 i1 bor1 nzt1 nzo1
        hbal htlen (by omega) hbor1 htdig1 hodig1 hnzt1 hnzo1 hcons1
      unfold debit_loop at ih
      exact ih
  · have hi0 : i.val = 0 := by scalar_tac
    have hout_len : out.val.length = 60 := by
      have h60 : (60#usize : Std.Usize).val = 60 := by decide
      have := out.property; omega
    rw [hi0] at htdig hodig hnzt hnzo hcons
    have ht_digs : decDigits term.val := ⟨htlen, fun j hj => htdig j (Nat.zero_le _) hj⟩
    have ho_digs : decDigits out.val := ⟨hout_len, fun j hj => hodig j (Nat.zero_le _) hj⟩
    have ho_lt : decVal out.val 0 < decRadix 60 := decVal_lt_radix out.val hout_len 0 (by omega) (fun j _ hj => hodig j (Nat.zero_le _) hj)
    have hb_lt : decVal balance.val 0 < decRadix 60 := decVal_lt_radix balance.val hbal.1.1 0 (by omega) (fun j _ hj => hbal.1.2 j hj)
    have ht_lt : decVal term.val 0 < decRadix 60 := decVal_lt_radix term.val htlen 0 (by omega) (fun j _ hj => htdig j (Nat.zero_le _) hj)
    have hdone : debit_loop.body balance term out i borrow nonzero_term nonzero_out =
        ok (done (if nonzero_term = true then
          if borrow != 0#u8 then none
          else if nonzero_out = true then some out else none
        else none)) := by
      unfold debit_loop.body
      rw [ite_eq_right hgt]
      cases nonzero_term <;> simp only [ite_true, Bool.false_eq_true, ite_false]
      by_cases hbn : borrow != 0#u8
      · rw [ite_eq_left hbn, ite_eq_left hbn]
      · rw [ite_eq_right hbn, ite_eq_right hbn]
        cases nonzero_out <;> rfl
    rw [hdone, bind_ok, WP.spec_ok]
    cases nonzero_term with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have htz : decVal term.val 0 = 0 := by
        by_contra hne; cases hnzt.mpr (by omega)
      exact ⟨⟨by simp, fun ⟨hv, _⟩ => absurd hv.2 (by omega)⟩, by simp⟩
    | true =>
      simp only [ite_true]
      have htpos : 0 < decVal term.val 0 := hnzt.mp rfl
      by_cases hbn : borrow != 0#u8
      · rw [ite_eq_left hbn]
        have hbor1 : borrow.val = 1 := by
          have : borrow.val ≠ 0 := by scalar_tac
          omega
        simp only [Nat.sub_zero] at hcons
        rw [hbor1, one_mul] at hcons
        have hge : decVal balance.val 0 ≤ decVal term.val 0 := by omega
        exact ⟨⟨by simp, fun ⟨_, hlt⟩ => absurd hlt (by omega)⟩, by simp⟩
      · rw [ite_eq_right hbn]
        have hbor0 : borrow.val = 0 := by scalar_tac
        rw [hbor0, zero_mul, add_zero] at hcons
        cases nonzero_out with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hoz : decVal out.val 0 = 0 := by
            by_contra hne; cases hnzo.mpr (by omega)
          have hge : decVal balance.val 0 ≤ decVal term.val 0 := by omega
          exact ⟨⟨by simp, fun ⟨_, hlt⟩ => absurd hlt (by omega)⟩, by simp⟩
        | true =>
          simp only [ite_true]
          have hopos : 0 < decVal out.val 0 := hnzo.mp rfl
          refine ⟨⟨fun _ => ⟨⟨ht_digs, htpos⟩, by omega⟩, fun _ => rfl⟩, fun r hr => ?_⟩
          cases hr
          exact ⟨⟨ho_digs, hopos⟩, by omega⟩
termination_by i.val

private theorem debit_wp (balance : Array Std.U8 60#usize) (term : alloc.vec.Vec Std.U8)
    (hbal : decValid balance.val) :
    debit balance term ⦃ o =>
      (o.isSome ↔ decValid term.val ∧ decVal term.val 0 < decVal balance.val 0) ∧
      (∀ r, o = some r → decValid r.val ∧ decVal r.val 0 + decVal term.val 0 = decVal balance.val 0) ⦄ := by
  unfold debit
  by_cases hne : alloc.vec.Vec.len term != 60#usize
  · rw [ite_eq_left hne, WP.spec_ok]
    have hlen_ne : term.val.length ≠ 60 := by scalar_tac
    exact ⟨⟨by simp, fun ⟨hv, _⟩ => absurd hv.1.1 hlen_ne⟩, by simp⟩
  · rw [ite_eq_right hne]
    have htlen : term.val.length = 60 := by scalar_tac
    have h60 : (60#usize : Std.Usize).val = 60 := by decide
    have h0u : (0#u8 : Std.U8).val = 0 := by decide
    exact debit_loop_wp balance term (Array.repeat 60#usize 0#u8) 60#usize 0#u8 false false
      hbal htlen (by omega) (by omega)
      (fun j hj1 hj2 => by omega) (fun j hj1 hj2 => by omega)
      (by rw [h60, decVal_ge_60 term.val (le_refl _)]; simp)
      (by rw [h60, decVal_ge_60 _ (le_refl _)]; simp)
      (by rw [h60, h0u, decVal_ge_60 _ (le_refl _), decVal_ge_60 _ (le_refl _), decVal_ge_60 _ (le_refl _)]; simp)

/-- Exact bidirectional specification of `exact_budget::debit` for any valid balance. -/
theorem s5_debit_spec (balance : Array Std.U8 60#usize) (term : alloc.vec.Vec Std.U8)
    (hbal : decValid balance.val) :
    ∃ o, debit balance term = ok o ∧
      (o.isSome ↔ decValid term.val ∧ decVal term.val 0 < decVal balance.val 0) ∧
      (∀ r, o = some r → decValid r.val ∧ decVal r.val 0 + decVal term.val 0 = decVal balance.val 0) :=
  wp_to_exists (debit_wp balance term hbal)

-- ============================================================================
-- 4. `allocate` & `allocate_from`
-- ============================================================================

private theorem alloc_loop_wp_gen
    (terms : Slice (alloc.vec.Vec Std.U8)) (poolVal : ℕ)
    (balance : Array Std.U8 60#usize) (i : Std.Usize)
    (hi : i.val ≤ terms.val.length)
    (hbal : decValid balance.val)
    (hav : termsAllValid terms.val 0 ↔ termsAllValid terms.val i.val)
    (htot : termsTotal terms.val 0 + decVal balance.val 0 = poolVal + termsTotal terms.val i.val) :
    allocate_loop terms balance i ⦃ o =>
      (o.isSome ↔ termsAllValid terms.val 0 ∧ termsTotal terms.val 0 < poolVal) ∧
      (∀ r, o = some r → decValid r.val ∧ termsTotal terms.val 0 + decVal r.val 0 = poolVal) ⦄ := by
  unfold allocate_loop
  rw [loop]
  dsimp only
  by_cases hlt : i < Slice.len terms
  · have hilt : i.val < terms.val.length := by scalar_tac
    have hbody_wp : allocate_loop.body terms balance i ⦃ cf =>
        (cf = done none ∧ ¬ (termsAllValid terms.val 0 ∧ termsTotal terms.val 0 < poolVal)) ∨
        (∃ rest i2, cf = cont (rest, i2) ∧
          i2.val = i.val + 1 ∧ decValid rest.val ∧
          (termsAllValid terms.val 0 ↔ termsAllValid terms.val i2.val) ∧
          termsTotal terms.val 0 + decVal rest.val 0 = poolVal + termsTotal terms.val i2.val) ⦄ := by
      unfold allocate_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec terms i hilt); intro v hv
      apply WP.spec_bind (debit_wp balance v hbal); intro o ⟨hiff, hval⟩
      cases o with
      | none =>
        rw [WP.spec_ok]
        left
        refine ⟨rfl, fun ⟨hall, htot_lt⟩ => ?_⟩
        have havi := hav.mp hall
        rw [termsAllValid_step terms.val hilt] at havi
        rw [termsTotal_step terms.val hilt] at htot
        have hlt_bal : decVal v.val 0 < decVal balance.val 0 := by
          rw [hv]; omega
        have hbad : (none : Option (Array Std.U8 60#usize)).isSome = true :=
          hiff.mpr ⟨by rw [hv]; exact havi.1, hlt_bal⟩
        cases hbad
      | some rest =>
        obtain ⟨hrest_valid, hrest_eq⟩ := hval rest rfl
        have hi2_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have h1 : (1#usize : Std.Usize).val = 1 := by decide
          have hlen_le : terms.val.length ≤ Usize.max := by scalar_tac
          omega
        apply WP.spec_bind (Usize.add_spec hi2_ok); intro i2 hi2
        rw [WP.spec_ok]
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hi2_val : i2.val = i.val + 1 := by omega
        have hv_valid : decValid v.val := (hiff.mp rfl).1
        right
        refine ⟨rest, i2, rfl, hi2_val, hrest_valid, ?_, ?_⟩
        · rw [hav, termsAllValid_step terms.val hilt, hi2_val]
          have : decValid (terms.val[i.val]'hilt).val := by rw [← hv]; exact hv_valid
          exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩
        · rw [hi2_val]
          rw [termsTotal_step terms.val hilt] at htot
          rw [hv] at hrest_eq
          omega
    apply WP.spec_bind hbody_wp; intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨rest, i2, rfl, hi2_val, hrest_valid, hav2, htot2⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun h => absurd h hnot⟩, by simp⟩
    · have hdec : terms.val.length - i2.val < terms.val.length - i.val := by omega
      have ih := alloc_loop_wp_gen terms poolVal rest i2 (by omega) hrest_valid hav2 htot2
      unfold allocate_loop at ih
      exact ih
  · have hieq : i.val = terms.val.length := by scalar_tac
    have hdone : allocate_loop.body terms balance i = ok (done (some balance)) := by
      unfold allocate_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hieq, termsTotal_ge terms.val (le_refl _), add_zero] at htot
    have hall_true : termsAllValid terms.val 0 := hav.mpr (termsAllValid_ge terms.val (by omega))
    have hbal_pos : 0 < decVal balance.val 0 := hbal.2
    refine ⟨⟨fun _ => ⟨hall_true, by omega⟩, fun _ => rfl⟩, fun r hr => ?_⟩
    cases hr
    exact ⟨hbal, htot⟩
termination_by terms.val.length - i.val

private theorem allocate_from_loop_eq_allocate_loop
    (terms : Slice (alloc.vec.Vec Std.U8)) (balance : Array Std.U8 60#usize) (i : Std.Usize) :
    allocate_from_loop terms balance i = allocate_loop terms balance i := by
  rfl

/-- Exact bidirectional specification of `exact_budget::allocate` (default `.005` pool). -/
theorem s5_allocate_spec (terms : Slice (alloc.vec.Vec Std.U8)) :
    ∃ o, allocate terms = ok o ∧
      (o.isSome ↔ termsAllValid terms.val 0 ∧ termsTotal terms.val 0 < poolNat) ∧
      (∀ r, o = some r → decValid r.val ∧ termsTotal terms.val 0 + decVal r.val 0 = poolNat) :=
  wp_to_exists (by
    unfold allocate
    apply WP.spec_bind initial_wp; intro balance ⟨hbal_valid, hbal_val⟩
    have h0 : (0#usize : Std.Usize).val = 0 := by decide
    exact alloc_loop_wp_gen terms poolNat balance 0#usize (by omega) hbal_valid
      (by rw [h0]) (by rw [h0, hbal_val]; omega))

/-- Exact bidirectional specification of `exact_budget::allocate_from` (arbitrary verified pool). -/
theorem s5_allocate_from_spec (pool_digits : Array Std.U8 60#usize)
    (terms : Slice (alloc.vec.Vec Std.U8)) :
    ∃ o, allocate_from pool_digits terms = ok o ∧
      (o.isSome ↔ decValid pool_digits.val ∧ termsAllValid terms.val 0 ∧
        termsTotal terms.val 0 < decVal pool_digits.val 0) ∧
      (∀ r, o = some r → decValid r.val ∧
        termsTotal terms.val 0 + decVal r.val 0 = decVal pool_digits.val 0) :=
  wp_to_exists (by
    unfold allocate_from
    have hcp : check_pool pool_digits ⦃ okb => okb = true ↔ decValid pool_digits.val ⦄ := by
      obtain ⟨okb, hok, hiff⟩ := s5_check_pool_iff pool_digits
      rw [hok, WP.spec_ok]; exact hiff
    apply WP.spec_bind hcp; intro okb hokb
    cases okb with
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨⟨by simp, fun ⟨hv, _, _⟩ => absurd (hokb.mpr hv) (by simp)⟩, by simp⟩
    | true =>
      simp only [ite_true]
      rw [allocate_from_loop_eq_allocate_loop]
      have hpv : decValid pool_digits.val := hokb.mp rfl
      have h0 : (0#usize : Std.Usize).val = 0 := by decide
      have hloop := alloc_loop_wp_gen terms (decVal pool_digits.val 0) pool_digits 0#usize
        (by omega) hpv (by rw [h0]) (by rw [h0]; omega)
      refine WP.spec_mono hloop fun o ⟨hiff, hval⟩ => ?_
      exact ⟨⟨fun hs => ⟨hpv, (hiff.mp hs).1, (hiff.mp hs).2⟩, fun ⟨_, ha, hlt⟩ => hiff.mpr ⟨ha, hlt⟩⟩, hval⟩)

-- ============================================================================
-- 5. Exact Rational (`ℚ`) Error-Pool Conservation & Refusal Corollaries
-- ============================================================================

/-- Exact rational error-pool conservation for `exact_budget::allocate`:
    `total_charge / 10^60 + residual / 10^60 = 1/200 (= 0.005)`, with strictly positive residual
    and non-negative charge! -/
theorem s5_allocate_rat_conservation (terms : Slice (alloc.vec.Vec Std.U8))
    (r : Array Std.U8 60#usize) (h : allocate terms = ok (some r)) :
    toRat60 (termsTotal terms.val 0) + toRat60 (decVal r.val 0) = (1 : ℚ) / 200 ∧
    0 < toRat60 (decVal r.val 0) ∧
    0 ≤ toRat60 (termsTotal terms.val 0) := by
  obtain ⟨o, ho, _, hval⟩ := s5_allocate_spec terms
  have heq : o = some r := Result.ok_injective (ho.symm.trans h)
  obtain ⟨hr_valid, hsum⟩ := hval r heq
  unfold toRat60
  have hden_pos : (0 : ℚ) < (10 : ℚ) ^ 60 := by positivity
  have hpool : (poolNat : ℚ) / (10 : ℚ) ^ 60 = (1 : ℚ) / 200 := by
    unfold poolNat decRadix
    norm_num
  have hsum_q : ((termsTotal terms.val 0 : ℚ) + (decVal r.val 0 : ℚ)) = (poolNat : ℚ) := by
    exact_mod_cast hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [← add_div, hsum_q, hpool]
  · have hr_pos : (0 : ℚ) < (decVal r.val 0 : ℚ) := by exact_mod_cast hr_valid.2
    exact div_pos hr_pos hden_pos
  · positivity

/-- Exact rational error-pool conservation for `exact_budget::allocate_from`:
    `total_charge / 10^60 + residual / 10^60 = pool / 10^60` with strictly positive residual. -/
theorem s5_allocate_from_rat_conservation (pool_digits : Array Std.U8 60#usize)
    (terms : Slice (alloc.vec.Vec Std.U8)) (r : Array Std.U8 60#usize)
    (h : allocate_from pool_digits terms = ok (some r)) :
    toRat60 (termsTotal terms.val 0) + toRat60 (decVal r.val 0) = toRat60 (decVal pool_digits.val 0) ∧
    0 < toRat60 (decVal r.val 0) ∧
    0 ≤ toRat60 (termsTotal terms.val 0) := by
  obtain ⟨o, ho, _, hval⟩ := s5_allocate_from_spec pool_digits terms
  have heq : o = some r := Result.ok_injective (ho.symm.trans h)
  obtain ⟨hr_valid, hsum⟩ := hval r heq
  unfold toRat60
  have hden_pos : (0 : ℚ) < (10 : ℚ) ^ 60 := by positivity
  have hsum_q : ((termsTotal terms.val 0 : ℚ) + (decVal r.val 0 : ℚ)) = (decVal pool_digits.val 0 : ℚ) := by
    exact_mod_cast hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [← add_div, hsum_q]
  · have hr_pos : (0 : ℚ) < (decVal r.val 0 : ℚ) := by exact_mod_cast hr_valid.2
    exact div_pos hr_pos hden_pos
  · positivity

/-- `exact_budget::allocate` strictly refuses exact pool exhaustion (`total = 0.005`) and overdraw (`total > 0.005`). -/
theorem s5_allocate_refuses_exhaustion_or_overdraw (terms : Slice (alloc.vec.Vec Std.U8))
    (hge : poolNat ≤ termsTotal terms.val 0) :
    allocate terms = ok none := by
  obtain ⟨o, ho, hiff, _⟩ := s5_allocate_spec terms
  cases o with
  | none => exact ho
  | some r =>
    exfalso
    have hlt := (hiff.mp rfl).2
    omega

end ForShor2.ExactBudgetBridge
