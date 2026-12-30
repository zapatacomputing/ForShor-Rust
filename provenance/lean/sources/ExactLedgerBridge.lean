import ExactLedgerCore
import Mathlib.Tactic

open Aeneas Aeneas.Std Result ControlFlow exact_ledger

namespace ForShor2.ExactLedgerBridge

/-- Big-endian decimal value of a digit list (`decVal [d0, d1, …] = d0·10^(n-1) + …`). -/
def decVal (l : List Std.U8) : ℕ := l.foldl (fun a d => 10 * a + d.val) 0

/-- Every column is a decimal digit. -/
def DigitsOk (l : List Std.U8) : Prop := ∀ d ∈ l, d.val ≤ 9

/-- `⌈v / 2⌉`, the single rounding of a half-diamond item under the half-delta pool. -/
def halfUp (v : ℕ) : ℕ := (v + 1) / 2

/-- Pool value in units of 10^-60: `HalfDelta` is delta/2 = 5·10^57, `Delta` is 10^58. -/
def poolValue : Pool → ℕ
  | .HalfDelta => 5 * 10 ^ 57
  | .Delta => 10 ^ 58

/-- True exactly for a half-diamond item under the half-delta pool. -/
def weighsHalf : exact_ledger.Unit → Pool → Prop
  | .HalfDiamond, .HalfDelta => True
  | _, _ => False

/-- What one item contributes to the ledger total under `p`. -/
noncomputable def itemUnits (it : LedgerItem) (p : Pool) : ℕ := by
  classical
  exact if weighsHalf it.unit p then halfUp (decVal it.units.val) else decVal it.units.val

/-- The exact weighted ledger sum (an unbounded natural number). -/
noncomputable def ledgerSum (items : List LedgerItem) (p : Pool) : ℕ :=
  (items.map (itemUnits · p)).sum

/-- Every item's units are decimal digits. -/
def AllDigits (items : List LedgerItem) : Prop := ∀ it ∈ items, DigitsOk it.units.val

/-- `weighted_total` returns the exact weighted sum, or `none` exactly when an item is not
sixty decimal digits or the sum reaches one (10^60). -/
def WeightedTotalSpec : Prop :=
  ∀ (items : Slice LedgerItem) (p : Pool),
    ∃ r, weighted_total items p = ok r ∧
      (r.isSome = true ↔ AllDigits items.val ∧ ledgerSum items.val p < 10 ^ 60) ∧
      ∀ t, r = some t → DigitsOk t.val ∧ decVal t.val = ledgerSum items.val p

/-- `accept` is the strict comparison with the pool: a total equal to the pool is refused. -/
def AcceptSpec : Prop :=
  ∀ (total : Array Std.U8 60#usize) (p : Pool),
    ∃ b, accept total p = ok b ∧
      (b = true ↔ DigitsOk total.val ∧ decVal total.val < poolValue p)

/-- The decision on a ledger: accepted iff every item is digits and the exact weighted sum is
strictly below the pool; a `none` total is only possible when the sum is at least 10^60 (or an
item is not digits), and is then refused. -/
def LedgerKernelEqSpec : Prop :=
  WeightedTotalSpec ∧ AcceptSpec ∧
  (∀ (p : Pool), ∃ d, pool_digits p = ok d ∧ DigitsOk d.val ∧ decVal d.val = poolValue p) ∧
  (∀ (items : Slice LedgerItem) (p : Pool) (t : Array Std.U8 60#usize),
    weighted_total items p = ok (some t) →
      ∃ b, accept t p = ok b ∧
        (b = true ↔ AllDigits items.val ∧ ledgerSum items.val p < poolValue p)) ∧
  (∀ (items : Slice LedgerItem) (p : Pool),
    weighted_total items p = ok none →
      ¬ (AllDigits items.val ∧ ledgerSum items.val p < 10 ^ 60))

-- ============================================================================
-- Node 1: WP helper and Prefix / Suffix / `decVal` / `DigitsOk` bridge
-- ============================================================================

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem arr_len (d : Array Std.U8 60#usize) : d.val.length = 60 := by
  simp [d.property]

/-- Safe digit value at index `i` of a `List Std.U8`. -/
def u8At (d : List Std.U8) (i : ℕ) : ℕ :=
  if h : i < d.length then (d[i]'h).val else 0

theorem u8At_eq {d : List Std.U8} {i : ℕ} (h : i < d.length) :
    u8At d i = (d[i]'h).val :=
  dite_eq_left h

theorem u8At_set {d : List Std.U8} {k : ℕ} {x : Std.U8} (hk : k < d.length) (j : ℕ) :
    u8At (d.set k x) j = if j = k then x.val else u8At d j := by
  unfold u8At
  by_cases hj : j < d.length
  · have hj' : j < (d.set k x).length := by simpa [List.length_set] using hj
    rw [dite_eq_left hj', dite_eq_left hj, List.getElem_set]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · have hj' : ¬ j < (d.set k x).length := by simpa [List.length_set] using hj
    rw [dite_eq_right hj', dite_eq_right hj]
    have : j ≠ k := by omega
    simp [this]

/-- Big-endian prefix value of the first `i` digits of `d`. -/
def pfx (d : List Std.U8) : ℕ → ℕ
  | 0 => 0
  | (i + 1) => 10 * pfx d i + u8At d i

theorem pfx_set_of_le {d : List Std.U8} {k : ℕ} {x : Std.U8} (hk : k < d.length) :
    ∀ m, m ≤ k → pfx (d.set k x) m = pfx d m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ n ih =>
    intro hm
    have hn : n ≤ k := by omega
    have hne : n ≠ k := by omega
    simp only [pfx, ih hn, u8At_set hk n, ite_eq_right hne]

/-- Big-endian 60-digit suffix value `∑_{j=i}^{59} d[j] * 10^(59 - j)`. -/
def sfx (d : List Std.U8) (i : ℕ) : ℕ :=
  if i < 60 ∧ d.length = 60 then
    u8At d i * 10 ^ (59 - i) + sfx d (i + 1)
  else 0
termination_by 60 - i

theorem sfx_ge_60 (d : List Std.U8) {i : ℕ} (hi : 60 ≤ i) : sfx d i = 0 := by
  rw [sfx]
  have hnot : ¬ (i < 60 ∧ d.length = 60) := by omega
  rw [ite_eq_right hnot]

theorem sfx_step (d : List Std.U8) {i : ℕ} (hi : i < 60) (hlen : d.length = 60) :
    sfx d i = u8At d i * 10 ^ (59 - i) + sfx d (i + 1) := by
  rw [sfx, ite_eq_left ⟨hi, hlen⟩]

theorem sfx_suffix_agrees (a b : List Std.U8) (ha : a.length = 60) (hb : b.length = 60)
    (i : ℕ) (hi : i ≤ 60) (hag : ∀ j, i ≤ j → j < 60 → u8At a j = u8At b j) :
    sfx a i = sfx b i := by
  by_cases hlt : i < 60
  · rw [sfx_step a hlt ha, sfx_step b hlt hb, hag i (le_refl _) hlt]
    have ih := sfx_suffix_agrees a b ha hb (i + 1) (by omega)
      (fun j hj1 hj2 => hag j (by omega) hj2)
    rw [ih]
  · have heq : i = 60 := by omega
    rw [heq, sfx_ge_60 a (le_refl _), sfx_ge_60 b (le_refl _)]
termination_by 60 - i

theorem sfx_zero_suffix (d : List Std.U8) (hd : d.length = 60)
    (i : ℕ) (hi : i ≤ 60) (hz : ∀ j, i ≤ j → j < 60 → u8At d j = 0) :
    sfx d i = 0 := by
  by_cases hlt : i < 60
  · rw [sfx_step d hlt hd, hz i (le_refl _) hlt, zero_mul, zero_add]
    exact sfx_zero_suffix d hd (i + 1) (by omega) (fun j hj1 hj2 => hz j (by omega) hj2)
  · exact sfx_ge_60 d (by omega)
termination_by 60 - i

theorem sfx_lt_pow (d : List Std.U8) (hd : d.length = 60)
    (i : ℕ) (hi : i ≤ 60) (hdig : ∀ j, i ≤ j → j < 60 → u8At d j ≤ 9) :
    sfx d i < 10 ^ (60 - i) := by
  by_cases hlt : i < 60
  · rw [sfx_step d hlt hd]
    have ih := sfx_lt_pow d hd (i + 1) (by omega) (fun j hj1 hj2 => hdig j (by omega) hj2)
    have hdi : u8At d i ≤ 9 := hdig i (le_refl _) hlt
    have hsub : 60 - i = (59 - i) + 1 := by omega
    have hsub2 : 60 - (i + 1) = 59 - i := by omega
    rw [hsub2] at ih
    rw [hsub, pow_succ']
    nlinarith
  · rw [sfx_ge_60 d (by omega)]
    positivity
termination_by 60 - i

private theorem foldl_from (d : List Std.U8) :
    ∀ (l2 l1 : List Std.U8) (a : ℕ),
      d = l1 ++ l2 →
      a = pfx d l1.length →
      l2.foldl (fun acc (x : Std.U8) => 10 * acc + x.val) a = pfx d d.length
  | [], l1, a, hd, ha => by
    rw [List.append_nil] at hd
    subst hd
    exact ha
  | x :: tl, l1, a, hd, ha => by
    have hlen : l1.length < d.length := by
      rw [hd, List.length_append, List.length_cons]
      omega
    have hat : u8At d l1.length = x.val := by
      rw [u8At_eq hlen]
      have hget : d[l1.length]'hlen = x := by
        subst hd
        simp
      rw [hget]
    have hd' : d = (l1 ++ [x]) ++ tl := by
      rw [List.append_assoc, List.singleton_append]
      exact hd
    have ha' : 10 * a + x.val = pfx d (l1 ++ [x]).length := by
      rw [List.length_append, List.length_singleton, pfx, ← ha, hat]
    exact foldl_from d tl (l1 ++ [x]) (10 * a + x.val) hd' ha'

theorem decVal_eq_pfx (d : List Std.U8) : decVal d = pfx d d.length :=
  foldl_from d d [] 0 rfl rfl

theorem pfx_sfx_split (d : List Std.U8) (hd : d.length = 60) (i : ℕ) (hi : i ≤ 60) :
    pfx d i * 10 ^ (60 - i) + sfx d i = pfx d 60 := by
  by_cases hlt : i < 60
  · rw [sfx_step d hlt hd]
    have ih := pfx_sfx_split d hd (i + 1) (by omega)
    have hsub : 60 - i = (59 - i) + 1 := by omega
    have hsub2 : 60 - (i + 1) = 59 - i := by omega
    have hpfx : pfx d (i + 1) = 10 * pfx d i + u8At d i := rfl
    rw [hsub2, hpfx] at ih
    rw [hsub, pow_succ']
    linarith
  · have heq : i = 60 := by omega
    rw [heq, sfx_ge_60 d (le_refl _)]
    ring
termination_by 60 - i

theorem sfx_zero_eq_decVal (d : List Std.U8) (hd : d.length = 60) :
    sfx d 0 = decVal d := by
  have h := pfx_sfx_split d hd 0 (by omega)
  have hp0 : pfx d 0 = 0 := rfl
  rw [hp0, zero_mul, zero_add] at h
  rw [h, decVal_eq_pfx, hd]

theorem pfx_60_eq_decVal (d : List Std.U8) (hd : d.length = 60) :
    pfx d 60 = decVal d := by
  rw [decVal_eq_pfx, hd]

theorem digitsOk_iff_u8At (d : List Std.U8) (hd : d.length = 60) :
    DigitsOk d ↔ ∀ j < 60, u8At d j ≤ 9 := by
  constructor
  · intro h j hj
    rw [u8At_eq (by omega)]
    exact h _ (List.getElem_mem _)
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hj60 : j < 60 := by omega
    have := h j hj60
    rwa [u8At_eq hj] at this

theorem decVal_lt_pow60 (d : List Std.U8) (hd : d.length = 60) (hdig : DigitsOk d) :
    decVal d < 10 ^ 60 := by
  rw [← sfx_zero_eq_decVal d hd]
  have h := sfx_lt_pow d hd 0 (by omega) (fun j _ hj => (digitsOk_iff_u8At d hd).mp hdig j hj)
  simpa using h

theorem u8At_repeat_zero (j : ℕ) :
    u8At (Array.repeat 60#usize 0#u8).val j = 0 := by
  by_cases hj : j < 60
  · rw [u8At_eq (by rw [arr_len]; exact hj)]
    have hrep : (Array.repeat 60#usize 0#u8).val = List.replicate 60 0#u8 := by
      have h60 : (60#usize : Std.Usize).val = 60 := by decide
      rw [Array.repeat_val, h60]
    simp only [hrep, List.getElem_replicate]
    decide
  · unfold u8At
    rw [dite_eq_right (by rw [arr_len]; omega)]

theorem pfx_repeat_zero (m : ℕ) :
    pfx (Array.repeat 60#usize 0#u8).val m = 0 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [pfx, ih, u8At_repeat_zero]

theorem digitsOk_repeat_zero : DigitsOk (Array.repeat 60#usize 0#u8).val := by
  rw [digitsOk_iff_u8At _ (arr_len _)]
  intro j _
  rw [u8At_repeat_zero]
  omega

theorem decVal_repeat_zero : decVal (Array.repeat 60#usize 0#u8).val = 0 := by
  rw [← pfx_60_eq_decVal _ (arr_len _), pfx_repeat_zero]

-- ============================================================================
-- Node 2: `checked` and `below`
-- ============================================================================

private theorem checked_body_wp (d : Array Std.U8 60#usize) (i : Std.Usize)
    (hi_lt : i < 60#usize)
    (hdig : ∀ j, j < i.val → u8At d.val j ≤ 9) :
    checked_loop.body d i ⦃ cf =>
      (cf = done false ∧ ¬ DigitsOk d.val) ∨
      (∃ i2, cf = cont i2 ∧ i2.val = i.val + 1 ∧
        ∀ j, j < i2.val → u8At d.val j ≤ 9) ⦄ := by
  unfold checked_loop.body
  rw [ite_eq_left hi_lt]
  have hiv : i.val < 60 := by scalar_tac
  have hlen : i.val < d.length := by
    have : d.length = d.val.length := rfl
    rw [this, arr_len d]; exact hiv
  apply WP.spec_bind (Array.index_usize_spec d i hlen); intro x hx
  have hxv : x.val = u8At d.val i.val := by
    rw [u8At_eq (by rw [arr_len d]; exact hiv)]
    exact congrArg UScalar.val hx
  by_cases hgt : x > 9#u8
  · rw [ite_eq_left hgt, WP.spec_ok]
    left
    refine ⟨rfl, fun hok => ?_⟩
    have hle := (digitsOk_iff_u8At d.val (arr_len d)).mp hok i.val hiv
    have : 9 < x.val := by scalar_tac
    omega
  · rw [ite_eq_right hgt]
    have hx9 : x.val ≤ 9 := by scalar_tac
    have hadd_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
    apply WP.spec_bind (Usize.add_spec hadd_ok); intro i2 hi2
    rw [WP.spec_ok]
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    have hi2v : i2.val = i.val + 1 := by omega
    right
    refine ⟨i2, rfl, hi2v, fun j hj => ?_⟩
    by_cases hje : j = i.val
    · rw [hje, ← hxv]; exact hx9
    · exact hdig j (by omega)

private theorem checked_loop_wp (d : Array Std.U8 60#usize) (i : Std.Usize)
    (hi : i.val ≤ 60)
    (hdig : ∀ j, j < i.val → u8At d.val j ≤ 9) :
    checked_loop d i ⦃ b => b = true ↔ DigitsOk d.val ⦄ := by
  unfold checked_loop
  rw [loop]
  by_cases hlt : i < 60#usize
  · apply WP.spec_bind (checked_body_wp d i hlt hdig); intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨i2, rfl, hi2v, hdig2⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun h => absurd h hnot⟩
    · have hiv : i.val < 60 := by scalar_tac
      have hdec : 60 - i2.val < 60 - i.val := by omega
      have ih := checked_loop_wp d i2 (by omega) hdig2
      unfold checked_loop at ih
      exact ih
  · have hi60 : i.val = 60 := by scalar_tac
    have hdone : checked_loop.body d i = ok (done true) := by
      unfold checked_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hi60] at hdig
    exact ⟨fun _ => (digitsOk_iff_u8At d.val (arr_len d)).mpr hdig, fun _ => rfl⟩
termination_by 60 - i.val

theorem checked_wp (d : Array Std.U8 60#usize) :
    checked d ⦃ b => b = true ↔ DigitsOk d.val ⦄ := by
  unfold checked
  have h0 : (0#usize : Std.Usize).val = 0 := by decide
  exact checked_loop_wp d 0#usize (by omega) (by intro j hj; rw [h0] at hj; omega)

private theorem below_body_wp (a b : Array Std.U8 60#usize) (i : Std.Usize) (lt : Bool)
    (ha : DigitsOk a.val) (hb : DigitsOk b.val)
    (hi_pos : i > 0#usize) (hi_le : i.val ≤ 60)
    (hlt_inv : lt = true ↔ sfx a.val i.val < sfx b.val i.val) :
    below_loop.body a b i lt ⦃ cf =>
      ∃ i1 lt1, cf = cont (i1, lt1) ∧ i1.val + 1 = i.val ∧
        (lt1 = true ↔ sfx a.val i1.val < sfx b.val i1.val) ⦄ := by
  unfold below_loop.body
  rw [ite_eq_left hi_pos]
  have hiv : 0 < i.val := by scalar_tac
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  apply WP.spec_bind (Usize.sub_spec (show (1#usize : Std.Usize).val ≤ i.val by omega)); intro i1 hi1
  have hi1v : i1.val + 1 = i.val := by omega
  have hlena : i1.val < a.length := by
    have : a.length = a.val.length := rfl
    rw [this, arr_len a]; omega
  have hlenb : i1.val < b.length := by
    have : b.length = b.val.length := rfl
    rw [this, arr_len b]; omega
  apply WP.spec_bind (Array.index_usize_spec a i1 hlena); intro x hx
  apply WP.spec_bind (Array.index_usize_spec b i1 hlenb); intro y hy
  have hxv : x.val = u8At a.val i1.val := by
    rw [u8At_eq (by rw [arr_len a]; omega)]
    exact congrArg UScalar.val hx
  have hyv : y.val = u8At b.val i1.val := by
    rw [u8At_eq (by rw [arr_len b]; omega)]
    exact congrArg UScalar.val hy
  have hstep_a : sfx a.val i1.val = x.val * 10 ^ (59 - i1.val) + sfx a.val i.val := by
    rw [sfx_step a.val (by omega) (arr_len a), hi1v, hxv]
  have hstep_b : sfx b.val i1.val = y.val * 10 ^ (59 - i1.val) + sfx b.val i.val := by
    rw [sfx_step b.val (by omega) (arr_len b), hi1v, hyv]
  have hsa_lt : sfx a.val i.val < 10 ^ (59 - i1.val) := by
    have h := sfx_lt_pow a.val (arr_len a) i.val hi_le
      (fun j _ hj => (digitsOk_iff_u8At a.val (arr_len a)).mp ha j hj)
    have he : 60 - i.val = 59 - i1.val := by omega
    rwa [he] at h
  have hsb_lt : sfx b.val i.val < 10 ^ (59 - i1.val) := by
    have h := sfx_lt_pow b.val (arr_len b) i.val hi_le
      (fun j _ hj => (digitsOk_iff_u8At b.val (arr_len b)).mp hb j hj)
    have he : 60 - i.val = 59 - i1.val := by omega
    rwa [he] at h
  by_cases hxy : x < y
  · rw [ite_eq_left hxy, WP.spec_ok]
    have hxylt : x.val < y.val := by scalar_tac
    refine ⟨i1, true, rfl, hi1v, ⟨fun _ => ?_, fun _ => rfl⟩⟩
    rw [hstep_a, hstep_b]
    have hle : (x.val + 1) * 10 ^ (59 - i1.val) ≤ y.val * 10 ^ (59 - i1.val) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · rw [ite_eq_right hxy]
    by_cases hyx : x > y
    · rw [ite_eq_left hyx, WP.spec_ok]
      have hyxlt : y.val < x.val := by scalar_tac
      refine ⟨i1, false, rfl, hi1v, ⟨by simp, fun hlt' => ?_⟩⟩
      exfalso
      rw [hstep_a, hstep_b] at hlt'
      have hle : (y.val + 1) * 10 ^ (59 - i1.val) ≤ x.val * 10 ^ (59 - i1.val) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · rw [ite_eq_right hyx, WP.spec_ok]
      have hxyeq : x.val = y.val := by scalar_tac
      refine ⟨i1, lt, rfl, hi1v, ?_⟩
      rw [hlt_inv, hstep_a, hstep_b, hxyeq]
      omega

private theorem below_loop_wp (a b : Array Std.U8 60#usize) (i : Std.Usize) (lt : Bool)
    (ha : DigitsOk a.val) (hb : DigitsOk b.val)
    (hi_le : i.val ≤ 60)
    (hlt_inv : lt = true ↔ sfx a.val i.val < sfx b.val i.val) :
    below_loop a b i lt ⦃ r => r = true ↔ decVal a.val < decVal b.val ⦄ := by
  unfold below_loop
  rw [loop]
  dsimp only
  by_cases hgt : i > 0#usize
  · apply WP.spec_bind (below_body_wp a b i lt ha hb hgt hi_le hlt_inv); intro cf hcf
    rcases hcf with ⟨i1, lt1, rfl, hi1v, hlt1⟩
    have hdec : i1.val < i.val := by omega
    have ih := below_loop_wp a b i1 lt1 ha hb (by omega) hlt1
    unfold below_loop at ih
    exact ih
  · have hi0 : i.val = 0 := by scalar_tac
    have hdone : below_loop.body a b i lt = ok (done lt) := by
      unfold below_loop.body; rw [ite_eq_right hgt]
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hi0, sfx_zero_eq_decVal a.val (arr_len a), sfx_zero_eq_decVal b.val (arr_len b)] at hlt_inv
    exact hlt_inv
termination_by i.val

theorem below_wp (a b : Array Std.U8 60#usize) :
    below a b ⦃ r => r = true ↔ DigitsOk a.val ∧ DigitsOk b.val ∧ decVal a.val < decVal b.val ⦄ := by
  unfold below
  apply WP.spec_bind (checked_wp a); intro b1 hb1
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨by simp, fun ⟨ha, _, _⟩ => absurd (hb1.mpr ha) (by simp)⟩
  | true =>
    simp only [ite_true]
    have ha : DigitsOk a.val := hb1.mp rfl
    apply WP.spec_bind (checked_wp b); intro b2 hb2
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨by simp, fun ⟨_, hb, _⟩ => absurd (hb2.mpr hb) (by simp)⟩
    | true =>
      simp only [ite_true]
      have hb : DigitsOk b.val := hb2.mp rfl
      have h60 : (60#usize : Std.Usize).val = 60 := by decide
      have hloop := below_loop_wp a b 60#usize false ha hb (by omega)
        (by rw [h60, sfx_ge_60 a.val (le_refl _), sfx_ge_60 b.val (le_refl _)]; simp)
      refine WP.spec_mono hloop fun r hr => ?_
      exact ⟨fun h => ⟨ha, hb, hr.mp h⟩, fun ⟨_, _, hlt⟩ => hr.mpr hlt⟩

-- ============================================================================
-- Node 3: `pool_digits` and `accept` (`AcceptSpec`)
-- ============================================================================

theorem pool_digits_wp (p : Pool) :
    pool_digits p ⦃ d => DigitsOk d.val ∧ decVal d.val = poolValue p ⦄ := by
  unfold pool_digits
  have h60 : (60#usize : Std.Usize).val = 60 := by decide
  cases p with
  | HalfDelta =>
    have h2 : (2#usize : Std.Usize).val = 2 := by decide
    have h5u : (5#u8 : Std.U8).val = 5 := by decide
    have h2lt : (2#usize : Std.Usize).val < (Array.repeat 60#usize 0#u8).length := by
      simp [Array.repeat_val, h2, h60]
    refine WP.spec_mono (Array.update_spec (Array.repeat 60#usize 0#u8) 2#usize 5#u8 h2lt) ?_
    intro d hd
    subst hd
    have hlen := arr_len ((Array.repeat 60#usize 0#u8).set 2#usize 5#u8)
    have hat : ∀ j < 60, u8At ((Array.repeat 60#usize 0#u8).set 2#usize 5#u8).val j =
        if j = 2 then 5 else 0 := by
      intro j hj
      rw [Array.set_val_eq, u8At_set (by rw [arr_len]; omega), h2, h5u, u8At_repeat_zero]
    refine ⟨(digitsOk_iff_u8At _ hlen).mpr (fun j hj => by rw [hat j hj]; split_ifs <;> omega), ?_⟩
    rw [← sfx_zero_eq_decVal _ hlen,
        sfx_step _ (by omega) hlen, sfx_step _ (by omega) hlen, sfx_step _ (by omega) hlen]
    have hz3 : sfx ((Array.repeat 60#usize 0#u8).set 2#usize 5#u8).val 3 = 0 := by
      apply sfx_zero_suffix _ hlen 3 (by omega)
      intro j hj1 hj2; rw [hat j hj2, ite_eq_right (by omega)]
    rw [hz3, hat 0 (by omega), hat 1 (by omega), hat 2 (by omega)]
    simp [poolValue]
  | Delta =>
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    have h1u : (1#u8 : Std.U8).val = 1 := by decide
    have h1lt : (1#usize : Std.Usize).val < (Array.repeat 60#usize 0#u8).length := by
      simp [Array.repeat_val, h1, h60]
    refine WP.spec_mono (Array.update_spec (Array.repeat 60#usize 0#u8) 1#usize 1#u8 h1lt) ?_
    intro d hd
    subst hd
    have hlen := arr_len ((Array.repeat 60#usize 0#u8).set 1#usize 1#u8)
    have hat : ∀ j < 60, u8At ((Array.repeat 60#usize 0#u8).set 1#usize 1#u8).val j =
        if j = 1 then 1 else 0 := by
      intro j hj
      rw [Array.set_val_eq, u8At_set (by rw [arr_len]; omega), h1, h1u, u8At_repeat_zero]
    refine ⟨(digitsOk_iff_u8At _ hlen).mpr (fun j hj => by rw [hat j hj]; split_ifs <;> omega), ?_⟩
    rw [← sfx_zero_eq_decVal _ hlen,
        sfx_step _ (by omega) hlen, sfx_step _ (by omega) hlen]
    have hz2 : sfx ((Array.repeat 60#usize 0#u8).set 1#usize 1#u8).val 2 = 0 := by
      apply sfx_zero_suffix _ hlen 2 (by omega)
      intro j hj1 hj2; rw [hat j hj2, ite_eq_right (by omega)]
    rw [hz2, hat 0 (by omega), hat 1 (by omega)]
    simp [poolValue]

theorem pool_digits_spec (p : Pool) :
    ∃ d, pool_digits p = ok d ∧ DigitsOk d.val ∧ decVal d.val = poolValue p :=
  wp_to_exists (pool_digits_wp p)

theorem accept_wp (total : Array Std.U8 60#usize) (p : Pool) :
    accept total p ⦃ b => b = true ↔ DigitsOk total.val ∧ decVal total.val < poolValue p ⦄ := by
  unfold accept
  apply WP.spec_bind (pool_digits_wp p); intro pool ⟨hpool_dig, hpool_val⟩
  refine WP.spec_mono (below_wp total pool) fun b hb => ?_
  rw [hb, hpool_val]
  exact ⟨fun ⟨ht, _, hlt⟩ => ⟨ht, hlt⟩, fun ⟨ht, hlt⟩ => ⟨ht, hpool_dig, hlt⟩⟩

theorem accept_spec : AcceptSpec :=
  fun total p => wp_to_exists (accept_wp total p)

-- ============================================================================
-- Node 4: `add60`, `halve`, and `half_ceil60`
-- ============================================================================

private theorem add60_body_wp (a b out : Array Std.U8 60#usize) (i : Std.Usize) (carry : Std.U8)
    (ha : DigitsOk a.val) (hb : DigitsOk b.val)
    (hi_pos : i > 0#usize) (hi_le : i.val ≤ 60) (hcar : carry.val ≤ 1)
    (hodig : ∀ j, i.val ≤ j → j < 60 → u8At out.val j ≤ 9)
    (hcons : carry.val * 10 ^ (60 - i.val) + sfx out.val i.val =
             sfx a.val i.val + sfx b.val i.val) :
    add60_loop.body a b out i carry ⦃ cf =>
      ∃ out1 i1 car1, cf = cont (out1, i1, car1) ∧
        i1.val + 1 = i.val ∧ car1.val ≤ 1 ∧
        (∀ j, i1.val ≤ j → j < 60 → u8At out1.val j ≤ 9) ∧
        car1.val * 10 ^ (60 - i1.val) + sfx out1.val i1.val =
          sfx a.val i1.val + sfx b.val i1.val ⦄ := by
  unfold add60_loop.body
  rw [ite_eq_left hi_pos]
  have hiv : 0 < i.val := by scalar_tac
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  apply WP.spec_bind (Usize.sub_spec (show (1#usize : Std.Usize).val ≤ i.val by omega)); intro i1 hi1
  have hi1v : i1.val + 1 = i.val := by omega
  have hlena : i1.val < a.length := by
    have : a.length = a.val.length := rfl
    rw [this, arr_len a]; omega
  have hlenb : i1.val < b.length := by
    have : b.length = b.val.length := rfl
    rw [this, arr_len b]; omega
  apply WP.spec_bind (Array.index_usize_spec a i1 hlena); intro xa hxa
  apply WP.spec_bind (Array.index_usize_spec b i1 hlenb); intro xb hxb
  have hxav : xa.val = u8At a.val i1.val := by
    rw [u8At_eq (by rw [arr_len a]; omega)]
    exact congrArg UScalar.val hxa
  have hxbv : xb.val = u8At b.val i1.val := by
    rw [u8At_eq (by rw [arr_len b]; omega)]
    exact congrArg UScalar.val hxb
  have hxa9 : xa.val ≤ 9 := by
    rw [hxav]; exact (digitsOk_iff_u8At a.val (arr_len a)).mp ha i1.val (by omega)
  have hxb9 : xb.val ≤ 9 := by
    rw [hxbv]; exact (digitsOk_iff_u8At b.val (arr_len b)).mp hb i1.val (by omega)
  have hmax8 : U8.max = 255 := by scalar_tac
  apply WP.spec_bind (U8.add_spec (show xa.val + xb.val ≤ U8.max by omega)); intro i4 hi4
  apply WP.spec_bind (U8.add_spec (show i4.val + carry.val ≤ U8.max by omega)); intro s hs
  have hsv : s.val = xa.val + xb.val + carry.val := by omega
  have hnext_wp : (if s >= 10#u8 then ok 1#u8 else ok 0#u8) ⦃ next =>
      next.val ≤ 1 ∧ 10 * next.val ≤ s.val ∧ s.val - 10 * next.val ≤ 9 ⦄ := by
    by_cases hge : s >= 10#u8
    · rw [ite_eq_left hge, WP.spec_ok]
      have : 10 ≤ s.val := by scalar_tac
      have h1u : (1#u8 : Std.U8).val = 1 := by decide
      rw [h1u]; omega
    · rw [ite_eq_right hge, WP.spec_ok]
      have : s.val < 10 := by scalar_tac
      have h0u : (0#u8 : Std.U8).val = 0 := by decide
      rw [h0u]; omega
  apply WP.spec_bind hnext_wp; intro next ⟨hnext1, hnext_le, hdig9⟩
  have h10u : (10#u8 : Std.U8).val = 10 := by decide
  apply WP.spec_bind (U8.mul_spec (show (10#u8 : Std.U8).val * next.val ≤ U8.max by rw [h10u]; omega))
  intro i5 hi5
  rw [h10u] at hi5
  apply WP.spec_bind (U8.sub_spec (show i5.val ≤ s.val by omega)); intro digit hdigit
  have hleno : i1.val < out.length := by
    have : out.length = out.val.length := rfl
    rw [this, arr_len out]; omega
  have hleno' : i1.val < out.val.length := by rw [arr_len out]; omega
  apply WP.spec_bind (Array.update_spec out i1 digit hleno); intro a1 ha1
  rw [WP.spec_ok]
  have ha1_at : ∀ j < 60, u8At a1.val j = if j = i1.val then digit.val else u8At out.val j := by
    intro j hj
    rw [ha1, Array.set_val_eq, u8At_set hleno']
  have hsuf : sfx a1.val i.val = sfx out.val i.val := by
    apply sfx_suffix_agrees a1.val out.val (arr_len a1) (arr_len out) i.val hi_le
    intro j hj1 hj2
    rw [ha1_at j hj2, ite_eq_right (by omega)]
  have hstep_o : sfx a1.val i1.val = digit.val * 10 ^ (59 - i1.val) + sfx out.val i.val := by
    rw [sfx_step a1.val (by omega) (arr_len a1), hi1v, hsuf, ha1_at i1.val (by omega), ite_eq_left rfl]
  have hstep_a : sfx a.val i1.val = xa.val * 10 ^ (59 - i1.val) + sfx a.val i.val := by
    rw [sfx_step a.val (by omega) (arr_len a), hi1v, hxav]
  have hstep_b : sfx b.val i1.val = xb.val * 10 ^ (59 - i1.val) + sfx b.val i.val := by
    rw [sfx_step b.val (by omega) (arr_len b), hi1v, hxbv]
  have hpow1 : 10 ^ (60 - i1.val) = 10 * 10 ^ (59 - i1.val) := by
    have : 60 - i1.val = (59 - i1.val) + 1 := by omega
    rw [this, pow_succ']
  have hpow2 : 60 - i.val = 59 - i1.val := by omega
  have hcol : 10 * next.val + digit.val = xa.val + xb.val + carry.val := by omega
  refine ⟨a1, i1, next, rfl, hi1v, hnext1, fun j hj1 hj2 => ?_, ?_⟩
  · rw [ha1_at j hj2]
    by_cases hje : j = i1.val
    · rw [ite_eq_left hje]; omega
    · rw [ite_eq_right hje]; exact hodig j (by omega) hj2
  · rw [hstep_o, hstep_a, hstep_b, hpow1]
    rw [hpow2] at hcons
    have hmul : (10 * next.val + digit.val) * 10 ^ (59 - i1.val) =
        (xa.val + xb.val + carry.val) * 10 ^ (59 - i1.val) := by rw [hcol]
    linarith

private theorem add60_loop_wp (a b out : Array Std.U8 60#usize) (i : Std.Usize) (carry : Std.U8)
    (ha : DigitsOk a.val) (hb : DigitsOk b.val)
    (hi_le : i.val ≤ 60) (hcar : carry.val ≤ 1)
    (hodig : ∀ j, i.val ≤ j → j < 60 → u8At out.val j ≤ 9)
    (hcons : carry.val * 10 ^ (60 - i.val) + sfx out.val i.val =
             sfx a.val i.val + sfx b.val i.val) :
    add60_loop a b out i carry ⦃ res =>
      res.2.val ≤ 1 ∧ DigitsOk res.1.val ∧
      res.2.val * 10 ^ 60 + decVal res.1.val = decVal a.val + decVal b.val ⦄ := by
  unfold add60_loop
  rw [loop]
  dsimp only
  by_cases hgt : i > 0#usize
  · apply WP.spec_bind (add60_body_wp a b out i carry ha hb hgt hi_le hcar hodig hcons)
    intro cf hcf
    rcases hcf with ⟨out1, i1, car1, rfl, hi1v, hcar1, hodig1, hcons1⟩
    have hdec : i1.val < i.val := by omega
    have ih := add60_loop_wp a b out1 i1 car1 ha hb (by omega) hcar1 hodig1 hcons1
    unfold add60_loop at ih
    exact ih
  · have hi0 : i.val = 0 := by scalar_tac
    have hdone : add60_loop.body a b out i carry = ok (done (out, carry)) := by
      unfold add60_loop.body; rw [ite_eq_right hgt]
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hi0, Nat.sub_zero, sfx_zero_eq_decVal out.val (arr_len out),
        sfx_zero_eq_decVal a.val (arr_len a), sfx_zero_eq_decVal b.val (arr_len b)] at hcons
    rw [hi0] at hodig
    exact ⟨hcar, (digitsOk_iff_u8At out.val (arr_len out)).mpr (fun j hj => hodig j (Nat.zero_le _) hj), hcons⟩
termination_by i.val

theorem add60_wp (a b : Array Std.U8 60#usize) (ha : DigitsOk a.val) (hb : DigitsOk b.val) :
    add60 a b ⦃ o =>
      (o.isSome = true ↔ decVal a.val + decVal b.val < 10 ^ 60) ∧
      ∀ out1, o = some out1 → DigitsOk out1.val ∧ decVal out1.val = decVal a.val + decVal b.val ⦄ := by
  unfold add60
  have h60 : (60#usize : Std.Usize).val = 60 := by decide
  have h0u : (0#u8 : Std.U8).val = 0 := by decide
  have hloop := add60_loop_wp a b (Array.repeat 60#usize 0#u8) 60#usize 0#u8 ha hb
    (by omega) (by omega)
    (fun j hj1 hj2 => by omega)
    (by rw [h60, h0u, sfx_ge_60 _ (le_refl _), sfx_ge_60 _ (le_refl _), sfx_ge_60 _ (le_refl _)]; simp)
  apply WP.spec_bind hloop; intro ⟨out1, carry⟩ ⟨hcar1, hodig, hcons⟩
  change carry.val ≤ 1 at hcar1
  change DigitsOk out1.val at hodig
  change carry.val * 10 ^ 60 + decVal out1.val = decVal a.val + decVal b.val at hcons
  have hout_lt : decVal out1.val < 10 ^ 60 := decVal_lt_pow60 out1.val (arr_len out1) hodig
  change (if carry = 1#u8 then ok none else ok (some out1)) ⦃ o =>
    (o.isSome = true ↔ decVal a.val + decVal b.val < 10 ^ 60) ∧
    ∀ out1, o = some out1 → DigitsOk out1.val ∧ decVal out1.val = decVal a.val + decVal b.val ⦄
  by_cases hc1 : carry = 1#u8
  · rw [ite_eq_left hc1, WP.spec_ok]
    have hcv : carry.val = 1 := by rw [hc1]; decide
    rw [hcv, one_mul] at hcons
    exact ⟨⟨by simp, fun hlt => absurd hlt (by omega)⟩, by simp⟩
  · rw [ite_eq_right hc1, WP.spec_ok]
    have hcv : carry.val = 0 := by
      rcases Nat.eq_zero_or_pos carry.val with hz | hpos
      · exact hz
      · exfalso; apply hc1; scalar_tac
    rw [hcv, zero_mul, zero_add] at hcons
    refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, fun r hr => ?_⟩
    cases hr
    exact ⟨hodig, hcons⟩

private theorem halve_body_wp (d out : Array Std.U8 60#usize) (rem : Std.U8) (i : Std.Usize)
    (hd : DigitsOk d.val)
    (hi_lt : i < 60#usize) (hrem : rem.val < 2)
    (hodig : ∀ k, k < i.val → u8At out.val k ≤ 9)
    (hinv : pfx d.val i.val = 2 * pfx out.val i.val + rem.val) :
    halve_loop.body d out rem i ⦃ cf =>
      ∃ out1 rem1 i1, cf = cont (out1, rem1, i1) ∧
        i1.val = i.val + 1 ∧ rem1.val < 2 ∧
        (∀ k, k < i1.val → u8At out1.val k ≤ 9) ∧
        pfx d.val i1.val = 2 * pfx out1.val i1.val + rem1.val ⦄ := by
  unfold halve_loop.body
  rw [ite_eq_left hi_lt]
  have hiv : i.val < 60 := by scalar_tac
  have hmax8 : U8.max = 255 := by scalar_tac
  have h10u : (10#u8 : Std.U8).val = 10 := by decide
  apply WP.spec_bind (U8.mul_spec (show (10#u8 : Std.U8).val * rem.val ≤ U8.max by rw [h10u]; omega))
  intro i1 hi1
  rw [h10u] at hi1
  have hlend : i.val < d.length := by
    have : d.length = d.val.length := rfl
    rw [this, arr_len d]; exact hiv
  apply WP.spec_bind (Array.index_usize_spec d i hlend); intro i2 hi2
  have hi2v : i2.val = u8At d.val i.val := by
    rw [u8At_eq (by rw [arr_len d]; exact hiv)]
    exact congrArg UScalar.val hi2
  have hi2_9 : i2.val ≤ 9 := by
    rw [hi2v]; exact (digitsOk_iff_u8At d.val (arr_len d)).mp hd i.val hiv
  apply WP.spec_bind (U8.add_spec (show i1.val + i2.val ≤ U8.max by omega)); intro cur hcur
  have h2u : (2#u8 : Std.U8).val = 2 := by decide
  have h2nz : (2#u8 : Std.U8).val ≠ 0 := by omega
  apply WP.spec_bind (U8.div_spec cur h2nz); intro digit hdigit
  apply WP.spec_bind (U8.rem_spec cur h2nz); intro next hnext
  rw [h2u] at hdigit hnext
  have hleno : i.val < out.length := by
    have : out.length = out.val.length := rfl
    rw [this, arr_len out]; exact hiv
  have hleno' : i.val < out.val.length := by rw [arr_len out]; exact hiv
  apply WP.spec_bind (Array.update_spec out i digit hleno); intro a ha
  have hi3_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
  apply WP.spec_bind (Usize.add_spec hi3_ok); intro i3 hi3
  rw [WP.spec_ok]
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  have hi3v : i3.val = i.val + 1 := by omega
  have hav : a.val = out.val.set i.val digit := by rw [ha, Array.set_val_eq]
  have hpfx_a : pfx a.val (i.val + 1) = 10 * pfx out.val i.val + digit.val := by
    have hstep : pfx a.val (i.val + 1) = 10 * pfx a.val i.val + u8At a.val i.val := rfl
    rw [hstep, hav, pfx_set_of_le hleno' i.val (le_refl _), u8At_set hleno' i.val, ite_eq_left rfl]
  have hpfx_d : pfx d.val (i.val + 1) = 10 * pfx d.val i.val + u8At d.val i.val := rfl
  refine ⟨a, next, i3, rfl, hi3v, by omega, fun k hk => ?_, ?_⟩
  · rw [hav, u8At_set hleno' k]
    by_cases hke : k = i.val
    · rw [ite_eq_left hke]; omega
    · rw [ite_eq_right hke]; exact hodig k (by omega)
  · rw [hi3v, hpfx_d, hpfx_a, hinv]
    omega

private theorem halve_loop_wp (d out : Array Std.U8 60#usize) (rem : Std.U8) (i : Std.Usize)
    (hd : DigitsOk d.val)
    (hi_le : i.val ≤ 60) (hrem : rem.val < 2)
    (hodig : ∀ k, k < i.val → u8At out.val k ≤ 9)
    (hinv : pfx d.val i.val = 2 * pfx out.val i.val + rem.val) :
    halve_loop d out rem i ⦃ res =>
      DigitsOk res.1.val ∧ res.2.val < 2 ∧
      decVal d.val = 2 * decVal res.1.val + res.2.val ⦄ := by
  unfold halve_loop
  rw [loop]
  dsimp only
  by_cases hlt : i < 60#usize
  · apply WP.spec_bind (halve_body_wp d out rem i hd hlt hrem hodig hinv)
    intro cf hcf
    rcases hcf with ⟨out1, rem1, i1, rfl, hi1v, hrem1, hodig1, hinv1⟩
    have hiv : i.val < 60 := by scalar_tac
    have hdec : 60 - i1.val < 60 - i.val := by omega
    have ih := halve_loop_wp d out1 rem1 i1 hd (by omega) hrem1 hodig1 hinv1
    unfold halve_loop at ih
    exact ih
  · have hi60 : i.val = 60 := by scalar_tac
    have hdone : halve_loop.body d out rem i = ok (done (out, rem)) := by
      unfold halve_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hi60, pfx_60_eq_decVal d.val (arr_len d), pfx_60_eq_decVal out.val (arr_len out)] at hinv
    rw [hi60] at hodig
    exact ⟨(digitsOk_iff_u8At out.val (arr_len out)).mpr hodig, hrem, hinv⟩
termination_by 60 - i.val

theorem halve60_wp (d : Array Std.U8 60#usize) (hd : DigitsOk d.val) :
    halve d ⦃ res =>
      DigitsOk res.1.val ∧ res.2.val < 2 ∧
      decVal d.val = 2 * decVal res.1.val + res.2.val ⦄ := by
  unfold halve
  have h0u : (0#u8 : Std.U8).val = 0 := by decide
  have h0 : (0#usize : Std.Usize).val = 0 := by decide
  exact halve_loop_wp d (Array.repeat 60#usize 0#u8) 0#u8 0#usize hd
    (by omega) (by omega) (by intro k hk; rw [h0] at hk; omega) (by rw [h0, h0u]; rfl)

private theorem one60_wp :
    Array.update (Array.repeat 60#usize 0#u8) 59#usize 1#u8 ⦃ one1 =>
      DigitsOk one1.val ∧ decVal one1.val = 1 ⦄ := by
  have h59 : (59#usize : Std.Usize).val = 59 := by decide
  have h60 : (60#usize : Std.Usize).val = 60 := by decide
  have h1u : (1#u8 : Std.U8).val = 1 := by decide
  have hlt : (59#usize : Std.Usize).val < (Array.repeat 60#usize 0#u8).length := by
    simp [Array.repeat_val, h59, h60]
  refine WP.spec_mono (Array.update_spec (Array.repeat 60#usize 0#u8) 59#usize 1#u8 hlt) ?_
  intro one1 hone1
  subst hone1
  let d := (Array.repeat 60#usize 0#u8).set 59#usize 1#u8
  have hlen := arr_len d
  have hat : ∀ j < 60, u8At d.val j = if j = 59 then 1 else 0 := by
    intro j _
    rw [Array.set_val_eq, u8At_set (by rw [arr_len]; omega), h59, h1u, u8At_repeat_zero]
  refine ⟨(digitsOk_iff_u8At d.val hlen).mpr (fun j hj => by rw [hat j hj]; split_ifs <;> omega), ?_⟩
  have hp59 : pfx d.val 59 = 0 := by
    have hle : pfx d.val 59 = pfx (Array.repeat 60#usize 0#u8).val 59 := by
      rw [Array.set_val_eq, h59]
      exact pfx_set_of_le (by rw [arr_len]; omega) 59 (le_refl _)
    rw [hle, pfx_repeat_zero]
  have hp60 : pfx d.val 60 = 10 * pfx d.val 59 + u8At d.val 59 := rfl
  rw [← pfx_60_eq_decVal d.val hlen, hp60, hp59, hat 59 (by omega), ite_eq_left rfl]

theorem half_ceil60_wp (d : Array Std.U8 60#usize) (hd : DigitsOk d.val) :
    half_ceil60 d ⦃ r => DigitsOk r.val ∧ decVal r.val = halfUp (decVal d.val) ⦄ := by
  unfold half_ceil60
  apply WP.spec_bind (halve60_wp d hd); intro ⟨out, bit⟩ ⟨hodig, hbit2, hdiv⟩
  change DigitsOk out.val at hodig
  change bit.val < 2 at hbit2
  change decVal d.val = 2 * decVal out.val + bit.val at hdiv
  change (if bit = 0#u8 then ok out else do
      let one1 ← Array.update (Array.repeat 60#usize 0#u8) 59#usize 1#u8
      let o ← add60 out one1
      match o with
      | none => ok out
      | some x => ok x) ⦃ r => DigitsOk r.val ∧ decVal r.val = halfUp (decVal d.val) ⦄
  unfold halfUp
  by_cases hb0 : bit = 0#u8
  · rw [ite_eq_left hb0, WP.spec_ok]
    have hbv : bit.val = 0 := by rw [hb0]; decide
    exact ⟨hodig, by omega⟩
  · rw [ite_eq_right hb0]
    have hbv : bit.val = 1 := by
      rcases Nat.eq_zero_or_pos bit.val with hz | hpos
      · exfalso; apply hb0; scalar_tac
      · omega
    apply WP.spec_bind one60_wp; intro one1 ⟨hone_dig, hone_val⟩
    apply WP.spec_bind (add60_wp out one1 hodig hone_dig); intro o ⟨hiff, hval⟩
    have hd_lt : decVal d.val < 10 ^ 60 := decVal_lt_pow60 d.val (arr_len d) hd
    have hsum_lt : decVal out.val + decVal one1.val < 10 ^ 60 := by omega
    cases o with
    | none =>
      exfalso
      have hbad := hiff.mpr hsum_lt
      cases hbad
    | some x =>
      rw [WP.spec_ok]
      obtain ⟨hxdig, hxval⟩ := hval x rfl
      exact ⟨hxdig, by omega⟩

-- ============================================================================
-- Node 5: `weighted_total` (`WeightedTotalSpec`) and `LedgerKernelEqSpec`
-- ============================================================================

private theorem weighs_half_wp (u : exact_ledger.Unit) (p : Pool) :
    weighs_half u p ⦃ b => b = true ↔ weighsHalf u p ⦄ := by
  unfold weighs_half weighsHalf
  cases u <;> cases p <;> simp [WP.spec_ok]

private theorem copy60_wp (d : Array Std.U8 60#usize) :
    copy60 d ⦃ r => r = d ⦄ := by
  unfold copy60; rw [WP.spec_ok]

private theorem allDigits_drop_iff (l : List LedgerItem) {i : ℕ} (hi : i < l.length) :
    AllDigits (l.drop i) ↔ DigitsOk (l[i]'hi).units.val ∧ AllDigits (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi]
  unfold AllDigits
  simp only [List.mem_cons, forall_eq_or_imp]

private theorem ledgerSum_drop_step (l : List LedgerItem) (p : Pool) {i : ℕ} (hi : i < l.length) :
    ledgerSum (l.drop i) p = itemUnits (l[i]'hi) p + ledgerSum (l.drop (i + 1)) p := by
  unfold ledgerSum
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

private theorem weighted_total_body_wp
    (items : Slice LedgerItem) (p : Pool) (acc : Array Std.U8 60#usize) (i : Std.Usize)
    (hi_lt : i < Slice.len items) (hacc : DigitsOk acc.val) :
    weighted_total_loop.body items p acc i ⦃ cf =>
      (cf = done none ∧ ¬ (AllDigits (items.val.drop i.val) ∧
        decVal acc.val + ledgerSum (items.val.drop i.val) p < 10 ^ 60)) ∨
      (∃ next i2, cf = cont (next, i2) ∧
        i2.val = i.val + 1 ∧
        DigitsOk (items.val[i.val]'(by scalar_tac)).units.val ∧
        DigitsOk next.val ∧
        decVal next.val = decVal acc.val + itemUnits (items.val[i.val]'(by scalar_tac)) p) ⦄ := by
  unfold weighted_total_loop.body
  rw [ite_eq_left hi_lt]
  have hilt : i.val < items.val.length := by scalar_tac
  apply WP.spec_bind (Slice.index_usize_spec items i hilt); intro li hli
  apply WP.spec_bind (copy60_wp li.units); intro units hunits
  subst hunits
  apply WP.spec_bind (checked_wp li.units); intro b hb
  cases b with
  | false =>
    change (ok (done none) : Result _) ⦃ _ ⦄
    rw [WP.spec_ok]
    left
    refine ⟨rfl, fun ⟨hall, _⟩ => ?_⟩
    rw [allDigits_drop_iff items.val hilt, ← hli] at hall
    exact absurd (hb.mpr hall.1) (by simp)
  | true =>
    simp only [ite_true]
    have hli_dig : DigitsOk li.units.val := hb.mp rfl
    apply WP.spec_bind (weighs_half_wp li.unit p); intro b1 hb1
    have hterm_wp : (if b1 = true then half_ceil60 li.units else copy60 li.units) ⦃ term =>
        DigitsOk term.val ∧ decVal term.val = itemUnits li p ⦄ := by
      unfold itemUnits
      cases b1 with
      | true =>
        simp only [ite_true]
        have hwh : weighsHalf li.unit p := hb1.mp rfl
        rw [ite_eq_left hwh]
        exact half_ceil60_wp li.units hli_dig
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hnwh : ¬ weighsHalf li.unit p := fun h => absurd (hb1.mpr h) (by simp)
        rw [ite_eq_right hnwh]
        refine WP.spec_mono (copy60_wp li.units) fun r hr => ?_
        subst hr
        exact ⟨hli_dig, rfl⟩
    apply WP.spec_bind hterm_wp; intro term ⟨hterm_dig, hterm_val⟩
    apply WP.spec_bind (add60_wp acc term hacc hterm_dig); intro o ⟨hiff, hval⟩
    cases o with
    | none =>
      rw [WP.spec_ok]
      left
      refine ⟨rfl, fun ⟨_, hsum_lt⟩ => ?_⟩
      rw [ledgerSum_drop_step items.val p hilt, ← hli] at hsum_lt
      have hlt60 : decVal acc.val + decVal term.val < 10 ^ 60 := by omega
      have hbad := hiff.mpr hlt60
      cases hbad
    | some next =>
      obtain ⟨hnext_dig, hnext_val⟩ := hval next rfl
      have hi2_ok : i.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have h1 : (1#usize : Std.Usize).val = 1 := by decide
        have hlen_le : items.val.length ≤ Usize.max := by scalar_tac
        omega
      apply WP.spec_bind (Usize.add_spec hi2_ok); intro i2 hi2
      rw [WP.spec_ok]
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      have hi2v : i2.val = i.val + 1 := by omega
      right
      refine ⟨next, i2, rfl, hi2v, ?_, hnext_dig, ?_⟩
      · rw [← hli]; exact hli_dig
      · rw [← hli, hnext_val, hterm_val]

private theorem weighted_total_loop_wp
    (items : Slice LedgerItem) (p : Pool) (acc : Array Std.U8 60#usize) (i : Std.Usize)
    (hi : i.val ≤ items.val.length) (hacc : DigitsOk acc.val) :
    weighted_total_loop items p acc i ⦃ r =>
      (r.isSome = true ↔ AllDigits (items.val.drop i.val) ∧
        decVal acc.val + ledgerSum (items.val.drop i.val) p < 10 ^ 60) ∧
      ∀ t, r = some t → DigitsOk t.val ∧
        decVal t.val = decVal acc.val + ledgerSum (items.val.drop i.val) p ⦄ := by
  unfold weighted_total_loop
  rw [loop]
  dsimp only
  by_cases hlt : i < Slice.len items
  · apply WP.spec_bind (weighted_total_body_wp items p acc i hlt hacc); intro cf hcf
    rcases hcf with ⟨rfl, hnot⟩ | ⟨next, i2, rfl, hi2v, hli_dig, hnext_dig, hnext_val⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun h => absurd h hnot⟩, by simp⟩
    · have hilt : i.val < items.val.length := by scalar_tac
      have hdec : items.val.length - i2.val < items.val.length - i.val := by omega
      have ih := weighted_total_loop_wp items p next i2 (by omega) hnext_dig
      unfold weighted_total_loop at ih
      refine WP.spec_mono ih fun r ⟨hiff, hval⟩ => ?_
      have hall_step := allDigits_drop_iff items.val hilt
      have hsum_step := ledgerSum_drop_step items.val p hilt
      rw [hi2v] at hiff hval
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hiff, hall_step, hsum_step, hnext_val]
        exact ⟨fun ⟨hd2, hlt2⟩ => ⟨⟨hli_dig, hd2⟩, by omega⟩,
               fun ⟨⟨_, hd2⟩, hlt2⟩ => ⟨hd2, by omega⟩⟩
      · obtain ⟨ht_dig, ht_val⟩ := hval t ht
        exact ⟨ht_dig, by rw [ht_val, hnext_val, hsum_step]; omega⟩
  · have hieq : i.val = items.val.length := by scalar_tac
    have hdone : weighted_total_loop.body items p acc i = ok (done (some acc)) := by
      unfold weighted_total_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hdrop : items.val.drop i.val = [] := by rw [hieq, List.drop_length]
    rw [hdrop]
    have hall_nil : AllDigits [] := by intro _ h; cases h
    have hsum_nil : ledgerSum [] p = 0 := rfl
    rw [hsum_nil, add_zero]
    have hacc_lt : decVal acc.val < 10 ^ 60 := decVal_lt_pow60 acc.val (arr_len acc) hacc
    refine ⟨⟨fun _ => ⟨hall_nil, hacc_lt⟩, fun _ => rfl⟩, fun t ht => ?_⟩
    cases ht
    exact ⟨hacc, rfl⟩
termination_by items.val.length - i.val

theorem weighted_total_wp (items : Slice LedgerItem) (p : Pool) :
    weighted_total items p ⦃ r =>
      (r.isSome = true ↔ AllDigits items.val ∧ ledgerSum items.val p < 10 ^ 60) ∧
      ∀ t, r = some t → DigitsOk t.val ∧ decVal t.val = ledgerSum items.val p ⦄ := by
  unfold weighted_total
  have h0 : (0#usize : Std.Usize).val = 0 := by decide
  have hloop := weighted_total_loop_wp items p (Array.repeat 60#usize 0#u8) 0#usize
    (by omega) digitsOk_repeat_zero
  refine WP.spec_mono hloop fun r ⟨hiff, hval⟩ => ?_
  rw [h0, List.drop_zero, decVal_repeat_zero, zero_add] at hiff hval
  exact ⟨hiff, hval⟩

theorem weighted_total_spec : WeightedTotalSpec :=
  fun items p => wp_to_exists (weighted_total_wp items p)

theorem ledger_kernel_eq_spec : LedgerKernelEqSpec := by
  refine ⟨weighted_total_spec, accept_spec, pool_digits_spec, ?_, ?_⟩
  · intro items p t hwt
    obtain ⟨r, hr, hiff, hval⟩ := weighted_total_spec items p
    have heq : r = some t := Result.ok_injective (hr.symm.trans hwt)
    subst heq
    obtain ⟨hall, _⟩ := hiff.mp rfl
    obtain ⟨ht_dig, ht_val⟩ := hval t rfl
    obtain ⟨b, hb, hb_iff⟩ := accept_spec t p
    refine ⟨b, hb, ?_⟩
    rw [hb_iff, ht_val]
    exact ⟨fun ⟨_, hlt⟩ => ⟨hall, hlt⟩, fun ⟨_, hlt⟩ => ⟨ht_dig, hlt⟩⟩
  · intro items p hwt
    obtain ⟨r, hr, hiff, _⟩ := weighted_total_spec items p
    have heq : r = none := Result.ok_injective (hr.symm.trans hwt)
    subst heq
    intro h
    have hbad := hiff.mpr h
    cases hbad

end ForShor2.ExactLedgerBridge
