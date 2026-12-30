import B3AtlasCore
import Mathlib.Tactic

/-!
# Bridge: the pinned adaptive-B3 atlas kernel (`B3AtlasBridge.lean`)

Proves totality and exact arithmetic specifications directly over the
Charon/Aeneas extraction (`B3AtlasCore.lean`) of the shipped Verus kernel
`crates/kernel/b3_atlas/src/lib.rs`:

* `ATLASES` is exactly the four pinned descriptors (id, rule, digest, per-site
  half-diamond allowance denominator and per-site expected T);
* `phase_t sites a` is the least `t` with `t * t_den ≥ sites * t_num`;
* `claim_units60_ceil sites a`, inside the kernel's domain
  (`0 < allowance_den ≤ 2^60` and `sites < allowance_den`), is sixty decimal
  digits whose big-endian value is the least `c` with `c * allowance_den ≥
  sites * 10^60`;
* outside that domain it is fail-closed at sixty nines.

Zero `sorry`, zero `native_decide`; axioms `propext`, `Classical.choice`,
`Quot.sound` only.
-/

open Aeneas Aeneas.Std Result ControlFlow b3_atlas

namespace ForShorRust.B3AtlasBridge

-- ============================================================================
-- 0. Weakest-precondition helper and decimal specifications
-- ============================================================================

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

/-- Digit value at index `i` of a digit list (`0` out of range). -/
def u8At (d : List Std.U8) (i : ℕ) : ℕ :=
  if h : i < d.length then (d[i]'h).val else 0

theorem u8At_eq {d : List Std.U8} {i : ℕ} (h : i < d.length) :
    u8At d i = (d[i]'h).val := dite_eq_left h

/-- Big-endian value of the first `i` digits of `d`. -/
def pfx (d : List Std.U8) : ℕ → ℕ
  | 0 => 0
  | (i + 1) => 10 * pfx d i + u8At d i

/-- `c` is the rounded-up quotient of `n` by `den`: the least `c` with
`c * den ≥ n`. -/
def IsCeilDiv (n den c : ℕ) : Prop :=
  c * den ≥ n ∧ ∀ c' : ℕ, c' * den ≥ n → c ≤ c'

theorem isCeilDiv_closed_form (n den : ℕ) (hden : 0 < den) :
    IsCeilDiv n den ((n + den - 1) / den) := by
  have hdm : den * ((n + den - 1) / den) + (n + den - 1) % den = n + den - 1 :=
    Nat.div_add_mod _ _
  have hmod : (n + den - 1) % den < den := Nat.mod_lt _ hden
  constructor
  · rw [Nat.mul_comm]
    omega
  · intro c' hc'
    by_contra hlt
    have hle : c' + 1 ≤ (n + den - 1) / den := by omega
    have h2 : (c' + 1) * den ≤ (n + den - 1) / den * den := Nat.mul_le_mul hle (le_refl den)
    have h3 : (c' + 1) * den = c' * den + den := by ring
    rw [Nat.mul_comm ((n + den - 1) / den) den] at h2
    omega

/-- Digit lists are determined by their digits. -/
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

/-- `pfx` only reads indices below its bound. -/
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

theorem pfx_congr {a b : List Std.U8} :
    ∀ m, (∀ j, j < m → u8At a j = u8At b j) → pfx a m = pfx b m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [pfx, ih (fun j hj => h j (by omega)), h n (by omega)]

-- ============================================================================
-- 1. The pinned table
-- ============================================================================

/-- The four pinned descriptors, as shipped. -/
def pinnedAtlases : List Atlas :=
  [ { id := AtlasId.Standalone,
      rule := toStr "standalone-b3-certified-digits/v1",
      sha256 := toStr "30fd0481b413753e564c48fc57ca430820447d312929cf388bdf70450d258a41",
      allowance_den := 225000000000#u128, t_num := 114001#u64, t_den := 100#u64 },
    { id := AtlasId.Pow2Neg40,
      rule := toStr "full-run-b3-certified-digits/v1",
      sha256 := toStr "da285fc20507e7a9f8d229bcd5261c1c8514c17cca40489bd8e3369823781873",
      allowance_den := 1099511627776#u128, t_num := 120101#u64, t_den := 100#u64 },
    { id := AtlasId.Pow2Neg41,
      rule := toStr "full-run-b3-certified-digits/v1",
      sha256 := toStr "a58a5ebf24fd8a6bb2054ee50452cc6755454667e28ff5223895b5430937f93d",
      allowance_den := 2199023255552#u128, t_num := 138401#u64, t_den := 100#u64 },
    { id := AtlasId.Pow2Neg45,
      rule := toStr "full-run-b3-certified-digits/v1",
      sha256 := toStr "255c5e7e21f7d4e077eba30efb6e71af7cfc9d295440ad18128d71e0741604cc",
      allowance_den := 35184372088832#u128, t_num := 150101#u64, t_den := 100#u64 } ]

/-- The shipped table is exactly the four pinned descriptors. -/
theorem s5_atlases_pinned : ATLASES.val = pinnedAtlases := by
  unfold ATLASES pinnedAtlases
  simp [Array.make_val]

-- ============================================================================
-- 2. `phase_t`
-- ============================================================================

private theorem cast_u64_u128 (x : Std.U64) : (UScalar.cast .U128 x).val = x.val :=
  U64.cast_U128_val_eq x

/-- Totality and exact rounded-up per-site T charge of the shipped `phase_t`. -/
theorem s5_phase_t_spec (sites : Std.U64) (a : Atlas) (hden : a.t_den.val ≠ 0) :
    ∃ t : Std.U128, phase_t sites a = ok t ∧
      t.val = (sites.val * a.t_num.val + a.t_den.val - 1) / a.t_den.val ∧
      IsCeilDiv (sites.val * a.t_num.val) a.t_den.val t.val := by
  have hden0 : 0 < a.t_den.val := by omega
  refine wp_to_exists ?_
  unfold phase_t
  have hne : ¬ (a.t_den = 0#u64) := by
    intro h; rw [h] at hden; simp at hden
  rw [ite_eq_right hne]
  simp only [lift, bind_ok]
  have hsmall : sites.val * a.t_num.val ≤ U128.max := by
    have h1 : sites.val ≤ U64.max := by scalar_tac
    have h2 : a.t_num.val ≤ U64.max := by scalar_tac
    have h3 : sites.val * a.t_num.val ≤ U64.max * U64.max := Nat.mul_le_mul h1 h2
    have h4 : U64.max = 18446744073709551615 := U64.max_eq
    have h5 : U128.max = 340282366920938463463374607431768211455 := U128.max_eq
    rw [h4] at h3; rw [h5]
    norm_num at h3 ⊢
    omega
  have hmul : (UScalar.cast .U128 sites).val * (UScalar.cast .U128 a.t_num).val ≤ U128.max := by
    rw [cast_u64_u128, cast_u64_u128]; exact hsmall
  apply WP.spec_bind (U128.mul_spec hmul); intro num hnum
  rw [cast_u64_u128, cast_u64_u128] at hnum
  by_cases hz : num = 0#u128
  · rw [ite_eq_left hz, WP.spec_ok]
    have hnumz : num.val = 0 := by rw [hz]; simp
    have hnum0 : sites.val * a.t_num.val = 0 := by omega
    have h0 : (0#u128 : Std.U128).val = 0 := by simp
    constructor
    · rw [h0, hnum0, Nat.zero_add]
      exact (Nat.div_eq_of_lt (by omega)).symm
    · rw [h0, hnum0]
      exact ⟨Nat.zero_le _, fun c' _ => Nat.zero_le _⟩
  · rw [ite_eq_right hz]
    have hnumpos : 0 < num.val := by
      rcases Nat.eq_zero_or_pos num.val with h | h
      · exact absurd (by scalar_tac : num = 0#u128) hz
      · exact h
    have h1u : (1#u128 : Std.U128).val = 1 := by simp
    apply WP.spec_bind (U128.sub_spec (show (1#u128 : Std.U128).val ≤ num.val by omega))
    intro m ⟨hm, _⟩
    apply WP.spec_bind (U128.div_spec m (show (UScalar.cast .U128 a.t_den).val ≠ 0 by
      rw [cast_u64_u128]; exact hden))
    intro q hq
    apply WP.spec_bind (U128.rem_spec m (show (UScalar.cast .U128 a.t_den).val ≠ 0 by
      rw [cast_u64_u128]; exact hden))
    intro r _
    have hden' : (UScalar.cast .U128 a.t_den).val = a.t_den.val := cast_u64_u128 _
    rw [hden'] at hq
    -- `q + 1` does not overflow: `q ≤ m < num ≤ U128.max`
    have hqle : q.val ≤ m.val := by rw [hq]; exact Nat.div_le_self _ _
    have hmlt : m.val < num.val := by omega
    have hnmax : num.val ≤ U128.max := by scalar_tac
    have hadd : q.val + (1#u128 : Std.U128).val ≤ U128.max := by rw [h1u]; omega
    refine WP.spec_mono (U128.add_spec hadd) ?_
    intro t ht
    have hclosed : t.val = (sites.val * a.t_num.val + a.t_den.val - 1) / a.t_den.val := by
      have hmv : m.val = sites.val * a.t_num.val - 1 := by omega
      have htv : t.val = q.val + 1 := by omega
      have hrw : (sites.val * a.t_num.val + a.t_den.val - 1) =
          (sites.val * a.t_num.val - 1) + a.t_den.val := by omega
      rw [htv, hq, hmv, hrw, Nat.add_div_right _ hden0]
    exact ⟨hclosed, by rw [hclosed]; exact isCeilDiv_closed_form _ _ hden0⟩

-- ============================================================================
-- 3. Decimal expansion lemmas
-- ============================================================================

theorem mod_pow_succ (w t : ℕ) : w % 10 ^ (t + 1) = 10 * ((w / 10) % 10 ^ t) + w % 10 := by
  have h1 : 10 * (w / 10) + w % 10 = w := by omega
  have h2 : 10 ^ t * ((w / 10) / 10 ^ t) + (w / 10) % 10 ^ t = w / 10 := Nat.div_add_mod _ _
  set q := (w / 10) / 10 ^ t with hqdef
  set B := (w / 10) % 10 ^ t with hBdef
  set A := w % 10 with hAdef
  have hA : A < 10 := Nat.mod_lt _ (by norm_num)
  have hB : B < 10 ^ t := Nat.mod_lt _ (pow_pos (by norm_num) t)
  have hw : w = 10 ^ (t + 1) * q + (10 * B + A) := by
    rw [pow_succ]
    calc w = 10 * (w / 10) + A := h1.symm
      _ = 10 * (10 ^ t * q + B) + A := by rw [h2]
      _ = 10 ^ t * 10 * q + (10 * B + A) := by ring
  have hlt : 10 * B + A < 10 ^ (t + 1) := by
    rw [pow_succ]
    omega
  calc w % 10 ^ (t + 1) = (10 ^ (t + 1) * q + (10 * B + A)) % 10 ^ (t + 1) := by rw [← hw]
    _ = (10 * B + A) % 10 ^ (t + 1) := Nat.mul_add_mod _ _ _
    _ = 10 * B + A := Nat.mod_eq_of_lt hlt

theorem pfx_of_digits (d : List Std.U8) (v m : ℕ)
    (h : ∀ j, j < m → u8At d j = (v / 10 ^ (m - 1 - j)) % 10) :
    ∀ t, t ≤ m → pfx d t = (v / 10 ^ (m - t)) % 10 ^ t := by
  intro t
  induction t with
  | zero => intro _; simp [pfx, Nat.mod_one]
  | succ n ih =>
    intro hn
    have hnm : n < m := by omega
    have hstep : pfx d (n + 1) = 10 * pfx d n + u8At d n := rfl
    have he1 : m - n = (m - n - 1) + 1 := by omega
    have he2 : m - 1 - n = m - n - 1 := by omega
    have he3 : m - (n + 1) = m - n - 1 := by omega
    have hdiv : v / 10 ^ (m - n) = (v / 10 ^ (m - n - 1)) / 10 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, ← he1]
    rw [he3, hstep, ih (by omega), h n hnm, he2, hdiv, ← mod_pow_succ]

-- ============================================================================
-- 4. Loop 0: the sixty decimal digits of `den - 1`
-- ============================================================================

private theorem arr_len (e : Array Std.U8 60#usize) : e.val.length = 60 := by
  simpa using e.property

private theorem loop0_body_wp (e : Array Std.U8 60#usize) (v : Std.U128) (i : Std.Usize)
    (hpos : i > 0#usize) (hi60 : i.val ≤ 60) :
    claim_digits_loop0.body e v i ⦃ cf =>
      ∃ e1 v1 i1, cf = cont (e1, v1, i1) ∧ i1.val + 1 = i.val ∧ v1.val = v.val / 10 ∧
        ∀ j, j < 60 → u8At e1.val j = if j = i1.val then v.val % 10 else u8At e.val j ⦄ := by
  unfold claim_digits_loop0.body
  rw [ite_eq_left hpos]
  have h1 : (1#usize : Std.Usize).val = 1 := by simp
  have hiv : 0 < i.val := by scalar_tac
  apply WP.spec_bind (Usize.sub_spec (show (1#usize : Std.Usize).val ≤ i.val by omega))
  intro i1 hi1
  have hi1v : i1.val + 1 = i.val := by omega
  have hten0 : (10#u128 : Std.U128).val = 10 := by simp
  have hten : (10#u128 : Std.U128).val ≠ 0 := by omega
  apply WP.spec_bind (U128.rem_spec v hten); intro i2 hi2
  rw [hten0] at hi2
  simp only [lift, bind_ok]
  have hd : (UScalar.cast .U8 i2).val = i2.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    simp only [UScalarTy.U8_numBits_eq]
    omega
  apply WP.spec_bind (U128.div_spec v hten); intro rest hrest
  rw [hten0] at hrest
  have hlen' : i1.val < e.val.length := by rw [arr_len e]; omega
  have hlen : i1.val < e.length := by
    have hl : e.length = e.val.length := rfl
    rw [hl]; exact hlen'
  apply WP.spec_bind (Array.update_spec e i1 (UScalar.cast .U8 i2) hlen); intro a ha
  rw [WP.spec_ok]
  refine ⟨a, rest, i1, rfl, hi1v, hrest, ?_⟩
  intro j hj
  rw [ha, Array.set_val_eq, u8At_set hlen' j, hd]
  by_cases hje : j = i1.val
  · rw [ite_eq_left hje, ite_eq_left hje]; omega
  · rw [ite_eq_right hje, ite_eq_right hje]

private theorem loop0_wp (e : Array Std.U8 60#usize) (v : Std.U128) (i : Std.Usize)
    (hi60 : i.val ≤ 60) :
    claim_digits_loop0 e v i ⦃ e' =>
      ∀ j, j < 60 → u8At e'.val j =
        if j < i.val then (v.val / 10 ^ (i.val - 1 - j)) % 10 else u8At e.val j ⦄ := by
  unfold claim_digits_loop0
  rw [loop]
  dsimp only
  by_cases hpos : i > 0#usize
  · apply WP.spec_bind (loop0_body_wp e v i hpos hi60); intro cf hcf
    obtain ⟨e1, v1, i1, rfl, hi1, hv1, he1⟩ := hcf
    have hdec : i1.val < i.val := by omega
    have ih := loop0_wp e1 v1 i1 (by omega)
    unfold claim_digits_loop0 at ih
    refine WP.spec_mono ih ?_
    intro e' h' j hj
    rw [h' j hj]
    by_cases hlt : j < i1.val
    · rw [ite_eq_left hlt, ite_eq_left (by omega), hv1, Nat.div_div_eq_div_mul]
      have hexp : i.val - 1 - j = (i1.val - 1 - j) + 1 := by omega
      rw [hexp, pow_succ, Nat.mul_comm]
    · rw [ite_eq_right hlt, he1 j hj]
      by_cases hje : j = i1.val
      · rw [ite_eq_left hje, ite_eq_left (by omega)]
        have hz : i.val - 1 - j = 0 := by omega
        rw [hz, pow_zero, Nat.div_one]
      · rw [ite_eq_right hje, ite_eq_right (by omega)]
  · have hdone : claim_digits_loop0.body e v i = ok (done e) := by
      unfold claim_digits_loop0.body; rw [ite_eq_right hpos]
    have hi0 : i.val = 0 := by scalar_tac
    rw [hdone, bind_ok, WP.spec_ok]
    intro j hj
    rw [ite_eq_right (by omega)]
termination_by i.val

-- ============================================================================
-- 5. Loop 1: streaming long division of `sites * 10^60 + (den - 1)` by `den`
-- ============================================================================

/-- The dividend seen after `m` streamed digits. -/
def dividend (sites : ℕ) (e : List Std.U8) (m : ℕ) : ℕ := sites * 10 ^ m + pfx e m

theorem dividend_succ (sites : ℕ) (e : List Std.U8) (m : ℕ) :
    dividend sites e (m + 1) = 10 * dividend sites e m + u8At e m := by
  have hp : pfx e (m + 1) = 10 * pfx e m + u8At e m := rfl
  unfold dividend
  rw [hp, pow_succ]
  ring

private theorem loop1_body_wp (sites : ℕ) (den : Std.U128) (e out : Array Std.U8 60#usize)
    (rem : Std.U128) (j : Std.Usize)
    (hjlt : j < 60#usize)
    (hden0 : 0 < den.val) (hdenmax : den.val ≤ 1152921504606846976)
    (hrem : rem.val < den.val)
    (hinv : dividend sites e.val j.val = den.val * pfx out.val j.val + rem.val)
    (hE : ∀ k, k < 60 → u8At e.val k ≤ 9)
    (hdig : ∀ k, k < j.val → u8At out.val k ≤ 9) :
    claim_digits_loop1.body den e out rem j ⦃ cf =>
      ∃ out1 rem1 j1, cf = cont (out1, rem1, j1) ∧ j1.val = j.val + 1 ∧
        rem1.val < den.val ∧
        dividend sites e.val j1.val = den.val * pfx out1.val j1.val + rem1.val ∧
        (∀ k, k < j1.val → u8At out1.val k ≤ 9) ⦄ := by
  unfold claim_digits_loop1.body
  rw [ite_eq_left hjlt]
  have hjv : j.val < 60 := by scalar_tac
  have hmaxu : U128.max = 340282366920938463463374607431768211455 := U128.max_eq
  have hten : (10#u128 : Std.U128).val = 10 := by simp
  have hmulok : rem.val * (10#u128 : Std.U128).val ≤ U128.max := by rw [hten, hmaxu]; omega
  apply WP.spec_bind (U128.mul_spec hmulok); intro i hi
  rw [hten] at hi
  have hjlen : j.val < e.length := by
    have := arr_len e
    have hl : e.length = e.val.length := rfl
    omega
  have hjlen' : j.val < e.val.length := by rw [arr_len e]; omega
  apply WP.spec_bind (Array.index_usize_spec e j hjlen); intro b hb
  have hbv : b.val = u8At e.val j.val := by
    rw [u8At_eq hjlen']
    exact congrArg UScalar.val hb
  have hb9 : b.val ≤ 9 := by rw [hbv]; exact hE j.val hjv
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U128 b).val = b.val := U8.cast_U128_val_eq b
  have haddok : i.val + (UScalar.cast .U128 b).val ≤ U128.max := by
    rw [hcast, hi, hmaxu]; omega
  apply WP.spec_bind (U128.add_spec haddok); intro cur hcur
  rw [hcast, hi] at hcur
  have hdennz : den.val ≠ 0 := by omega
  apply WP.spec_bind (U128.div_spec cur hdennz); intro digit hdigit
  apply WP.spec_bind (U128.rem_spec cur hdennz); intro next hnext
  have hcurlt : cur.val < 10 * den.val := by rw [hcur, hbv]; omega
  have hdigit9 : digit.val < 10 := by
    rw [hdigit]
    exact (Nat.div_lt_iff_lt_mul hden0).mpr hcurlt
  have hnextlt : next.val < den.val := by rw [hnext]; exact Nat.mod_lt _ hden0
  have hd8 : (UScalar.cast .U8 digit).val = digit.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    simp only [UScalarTy.U8_numBits_eq]
    omega
  have hjout : j.val < out.length := by
    have := arr_len out
    have hl : out.length = out.val.length := rfl
    omega
  have hjout' : j.val < out.val.length := by rw [arr_len out]; omega
  apply WP.spec_bind (Array.update_spec out j (UScalar.cast .U8 digit) hjout); intro a ha
  have hj1ok : j.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
  apply WP.spec_bind (Usize.add_spec hj1ok); intro j1 hj1
  rw [WP.spec_ok]
  have h1u : (1#usize : Std.Usize).val = 1 := by simp
  have hj1v : j1.val = j.val + 1 := by omega
  -- the updated digit list
  have hav : a.val = out.val.set j.val (UScalar.cast .U8 digit) := by rw [ha, Array.set_val_eq]
  have hpfx_a : pfx a.val (j.val + 1) = 10 * pfx out.val j.val + digit.val := by
    have hstep : pfx a.val (j.val + 1) = 10 * pfx a.val j.val + u8At a.val j.val := rfl
    rw [hstep, hav, pfx_set_of_le hjout' j.val (le_refl _), u8At_set hjout' j.val, ite_eq_left rfl, hd8]
  have hdivmod : den.val * digit.val + next.val = cur.val := by
    rw [hdigit, hnext]; exact Nat.div_add_mod _ _
  have hinv1 : dividend sites e.val (j.val + 1) = den.val * pfx a.val (j.val + 1) + next.val := by
    rw [dividend_succ, hinv, hpfx_a]
    have hcv : 10 * rem.val + u8At e.val j.val = den.val * digit.val + next.val := by
      rw [hdivmod, hcur, hbv]; ring
    calc 10 * (den.val * pfx out.val j.val + rem.val) + u8At e.val j.val
        = 10 * (den.val * pfx out.val j.val) + (10 * rem.val + u8At e.val j.val) := by ring
      _ = 10 * (den.val * pfx out.val j.val) + (den.val * digit.val + next.val) := by rw [hcv]
      _ = den.val * (10 * pfx out.val j.val + digit.val) + next.val := by ring
  refine ⟨a, next, j1, rfl, hj1v, hnextlt, by rw [hj1v]; exact hinv1, ?_⟩
  intro k hk
  rw [hj1v] at hk
  rw [hav, u8At_set hjout' k]
  by_cases hke : k = j.val
  · rw [ite_eq_left hke, hd8]; omega
  · rw [ite_eq_right hke]; exact hdig k (by omega)

private theorem loop1_wp (sites : ℕ) (den : Std.U128) (e out : Array Std.U8 60#usize)
    (rem : Std.U128) (j : Std.Usize)
    (hj : j.val ≤ 60) (hden0 : 0 < den.val) (hdenmax : den.val ≤ 1152921504606846976)
    (hrem : rem.val < den.val)
    (hinv : dividend sites e.val j.val = den.val * pfx out.val j.val + rem.val)
    (hE : ∀ k, k < 60 → u8At e.val k ≤ 9)
    (hdig : ∀ k, k < j.val → u8At out.val k ≤ 9) :
    claim_digits_loop1 den e out rem j ⦃ o =>
      (∀ k, k < 60 → u8At o.val k ≤ 9) ∧
      ∃ r, r < den.val ∧ dividend sites e.val 60 = den.val * pfx o.val 60 + r ⦄ := by
  unfold claim_digits_loop1
  rw [loop]
  dsimp only
  by_cases hjlt : j < 60#usize
  · apply WP.spec_bind (loop1_body_wp sites den e out rem j hjlt hden0 hdenmax hrem hinv hE hdig)
    intro cf hcf
    obtain ⟨out1, rem1, j1, rfl, hj1, hrem1, hinv1, hdig1⟩ := hcf
    have hjv : j.val < 60 := by scalar_tac
    have hdec : 60 - j1.val < 60 - j.val := by omega
    have ih := loop1_wp sites den e out1 rem1 j1 (by omega) hden0 hdenmax hrem1 hinv1 hE hdig1
    unfold claim_digits_loop1 at ih
    exact ih
  · have hdone : claim_digits_loop1.body den e out rem j = ok (done out) := by
      unfold claim_digits_loop1.body; rw [ite_eq_right hjlt]
    have hj60 : j.val = 60 := by scalar_tac
    rw [hdone, bind_ok, WP.spec_ok]
    rw [hj60] at hinv hdig
    exact ⟨hdig, rem.val, hrem, hinv⟩
termination_by 60 - j.val

-- ============================================================================
-- 6. `claim_digits` and `claim_units60_ceil`
-- ============================================================================

theorem max_allowance_den_val : MAX_ALLOWANCE_DEN.val = 1152921504606846976 := by
  simp [MAX_ALLOWANCE_DEN]

private theorem pow_two_le_pow_ten : (1152921504606846976 : ℕ) < 10 ^ 60 := by
  have h : (10 : ℕ) ^ 60 = 1000000000000000000000000000000000000000000000000000000000000 := by norm_num
  omega

/-- Totality and exact rounded-up sixty-digit claim of the in-domain body. -/
theorem s5_claim_digits_spec (sites : Std.U64) (den : Std.U128)
    (hden0 : 0 < den.val) (hdenmax : den.val ≤ 1152921504606846976)
    (hlt : sites.val < den.val) :
    ∃ d : Array Std.U8 60#usize, claim_digits sites den = ok d ∧
      (∀ k, k < 60 → u8At d.val k ≤ 9) ∧
      pfx d.val 60 = (sites.val * 10 ^ 60 + den.val - 1) / den.val := by
  refine wp_to_exists ?_
  unfold claim_digits
  have h1u : (1#u128 : Std.U128).val = 1 := by simp
  apply WP.spec_bind (U128.sub_spec (show (1#u128 : Std.U128).val ≤ den.val by omega))
  intro v ⟨hv, _⟩
  have hvv : v.val = den.val - 1 := by omega
  apply WP.spec_bind (loop0_wp (Array.repeat 60#usize 0#u8) v 60#usize (by simp)); intro e1 he1
  have h60 : (60#usize : Std.Usize).val = 60 := by simp
  rw [h60] at he1
  have hdigitsE : ∀ j, j < 60 → u8At e1.val j = (v.val / 10 ^ (60 - 1 - j)) % 10 := by
    intro j hj; rw [he1 j hj, ite_eq_left hj]
  have hE9 : ∀ k, k < 60 → u8At e1.val k ≤ 9 := by
    intro k hk; rw [hdigitsE k hk]; omega
  have hpfxE : pfx e1.val 60 = den.val - 1 := by
    have := pfx_of_digits e1.val v.val 60 hdigitsE 60 (le_refl _)
    rw [this, Nat.sub_self, pow_zero, Nat.div_one, hvv]
    exact Nat.mod_eq_of_lt (by have := pow_two_le_pow_ten; omega)
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U128 sites).val = sites.val := U64.cast_U128_val_eq sites
  have hzero : (0#usize : Std.Usize).val = 0 := by simp
  have hinv0 : dividend sites.val e1.val (0#usize : Std.Usize).val =
      den.val * pfx (Array.repeat 60#usize 0#u8).val (0#usize : Std.Usize).val +
        (UScalar.cast .U128 sites).val := by
    rw [hzero, hcast]
    simp [dividend, pfx]
  refine WP.spec_mono (loop1_wp sites.val den e1 (Array.repeat 60#usize 0#u8)
    (UScalar.cast .U128 sites) 0#usize (by omega) hden0 hdenmax (by rw [hcast]; exact hlt)
    hinv0 hE9 (by intro k hk; rw [hzero] at hk; exact absurd hk (Nat.not_lt_zero k))) ?_
  rintro d ⟨hd9, r, hr, hdiv⟩
  refine ⟨hd9, ?_⟩
  have hD : dividend sites.val e1.val 60 = sites.val * 10 ^ 60 + (den.val - 1) := by
    unfold dividend; rw [hpfxE]
  rw [hD] at hdiv
  have hsum : sites.val * 10 ^ 60 + den.val - 1 = r + den.val * pfx d.val 60 := by omega
  rw [hsum, Nat.add_mul_div_left _ _ hden0, Nat.div_eq_of_lt hr]
  omega

/-- Totality and exact rounded-up claim of the shipped `claim_units60_ceil`,
inside the kernel's domain. -/
theorem s5_claim_in_domain (sites : Std.U64) (a : Atlas)
    (hden0 : 0 < a.allowance_den.val)
    (hdenmax : a.allowance_den.val ≤ MAX_ALLOWANCE_DEN.val)
    (hlt : sites.val < a.allowance_den.val) :
    ∃ d : Array Std.U8 60#usize, claim_units60_ceil sites a = ok d ∧
      (∀ k, k < 60 → u8At d.val k ≤ 9) ∧
      pfx d.val 60 = (sites.val * 10 ^ 60 + a.allowance_den.val - 1) / a.allowance_den.val ∧
      IsCeilDiv (sites.val * 10 ^ 60) a.allowance_den.val (pfx d.val 60) := by
  rw [max_allowance_den_val] at hdenmax
  unfold claim_units60_ceil
  have hz : ¬ (a.allowance_den = 0#u128) := by
    intro h; rw [h] at hden0; simp at hden0
  rw [ite_eq_right hz]
  have hmax : ¬ (a.allowance_den > MAX_ALLOWANCE_DEN) := by
    intro h
    have : MAX_ALLOWANCE_DEN.val < a.allowance_den.val := by scalar_tac
    rw [max_allowance_den_val] at this
    omega
  rw [ite_eq_right hmax]
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U128 sites).val = sites.val := U64.cast_U128_val_eq sites
  have hge : ¬ ((UScalar.cast .U128 sites) >= a.allowance_den) := by
    intro h
    have : a.allowance_den.val ≤ (UScalar.cast .U128 sites).val := by scalar_tac
    rw [hcast] at this
    omega
  rw [ite_eq_right hge]
  obtain ⟨d, hd, hd9, hpf⟩ := s5_claim_digits_spec sites a.allowance_den hden0 hdenmax hlt
  refine ⟨d, hd, hd9, hpf, ?_⟩
  rw [hpf]
  exact isCeilDiv_closed_form _ _ hden0

/-- Out of the kernel's domain `claim_units60_ceil` is fail-closed at sixty nines. -/
theorem s5_claim_fail_closed (sites : Std.U64) (a : Atlas)
    (hout : a.allowance_den.val = 0 ∨ MAX_ALLOWANCE_DEN.val < a.allowance_den.val ∨
            a.allowance_den.val ≤ sites.val) :
    claim_units60_ceil sites a = ok (Array.repeat 60#usize 9#u8) := by
  unfold claim_units60_ceil
  have hcast : (UScalar.cast .U128 sites).val = sites.val := U64.cast_U128_val_eq sites
  by_cases hz : a.allowance_den = 0#u128
  · rw [ite_eq_left hz]
  · rw [ite_eq_right hz]
    by_cases hmax : a.allowance_den > MAX_ALLOWANCE_DEN
    · rw [ite_eq_left hmax]
    · rw [ite_eq_right hmax]
      simp only [lift, bind_ok]
      have hden0 : 0 < a.allowance_den.val := by
        rcases Nat.eq_zero_or_pos a.allowance_den.val with h | h
        · exact absurd (by scalar_tac : a.allowance_den = 0#u128) hz
        · exact h
      have hmaxle : a.allowance_den.val ≤ MAX_ALLOWANCE_DEN.val := by
        by_contra hc
        exact hmax (by scalar_tac)
      have hsites : a.allowance_den.val ≤ sites.val := by
        rcases hout with h | h | h
        · omega
        · omega
        · exact h
      have hge : (UScalar.cast .U128 sites) >= a.allowance_den := by
        have : a.allowance_den.val ≤ (UScalar.cast .U128 sites).val := by rw [hcast]; exact hsites
        scalar_tac
      rw [ite_eq_left hge]

-- ============================================================================
-- 7. Main bridge theorem
-- ============================================================================

theorem pinned_fields (a : Atlas) (ha : a ∈ ATLASES.val) :
    a.t_den.val = 100 ∧ 0 < a.allowance_den.val ∧
    a.allowance_den.val ≤ MAX_ALLOWANCE_DEN.val := by
  rw [s5_atlases_pinned] at ha
  simp only [pinnedAtlases, List.mem_cons, List.not_mem_nil, or_false] at ha
  rw [max_allowance_den_val]
  rcases ha with rfl | rfl | rfl | rfl <;> refine ⟨by simp, by simp, by simp⟩

/-- **Kernel bridge.** For every site count (any `u64`, so in particular every
`sites < 2^48`) and every pinned atlas, the Charon/Aeneas extraction of the
shipped `b3_atlas` kernel computes exactly the rounded-up per-site T charge and
the rounded-up sixty-digit claim on the error pool, is fail-closed outside its
domain, and ships exactly the four pinned descriptors.

The claim half is split on the kernel's own domain `sites < allowance_den`
rather than on `sites < 2^48`: the standalone atlas has
`allowance_den = 225000000000 < 2^48`, so the kernel fail-closes well below
`2^48` and a statement quantified only by `sites < 2^48` would be false. -/
theorem b3_atlas_kernel_eq_spec (sites : Std.U64) (a : Atlas)
    (ha : a ∈ ATLASES.val) :
    ATLASES.val = pinnedAtlases ∧
    (∃ t : Std.U128, phase_t sites a = ok t ∧
        t.val = (sites.val * a.t_num.val + a.t_den.val - 1) / a.t_den.val ∧
        IsCeilDiv (sites.val * a.t_num.val) a.t_den.val t.val) ∧
    (sites.val < a.allowance_den.val →
      ∃ d : Array Std.U8 60#usize, claim_units60_ceil sites a = ok d ∧
        (∀ k, k < 60 → u8At d.val k ≤ 9) ∧
        pfx d.val 60 = (sites.val * 10 ^ 60 + a.allowance_den.val - 1) / a.allowance_den.val ∧
        IsCeilDiv (sites.val * 10 ^ 60) a.allowance_den.val (pfx d.val 60)) ∧
    (a.allowance_den.val ≤ sites.val →
      claim_units60_ceil sites a = ok (Array.repeat 60#usize 9#u8)) := by
  obtain ⟨hden, hpos, hmax⟩ := pinned_fields a ha
  refine ⟨s5_atlases_pinned, s5_phase_t_spec sites a (by omega), ?_, ?_⟩
  · intro hlt; exact s5_claim_in_domain sites a hpos hmax hlt
  · intro hge; exact s5_claim_fail_closed sites a (Or.inr (Or.inr hge))
