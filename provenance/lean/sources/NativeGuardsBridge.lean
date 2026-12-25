import NativeGuardsCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `native_guards` (`NativeGuardsBridge.lean`)

Proves FULL totality + exact bidirectional (`↔`) mathematical specifications directly over
EVERY `pub fn` (`15 / 15`) of the Charon/Aeneas-extracted shipped Layer-1 Verus kernel
`NativeGuardsCore.lean` (`ForShor-Rust@3e03270`: `crates/kernel/native_guards/src/lib.rs`,
SHA-256 `bb2479ca605d35e0f568650c046590a001d01b58833b272b9a6ebe3c4786c6ea`):

  1.  `iqft_layer`         — eligible target count & next distance
  2.  `qft_control`        — strict non-aliasing `target < ctrl < m`
  3.  `iqft_pairs`         — exact triangular sum `m(m-1)/2 = layerSum m 2`
  4.  `dyadic_work`        — exact ceiling exponent `2^(k-1) < (2^h + 4)^2 ≤ 2^k`
  5.  `error_fits`         — overflow-free `u64` error-cap accumulator
  6.  `owner_fits`         — overflow-free per-owner reserve check (`pad + need + 1 ≤ cap`)
  7.  `replace_capacity`   — exact max update & change criterion
  8.  `phase_site`         — exact Step-1/2/4/5 contract
  9.  `phase_observed`     — exact Step-1/2/4/5 + second-observation contract
  10. `pair_at`            — bijective `(x × z)` grid & adjoint-reversal indexing
  11. `primitive_at`       — exact 5/9 primitive reversal indexing
  12. `signed_weight`      — exact match to upstream `ForShor` `signedBitWeight` (`PhaseProduct/Statement.lean:1244`)
  13. `charge_occurrences` — overflow-free checked affine accumulation incl. `unit = 0, copies = u64::MAX` (R-06)
  14. `rotation_uses`      — ordinary / shared catalyst / reset preparation uses
  15. `phase_key`          — Rust truncating `Int.tmod` → Lean Euclidean `Int.emod` + exact `Complex.exp` phase invariance (R-07)

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result native_guards

namespace ForShor2.NativeGuardsBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by scalar_tac
private theorem u64_max_val : U64.max = 2 ^ 64 - 1 := by scalar_tac
private theorem i64_min_val : I64.min = -(2 ^ 63 : ℤ) := by scalar_tac
private theorem i64_max_val : I64.max = (2 ^ 63 : ℤ) - 1 := by scalar_tac
private theorem i128_min_val : I128.min = -(2 ^ 127 : ℤ) := by scalar_tac
private theorem i128_max_val : I128.max = (2 ^ 127 : ℤ) - 1 := by scalar_tac

/-- Verus `native_guards::layer_sum(m, d)` = `∑_{k=d}^m (m + 1 - k)`. -/
def layerSum (m d : ℕ) : ℕ :=
  if d > m then 0 else (m + 1 - d) + layerSum m (d + 1)
termination_by m + 1 - d

/-- Upstream `ForShor` `signedBitWeight width i` (`PhaseProduct/Statement.lean:1244`). -/
def signedBitWeight (width i : ℕ) : ℤ :=
  if i + 1 = width then -((2 : ℤ) ^ i) else (2 : ℤ) ^ i

private theorem double_layerSum (m d : ℕ) (hd : d ≤ m + 1) :
    2 * layerSum m d = (m + 1 - d) * (m + 2 - d) := by
  unfold layerSum
  split_ifs with hgt
  · have : m + 1 - d = 0 := by omega
    rw [this]; simp
  · have ih := double_layerSum m (d + 1) (by omega)
    have h1 : m + 1 - (d + 1) = m - d := by omega
    have h2 : m + 2 - (d + 1) = m + 1 - d := by omega
    have h3 : m + 2 - d = 2 + (m - d) := by omega
    rw [h1, h2] at ih
    rw [Nat.mul_add, ih, h3]
    ring
termination_by m + 1 - d

-- ============================================================================
-- 1–4. `iqft_layer`, `qft_control`, `iqft_pairs`, `dyadic_work` (`WB-12`)
-- ============================================================================

/-- **WB-12a (`native_guards::iqft_layer`):** Eligible target count & next distance. -/
theorem s5_iqft_layer_spec (m d : Std.U32) :
    ∃ out : Option (Std.U32 × Std.U32),
      native_guards.iqft_layer m d = ok out ∧
      (out.isSome ↔ 2 ≤ d.val ∧ d.val ≤ m.val ∧ m.val ≤ 1048576) ∧
      (∀ p, out = some p → p.1.val = m.val + 1 - d.val ∧ p.2.val = d.val + 1) :=
  wp_to_exists (by
    unfold native_guards.iqft_layer
    have hu32 := u32_max_val
    by_cases hm : m > 1048576#u32
    · rw [ite_eq_left hm, WP.spec_ok]
      have : 1048576 < m.val := by scalar_tac
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right hm]
      have hmle : m.val ≤ 1048576 := by scalar_tac
      by_cases hd2 : d < 2#u32
      · rw [ite_eq_left hd2, WP.spec_ok]
        have : d.val < 2 := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right hd2]
        have hdge2 : 2 ≤ d.val := by scalar_tac
        by_cases hdm : d > m
        · rw [ite_eq_left hdm, WP.spec_ok]
          have : m.val < d.val := by scalar_tac
          exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
        · rw [ite_eq_right hdm]
          have hdle : d.val ≤ m.val := by scalar_tac
          have h1 : (1#u32 : Std.U32).val = 1 := by decide
          apply WP.spec_bind (U32.add_spec (by omega)); intro i hi
          apply WP.spec_bind (U32.sub_spec (by omega)); intro i1 hi1
          apply WP.spec_bind (U32.add_spec (by omega)); intro i2 hi2
          rw [WP.spec_ok]
          refine ⟨⟨fun _ => ⟨hdge2, hdle, hmle⟩, fun _ => rfl⟩, fun p hp => ?_⟩
          cases hp
          dsimp only
          exact ⟨by omega, by omega⟩)

/-- **WB-12b (`native_guards::qft_control`):** Strict non-aliasing `target < ctrl < m`. -/
theorem s5_qft_control_spec (target d m : Std.U32) :
    ∃ out : Option Std.U32,
      native_guards.qft_control target d m = ok out ∧
      (out.isSome ↔ 2 ≤ d.val ∧ d.val ≤ m.val ∧ m.val ≤ 1048576 ∧ target.val + d.val - 1 < m.val) ∧
      (∀ c, out = some c → target.val < c.val ∧ c.val < m.val ∧ c.val = target.val + d.val - 1) :=
  wp_to_exists (by
    unfold native_guards.qft_control
    have hu32 := u32_max_val
    obtain ⟨o, ho, hiff, hval⟩ := s5_iqft_layer_spec m d
    rw [ho, bind_ok]
    cases o with
    | none =>
      rw [WP.spec_ok]
      have hnot : ¬ (2 ≤ d.val ∧ d.val ≤ m.val ∧ m.val ≤ 1048576) := by
        intro h; have := hiff.mpr h; simp at this
      exact ⟨⟨by simp, fun h => absurd ⟨h.1, h.2.1, h.2.2.1⟩ hnot⟩, by simp⟩
    | some p =>
      rcases p with ⟨count, next⟩
      have hvalid : 2 ≤ d.val ∧ d.val ≤ m.val ∧ m.val ≤ 1048576 := hiff.mp rfl
      obtain ⟨hcnt, _⟩ := hval (count, next) rfl
      dsimp only at hcnt ⊢
      change (if target < count then do let i ← target + d; let i1 ← i - 1#u32; ok (some i1) else ok none) ⦃ _ ⦄
      by_cases hlt : target < count
      · rw [ite_eq_left hlt]
        have htlt : target.val < count.val := by scalar_tac
        have h1 : (1#u32 : Std.U32).val = 1 := by decide
        apply WP.spec_bind (U32.add_spec (by omega)); intro i hi
        apply WP.spec_bind (U32.sub_spec (by omega)); intro i1 hi1
        rw [WP.spec_ok]
        refine ⟨⟨fun _ => ⟨hvalid.1, hvalid.2.1, hvalid.2.2, by omega⟩, fun _ => rfl⟩, fun c hc => ?_⟩
        cases hc
        exact ⟨by omega, by omega, by omega⟩
      · rw [ite_eq_right hlt, WP.spec_ok]
        have htge : count.val ≤ target.val := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩)

/-- **WB-12c (`native_guards::iqft_pairs`):** Exact closed-form triangular sum `m(m-1)/2 = layerSum m 2`. -/
theorem s5_iqft_pairs_spec (m : Std.U32) :
    ∃ out : Option Std.U64,
      native_guards.iqft_pairs m = ok out ∧
      (out.isSome ↔ 1 ≤ m.val ∧ m.val ≤ 1048576) ∧
      (∀ s, out = some s → s.val = m.val * (m.val - 1) / 2 ∧ s.val = layerSum m.val 2) :=
  wp_to_exists (by
    unfold native_guards.iqft_pairs
    have hu64 := u64_max_val
    by_cases hm0 : m = 0#u32
    · rw [ite_eq_left hm0, WP.spec_ok]
      have : m.val = 0 := by rw [hm0]; decide
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right hm0]
      have hm_pos : 1 ≤ m.val := by
        have hne : m.val ≠ 0 := fun hz => hm0 (UScalar.eq_of_val_eq (by simpa using hz))
        omega
      by_cases hmgt : m > 1048576#u32
      · rw [ite_eq_left hmgt, WP.spec_ok]
        have : 1048576 < m.val := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right hmgt]
        have hmle : m.val ≤ 1048576 := by scalar_tac
        simp only [lift, bind_ok]
        have hmcast : (UScalar.cast .U64 m).val = m.val := by scalar_tac
        have h1 : (1#u64 : Std.U64).val = 1 := by decide
        have h2 : (2#u64 : Std.U64).val = 2 := by decide
        have h2ne0 : (2#u64 : Std.U64).val ≠ 0 := by decide
        apply WP.spec_bind (U64.sub_spec (by omega)); intro i hi
        have hprod_le : (UScalar.cast .U64 m).val * i.val ≤ U64.max := by
          have : m.val * (m.val - 1) ≤ 1048576 * 1048576 := Nat.mul_le_mul hmle (by omega)
          rw [hmcast, hi.1, hmcast, h1]; omega
        apply WP.spec_bind (U64.mul_spec hprod_le); intro i1 hi1
        apply WP.spec_bind (U64.div_spec i1 h2ne0); intro i2 hi2
        rw [WP.spec_ok]
        refine ⟨⟨fun _ => ⟨hm_pos, hmle⟩, fun _ => rfl⟩, fun s hs => ?_⟩
        cases hs
        have hi2_val : i2.val = m.val * (m.val - 1) / 2 := by
          rw [hi2, hi1, hmcast, hi.1, hmcast, h1, h2]
        refine ⟨hi2_val, ?_⟩
        have hds := double_layerSum m.val 2 (by omega)
        have hmul_eq : (m.val + 1 - 2) * (m.val + 2 - 2) = m.val * (m.val - 1) := by
          have h1' : m.val + 1 - 2 = m.val - 1 := by omega
          have h2' : m.val + 2 - 2 = m.val := by omega
          rw [h1', h2', mul_comm]
        rw [hmul_eq] at hds
        omega)

private theorem ceil_exp_ge4 (h : ℕ) (hh : 4 ≤ h) :
    2 ^ (2 * h) < (2 ^ h + 4) ^ 2 ∧ (2 ^ h + 4) ^ 2 ≤ 2 ^ (2 * h + 1) := by
  have hx : 16 ≤ 2 ^ h := by
    have : 2 ^ 4 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    omega
  have hsq : (2 ^ h) ^ 2 = 2 ^ (2 * h) := by
    rw [← pow_mul, mul_comm]
  have hsq2 : 2 * (2 ^ h) ^ 2 = 2 ^ (2 * h + 1) := by
    rw [hsq, pow_succ, mul_comm]
  rw [← hsq, ← hsq2]
  constructor <;> nlinarith

/-- **WB-12d (`native_guards::dyadic_work`):** Exact ceiling exponent `2^(k-1) < (2^h + 4)^2 ≤ 2^k`. -/
theorem s5_dyadic_work_spec (n h : Std.U32) :
    ∃ out : Option Std.U32,
      native_guards.dyadic_work n h = ok out ∧
      (out.isSome ↔ 2 ≤ n.val ∧ n.val ≤ 1048576 ∧ 2 ≤ h.val ∧ h.val ≤ 512) ∧
      (∀ w, out = some w →
        w.val = n.val + 2 * h.val - (if h.val ≤ 3 then 0 else 1) ∧
        let k := w.val + 2 - n.val
        0 < k ∧ 2 ^ (k - 1) < (2 ^ h.val + 4) ^ 2 ∧ (2 ^ h.val + 4) ^ 2 ≤ 2 ^ k) :=
  wp_to_exists (by
    unfold native_guards.dyadic_work
    have hu32 := u32_max_val
    by_cases hn2 : n < 2#u32
    · rw [ite_eq_left hn2, WP.spec_ok]
      have : n.val < 2 := by scalar_tac
      exact ⟨⟨by simp, fun hc => by omega⟩, by simp⟩
    · rw [ite_eq_right hn2]
      have hnge2 : 2 ≤ n.val := by scalar_tac
      by_cases hngt : n > 1048576#u32
      · rw [ite_eq_left hngt, WP.spec_ok]
        have : 1048576 < n.val := by scalar_tac
        exact ⟨⟨by simp, fun hc => by omega⟩, by simp⟩
      · rw [ite_eq_right hngt]
        have hnle : n.val ≤ 1048576 := by scalar_tac
        by_cases hh2 : h < 2#u32
        · rw [ite_eq_left hh2, WP.spec_ok]
          have : h.val < 2 := by scalar_tac
          exact ⟨⟨by simp, fun hc => by omega⟩, by simp⟩
        · rw [ite_eq_right hh2]
          have hhge2 : 2 ≤ h.val := by scalar_tac
          by_cases hhgt : h > 512#u32
          · rw [ite_eq_left hhgt, WP.spec_ok]
            have : 512 < h.val := by scalar_tac
            exact ⟨⟨by simp, fun hc => by omega⟩, by simp⟩
          · rw [ite_eq_right hhgt]
            have hhle : h.val ≤ 512 := by scalar_tac
            have h2u : (2#u32 : Std.U32).val = 2 := by decide
            have h1u : (1#u32 : Std.U32).val = 1 := by decide
            by_cases hh3 : h ≤ 3#u32
            · rw [ite_eq_left hh3]
              have hle3 : h.val ≤ 3 := by scalar_tac
              apply WP.spec_bind (U32.mul_spec (by rw [h2u]; omega)); intro i hi
              apply WP.spec_bind (U32.add_spec (by rw [hi, h2u]; omega)); intro i1 hi1
              rw [WP.spec_ok]
              refine ⟨⟨fun _ => ⟨hnge2, hnle, hhge2, hhle⟩, fun _ => rfl⟩, fun w hw => ?_⟩
              cases hw
              have hi1_val : i1.val = n.val + 2 * h.val := by rw [hi1, hi, h2u]
              refine ⟨by simp [hle3, hi1_val], ?_⟩
              dsimp only
              have hk : i1.val + 2 - n.val = 2 * h.val + 2 := by omega
              rw [hk]
              refine ⟨by omega, ?_⟩
              have hcases : h.val = 2 ∨ h.val = 3 := by omega
              rcases hcases with heq | heq <;> rw [heq] <;> decide
            · rw [ite_eq_right hh3]
              have hge4 : 4 ≤ h.val := by scalar_tac
              apply WP.spec_bind (U32.mul_spec (by rw [h2u]; omega)); intro i hi
              apply WP.spec_bind (U32.add_spec (by rw [hi, h2u]; omega)); intro i1 hi1
              apply WP.spec_bind (U32.sub_spec (by rw [hi1, hi, h2u, h1u]; omega)); intro i2 hi2
              rw [WP.spec_ok]
              refine ⟨⟨fun _ => ⟨hnge2, hnle, hhge2, hhle⟩, fun _ => rfl⟩, fun w hw => ?_⟩
              cases hw
              have hi2_val : i2.val = n.val + 2 * h.val - 1 := by rw [hi2.1, hi1, hi, h2u, h1u]
              have hnot3 : ¬ h.val ≤ 3 := by omega
              refine ⟨by simp [hnot3, hi2_val], ?_⟩
              dsimp only
              have hk : i2.val + 2 - n.val = 2 * h.val + 1 := by omega
              rw [hk]
              have hce := ceil_exp_ge4 h.val hge4
              exact ⟨by omega, by simpa using hce.1, hce.2⟩)

-- ============================================================================
-- 5–7. `error_fits`, `owner_fits`, `replace_capacity` (`WB-13`)
-- ============================================================================

/-- **WB-13a (`native_guards::error_fits`):** Overflow-free `u64` error-cap accumulator. -/
theorem s5_error_fits_spec (used next cap : Std.U64) :
    ∃ out : Option Std.U64,
      native_guards.error_fits used next cap = ok out ∧
      (out.isSome ↔ used.val + next.val ≤ cap.val) ∧
      (∀ s, out = some s → s.val = used.val + next.val) :=
  wp_to_exists (by
    unfold native_guards.error_fits
    have hcap_max : cap.val ≤ U64.max := by scalar_tac
    by_cases h1 : used > cap
    · rw [ite_eq_left h1, WP.spec_ok]
      have : cap.val < used.val := by scalar_tac
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right h1]
      have hle1 : used.val ≤ cap.val := by scalar_tac
      apply WP.spec_bind (U64.sub_spec hle1); intro rem hrem
      by_cases h2 : next > rem
      · rw [ite_eq_left h2, WP.spec_ok]
        have : rem.val < next.val := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right h2]
        have hle2 : next.val ≤ rem.val := by scalar_tac
        apply WP.spec_bind (U64.add_spec (by omega)); intro s hs
        rw [WP.spec_ok]
        refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, fun r hr => ?_⟩
        cases hr; exact hs)

/-- **WB-13b (`native_guards::owner_fits`):** Overflow-free per-owner reserve check (`pad + need + 1 ≤ cap`). -/
theorem s5_owner_fits_iff (cap pad need : Std.U64) :
    ∃ okb : Bool,
      native_guards.owner_fits cap pad need = ok okb ∧
      (okb = true ↔ pad.val + need.val + 1 ≤ cap.val) :=
  wp_to_exists (by
    unfold native_guards.owner_fits
    by_cases h1 : pad < cap
    · rw [ite_eq_left h1]
      have hlt : pad.val < cap.val := by scalar_tac
      apply WP.spec_bind (U64.sub_spec (by omega)); intro rem hrem
      rw [WP.spec_ok]
      constructor
      · intro hb
        have : need.val < rem.val := by scalar_tac
        omega
      · intro hle
        have : need.val < rem.val := by omega
        scalar_tac
    · rw [ite_eq_right h1, WP.spec_ok]
      have : cap.val ≤ pad.val := by scalar_tac
      exact ⟨by simp, fun h => by omega⟩)

/-- **WB-13c (`native_guards::replace_capacity`):** Exact max-update & change criterion. -/
theorem s5_replace_capacity_spec (elsewhere old new_ : Std.U64) :
    ∃ out : Std.U64 × Std.U64,
      native_guards.replace_capacity elsewhere old new_ = ok out ∧
      out.1.val = max elsewhere.val old.val ∧
      out.2.val = max elsewhere.val new_.val ∧
      (out.1 ≠ out.2 ↔ old ≠ new_ ∧ (elsewhere.val < old.val ∨ elsewhere.val < new_.val)) :=
  wp_to_exists (by
    unfold native_guards.replace_capacity
    have h1_wp : (if old > elsewhere then ok old else ok elsewhere) ⦃ a => a.val = max elsewhere.val old.val ⦄ := by
      by_cases h : old > elsewhere
      · rw [ite_eq_left h, WP.spec_ok]; have hlt : elsewhere.val < old.val := by scalar_tac
        exact (Nat.max_eq_right (le_of_lt hlt)).symm
      · rw [ite_eq_right h, WP.spec_ok]; have hle : old.val ≤ elsewhere.val := by scalar_tac
        exact (Nat.max_eq_left hle).symm
    apply WP.spec_bind h1_wp; intro a ha
    have h2_wp : (if new_ > elsewhere then ok (a, new_) else ok (a, elsewhere)) ⦃ out =>
        out.1 = a ∧ out.2.val = max elsewhere.val new_.val ⦄ := by
      by_cases h : new_ > elsewhere
      · rw [ite_eq_left h, WP.spec_ok]; have hlt : elsewhere.val < new_.val := by scalar_tac
        exact ⟨rfl, (Nat.max_eq_right (le_of_lt hlt)).symm⟩
      · rw [ite_eq_right h, WP.spec_ok]; have hle : new_.val ≤ elsewhere.val := by scalar_tac
        exact ⟨rfl, (Nat.max_eq_left hle).symm⟩
    refine WP.spec_mono h2_wp fun out ⟨h1, h2⟩ => ?_
    have ho1 : out.1.val = max elsewhere.val old.val := by rw [h1, ha]
    refine ⟨ho1, h2, ?_⟩
    constructor
    · intro hne
      have hval_ne : out.1.val ≠ out.2.val := fun heq => hne (UScalar.eq_of_val_eq heq)
      constructor
      · intro heq; subst heq; omega
      · omega
    · intro ⟨hne, hor⟩ heq
      have hveq : out.1.val = out.2.val := congrArg UScalar.val heq
      have hne_val : old.val ≠ new_.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega)

-- ============================================================================
-- 8–12. `phase_site`, `phase_observed`, `pair_at`, `primitive_at`, `signed_weight` (`WB-14`)
-- ============================================================================

/-- **WB-14a₁ (`native_guards::phase_site`):** Exact Step-1/2/4/5 contract. -/
theorem s5_phase_site_iff (step : Std.U8) (controlled adjoint : Bool) :
    ∃ okb : Bool,
      native_guards.phase_site step controlled adjoint = ok okb ∧
      (okb = true ↔
        (step.val = 1 ∧ controlled = true ∧ adjoint = false) ∨
        (step.val = 2 ∧ controlled = false ∧ adjoint = false) ∨
        (step.val = 4 ∧ controlled = false) ∨
        (step.val = 5 ∧ controlled = true ∧ adjoint = true)) :=
  wp_to_exists (by
    unfold native_guards.phase_site
    split
    · have hs : (1#8#uscalar : Std.U8).val = 1 := by decide
      cases controlled <;> cases adjoint <;> simp [WP.spec_ok, hs]
    · have hs : (2#8#uscalar : Std.U8).val = 2 := by decide
      cases controlled <;> cases adjoint <;> simp [WP.spec_ok, hs]
    · have hs : (4#8#uscalar : Std.U8).val = 4 := by decide
      cases controlled <;> cases adjoint <;> simp [WP.spec_ok, hs]
    · have hs : (5#8#uscalar : Std.U8).val = 5 := by decide
      cases controlled <;> cases adjoint <;> simp [WP.spec_ok, hs]
    · rename_i hne1 hne2 hne4 hne5
      rw [WP.spec_ok]
      have hv1 : (1#8#uscalar : Std.U8).val = 1 := by decide
      have hv2 : (2#8#uscalar : Std.U8).val = 2 := by decide
      have hv4 : (4#8#uscalar : Std.U8).val = 4 := by decide
      have hv5 : (5#8#uscalar : Std.U8).val = 5 := by decide
      have h1 : step.val ≠ 1 := fun h => hne1 (UScalar.eq_of_val_eq (by rw [h, hv1]))
      have h2 : step.val ≠ 2 := fun h => hne2 (UScalar.eq_of_val_eq (by rw [h, hv2]))
      have h4 : step.val ≠ 4 := fun h => hne4 (UScalar.eq_of_val_eq (by rw [h, hv4]))
      have h5 : step.val ≠ 5 := fun h => hne5 (UScalar.eq_of_val_eq (by rw [h, hv5]))
      simp [h1, h2, h4, h5])

/-- **WB-14a₂ (`native_guards::phase_observed`):** Exact Step-1/2/4/5 + observation contract. -/
theorem s5_phase_observed_iff (step : Std.U8) (controlled adjoint second : Bool) :
    ∃ okb : Bool,
      native_guards.phase_observed step controlled adjoint second = ok okb ∧
      (okb = true ↔
        (step.val = 1 ∧ controlled = true ∧ adjoint = false ∧ second = false) ∨
        (step.val = 2 ∧ controlled = false ∧ adjoint = false ∧ second = false) ∨
        (step.val = 4 ∧ controlled = false ∧ adjoint = second) ∨
        (step.val = 5 ∧ controlled = true ∧ adjoint = true ∧ second = false)) :=
  wp_to_exists (by
    unfold native_guards.phase_observed
    obtain ⟨b, hb, hiff⟩ := s5_phase_site_iff step controlled adjoint
    rw [hb, bind_ok]
    cases b with
    | false =>
      rw [ite_eq_right (by decide : ¬ false = true), WP.spec_ok]
      have hnf : ¬ ((step.val = 1 ∧ controlled = true ∧ adjoint = false) ∨
                    (step.val = 2 ∧ controlled = false ∧ adjoint = false) ∨
                    (step.val = 4 ∧ controlled = false) ∨
                    (step.val = 5 ∧ controlled = true ∧ adjoint = true)) := by
        intro h; have := hiff.mpr h; cases this
      constructor
      · intro hf; cases hf
      · intro h
        apply False.elim (hnf ?_)
        rcases h with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    | true =>
      rw [ite_eq_left rfl]
      have hsite := hiff.mp rfl
      by_cases h4 : step = 4#u8
      · rw [ite_eq_left h4, WP.spec_ok]
        have hs4 : step.val = 4 := by rw [h4]; decide
        rcases hsite with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hctrl⟩ | ⟨h5, _⟩
        · omega
        · omega
        · simp [hs4, hctrl]
        · omega
      · rw [ite_eq_right h4, WP.spec_ok]
        have hsne4 : step.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq (by simpa using h))
        rcases hsite with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h4', _⟩ | ⟨h1, h2, h3⟩
        · cases second <;> simp [h1, h2, h3]
        · cases second <;> simp [h1, h2, h3]
        · exact absurd h4' hsne4
        · cases second <;> simp [h1, h2, h3])

/-- **WB-14b₁ (`native_guards::pair_at`):** Bijective `(x × z)` grid & adjoint-reversal indexing. -/
theorem s5_pair_at_spec (x z ordinal : Std.U32) (reverse adjoint : Bool) :
    ∃ out : Option (Std.U32 × Std.U32),
      native_guards.pair_at x z ordinal reverse adjoint = ok out ∧
      (out.isSome ↔ 1 ≤ x.val ∧ x.val ≤ 32 ∧ 1 ≤ z.val ∧ z.val ≤ 32 ∧ ordinal.val < x.val * z.val) ∧
      (∀ p, out = some p →
        p.1.val < x.val ∧ p.2.val < z.val ∧
        p.1.val * z.val + p.2.val =
          if reverse = adjoint then ordinal.val else x.val * z.val - 1 - ordinal.val) :=
  wp_to_exists (by
    unfold native_guards.pair_at
    have hu32 := u32_max_val
    by_cases hx0 : x = 0#u32
    · rw [ite_eq_left hx0, WP.spec_ok]
      have : x.val = 0 := by rw [hx0]; decide
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right hx0]
      have hx_pos : 1 ≤ x.val := by
        have : x.val ≠ 0 := fun h => hx0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      by_cases hxgt : x > 32#u32
      · rw [ite_eq_left hxgt, WP.spec_ok]
        have : 32 < x.val := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right hxgt]
        have hxle : x.val ≤ 32 := by scalar_tac
        by_cases hz0 : z = 0#u32
        · rw [ite_eq_left hz0, WP.spec_ok]
          have : z.val = 0 := by rw [hz0]; decide
          exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
        · rw [ite_eq_right hz0]
          have hz_pos : 1 ≤ z.val := by
            have : z.val ≠ 0 := fun h => hz0 (UScalar.eq_of_val_eq (by simpa using h))
            omega
          by_cases hzgt : z > 32#u32
          · rw [ite_eq_left hzgt, WP.spec_ok]
            have : 32 < z.val := by scalar_tac
            exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
          · rw [ite_eq_right hzgt]
            have hzle : z.val ≤ 32 := by scalar_tac
            have hprod_le : x.val * z.val ≤ 1024 := Nat.mul_le_mul hxle hzle
            have hprod_pos : 1 ≤ x.val * z.val := Nat.mul_pos hx_pos hz_pos
            apply WP.spec_bind (U32.mul_spec (by omega)); intro cnt hcnt
            by_cases hge : ordinal ≥ cnt
            · rw [ite_eq_left hge, WP.spec_ok]
              have : cnt.val ≤ ordinal.val := by scalar_tac
              exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
            · rw [ite_eq_right hge]
              have holt : ordinal.val < cnt.val := by scalar_tac
              have h1u : (1#u32 : Std.U32).val = 1 := by decide
              have hflat_wp :
                  (if (reverse != adjoint) = true then do let i ← cnt - 1#u32; i - ordinal else ok ordinal)
                  ⦃ flat =>
                    flat.val < x.val * z.val ∧
                    flat.val = if reverse = adjoint then ordinal.val else x.val * z.val - 1 - ordinal.val ⦄ := by
                cases reverse <;> cases adjoint <;> simp only [bne_self_eq_false, bne_iff_ne,
                  Bool.false_eq_true, ite_false, ite_true, ne_eq, not_false_eq_true]
                · rw [WP.spec_ok]; exact ⟨by omega, rfl⟩
                · apply WP.spec_bind (U32.sub_spec (by omega)); intro i hi
                  refine WP.spec_mono (U32.sub_spec (by omega)) fun f hf => ⟨by omega, by omega⟩
                · apply WP.spec_bind (U32.sub_spec (by omega)); intro i hi
                  refine WP.spec_mono (U32.sub_spec (by omega)) fun f hf => ?_
                  simp only [Bool.true_eq_false, ite_false]
                  exact ⟨by omega, by omega⟩
                · rw [WP.spec_ok]; exact ⟨by omega, rfl⟩
              apply WP.spec_bind hflat_wp; intro flat ⟨hflt, hfeq⟩
              apply WP.spec_bind (U32.div_spec flat (by omega)); intro row hrow
              apply WP.spec_bind (U32.rem_spec flat (by omega)); intro col hcol
              rw [WP.spec_ok]
              refine ⟨⟨fun _ => ⟨hx_pos, hxle, hz_pos, hzle, by omega⟩, fun _ => rfl⟩, fun p hp => ?_⟩
              cases hp
              have hdm : row.val * z.val + col.val = flat.val := by
                rw [hrow, hcol, mul_comm]
                exact Nat.div_add_mod flat.val z.val
              have hcol_lt : col.val < z.val := by rw [hcol]; exact Nat.mod_lt _ hz_pos
              have hrow_lt : row.val < x.val := by
                by_contra hge'
                push Not at hge'
                have : x.val * z.val ≤ row.val * z.val := Nat.mul_le_mul_right z.val hge'
                omega
              exact ⟨hrow_lt, hcol_lt, by rw [hdm, hfeq]⟩)

/-- **WB-14b₂ (`native_guards::primitive_at`):** Exact 5/9 primitive reversal indexing. -/
theorem s5_primitive_at_spec (controlled adjoint : Bool) (ordinal : Std.U32) :
    ∃ out : Option Std.U32,
      native_guards.primitive_at controlled adjoint ordinal = ok out ∧
      let cnt := if controlled then 9 else 5
      (out.isSome ↔ ordinal.val < cnt) ∧
      (∀ idx, out = some idx → idx.val = if adjoint then cnt - 1 - ordinal.val else ordinal.val) :=
  wp_to_exists (by
    unfold native_guards.primitive_at
    have hcnt_wp :
        (if controlled = true then ok 9#u32 else ok 5#u32) ⦃ c => c.val = if controlled then 9 else 5 ⦄ := by
      cases controlled
      · simp [WP.spec_ok]
      · simp [WP.spec_ok]
    apply WP.spec_bind hcnt_wp; intro c hc
    by_cases hge : ordinal ≥ c
    · rw [ite_eq_left hge, WP.spec_ok]
      have : c.val ≤ ordinal.val := by scalar_tac
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right hge]
      have holt : ordinal.val < c.val := by scalar_tac
      have h1u : (1#u32 : Std.U32).val = 1 := by decide
      cases adjoint with
      | true =>
        simp only [ite_true]
        apply WP.spec_bind (U32.sub_spec (by omega)); intro i hi
        apply WP.spec_bind (U32.sub_spec (by omega)); intro idx hidx
        rw [WP.spec_ok]
        refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, fun r hr => ?_⟩
        cases hr; omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, fun r hr => ?_⟩
        cases hr; rfl)

/-- **WB-14c (`native_guards::signed_weight` = upstream `ForShor` `signedBitWeight`):**
Exact match to `ForShor/ShorVerification/Implementation/PhaseProduct/Statement.lean:1244`. -/
theorem s5_signed_weight_spec (width i : Std.U32) :
    ∃ out : Option Std.I64,
      native_guards.signed_weight width i = ok out ∧
      (out.isSome ↔ 1 ≤ width.val ∧ width.val ≤ 32 ∧ i.val < width.val) ∧
      (∀ w, out = some w → w.val = signedBitWeight width.val i.val) :=
  wp_to_exists (by
    unfold native_guards.signed_weight
    have hu32 := u32_max_val
    have hi64_min := i64_min_val
    have hi64_max := i64_max_val
    by_cases hw0 : width = 0#u32
    · rw [ite_eq_left hw0, WP.spec_ok]
      have : width.val = 0 := by rw [hw0]; decide
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right hw0]
      have hw_pos : 1 ≤ width.val := by
        have : width.val ≠ 0 := fun h => hw0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      by_cases hwgt : width > 32#u32
      · rw [ite_eq_left hwgt, WP.spec_ok]
        have : 32 < width.val := by scalar_tac
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right hwgt]
        have hwle : width.val ≤ 32 := by scalar_tac
        by_cases hige : i ≥ width
        · rw [ite_eq_left hige, WP.spec_ok]
          have : width.val ≤ i.val := by scalar_tac
          exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
        · rw [ite_eq_right hige]
          have hilt : i.val < width.val := by scalar_tac
          have hi31 : i.val ≤ 31 := by omega
          apply WP.spec_bind (U64.ShiftLeft_spec 1#u64 i (by omega)); intro sh ⟨hsh, _⟩
          have h1u64 : (1#u64 : Std.U64).val = 1 := by decide
          have hpow_le : 2 ^ i.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hi31
          have hsh_val : sh.val = 2 ^ i.val := by
            rw [hsh, h1u64, Nat.shiftLeft_eq, one_mul]
            have hsz : U64.size = 2 ^ 64 := by scalar_tac
            rw [hsz]
            exact Nat.mod_eq_of_lt (by omega)
          have hcast_in : (sh.val : ℤ) ≤ IScalar.max .I64 := by
            have : IScalar.max .I64 = (2 ^ 63 : ℤ) - 1 := by scalar_tac
            rw [hsh_val, this]
            have : (2 ^ i.val : ℤ) ≤ (2 ^ 31 : ℤ) := by exact_mod_cast hpow_le
            omega
          apply WP.spec_bind (UScalar.hcast_inBounds_spec .I64 sh hcast_in); intro weight hweight
          have hweight_val : weight.val = (2 : ℤ) ^ i.val := by
            rw [hweight, hsh_val]; norm_cast
          have h1u32 : (1#u32 : Std.U32).val = 1 := by decide
          apply WP.spec_bind (U32.add_spec (by omega)); intro i2 hi2
          by_cases heq : i2 = width
          · rw [ite_eq_left heq]
            have htop : i.val + 1 = width.val := by
              have : i2.val = width.val := congrArg UScalar.val heq
              omega
            have hne_min : weight.val ≠ IScalar.min .I64 := by
              have : IScalar.min .I64 = -(2 ^ 63 : ℤ) := by scalar_tac
              rw [hweight_val, this]
              have : (0 : ℤ) ≤ (2 : ℤ) ^ i.val := by positivity
              omega
            apply WP.spec_bind (HNeg.hNeg.step weight hne_min); intro w1 hw1
            rw [WP.spec_ok]
            refine ⟨⟨fun _ => ⟨hw_pos, hwle, hilt⟩, fun _ => rfl⟩, fun r hr => ?_⟩
            cases hr
            unfold signedBitWeight
            rw [ite_eq_left htop, hw1, hweight_val]
          · rw [ite_eq_right heq, WP.spec_ok]
            have hntop : i.val + 1 ≠ width.val := fun h =>
              heq (UScalar.eq_of_val_eq (by omega))
            refine ⟨⟨fun _ => ⟨hw_pos, hwle, hilt⟩, fun _ => rfl⟩, fun r hr => ?_⟩
            cases hr
            unfold signedBitWeight
            rw [ite_eq_right hntop, hweight_val])

-- ============================================================================
-- 13–15. `charge_occurrences`, `rotation_uses`, `phase_key` (`WB-15`, `R-06`, `R-07`)
-- ============================================================================

/-- **WB-15a (`native_guards::charge_occurrences`, closes Refuter R-06):**
Overflow-free checked affine accumulation, including `unit = 0, copies = u64::MAX → some total`. -/
theorem s5_charge_occurrences_spec (total unit copies : Std.U64) :
    ∃ out : Option Std.U64,
      native_guards.charge_occurrences total unit copies = ok out ∧
      (out.isSome ↔ total.val + unit.val * copies.val ≤ U64.max) ∧
      (∀ s, out = some s → s.val = total.val + unit.val * copies.val) ∧
      (unit = 0#u64 → out = some total) :=
  wp_to_exists (by
    unfold native_guards.charge_occurrences
    simp only [lift, bind_ok]
    have hcm := U64.checked_mul_bv_spec unit copies
    have hmax_eq : core.num.U64.MAX.val = U64.max := by
      have h1 : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
      rw [h1, u64_max_val]
    cases hmul : U64.checked_mul unit copies with
    | none =>
      rw [hmul] at hcm
      dsimp only
      rw [WP.spec_ok]
      refine ⟨⟨by simp, fun hle => by omega⟩, by simp, fun hu0 => ?_⟩
      exfalso
      have huz : unit.val = 0 := by rw [hu0]; decide
      rw [huz, zero_mul] at hcm
      have : 0 ≤ U64.max := Nat.zero_le _
      omega
    | some charge =>
      rw [hmul] at hcm
      dsimp only
      have hch_eq : charge.val = unit.val * copies.val := hcm.2.1
      obtain ⟨o, ho, hiff, hval⟩ := s5_error_fits_spec total charge core.num.U64.MAX
      rw [ho, WP.spec_ok]
      rw [hmax_eq, hch_eq] at hiff
      rw [hch_eq] at hval
      refine ⟨hiff, hval, fun hu0 => ?_⟩
      have huz : unit.val = 0 := by rw [hu0]; decide
      have htot_le : total.val ≤ U64.max := by scalar_tac
      have hsome : o.isSome = true := hiff.mpr (by rw [huz, zero_mul, add_zero]; exact htot_le)
      cases o with
      | none => cases hsome
      | some s =>
        congr 1
        apply UScalar.eq_of_val_eq
        have hs := hval s rfl
        rw [huz, zero_mul, add_zero] at hs
        exact hs)

/-- **WB-15b (`native_guards::rotation_uses`):** Ordinary (0), shared catalyst (1), reset (2) uses. -/
theorem s5_rotation_uses_spec (kind : Std.U8) (calls preparations : Std.U64) :
    ∃ out : Option Std.U64,
      native_guards.rotation_uses kind calls preparations = ok out ∧
      (out.isSome ↔
        (kind.val = 0 ∧ preparations.val = 0) ∨
        (kind.val = 1 ∧ 0 < calls.val ∧ preparations.val = 1) ∨
        (kind.val = 2 ∧ calls.val = preparations.val)) ∧
      (∀ u, out = some u → u.val = if kind.val = 1 then 1 else calls.val) :=
  wp_to_exists (by
    unfold native_guards.rotation_uses
    split
    · have hk : (0#8#uscalar : Std.U8).val = 0 := by decide
      by_cases hp : preparations = 0#u64
      · rw [ite_eq_left hp, WP.spec_ok]
        have hp0 : preparations.val = 0 := by rw [hp]; decide
        refine ⟨⟨fun _ => Or.inl ⟨hk, hp0⟩, fun _ => rfl⟩, fun u hu => ?_⟩
        cases hu; simp [hk]
      · rw [ite_eq_right hp, WP.spec_ok]
        have hpnz : preparations.val ≠ 0 := fun h => hp (UScalar.eq_of_val_eq (by simpa using h))
        exact ⟨⟨by simp, fun hor => by rcases hor with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩, by simp⟩
    · have hk : (1#8#uscalar : Std.U8).val = 1 := by decide
      by_cases hc : calls > 0#u64
      · rw [ite_eq_left hc]
        have hcpos : 0 < calls.val := by scalar_tac
        by_cases hp : preparations = 1#u64
        · rw [ite_eq_left hp, WP.spec_ok]
          have hp1 : preparations.val = 1 := by rw [hp]; decide
          have h1u : (1#u64 : Std.U64).val = 1 := by decide
          refine ⟨⟨fun _ => Or.inr (Or.inl ⟨hk, hcpos, hp1⟩), fun _ => rfl⟩, fun u hu => ?_⟩
          cases hu; simp [hk, h1u]
        · rw [ite_eq_right hp, WP.spec_ok]
          have hpne1 : preparations.val ≠ 1 := fun h => hp (UScalar.eq_of_val_eq (by simpa using h))
          exact ⟨⟨by simp, fun hor => by rcases hor with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> omega⟩, by simp⟩
      · rw [ite_eq_right hc, WP.spec_ok]
        have hc0 : calls.val = 0 := by scalar_tac
        exact ⟨⟨by simp, fun hor => by rcases hor with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> omega⟩, by simp⟩
    · have hk : (2#8#uscalar : Std.U8).val = 2 := by decide
      by_cases hcp : calls = preparations
      · rw [ite_eq_left hcp, WP.spec_ok]
        have heq : calls.val = preparations.val := congrArg UScalar.val hcp
        refine ⟨⟨fun _ => Or.inr (Or.inr ⟨hk, heq⟩), fun _ => rfl⟩, fun u hu => ?_⟩
        cases hu; simp [hk]
      · rw [ite_eq_right hcp, WP.spec_ok]
        have hne : calls.val ≠ preparations.val := fun h => hcp (UScalar.eq_of_val_eq h)
        exact ⟨⟨by simp, fun hor => by rcases hor with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega⟩, by simp⟩
    · rename_i hne0 hne1 hne2
      rw [WP.spec_ok]
      have hv0 : (0#8#uscalar : Std.U8).val = 0 := by decide
      have hv1 : (1#8#uscalar : Std.U8).val = 1 := by decide
      have hv2 : (2#8#uscalar : Std.U8).val = 2 := by decide
      have h0 : kind.val ≠ 0 := fun h => hne0 (UScalar.eq_of_val_eq (by rw [h, hv0]))
      have h1 : kind.val ≠ 1 := fun h => hne1 (UScalar.eq_of_val_eq (by rw [h, hv1]))
      have h2 : kind.val ≠ 2 := fun h => hne2 (UScalar.eq_of_val_eq (by rw [h, hv2]))
      exact ⟨⟨by simp, fun hor => by rcases hor with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩, by simp⟩)

private theorem tmod_bounds (n p : ℤ) (hp : 0 < p) :
    -p < n.tmod p ∧ n.tmod p < p := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hp)
  have hk : 0 < k := by omega
  cases n with
  | ofNat m =>
    have hlt : m % k < k := Nat.mod_lt m hk
    change -(k : ℤ) < ((m % k : ℕ) : ℤ) ∧ ((m % k : ℕ) : ℤ) < (k : ℤ)
    omega
  | negSucc m =>
    have hlt : (m + 1) % k < k := Nat.mod_lt (m + 1) hk
    change -(k : ℤ) < -(((m + 1) % k : ℕ) : ℤ) ∧ -(((m + 1) % k : ℕ) : ℤ) < (k : ℤ)
    omega

private theorem tmod_fix_eq_emod (n p : ℤ) (hp : 0 < p) :
    (if n.tmod p < 0 then n.tmod p + p else n.tmod p) = n % p := by
  have hdm : p * (n.tdiv p) + n.tmod p = n := by
    have := Int.mul_tdiv_add_tmod n p
    omega
  obtain ⟨hgt, hlt⟩ := tmod_bounds n p hp
  by_cases hneg : n.tmod p < 0
  · rw [ite_eq_left hneg]
    have hdecomp : n = p * (n.tdiv p - 1) + (n.tmod p + p) := by linarith
    have hmod_eq : n % p = (n.tmod p + p) % p := by
      conv_lhs => rw [hdecomp]
      rw [Int.mul_add_emod_self_left]
    rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [ite_eq_right hneg]
    have hmod_eq : n % p = (n.tmod p) % p := by
      conv_lhs => rw [← hdm]
      rw [Int.mul_add_emod_self_left]
    rw [hmod_eq, Int.emod_eq_of_lt (by omega) hlt]

/-- **WB-15c (`native_guards::phase_key`, closes Refuter R-07):**
Bridges Rust truncating `i128 %` (`Int.tmod`) to Lean Euclidean `Int.emod` in `[0, 2*den)` AND
proves exact unit-circle complex phase invariance `exp(iπ · num/den) = exp(iπ · res/den)`. -/
theorem s5_phase_key_spec (num : Std.I128) (den : Std.U64) :
    ∃ out : Option (Std.U64 × Std.U64),
      native_guards.phase_key num den = ok out ∧
      (out.isSome ↔ 1 ≤ den.val ∧ den.val ≤ 2 ^ 42 ∧ -(2 ^ 100 : ℤ) ≤ num.val ∧ num.val ≤ 2 ^ 100) ∧
      (∀ p, out = some p →
        p.2 = den ∧
        p.1.val < 2 * den.val ∧
        (p.1.val : ℤ) = num.val % (2 * (den.val : ℤ)) ∧
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((num.val : ℂ) / (den.val : ℂ))) =
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((p.1.val : ℂ) / (den.val : ℂ)))) :=
  wp_to_exists (by
    unfold native_guards.phase_key
    have hi128_min := i128_min_val
    have hi128_max := i128_max_val
    have hu64 := u64_max_val
    have h100_ge0 : (0 : ℤ) ≤ (100#i32 : Std.I32).val := by decide
    have h100_lt : (100#i32 : Std.I32).val < 128 := by decide
    apply WP.spec_bind (I128.ShiftLeft_IScalar_spec 1#i128 100#i32 h100_ge0 h100_lt); intro lim ⟨hlim, _⟩
    have hlim_val : lim.val = (2 ^ 100 : ℤ) := by
      have h1 : (1#i128 : Std.I128).val = 1 := by decide
      have h100n : (100#i32 : Std.I32).toNat = 100 := by decide
      have hsz : I128.size = 2 ^ 128 := by scalar_tac
      rw [hlim, h1, h100n, hsz, Int.shiftLeft_eq, one_mul]
      decide
    by_cases hd0 : den = 0#u64
    · rw [ite_eq_left hd0, WP.spec_ok]
      have : den.val = 0 := by rw [hd0]; decide
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right hd0]
      have hd_pos : 1 ≤ den.val := by
        have : den.val ≠ 0 := fun h => hd0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      have h42_ge0 : (0 : ℤ) ≤ (42#i32 : Std.I32).val := by decide
      have h42_lt : (42#i32 : Std.I32).val < 64 := by decide
      apply WP.spec_bind (U64.ShiftLeft_IScalar_spec 1#u64 42#i32 h42_ge0 h42_lt); intro cap42 ⟨hcap42, _⟩
      have hcap42_val : cap42.val = 2 ^ 42 := by
        have h1 : (1#u64 : Std.U64).val = 1 := by decide
        have h42n : (42#i32 : Std.I32).toNat = 42 := by decide
        have hsz : U64.size = 2 ^ 64 := by scalar_tac
        rw [hcap42, h1, h42n, hsz, Nat.shiftLeft_eq, one_mul]
        exact Nat.mod_eq_of_lt (by decide)
      by_cases hdgt : den > cap42
      · rw [ite_eq_left hdgt, WP.spec_ok]
        have : 2 ^ 42 < den.val := by
          have : cap42.val < den.val := by scalar_tac
          omega
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right hdgt]
        have hdle : den.val ≤ 2 ^ 42 := by
          have : den.val ≤ cap42.val := by scalar_tac
          omega
        have hlim_ne_min : lim.val ≠ IScalar.min .I128 := by
          have : IScalar.min .I128 = -(2 ^ 127 : ℤ) := by scalar_tac
          rw [hlim_val, this]; norm_num
        apply WP.spec_bind (HNeg.hNeg.step lim hlim_ne_min); intro neglim hneglim
        have hneglim_val : neglim.val = -(2 ^ 100 : ℤ) := by rw [hneglim, hlim_val]
        by_cases hnlo : num < neglim
        · rw [ite_eq_left hnlo, WP.spec_ok]
          have : num.val < -(2 ^ 100 : ℤ) := by
            have : num.val < neglim.val := by scalar_tac
            omega
          exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
        · rw [ite_eq_right hnlo]
          have hnge : -(2 ^ 100 : ℤ) ≤ num.val := by
            have : neglim.val ≤ num.val := by scalar_tac
            omega
          by_cases hnhi : num > lim
          · rw [ite_eq_left hnhi, WP.spec_ok]
            have : (2 ^ 100 : ℤ) < num.val := by
              have : lim.val < num.val := by scalar_tac
              omega
            exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
          · rw [ite_eq_right hnhi]
            have hnle : num.val ≤ (2 ^ 100 : ℤ) := by
              have : num.val ≤ lim.val := by scalar_tac
              omega
            have h2u : (2#u64 : Std.U64).val = 2 := by decide
            apply WP.spec_bind (U64.mul_spec (by rw [h2u]; omega)); intro i2 hi2
            have hi2_val : i2.val = 2 * den.val := by rw [hi2, h2u]
            have hcast_per : (i2.val : ℤ) ≤ IScalar.max .I128 := by
              have : IScalar.max .I128 = (2 ^ 127 : ℤ) - 1 := by scalar_tac
              rw [hi2_val, this]; omega
            apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 i2 hcast_per); intro period hperiod
            have hper_val : period.val = 2 * (den.val : ℤ) := by rw [hperiod, hi2_val]; norm_cast
            have hper_pos : 0 < period.val := by omega
            apply WP.spec_bind (I128.rem_spec num (by omega)); intro rem hrem
            obtain ⟨hrem_gt, hrem_lt⟩ := tmod_bounds num.val period.val hper_pos
            rw [← hrem] at hrem_gt hrem_lt
            have hres_wp :
                (if rem < 0#i128 then rem + period else ok rem) ⦃ res =>
                  res.val = num.val % (2 * (den.val : ℤ)) ∧ 0 ≤ res.val ∧ res.val < 2 * (den.val : ℤ) ⦄ := by
              by_cases hrneg : rem < 0#i128
              · rw [ite_eq_left hrneg]
                have hrlt0 : rem.val < 0 := by
                  have : (0#i128 : Std.I128).val = 0 := by decide
                  have : rem.val < (0#i128 : Std.I128).val := by scalar_tac
                  omega
                refine WP.spec_mono (I128.add_spec (by omega) (by omega)) fun res hres => ?_
                have heq : res.val = num.val % (2 * (den.val : ℤ)) := by
                  have htf := tmod_fix_eq_emod num.val period.val hper_pos
                  rw [← hrem, ite_eq_left hrlt0] at htf
                  rw [hres, htf, hper_val]
                exact ⟨heq, by omega, by omega⟩
              · rw [ite_eq_right hrneg, WP.spec_ok]
                have hrge0 : 0 ≤ rem.val := by
                  have : (0#i128 : Std.I128).val = 0 := by decide
                  have : (0#i128 : Std.I128).val ≤ rem.val := by scalar_tac
                  omega
                have heq : rem.val = num.val % (2 * (den.val : ℤ)) := by
                  have htf := tmod_fix_eq_emod num.val period.val hper_pos
                  rw [← hrem, ite_eq_right (by omega : ¬ rem.val < 0)] at htf
                  rw [htf, hper_val]
                exact ⟨heq, hrge0, by omega⟩
            apply WP.spec_bind hres_wp; intro res ⟨hres_mod, hres_lo, hres_hi⟩
            have hcast_u64 : 0 ≤ res.val ∧ res.val ≤ UScalar.max .U64 := by
              have : (UScalar.max .U64 : ℤ) = (2 ^ 64 : ℤ) - 1 := by scalar_tac
              omega
            apply WP.spec_bind (IScalar.hcast_inBounds_spec .U64 res hcast_u64); intro i3 hi3
            rw [WP.spec_ok]
            refine ⟨⟨fun _ => ⟨hd_pos, hdle, hnge, hnle⟩, fun _ => rfl⟩, fun p hp => ?_⟩
            cases hp
            have hp1_int : (i3.val : ℤ) = num.val % (2 * (den.val : ℤ)) := by
              rw [hi3, hres_mod]
            have hp1_lt : i3.val < 2 * den.val := by omega
            refine ⟨rfl, hp1_lt, hp1_int, ?_⟩
            -- Prove Complex.exp(π * I * (num / den)) = Complex.exp(π * I * (res / den))
            set q : ℤ := num.val / (2 * (den.val : ℤ))
            have hdiv : (num.val : ℤ) = (i3.val : ℤ) + 2 * (den.val : ℤ) * q := by
              have h := Int.emod_add_mul_ediv num.val (2 * (den.val : ℤ))
              rw [← hp1_int] at h
              exact h.symm
            have hden_ne : ((den.val : ℂ)) ≠ 0 := by
              exact_mod_cast (by omega : den.val ≠ 0)
            have hdiff :
                (Real.pi : ℂ) * Complex.I * ((num.val : ℂ) / (den.val : ℂ)) =
                  (Real.pi : ℂ) * Complex.I * ((i3.val : ℂ) / (den.val : ℂ)) +
                    (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
              have hnum_c : (num.val : ℂ) = (i3.val : ℂ) + 2 * (den.val : ℂ) * (q : ℂ) := by
                exact_mod_cast hdiv
              rw [hnum_c]
              field_simp [hden_ne]
            rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

end ForShor2.NativeGuardsBridge
