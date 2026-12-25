import RnsArithS5V2Core

/-!
# ForShor 2.0 RNS Stage-(i) / Correlated-Window / $B_{\mathrm{Abel}}$ S5 Rust-to-Lean Bridge
(`RnsArithS5V2Bridge.lean`)

Proves **FULL totality + bidirectional (`↔`)** correspondence theorems directly over all 7 new
Stage-(i) / $B_{\mathrm{Abel}}$ `pub fn`s of the Charon/Aeneas-extracted shipped Verus kernel
`RnsArithS5V2Core.lean` (`crates/kernel/rns_arith_s5_core/src/lib.rs`, commit `2c6d8c8`,
`sha256: 7f920f9b1d9efabdab5faf434d8443f2f7103a0b6b4054eb4b555fecceaedf9c`):
  1. `rns_r_injection_ok` (plus explicit `stage4_crt` refusal & `stage1_window0` requirement)
  2. `rns_correlated_windows_lane_ok` (plus explicit `trimmed_unsigned` requirement on correlated Regev windows)
  3. `rns_retention_ceiling_ok` (plus `stage4_crt`, `eq_a5_refuted_s2`, `abel_stage1_proved`, `none_per_shot` ceilings)
  4. `rns_pmin_guard_ok` (Theorem 3.1 Hypothesis (H1): `p_min(N) > floor(T / 2)`)
  5. `rns_abel_retention_bound_q32` (exact float-free Q32 outward-rounded $B_{\mathrm{Abel}}$ with power-of-2 bracket)
  6. `rns_abel_p_keep_bounds_ppb` (exact inward-rounded ppb rejection & batch-only retention bounds)
  7. `rns_abel_p_keep_ok` (boolean verifier against proved $B_{\mathrm{Abel}}$ ppb retention bounds)

Zero `sorry`, zero custom axioms, compiled with `-DwarningAsError=true`.
-/

namespace ForShor2.RnsArithS5V2Bridge

open Aeneas Aeneas.Std Result ControlFlow rns_arith_s5_core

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
private theorem cast_u64_u128_val (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by scalar_tac
private theorem cast_u128_u64_val (x : Std.U128) (hx : x.val < 2 ^ 64) : (UScalar.cast .U64 x).val = x.val := by
  have h : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
  rw [h, Nat.mod_eq_of_lt hx]

/-- Linear-time elimination of nested `if c then m else ok false` guard chains. -/
private theorem ite_ok_false {c : Prop} [Decidable c] {m : Result Bool} {P : Prop}
    (hm : c → m ⦃ b => b = true ↔ P ⦄) :
    (if c then m else ok false) ⦃ b => b = true ↔ (c ∧ P) ⦄ := by
  split_ifs with hc
  · exact WP.spec_mono (hm hc) (fun b hb => by rw [hb]; exact ⟨fun hp => ⟨hc, hp⟩, fun h => h.2⟩)
  · rw [WP.spec_ok]
    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (hc h.1)⟩

-- ============================================================================
-- 1. `rns_r_injection_ok`
-- ============================================================================

theorem s5_rns_r_injection_ok_iff (is_random_unit : Bool) (r_injection_stage : Std.U8) :
    ∃ r, rns_r_injection_ok is_random_unit r_injection_stage = ok r ∧
      (r = true ↔
        r_injection_stage.val ≠ 4 ∧
        (if is_random_unit = true then r_injection_stage.val = 1 else r_injection_stage.val = 0)) :=
  wp_to_exists (by
    unfold rns_r_injection_ok
    by_cases h4 : r_injection_stage = 4#u8
    · rw [ite_eq_left h4, WP.spec_ok]
      have hv : r_injection_stage.val = 4 := by rw [h4]; rfl
      exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (h.1 hv)⟩
    · rw [ite_eq_right h4]
      have hne4 : r_injection_stage.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq (by simpa using h))
      cases is_random_unit
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, decide_eq_true_eq]
        constructor
        · intro h0; exact ⟨hne4, by rw [h0]; rfl⟩
        · intro h; exact UScalar.eq_of_val_eq (by simpa using h.2)
      · simp only [↓reduceIte, WP.spec_ok, decide_eq_true_eq]
        constructor
        · intro h1; exact ⟨hne4, by rw [h1]; rfl⟩
        · intro h; exact UScalar.eq_of_val_eq (by simpa using h.2))

/-- Stage-4 CRT injection (`r_injection_stage = 4`) is unconditionally forbidden. -/
theorem s5_rns_r_injection_forbids_stage4_crt (is_random_unit : Bool) :
    rns_r_injection_ok is_random_unit 4#u8 = ok false := by
  obtain ⟨r, hok, hiff⟩ := s5_rns_r_injection_ok_iff is_random_unit 4#u8
  have hf : r = false := by
    cases hr : r
    · rfl
    · exfalso; exact (hiff.mp hr).1 rfl
  rw [hf] at hok; exact hok

/-- Random unit `r` strictly requires `stage1_window0` (`r_injection_stage = 1`). -/
theorem s5_rns_r_injection_random_requires_stage1 (r_injection_stage : Std.U8) :
    rns_r_injection_ok true r_injection_stage = ok true ↔ r_injection_stage = 1#u8 := by
  obtain ⟨r, hok, hiff⟩ := s5_rns_r_injection_ok_iff true r_injection_stage
  rw [hok]
  constructor
  · intro h
    have hr : r = true := Result.ok_injective h
    have hv : r_injection_stage.val = 1 := (hiff.mp hr).2
    exact UScalar.eq_of_val_eq (by simpa using hv)
  · intro h1
    have hr : r = true := hiff.mpr ⟨by rw [h1]; decide, by rw [h1]; rfl⟩
    rw [hr]

-- ============================================================================
-- 2. `rns_correlated_windows_lane_ok`
-- ============================================================================

theorem s5_rns_correlated_windows_lane_ok_iff (correlated_windows : Bool) (lane_mode : Std.U8) :
    ∃ r, rns_correlated_windows_lane_ok correlated_windows lane_mode = ok r ∧
      (r = true ↔
        (lane_mode.val = 0 ∨ lane_mode.val = 1) ∧
        (correlated_windows = false ∨ lane_mode.val = 1)) :=
  wp_to_exists (by
    unfold rns_correlated_windows_lane_ok
    by_cases h0 : (lane_mode != 0#u8) = true
    · rw [ite_eq_left h0]
      have hne0 : lane_mode.val ≠ 0 := by
        intro hv; apply (bne_iff_ne.mp h0); exact UScalar.eq_of_val_eq (by simpa using hv)
      by_cases h1 : (lane_mode != 1#u8) = true
      · rw [ite_eq_left h1, WP.spec_ok]
        have hne1 : lane_mode.val ≠ 1 := by
          intro hv; apply (bne_iff_ne.mp h1); exact UScalar.eq_of_val_eq (by simpa using hv)
        exact ⟨fun h => False.elim (Bool.false_ne_true h), fun ⟨hm, _⟩ => by omega⟩
      · rw [ite_eq_right h1]
        have heq1 : lane_mode = 1#u8 := by
          by_contra hne; exact h1 (bne_iff_ne.mpr hne)
        have hv1 : lane_mode.val = 1 := by rw [heq1]; rfl
        cases correlated_windows <;> simp [WP.spec_ok, heq1]
    · rw [ite_eq_right h0]
      have heq0 : lane_mode = 0#u8 := by
        by_contra hne; exact h0 (bne_iff_ne.mpr hne)
      have hv0 : lane_mode.val = 0 := by rw [heq0]; rfl
      cases correlated_windows
      · simp [WP.spec_ok, hv0]
      · simp only [↓reduceIte, WP.spec_ok, decide_eq_true_eq, heq0]
        constructor
        · intro h; exact absurd (congrArg UScalar.val h) (by decide)
        · rintro ⟨_, h | h⟩ <;> simp_all)

/-- Correlated Regev windows strictly require `trimmed_unsigned` (`1`) and refuse `offset_unsigned` (`0`). -/
theorem s5_rns_correlated_windows_requires_trimmed_unsigned (lane_mode : Std.U8) :
    rns_correlated_windows_lane_ok true lane_mode = ok true ↔ lane_mode = 1#u8 := by
  obtain ⟨r, hok, hiff⟩ := s5_rns_correlated_windows_lane_ok_iff true lane_mode
  rw [hok]
  constructor
  · intro h
    have hr : r = true := Result.ok_injective h
    have ⟨_, h2⟩ := hiff.mp hr
    have hv1 : lane_mode.val = 1 := by rcases h2 with h2 | h2; cases h2; exact h2
    exact UScalar.eq_of_val_eq (by simpa using hv1)
  · intro h1
    have hr : r = true := hiff.mpr ⟨Or.inr (by rw [h1]; rfl), Or.inr (by rw [h1]; rfl)⟩
    rw [hr]

-- ============================================================================
-- 3. `rns_retention_ceiling_ok`
-- ============================================================================

def rnsRetentionCeilingSpec
    (claimed_rank : ℕ) (is_random_unit : Bool) (r_injection_stage : ℕ)
    (retention_mode : ℕ) (fixed_torus_unit has_vphase_shortcut used_fallback : Bool) : Prop :=
  r_injection_stage ≠ 4 ∧
  retention_mode ≤ 2 ∧
  if retention_mode = 1 then
    claimed_rank ≤ 2
  else if retention_mode = 2 then
    is_random_unit = true ∧ r_injection_stage = 1 ∧ fixed_torus_unit = false ∧
    claimed_rank ≤ (if has_vphase_shortcut = true then 2 else if used_fallback = true then 4 else 5)
  else
    claimed_rank ≤
      (if has_vphase_shortcut = true ∨ fixed_torus_unit = true ∨
          (is_random_unit = true ∧ r_injection_stage ≠ 1)
       then 2
       else if used_fallback = true then 4 else 5)

theorem s5_rns_retention_ceiling_ok_iff
    (claimed_rank : Std.U8) (is_random_unit : Bool) (r_injection_stage : Std.U8)
    (retention_mode : Std.U8) (fixed_torus_unit has_vphase_shortcut used_fallback : Bool) :
    ∃ r, rns_retention_ceiling_ok claimed_rank is_random_unit r_injection_stage
          retention_mode fixed_torus_unit has_vphase_shortcut used_fallback = ok r ∧
      (r = true ↔ rnsRetentionCeilingSpec claimed_rank.val is_random_unit r_injection_stage.val
        retention_mode.val fixed_torus_unit has_vphase_shortcut used_fallback) :=
  wp_to_exists (by
    unfold rns_retention_ceiling_ok rnsRetentionCeilingSpec
    by_cases h4 : r_injection_stage = 4#u8
    · rw [ite_eq_left h4, WP.spec_ok]
      have hv4 : r_injection_stage.val = 4 := by rw [h4]; rfl
      exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (h.1 hv4)⟩
    · rw [ite_eq_right h4]
      have hne4 : r_injection_stage.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq (by simpa using h))
      by_cases hrm_gt : retention_mode > 2#u8
      · rw [ite_eq_left hrm_gt, WP.spec_ok]
        have hgt : retention_mode.val > 2 := by scalar_tac
        exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => by omega⟩
      · rw [ite_eq_right hrm_gt]
        have hrm_le : retention_mode.val ≤ 2 := by scalar_tac
        by_cases hrm1 : retention_mode = 1#u8
        · rw [ite_eq_left hrm1, WP.spec_ok]
          have hv1 : retention_mode.val = 1 := by rw [hrm1]; rfl
          simp only [hv1, ↓reduceIte, decide_eq_true_eq]
          constructor
          · intro hle; exact ⟨hne4, by omega, by scalar_tac⟩
          · intro ⟨_, _, hle⟩; scalar_tac
        · rw [ite_eq_right hrm1]
          have hne1 : retention_mode.val ≠ 1 := fun h => hrm1 (UScalar.eq_of_val_eq (by simpa using h))
          by_cases hrm2 : retention_mode = 2#u8
          · rw [ite_eq_left hrm2]
            have hv2 : retention_mode.val = 2 := by rw [hrm2]; rfl
            simp only [hv2, show ¬(2 = 1) by omega, ↓reduceIte]
            cases is_random_unit
            · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff, not_and]
              intro _ _ h; cases h
            · simp only [↓reduceIte]
              by_cases hs1 : (r_injection_stage != 1#u8) = true
              · rw [ite_eq_left hs1, WP.spec_ok]
                have hne_s1 : r_injection_stage.val ≠ 1 := by
                  intro hv; apply (bne_iff_ne.mp hs1); exact UScalar.eq_of_val_eq (by simpa using hv)
                exact ⟨fun h => False.elim (Bool.false_ne_true h), fun ⟨_, _, _, h1, _⟩ => False.elim (hne_s1 h1)⟩
              · rw [ite_eq_right hs1]
                have heq_s1 : r_injection_stage = 1#u8 := by
                  by_contra hne; exact hs1 (bne_iff_ne.mpr hne)
                have hvs1 : r_injection_stage.val = 1 := by rw [heq_s1]; rfl
                cases fixed_torus_unit
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases has_vphase_shortcut
                  · cases used_fallback
                    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok, decide_eq_true_eq]
                      constructor
                      · intro hle; exact ⟨hne4, by omega, trivial, hvs1, trivial, by scalar_tac⟩
                      · intro ⟨_, _, _, _, _, hle⟩; scalar_tac
                    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok, decide_eq_true_eq]
                      constructor
                      · intro hle; exact ⟨hne4, by omega, trivial, hvs1, trivial, by scalar_tac⟩
                      · intro ⟨_, _, _, _, _, hle⟩; scalar_tac
                  · simp only [↓reduceIte, bind_ok, WP.spec_ok, decide_eq_true_eq]
                    constructor
                    · intro hle; exact ⟨hne4, by omega, trivial, hvs1, trivial, by scalar_tac⟩
                    · intro ⟨_, _, _, _, _, hle⟩; scalar_tac
                · simp only [↓reduceIte, WP.spec_ok]
                  exact ⟨fun h => False.elim (Bool.false_ne_true h), fun ⟨_, _, _, _, hf, _⟩ => by cases hf⟩
          · rw [ite_eq_right hrm2]
            have hne2 : retention_mode.val ≠ 2 := fun h => hrm2 (UScalar.eq_of_val_eq (by simpa using h))
            simp only [hne1, hne2, ↓reduceIte]
            have hcap :
                (if has_vphase_shortcut then ok 2#u8
                 else if fixed_torus_unit then ok 2#u8
                 else if is_random_unit then
                   if r_injection_stage != 1#u8 then ok 2#u8
                   else if used_fallback then ok 4#u8 else ok 5#u8
                 else if used_fallback then ok 4#u8 else ok 5#u8)
                ⦃ cap => cap.val =
                  if has_vphase_shortcut = true ∨ fixed_torus_unit = true ∨
                     (is_random_unit = true ∧ r_injection_stage.val ≠ 1)
                  then 2 else if used_fallback = true then 4 else 5 ⦄ := by
              cases has_vphase_shortcut
              · cases fixed_torus_unit
                · cases is_random_unit
                  · cases used_fallback <;>
                      (simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_or, false_and]; rfl)
                  · by_cases hs1 : (r_injection_stage != 1#u8) = true
                    · have hne_s1 : r_injection_stage.val ≠ 1 := by
                        intro hv; apply (bne_iff_ne.mp hs1); exact UScalar.eq_of_val_eq (by simpa using hv)
                      simp only [hs1, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_or, true_and]
                      rw [ite_eq_left hne_s1]; rfl
                    · have heq_s1 : r_injection_stage = 1#u8 := by
                        by_contra hne; exact hs1 (bne_iff_ne.mpr hne)
                      have hvs1 : r_injection_stage.val = 1 := by rw [heq_s1]; rfl
                      cases used_fallback <;>
                        (simp only [hs1, hvs1, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_or, true_and, ne_eq, not_true_eq_false]; rfl)
                · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_or, true_or]; rfl
              · simp only [↓reduceIte, WP.spec_ok, true_or]; rfl
            apply WP.spec_bind hcap; intro cap hcap_v
            rw [WP.spec_ok, decide_eq_true_eq]
            constructor
            · intro hle; refine ⟨hne4, hrm_le, ?_⟩; rw [← hcap_v]; scalar_tac
            · intro ⟨_, _, hle⟩; rw [← hcap_v] at hle; scalar_tac)

/-- Stage-4 CRT injection ALWAYS fails the retention ceiling check. -/
theorem s5_rns_retention_ceiling_forbids_stage4_crt
    (claimed_rank : Std.U8) (is_random_unit : Bool) (retention_mode : Std.U8)
    (fixed_torus_unit has_vphase_shortcut used_fallback : Bool) :
    rns_retention_ceiling_ok claimed_rank is_random_unit 4#u8 retention_mode
      fixed_torus_unit has_vphase_shortcut used_fallback = ok false := by
  obtain ⟨r, hok, hiff⟩ := s5_rns_retention_ceiling_ok_iff claimed_rank is_random_unit 4#u8
    retention_mode fixed_torus_unit has_vphase_shortcut used_fallback
  have hf : r = false := by
    cases hr : r
    · rfl
    · exfalso; exact (hiff.mp hr).1 rfl
  rw [hf] at hok; exact hok

/-- `eq_a5_refuted_s2` (`retention_mode = 1`) strictly enforces S2 ceiling (`claimed_rank ≤ 2`). -/
theorem s5_rns_retention_eq_a5_capped_s2
    (claimed_rank : Std.U8) (is_random_unit : Bool) (r_injection_stage : Std.U8)
    (fixed_torus_unit has_vphase_shortcut used_fallback : Bool)
    (hok : rns_retention_ceiling_ok claimed_rank is_random_unit r_injection_stage 1#u8
      fixed_torus_unit has_vphase_shortcut used_fallback = ok true) :
    claimed_rank.val ≤ 2 := by
  obtain ⟨r, hr, hiff⟩ := s5_rns_retention_ceiling_ok_iff claimed_rank is_random_unit
    r_injection_stage 1#u8 fixed_torus_unit has_vphase_shortcut used_fallback
  have ht : r = true := Result.ok_injective (hr.symm.trans hok)
  have hsp := hiff.mp ht
  unfold rnsRetentionCeilingSpec at hsp
  have hv1 : (1#u8 : Std.U8).val = 1 := rfl
  simpa [hv1] using hsp.2.2

/-- `abel_stage1_proved` (`retention_mode = 2`) requires random unit + `stage1_window0` + non-fixed torus
    and permits `S5` (`claimed_rank ≤ 5`), while capping V-PHASE shortcuts at `S2` and fallbacks at `S4`. -/
theorem s5_rns_retention_abel_stage1_requires_and_caps
    (claimed_rank : Std.U8) (is_random_unit : Bool) (r_injection_stage : Std.U8)
    (fixed_torus_unit has_vphase_shortcut used_fallback : Bool)
    (hok : rns_retention_ceiling_ok claimed_rank is_random_unit r_injection_stage 2#u8
      fixed_torus_unit has_vphase_shortcut used_fallback = ok true) :
    is_random_unit = true ∧ r_injection_stage = 1#u8 ∧ fixed_torus_unit = false ∧
    claimed_rank.val ≤ (if has_vphase_shortcut = true then 2 else if used_fallback = true then 4 else 5) := by
  obtain ⟨r, hr, hiff⟩ := s5_rns_retention_ceiling_ok_iff claimed_rank is_random_unit
    r_injection_stage 2#u8 fixed_torus_unit has_vphase_shortcut used_fallback
  have ht : r = true := Result.ok_injective (hr.symm.trans hok)
  have hsp := hiff.mp ht
  unfold rnsRetentionCeilingSpec at hsp
  have hv2 : (2#u8 : Std.U8).val = 2 := rfl
  simp only [hv2, show ¬(2 = 1) by omega, ↓reduceIte] at hsp
  rcases hsp.2.2 with ⟨hru, hs1, hft, hcr⟩
  exact ⟨hru, UScalar.eq_of_val_eq (by simpa using hs1), hft, hcr⟩

/-- Promoted `abel_stage1_proved` permits `S5` (`5#u8`) when Stage-(i) Window-0 is active without fallback/V-PHASE. -/
theorem s5_rns_retention_abel_stage1_permits_s5 :
    rns_retention_ceiling_ok 5#u8 true 1#u8 2#u8 false false false = ok true := by
  obtain ⟨r, hr, hiff⟩ := s5_rns_retention_ceiling_ok_iff 5#u8 true 1#u8 2#u8 false false false
  rw [hr, hiff.mpr (by unfold rnsRetentionCeilingSpec; decide)]

/-- `abel_stage1_proved` under `used_fallback = true` remains strictly capped at `S4` (`claimed_rank ≤ 4`). -/
theorem s5_rns_retention_abel_stage1_fallback_capped_s4
    (claimed_rank : Std.U8) (is_random_unit : Bool) (r_injection_stage : Std.U8)
    (fixed_torus_unit has_vphase_shortcut : Bool)
    (hok : rns_retention_ceiling_ok claimed_rank is_random_unit r_injection_stage 2#u8
      fixed_torus_unit has_vphase_shortcut true = ok true) :
    claimed_rank.val ≤ 4 := by
  have hcr := (s5_rns_retention_abel_stage1_requires_and_caps claimed_rank is_random_unit
    r_injection_stage fixed_torus_unit has_vphase_shortcut true hok).2.2.2
  cases has_vphase_shortcut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcr <;> omega

/-- `abel_stage1_proved` under `has_vphase_shortcut = true` remains strictly capped at `S2` (`claimed_rank ≤ 2`). -/
theorem s5_rns_retention_abel_stage1_vphase_capped_s2
    (claimed_rank : Std.U8) (is_random_unit : Bool) (r_injection_stage : Std.U8)
    (fixed_torus_unit used_fallback : Bool)
    (hok : rns_retention_ceiling_ok claimed_rank is_random_unit r_injection_stage 2#u8
      fixed_torus_unit true used_fallback = ok true) :
    claimed_rank.val ≤ 2 := by
  have hcr := (s5_rns_retention_abel_stage1_requires_and_caps claimed_rank is_random_unit
    r_injection_stage fixed_torus_unit true used_fallback hok).2.2.2
  simpa using hcr

/-- Any `fixed_torus_unit = true` route remains permanently capped at `S2` (`claimed_rank ≤ 2`) across all retention modes. -/
theorem s5_rns_retention_fixed_torus_capped_s2
    (claimed_rank : Std.U8) (is_random_unit : Bool) (r_injection_stage retention_mode : Std.U8)
    (has_vphase_shortcut used_fallback : Bool)
    (hok : rns_retention_ceiling_ok claimed_rank is_random_unit r_injection_stage retention_mode
      true has_vphase_shortcut used_fallback = ok true) :
    claimed_rank.val ≤ 2 := by
  obtain ⟨r, hr, hiff⟩ := s5_rns_retention_ceiling_ok_iff claimed_rank is_random_unit
    r_injection_stage retention_mode true has_vphase_shortcut used_fallback
  have ht : r = true := Result.ok_injective (hr.symm.trans hok)
  have hsp := hiff.mp ht
  unfold rnsRetentionCeilingSpec at hsp
  rcases hsp with ⟨_, _, hmode⟩
  by_cases h1 : retention_mode.val = 1
  · simp only [h1, ↓reduceIte] at hmode; exact hmode
  · by_cases h2 : retention_mode.val = 2
    · simp only [h2, ↓reduceIte] at hmode; cases hmode.2.2.1
    · simp only [h1, h2, true_or, or_true, ↓reduceIte] at hmode; exact hmode

-- ============================================================================
-- 4. `rns_pmin_guard_ok`
-- ============================================================================

theorem s5_rns_pmin_guard_ok_iff (t_mod p_min_lower : Std.U64) :
    ∃ r, rns_pmin_guard_ok t_mod p_min_lower = ok r ∧
      (r = true ↔
        2 ≤ t_mod.val ∧ t_mod.val ≤ 1152921504606846976 ∧ p_min_lower.val > t_mod.val / 2) :=
  wp_to_exists (by
    unfold rns_pmin_guard_ok
    by_cases hlt : t_mod < 2#u64
    · rw [ite_eq_left hlt, WP.spec_ok]
      have : t_mod.val < 2 := by scalar_tac
      exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => by omega⟩
    · rw [ite_eq_right hlt]
      by_cases hgt : t_mod > 1152921504606846976#u64
      · rw [ite_eq_left hgt, WP.spec_ok]
        have : t_mod.val > 1152921504606846976 := by scalar_tac
        exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => by omega⟩
      · rw [ite_eq_right hgt]
        have ht1 : 2 ≤ t_mod.val := by scalar_tac
        have ht2 : t_mod.val ≤ 1152921504606846976 := by scalar_tac
        apply WP.spec_bind (U64.div_spec t_mod (by decide : (2#u64 : Std.U64).val ≠ 0))
        intro i hi
        rw [WP.spec_ok, decide_eq_true_eq]
        have hiv : i.val = t_mod.val / 2 := by simpa using hi
        constructor
        · intro hpg; exact ⟨ht1, ht2, by scalar_tac⟩
        · intro ⟨_, _, hpg⟩; scalar_tac)

-- ============================================================================
-- 5. `ceil_div_pow2_bits` & `rns_abel_retention_bound_q32`
-- ============================================================================

def ceilDivNat (num den : ℕ) : ℕ :=
  if den = 0 then 0 else (num + den - 1) / den

def abelUQ48Ceil (u_num u_den : ℕ) : ℕ :=
  ceilDivNat (u_num * 2 ^ 48) u_den

def abelBoundWithLog2 (u_num u_den log2_inv_u_q32 : ℕ) : ℕ :=
  let u_q48 := abelUQ48Ceil u_num u_den
  let u_ln2_pi_q48 := ceilDivNat (u_q48 * 947622687) 4294967296
  let bracket := log2_inv_u_q32 + 14251554444
  let raw := ceilDivNat (u_ln2_pi_q48 * bracket) 281474976710656
  if raw > 4294967296 then 4294967296 else raw

private theorem ceilDivNat_eq_of_div_rem {num den q rem : ℕ}
    (hden : 1 ≤ den) (hrem : rem < den) (heq : q * den + rem = num) :
    ceilDivNat num den = if rem > 0 then q + 1 else q := by
  unfold ceilDivNat
  rw [ite_eq_right (by omega : den ≠ 0)]
  by_cases hr : rem > 0
  · rw [ite_eq_left hr]
    have hnum : num + den - 1 = (rem - 1) + den * (q + 1) := by
      have : den * (q + 1) = q * den + den := by ring
      omega
    rw [hnum, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  · rw [ite_eq_right hr]
    have hr0 : rem = 0 := by omega
    rw [hr0, add_zero] at heq
    by_cases hq0 : q = 0
    · subst hq0; simp at heq; subst heq
      exact Nat.div_eq_of_lt (by omega)
    · have hnum : num + den - 1 = (den - 1) + den * q := by
        have hpos : 1 ≤ q * den := Nat.mul_pos (by omega) hden
        have hcomm : den * q = q * den := by ring
        omega
      rw [hnum, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

private theorem ceil_div_pow2_bits_loop_spec (num den : Std.U128) (bits : Std.U64)
    (hden1 : 1 ≤ den.val) (hden2 : den.val ≤ 2 ^ 120) (hnum : num.val < den.val)
    (hbits : bits.val ≤ 48) :
    ceil_div_pow2_bits_loop den bits 0#u128 num 0#u64 ⦃ qr =>
      qr.1.val < 2 ^ bits.val ∧ qr.2.val < den.val ∧
      qr.1.val * den.val + qr.2.val = num.val * 2 ^ bits.val ⦄ := by
  unfold ceil_div_pow2_bits_loop
  apply loop.spec_decr_nat
    (measure := fun st : Std.U128 × Std.U128 × Std.U64 => bits.val - st.2.2.val)
    (inv := fun st : Std.U128 × Std.U128 × Std.U64 =>
      st.2.2.val ≤ bits.val ∧ st.1.val < 2 ^ st.2.2.val ∧ st.2.1.val < den.val ∧
      st.1.val * den.val + st.2.1.val = num.val * 2 ^ st.2.2.val)
  · rintro ⟨q0, r0, k0⟩ ⟨hk0, hq0, hr0, heq0⟩
    dsimp only at hk0 hq0 hr0 heq0 ⊢
    unfold ceil_div_pow2_bits_loop.body
    by_cases hlt : k0 < bits
    · rw [ite_eq_left hlt]
      have hkv : k0.val < bits.val := by scalar_tac
      have h2v : (2#u128 : Std.U128).val = 2 := rfl
      have hr2_b : r0.val * (2#u128 : Std.U128).val ≤ U128.max := by
        rw [u128_max_val, h2v]; omega
      apply WP.spec_bind (U128.mul_spec hr2_b); intro rem2 hrem2
      have hp_le : 2 ^ k0.val ≤ 2 ^ 48 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq2_b : q0.val * (2#u128 : Std.U128).val ≤ U128.max := by
        rw [u128_max_val, h2v]; omega
      apply WP.spec_bind (U128.mul_spec hq2_b); intro q2 hq2
      have hrem2_v : rem2.val = r0.val * 2 := by rw [hrem2, h2v]
      have hq2_v : q2.val = q0.val * 2 := by rw [hq2, h2v]
      have hstep_spec :
          (if rem2 >= den then do
             let rem3 ← rem2 - den
             let q3 ← q2 + 1#u128
             ok (q3, rem3)
           else ok (q2, rem2)) ⦃ p =>
            p.1.val < 2 ^ (k0.val + 1) ∧ p.2.val < den.val ∧
            p.1.val * den.val + p.2.val = num.val * 2 ^ (k0.val + 1) ⦄ := by
        have hpow_s : 2 ^ (k0.val + 1) = 2 ^ k0.val * 2 := Nat.pow_succ _ _
        by_cases hge : rem2 >= den
        · rw [ite_eq_left hge]
          have hge_v : den.val ≤ rem2.val := by scalar_tac
          apply WP.spec_bind (U128.sub_spec hge_v); intro rem3 hrem3
          have h1v : (1#u128 : Std.U128).val = 1 := rfl
          have hq3_b : q2.val + (1#u128 : Std.U128).val ≤ U128.max := by
            rw [u128_max_val, hq2_v, h1v]; omega
          apply WP.spec_bind (U128.add_spec hq3_b); intro q3 hq3
          rw [WP.spec_ok]; dsimp only
          have hq3_v : q3.val = q0.val * 2 + 1 := by rw [hq3, hq2_v, h1v]
          have hrem3_v : rem3.val = r0.val * 2 - den.val := by rw [hrem3.1, hrem2_v]
          refine ⟨by rw [hq3_v, hpow_s]; omega, by omega, ?_⟩
          rw [hq3_v, hrem3_v, hpow_s]
          have hlin : (q0.val * 2 + 1) * den.val + (r0.val * 2 - den.val) = (q0.val * den.val + r0.val) * 2 := by
            have : den.val ≤ r0.val * 2 := by omega
            have h1 : (q0.val * 2 + 1) * den.val = q0.val * den.val * 2 + den.val := by ring
            omega
          rw [hlin, heq0]; ring
        · rw [ite_eq_right hge, WP.spec_ok]; dsimp only
          have hlt_v : rem2.val < den.val := by scalar_tac
          refine ⟨by rw [hq2_v, hpow_s]; omega, hlt_v, ?_⟩
          rw [hq2_v, hrem2_v, hpow_s]
          have hlin : q0.val * 2 * den.val + r0.val * 2 = (q0.val * den.val + r0.val) * 2 := by ring
          rw [hlin, heq0]; ring
      apply WP.spec_bind hstep_spec; intro p hp
      have hk1_b : k0.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hk1_b); intro k1 hk1
      rw [WP.spec_ok]; dsimp only
      have hk1_v : k1.val = k0.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      rw [hk1_v]; exact ⟨⟨by omega, hp.1, hp.2.1, hp.2.2⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only
      have hkeq : k0.val = bits.val := by scalar_tac
      rw [hkeq] at hq0 heq0
      exact ⟨hq0, hr0, heq0⟩
  · refine ⟨Nat.zero_le _, by dsimp only; decide, hnum, ?_⟩
    dsimp only
    have h0a : (0#u128 : Std.U128).val = 0 := rfl
    have h0b : (0#u64 : Std.U64).val = 0 := rfl
    simp [h0a, h0b]

private theorem ceil_div_pow2_bits_spec (num den : Std.U128) (bits : Std.U64)
    (hden1 : 1 ≤ den.val) (hden2 : den.val ≤ 2 ^ 120) (hnum : num.val < den.val)
    (hbits : bits.val ≤ 48) :
    ceil_div_pow2_bits num den bits ⦃ q =>
      q.val ≤ 2 ^ bits.val ∧ q.val = ceilDivNat (num.val * 2 ^ bits.val) den.val ⦄ := by
  unfold ceil_div_pow2_bits
  apply WP.spec_bind (ceil_div_pow2_bits_loop_spec num den bits hden1 hden2 hnum hbits)
  rintro ⟨q, rem⟩ ⟨hq, hrem, heq⟩
  dsimp only [Aeneas.Std.uncurry] at hq hrem heq ⊢
  have hceil := ceilDivNat_eq_of_div_rem hden1 hrem heq
  have hp_le : 2 ^ bits.val ≤ 2 ^ 48 := Nat.pow_le_pow_right (by norm_num) hbits
  by_cases hgt : rem > 0#u128
  · rw [ite_eq_left hgt]
    have hrv : rem.val > 0 := by scalar_tac
    have h1v : (1#u128 : Std.U128).val = 1 := rfl
    have hqb : q.val + (1#u128 : Std.U128).val ≤ U128.max := by rw [u128_max_val, h1v]; omega
    refine WP.spec_mono (U128.add_spec hqb) (fun out hout => ?_)
    rw [hceil, ite_eq_left hrv, hout, h1v]; exact ⟨by omega, rfl⟩
  · rw [ite_eq_right hgt, WP.spec_ok]
    have hrv : ¬(rem.val > 0) := by scalar_tac
    rw [hceil, ite_eq_right hrv]; exact ⟨by omega, rfl⟩

private theorem abel_loop0_spec (u_num u_den half_den : Std.U128)
    (hnum1 : 1 ≤ u_num.val) (hlt : u_num.val < u_den.val) (hden_le : u_den.val ≤ 2 ^ 120)
    (hhalf : half_den.val = u_den.val / 2) :
    rns_abel_retention_bound_q32_loop0 0#u64 u_num half_den ⦃ st =>
      st.1.val ≤ 120 ∧ 1 ≤ st.2.val ∧ st.2.val ≤ u_den.val ∧
      st.2.val = u_num.val * 2 ^ st.1.val ∧
      (st.1.val = 120 ∧ st.2.val ≤ half_den.val ∨ half_den.val < st.2.val) ⦄ := by
  unfold rns_abel_retention_bound_q32_loop0
  apply loop.spec_decr_nat
    (measure := fun st : Std.U64 × Std.U128 => 120 - st.1.val)
    (inv := fun st : Std.U64 × Std.U128 =>
      st.1.val ≤ 120 ∧ 1 ≤ st.2.val ∧ st.2.val ≤ u_den.val ∧
      st.2.val = u_num.val * 2 ^ st.1.val)
  · rintro ⟨e0, s0⟩ ⟨he0, hs01, hs0u, heq0⟩
    dsimp only at he0 hs01 hs0u heq0 ⊢
    unfold rns_abel_retention_bound_q32_loop0.body
    by_cases hle : s0 <= half_den
    · rw [ite_eq_left hle]
      have hs0h : s0.val ≤ half_den.val := by scalar_tac
      by_cases hel : e0 < 120#u64
      · rw [ite_eq_left hel]
        have he_lt : e0.val < 120 := by scalar_tac
        have h2v : (2#u128 : Std.U128).val = 2 := rfl
        have hsb : s0.val * (2#u128 : Std.U128).val ≤ U128.max := by
          rw [u128_max_val, h2v]; omega
        apply WP.spec_bind (U128.mul_spec hsb); intro s1 hs1
        have h1v : (1#u64 : Std.U64).val = 1 := rfl
        have heb : e0.val + (1#u64 : Std.U64).val ≤ U64.max := by
          rw [u64_max_val, h1v]; omega
        apply WP.spec_bind (U64.add_spec heb); intro e1 he1
        rw [WP.spec_ok]; dsimp only
        have hs1_v : s1.val = s0.val * 2 := by rw [hs1, h2v]
        have he1_v : e1.val = e0.val + 1 := by rw [he1, h1v]
        have heq1 : s1.val = u_num.val * 2 ^ e1.val := by
          rw [hs1_v, heq0, he1_v, Nat.pow_succ]; ring
        exact ⟨⟨by omega, by omega, by omega, heq1⟩, by omega⟩
      · rw [ite_eq_right hel, WP.spec_ok]; dsimp only
        have he120 : e0.val = 120 := by scalar_tac
        exact ⟨he0, hs01, hs0u, heq0, Or.inl ⟨he120, hs0h⟩⟩
    · rw [ite_eq_right hle, WP.spec_ok]; dsimp only
      have hs0gt : half_den.val < s0.val := by scalar_tac
      exact ⟨he0, hs01, hs0u, heq0, Or.inr hs0gt⟩
  · refine ⟨by dsimp only; decide, hnum1, Nat.le_of_lt hlt, ?_⟩
    dsimp only
    have h0b : (0#u64 : Std.U64).val = 0 := rfl
    simp [h0b]

private theorem abel_sq_loop1_spec (q32_u128 two_q32 y : Std.U128)
    (hq32 : q32_u128.val = 4294967296) (htwo : two_q32.val = 8589934592)
    (hy1 : 4294967296 ≤ y.val) (hy2 : y.val < 8589934592) :
    rns_abel_retention_bound_q32_loop1 q32_u128 two_q32 y 0#u64 0#u64 ⦃ r =>
      r.val + 1 ≤ 4294967296 ⦄ := by
  unfold rns_abel_retention_bound_q32_loop1
  apply loop.spec_decr_nat
    (measure := fun st : Std.U128 × Std.U64 × Std.U64 => 32 - st.2.2.val)
    (inv := fun st : Std.U128 × Std.U64 × Std.U64 =>
      st.2.2.val ≤ 32 ∧ 4294967296 ≤ st.1.val ∧ st.1.val < 8589934592 ∧
      st.2.1.val + 2 ^ (32 - st.2.2.val) ≤ 4294967296)
  · rintro ⟨y0, lf0, step0⟩ ⟨hs0, hy01, hy02, hlf0⟩
    dsimp only at hs0 hy01 hy02 hlf0 ⊢
    unfold rns_abel_retention_bound_q32_loop1.body
    by_cases hlt : step0 < 32#u64
    · rw [ite_eq_left hlt]
      have hsv : step0.val < 32 := by scalar_tac
      have hsub_b : step0.val ≤ (31#u64 : Std.U64).val := by have : (31#u64).val = 31 := rfl; omega
      apply WP.spec_bind (U64.sub_spec hsub_b); intro bit_shift hbs
      have hbs_v : bit_shift.val = 31 - step0.val := by have : (31#u64).val = 31 := rfl; omega
      have hshl_spec : (1#u64 <<< bit_shift) ⦃ bit => bit.val = 2 ^ bit_shift.val ⦄ := by
        have h1 : (1#u64 <<< bit_shift) ⦃ v => v.val = (1 * 2 ^ bit_shift.val) % 2 ^ 64 ⦄ := by step*
        have hlt64 : 2 ^ bit_shift.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact WP.spec_mono h1 (fun v hv => by rw [one_mul, Nat.mod_eq_of_lt hlt64] at hv; exact hv)
      apply WP.spec_bind hshl_spec; intro bit hbit
      have hyy_b : y0.val * y0.val ≤ U128.max := by rw [u128_max_val]; nlinarith
      apply WP.spec_bind (U128.mul_spec hyy_b); intro i hi
      have h1u128 : (1#u128 : Std.U128).val = 1 := rfl
      have hsub1 : (1#u128 : Std.U128).val ≤ q32_u128.val := by omega
      apply WP.spec_bind (U128.sub_spec hsub1); intro i1 hi1
      have hi2_b : i.val + i1.val ≤ U128.max := by rw [u128_max_val, hi, hi1.1, hq32, h1u128]; nlinarith
      apply WP.spec_bind (U128.add_spec hi2_b); intro i2 hi2
      apply WP.spec_bind (U128.div_spec i2 (by omega : q32_u128.val ≠ 0)); intro sq hsq
      have hsq_v : sq.val = (y0.val * y0.val + 4294967295) / 4294967296 := by
        rw [hsq, hi2, hi, hi1.1, hq32, h1u128]
      have hsq_lo : 4294967296 ≤ sq.val := by
        rw [hsq_v]; apply (Nat.le_div_iff_mul_le (by norm_num)).mpr; nlinarith
      have hsq_hi : sq.val ≤ 4 * 4294967296 - 3 := by
        rw [hsq_v]; apply Nat.div_le_of_le_mul; nlinarith
      have hpow2_step : 2 ^ (32 - step0.val) = 2 * 2 ^ (31 - step0.val) := by
        rw [show 32 - step0.val = (31 - step0.val) + 1 by omega, Nat.pow_succ, mul_comm]
      have hpair_spec :
          (if sq >= two_q32 then do
             let lf2 ← lf0 + bit
             let i3 ← sq + 1#u128
             let y2 ← i3 / 2#u128
             ok (y2, lf2)
           else ok (sq, lf0)) ⦃ p =>
            4294967296 ≤ p.1.val ∧ p.1.val < 8589934592 ∧
            p.2.val + 2 ^ (31 - step0.val) ≤ 4294967296 ⦄ := by
        by_cases hge : sq >= two_q32
        · rw [ite_eq_left hge]
          have hsq_ge : 8589934592 ≤ sq.val := by scalar_tac
          have hfb : lf0.val + bit.val ≤ U64.max := by rw [u64_max_val, hbit, hbs_v]; omega
          apply WP.spec_bind (U64.add_spec hfb); intro lf2 hlf2
          have hsq1_b : sq.val + (1#u128 : Std.U128).val ≤ U128.max := by rw [u128_max_val, h1u128]; omega
          apply WP.spec_bind (U128.add_spec hsq1_b); intro i3 hi3
          apply WP.spec_bind (U128.div_spec i3 (by decide : (2#u128 : Std.U128).val ≠ 0)); intro y2 hy2_d
          rw [WP.spec_ok]; dsimp only
          have h2u128 : (2#u128 : Std.U128).val = 2 := rfl
          have hy2_v : y2.val = (sq.val + 1) / 2 := by rw [hy2_d, hi3, h1u128, h2u128]
          exact ⟨by omega, by omega, by rw [hlf2, hbit, hbs_v]; omega⟩
        · rw [ite_eq_right hge, WP.spec_ok]; dsimp only
          have hsq_lt : sq.val < 8589934592 := by scalar_tac
          exact ⟨hsq_lo, hsq_lt, by omega⟩
      apply WP.spec_bind hpair_spec; intro p hp
      have hsb : step0.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hsb); intro step1 hstep1
      rw [WP.spec_ok]; dsimp only
      have hs1_v : step1.val = step0.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      exact ⟨⟨by omega, hp.1, hp.2.1, by rw [hs1_v, show 32 - (step0.val + 1) = 31 - step0.val by omega]; exact hp.2.2⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only
      have hseq : step0.val = 32 := by scalar_tac
      rw [hseq] at hlf0; norm_num at hlf0; exact hlf0
  · exact ⟨by dsimp only; decide, hy1, hy2, by dsimp only; decide⟩

private theorem abel_sq_loop2_eq :
    rns_abel_retention_bound_q32_loop2 = rns_abel_retention_bound_q32_loop1 := rfl

private theorem abel_finish_spec (u_num u_den q32_u128 : Std.U128) (log2_inv_u_q32 : Std.U64)
    (hnum1 : 1 ≤ u_num.val) (hlt : u_num.val < u_den.val) (hden_le : u_den.val ≤ 2 ^ 120)
    (hq32 : q32_u128.val = 4294967296) (hl_le : log2_inv_u_q32.val ≤ 121 * 4294967296) :
    (do
      let u_q48 ← ceil_div_pow2_bits u_num u_den 48#u64
      let i5 ← u_q48 * UScalar.cast .U128 947622687#u64
      let i6 ← q32_u128 - 1#u128
      let i7 ← i5 + i6
      let u_ln2_pi_q48 ← i7 / q32_u128
      let bracket_q32 ← UScalar.cast .U128 log2_inv_u_q32 + UScalar.cast .U128 14251554444#u64
      let prod ← u_ln2_pi_q48 * bracket_q32
      let i10 ← 281474976710656#u128 - 1#u128
      let i11 ← prod + i10
      let raw_b_q32 ← i11 / 281474976710656#u128
      if raw_b_q32 > q32_u128 then ok (some 4294967296#u64)
      else ok (some (UScalar.cast .U64 raw_b_q32)))
    ⦃ out => ∃ v, out = some v ∧ 1 ≤ v.val ∧ v.val ≤ 4294967296 ∧
      v.val = abelBoundWithLog2 u_num.val u_den.val log2_inv_u_q32.val ⦄ := by
  have hden1 : 1 ≤ u_den.val := by omega
  apply WP.spec_bind (ceil_div_pow2_bits_spec u_num u_den 48#u64 hden1 hden_le hlt (by decide))
  intro u_q48 ⟨hu_le, hu_eq⟩
  have h48v : (48#u64 : Std.U64).val = 48 := rfl
  rw [h48v] at hu_le hu_eq
  have hu_pos : 1 ≤ u_q48.val := by
    rw [hu_eq]; unfold ceilDivNat; rw [ite_eq_right (by omega : u_den.val ≠ 0)]
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have : 2 ^ 48 ≥ 1 := by norm_num
    have : u_num.val * 2 ^ 48 ≥ 1 := Nat.mul_pos hnum1 this
    omega
  have hc_ln2 : (UScalar.cast .U128 947622687#u64).val = 947622687 := by decide
  have hc_cab : (UScalar.cast .U128 14251554444#u64).val = 14251554444 := by decide
  have hc_l : (UScalar.cast .U128 log2_inv_u_q32).val = log2_inv_u_q32.val := by scalar_tac
  have h1u128 : (1#u128 : Std.U128).val = 1 := rfl
  have hi5_b : u_q48.val * (UScalar.cast .U128 947622687#u64).val ≤ U128.max := by
    rw [u128_max_val, hc_ln2]; omega
  apply WP.spec_bind (U128.mul_spec hi5_b); intro i5 hi5
  have hi6_b : (1#u128 : Std.U128).val ≤ q32_u128.val := by omega
  apply WP.spec_bind (U128.sub_spec hi6_b); intro i6 hi6
  have hi7_b : i5.val + i6.val ≤ U128.max := by rw [u128_max_val, hi5, hi6.1, hc_ln2, hq32, h1u128]; omega
  apply WP.spec_bind (U128.add_spec hi7_b); intro i7 hi7
  apply WP.spec_bind (U128.div_spec i7 (by omega : q32_u128.val ≠ 0)); intro u_ln2 hu_ln2
  have hul_v : u_ln2.val = ceilDivNat (u_q48.val * 947622687) 4294967296 := by
    unfold ceilDivNat; rw [ite_eq_right (by decide : (4294967296 : ℕ) ≠ 0)]
    rw [hu_ln2, hi7, hi5, hi6.1, hc_ln2, hq32, h1u128]
    have : 1 ≤ 4294967296 := by norm_num
    omega
  have hul_pos : 1 ≤ u_ln2.val := by
    rw [hu_ln2, hi7, hi5, hi6.1, hc_ln2, hq32, h1u128]
    apply (Nat.le_div_iff_mul_le (by norm_num)).mpr; omega
  have hul_le : u_ln2.val ≤ 281474976710656 := by
    rw [hu_ln2, hi7, hi5, hi6.1, hc_ln2, hq32, h1u128]
    apply Nat.div_le_of_le_mul; omega
  have hbr_b : (UScalar.cast .U128 log2_inv_u_q32).val + (UScalar.cast .U128 14251554444#u64).val ≤ U128.max := by
    rw [u128_max_val, hc_l, hc_cab]; omega
  apply WP.spec_bind (U128.add_spec hbr_b); intro br hbr
  have hbr_v : br.val = log2_inv_u_q32.val + 14251554444 := by rw [hbr, hc_l, hc_cab]
  have hbr_le : br.val ≤ 125 * 4294967296 := by omega
  have hprod_le : u_ln2.val * br.val ≤ 281474976710656 * (125 * 4294967296) :=
    Nat.mul_le_mul hul_le hbr_le
  have hprod_b : u_ln2.val * br.val ≤ U128.max := by rw [u128_max_val]; omega
  apply WP.spec_bind (U128.mul_spec hprod_b); intro prod hprod
  have hq48v : (281474976710656#u128 : Std.U128).val = 281474976710656 := rfl
  have hi10_b : (1#u128 : Std.U128).val ≤ (281474976710656#u128 : Std.U128).val := by decide
  apply WP.spec_bind (U128.sub_spec hi10_b); intro i10 hi10
  have hi11_b : prod.val + i10.val ≤ U128.max := by rw [u128_max_val, hprod, hi10.1, hq48v, h1u128]; omega
  apply WP.spec_bind (U128.add_spec hi11_b); intro i11 hi11
  apply WP.spec_bind (U128.div_spec i11 (by decide : (281474976710656#u128 : Std.U128).val ≠ 0)); intro raw hraw
  have hraw_v : raw.val = ceilDivNat (u_ln2.val * br.val) 281474976710656 := by
    unfold ceilDivNat; rw [ite_eq_right (by decide : (281474976710656 : ℕ) ≠ 0)]
    rw [hraw, hi11, hprod, hi10.1, hq48v, h1u128]; omega
  have hraw_pos : 1 ≤ raw.val := by
    rw [hraw, hi11, hprod, hi10.1, hq48v, h1u128]
    apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
    have : 1 ≤ u_ln2.val * br.val := Nat.mul_pos hul_pos (by omega)
    omega
  have hab_eq : abelBoundWithLog2 u_num.val u_den.val log2_inv_u_q32.val =
      if raw.val > 4294967296 then 4294967296 else raw.val := by
    unfold abelBoundWithLog2 abelUQ48Ceil
    dsimp only; rw [← hu_eq, ← hul_v, ← hbr_v, ← hraw_v]
  by_cases hgt : raw > q32_u128
  · rw [ite_eq_left hgt, WP.spec_ok]
    have hgtv : raw.val > 4294967296 := by scalar_tac
    rw [hab_eq, ite_eq_left hgtv]
    exact ⟨4294967296#u64, rfl, by decide, by decide, rfl⟩
  · rw [ite_eq_right hgt, WP.spec_ok]
    have hlev : raw.val ≤ 4294967296 := by scalar_tac
    rw [hab_eq, ite_eq_right (by omega : ¬(raw.val > 4294967296))]
    have hc64 : (UScalar.cast .U64 raw).val = raw.val := by
      have h := (by scalar_tac : (UScalar.cast .U64 raw).val = raw.val % 2 ^ 64)
      rw [h, Nat.mod_eq_of_lt (by omega)]
    exact ⟨UScalar.cast .U64 raw, rfl, by omega, by omega, hc64⟩

private theorem abelBoundWithLog2_mono (u_num u_den l1 l2 : ℕ) (hl : l1 ≤ l2) :
    abelBoundWithLog2 u_num u_den l1 ≤ abelBoundWithLog2 u_num u_den l2 := by
  unfold abelBoundWithLog2 ceilDivNat
  dsimp only
  simp only [show ¬((281474976710656 : ℕ) = 0) by decide, show ¬((4294967296 : ℕ) = 0) by decide, ↓reduceIte]
  have h1 :
      (((abelUQ48Ceil u_num u_den * 947622687 + 4294967296 - 1) / 4294967296) * (l1 + 14251554444) +
        281474976710656 - 1) / 281474976710656 ≤
      (((abelUQ48Ceil u_num u_den * 947622687 + 4294967296 - 1) / 4294967296) * (l2 + 14251554444) +
        281474976710656 - 1) / 281474976710656 := by
    apply Nat.div_le_div_right
    have hm := Nat.mul_le_mul_left
      ((abelUQ48Ceil u_num u_den * 947622687 + 4294967296 - 1) / 4294967296)
      (by omega : l1 + 14251554444 ≤ l2 + 14251554444)
    omega
  split_ifs <;> omega

private theorem abel_branch_spec (u_num u_den scaled_num : Std.U128) (e_exp : Std.U64)
    (hnum1 : 1 ≤ u_num.val) (hlt : u_num.val < u_den.val) (hden_le : u_den.val ≤ 2 ^ 120)
    (he_le : e_exp.val ≤ 120) (hs_pos : 1 ≤ scaled_num.val) (hs_le : scaled_num.val ≤ u_den.val)
    (hs_gt : u_den.val < 2 * scaled_num.val) (hs_eq : scaled_num.val = u_num.val * 2 ^ e_exp.val) :
    (do
      let rem0 ← u_den - scaled_num
      let two_q32 ← 2#u128 * UScalar.cast .U128 4294967296#u64
      if rem0 = 0#u128 then do
        let log2_inv_u_q32 ← e_exp * 4294967296#u64
        let u_q48 ← ceil_div_pow2_bits u_num u_den 48#u64
        let i5 ← u_q48 * UScalar.cast .U128 947622687#u64
        let i6 ← UScalar.cast .U128 4294967296#u64 - 1#u128
        let i7 ← i5 + i6
        let u_ln2_pi_q48 ← i7 / UScalar.cast .U128 4294967296#u64
        let bracket_q32 ← UScalar.cast .U128 log2_inv_u_q32 + UScalar.cast .U128 14251554444#u64
        let prod ← u_ln2_pi_q48 * bracket_q32
        let i10 ← 281474976710656#u128 - 1#u128
        let i11 ← prod + i10
        let raw_b_q32 ← i11 / 281474976710656#u128
        if raw_b_q32 > UScalar.cast .U128 4294967296#u64 then ok (some 4294967296#u64)
        else ok (some (UScalar.cast .U64 raw_b_q32))
      else do
        let frac_y ← ceil_div_pow2_bits rem0 scaled_num 32#u64
        if frac_y >= UScalar.cast .U128 4294967296#u64 then do
          let i4 ← e_exp + 1#u64
          let log2_inv_u_q32 ← i4 * 4294967296#u64
          let u_q48 ← ceil_div_pow2_bits u_num u_den 48#u64
          let i5 ← u_q48 * UScalar.cast .U128 947622687#u64
          let i6 ← UScalar.cast .U128 4294967296#u64 - 1#u128
          let i7 ← i5 + i6
          let u_ln2_pi_q48 ← i7 / UScalar.cast .U128 4294967296#u64
          let bracket_q32 ← UScalar.cast .U128 log2_inv_u_q32 + UScalar.cast .U128 14251554444#u64
          let prod ← u_ln2_pi_q48 * bracket_q32
          let i10 ← 281474976710656#u128 - 1#u128
          let i11 ← prod + i10
          let raw_b_q32 ← i11 / 281474976710656#u128
          if raw_b_q32 > UScalar.cast .U128 4294967296#u64 then ok (some 4294967296#u64)
          else ok (some (UScalar.cast .U64 raw_b_q32))
        else do
          let y ← UScalar.cast .U128 4294967296#u64 + frac_y
          let lfrac ← rns_abel_retention_bound_q32_loop1 (UScalar.cast .U128 4294967296#u64) two_q32 y 0#u64 0#u64
          let i4 ← e_exp * 4294967296#u64
          let i5 ← i4 + lfrac
          let log2_inv_u_q32 ← i5 + 1#u64
          let u_q48 ← ceil_div_pow2_bits u_num u_den 48#u64
          let i5 ← u_q48 * UScalar.cast .U128 947622687#u64
          let i6 ← UScalar.cast .U128 4294967296#u64 - 1#u128
          let i7 ← i5 + i6
          let u_ln2_pi_q48 ← i7 / UScalar.cast .U128 4294967296#u64
          let bracket_q32 ← UScalar.cast .U128 log2_inv_u_q32 + UScalar.cast .U128 14251554444#u64
          let prod ← u_ln2_pi_q48 * bracket_q32
          let i10 ← 281474976710656#u128 - 1#u128
          let i11 ← prod + i10
          let raw_b_q32 ← i11 / 281474976710656#u128
          if raw_b_q32 > UScalar.cast .U128 4294967296#u64 then ok (some 4294967296#u64)
          else ok (some (UScalar.cast .U64 raw_b_q32)))
    ⦃ out => ∃ v, out = some v ∧ 1 ≤ v.val ∧ v.val ≤ 4294967296 ∧
      ∀ e : ℕ, e < 120 → u_num.val * 2 ^ e ≤ u_den.val → u_den.val < u_num.val * 2 ^ (e + 1) →
        abelBoundWithLog2 u_num.val u_den.val (e * 4294967296) ≤ v.val ∧
        v.val ≤ abelBoundWithLog2 u_num.val u_den.val ((e + 1) * 4294967296) ⦄ := by
  have he_uniq : ∀ e : ℕ, e < 120 → u_num.val * 2 ^ e ≤ u_den.val → u_den.val < u_num.val * 2 ^ (e + 1) →
      e = e_exp.val := by
    intro e _ hlo hhi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_e | hgt_e
    · have hp : 2 ^ (e + 1) ≤ 2 ^ e_exp.val := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm := Nat.mul_le_mul_left u_num.val hp; omega
    · have hp : 2 ^ (e_exp.val + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm := Nat.mul_le_mul_left u_num.val hp
      rw [Nat.pow_succ] at hm
      have h2s : u_num.val * (2 ^ e_exp.val * 2) = 2 * scaled_num.val := by rw [hs_eq]; ring
      omega
  apply WP.spec_bind (U128.sub_spec hs_le); intro rem0 hrem0
  have hcq32 : (UScalar.cast .U128 4294967296#u64).val = 4294967296 := by decide
  have h2v : (2#u128 : Std.U128).val = 2 := rfl
  have h2b : (2#u128 : Std.U128).val * (UScalar.cast .U128 4294967296#u64).val ≤ U128.max := by
    rw [u128_max_val, h2v, hcq32]; omega
  apply WP.spec_bind (U128.mul_spec h2b); intro two_q32 htwo
  have htwo_v : two_q32.val = 8589934592 := by rw [htwo, h2v, hcq32]
  have hq32_64 : (4294967296#u64 : Std.U64).val = 4294967296 := rfl
  have hwrap : ∀ (l : Std.U64),
      e_exp.val * 4294967296 ≤ l.val → l.val ≤ (e_exp.val + 1) * 4294967296 →
      (∀ out : Option Std.U64, (∃ v : Std.U64, out = some v ∧ 1 ≤ v.val ∧ v.val ≤ 4294967296 ∧
        v.val = abelBoundWithLog2 u_num.val u_den.val l.val) →
        ∃ v : Std.U64, out = some v ∧ 1 ≤ v.val ∧ v.val ≤ 4294967296 ∧
          ∀ e : ℕ, e < 120 → u_num.val * 2 ^ e ≤ u_den.val → u_den.val < u_num.val * 2 ^ (e + 1) →
            abelBoundWithLog2 u_num.val u_den.val (e * 4294967296) ≤ v.val ∧
            v.val ≤ abelBoundWithLog2 u_num.val u_den.val ((e + 1) * 4294967296)) := by
    rintro l hl1 hl2 out ⟨v, rfl, hv1, hv2, hveq⟩
    refine ⟨v, rfl, hv1, hv2, fun e he1 he2 he3 => ?_⟩
    have hee := he_uniq e he1 he2 he3
    subst hee; rw [hveq]
    exact ⟨abelBoundWithLog2_mono _ _ _ _ hl1, abelBoundWithLog2_mono _ _ _ _ hl2⟩
  by_cases hr0 : rem0 = 0#u128
  · rw [ite_eq_left hr0]
    have hmb : e_exp.val * (4294967296#u64 : Std.U64).val ≤ U64.max := by rw [u64_max_val, hq32_64]; omega
    apply WP.spec_bind (U64.mul_spec hmb); intro l hl
    have hlv : l.val = e_exp.val * 4294967296 := by rw [hl, hq32_64]
    exact WP.spec_mono (abel_finish_spec u_num u_den _ l hnum1 hlt hden_le hcq32 (by omega))
      (hwrap l (by omega) (by omega))
  · rw [ite_eq_right hr0]
    have hrem_lt : rem0.val < scaled_num.val := by rw [hrem0.1]; omega
    apply WP.spec_bind (ceil_div_pow2_bits_spec rem0 scaled_num 32#u64 hs_pos (by omega) hrem_lt (by decide))
    intro frac_y ⟨hfy_le, _⟩
    by_cases hfy_ge : frac_y >= UScalar.cast .U128 4294967296#u64
    · rw [ite_eq_left hfy_ge]
      have h1u64 : (1#u64 : Std.U64).val = 1 := rfl
      have hadd_b : e_exp.val + (1#u64 : Std.U64).val ≤ U64.max := by rw [u64_max_val, h1u64]; omega
      apply WP.spec_bind (U64.add_spec hadd_b); intro i4 hi4
      have hmb : i4.val * (4294967296#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val, hi4, h1u64, hq32_64]; omega
      apply WP.spec_bind (U64.mul_spec hmb); intro l hl
      have hlv : l.val = (e_exp.val + 1) * 4294967296 := by rw [hl, hi4, h1u64, hq32_64]
      exact WP.spec_mono (abel_finish_spec u_num u_den _ l hnum1 hlt hden_le hcq32 (by omega))
        (hwrap l (by omega) (by omega))
    · rw [ite_eq_right hfy_ge]
      have hfy_lt : frac_y.val < 4294967296 := by scalar_tac
      have hyb : (UScalar.cast .U128 4294967296#u64).val + frac_y.val ≤ U128.max := by
        rw [u128_max_val, hcq32]; omega
      apply WP.spec_bind (U128.add_spec hyb); intro y hy
      apply WP.spec_bind (abel_sq_loop1_spec _ two_q32 y hcq32 htwo_v (by omega) (by omega))
      intro lfrac hlf
      have hmb : e_exp.val * (4294967296#u64 : Std.U64).val ≤ U64.max := by rw [u64_max_val, hq32_64]; omega
      apply WP.spec_bind (U64.mul_spec hmb); intro i4 hi4
      have ha1 : i4.val + lfrac.val ≤ U64.max := by rw [u64_max_val, hi4, hq32_64]; omega
      apply WP.spec_bind (U64.add_spec ha1); intro i5 hi5
      have h1u64 : (1#u64 : Std.U64).val = 1 := rfl
      have ha2 : i5.val + (1#u64 : Std.U64).val ≤ U64.max := by rw [u64_max_val, hi5, hi4, hq32_64, h1u64]; omega
      apply WP.spec_bind (U64.add_spec ha2); intro l hl
      have hlv : l.val = e_exp.val * 4294967296 + lfrac.val + 1 := by rw [hl, hi5, hi4, hq32_64, h1u64]
      exact WP.spec_mono (abel_finish_spec u_num u_den _ l hnum1 hlt hden_le hcq32 (by omega))
        (hwrap l (by omega) (by omega))

theorem s5_rns_abel_retention_bound_q32_spec
    (t_mod w_mask eps_num eps_den : Std.U64) :
    ∃ out, rns_abel_retention_bound_q32 t_mod w_mask eps_num eps_den = ok out ∧
      (out.isSome ↔
        (2 ≤ t_mod.val ∧ t_mod.val ≤ 1152921504606846976 ∧
         1 ≤ w_mask.val ∧ w_mask.val ≤ t_mod.val / 2 ∧
         1 ≤ eps_den.val ∧ eps_den.val ≤ 1152921504606846976 ∧
         eps_num.val ≤ eps_den.val)) ∧
      (∀ v, out = some v →
        v.val ≤ 4294967296 ∧
        (eps_num.val = 0 → v.val = 0) ∧
        (t_mod.val * eps_num.val ≥ w_mask.val * eps_den.val → v.val = 4294967296) ∧
        (eps_num.val > 0 → t_mod.val * eps_num.val < w_mask.val * eps_den.val →
          1 ≤ v.val ∧
          ∀ e : ℕ, e < 120 →
            t_mod.val * eps_num.val * 2 ^ e ≤ w_mask.val * eps_den.val →
            w_mask.val * eps_den.val < t_mod.val * eps_num.val * 2 ^ (e + 1) →
            abelBoundWithLog2 (t_mod.val * eps_num.val) (w_mask.val * eps_den.val) (e * 4294967296) ≤ v.val ∧
            v.val ≤ abelBoundWithLog2 (t_mod.val * eps_num.val) (w_mask.val * eps_den.val) ((e + 1) * 4294967296))) :=
  wp_to_exists (by
    unfold rns_abel_retention_bound_q32
    have hmid :
        ((t_mod / 2#u64) >>= fun i =>
            if w_mask <= i then
              if eps_den >= 1#u64 then
                if eps_den <= 1152921504606846976#u64 then ok (decide (eps_num <= eps_den))
                else ok false
              else ok false
            else ok false)
        ⦃ b => b = true ↔ (w_mask.val ≤ t_mod.val / 2 ∧ 1 ≤ eps_den.val ∧
            eps_den.val ≤ 1152921504606846976 ∧ eps_num.val ≤ eps_den.val) ⦄ := by
      apply WP.spec_bind (U64.div_spec t_mod (by decide : (2#u64 : Std.U64).val ≠ 0))
      intro i hi
      have hiv : i.val = t_mod.val / 2 := by simpa using hi
      apply WP.spec_mono (ite_ok_false (fun _ => ite_ok_false (fun _ => ite_ok_false (fun _ => by
        simp only [WP.spec_ok, decide_eq_true_eq]; exact Iff.rfl))))
      intro b hb; rw [hb]
      constructor
      · rintro ⟨a1, a2, a3, a4⟩; exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
      · rintro ⟨a1, a2, a3, a4⟩; exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
    have hok :
        (if t_mod >= 2#u64 then if t_mod <= 1152921504606846976#u64 then if w_mask >= 1#u64 then
          ((t_mod / 2#u64) >>= fun i =>
              if w_mask <= i then if eps_den >= 1#u64 then if eps_den <= 1152921504606846976#u64 then
                ok (decide (eps_num <= eps_den)) else ok false else ok false else ok false)
          else ok false else ok false else ok false)
        ⦃ b => b = true ↔ (2 ≤ t_mod.val ∧ t_mod.val ≤ 1152921504606846976 ∧
          1 ≤ w_mask.val ∧ w_mask.val ≤ t_mod.val / 2 ∧
          1 ≤ eps_den.val ∧ eps_den.val ≤ 1152921504606846976 ∧ eps_num.val ≤ eps_den.val) ⦄ := by
      apply WP.spec_mono (ite_ok_false (fun _ => ite_ok_false (fun _ => ite_ok_false (fun _ => hmid))))
      intro b hb; rw [hb]
      constructor
      · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, a4, a5, a6, a7⟩
      · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, a4, a5, a6, a7⟩
    apply WP.spec_bind hok; intro ok1 hok1
    cases ok1
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Option.isSome_none, false_iff, reduceCtorEq,
        false_implies, implies_true, and_true]
      exact fun h => Bool.false_ne_true (hok1.mpr h)
    · simp only [↓reduceIte]
      have hdom := hok1.mp rfl
      rcases hdom with ⟨ht1, ht2, hw1, hw2, hd1, hd2, hne⟩
      have hdom_all : 2 ≤ t_mod.val ∧ t_mod.val ≤ 1152921504606846976 ∧ 1 ≤ w_mask.val ∧
          w_mask.val ≤ t_mod.val / 2 ∧ 1 ≤ eps_den.val ∧ eps_den.val ≤ 1152921504606846976 ∧
          eps_num.val ≤ eps_den.val := ⟨ht1, ht2, hw1, hw2, hd1, hd2, hne⟩
      by_cases he0 : eps_num = 0#u64
      · rw [ite_eq_left he0, WP.spec_ok]
        have he0v : eps_num.val = 0 := by rw [he0]; rfl
        have hwd_pos : 1 ≤ w_mask.val * eps_den.val := Nat.mul_pos hw1 hd1
        refine ⟨by simp [hdom_all], fun v hv => ?_⟩
        have hv0 := Option.some.inj hv; subst hv0
        refine ⟨by decide, fun _ => rfl, fun hge => by rw [he0v, mul_zero] at hge; omega, fun hpos => by omega⟩
      · rw [ite_eq_right he0]; simp only [lift, bind_ok]
        have he_pos : 0 < eps_num.val := by
          have : eps_num.val ≠ 0 := fun h => he0 (UScalar.eq_of_val_eq (by simpa using h)); omega
        have hct : (UScalar.cast .U128 t_mod).val = t_mod.val := by scalar_tac
        have hce : (UScalar.cast .U128 eps_num).val = eps_num.val := by scalar_tac
        have hcw : (UScalar.cast .U128 w_mask).val = w_mask.val := by scalar_tac
        have hcd : (UScalar.cast .U128 eps_den).val = eps_den.val := by scalar_tac
        have hnum_le : t_mod.val * eps_num.val ≤ 1152921504606846976 * 1152921504606846976 :=
          Nat.mul_le_mul ht2 (by omega)
        have hden_le_m : w_mask.val * eps_den.val ≤ 1152921504606846976 * 1152921504606846976 :=
          Nat.mul_le_mul (by omega) hd2
        have hnb : (UScalar.cast .U128 t_mod).val * (UScalar.cast .U128 eps_num).val ≤ U128.max := by
          rw [u128_max_val, hct, hce]; omega
        apply WP.spec_bind (U128.mul_spec hnb); intro u_num hunum
        have hdb : (UScalar.cast .U128 w_mask).val * (UScalar.cast .U128 eps_den).val ≤ U128.max := by
          rw [u128_max_val, hcw, hcd]; omega
        apply WP.spec_bind (U128.mul_spec hdb); intro u_den huden
        have hun_v : u_num.val = t_mod.val * eps_num.val := by rw [hunum, hct, hce]
        have hud_v : u_den.val = w_mask.val * eps_den.val := by rw [huden, hcw, hcd]
        by_cases hge : u_num >= u_den
        · rw [ite_eq_left hge, WP.spec_ok]
          have hgev : u_den.val ≤ u_num.val := by scalar_tac
          refine ⟨by simp [hdom_all], fun v hv => ?_⟩
          have hve := Option.some.inj hv; subst hve
          exact ⟨by decide, fun h0 => by omega, fun _ => rfl, fun _ hlt => by omega⟩
        · rw [ite_eq_right hge]
          have hlt_nd : u_num.val < u_den.val := by scalar_tac
          have hnum1 : 1 ≤ u_num.val := by rw [hun_v]; exact Nat.mul_pos (by omega) he_pos
          have hden120 : u_den.val ≤ 2 ^ 120 := by rw [hud_v]; omega
          apply WP.spec_bind (U128.div_spec u_den (by decide : (2#u128 : Std.U128).val ≠ 0))
          intro half_den hhd
          have hhd_v : half_den.val = u_den.val / 2 := by simpa using hhd
          apply WP.spec_bind (abel_loop0_spec u_num u_den half_den hnum1 hlt_nd hden120 hhd_v)
          rintro ⟨e_exp, scaled_num⟩ ⟨he_le, hs_pos, hs_le, hs_eq, hstop⟩
          dsimp only [Aeneas.Std.uncurry] at he_le hs_pos hs_le hs_eq hstop ⊢
          have hpost_wrap : ∀ out : Option Std.U64,
              (∃ v : Std.U64, out = some v ∧ 1 ≤ v.val ∧ v.val ≤ 4294967296 ∧
                ∀ e : ℕ, e < 120 → u_num.val * 2 ^ e ≤ u_den.val → u_den.val < u_num.val * 2 ^ (e + 1) →
                  abelBoundWithLog2 u_num.val u_den.val (e * 4294967296) ≤ v.val ∧
                  v.val ≤ abelBoundWithLog2 u_num.val u_den.val ((e + 1) * 4294967296)) →
              (out.isSome ↔ 2 ≤ t_mod.val ∧ t_mod.val ≤ 1152921504606846976 ∧ 1 ≤ w_mask.val ∧
                w_mask.val ≤ t_mod.val / 2 ∧ 1 ≤ eps_den.val ∧ eps_den.val ≤ 1152921504606846976 ∧
                eps_num.val ≤ eps_den.val) ∧
              (∀ v : Std.U64, out = some v → v.val ≤ 4294967296 ∧ (eps_num.val = 0 → v.val = 0) ∧
                (t_mod.val * eps_num.val ≥ w_mask.val * eps_den.val → v.val = 4294967296) ∧
                (eps_num.val > 0 → t_mod.val * eps_num.val < w_mask.val * eps_den.val →
                  1 ≤ v.val ∧ ∀ e : ℕ, e < 120 →
                    t_mod.val * eps_num.val * 2 ^ e ≤ w_mask.val * eps_den.val →
                    w_mask.val * eps_den.val < t_mod.val * eps_num.val * 2 ^ (e + 1) →
                    abelBoundWithLog2 (t_mod.val * eps_num.val) (w_mask.val * eps_den.val) (e * 4294967296) ≤ v.val ∧
                    v.val ≤ abelBoundWithLog2 (t_mod.val * eps_num.val) (w_mask.val * eps_den.val) ((e + 1) * 4294967296))) := by
            rintro out ⟨v, rfl, hv1, hv2, hbr⟩
            refine ⟨by simp [hdom_all], fun w hw => ?_⟩
            have := Option.some.inj hw; subst this
            refine ⟨hv2, fun h0 => by omega, fun hge => by omega, fun _ _ => ⟨hv1, ?_⟩⟩
            intro e he1 he2 he3
            rw [← hun_v, ← hud_v] at he2 he3 ⊢
            exact hbr e he1 he2 he3
          by_cases he120 : e_exp = 120#u64
          · rw [ite_eq_left he120]
            have he120_v : e_exp.val = 120 := by rw [he120]; rfl
            by_cases hsh : scaled_num <= half_den
            · rw [ite_eq_left hsh, WP.spec_ok]
              have hsh_v : scaled_num.val ≤ half_den.val := by scalar_tac
              refine hpost_wrap (some 1#u64) ⟨1#u64, rfl, by decide, by decide, fun e he1 _ he3 => ?_⟩
              exfalso
              have hp : 2 ^ (e + 1) ≤ 2 ^ 120 := Nat.pow_le_pow_right (by norm_num) (by omega)
              have hm := Nat.mul_le_mul_left u_num.val hp
              rw [he120_v] at hs_eq; omega
            · rw [ite_eq_right hsh]
              have hs_gt : u_den.val < 2 * scaled_num.val := by
                have : half_den.val < scaled_num.val := by scalar_tac
                omega
              exact WP.spec_mono
                (abel_branch_spec u_num u_den scaled_num e_exp hnum1 hlt_nd hden120 he_le hs_pos hs_le hs_gt hs_eq)
                hpost_wrap
          · rw [ite_eq_right he120, abel_sq_loop2_eq]
            have he_ne120 : e_exp.val ≠ 120 := fun h => he120 (UScalar.eq_of_val_eq (by simpa using h))
            have hs_gt : u_den.val < 2 * scaled_num.val := by
              rcases hstop with ⟨h120, _⟩ | hgt
              · exact absurd h120 he_ne120
              · omega
            exact WP.spec_mono
              (abel_branch_spec u_num u_den scaled_num e_exp hnum1 hlt_nd hden120 he_le hs_pos hs_le hs_gt hs_eq)
              hpost_wrap)

-- ============================================================================
-- 6. `rns_abel_p_keep_bounds_ppb` & `rns_abel_p_keep_ok`
-- ============================================================================

def abelPKeepRejSpec
    (t_mod w_mask r_shots b_abel_q32 eta_ppb eps_qft_ppb nonunit_ppb p_post_ppb p_ex0_ppb : ℕ) : ℕ :=
  let ppb := 1000000000
  let w_ppb := ceilDivNat (w_mask * ppb) t_mod
  let b_ppb := ceilDivNat (b_abel_q32 * ppb) 4294967296
  let delta_u := b_ppb + eta_ppb + eps_qft_ppb + nonunit_ppb
  let p_a_loss := w_ppb + p_ex0_ppb + delta_u
  let ex0_loss := r_shots * p_ex0_ppb
  let r_delta := r_shots * delta_u
  if p_a_loss ≥ ppb ∨ ex0_loss ≥ p_post_ppb then 0
  else
    let p_a := ppb - p_a_loss
    let eff_post := p_post_ppb - ex0_loss
    let prod := (p_a * eff_post) / ppb
    if r_delta ≥ prod then 0 else ((prod - r_delta) * ppb) / p_post_ppb

def abelPKeepBatchSpec
    (t_mod w_mask r_shots b_abel_q32 eta_ppb eps_qft_ppb nonunit_ppb p_post_ppb : ℕ) : ℕ :=
  let ppb := 1000000000
  let w_ppb := ceilDivNat (w_mask * ppb) t_mod
  let b_ppb := ceilDivNat (b_abel_q32 * ppb) 4294967296
  let delta_u := b_ppb + eta_ppb + eps_qft_ppb + nonunit_ppb
  let batch_loss := r_shots * (w_ppb + delta_u)
  if batch_loss ≥ p_post_ppb then 0 else ((p_post_ppb - batch_loss) * ppb) / p_post_ppb

def abelPKeepDomain
    (t_mod w_mask p_min_lower r_shots b_abel_q32 eta_ppb eps_qft_ppb nonunit_ppb p_post_ppb p_ex0_ppb : ℕ) : Prop :=
  2 ≤ t_mod ∧ t_mod ≤ 1152921504606846976 ∧
  1 ≤ w_mask ∧ w_mask ≤ t_mod / 2 ∧
  p_min_lower > t_mod / 2 ∧
  1 ≤ r_shots ∧ r_shots ≤ 1024 ∧
  b_abel_q32 ≤ 4294967296 ∧
  eta_ppb ≤ 1000000000 ∧
  eps_qft_ppb ≤ 1000000000 ∧
  nonunit_ppb ≤ 1000000000 ∧
  1 ≤ p_post_ppb ∧ p_post_ppb ≤ 1000000000 ∧
  p_ex0_ppb ≤ 1000000000

theorem s5_rns_abel_p_keep_bounds_ppb_iff
    (t_mod w_mask p_min_lower r_shots b_abel_q32 eta_ppb eps_qft_ppb nonunit_ppb p_post_ppb p_ex0_ppb : Std.U64) :
    ∃ out, rns_abel_p_keep_bounds_ppb t_mod w_mask p_min_lower r_shots b_abel_q32
          eta_ppb eps_qft_ppb nonunit_ppb p_post_ppb p_ex0_ppb = ok out ∧
      (out.isSome ↔ abelPKeepDomain t_mod.val w_mask.val p_min_lower.val r_shots.val
        b_abel_q32.val eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val p_ex0_ppb.val) ∧
      (∀ p_rej p_bat, out = some (p_rej, p_bat) →
        p_rej.val = abelPKeepRejSpec t_mod.val w_mask.val r_shots.val b_abel_q32.val
          eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val p_ex0_ppb.val ∧
        p_bat.val = abelPKeepBatchSpec t_mod.val w_mask.val r_shots.val b_abel_q32.val
          eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val ∧
        p_rej.val ≤ 1000000000 ∧ p_bat.val ≤ 1000000000) :=
  wp_to_exists (by
    unfold rns_abel_p_keep_bounds_ppb abelPKeepDomain
    obtain ⟨b, hb_ok, hb_iff⟩ := s5_rns_pmin_guard_ok_iff t_mod p_min_lower
    rw [hb_ok, bind_ok]
    have hmid :
        ((t_mod / 2#u64) >>= fun i =>
            if w_mask <= i then if r_shots >= 1#u64 then if r_shots <= 1024#u64 then
              if b_abel_q32 <= 4294967296#u64 then if eta_ppb <= 1000000000#u64 then
              if eps_qft_ppb <= 1000000000#u64 then if nonunit_ppb <= 1000000000#u64 then
              if p_post_ppb >= 1#u64 then if p_post_ppb <= 1000000000#u64 then
                ok (decide (p_ex0_ppb <= 1000000000#u64))
              else ok false else ok false else ok false else ok false else ok false
              else ok false else ok false else ok false else ok false)
        ⦃ ok_m => ok_m = true ↔
          (w_mask.val ≤ t_mod.val / 2 ∧ 1 ≤ r_shots.val ∧ r_shots.val ≤ 1024 ∧
           b_abel_q32.val ≤ 4294967296 ∧ eta_ppb.val ≤ 1000000000 ∧
           eps_qft_ppb.val ≤ 1000000000 ∧ nonunit_ppb.val ≤ 1000000000 ∧
           1 ≤ p_post_ppb.val ∧ p_post_ppb.val ≤ 1000000000 ∧ p_ex0_ppb.val ≤ 1000000000) ⦄ := by
      apply WP.spec_bind (U64.div_spec t_mod (by decide : (2#u64 : Std.U64).val ≠ 0))
      intro i hi
      have hiv : i.val = t_mod.val / 2 := by simpa using hi
      apply WP.spec_mono (ite_ok_false (fun _ => ite_ok_false (fun _ => ite_ok_false (fun _ =>
        ite_ok_false (fun _ => ite_ok_false (fun _ => ite_ok_false (fun _ =>
        ite_ok_false (fun _ => ite_ok_false (fun _ => ite_ok_false (fun _ => by
          simp only [WP.spec_ok, decide_eq_true_eq]; exact Iff.rfl))))))))))
      intro x hx; rw [hx]
      constructor
      · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
        exact ⟨by rw [← hiv]; exact a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
      · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
        exact ⟨by show w_mask.val ≤ i.val; rw [hiv]; exact a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    have hok :
        (if b then if w_mask >= 1#u64 then
          ((t_mod / 2#u64) >>= fun i =>
              if w_mask <= i then if r_shots >= 1#u64 then if r_shots <= 1024#u64 then
                if b_abel_q32 <= 4294967296#u64 then if eta_ppb <= 1000000000#u64 then
                if eps_qft_ppb <= 1000000000#u64 then if nonunit_ppb <= 1000000000#u64 then
                if p_post_ppb >= 1#u64 then if p_post_ppb <= 1000000000#u64 then
                  ok (decide (p_ex0_ppb <= 1000000000#u64))
                else ok false else ok false else ok false else ok false else ok false
                else ok false else ok false else ok false else ok false)
          else ok false else ok false)
        ⦃ ok1 => ok1 = true ↔
          (2 ≤ t_mod.val ∧ t_mod.val ≤ 1152921504606846976 ∧ 1 ≤ w_mask.val ∧ w_mask.val ≤ t_mod.val / 2 ∧
           p_min_lower.val > t_mod.val / 2 ∧ 1 ≤ r_shots.val ∧ r_shots.val ≤ 1024 ∧
           b_abel_q32.val ≤ 4294967296 ∧ eta_ppb.val ≤ 1000000000 ∧
           eps_qft_ppb.val ≤ 1000000000 ∧ nonunit_ppb.val ≤ 1000000000 ∧
           1 ≤ p_post_ppb.val ∧ p_post_ppb.val ≤ 1000000000 ∧ p_ex0_ppb.val ≤ 1000000000) ⦄ := by
      apply WP.spec_mono (ite_ok_false (fun _ => ite_ok_false (fun _ => hmid)))
      intro x hx; rw [hx, hb_iff]
      constructor
      · rintro ⟨⟨ht1, ht2, hpm⟩, hw1, hw2, hr1, hr2, hba, heta, heq, hnu, hp1, hp2, hex⟩
        exact ⟨ht1, ht2, hw1, hw2, hpm, hr1, hr2, hba, heta, heq, hnu, hp1, hp2, hex⟩
      · rintro ⟨ht1, ht2, hw1, hw2, hpm, hr1, hr2, hba, heta, heq, hnu, hp1, hp2, hex⟩
        exact ⟨⟨ht1, ht2, hpm⟩, hw1, hw2, hr1, hr2, hba, heta, heq, hnu, hp1, hp2, hex⟩
    apply WP.spec_bind hok; intro ok1 hok1
    cases ok1
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Option.isSome_none, false_iff, reduceCtorEq,
        false_implies, implies_true, and_true]
      exact fun h => Bool.false_ne_true (hok1.mpr h)
    · simp only [↓reduceIte, lift, bind_ok]
      have hdom := hok1.mp rfl
      rcases hdom with ⟨ht1, ht2, hw1, hw2, hpm, hr1, hr2, hba, heta, heq, hnu, hp1, hp2, hex⟩
      have hdom_all := hok1.mp rfl
      have hcppb : (UScalar.cast .U128 1000000000#u64).val = 1000000000 := cast_u64_u128_val 1000000000#u64
      have hcq32 : (UScalar.cast .U128 4294967296#u64).val = 4294967296 := cast_u64_u128_val 4294967296#u64
      have hct : (UScalar.cast .U128 t_mod).val = t_mod.val := cast_u64_u128_val t_mod
      have hcw : (UScalar.cast .U128 w_mask).val = w_mask.val := cast_u64_u128_val w_mask
      have hcr : (UScalar.cast .U128 r_shots).val = r_shots.val := cast_u64_u128_val r_shots
      have hcp : (UScalar.cast .U128 p_post_ppb).val = p_post_ppb.val := cast_u64_u128_val p_post_ppb
      have hcex : (UScalar.cast .U128 p_ex0_ppb).val = p_ex0_ppb.val := cast_u64_u128_val p_ex0_ppb
      have hcb : (UScalar.cast .U128 b_abel_q32).val = b_abel_q32.val := cast_u64_u128_val b_abel_q32
      have hceta : (UScalar.cast .U128 eta_ppb).val = eta_ppb.val := cast_u64_u128_val eta_ppb
      have hceq : (UScalar.cast .U128 eps_qft_ppb).val = eps_qft_ppb.val := cast_u64_u128_val eps_qft_ppb
      have hcnu : (UScalar.cast .U128 nonunit_ppb).val = nonunit_ppb.val := cast_u64_u128_val nonunit_ppb
      have h1u128 : (1#u128 : Std.U128).val = 1 := rfl
      -- w_ppb
      have hi_b : (UScalar.cast .U128 w_mask).val * (UScalar.cast .U128 1000000000#u64).val ≤ U128.max := by
        rw [u128_max_val, hcw, hcppb]; omega
      apply WP.spec_bind (U128.mul_spec hi_b); intro i hi
      have hi1_b : (1#u128 : Std.U128).val ≤ (UScalar.cast .U128 t_mod).val := by rw [h1u128, hct]; omega
      apply WP.spec_bind (U128.sub_spec hi1_b); intro i1 hi1
      have hi2_b : i.val + i1.val ≤ U128.max := by rw [u128_max_val, hi, hi1.1, hcw, hcppb, hct, h1u128]; omega
      apply WP.spec_bind (U128.add_spec hi2_b); intro i2 hi2
      apply WP.spec_bind (U128.div_spec i2 (by rw [hct]; omega)); intro w_ppb hw_ppb
      have hw_ppb_v : w_ppb.val = ceilDivNat (w_mask.val * 1000000000) t_mod.val := by
        unfold ceilDivNat; rw [ite_eq_right (by omega : t_mod.val ≠ 0)]
        rw [hw_ppb, hi2, hi, hi1.1, hcw, hcppb, hct, h1u128, Nat.add_sub_assoc (by omega : 1 ≤ t_mod.val)]
      have hw_ppb_le : w_ppb.val ≤ 1000000000 := by
        rw [hw_ppb, hi2, hi, hi1.1, hcw, hcppb, hct, h1u128]
        apply Nat.div_le_of_le_mul
        have h2w : 2 * w_mask.val ≤ t_mod.val := by omega
        have h3 := Nat.mul_le_mul_right 500000000 h2w
        have h4 : 2 * w_mask.val * 500000000 = w_mask.val * 1000000000 := by ring
        have h5 : t_mod.val * 500000000 + t_mod.val ≤ t_mod.val * 1000000000 := by
          have := Nat.mul_le_mul_left t_mod.val (by norm_num : 500000001 ≤ 1000000000)
          linarith
        have hcomm : t_mod.val * 1000000000 = 1000000000 * t_mod.val := mul_comm _ _
        have htsub : t_mod.val - 1 ≤ t_mod.val := Nat.sub_le _ _
        linarith
      -- b_ppb
      have hi4_b : (UScalar.cast .U128 b_abel_q32).val * (UScalar.cast .U128 1000000000#u64).val ≤ U128.max := by
        rw [u128_max_val, hcb, hcppb]; omega
      apply WP.spec_bind (U128.mul_spec hi4_b); intro i4 hi4
      have hi5_b : (1#u128 : Std.U128).val ≤ (UScalar.cast .U128 4294967296#u64).val := by rw [h1u128, hcq32]; omega
      apply WP.spec_bind (U128.sub_spec hi5_b); intro i5 hi5
      have hi6_b : i4.val + i5.val ≤ U128.max := by rw [u128_max_val, hi4, hi5.1, hcb, hcppb, hcq32, h1u128]; omega
      apply WP.spec_bind (U128.add_spec hi6_b); intro i6 hi6
      apply WP.spec_bind (U128.div_spec i6 (by rw [hcq32]; omega)); intro b_ppb hb_ppb
      have hb_ppb_v : b_ppb.val = ceilDivNat (b_abel_q32.val * 1000000000) 4294967296 := by
        unfold ceilDivNat; rw [ite_eq_right (by decide : (4294967296 : ℕ) ≠ 0)]
        rw [hb_ppb, hi6, hi4, hi5.1, hcb, hcppb, hcq32, h1u128,
            ← Nat.add_sub_assoc (by norm_num : 1 ≤ 4294967296)]
      have hb_ppb_le : b_ppb.val ≤ 1000000000 := by
        rw [hb_ppb, hi6, hi4, hi5.1, hcb, hcppb, hcq32, h1u128]
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega))
      -- delta_u
      have hi8_b : b_ppb.val + (UScalar.cast .U128 eta_ppb).val ≤ U128.max := by rw [u128_max_val, hceta]; omega
      apply WP.spec_bind (U128.add_spec hi8_b); intro i8 hi8
      have hi10_b : i8.val + (UScalar.cast .U128 eps_qft_ppb).val ≤ U128.max := by rw [u128_max_val, hi8, hceta, hceq]; omega
      apply WP.spec_bind (U128.add_spec hi10_b); intro i10 hi10
      have hdu_b : i10.val + (UScalar.cast .U128 nonunit_ppb).val ≤ U128.max := by rw [u128_max_val, hi10, hi8, hceta, hceq, hcnu]; omega
      apply WP.spec_bind (U128.add_spec hdu_b); intro delta_u hdu
      have hdu_v : delta_u.val = b_ppb.val + eta_ppb.val + eps_qft_ppb.val + nonunit_ppb.val := by
        rw [hdu, hi10, hi8, hceta, hceq, hcnu]
      have hdu_le : delta_u.val ≤ 4000000000 := by omega
      -- batch_loss & p_keep_batch
      have hi12_b : w_ppb.val + delta_u.val ≤ U128.max := by rw [u128_max_val]; omega
      apply WP.spec_bind (U128.add_spec hi12_b); intro i12 hi12
      have hbl_b : (UScalar.cast .U128 r_shots).val * i12.val ≤ U128.max := by
        rw [u128_max_val, hcr, hi12]
        have := Nat.mul_le_mul hr2 (by omega : w_ppb.val + delta_u.val ≤ 5000000000); omega
      apply WP.spec_bind (U128.mul_spec hbl_b); intro batch_loss hbl
      have hbl_v : batch_loss.val = r_shots.val * (w_ppb.val + delta_u.val) := by rw [hbl, hcr, hi12]
      have hbat_spec :
          (if batch_loss >= UScalar.cast .U128 p_post_ppb then ok 0#u64
           else do
             let i13 ← UScalar.cast .U128 p_post_ppb - batch_loss
             let num_b ← i13 * UScalar.cast .U128 1000000000#u64
             let q_b ← num_b / UScalar.cast .U128 p_post_ppb
             ok (UScalar.cast .U64 q_b))
          ⦃ pb => pb.val = abelPKeepBatchSpec t_mod.val w_mask.val r_shots.val b_abel_q32.val
              eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val ∧ pb.val ≤ 1000000000 ⦄ := by
        unfold abelPKeepBatchSpec; dsimp only
        rw [← hw_ppb_v, ← hb_ppb_v, ← hdu_v, ← hbl_v]
        by_cases hge : batch_loss >= UScalar.cast .U128 p_post_ppb
        · rw [ite_eq_left hge, WP.spec_ok]
          have hgev : batch_loss.val ≥ p_post_ppb.val := by
            have h' : batch_loss.val ≥ (UScalar.cast .U128 p_post_ppb).val := hge; rw [hcp] at h'; exact h'
          rw [ite_eq_left hgev]; exact ⟨rfl, by decide⟩
        · rw [ite_eq_right hge]
          have hltv : batch_loss.val < p_post_ppb.val := by
            have h' : ¬(batch_loss.val ≥ (UScalar.cast .U128 p_post_ppb).val) := hge; rw [hcp] at h'; omega
          rw [ite_eq_right (by omega : ¬(batch_loss.val ≥ p_post_ppb.val))]
          apply WP.spec_bind (U128.sub_spec (by rw [hcp]; omega)); intro i13 hi13
          have hnb_b : i13.val * (UScalar.cast .U128 1000000000#u64).val ≤ U128.max := by
            rw [u128_max_val, hi13.1, hcp, hcppb]; omega
          apply WP.spec_bind (U128.mul_spec hnb_b); intro num_b hnb
          apply WP.spec_bind (U128.div_spec num_b (by rw [hcp]; omega)); intro q_b hqb
          rw [WP.spec_ok]
          have hqb_v : q_b.val = (p_post_ppb.val - batch_loss.val) * 1000000000 / p_post_ppb.val := by
            rw [hqb, hnb, hi13.1, hcp, hcppb]
          have hqb_le : q_b.val ≤ 1000000000 := by
            rw [hqb_v]; apply Nat.div_le_of_le_mul
            exact Nat.mul_le_mul_right 1000000000 (Nat.sub_le _ _)
          rw [cast_u128_u64_val q_b (by omega)]; exact ⟨hqb_v, hqb_le⟩
      apply WP.spec_bind hbat_spec; intro p_bat ⟨hbat_eq, hbat_le⟩
      -- p_keep_rej
      have hi13_b : w_ppb.val + (UScalar.cast .U128 p_ex0_ppb).val ≤ U128.max := by rw [u128_max_val, hcex]; omega
      apply WP.spec_bind (U128.add_spec hi13_b); intro i13 hi13
      have hpal_b : i13.val + delta_u.val ≤ U128.max := by rw [u128_max_val, hi13, hcex]; omega
      apply WP.spec_bind (U128.add_spec hpal_b); intro p_a_loss hpal
      have hex0_b : (UScalar.cast .U128 r_shots).val * (UScalar.cast .U128 p_ex0_ppb).val ≤ U128.max := by
        rw [u128_max_val, hcr, hcex]
        have := Nat.mul_le_mul hr2 hex; omega
      apply WP.spec_bind (U128.mul_spec hex0_b); intro ex0_loss hex0
      have hrd_b : (UScalar.cast .U128 r_shots).val * delta_u.val ≤ U128.max := by
        rw [u128_max_val, hcr]
        have := Nat.mul_le_mul hr2 hdu_le; omega
      apply WP.spec_bind (U128.mul_spec hrd_b); intro r_delta hrd
      have hpal_v : p_a_loss.val = w_ppb.val + p_ex0_ppb.val + delta_u.val := by rw [hpal, hi13, hcex]
      have hex0_v : ex0_loss.val = r_shots.val * p_ex0_ppb.val := by rw [hex0, hcr, hcex]
      have hrd_v : r_delta.val = r_shots.val * delta_u.val := by rw [hrd, hcr]
      have hrej_eq : abelPKeepRejSpec t_mod.val w_mask.val r_shots.val b_abel_q32.val
          eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val p_ex0_ppb.val =
          if p_a_loss.val ≥ 1000000000 ∨ ex0_loss.val ≥ p_post_ppb.val then 0
          else
            let prod := ((1000000000 - p_a_loss.val) * (p_post_ppb.val - ex0_loss.val)) / 1000000000
            if r_delta.val ≥ prod then 0 else ((prod - r_delta.val) * 1000000000) / p_post_ppb.val := by
        unfold abelPKeepRejSpec; dsimp only; rw [← hw_ppb_v, ← hb_ppb_v, ← hdu_v, ← hpal_v, ← hex0_v, ← hrd_v]
      have hsome_dom : ∀ {p : Std.U64 × Std.U64},
          (some p).isSome = true ↔
          (2 ≤ t_mod.val ∧ t_mod.val ≤ 1152921504606846976 ∧ 1 ≤ w_mask.val ∧ w_mask.val ≤ t_mod.val / 2 ∧
           p_min_lower.val > t_mod.val / 2 ∧ 1 ≤ r_shots.val ∧ r_shots.val ≤ 1024 ∧
           b_abel_q32.val ≤ 4294967296 ∧ eta_ppb.val ≤ 1000000000 ∧
           eps_qft_ppb.val ≤ 1000000000 ∧ nonunit_ppb.val ≤ 1000000000 ∧
           1 ≤ p_post_ppb.val ∧ p_post_ppb.val ≤ 1000000000 ∧ p_ex0_ppb.val ≤ 1000000000) :=
        fun {_} => ⟨fun _ => hdom_all, fun _ => rfl⟩
      by_cases h1 : p_a_loss >= UScalar.cast .U128 1000000000#u64
      · rw [ite_eq_left h1, WP.spec_ok]
        have h1v : p_a_loss.val ≥ 1000000000 := by
          have h' : p_a_loss.val ≥ (UScalar.cast .U128 1000000000#u64).val := h1; rw [hcppb] at h'; exact h'
        refine ⟨hsome_dom, fun pr pb hp => ?_⟩
        have ⟨hpr, hpb⟩ := Prod.mk.inj (Option.some.inj hp); subst hpr; subst hpb
        rw [hrej_eq, ite_eq_left (Or.inl h1v)]; exact ⟨rfl, hbat_eq, by decide, hbat_le⟩
      · rw [ite_eq_right h1]
        have h1lt : p_a_loss.val < 1000000000 := by
          have h' : ¬(p_a_loss.val ≥ (UScalar.cast .U128 1000000000#u64).val) := h1; rw [hcppb] at h'; omega
        by_cases h2 : ex0_loss >= UScalar.cast .U128 p_post_ppb
        · rw [ite_eq_left h2, WP.spec_ok]
          have h2v : ex0_loss.val ≥ p_post_ppb.val := by
            have h' : ex0_loss.val ≥ (UScalar.cast .U128 p_post_ppb).val := h2; rw [hcp] at h'; exact h'
          refine ⟨hsome_dom, fun pr pb hp => ?_⟩
          have ⟨hpr, hpb⟩ := Prod.mk.inj (Option.some.inj hp); subst hpr; subst hpb
          rw [hrej_eq, ite_eq_left (Or.inr h2v)]; exact ⟨rfl, hbat_eq, by decide, hbat_le⟩
        · rw [ite_eq_right h2]
          have h2lt : ex0_loss.val < p_post_ppb.val := by
            have h' : ¬(ex0_loss.val ≥ (UScalar.cast .U128 p_post_ppb).val) := h2; rw [hcp] at h'; omega
          apply WP.spec_bind (U128.sub_spec (by rw [hcppb]; omega)); intro p_a hpa
          apply WP.spec_bind (U128.sub_spec (by rw [hcp]; omega)); intro eff_post heff
          have hpa_v : p_a.val = 1000000000 - p_a_loss.val := by rw [hpa.1, hcppb]
          have heff_v : eff_post.val = p_post_ppb.val - ex0_loss.val := by rw [heff.1, hcp]
          have hi14_b : p_a.val * eff_post.val ≤ U128.max := by
            rw [u128_max_val]; have := Nat.mul_le_mul (by omega : p_a.val ≤ 1000000000) (by omega : eff_post.val ≤ 1000000000); omega
          apply WP.spec_bind (U128.mul_spec hi14_b); intro i14 hi14
          apply WP.spec_bind (U128.div_spec i14 (by rw [hcppb]; omega)); intro prod hprod
          have hprod_v : prod.val = ((1000000000 - p_a_loss.val) * (p_post_ppb.val - ex0_loss.val)) / 1000000000 := by
            rw [hprod, hi14, hpa_v, heff_v, hcppb]
          have hprod_le : prod.val ≤ p_post_ppb.val := by
            rw [hprod, hi14, hcppb]; apply Nat.div_le_of_le_mul
            exact Nat.mul_le_mul (by omega : p_a.val ≤ 1000000000) (by omega : eff_post.val ≤ p_post_ppb.val)
          by_cases h3 : r_delta >= prod
          · rw [ite_eq_left h3, WP.spec_ok]
            have h3v : r_delta.val ≥ prod.val := h3
            refine ⟨hsome_dom, fun pr pb hp => ?_⟩
            have ⟨hpr, hpb⟩ := Prod.mk.inj (Option.some.inj hp); subst hpr; subst hpb
            rw [hrej_eq, ite_eq_right (by omega : ¬(p_a_loss.val ≥ 1000000000 ∨ ex0_loss.val ≥ p_post_ppb.val))]
            dsimp only; rw [← hprod_v, ite_eq_left h3v]; exact ⟨rfl, hbat_eq, by decide, hbat_le⟩
          · rw [ite_eq_right h3]
            have h3lt : r_delta.val < prod.val := by
              have h' : ¬(r_delta.val ≥ prod.val) := h3; omega
            apply WP.spec_bind (U128.sub_spec (by omega : r_delta.val ≤ prod.val)); intro i15 hi15
            have hnr_b : i15.val * (UScalar.cast .U128 1000000000#u64).val ≤ U128.max := by
              rw [u128_max_val, hi15.1, hcppb]; omega
            apply WP.spec_bind (U128.mul_spec hnr_b); intro num_r hnr
            apply WP.spec_bind (U128.div_spec num_r (by rw [hcp]; omega)); intro q_r hqr
            rw [WP.spec_ok]
            have hqr_v : q_r.val = (prod.val - r_delta.val) * 1000000000 / p_post_ppb.val := by
              rw [hqr, hnr, hi15.1, hcppb, hcp]
            have hqr_le : q_r.val ≤ 1000000000 := by
              rw [hqr_v]; apply Nat.div_le_of_le_mul
              exact Nat.mul_le_mul_right 1000000000 (by omega : prod.val - r_delta.val ≤ p_post_ppb.val)
            refine ⟨hsome_dom, fun pr pb hp => ?_⟩
            have ⟨hpr, hpb⟩ := Prod.mk.inj (Option.some.inj hp); subst hpr; subst hpb
            rw [cast_u128_u64_val q_r (by omega)]
            rw [hrej_eq, ite_eq_right (by omega : ¬(p_a_loss.val ≥ 1000000000 ∨ ex0_loss.val ≥ p_post_ppb.val))]
            dsimp only; rw [← hprod_v, ite_eq_right (by omega : ¬(r_delta.val ≥ prod.val))]
            exact ⟨hqr_v, hbat_eq, hqr_le, hbat_le⟩)

theorem s5_rns_abel_p_keep_ok_iff
    (t_mod w_mask p_min_lower r_shots b_abel_q32 eta_ppb eps_qft_ppb nonunit_ppb
     p_post_ppb p_ex0_ppb claimed_p_keep_ppb : Std.U64)
    (use_k_nonzero_rejection : Bool) :
    ∃ r, rns_abel_p_keep_ok t_mod w_mask p_min_lower r_shots b_abel_q32 eta_ppb eps_qft_ppb
          nonunit_ppb p_post_ppb p_ex0_ppb claimed_p_keep_ppb use_k_nonzero_rejection = ok r ∧
      (r = true ↔
        abelPKeepDomain t_mod.val w_mask.val p_min_lower.val r_shots.val b_abel_q32.val
          eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val p_ex0_ppb.val ∧
        1 ≤ claimed_p_keep_ppb.val ∧
        claimed_p_keep_ppb.val ≤
          (if use_k_nonzero_rejection = true then
            abelPKeepRejSpec t_mod.val w_mask.val r_shots.val b_abel_q32.val
              eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val p_ex0_ppb.val
        else
          abelPKeepBatchSpec t_mod.val w_mask.val r_shots.val b_abel_q32.val
            eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val)) := by
  unfold rns_abel_p_keep_ok
  obtain ⟨out, hout_ok, hdom_iff, hval_spec⟩ := s5_rns_abel_p_keep_bounds_ppb_iff
    t_mod w_mask p_min_lower r_shots b_abel_q32 eta_ppb eps_qft_ppb nonunit_ppb p_post_ppb p_ex0_ppb
  rw [hout_ok, bind_ok]
  cases out with
  | none =>
    refine ⟨false, rfl, ?_⟩
    have hnd : ¬abelPKeepDomain t_mod.val w_mask.val p_min_lower.val r_shots.val b_abel_q32.val
        eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val p_ex0_ppb.val := by
      intro h; have := hdom_iff.mpr h; simp at this
    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (hnd h.1)⟩
  | some p =>
    rcases p with ⟨p_rej, p_bat⟩
    have hdom : abelPKeepDomain t_mod.val w_mask.val p_min_lower.val r_shots.val b_abel_q32.val
        eta_ppb.val eps_qft_ppb.val nonunit_ppb.val p_post_ppb.val p_ex0_ppb.val :=
      hdom_iff.mp rfl
    have ⟨hrej_eq, hbat_eq, _, _⟩ := hval_spec p_rej p_bat rfl
    cases use_k_nonzero_rejection
    · by_cases hge1 : claimed_p_keep_ppb >= 1#u64
      · refine ⟨decide (claimed_p_keep_ppb <= p_bat), by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hge1]; rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hle; exact ⟨hdom, by scalar_tac, by rw [← hbat_eq]; scalar_tac⟩
        · intro ⟨_, _, hle⟩; rw [← hbat_eq] at hle; scalar_tac
      · refine ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hge1]; rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have : claimed_p_keep_ppb.val < 1 := by scalar_tac
        exact ⟨fun h => False.elim h, fun h => by omega⟩
    · by_cases hge1 : claimed_p_keep_ppb >= 1#u64
      · refine ⟨decide (claimed_p_keep_ppb <= p_rej), by simp only [↓reduceIte, bind_ok, hge1]; rfl, ?_⟩
        simp only [↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hle; exact ⟨hdom, by scalar_tac, by rw [← hrej_eq]; scalar_tac⟩
        · intro ⟨_, _, hle⟩; rw [← hrej_eq] at hle; scalar_tac
      · refine ⟨false, by simp only [↓reduceIte, bind_ok, hge1]; rfl, ?_⟩
        simp only [↓reduceIte]
        have : claimed_p_keep_ppb.val < 1 := by scalar_tac
        exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => by omega⟩

end ForShor2.RnsArithS5V2Bridge
