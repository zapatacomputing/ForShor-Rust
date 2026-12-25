import PrimalSlideCore
import Mathlib.Tactic

/-!
# Bidirectional Aeneas S5 Correspondence Bridge for `forshor-kernel-primal-slide` (16/16 `pub fn`s)

Proves total correspondence, exact mathematical specifications, monotonicity, positivity,
exact-SVP zero-slope specialization, and probability-floor bounds directly over the
Charon/Aeneas-extracted shipped Verus kernel `PrimalSlideCore.lean`
(`crates/kernel/forshor-kernel-primal-slide/src/lib.rs`).

Zero `sorry`, zero custom axioms, compiled with `-DwarningAsError=true`.
-/

namespace ForShor2.PrimalSlideBridge

open Aeneas Aeneas.Std Result ControlFlow forshor_kernel_primal_slide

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

private theorem cast_u64_usize_val (x : Std.U64) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  cases h : System.Platform.numBits_eq with
  | inl h32 => simp [UScalarTy.numBits, h32]; omega
  | inr h64 => simp [UScalarTy.numBits, h64]

private theorem val_257_usize : (257#usize : Std.Usize).val = 257 := by scalar_tac
private theorem val_17_usize : (17#usize : Std.Usize).val = 17 := by scalar_tac

private theorem val_Q32_ONE : Q32_ONE.val = 4294967296 := by unfold Q32_ONE; rfl
private theorem val_Q32_LOG2_6SQRT2_HI : Q32_LOG2_6SQRT2_HI.val = 13249813050 := by unfold Q32_LOG2_6SQRT2_HI; rfl
private theorem val_MAX_BETA : MAX_BETA.val = 256 := by unfold MAX_BETA; rfl
private theorem val_MAX_RANK_K : MAX_RANK_K.val = 65536 := by unfold MAX_RANK_K; rfl
private theorem val_MAX_N_BITS : MAX_N_BITS.val = 10000000 := by unfold MAX_N_BITS; rfl
private theorem val_PPB_SCALE : PPB_SCALE.val = 1000000000 := by unfold PPB_SCALE; rfl
private theorem val_KAPPA_PRIMAL_SLIDE : KAPPA_PRIMAL_SLIDE.val = 1 := by unfold KAPPA_PRIMAL_SLIDE; rfl
private theorem val_KAPPA_DUAL_PRUNE : KAPPA_DUAL_PRUNE.val = 2 := by unfold KAPPA_DUAL_PRUNE; rfl

-- ============================================================================
-- 1. `floor_log2_u128`
-- ============================================================================

private theorem floor_log2_loop_spec (x : Std.U128) (e : Std.U64) (cur : Std.U128)
    (hcur : 1 ≤ cur.val) (he : e.val ≤ 127)
    (hlo : cur.val * 2 ^ e.val ≤ x.val)
    (hhi : x.val < (cur.val + 1) * 2 ^ e.val) :
    floor_log2_u128_loop e cur ⦃ r =>
      r.val ≤ 127 ∧ 2 ^ r.val ≤ x.val ∧ x.val < 2 ^ (r.val + 1) ⦄ := by
  unfold floor_log2_u128_loop
  apply loop.spec_decr_nat
    (measure := fun p : Std.U64 × Std.U128 => p.2.val)
    (inv := fun p : Std.U64 × Std.U128 =>
      1 ≤ p.2.val ∧ p.1.val ≤ 127 ∧
      p.2.val * 2 ^ p.1.val ≤ x.val ∧ x.val < (p.2.val + 1) * 2 ^ p.1.val)
  · rintro ⟨e1, cur1⟩ ⟨hc1, he1, hlo1, hhi1⟩
    dsimp only at hc1 he1 hlo1 hhi1 ⊢
    unfold floor_log2_u128_loop.body
    by_cases h2 : cur1 >= 2#u128
    · rw [ite_eq_left h2]
      have hcur2 : 2 ≤ cur1.val := by scalar_tac
      have he_lt : e1.val < 127 := by
        by_contra hge
        have heq : e1.val = 127 := by omega
        rw [heq] at hlo1
        have hx : x.val < 2 ^ 128 := by simpa using x.hBounds
        have hmul : 2 * 2 ^ 127 ≤ cur1.val * 2 ^ 127 := Nat.mul_le_mul_right _ hcur2
        have h2128 : 2 * 2 ^ 127 = 2 ^ 128 := by norm_num
        omega
      have h2nz : (2#u128 : Std.U128).val ≠ 0 := by decide
      apply WP.spec_bind (U128.div_spec cur1 h2nz)
      intro next_cur hnc
      have hnc_val : next_cur.val = cur1.val / 2 := by simpa using hnc
      have he1_bound : e1.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec he1_bound)
      intro next_e hne
      rw [WP.spec_ok]; dsimp only
      have hne_val : next_e.val = e1.val + 1 := by
        have : (1#u64).val = 1 := rfl; omega
      have hpow : 2 ^ next_e.val = 2 * 2 ^ e1.val := by rw [hne_val, Nat.pow_succ, mul_comm]
      have hlo' : next_cur.val * 2 ^ next_e.val ≤ x.val := by
        rw [hpow, ← mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : next_cur.val * 2 ≤ cur1.val)) hlo1
      have hhi' : x.val < (next_cur.val + 1) * 2 ^ next_e.val := by
        rw [hpow, ← mul_assoc]
        exact Nat.lt_of_lt_of_le hhi1 (Nat.mul_le_mul_right _ (by omega : cur1.val + 1 ≤ (next_cur.val + 1) * 2))
      exact ⟨⟨by omega, by omega, hlo', hhi'⟩, by omega⟩
    · rw [ite_eq_right h2, WP.spec_ok]; dsimp only
      have hcur1 : cur1.val = 1 := by scalar_tac
      rw [hcur1, one_mul] at hlo1
      rw [hcur1] at hhi1
      have hpow : 2 ^ (e1.val + 1) = 2 * 2 ^ e1.val := by rw [Nat.pow_succ, mul_comm]
      exact ⟨he1, hlo1, by omega⟩
  · exact ⟨hcur, he, hlo, hhi⟩

theorem s5_floor_log2_u128_spec (x : Std.U128) :
    ∃ out, floor_log2_u128 x = ok out ∧
      (x.val = 0 ↔ out = none) ∧
      (1 ≤ x.val → ∃ e, out = some e ∧ e.val ≤ 127 ∧
        2 ^ e.val ≤ x.val ∧ x.val < 2 ^ (e.val + 1)) := by
  refine wp_to_exists ?_
  unfold floor_log2_u128
  by_cases hx0 : x = 0#u128
  · rw [ite_eq_left hx0, WP.spec_ok]
    have hxv : x.val = 0 := by rw [hx0]; rfl
    exact ⟨⟨fun _ => rfl, fun _ => hxv⟩, fun h => by omega⟩
  · rw [ite_eq_right hx0]
    have hxv : 1 ≤ x.val := by
      have : x.val ≠ 0 := fun h => hx0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    have h0v : (0#u64).val = 0 := rfl
    have hloop := floor_log2_loop_spec x 0#u64 x hxv (by omega)
      (by rw [h0v]; simp) (by rw [h0v]; simp)
    apply WP.spec_bind hloop
    intro e he
    rw [WP.spec_ok]
    exact ⟨⟨fun h => by omega, fun h => by cases h⟩, fun _ => ⟨e, rfl, he⟩⟩

-- ============================================================================
-- 2. `log2_upper_u128_q32`, `log2_upper_q32`, `log2_ratio_upper_q32`
-- ============================================================================

private theorem l2u_loop0_spec (e sh : Std.U64) (acc128 : Std.U128) (k : Std.U64)
    (he : e.val ≤ 48) (hsh : sh.val = 48 - e.val) (hk : k.val ≤ sh.val)
    (hlo : 2 ^ (e.val + k.val) ≤ acc128.val)
    (hhi : acc128.val < 2 ^ (e.val + k.val + 1)) :
    log2_upper_u128_q32_loop0 sh acc128 k ⦃ y =>
      281474976710656 ≤ y.val ∧ y.val < 562949953421312 ⦄ := by
  unfold log2_upper_u128_q32_loop0
  apply loop.spec_decr_nat
    (measure := fun p : Std.U128 × Std.U64 => sh.val - p.2.val)
    (inv := fun p : Std.U128 × Std.U64 =>
      p.2.val ≤ sh.val ∧ 2 ^ (e.val + p.2.val) ≤ p.1.val ∧ p.1.val < 2 ^ (e.val + p.2.val + 1))
  · rintro ⟨a1, k1⟩ ⟨hk1, hlo1, hhi1⟩
    dsimp only at hk1 hlo1 hhi1 ⊢
    unfold log2_upper_u128_q32_loop0.body
    by_cases hlt : k1 < sh
    · rw [ite_eq_left hlt]
      have hkv : k1.val < sh.val := by scalar_tac
      have hexp_le : e.val + k1.val + 1 ≤ 48 := by omega
      have hpow_le : 2 ^ (e.val + k1.val + 1) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by norm_num) hexp_le
      have h248 : 2 ^ 48 = 281474976710656 := by norm_num
      have h2v : (2#u128 : Std.U128).val = 2 := rfl
      have hmul_b : a1.val * (2#u128 : Std.U128).val ≤ U128.max := by
        rw [u128_max_val, h2v]; omega
      apply WP.spec_bind (U128.mul_spec hmul_b); intro acc2 hacc2
      have hk_b : k1.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hk_b); intro k2 hk2
      rw [WP.spec_ok]; dsimp only
      have hacc2_val : acc2.val = a1.val * 2 := by rw [h2v] at hacc2; exact hacc2
      have hk2_val : k2.val = k1.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      have hlo' : 2 ^ (e.val + k2.val) ≤ acc2.val := by
        rw [hk2_val, hacc2_val, show e.val + (k1.val + 1) = (e.val + k1.val) + 1 by omega, Nat.pow_succ]; omega
      have hhi' : acc2.val < 2 ^ (e.val + k2.val + 1) := by
        rw [hk2_val, hacc2_val, show e.val + (k1.val + 1) + 1 = (e.val + k1.val + 1) + 1 by omega, Nat.pow_succ]; omega
      exact ⟨⟨by omega, hlo', hhi'⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only
      have hkeq : k1.val = sh.val := by scalar_tac
      have h48 : e.val + k1.val = 48 := by omega
      rw [h48] at hlo1 hhi1
      norm_num at hlo1 hhi1
      exact ⟨hlo1, hhi1⟩
  · exact ⟨hk, hlo, hhi⟩

private theorem l2u_loop5_spec (e sh : Std.U64) (acc128 : Std.U128) (k : Std.U64)
    (he1 : 48 < e.val) (he2 : e.val ≤ 127) (hsh : sh.val = e.val - 48) (hk : k.val ≤ sh.val)
    (hlo : 2 ^ (e.val - k.val) ≤ acc128.val)
    (hhi : acc128.val ≤ 2 ^ (e.val - k.val + 1)) :
    log2_upper_u128_q32_loop5 sh acc128 k ⦃ y =>
      281474976710656 ≤ y.val ∧ y.val ≤ 562949953421312 ⦄ := by
  unfold log2_upper_u128_q32_loop5
  apply loop.spec_decr_nat
    (measure := fun p : Std.U128 × Std.U64 => sh.val - p.2.val)
    (inv := fun p : Std.U128 × Std.U64 =>
      p.2.val ≤ sh.val ∧ 2 ^ (e.val - p.2.val) ≤ p.1.val ∧ p.1.val ≤ 2 ^ (e.val - p.2.val + 1))
  · rintro ⟨a1, k1⟩ ⟨hk1, hlo1, hhi1⟩
    dsimp only at hk1 hlo1 hhi1 ⊢
    unfold log2_upper_u128_q32_loop5.body
    by_cases hlt : k1 < sh
    · rw [ite_eq_left hlt]
      have hkv : k1.val < sh.val := by scalar_tac
      have h2nz : (2#u128 : Std.U128).val ≠ 0 := by decide
      apply WP.spec_bind (UScalar.rem_spec a1 h2nz); intro rem hrem
      apply WP.spec_bind (U128.div_spec a1 h2nz); intro q hq
      have h2v : (2#u128 : Std.U128).val = 2 := rfl
      have hrem_v : rem.val = a1.val % 2 := by simpa [h2v] using hrem
      have hq_v : q.val = a1.val / 2 := by rw [h2v] at hq; exact hq
      have hacc2_spec :
          (if rem = 0#u128 then ok q else q + 1#u128) ⦃ acc2 =>
            acc2.val = (a1.val + 1) / 2 ⦄ := by
        by_cases hr0 : rem = 0#u128
        · rw [ite_eq_left hr0, WP.spec_ok]
          have : rem.val = 0 := by rw [hr0]; rfl
          omega
        · rw [ite_eq_right hr0]
          have hqb : q.val + (1#u128 : Std.U128).val ≤ U128.max := by
            have hab : a1.val < 2 ^ 128 := by simpa using a1.hBounds
            rw [u128_max_val, hq_v]; have : (1#u128).val = 1 := rfl; omega
          refine WP.spec_mono (U128.add_spec hqb) ?_
          intro acc2 h2
          have : rem.val ≠ 0 := fun h => hr0 (UScalar.eq_of_val_eq (by simpa using h))
          have : (1#u128).val = 1 := rfl
          omega
      apply WP.spec_bind hacc2_spec; intro acc2 hacc2
      have hk_b : k1.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hk_b); intro k2 hk2
      rw [WP.spec_ok]; dsimp only
      have hk2_val : k2.val = k1.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      have hstep1 : e.val - k1.val = (e.val - k2.val) + 1 := by omega
      have hlo' : 2 ^ (e.val - k2.val) ≤ acc2.val := by
        rw [hstep1, Nat.pow_succ] at hlo1; omega
      have hhi' : acc2.val ≤ 2 ^ (e.val - k2.val + 1) := by
        have hstep2 : e.val - k1.val + 1 = (e.val - k2.val + 1) + 1 := by omega
        rw [hstep2, Nat.pow_succ] at hhi1; omega
      exact ⟨⟨by omega, hlo', hhi'⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only
      have hkeq : k1.val = sh.val := by scalar_tac
      have h48 : e.val - k1.val = 48 := by omega
      rw [h48] at hlo1 hhi1
      norm_num at hlo1 hhi1
      exact ⟨hlo1, hhi1⟩
  · exact ⟨hk, hlo, hhi⟩

private theorem pow2_u128_loop_spec (e : Std.U64) (p : Std.U128) (j : Std.U64)
    (he : e.val ≤ 127) (hj : j.val ≤ e.val) (hp : p.val = 2 ^ j.val) :
    log2_upper_u128_q32_loop1 e p j ⦃ r => r.val = 2 ^ e.val ⦄ := by
  unfold log2_upper_u128_q32_loop1
  apply loop.spec_decr_nat
    (measure := fun st : Std.U128 × Std.U64 => e.val - st.2.val)
    (inv := fun st : Std.U128 × Std.U64 => st.2.val ≤ e.val ∧ st.1.val = 2 ^ st.2.val)
  · rintro ⟨p1, j1⟩ ⟨hj1, hp1⟩
    dsimp only at hj1 hp1 ⊢
    unfold log2_upper_u128_q32_loop1.body
    by_cases hlt : j1 < e
    · rw [ite_eq_left hlt]
      have hjv : j1.val < e.val := by scalar_tac
      have hpow_le : 2 ^ j1.val ≤ 2 ^ 126 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2v : (2#u128 : Std.U128).val = 2 := rfl
      have hmb : p1.val * (2#u128 : Std.U128).val ≤ U128.max := by
        rw [u128_max_val, hp1, h2v]; omega
      apply WP.spec_bind (U128.mul_spec hmb); intro p2 hp2
      have hjb : j1.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hjb); intro j2 hj2
      rw [WP.spec_ok]; dsimp only
      have hj2_v : j2.val = j1.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      have hp2_v : p2.val = 2 ^ j2.val := by
        rw [h2v] at hp2; rw [hj2_v, Nat.pow_succ]; omega
      exact ⟨⟨by omega, hp2_v⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only
      have hjeq : j1.val = e.val := by scalar_tac
      rw [hp1, hjeq]
  · exact ⟨hj, hp⟩

private theorem l2u_loop6_eq_loop1 : log2_upper_u128_q32_loop6 = log2_upper_u128_q32_loop1 := rfl

private theorem l2u_sq_loop_spec (y : Std.U128) (frac step : Std.U64)
    (hstep : step.val ≤ 32)
    (hy1 : 281474976710656 ≤ y.val) (hy2 : y.val < 562949953421312)
    (hfrac : frac.val + 2 ^ (32 - step.val) ≤ 4294967296) :
    log2_upper_u128_q32_loop2 y frac step ⦃ r => r.val + 1 ≤ 4294967296 ⦄ := by
  unfold log2_upper_u128_q32_loop2
  apply loop.spec_decr_nat
    (measure := fun st : Std.U128 × Std.U64 × Std.U64 => 32 - st.2.2.val)
    (inv := fun st : Std.U128 × Std.U64 × Std.U64 =>
      st.2.2.val ≤ 32 ∧ 281474976710656 ≤ st.1.val ∧ st.1.val < 562949953421312 ∧
      st.2.1.val + 2 ^ (32 - st.2.2.val) ≤ 4294967296)
  · rintro ⟨y0, frac0, step0⟩ ⟨hs0, hy01, hy02, hf0⟩
    dsimp only at hs0 hy01 hy02 hf0 ⊢
    unfold log2_upper_u128_q32_loop2.body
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
      have hsub1 : (1#u128 : Std.U128).val ≤ (281474976710656#u128 : Std.U128).val := by decide
      apply WP.spec_bind (U128.sub_spec hsub1); intro i1 hi1
      have hi1_v : i1.val = 281474976710655 := by
        have h1 : (281474976710656#u128).val = 281474976710656 := rfl
        have h2 : (1#u128).val = 1 := rfl; omega
      have hi2_b : i.val + i1.val ≤ U128.max := by rw [u128_max_val]; nlinarith
      apply WP.spec_bind (U128.add_spec hi2_b); intro i2 hi2
      have hsc_nz : (281474976710656#u128 : Std.U128).val ≠ 0 := by decide
      apply WP.spec_bind (U128.div_spec i2 hsc_nz); intro sq hsq
      have hsq_v : sq.val = (y0.val * y0.val + 281474976710655) / 281474976710656 := by
        have : (281474976710656#u128).val = 281474976710656 := rfl; rw [hsq, hi2, hi, hi1_v, this]
      have hsq_lo : 281474976710656 ≤ sq.val := by
        rw [hsq_v]; apply (Nat.le_div_iff_mul_le (by norm_num)).mpr; nlinarith
      have hsq_hi : sq.val ≤ 4 * 281474976710656 - 3 := by
        rw [hsq_v]; apply Nat.div_le_of_le_mul; nlinarith
      have hpow2_step : 2 ^ (32 - step0.val) = 2 * 2 ^ (31 - step0.val) := by
        rw [show 32 - step0.val = (31 - step0.val) + 1 by omega, Nat.pow_succ, mul_comm]
      have hpair_spec :
          (if sq >= 562949953421312#u128 then do
             let frac2 ← frac0 + bit
             let i3 ← sq + 1#u128
             let y2 ← i3 / 2#u128
             ok (y2, frac2)
           else ok (sq, frac0)) ⦃ p =>
            281474976710656 ≤ p.1.val ∧ p.1.val < 562949953421312 ∧
            p.2.val + 2 ^ (31 - step0.val) ≤ 4294967296 ⦄ := by
        by_cases hge : sq >= 562949953421312#u128
        · rw [ite_eq_left hge]
          have hsq_ge : 562949953421312 ≤ sq.val := by scalar_tac
          have hfb : frac0.val + bit.val ≤ U64.max := by
            rw [u64_max_val, hbit, hbs_v]; omega
          apply WP.spec_bind (U64.add_spec hfb); intro frac2 hfrac2
          have hsq1_b : sq.val + (1#u128 : Std.U128).val ≤ U128.max := by
            rw [u128_max_val]; have : (1#u128).val = 1 := rfl; omega
          apply WP.spec_bind (U128.add_spec hsq1_b); intro i3 hi3
          have h2nz : (2#u128 : Std.U128).val ≠ 0 := by decide
          apply WP.spec_bind (U128.div_spec i3 h2nz); intro y2 hy2_div
          rw [WP.spec_ok]
          have h2v : (2#u128).val = 2 := rfl
          have h1v : (1#u128).val = 1 := rfl
          have hy2_v : y2.val = (sq.val + 1) / 2 := by rw [hy2_div, hi3, h2v, h1v]
          exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [hfrac2, hbit, hbs_v]; omega⟩
        · rw [ite_eq_right hge, WP.spec_ok]
          have hsq_lt : sq.val < 562949953421312 := by scalar_tac
          exact ⟨hsq_lo, hsq_lt, by dsimp only; omega⟩
      apply WP.spec_bind hpair_spec; intro p hp
      have hsb : step0.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hsb); intro step1 hstep1
      rw [WP.spec_ok]; dsimp only
      have hs1_v : step1.val = step0.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      exact ⟨⟨by omega, hp.1, hp.2.1, by rw [hs1_v, show 32 - (step0.val + 1) = 31 - step0.val by omega]; exact hp.2.2⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only
      have hseq : step0.val = 32 := by scalar_tac
      rw [hseq] at hf0; norm_num at hf0; exact hf0
  · exact ⟨hstep, hy1, hy2, hfrac⟩

private theorem l2u_loop3_eq : log2_upper_u128_q32_loop3 = log2_upper_u128_q32_loop2 := rfl
private theorem l2u_loop4_eq : log2_upper_u128_q32_loop4 = log2_upper_u128_q32_loop2 := rfl
private theorem l2u_loop7_eq : log2_upper_u128_q32_loop7 = log2_upper_u128_q32_loop2 := rfl
private theorem l2u_loop8_eq : log2_upper_u128_q32_loop8 = log2_upper_u128_q32_loop2 := rfl
private theorem l2u_loop9_eq : log2_upper_u128_q32_loop9 = log2_upper_u128_q32_loop2 := rfl

private theorem l2u_tail_spec (e : Std.U64) (y : Std.U128)
    (he : e.val ≤ 127) (hy1 : 281474976710656 ≤ y.val) (hy2 : y.val < 562949953421312) :
    (do
      let frac ← log2_upper_u128_q32_loop2 y 0#u64 0#u64
      let i ← e * Q32_ONE
      let i1 ← i + frac
      let res ← i1 + 1#u64
      ok (some res)) ⦃ out => ∃ r, out = some r ∧ r.val ≤ 128 * 4294967296 ⦄ := by
  have hf := l2u_sq_loop_spec y 0#u64 0#u64 (by decide) hy1 hy2 (by decide)
  apply WP.spec_bind hf; intro frac hfrac
  have hq := val_Q32_ONE
  have hmb : e.val * Q32_ONE.val ≤ U64.max := by rw [u64_max_val, hq]; omega
  apply WP.spec_bind (U64.mul_spec hmb); intro i hi
  have hab : i.val + frac.val ≤ U64.max := by rw [u64_max_val, hi, hq]; omega
  apply WP.spec_bind (U64.add_spec hab); intro i1 hi1
  have hab2 : i1.val + (1#u64 : Std.U64).val ≤ U64.max := by
    rw [u64_max_val, hi1, hi, hq]; have : (1#u64).val = 1 := rfl; omega
  apply WP.spec_bind (U64.add_spec hab2); intro res hres
  rw [WP.spec_ok]
  have : (1#u64).val = 1 := rfl
  exact ⟨res, rfl, by rw [hres, hi1, hi, hq]; omega⟩

theorem s5_log2_upper_u128_q32_spec (x : Std.U128) :
    ∃ out, log2_upper_u128_q32 x = ok out ∧
      (x.val = 0 ↔ out = none) ∧
      (x.val = 1 → out = some 0#u64) ∧
      (1 ≤ x.val → ∃ v, out = some v ∧ v.val ≤ 128 * 4294967296) := by
  refine wp_to_exists ?_
  unfold log2_upper_u128_q32
  by_cases hx0 : x = 0#u128
  · rw [ite_eq_left hx0, WP.spec_ok]
    have hxv : x.val = 0 := by rw [hx0]; rfl
    exact ⟨⟨fun _ => rfl, fun _ => hxv⟩, fun h => by omega, fun h => by omega⟩
  · rw [ite_eq_right hx0]
    have hxv : 1 ≤ x.val := by
      have : x.val ≠ 0 := fun h => hx0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    by_cases hx1 : x = 1#u128
    · rw [ite_eq_left hx1, WP.spec_ok]
      have hxv1 : x.val = 1 := by rw [hx1]; rfl
      exact ⟨⟨fun h => by omega, fun h => by cases h⟩, fun _ => rfl,
        fun _ => ⟨0#u64, rfl, by decide⟩⟩
    · rw [ite_eq_right hx1]
      have hxv2 : 2 ≤ x.val := by
        have : x.val ≠ 1 := fun h => hx1 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      obtain ⟨e_opt, he_ok, _, he_some⟩ := s5_floor_log2_u128_spec x
      obtain ⟨v, rfl, hv127, hvlo, hvhi⟩ := he_some hxv
      rw [he_ok, bind_ok]; dsimp only
      have hq := val_Q32_ONE
      by_cases hv48 : v <= 48#u64
      · rw [ite_eq_left hv48]
        have hv_le48 : v.val ≤ 48 := by scalar_tac
        have hsub : v.val ≤ (48#u64 : Std.U64).val := by have : (48#u64).val = 48 := rfl; omega
        apply WP.spec_bind (U64.sub_spec hsub); intro sh hsh
        have hsh_v : sh.val = 48 - v.val := by have : (48#u64).val = 48 := rfl; omega
        have hl0 := l2u_loop0_spec v sh x 0#u64 hv_le48 hsh_v (Nat.zero_le _)
          (by simpa using hvlo) (by simpa using hvhi)
        apply WP.spec_bind hl0; intro y hy
        by_cases hysc : y = 281474976710656#u128
        · rw [ite_eq_left hysc]
          have hv_le127 : v <= 127#u64 := by scalar_tac
          rw [ite_eq_left hv_le127]
          have hl1 := pow2_u128_loop_spec v 1#u128 0#u64 hv127 (Nat.zero_le _) (by decide)
          apply WP.spec_bind hl1; intro p hp
          by_cases hpx : p = x
          · rw [ite_eq_left hpx, bind_ok, ite_eq_left rfl]
            have hmb : v.val * Q32_ONE.val ≤ U64.max := by rw [u64_max_val, hq]; omega
            apply WP.spec_bind (U64.mul_spec hmb); intro i hi
            rw [WP.spec_ok]
            exact ⟨⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
              fun _ => ⟨i, rfl, by rw [hi, hq]; omega⟩⟩
          · rw [ite_eq_right hpx, bind_ok, ite_eq_right Bool.false_ne_true]
            exact WP.spec_mono (l2u_tail_spec v y hv127 hy.1 hy.2) (fun out hout =>
              ⟨⟨fun h => by omega, fun h => by rcases hout with ⟨r, hr, _⟩; rw [hr] at h; cases h⟩,
               fun h => by omega, fun _ => hout⟩)
        · rw [ite_eq_right hysc, l2u_loop4_eq]
          exact WP.spec_mono (l2u_tail_spec v y hv127 hy.1 hy.2) (fun out hout =>
            ⟨⟨fun h => by omega, fun h => by rcases hout with ⟨r, hr, _⟩; rw [hr] at h; cases h⟩,
             fun h => by omega, fun _ => hout⟩)
      · rw [ite_eq_right hv48]
        have hv_gt48 : 48 < v.val := by scalar_tac
        have hsub : (48#u64 : Std.U64).val ≤ v.val := by have : (48#u64).val = 48 := rfl; omega
        apply WP.spec_bind (U64.sub_spec hsub); intro sh hsh
        have hsh_v : sh.val = v.val - 48 := by have : (48#u64).val = 48 := rfl; omega
        have hl5 := l2u_loop5_spec v sh x 0#u64 hv_gt48 hv127 hsh_v (Nat.zero_le _)
          (by simpa using hvlo) (by simpa using Nat.le_of_lt hvhi)
        apply WP.spec_bind hl5; intro acc hacc
        have hpair :
            (if acc >= 562949953421312#u128 then do
               let i ← if v < 127#u64 then v + 1#u64 else ok v
               ok (i, 281474976710656#u128)
             else ok (v, acc)) ⦃ ey =>
              ey.1.val ≤ 127 ∧ 281474976710656 ≤ ey.2.val ∧ ey.2.val < 562949953421312 ⦄ := by
          by_cases hge : acc >= 562949953421312#u128
          · rw [ite_eq_left hge]
            by_cases hvlt : v < 127#u64
            · rw [ite_eq_left hvlt]
              have hvb : v.val + (1#u64 : Std.U64).val ≤ U64.max := by
                rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
              apply WP.spec_bind (U64.add_spec hvb); intro i hi
              rw [WP.spec_ok]; dsimp only
              have hv_lt127 : v.val < 127 := by scalar_tac
              have h1v : (1#u64 : Std.U64).val = 1 := rfl
              exact ⟨by omega, by decide, by decide⟩
            · rw [ite_eq_right hvlt, bind_ok, WP.spec_ok]; dsimp only
              exact ⟨hv127, by decide, by decide⟩
          · rw [ite_eq_right hge, WP.spec_ok]; dsimp only
            have : acc.val < 562949953421312 := by scalar_tac
            exact ⟨hv127, hacc.1, this⟩
        apply WP.spec_bind hpair; intro ey hey
        rcases ey with ⟨e, y⟩
        dsimp only [Aeneas.Std.uncurry] at hey ⊢
        by_cases hysc : y = 281474976710656#u128
        · rw [ite_eq_left hysc]
          have he_le127 : e <= 127#u64 := by scalar_tac
          rw [ite_eq_left he_le127, l2u_loop6_eq_loop1]
          have hl6 := pow2_u128_loop_spec e 1#u128 0#u64 hey.1 (Nat.zero_le _) (by decide)
          apply WP.spec_bind hl6; intro p hp
          by_cases hpx : p = x
          · rw [ite_eq_left hpx, bind_ok, ite_eq_left rfl]
            have hmb : e.val * Q32_ONE.val ≤ U64.max := by rw [u64_max_val, hq]; omega
            apply WP.spec_bind (U64.mul_spec hmb); intro i hi
            rw [WP.spec_ok]
            exact ⟨⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
              fun _ => ⟨i, rfl, by rw [hi, hq]; omega⟩⟩
          · rw [ite_eq_right hpx, bind_ok, ite_eq_right Bool.false_ne_true, l2u_loop7_eq]
            exact WP.spec_mono (l2u_tail_spec e y hey.1 hey.2.1 hey.2.2) (fun out hout =>
              ⟨⟨fun h => by omega, fun h => by rcases hout with ⟨r, hr, _⟩; rw [hr] at h; cases h⟩,
               fun h => by omega, fun _ => hout⟩)
        · rw [ite_eq_right hysc, l2u_loop9_eq]
          exact WP.spec_mono (l2u_tail_spec e y hey.1 hey.2.1 hey.2.2) (fun out hout =>
            ⟨⟨fun h => by omega, fun h => by rcases hout with ⟨r, hr, _⟩; rw [hr] at h; cases h⟩,
             fun h => by omega, fun _ => hout⟩)

theorem s5_log2_upper_q32_spec (x : Std.U64) :
    ∃ out, log2_upper_q32 x = ok out ∧
      (x.val = 0 ↔ out = none) ∧
      (x.val = 1 → out = some 0#u64) ∧
      (1 ≤ x.val → ∃ v, out = some v ∧ v.val ≤ 128 * 4294967296) := by
  unfold log2_upper_q32
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U128 x).val = x.val := by scalar_tac
  obtain ⟨out, hok, h0, h1, hge⟩ := s5_log2_upper_u128_q32_spec (UScalar.cast .U128 x)
  rw [hcast] at h0 h1 hge
  exact ⟨out, hok, h0, h1, hge⟩

theorem s5_log2_upper_q32_pos_of_ge2 (x : Std.U64) (hx : 2 ≤ x.val) :
    ∃ v, log2_upper_q32 x = ok (some v) ∧ 1 ≤ v.val ∧ v.val ≤ 128 * 4294967296 := by
  suffices h : log2_upper_q32 x ⦃ out => ∃ r, out = some r ∧ 1 ≤ r.val ∧ r.val ≤ 128 * 4294967296 ⦄ by
    obtain ⟨out, hok, r, hr, hpos, hle⟩ := wp_to_exists h
    rw [hr] at hok; exact ⟨r, hok, hpos, hle⟩
  unfold log2_upper_q32
  simp only [lift, bind_ok]
  set x128 : Std.U128 := UScalar.cast .U128 x
  have hx128 : x128.val = x.val := by scalar_tac
  unfold log2_upper_u128_q32
  have hne0 : x128 ≠ 0#u128 := fun h => by have hv0 : x128.val = 0 := (by rw [h]; rfl); omega
  have hne1 : x128 ≠ 1#u128 := fun h => by have hv1 : x128.val = 1 := (by rw [h]; rfl); omega
  rw [ite_eq_right hne0, ite_eq_right hne1]
  obtain ⟨e_opt, he_ok, _, he_some⟩ := s5_floor_log2_u128_spec x128
  obtain ⟨v, rfl, hv127, hvlo, hvhi⟩ := he_some (by omega)
  rw [he_ok, bind_ok]; dsimp only
  have hv_ge1 : 1 ≤ v.val := by
    by_contra h0; have hv0 : v.val = 0 := by omega
    rw [hv0] at hvhi; norm_num at hvhi; omega
  have hq := val_Q32_ONE
  have htail_pos : ∀ (e : Std.U64) (y : Std.U128),
      1 ≤ e.val → e.val ≤ 127 → 281474976710656 ≤ y.val → y.val < 562949953421312 →
      (do
        let frac ← log2_upper_u128_q32_loop2 y 0#u64 0#u64
        let i ← e * Q32_ONE
        let i1 ← i + frac
        let res ← i1 + 1#u64
        ok (some res)) ⦃ out => ∃ r, out = some r ∧ 1 ≤ r.val ∧ r.val ≤ 128 * 4294967296 ⦄ := by
    intro e y he1 he127 hy1 hy2
    have hf := l2u_sq_loop_spec y 0#u64 0#u64 (by decide) hy1 hy2 (by decide)
    apply WP.spec_bind hf; intro frac hfrac
    have hmb : e.val * Q32_ONE.val ≤ U64.max := by rw [u64_max_val, hq]; omega
    apply WP.spec_bind (U64.mul_spec hmb); intro i hi
    have hi_le : i.val ≤ 127 * 4294967296 := by rw [hi, hq]; omega
    have hab : i.val + frac.val ≤ U64.max := by rw [u64_max_val]; omega
    apply WP.spec_bind (U64.add_spec hab); intro i1 hi1
    have hab2 : i1.val + (1#u64 : Std.U64).val ≤ U64.max := by
      rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
    apply WP.spec_bind (U64.add_spec hab2); intro res hres
    rw [WP.spec_ok]; have : (1#u64).val = 1 := rfl
    exact ⟨res, rfl, by omega, by omega⟩
  by_cases hv48 : v <= 48#u64
  · rw [ite_eq_left hv48]
    have hv_le48 : v.val ≤ 48 := by scalar_tac
    have hsub : v.val ≤ (48#u64 : Std.U64).val := by have : (48#u64).val = 48 := rfl; omega
    apply WP.spec_bind (U64.sub_spec hsub); intro sh hsh
    have hsh_v : sh.val = 48 - v.val := by have : (48#u64).val = 48 := rfl; omega
    have hl0 := l2u_loop0_spec v sh x128 0#u64 hv_le48 hsh_v (Nat.zero_le _)
      (by simpa using hvlo) (by simpa using hvhi)
    apply WP.spec_bind hl0; intro y hy
    by_cases hysc : y = 281474976710656#u128
    · rw [ite_eq_left hysc]
      have hv_le127 : v <= 127#u64 := by scalar_tac
      rw [ite_eq_left hv_le127]
      have hl1 := pow2_u128_loop_spec v 1#u128 0#u64 hv127 (Nat.zero_le _) (by decide)
      apply WP.spec_bind hl1; intro p hp
      by_cases hpx : p = x128
      · rw [ite_eq_left hpx, bind_ok, ite_eq_left rfl]
        have hmb : v.val * Q32_ONE.val ≤ U64.max := by rw [u64_max_val, hq]; omega
        apply WP.spec_bind (U64.mul_spec hmb); intro i hi
        rw [WP.spec_ok]; exact ⟨i, rfl, by rw [hi, hq]; omega, by rw [hi, hq]; omega⟩
      · rw [ite_eq_right hpx, bind_ok, ite_eq_right Bool.false_ne_true]
        exact htail_pos v y hv_ge1 hv127 hy.1 hy.2
    · rw [ite_eq_right hysc, l2u_loop4_eq]
      exact htail_pos v y hv_ge1 hv127 hy.1 hy.2
  · rw [ite_eq_right hv48]
    have hv_gt48 : 48 < v.val := by scalar_tac
    have hsub : (48#u64 : Std.U64).val ≤ v.val := by have : (48#u64).val = 48 := rfl; omega
    apply WP.spec_bind (U64.sub_spec hsub); intro sh hsh
    have hsh_v : sh.val = v.val - 48 := by have : (48#u64).val = 48 := rfl; omega
    have hl5 := l2u_loop5_spec v sh x128 0#u64 hv_gt48 hv127 hsh_v (Nat.zero_le _)
      (by simpa using hvlo) (by simpa using Nat.le_of_lt hvhi)
    apply WP.spec_bind hl5; intro acc hacc
    have hpair :
        (if acc >= 562949953421312#u128 then do
           let i ← if v < 127#u64 then v + 1#u64 else ok v
           ok (i, 281474976710656#u128)
         else ok (v, acc)) ⦃ ey =>
          1 ≤ ey.1.val ∧ ey.1.val ≤ 127 ∧ 281474976710656 ≤ ey.2.val ∧ ey.2.val < 562949953421312 ⦄ := by
      by_cases hge : acc >= 562949953421312#u128
      · rw [ite_eq_left hge]
        by_cases hvlt : v < 127#u64
        · rw [ite_eq_left hvlt]
          have hvb : v.val + (1#u64 : Std.U64).val ≤ U64.max := by
            rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
          apply WP.spec_bind (U64.add_spec hvb); intro i hi
          rw [WP.spec_ok]; dsimp only
          have hv_lt127 : v.val < 127 := by scalar_tac
          have h1v : (1#u64 : Std.U64).val = 1 := rfl
          exact ⟨by omega, by omega, by decide, by decide⟩
        · rw [ite_eq_right hvlt, bind_ok, WP.spec_ok]; dsimp only
          exact ⟨hv_ge1, hv127, by decide, by decide⟩
      · rw [ite_eq_right hge, WP.spec_ok]; dsimp only
        have : acc.val < 562949953421312 := by scalar_tac
        exact ⟨hv_ge1, hv127, hacc.1, this⟩
    apply WP.spec_bind hpair; intro ey hey
    rcases ey with ⟨e, y⟩; dsimp only [Aeneas.Std.uncurry] at hey ⊢
    by_cases hysc : y = 281474976710656#u128
    · rw [ite_eq_left hysc]
      have he_le127 : e <= 127#u64 := by scalar_tac
      rw [ite_eq_left he_le127, l2u_loop6_eq_loop1]
      have hl6 := pow2_u128_loop_spec e 1#u128 0#u64 hey.2.1 (Nat.zero_le _) (by decide)
      apply WP.spec_bind hl6; intro p hp
      by_cases hpx : p = x128
      · rw [ite_eq_left hpx, bind_ok, ite_eq_left rfl]
        have hmb : e.val * Q32_ONE.val ≤ U64.max := by rw [u64_max_val, hq]; omega
        apply WP.spec_bind (U64.mul_spec hmb); intro i hi
        rw [WP.spec_ok]; exact ⟨i, rfl, by rw [hi, hq]; omega, by rw [hi, hq]; omega⟩
      · rw [ite_eq_right hpx, bind_ok, ite_eq_right Bool.false_ne_true, l2u_loop7_eq]
        exact htail_pos e y hey.1 hey.2.1 hey.2.2.1 hey.2.2.2
    · rw [ite_eq_right hysc, l2u_loop9_eq]
      exact htail_pos e y hey.1 hey.2.1 hey.2.2.1 hey.2.2.2

theorem s5_log2_ratio_upper_q32_spec (num den : Std.U64) :
    ∃ out, log2_ratio_upper_q32 num den = ok out ∧
      ((den.val = 0 ∨ num.val < den.val) ↔ out = none) ∧
      ((1 ≤ den.val ∧ num.val = den.val) → out = some 0#u64) ∧
      ((1 ≤ den.val ∧ den.val ≤ num.val) → ∃ v, out = some v ∧ v.val ≤ 128 * 4294967296) := by
  refine wp_to_exists ?_
  unfold log2_ratio_upper_q32
  by_cases hd0 : den = 0#u64
  · rw [ite_eq_left hd0, WP.spec_ok]
    have hdv : den.val = 0 := by rw [hd0]; rfl
    exact ⟨⟨fun _ => rfl, fun _ => Or.inl hdv⟩, fun h => by omega, fun h => by omega⟩
  · rw [ite_eq_right hd0]
    have hdv : 1 ≤ den.val := by
      have : den.val ≠ 0 := fun h => hd0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    by_cases hlt : num < den
    · rw [ite_eq_left hlt, WP.spec_ok]
      have hnv : num.val < den.val := by scalar_tac
      exact ⟨⟨fun _ => rfl, fun _ => Or.inr hnv⟩, fun h => by omega, fun h => by omega⟩
    · rw [ite_eq_right hlt]
      have hge : den.val ≤ num.val := by scalar_tac
      by_cases heq : num = den
      · rw [ite_eq_left heq, WP.spec_ok]
        have hnv : num.val = den.val := by rw [heq]
        exact ⟨⟨fun h => by omega, fun h => by cases h⟩, fun _ => rfl,
          fun _ => ⟨0#u64, rfl, by decide⟩⟩
      · rw [ite_eq_right heq]
        have hgt : den.val < num.val := by
          have : num.val ≠ den.val := fun h => heq (UScalar.eq_of_val_eq h)
          omega
        simp only [lift, bind_ok]
        have hcnum : (UScalar.cast .U128 num).val = num.val := by scalar_tac
        have hcden : (UScalar.cast .U128 den).val = den.val := by scalar_tac
        have hnum_le : num.val ≤ 18446744073709551615 := by scalar_tac
        have hden_le : den.val ≤ 18446744073709551615 := by scalar_tac
        have hsc_v : (281474976710656#u128 : Std.U128).val = 281474976710656 := rfl
        have hpb : (UScalar.cast .U128 num).val * (281474976710656#u128 : Std.U128).val ≤ U128.max := by
          rw [u128_max_val, hcnum, hsc_v]; omega
        apply WP.spec_bind (U128.mul_spec hpb); intro prod hprod
        have hpv : prod.val = num.val * 281474976710656 := by rw [hprod, hcnum, hsc_v]
        have hab : prod.val + (UScalar.cast .U128 den).val ≤ U128.max := by
          rw [u128_max_val, hpv, hcden]; omega
        apply WP.spec_bind (U128.add_spec hab); intro i2 hi2
        have hsb : (1#u128 : Std.U128).val ≤ i2.val := by
          have : (1#u128).val = 1 := rfl; omega
        apply WP.spec_bind (U128.sub_spec hsb); intro i3 hi3
        have hdnz : (UScalar.cast .U128 den).val ≠ 0 := by omega
        apply WP.spec_bind (U128.div_spec i3 hdnz); intro q hq
        have hqv : 1 ≤ q.val := by
          rw [hq, hi3.1, hi2, hpv, hcden]
          have h1v : (1#u128 : Std.U128).val = 1 := rfl; rw [h1v]
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          omega
        obtain ⟨lg_opt, hlg_ok, _, _, hlg_some⟩ := s5_log2_upper_u128_q32_spec q
        obtain ⟨lg, rfl, hlg_le⟩ := hlg_some hqv
        rw [hlg_ok, bind_ok]; dsimp only
        have hq1 := val_Q32_ONE
        have h48v : (48#u64 : Std.U64).val = 48 := rfl
        have hoff_b : (48#u64 : Std.U64).val * Q32_ONE.val ≤ U64.max := by
          rw [u64_max_val, hq1, h48v]; omega
        apply WP.spec_bind (U64.mul_spec hoff_b); intro offset hoff
        by_cases hle : lg <= offset
        · rw [ite_eq_left hle, WP.spec_ok]
          exact ⟨⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
            fun _ => ⟨1#u64, rfl, by decide⟩⟩
        · rw [ite_eq_right hle]
          have hsub_off : offset.val ≤ lg.val := by scalar_tac
          apply WP.spec_bind (U64.sub_spec hsub_off); intro i6 hi6
          rw [WP.spec_ok]
          exact ⟨⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
            fun _ => ⟨i6, rfl, by omega⟩⟩

-- ============================================================================
-- 3. `exact_svp_regime_ok`, `pad_blocks_checked`, `blichfeldt_log2_upper_q32`
-- ============================================================================

theorem s5_exact_svp_regime_ok_iff (k beta : Std.U64) :
    ∃ ok_b, exact_svp_regime_ok k beta = ok ok_b ∧
      (ok_b = true ↔ 1 ≤ k.val ∧ k.val ≤ beta.val ∧ beta.val ≤ 256) :=
  wp_to_exists (by
    unfold exact_svp_regime_ok
    have hb := val_MAX_BETA
    split_ifs <;> rw [WP.spec_ok] <;> scalar_tac)

theorem s5_pad_blocks_checked_spec (k beta : Std.U64) :
    ∃ out, pad_blocks_checked k beta = ok out ∧
      ((k.val = 0 ∨ k.val > 65536 ∨ beta.val < 2 ∨ beta.val > 256) ↔ out = none) ∧
      (∀ b k_pad, out = some (b, k_pad) →
        b.val = min k.val beta.val ∧
        1 ≤ b.val ∧
        k.val ≤ k_pad.val ∧
        k_pad.val < k.val + b.val ∧
        k_pad.val % b.val = 0 ∧
        k_pad.val = ((k.val + b.val - 1) / b.val) * b.val) := by
  refine wp_to_exists ?_
  unfold pad_blocks_checked
  have hmk := val_MAX_RANK_K
  have hmb := val_MAX_BETA
  by_cases hk0 : k = 0#u64
  · rw [ite_eq_left hk0, WP.spec_ok]
    have : k.val = 0 := by rw [hk0]; rfl
    exact ⟨⟨fun _ => rfl, fun _ => Or.inl this⟩, fun _ _ h => by cases h⟩
  · rw [ite_eq_right hk0]
    by_cases hkm : k > MAX_RANK_K
    · rw [ite_eq_left hkm, WP.spec_ok]
      have : k.val > 65536 := by scalar_tac
      exact ⟨⟨fun _ => rfl, fun _ => Or.inr (Or.inl this)⟩, fun _ _ h => by cases h⟩
    · rw [ite_eq_right hkm]
      by_cases hb2 : beta < 2#u64
      · rw [ite_eq_left hb2, WP.spec_ok]
        have : beta.val < 2 := by scalar_tac
        exact ⟨⟨fun _ => rfl, fun _ => Or.inr (Or.inr (Or.inl this))⟩, fun _ _ h => by cases h⟩
      · rw [ite_eq_right hb2]
        by_cases hbm : beta > MAX_BETA
        · rw [ite_eq_left hbm, WP.spec_ok]
          have : beta.val > 256 := by scalar_tac
          exact ⟨⟨fun _ => rfl, fun _ => Or.inr (Or.inr (Or.inr this))⟩, fun _ _ h => by cases h⟩
        · rw [ite_eq_right hbm]
          have hk1 : 1 ≤ k.val := by
            have : k.val ≠ 0 := fun h => hk0 (UScalar.eq_of_val_eq (by simpa using h)); omega
          have hkle : k.val ≤ 65536 := by scalar_tac
          have hbge : 2 ≤ beta.val := by scalar_tac
          have hble : beta.val ≤ 256 := by scalar_tac
          have hb_spec : (if k <= beta then ok k else ok beta) ⦃ b =>
              b.val = min k.val beta.val ∧ 1 ≤ b.val ∧ b.val ≤ 256 ⦄ := by
            split_ifs <;> rw [WP.spec_ok] <;> constructor <;> scalar_tac
          apply WP.spec_bind hb_spec; intro b hb
          have hab : k.val + b.val ≤ U64.max := by rw [u64_max_val]; omega
          apply WP.spec_bind (U64.add_spec hab); intro i hi
          have hsb : (1#u64 : Std.U64).val ≤ i.val := by have : (1#u64).val = 1 := rfl; omega
          apply WP.spec_bind (U64.sub_spec hsb); intro i1 hi1
          have hbnz : b.val ≠ 0 := by omega
          apply WP.spec_bind (U64.div_spec i1 hbnz); intro blocks hblk
          have hblk_v : blocks.val = (k.val + b.val - 1) / b.val := by
            have h1v : (1#u64 : Std.U64).val = 1 := rfl; rw [hblk, hi1.1, hi, h1v]
          have hblk_le : blocks.val ≤ k.val + b.val := by
            rw [hblk_v]; exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
          have hmul_b : blocks.val * b.val ≤ U64.max := by
            rw [u64_max_val]; exact Nat.le_trans (Nat.mul_le_mul hblk_le hb.2.2) (by omega)
          apply WP.spec_bind (U64.mul_spec hmul_b); intro k_pad hkpad
          rw [WP.spec_ok]
          have hdm : b.val * ((k.val + b.val - 1) / b.val) + (k.val + b.val - 1) % b.val = k.val + b.val - 1 :=
            Nat.div_add_mod (k.val + b.val - 1) b.val
          have hmlt : (k.val + b.val - 1) % b.val < b.val := Nat.mod_lt _ (by omega)
          have hkpad_v : k_pad.val = ((k.val + b.val - 1) / b.val) * b.val := by rw [hkpad, hblk_v]
          have hcomm : b.val * ((k.val + b.val - 1) / b.val) = ((k.val + b.val - 1) / b.val) * b.val := mul_comm _ _
          refine ⟨⟨fun h => by omega, fun h => by cases h⟩, ?_⟩
          intro b' kp' heq
          have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj heq)
          subst h1; subst h2
          exact ⟨hb.1, hb.2.1, by omega, by omega,
            by rw [hkpad_v, Nat.mul_mod_left], hkpad_v⟩

private theorem blichfeldt_len : BLICHFELDT_LOG2_Q32.val.length = 257 := by
  rw [BLICHFELDT_LOG2_Q32.property, val_257_usize]

private def listNonDecr : List Std.U64 → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.val ≤ b.val) && listNonDecr (b :: rest)

private theorem listNonDecr_getElem (l : List Std.U64) (h : listNonDecr l = true) :
    ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i].val ≤ l[j].val := by
  induction l with
  | nil => intro i j hi; simp at hi
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro i j hi hj hij
      have hi0 : i = 0 := by simp at hi; omega
      have hj0 : j = 0 := by simp at hj; omega
      subst hi0; subst hj0; exact le_rfl
    | cons b rest =>
      simp only [listNonDecr, Bool.and_eq_true, decide_eq_true_eq] at h
      have hih := ih h.2
      intro i j hi hj hij
      simp only [List.length_cons] at hi hj
      cases i with
      | zero =>
        cases j with
        | zero => exact le_rfl
        | succ j' =>
          have hstep := hih 0 j' (by simp) (by simp only [List.length_cons]; omega) (Nat.zero_le _)
          exact le_trans h.1 hstep
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact hih i' j' (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) (by omega)

set_option maxRecDepth 8192 in
private theorem blichfeldt_table_checks :
    (BLICHFELDT_LOG2_Q32.val[1]'(by rw [blichfeldt_len]; omega)).val = 0 ∧
    (BLICHFELDT_LOG2_Q32.val.all (fun x => decide (x.val ≤ 21467502984))) = true ∧
    ((BLICHFELDT_LOG2_Q32.val.drop 2).all (fun x => decide (0 < x.val))) = true ∧
    listNonDecr BLICHFELDT_LOG2_Q32.val = true := by
  unfold BLICHFELDT_LOG2_Q32
  exact ⟨by rfl, by rfl, by rfl, by rfl⟩

private theorem blichfeldt_val_at_1 :
    (BLICHFELDT_LOG2_Q32.val[1]'(by rw [blichfeldt_len]; omega)).val = 0 :=
  blichfeldt_table_checks.1

private theorem blichfeldt_le_bound (b : ℕ) (hb : b < 257) :
    (BLICHFELDT_LOG2_Q32.val[b]'(by rw [blichfeldt_len]; omega)).val ≤ 21467502984 := by
  have hall := List.all_eq_true.mp blichfeldt_table_checks.2.1
  have hmem := List.getElem_mem (l := BLICHFELDT_LOG2_Q32.val) (n := b) (by rw [blichfeldt_len]; omega)
  exact decide_eq_true_eq.mp (hall _ hmem)

private theorem blichfeldt_pos_of_ge2 (b : ℕ) (hb1 : 2 ≤ b) (hb2 : b < 257) :
    0 < (BLICHFELDT_LOG2_Q32.val[b]'(by rw [blichfeldt_len]; omega)).val := by
  have hall := List.all_eq_true.mp blichfeldt_table_checks.2.2.1
  have hlen : b - 2 < (BLICHFELDT_LOG2_Q32.val.drop 2).length := by
    rw [List.length_drop, blichfeldt_len]; omega
  have hmem := List.getElem_mem hlen
  have hgt := decide_eq_true_eq.mp (hall _ hmem)
  rw [List.getElem_drop] at hgt
  have heq : 2 + (b - 2) = b := by omega
  simpa [heq] using hgt

private theorem blichfeldt_monotone_nat (b1 b2 : ℕ) (h12 : b1 ≤ b2) (h2 : b2 < 257) :
    (BLICHFELDT_LOG2_Q32.val[b1]'(by rw [blichfeldt_len]; omega)).val ≤
    (BLICHFELDT_LOG2_Q32.val[b2]'(by rw [blichfeldt_len]; omega)).val :=
  listNonDecr_getElem BLICHFELDT_LOG2_Q32.val blichfeldt_table_checks.2.2.2 b1 b2
    (by rw [blichfeldt_len]; omega) (by rw [blichfeldt_len]; omega) h12

theorem s5_blichfeldt_log2_upper_q32_spec (b : Std.U64) :
    ∃ out, blichfeldt_log2_upper_q32 b = ok out ∧
      ((b.val = 0 ∨ b.val > 256) ↔ out = none) ∧
      (b.val = 1 → out = some 0#u64) ∧
      (1 ≤ b.val → b.val ≤ 256 → ∃ v, out = some v ∧
        v.val ≤ 21467502984 ∧ (2 ≤ b.val → 0 < v.val)) := by
  refine wp_to_exists ?_
  unfold blichfeldt_log2_upper_q32
  have hmb := val_MAX_BETA
  by_cases hb0 : b = 0#u64
  · rw [ite_eq_left hb0, WP.spec_ok]
    have : b.val = 0 := by rw [hb0]; rfl
    exact ⟨⟨fun _ => rfl, fun _ => Or.inl this⟩, fun h => by omega, fun h => by omega⟩
  · rw [ite_eq_right hb0]
    by_cases hbm : b > MAX_BETA
    · rw [ite_eq_left hbm, WP.spec_ok]
      have : b.val > 256 := by scalar_tac
      exact ⟨⟨fun _ => rfl, fun _ => Or.inr this⟩, fun h => by omega, fun _ h => by omega⟩
    · rw [ite_eq_right hbm]
      have hb1 : 1 ≤ b.val := by
        have : b.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq (by simpa using h)); omega
      have hble : b.val ≤ 256 := by scalar_tac
      simp only [lift, bind_ok]
      have hci : (UScalar.cast .Usize b).val = b.val := cast_u64_usize_val b (by omega)
      have hlt : (UScalar.cast .Usize b).val < BLICHFELDT_LOG2_Q32.length := by
        change (UScalar.cast .Usize b).val < BLICHFELDT_LOG2_Q32.val.length
        rw [hci, blichfeldt_len]; omega
      apply WP.spec_bind (Array.index_usize_spec BLICHFELDT_LOG2_Q32 (UScalar.cast .Usize b) hlt)
      intro v hv
      rw [WP.spec_ok]
      have hv_eq : v = BLICHFELDT_LOG2_Q32.val[b.val]'(by rw [blichfeldt_len]; omega) := by
        simpa [hci] using hv
      refine ⟨⟨fun h => by omega, fun h => by cases h⟩, ?_, ?_⟩
      · intro hb_eq1
        have hv0 : v.val = 0 := by
          rw [hv_eq]; simp only [hb_eq1]; exact blichfeldt_val_at_1
        exact congrArg some (UScalar.eq_of_val_eq hv0)
      · intro _ _
        refine ⟨v, rfl, ?_, ?_⟩
        · rw [hv_eq]; exact blichfeldt_le_bound b.val (by omega)
        · intro hb2; rw [hv_eq]; exact blichfeldt_pos_of_ge2 b.val hb2 (by omega)

theorem s5_blichfeldt_monotone (b1 b2 : Std.U64) (h1 : 1 ≤ b1.val) (h12 : b1.val ≤ b2.val) (h2 : b2.val ≤ 256) :
    ∃ v1 v2, blichfeldt_log2_upper_q32 b1 = ok (some v1) ∧
             blichfeldt_log2_upper_q32 b2 = ok (some v2) ∧
             v1.val ≤ v2.val := by
  have aux : ∀ b : Std.U64, (hlo : 1 ≤ b.val) → (hhi : b.val ≤ 256) →
      blichfeldt_log2_upper_q32 b = ok (some (BLICHFELDT_LOG2_Q32.val[b.val]'(by rw [blichfeldt_len]; omega))) := by
    intro b hlo hhi
    unfold blichfeldt_log2_upper_q32
    have hmb := val_MAX_BETA
    have hne0 : b ≠ 0#u64 := fun h => by have hv0 : b.val = 0 := (by rw [h]; rfl); omega
    have hnle : ¬(b > MAX_BETA) := by scalar_tac
    rw [ite_eq_right hne0, ite_eq_right hnle]
    simp only [lift, bind_ok]
    have hci : (UScalar.cast .Usize b).val = b.val := cast_u64_usize_val b (by omega)
    have hlt : (UScalar.cast .Usize b).val < BLICHFELDT_LOG2_Q32.length := by
      change (UScalar.cast .Usize b).val < BLICHFELDT_LOG2_Q32.val.length
      rw [hci, blichfeldt_len]; omega
    obtain ⟨v, hv_ok, hv_eq⟩ := wp_to_exists (Array.index_usize_spec BLICHFELDT_LOG2_Q32 (UScalar.cast .Usize b) hlt)
    rw [hv_ok, bind_ok]
    have : v = BLICHFELDT_LOG2_Q32.val[b.val]'(by rw [blichfeldt_len]; omega) := by
      simpa [hci] using hv_eq
    rw [this]
  refine ⟨_, _, aux b1 h1 (by omega), aux b2 (by omega) h2, ?_⟩
  exact blichfeldt_monotone_nat b1.val b2.val h12 (by omega)

-- ============================================================================
-- 4. `lll_log2_gamma_q32`
-- ============================================================================

theorem s5_lll_log2_gamma_q32_spec (k delta_num delta_den : Std.U64) :
    ∃ out, lll_log2_gamma_q32 k delta_num delta_den = ok out ∧
      ((k.val = 0 ∨ k.val > 65536 ∨ delta_den.val = 0 ∨ delta_num.val ≥ delta_den.val ∨
        delta_num.val > 4000000000 ∨ delta_den.val > 4000000000 ∨
        4 * delta_num.val ≤ delta_den.val) ↔ out = none) := by
  refine wp_to_exists ?_
  unfold lll_log2_gamma_q32
  have hmk := val_MAX_RANK_K
  by_cases hk0 : k = 0#u64
  · rw [ite_eq_left hk0, WP.spec_ok]; have : k.val = 0 := by rw [hk0]; rfl
    exact ⟨fun _ => rfl, fun _ => Or.inl this⟩
  · rw [ite_eq_right hk0]
    by_cases hkm : k > MAX_RANK_K
    · rw [ite_eq_left hkm, WP.spec_ok]; have : k.val > 65536 := by scalar_tac
      exact ⟨fun _ => rfl, fun _ => Or.inr (Or.inl this)⟩
    · rw [ite_eq_right hkm]
      by_cases hdd0 : delta_den = 0#u64
      · rw [ite_eq_left hdd0, WP.spec_ok]; have : delta_den.val = 0 := by rw [hdd0]; rfl
        exact ⟨fun _ => rfl, fun _ => Or.inr (Or.inr (Or.inl this))⟩
      · rw [ite_eq_right hdd0]
        by_cases hge : delta_num >= delta_den
        · rw [ite_eq_left hge, WP.spec_ok]; have : delta_num.val ≥ delta_den.val := by scalar_tac
          exact ⟨fun _ => rfl, fun _ => Or.inr (Or.inr (Or.inr (Or.inl this)))⟩
        · rw [ite_eq_right hge]
          by_cases hdn_big : delta_num > 4000000000#u64
          · rw [ite_eq_left hdn_big, WP.spec_ok]; have : delta_num.val > 4000000000 := by scalar_tac
            exact ⟨fun _ => rfl, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this))))⟩
          · rw [ite_eq_right hdn_big]
            by_cases hdd_big : delta_den > 4000000000#u64
            · rw [ite_eq_left hdd_big, WP.spec_ok]; have : delta_den.val > 4000000000 := by scalar_tac
              exact ⟨fun _ => rfl, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this)))))⟩
            · rw [ite_eq_right hdd_big]
              have hk1 : 1 ≤ k.val := by
                have : k.val ≠ 0 := fun h => hk0 (UScalar.eq_of_val_eq (by simpa using h)); omega
              have hkle : k.val ≤ 65536 := by scalar_tac
              have hdd1 : 1 ≤ delta_den.val := by
                have : delta_den.val ≠ 0 := fun h => hdd0 (UScalar.eq_of_val_eq (by simpa using h)); omega
              have hdn_le : delta_num.val ≤ 4000000000 := by scalar_tac
              have hdd_le : delta_den.val ≤ 4000000000 := by scalar_tac
              have hdn_lt : delta_num.val < delta_den.val := by scalar_tac
              have h4v : (4#u64 : Std.U64).val = 4 := rfl
              have h4n_b : (4#u64 : Std.U64).val * delta_num.val ≤ U64.max := by
                rw [u64_max_val, h4v]; omega
              apply WP.spec_bind (U64.mul_spec h4n_b); intro four_num h4n
              have h4nv : four_num.val = 4 * delta_num.val := by rw [h4n, h4v]
              by_cases h4le : four_num <= delta_den
              · rw [ite_eq_left h4le, WP.spec_ok]; have : 4 * delta_num.val ≤ delta_den.val := by scalar_tac
                exact ⟨fun _ => rfl, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this)))))⟩
              · rw [ite_eq_right h4le]
                have h4gt : delta_den.val < 4 * delta_num.val := by scalar_tac
                have h4d_b : (4#u64 : Std.U64).val * delta_den.val ≤ U64.max := by
                  rw [u64_max_val, h4v]; omega
                apply WP.spec_bind (U64.mul_spec h4d_b); intro ratio_num hrn
                have hrnv : ratio_num.val = 4 * delta_den.val := by rw [hrn, h4v]
                have hsub_b : delta_den.val ≤ four_num.val := by omega
                apply WP.spec_bind (U64.sub_spec hsub_b); intro ratio_den hrd
                obtain ⟨o, hok_k, _, _, hge_k⟩ := s5_log2_upper_q32_spec k
                obtain ⟨v, rfl, hv_le⟩ := hge_k hk1
                rw [hok_k, bind_ok]; dsimp only
                have hrd_pos : 1 ≤ ratio_den.val := by omega
                have hrn_ge : ratio_den.val ≤ ratio_num.val := by omega
                obtain ⟨o1, hok_r, _, _, hge_r⟩ := s5_log2_ratio_upper_q32_spec ratio_num ratio_den
                obtain ⟨v1, rfl, hv1_le⟩ := hge_r ⟨hrd_pos, hrn_ge⟩
                rw [hok_r, bind_ok]; dsimp only
                simp only [lift, bind_ok]
                have hcv : (UScalar.cast .U128 v).val = v.val := by scalar_tac
                have hcv1 : (UScalar.cast .U128 v1).val = v1.val := by scalar_tac
                have h1u128 : (1#u128 : Std.U128).val = 1 := rfl
                have h2u128 : (2#u128 : Std.U128).val = 2 := rfl
                have h1u64 : (1#u64 : Std.U64).val = 1 := rfl
                have hi1_b : (UScalar.cast .U128 v).val + (1#u128 : Std.U128).val ≤ U128.max := by
                  rw [u128_max_val, hcv, h1u128]; omega
                apply WP.spec_bind (U128.add_spec hi1_b); intro i1 hi1
                have h2nz : (2#u128 : Std.U128).val ≠ 0 := by decide
                apply WP.spec_bind (U128.div_spec i1 h2nz); intro half_lg_k hhlk
                have hhlk_le : half_lg_k.val ≤ 128 * 4294967296 := by
                  rw [hhlk, hi1, hcv, h1u128, h2u128]; omega
                have hkm1_b : (1#u64 : Std.U64).val ≤ k.val := by rw [h1u64]; omega
                apply WP.spec_bind (U64.sub_spec hkm1_b); intro i2 hi2
                have hi2_le : i2.val ≤ 65536 := by have := hi2.1; rw [h1u64] at this; omega
                have hci2 : (UScalar.cast .U128 i2).val = i2.val := by scalar_tac
                have hprod_le : i2.val * v1.val ≤ 65536 * (128 * 4294967296) := Nat.mul_le_mul hi2_le hv1_le
                have hi5_b : (UScalar.cast .U128 i2).val * (UScalar.cast .U128 v1).val ≤ U128.max := by
                  rw [u128_max_val, hci2, hcv1]; omega
                apply WP.spec_bind (U128.mul_spec hi5_b); intro i5 hi5
                have hi5_le : i5.val ≤ 65536 * (128 * 4294967296) := by rw [hi5, hci2, hcv1]; exact hprod_le
                have hi6_b : i5.val + (1#u128 : Std.U128).val ≤ U128.max := by
                  rw [u128_max_val, h1u128]; omega
                apply WP.spec_bind (U128.add_spec hi6_b); intro i6 hi6
                apply WP.spec_bind (U128.div_spec i6 h2nz); intro exp_term het
                have het_le : exp_term.val ≤ 65536 * (128 * 4294967296) := by
                  rw [het, hi6, h1u128, h2u128]; omega
                have htot_b : half_lg_k.val + exp_term.val ≤ U128.max := by
                  rw [u128_max_val]; omega
                apply WP.spec_bind (U128.add_spec htot_b); intro total htot
                have htot_le : total.val ≤ 18446744073709551615 := by omega
                have hnot_gt : ¬(total > 18446744073709551615#u128) := by scalar_tac
                rw [ite_eq_right hnot_gt, WP.spec_ok]
                exact ⟨fun h => by omega, fun h => by cases h⟩

-- ============================================================================
-- 5. `primal_slide_log2_gamma_q32` (Totality, Exact-SVP, Kappa Monotonicity, Positivity)
-- ============================================================================

def primalSlideValidDomain (k beta eps_num eps_den : ℕ) (kappa : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ 65536 ∧ 2 ≤ beta ∧ beta ≤ 256 ∧
  1 ≤ eps_den ∧ eps_num ≤ eps_den ∧ eps_den ≤ 4000000000 ∧
  (kappa = 1 ∨ kappa = 2)

private theorem primal_slide_branch_spec
    (k beta eps_num eps_den b k_pad pref ban_u ed_en lg_gb lg_1peps : Std.U64) (kappa : Std.U8)
    (hkle : k.val ≤ 65536) (hb2 : 2 ≤ beta.val) (hble : beta.val ≤ 256)
    (hb_eq : b.val = min k.val beta.val)
    (hkp_ge : k.val ≤ k_pad.val) (hkp_lt : k_pad.val < k.val + b.val)
    (hpref_le : pref.val ≤ 64 * 4294967296)
    (hban_le : ban_u.val ≤ 128 * 4294967296)
    (hgb_le : lg_gb.val ≤ 21467502984)
    (hlr_le : lg_1peps.val ≤ 128 * 4294967296)
    (hkap : kappa.val ≤ 2)
    (hgb_ok : blichfeldt_log2_upper_q32 b = ok (some lg_gb))
    (hed_en_ok : eps_den + eps_num = ok ed_en)
    (hlr_ok : log2_ratio_upper_q32 ed_en eps_den = ok (some lg_1peps)) :
    (if b = k then do
       let i2 ← lift (UScalar.cast .U128 pref)
       let i3 ← lift (UScalar.cast .U128 ban_u)
       let tot ← i2 + i3
       if tot > 18446744073709551615#u128 then ok none
       else let i4 ← lift (UScalar.cast .U64 tot); ok (some i4)
     else do
       let o3 ← blichfeldt_log2_upper_q32 b
       match o3 with
       | none => ok none
       | some v2 =>
         let i2 ← eps_den + eps_num
         let o4 ← log2_ratio_upper_q32 i2 eps_den
         match o4 with
         | none => ok none
         | some v3 =>
           let i3 ← lift (UScalar.cast .U128 v2)
           let i4 ← lift (UScalar.cast .U128 v3)
           let base_term ← i3 + i4
           let i5 ← k_pad - b
           let diff ← lift (UScalar.cast .U128 i5)
           let i6 ← b - 1#u64
           let denom ← lift (UScalar.cast .U128 i6)
           let k_mult ← lift (UScalar.cast .U128 kappa)
           let kd ← k_mult * diff
           let num ← kd * base_term
           let i7 ← num + denom
           let i8 ← i7 - 1#u128
           let slide_part ← i8 / denom
           let i9 ← lift (UScalar.cast .U128 pref)
           let i10 ← lift (UScalar.cast .U128 ban_u)
           let i11 ← i9 + i10
           let total ← i11 + slide_part
           if total > 18446744073709551615#u128 then ok none
           else let i12 ← lift (UScalar.cast .U64 total); ok (some i12)) ⦃ out =>
      ∃ res, out = some res ∧
        res.val =
          if b.val = k.val then pref.val + ban_u.val
          else pref.val + ban_u.val + (kappa.val * (k_pad.val - b.val) * (lg_gb.val + lg_1peps.val) + (b.val - 1) - 1) / (b.val - 1) ⦄ := by
  by_cases hbk : b = k
  · rw [ite_eq_left hbk]; simp only [lift, bind_ok]
    have hcp : (UScalar.cast .U128 pref).val = pref.val := by scalar_tac
    have hcb : (UScalar.cast .U128 ban_u).val = ban_u.val := by scalar_tac
    have htb : (UScalar.cast .U128 pref).val + (UScalar.cast .U128 ban_u).val ≤ U128.max := by
      rw [u128_max_val, hcp, hcb]; omega
    apply WP.spec_bind (U128.add_spec htb); intro tot htot
    have htot_le : tot.val ≤ 18446744073709551615 := by omega
    have hnot_gt : ¬(tot > 18446744073709551615#u128) := by
      intro h; have h1 : tot.val > (18446744073709551615#u128 : Std.U128).val := h
      have h2 : (18446744073709551615#u128 : Std.U128).val = 18446744073709551615 := rfl; omega
    rw [ite_eq_right hnot_gt, WP.spec_ok]
    have hbk_v : b.val = k.val := by rw [hbk]
    rw [ite_eq_left hbk_v]
    refine ⟨UScalar.cast .U64 tot, rfl, ?_⟩
    have hc64 : (UScalar.cast .U64 tot).val = tot.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
    rw [hc64, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ite_eq_right hbk, hgb_ok, bind_ok]; dsimp only
    rw [hed_en_ok, bind_ok, hlr_ok, bind_ok]; dsimp only
    simp only [lift, bind_ok]
    have hbk_ne : b.val ≠ k.val := fun h => hbk (UScalar.eq_of_val_eq h)
    have hb_ge2 : 2 ≤ b.val := by omega
    have hb_le256 : b.val ≤ 256 := by omega
    have h1u64 : (1#u64 : Std.U64).val = 1 := rfl
    have h1u128 : (1#u128 : Std.U128).val = 1 := rfl
    have hcgb : (UScalar.cast .U128 lg_gb).val = lg_gb.val := by scalar_tac
    have hclr : (UScalar.cast .U128 lg_1peps).val = lg_1peps.val := by scalar_tac
    have hbt_b : (UScalar.cast .U128 lg_gb).val + (UScalar.cast .U128 lg_1peps).val ≤ U128.max := by
      rw [u128_max_val, hcgb, hclr]; omega
    apply WP.spec_bind (U128.add_spec hbt_b); intro base_term hbt
    have hbt_v : base_term.val = lg_gb.val + lg_1peps.val := by rw [hbt, hcgb, hclr]
    have hdiff_s : b.val ≤ k_pad.val := by omega
    apply WP.spec_bind (U64.sub_spec hdiff_s); intro i5 hi5
    have hcdiff : (UScalar.cast .U128 i5).val = k_pad.val - b.val := by
      have hci5 : (UScalar.cast .U128 i5).val = i5.val := by scalar_tac
      rw [hci5, hi5.1]
    have hbm1_s : (1#u64 : Std.U64).val ≤ b.val := by rw [h1u64]; omega
    apply WP.spec_bind (U64.sub_spec hbm1_s); intro i6 hi6
    have hcden : (UScalar.cast .U128 i6).val = b.val - 1 := by
      have hci6 : (UScalar.cast .U128 i6).val = i6.val := by scalar_tac
      rw [hci6, hi6.1, h1u64]
    have hckap : (UScalar.cast .U128 kappa).val = kappa.val := by scalar_tac
    have hdiff_le : k_pad.val - b.val ≤ 65536 + 256 := by omega
    have hkd_le_nat : kappa.val * (k_pad.val - b.val) ≤ 2 * (65536 + 256) :=
      Nat.mul_le_mul hkap hdiff_le
    have hkd_b : (UScalar.cast .U128 kappa).val * (UScalar.cast .U128 i5).val ≤ U128.max := by
      rw [u128_max_val, hckap, hcdiff]; omega
    apply WP.spec_bind (U128.mul_spec hkd_b); intro kd hkd
    have hkd_v : kd.val = kappa.val * (k_pad.val - b.val) := by rw [hkd, hckap, hcdiff]
    have hkd_le : kd.val ≤ 2 * (65536 + 256) := by rw [hkd_v]; exact hkd_le_nat
    have hbt_le : base_term.val ≤ 21467502984 + 128 * 4294967296 := by rw [hbt_v]; omega
    have hnum_le_nat : kd.val * base_term.val ≤ (2 * (65536 + 256)) * (21467502984 + 128 * 4294967296) :=
      Nat.mul_le_mul hkd_le hbt_le
    have hnum_b : kd.val * base_term.val ≤ U128.max := by rw [u128_max_val]; omega
    apply WP.spec_bind (U128.mul_spec hnum_b); intro num hnum
    have hnum_v : num.val = kappa.val * (k_pad.val - b.val) * (lg_gb.val + lg_1peps.val) := by
      rw [hnum, hkd_v, hbt_v]
    have hnum_le : num.val ≤ 2 * (65536 + 256) * (21467502984 + 128 * 4294967296) := by
      rw [hnum]; exact hnum_le_nat
    have hi7_b : num.val + (UScalar.cast .U128 i6).val ≤ U128.max := by rw [u128_max_val, hcden]; omega
    apply WP.spec_bind (U128.add_spec hi7_b); intro i7 hi7
    have hi8_b : (1#u128 : Std.U128).val ≤ i7.val := by rw [hi7, hcden, h1u128]; omega
    apply WP.spec_bind (U128.sub_spec hi8_b); intro i8 hi8
    have hden_nz : (UScalar.cast .U128 i6).val ≠ 0 := by rw [hcden]; omega
    apply WP.spec_bind (U128.div_spec i8 hden_nz); intro slide_part hsp
    have hsp_v : slide_part.val = (kappa.val * (k_pad.val - b.val) * (lg_gb.val + lg_1peps.val) + (b.val - 1) - 1) / (b.val - 1) := by
      rw [hsp, hi8.1, hi7, hnum_v, hcden, h1u128]
    have hsp_le : slide_part.val ≤ num.val + 256 := by
      rw [hsp, hi8.1, hi7, h1u128]
      have hle1 : (num.val + (UScalar.cast .U128 i6).val - 1) / (UScalar.cast .U128 i6).val ≤ num.val + (UScalar.cast .U128 i6).val - 1 :=
        Nat.div_le_self _ _
      omega
    have hcp : (UScalar.cast .U128 pref).val = pref.val := by scalar_tac
    have hcb : (UScalar.cast .U128 ban_u).val = ban_u.val := by scalar_tac
    have hi11_b : (UScalar.cast .U128 pref).val + (UScalar.cast .U128 ban_u).val ≤ U128.max := by
      rw [u128_max_val, hcp, hcb]; omega
    apply WP.spec_bind (U128.add_spec hi11_b); intro i11 hi11
    have htot_b : i11.val + slide_part.val ≤ U128.max := by rw [u128_max_val]; omega
    apply WP.spec_bind (U128.add_spec htot_b); intro total htot
    have htot_le : total.val ≤ 18446744073709551615 := by omega
    have hnot_gt : ¬(total > 18446744073709551615#u128) := by
      intro h; have h1 : total.val > (18446744073709551615#u128 : Std.U128).val := h
      have h2 : (18446744073709551615#u128 : Std.U128).val = 18446744073709551615 := rfl; omega
    rw [ite_eq_right hnot_gt, WP.spec_ok]
    rw [ite_eq_right hbk_ne]
    refine ⟨UScalar.cast .U64 total, rfl, ?_⟩
    have hc64 : (UScalar.cast .U64 total).val = total.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
    rw [hc64, Nat.mod_eq_of_lt (by omega), htot, hi11, hcp, hcb, hsp_v]

/-- Helper computing the exact mathematical value of `primal_slide_log2_gamma_q32` on valid inputs
    given the Aeneas-certified `log2_upper_q32` / `blichfeldt` / `log2_ratio` terms. -/
private theorem primal_slide_valid_eval
    (k beta eps_num eps_den : Std.U64) (kappa : Std.U8)
    (hdom : primalSlideValidDomain k.val beta.val eps_num.val eps_den.val kappa.val) :
    ∃ (kp3 ed_en lg_kp3 lg_k lg_gb lg_1peps b k_pad res : Std.U64),
      kp3.val = k.val + 3 ∧
      ed_en.val = eps_den.val + eps_num.val ∧
      pad_blocks_checked k beta = ok (some (b, k_pad)) ∧
      log2_upper_q32 kp3 = ok (some lg_kp3) ∧
      log2_upper_q32 k = ok (some lg_k) ∧
      blichfeldt_log2_upper_q32 b = ok (some lg_gb) ∧
      log2_ratio_upper_q32 ed_en eps_den = ok (some lg_1peps) ∧
      primal_slide_log2_gamma_q32 k beta eps_num eps_den kappa = ok (some res) ∧
      b.val = min k.val beta.val ∧
      k.val ≤ k_pad.val ∧
      (let half_kp3 := (lg_kp3.val + 1) / 2
       let pref := if half_kp3 ≥ 4294967296 then half_kp3 - 4294967296 else 0
       let ban_k := if kappa.val = 2 then lg_k.val else 0
       res.val =
         if b.val = k.val then pref + ban_k
         else pref + ban_k + (kappa.val * (k_pad.val - b.val) * (lg_gb.val + lg_1peps.val) + (b.val - 1) - 1) / (b.val - 1)) := by
  rcases hdom with ⟨hk1, hkle, hb2, hble, hed1, hene, hedle, hkap⟩
  have hmk := val_MAX_RANK_K
  have hmb := val_MAX_BETA
  have hq1 := val_Q32_ONE
  have hkps := val_KAPPA_PRIMAL_SLIDE
  have hkdp := val_KAPPA_DUAL_PRUNE
  obtain ⟨o_pad, hpad_ok, hpad_none, hpad_some⟩ := s5_pad_blocks_checked_spec k beta
  have ho_ne : o_pad ≠ none := fun h => by have := hpad_none.mpr h; omega
  rcases Option.ne_none_iff_exists'.mp ho_ne with ⟨⟨b, k_pad⟩, rfl⟩
  have ⟨hb_eq, hb_pos, hkp_ge, hkp_lt, _, _⟩ := hpad_some b k_pad rfl
  have hk3_b : k.val + (3#u64 : Std.U64).val ≤ U64.max := by rw [u64_max_val]; have : (3#u64).val = 3 := rfl; omega
  obtain ⟨kp3, hkp3_ok, hkp3_v⟩ := wp_to_exists (U64.add_spec hk3_b)
  have hkp3_val : kp3.val = k.val + 3 := by have h3v : (3#u64 : Std.U64).val = 3 := rfl; rw [hkp3_v, h3v]
  obtain ⟨o_kp3, hlg_kp3_ok, _, _, hlg_kp3_some⟩ := s5_log2_upper_q32_spec kp3
  obtain ⟨lg_kp3, rfl, hlg_kp3_le⟩ := hlg_kp3_some (by omega)
  obtain ⟨o_k, hlg_k_ok, _, _, hlg_k_some⟩ := s5_log2_upper_q32_spec k
  obtain ⟨lg_k, rfl, hlg_k_le⟩ := hlg_k_some hk1
  obtain ⟨o_gb, hgb_ok, _, _, hgb_some⟩ := s5_blichfeldt_log2_upper_q32_spec b
  have hb_le256 : b.val ≤ 256 := by rw [hb_eq]; exact le_trans (min_le_right _ _) hble
  obtain ⟨lg_gb, rfl, hgb_le, _⟩ := hgb_some hb_pos hb_le256
  have hed_b : eps_den.val + eps_num.val ≤ U64.max := by rw [u64_max_val]; omega
  obtain ⟨ed_en, hed_en_ok, hed_en_v⟩ := wp_to_exists (U64.add_spec hed_b)
  obtain ⟨o_r, hlr_ok, _, _, hlr_some⟩ := s5_log2_ratio_upper_q32_spec ed_en eps_den
  obtain ⟨lg_1peps, rfl, hlr_le⟩ := hlr_some ⟨hed1, by omega⟩
  have h1u64 : (1#u64 : Std.U64).val = 1 := rfl
  have h2u64 : (2#u64 : Std.U64).val = 2 := rfl
  have h1_b : lg_kp3.val + (1#u64 : Std.U64).val ≤ U64.max := by rw [u64_max_val, h1u64]; omega
  obtain ⟨i1, hi1_ok, hi1_v⟩ := wp_to_exists (U64.add_spec h1_b)
  obtain ⟨half_kp3, hhk_ok, hhk_v⟩ := wp_to_exists (U64.div_spec i1 (by decide : (2#u64 : Std.U64).val ≠ 0))
  have hhk_val : half_kp3.val = (lg_kp3.val + 1) / 2 := by rw [hhk_v, hi1_v, h1u64, h2u64]
  have hpref_spec :
      (if half_kp3 >= Q32_ONE then half_kp3 - Q32_ONE else ok 0#u64) ⦃ pref =>
        pref.val = (if (lg_kp3.val + 1) / 2 ≥ 4294967296 then (lg_kp3.val + 1) / 2 - 4294967296 else 0) ∧
        pref.val ≤ 64 * 4294967296 ⦄ := by
    by_cases hge : half_kp3 >= Q32_ONE
    · rw [ite_eq_left hge]
      have hge_n : 4294967296 ≤ half_kp3.val := by scalar_tac
      have hsub : Q32_ONE.val ≤ half_kp3.val := by omega
      refine WP.spec_mono (U64.sub_spec hsub) (fun p hp => ?_)
      rw [hhk_val] at hge_n; rw [ite_eq_left hge_n]; omega
    · rw [ite_eq_right hge, WP.spec_ok]
      have hlt_n : ¬((lg_kp3.val + 1) / 2 ≥ 4294967296) := by scalar_tac
      rw [ite_eq_right hlt_n]; exact ⟨rfl, by decide⟩
  obtain ⟨pref, hpref_ok, hpref_val, hpref_le⟩ := wp_to_exists hpref_spec
  have hguards :
      k ≠ 0#u64 ∧ ¬(k > MAX_RANK_K) ∧ ¬(beta < 2#u64) ∧ ¬(beta > MAX_BETA) ∧
      eps_den ≠ 0#u64 ∧ ¬(eps_num > eps_den) ∧ ¬(eps_den > 4000000000#u64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have hv0 : k.val = 0 := (by rw [h]; rfl); omega
    · scalar_tac
    · scalar_tac
    · scalar_tac
    · intro h; have hv0 : eps_den.val = 0 := (by rw [h]; rfl); omega
    · scalar_tac
    · scalar_tac
  rcases hkap with hkap1 | hkap2
  · have hk_eq : kappa = KAPPA_PRIMAL_SLIDE := UScalar.eq_of_val_eq (by omega)
    have hnot_ne1 : ¬((kappa != KAPPA_PRIMAL_SLIDE) = true) := by simp [hk_eq]
    have hnot_eq2 : kappa ≠ KAPPA_DUAL_PRUNE := fun h => by have hv2 : kappa.val = 2 := (by rw [h]; exact hkdp); omega
    obtain ⟨out, hout_ok, res, rfl, hres_v⟩ := wp_to_exists
      (primal_slide_branch_spec k beta eps_num eps_den b k_pad pref 0#u64 ed_en lg_gb lg_1peps kappa
        hkle hb2 hble hb_eq hkp_ge hkp_lt hpref_le (by decide) hgb_le hlr_le (by omega) hgb_ok hed_en_ok hlr_ok)
    have hps_eq : primal_slide_log2_gamma_q32 k beta eps_num eps_den kappa = ok (some res) := by
      unfold primal_slide_log2_gamma_q32
      rw [ite_eq_right hguards.1, ite_eq_right hguards.2.1, ite_eq_right hguards.2.2.1,
          ite_eq_right hguards.2.2.2.1, ite_eq_right hguards.2.2.2.2.1,
          ite_eq_right hguards.2.2.2.2.2.1, ite_eq_right hnot_ne1,
          ite_eq_right hguards.2.2.2.2.2.2, hpad_ok, bind_ok]
      dsimp only [Aeneas.Std.uncurry]
      rw [hkp3_ok, bind_ok, hlg_kp3_ok, bind_ok]
      dsimp only
      rw [hi1_ok, bind_ok, hhk_ok, bind_ok, hpref_ok, bind_ok, ite_eq_right hnot_eq2]
      exact hout_ok
    refine ⟨kp3, ed_en, lg_kp3, lg_k, lg_gb, lg_1peps, b, k_pad, res,
            hkp3_val, hed_en_v, hpad_ok, hlg_kp3_ok, hlg_k_ok, hgb_ok, hlr_ok, hps_eq,
            hb_eq, hkp_ge, ?_⟩
    dsimp only
    rw [ite_eq_right (by omega : kappa.val ≠ 2), ← hpref_val]
    have h0 : (0#u64).val = 0 := rfl
    rw [h0] at hres_v; exact hres_v
  · have hk_eq : kappa = KAPPA_DUAL_PRUNE := UScalar.eq_of_val_eq (by omega)
    have hne1 : (kappa != KAPPA_PRIMAL_SLIDE) = true := by
      simp only [bne_iff_ne]; intro h; have hv1 : kappa.val = 1 := (by rw [h]; exact hkps); omega
    have hnot_ne2 : ¬((kappa != KAPPA_DUAL_PRUNE) = true) := by simp [hk_eq]
    obtain ⟨out, hout_ok, res, rfl, hres_v⟩ := wp_to_exists
      (primal_slide_branch_spec k beta eps_num eps_den b k_pad pref lg_k ed_en lg_gb lg_1peps kappa
        hkle hb2 hble hb_eq hkp_ge hkp_lt hpref_le hlg_k_le hgb_le hlr_le (by omega) hgb_ok hed_en_ok hlr_ok)
    have hps_eq : primal_slide_log2_gamma_q32 k beta eps_num eps_den kappa = ok (some res) := by
      unfold primal_slide_log2_gamma_q32
      rw [ite_eq_right hguards.1, ite_eq_right hguards.2.1, ite_eq_right hguards.2.2.1,
          ite_eq_right hguards.2.2.2.1, ite_eq_right hguards.2.2.2.2.1,
          ite_eq_right hguards.2.2.2.2.2.1, ite_eq_left hne1, ite_eq_right hnot_ne2,
          ite_eq_right hguards.2.2.2.2.2.2, hpad_ok, bind_ok]
      dsimp only [Aeneas.Std.uncurry]
      rw [hkp3_ok, bind_ok, hlg_kp3_ok, bind_ok]
      dsimp only
      rw [hi1_ok, bind_ok, hhk_ok, bind_ok, hpref_ok, bind_ok, ite_eq_left hk_eq, hlg_k_ok, bind_ok]
      dsimp only
      exact hout_ok
    refine ⟨kp3, ed_en, lg_kp3, lg_k, lg_gb, lg_1peps, b, k_pad, res,
            hkp3_val, hed_en_v, hpad_ok, hlg_kp3_ok, hlg_k_ok, hgb_ok, hlr_ok, hps_eq,
            hb_eq, hkp_ge, ?_⟩
    dsimp only
    rw [ite_eq_left hkap2, ← hpref_val]
    exact hres_v

theorem s5_primal_slide_log2_gamma_q32_spec
    (k beta eps_num eps_den : Std.U64) (kappa : Std.U8) :
    ∃ out, primal_slide_log2_gamma_q32 k beta eps_num eps_den kappa = ok out ∧
      (primalSlideValidDomain k.val beta.val eps_num.val eps_den.val kappa.val ↔ out.isSome = true) := by
  by_cases hdom : primalSlideValidDomain k.val beta.val eps_num.val eps_den.val kappa.val
  · obtain ⟨_, _, _, _, _, _, _, _, res, _, _, _, _, _, _, _, hok, _, _, _⟩ :=
      primal_slide_valid_eval k beta eps_num eps_den kappa hdom
    exact ⟨some res, hok, ⟨fun _ => rfl, fun _ => hdom⟩⟩
  · refine ⟨none, ?_, ⟨fun h => False.elim (hdom h), fun h => by cases h⟩⟩
    unfold primal_slide_log2_gamma_q32
    have hmk := val_MAX_RANK_K
    have hmb := val_MAX_BETA
    have hkps := val_KAPPA_PRIMAL_SLIDE
    have hkdp := val_KAPPA_DUAL_PRUNE
    by_cases h1 : k = 0#u64
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : k > MAX_RANK_K
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        by_cases h3 : beta < 2#u64
        · rw [ite_eq_left h3]
        · rw [ite_eq_right h3]
          by_cases h4 : beta > MAX_BETA
          · rw [ite_eq_left h4]
          · rw [ite_eq_right h4]
            by_cases h5 : eps_den = 0#u64
            · rw [ite_eq_left h5]
            · rw [ite_eq_right h5]
              by_cases h6 : eps_num > eps_den
              · rw [ite_eq_left h6]
              · rw [ite_eq_right h6]
                have hk1 : 1 ≤ k.val := by have : k.val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h)); omega
                have hkle : k.val ≤ 65536 := by scalar_tac
                have hb2 : 2 ≤ beta.val := by scalar_tac
                have hble : beta.val ≤ 256 := by scalar_tac
                have hed1 : 1 ≤ eps_den.val := by have : eps_den.val ≠ 0 := fun h => h5 (UScalar.eq_of_val_eq (by simpa using h)); omega
                have hene : eps_num.val ≤ eps_den.val := by scalar_tac
                by_cases h7 : (kappa != KAPPA_PRIMAL_SLIDE) = true
                · rw [ite_eq_left h7]
                  by_cases h8 : (kappa != KAPPA_DUAL_PRUNE) = true
                  · rw [ite_eq_left h8]
                  · rw [ite_eq_right h8]
                    have hk2 : kappa.val = 2 := by
                      have : kappa = KAPPA_DUAL_PRUNE := by
                        by_contra hne; apply h8; simp [bne_iff_ne, hne]
                      rw [this]; exact hkdp
                    have h9 : eps_den > 4000000000#u64 := by
                      by_contra hle
                      have hedle : eps_den.val ≤ 4000000000 := by scalar_tac
                      exact hdom ⟨hk1, hkle, hb2, hble, hed1, hene, hedle, Or.inr hk2⟩
                    rw [ite_eq_left h9]
                · rw [ite_eq_right h7]
                  have hk1_u : kappa.val = 1 := by
                    have : kappa = KAPPA_PRIMAL_SLIDE := by
                      by_contra hne; apply h7; simp [bne_iff_ne, hne]
                    rw [this]; exact hkps
                  have h9 : eps_den > 4000000000#u64 := by
                    by_contra hle
                    have hedle : eps_den.val ≤ 4000000000 := by scalar_tac
                    exact hdom ⟨hk1, hkle, hb2, hble, hed1, hene, hedle, Or.inl hk1_u⟩
                  rw [ite_eq_left h9]

/-- Exact-SVP Zero-Slope Theorem: whenever `exact_svp_regime_ok k beta = ok true` (`k ≤ beta`),
    `GreedyPrimalSlide` (`kappa = 1`) has ZERO slide-reduction slope and ZERO Banaszczyk penalty! -/
theorem s5_primal_slide_exact_svp_zero_slope
    (k beta eps_num eps_den : Std.U64)
    (hsvp : exact_svp_regime_ok k beta = ok true)
    (hb2 : 2 ≤ beta.val) (hed1 : 1 ≤ eps_den.val)
    (hene : eps_num.val ≤ eps_den.val) (hedle : eps_den.val ≤ 4000000000) :
    ∃ (kp3 lg_kp3 res : Std.U64),
      kp3.val = k.val + 3 ∧
      log2_upper_q32 kp3 = ok (some lg_kp3) ∧
      primal_slide_log2_gamma_q32 k beta eps_num eps_den KAPPA_PRIMAL_SLIDE = ok (some res) ∧
      res.val = (let h := (lg_kp3.val + 1) / 2; if h ≥ 4294967296 then h - 4294967296 else 0) := by
  obtain ⟨ok_b, hok, hiff⟩ := s5_exact_svp_regime_ok_iff k beta
  have ht : ok_b = true := Result.ok_injective (hok.symm.trans hsvp)
  have ⟨hk1, hk_le_b, hb_le⟩ := hiff.mp ht
  have hkps := val_KAPPA_PRIMAL_SLIDE
  have hdom : primalSlideValidDomain k.val beta.val eps_num.val eps_den.val KAPPA_PRIMAL_SLIDE.val :=
    ⟨hk1, by omega, hb2, hb_le, hed1, hene, hedle, Or.inl hkps⟩
  obtain ⟨kp3, _, lg_kp3, _, _, _, b, _, res, hkp3_v, _, _, hlg_kp3, _, _, _, hps, hb_eq, _, hres⟩ :=
    primal_slide_valid_eval k beta eps_num eps_den KAPPA_PRIMAL_SLIDE hdom
  have hbk : b.val = k.val := by rw [hb_eq]; omega
  dsimp only at hres
  rw [ite_eq_left hbk, ite_eq_right (by omega : KAPPA_PRIMAL_SLIDE.val ≠ 2), add_zero] at hres
  exact ⟨kp3, lg_kp3, res, hkp3_v, hlg_kp3, hps, hres⟩

/-- Strict Monotonicity in `kappa`: `GreedyPrimalSlide` (`kappa = 1`) NEVER exceeds
    `DualPruneBKZ` (`kappa = 2`), and is STRICTLY smaller whenever `k ≥ 2`! -/
theorem s5_primal_slide_kappa_mono
    (k beta eps_num eps_den : Std.U64)
    (hk1 : 1 ≤ k.val) (hkle : k.val ≤ 65536)
    (hb2 : 2 ≤ beta.val) (hble : beta.val ≤ 256)
    (hed1 : 1 ≤ eps_den.val) (hene : eps_num.val ≤ eps_den.val) (hedle : eps_den.val ≤ 4000000000) :
    ∃ g1 g2,
      primal_slide_log2_gamma_q32 k beta eps_num eps_den KAPPA_PRIMAL_SLIDE = ok (some g1) ∧
      primal_slide_log2_gamma_q32 k beta eps_num eps_den KAPPA_DUAL_PRUNE = ok (some g2) ∧
      g1.val ≤ g2.val ∧
      (2 ≤ k.val → g1.val < g2.val) := by
  have hkps := val_KAPPA_PRIMAL_SLIDE
  have hkdp := val_KAPPA_DUAL_PRUNE
  have hdom1 : primalSlideValidDomain k.val beta.val eps_num.val eps_den.val KAPPA_PRIMAL_SLIDE.val :=
    ⟨hk1, hkle, hb2, hble, hed1, hene, hedle, Or.inl hkps⟩
  have hdom2 : primalSlideValidDomain k.val beta.val eps_num.val eps_den.val KAPPA_DUAL_PRUNE.val :=
    ⟨hk1, hkle, hb2, hble, hed1, hene, hedle, Or.inr hkdp⟩
  obtain ⟨kp3_1, ed1, lg_kp3_1, lg_k_1, lg_gb_1, lg_r_1, b1, kp1, g1,
          hkp3_1, hed_1, hpad1, hlg_kp3_1, hlg_k_1, hgb1, hlr1, hps1, hb1_eq, _, hg1⟩ :=
    primal_slide_valid_eval k beta eps_num eps_den KAPPA_PRIMAL_SLIDE hdom1
  obtain ⟨kp3_2, ed2, lg_kp3_2, lg_k_2, lg_gb_2, lg_r_2, b2, kp2, g2,
          hkp3_2, hed_2, hpad2, hlg_kp3_2, hlg_k_2, hgb2, hlr2, hps2, _, _, hg2⟩ :=
    primal_slide_valid_eval k beta eps_num eps_den KAPPA_DUAL_PRUNE hdom2
  have hpair_eq := Prod.mk.inj (Option.some.inj (Result.ok_injective (hpad1.symm.trans hpad2)))
  have hb_eq : b1 = b2 := hpair_eq.1
  have hkp_eq : kp1 = kp2 := hpair_eq.2
  have hkp3_eq : kp3_1 = kp3_2 := UScalar.eq_of_val_eq (by omega)
  have hed_eq : ed1 = ed2 := UScalar.eq_of_val_eq (by omega)
  subst hb_eq; subst hkp_eq; subst hkp3_eq; subst hed_eq
  have hlg_kp3_eq : lg_kp3_1 = lg_kp3_2 := Option.some.inj (Result.ok_injective (hlg_kp3_1.symm.trans hlg_kp3_2))
  have hlg_k_eq : lg_k_1 = lg_k_2 := Option.some.inj (Result.ok_injective (hlg_k_1.symm.trans hlg_k_2))
  have hgb_eq : lg_gb_1 = lg_gb_2 := Option.some.inj (Result.ok_injective (hgb1.symm.trans hgb2))
  have hlr_eq : lg_r_1 = lg_r_2 := Option.some.inj (Result.ok_injective (hlr1.symm.trans hlr2))
  subst hlg_kp3_eq; subst hlg_k_eq; subst hgb_eq; subst hlr_eq
  dsimp only at hg1 hg2
  rw [hkps] at hg1
  rw [hkdp] at hg2
  rw [ite_eq_right (by decide : ¬(1 = 2))] at hg1
  rw [ite_eq_left rfl] at hg2
  refine ⟨g1, g2, hps1, hps2, ?_, ?_⟩
  · by_cases hbk : b1.val = k.val
    · rw [ite_eq_left hbk] at hg1 hg2; omega
    · rw [ite_eq_right hbk] at hg1 hg2
      have hmul_le : 1 * (kp1.val - b1.val) * (lg_gb_1.val + lg_r_1.val) ≤ 2 * (kp1.val - b1.val) * (lg_gb_1.val + lg_r_1.val) := by
        have h12 : 1 * (kp1.val - b1.val) ≤ 2 * (kp1.val - b1.val) := by omega
        exact Nat.mul_le_mul_right _ h12
      have hdiv_le :
          (1 * (kp1.val - b1.val) * (lg_gb_1.val + lg_r_1.val) + (b1.val - 1) - 1) / (b1.val - 1) ≤
          (2 * (kp1.val - b1.val) * (lg_gb_1.val + lg_r_1.val) + (b1.val - 1) - 1) / (b1.val - 1) :=
        Nat.div_le_div_right (by omega)
      omega
  · intro hk2
    obtain ⟨vpos, hvpos_ok, hvpos_ge1, _⟩ := s5_log2_upper_q32_pos_of_ge2 k hk2
    have hv_eq : lg_k_1 = vpos := Option.some.inj (Result.ok_injective (hlg_k_1.symm.trans hvpos_ok))
    rw [hv_eq] at hg2
    by_cases hbk : b1.val = k.val
    · rw [ite_eq_left hbk] at hg1 hg2; omega
    · rw [ite_eq_right hbk] at hg1 hg2
      have hmul_le : 1 * (kp1.val - b1.val) * (lg_gb_1.val + lg_r_1.val) ≤ 2 * (kp1.val - b1.val) * (lg_gb_1.val + lg_r_1.val) := by
        have h12 : 1 * (kp1.val - b1.val) ≤ 2 * (kp1.val - b1.val) := by omega
        exact Nat.mul_le_mul_right _ h12
      have hdiv_le :
          (1 * (kp1.val - b1.val) * (lg_gb_1.val + lg_r_1.val) + (b1.val - 1) - 1) / (b1.val - 1) ≤
          (2 * (kp1.val - b1.val) * (lg_gb_1.val + lg_r_1.val) + (b1.val - 1) - 1) / (b1.val - 1) :=
        Nat.div_le_div_right (by omega)
      omega

/-- Strict Positivity of `primal_slide_log2_gamma_q32` in the Slide Regime (`k > beta`). -/
theorem s5_primal_slide_slide_regime_pos
    (k beta eps_num eps_den : Std.U64) (kappa : Std.U8)
    (hdom : primalSlideValidDomain k.val beta.val eps_num.val eps_den.val kappa.val)
    (hgt : beta.val < k.val) :
    ∃ g, primal_slide_log2_gamma_q32 k beta eps_num eps_den kappa = ok (some g) ∧ 0 < g.val := by
  obtain ⟨_, _, _, _, lg_gb, lg_1peps, b, k_pad, res, _, _, _, _, _, hgb_ok, _, hps, hb_eq, hkp_ge, hres⟩ :=
    primal_slide_valid_eval k beta eps_num eps_den kappa hdom
  have hbk : b.val ≠ k.val := by rw [hb_eq]; omega
  have hb_ge2 : 2 ≤ b.val := by rw [hb_eq]; rcases hdom with ⟨_, _, hb2, _⟩; omega
  have hb_le256 : b.val ≤ 256 := by rw [hb_eq]; rcases hdom with ⟨_, _, _, hble, _⟩; omega
  obtain ⟨o_gb, hgb_ok2, _, _, hgb_some⟩ := s5_blichfeldt_log2_upper_q32_spec b
  obtain ⟨vgb, rfl, _, hvgb_pos⟩ := hgb_some (by omega) hb_le256
  have heq_gb : lg_gb = vgb := Option.some.inj (Result.ok_injective (hgb_ok.symm.trans hgb_ok2))
  have hgb_pos : 0 < lg_gb.val := by rw [heq_gb]; exact hvgb_pos hb_ge2
  have hkap_pos : 1 ≤ kappa.val := by rcases hdom with ⟨_, _, _, _, _, _, _, h1 | h2⟩ <;> omega
  have hdiff_pos : 1 ≤ k_pad.val - b.val := by
    have hb_eq_beta : b.val = beta.val := by rw [hb_eq]; exact min_eq_right (Nat.le_of_lt hgt)
    omega
  have hnum_pos : 1 ≤ kappa.val * (k_pad.val - b.val) * (lg_gb.val + lg_1peps.val) :=
    Nat.mul_pos (Nat.mul_pos hkap_pos hdiff_pos) (by omega)
  have hdiv_pos : 1 ≤ (kappa.val * (k_pad.val - b.val) * (lg_gb.val + lg_1peps.val) + (b.val - 1) - 1) / (b.val - 1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr; omega
  dsimp only at hres
  rw [ite_eq_right hbk] at hres
  exact ⟨res, hps, by omega⟩

-- ============================================================================
-- 6. `regev_recovery_l_min_q32` & `regev_recovery_l_min_t1_q32`
-- ============================================================================

def regevLMinValidDomain (n d m_samples : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ 10000000 ∧ 1 ≤ d ∧ d ≤ 65536 ∧ d < m_samples ∧ m_samples ≤ 65536

theorem s5_regev_recovery_l_min_q32_spec
    (n d m_samples log2_gamma_q32 log2_t_q32 : Std.U64) :
    ∃ out, regev_recovery_l_min_q32 n d m_samples log2_gamma_q32 log2_t_q32 = ok out ∧
      (regevLMinValidDomain n.val d.val m_samples.val ↔ out.isSome = true) ∧
      (∀ l_min, out = some l_min → 1 ≤ l_min.val) := by
  refine wp_to_exists ?_
  unfold regev_recovery_l_min_q32
  have hmn := val_MAX_N_BITS
  have hmk := val_MAX_RANK_K
  have hq1 := val_Q32_ONE
  have h6s := val_Q32_LOG2_6SQRT2_HI
  by_cases h1 : n = 0#u64
  · rw [ite_eq_left h1, WP.spec_ok]; have : n.val = 0 := by rw [h1]; rfl
    exact ⟨⟨fun h => by unfold regevLMinValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
  · rw [ite_eq_right h1]
    by_cases h2 : n > MAX_N_BITS
    · rw [ite_eq_left h2, WP.spec_ok]; have : n.val > 10000000 := by scalar_tac
      exact ⟨⟨fun h => by unfold regevLMinValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
    · rw [ite_eq_right h2]
      by_cases h3 : d = 0#u64
      · rw [ite_eq_left h3, WP.spec_ok]; have : d.val = 0 := by rw [h3]; rfl
        exact ⟨⟨fun h => by unfold regevLMinValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
      · rw [ite_eq_right h3]
        by_cases h4 : d > MAX_RANK_K
        · rw [ite_eq_left h4, WP.spec_ok]; have : d.val > 65536 := by scalar_tac
          exact ⟨⟨fun h => by unfold regevLMinValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
        · rw [ite_eq_right h4]
          by_cases h5 : m_samples <= d
          · rw [ite_eq_left h5, WP.spec_ok]; have : m_samples.val ≤ d.val := by scalar_tac
            exact ⟨⟨fun h => by unfold regevLMinValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
          · rw [ite_eq_right h5]
            by_cases h6 : m_samples > MAX_RANK_K
            · rw [ite_eq_left h6, WP.spec_ok]; have : m_samples.val > 65536 := by scalar_tac
              exact ⟨⟨fun h => by unfold regevLMinValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
            · rw [ite_eq_right h6]
              have hn1 : 1 ≤ n.val := by have : n.val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h)); omega
              have hnle : n.val ≤ 10000000 := by scalar_tac
              have hd1 : 1 ≤ d.val := by have : d.val ≠ 0 := fun h => h3 (UScalar.eq_of_val_eq (by simpa using h)); omega
              have hdle : d.val ≤ 65536 := by scalar_tac
              have hmgt : d.val < m_samples.val := by scalar_tac
              have hmle : m_samples.val ≤ 65536 := by scalar_tac
              obtain ⟨_, hd_ok, _, _, hd_some⟩ := s5_log2_upper_q32_spec d
              obtain ⟨v, rfl, hv_le⟩ := hd_some hd1
              rw [hd_ok, bind_ok]; dsimp only
              have hm1_b : m_samples.val + (1#u64 : Std.U64).val ≤ U64.max := by
                rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
              apply WP.spec_bind (U64.add_spec hm1_b); intro i hi
              obtain ⟨_, hm_ok, _, _, hm_some⟩ := s5_log2_upper_q32_spec i
              obtain ⟨v1, rfl, hv1_le⟩ := hm_some (by omega)
              rw [hm_ok, bind_ok]; dsimp only; simp only [lift, bind_ok]
              have hcv1 : (UScalar.cast .U128 v1).val = v1.val := by scalar_tac
              have hi2_b : (UScalar.cast .U128 v1).val + (1#u128 : Std.U128).val ≤ U128.max := by
                rw [u128_max_val, hcv1]; have : (1#u128).val = 1 := rfl; omega
              apply WP.spec_bind (U128.add_spec hi2_b); intro i2 hi2
              apply WP.spec_bind (U128.div_spec i2 (by decide : (2#u128 : Std.U128).val ≠ 0)); intro half_lg_mp1 hhlm
              have hn2_b : n.val + (2#u64 : Std.U64).val ≤ U64.max := by
                rw [u64_max_val]; have : (2#u64).val = 2 := rfl; omega
              apply WP.spec_bind (U64.add_spec hn2_b); intro i3 hi3
              have hcnp2 : (UScalar.cast .U128 i3).val = n.val + 2 := by
                have : (UScalar.cast .U128 i3).val = i3.val := by scalar_tac
                have : (2#u64).val = 2 := rfl; omega
              have hcq1 : (UScalar.cast .U128 Q32_ONE).val = 4294967296 := by unfold Q32_ONE; decide
              have hi5_b : (UScalar.cast .U128 i3).val * (UScalar.cast .U128 Q32_ONE).val ≤ U128.max := by
                rw [u128_max_val, hcnp2, hcq1]; omega
              apply WP.spec_bind (U128.mul_spec hi5_b); intro i5 hi5
              have hi5_le : i5.val ≤ 10000002 * 4294967296 := by rw [hi5, hcnp2, hcq1]; omega
              have hcm : (UScalar.cast .U128 m_samples).val = m_samples.val := by scalar_tac
              have h1u128 : (1#u128 : Std.U128).val = 1 := rfl
              have h2u128 : (2#u128 : Std.U128).val = 2 := rfl
              have hi7_b : (1#u128 : Std.U128).val ≤ (UScalar.cast .U128 m_samples).val := by rw [h1u128, hcm]; omega
              apply WP.spec_bind (U128.sub_spec hi7_b); intro i7 hi7
              have hi7_le : i7.val ≤ 65536 := by have := hi7.1; rw [hcm, h1u128] at this; omega
              have hi8_b : i5.val + i7.val ≤ U128.max := by rw [u128_max_val]; omega
              apply WP.spec_bind (U128.add_spec hi8_b); intro i8 hi8
              apply WP.spec_bind (U128.div_spec i8 (by omega : (UScalar.cast .U128 m_samples).val ≠ 0)); intro n_term hnt
              have hnt_le : n_term.val ≤ (10000002 * 4294967296 + 65536) := by
                rw [hnt]; exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
              have hc6s : (UScalar.cast .U128 Q32_LOG2_6SQRT2_HI).val = 13249813050 := by unfold Q32_LOG2_6SQRT2_HI; decide
              have hcv : (UScalar.cast .U128 v).val = v.val := by scalar_tac
              have hcg : (UScalar.cast .U128 log2_gamma_q32).val = log2_gamma_q32.val := by scalar_tac
              have hct : (UScalar.cast .U128 log2_t_q32).val = log2_t_q32.val := by scalar_tac
              have hg_b : log2_gamma_q32.val < 2 ^ 64 := by simpa using log2_gamma_q32.hBounds
              have ht_b : log2_t_q32.val < 2 ^ 64 := by simpa using log2_t_q32.hBounds
              have hhlm_le : half_lg_mp1.val ≤ 128 * 4294967296 := by
                rw [hhlm, hi2, hcv1, h1u128, h2u128]; omega
              have hi12_b : (UScalar.cast .U128 Q32_LOG2_6SQRT2_HI).val + (UScalar.cast .U128 v).val ≤ U128.max := by
                rw [u128_max_val, hc6s, hcv]; omega
              apply WP.spec_bind (U128.add_spec hi12_b); intro i12 hi12
              have hi13_b : i12.val + half_lg_mp1.val ≤ U128.max := by rw [u128_max_val]; omega
              apply WP.spec_bind (U128.add_spec hi13_b); intro i13 hi13
              have hi14_b : i13.val + n_term.val ≤ U128.max := by rw [u128_max_val]; omega
              apply WP.spec_bind (U128.add_spec hi14_b); intro i14 hi14
              have hi16_b : i14.val + (UScalar.cast .U128 log2_gamma_q32).val ≤ U128.max := by rw [u128_max_val, hcg]; omega
              apply WP.spec_bind (U128.add_spec hi16_b); intro i16 hi16
              have htot_b : i16.val + (UScalar.cast .U128 log2_t_q32).val ≤ U128.max := by rw [u128_max_val, hct]; omega
              apply WP.spec_bind (U128.add_spec htot_b); intro total_q32 htot
              apply WP.spec_bind (U128.div_spec total_q32 (by omega : (UScalar.cast .U128 Q32_ONE).val ≠ 0)); intro i19 hi19
              have hi19_le : i19.val ≤ 2 ^ 63 := by
                rw [hi19, hcq1]
                apply Nat.div_le_of_le_mul
                have htot_le : total_q32.val ≤ 13249813050 + 2 * (128 * 4294967296) + (10000002 * 4294967296 + 65536) + 2 * 2 ^ 64 := by omega
                omega
              have hlmin_b : i19.val + (1#u128 : Std.U128).val ≤ U128.max := by
                rw [u128_max_val, h1u128]; omega
              apply WP.spec_bind (U128.add_spec hlmin_b); intro l_min hlmin
              have hlmin_le : l_min.val ≤ 18446744073709551615 := by rw [hlmin, h1u128]; omega
              have hnot_gt : ¬(l_min > 18446744073709551615#u128) := by scalar_tac
              rw [ite_eq_right hnot_gt, WP.spec_ok]
              have hdom : regevLMinValidDomain n.val d.val m_samples.val := ⟨hn1, hnle, hd1, hdle, hmgt, hmle⟩
              refine ⟨⟨fun _ => rfl, fun _ => hdom⟩, ?_⟩
              intro lm hlm
              have hlm_eq := Option.some.inj hlm
              subst hlm_eq
              have hc64 : (UScalar.cast .U64 l_min).val = l_min.val % 2 ^ 64 := by scalar_tac
              rw [hc64, Nat.mod_eq_of_lt (by omega), hlmin, h1u128]; omega

def regevLMinT1ValidDomain (n d m_samples q_spur c_num c_den : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ 10000000 ∧ 1 ≤ d ∧ d ≤ 65536 ∧ 1 ≤ m_samples ∧ m_samples ≤ 65536 ∧
  2 ≤ q_spur ∧ q_spur ≤ 256 ∧ 1 ≤ c_den ∧ c_den ≤ c_num

theorem s5_regev_recovery_l_min_t1_q32_spec
    (n d m_samples q_spur c_num c_den log2_gamma_q32 log2_t_q32 : Std.U64) :
    ∃ out, regev_recovery_l_min_t1_q32 n d m_samples q_spur c_num c_den log2_gamma_q32 log2_t_q32 = ok out ∧
      (regevLMinT1ValidDomain n.val d.val m_samples.val q_spur.val c_num.val c_den.val ↔ out.isSome = true) ∧
      (∀ l_min, out = some l_min → 1 ≤ l_min.val) := by
  refine wp_to_exists ?_
  unfold regev_recovery_l_min_t1_q32
  have hmn := val_MAX_N_BITS
  have hmk := val_MAX_RANK_K
  have hq1 := val_Q32_ONE
  have h6s := val_Q32_LOG2_6SQRT2_HI
  by_cases h1 : n = 0#u64
  · rw [ite_eq_left h1, WP.spec_ok]; have : n.val = 0 := by rw [h1]; rfl
    exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
  · rw [ite_eq_right h1]
    by_cases h2 : n > MAX_N_BITS
    · rw [ite_eq_left h2, WP.spec_ok]; have : n.val > 10000000 := by scalar_tac
      exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
    · rw [ite_eq_right h2]
      by_cases h3 : d = 0#u64
      · rw [ite_eq_left h3, WP.spec_ok]; have : d.val = 0 := by rw [h3]; rfl
        exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
      · rw [ite_eq_right h3]
        by_cases h4 : d > MAX_RANK_K
        · rw [ite_eq_left h4, WP.spec_ok]; have : d.val > 65536 := by scalar_tac
          exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
        · rw [ite_eq_right h4]
          by_cases h5 : m_samples = 0#u64
          · rw [ite_eq_left h5, WP.spec_ok]; have : m_samples.val = 0 := by rw [h5]; rfl
            exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
          · rw [ite_eq_right h5]
            by_cases h6 : m_samples > MAX_RANK_K
            · rw [ite_eq_left h6, WP.spec_ok]; have : m_samples.val > 65536 := by scalar_tac
              exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
            · rw [ite_eq_right h6]
              by_cases h7 : q_spur < 2#u64
              · rw [ite_eq_left h7, WP.spec_ok]; have : q_spur.val < 2 := by scalar_tac
                exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
              · rw [ite_eq_right h7]
                by_cases h8 : q_spur > 256#u64
                · rw [ite_eq_left h8, WP.spec_ok]; have : q_spur.val > 256 := by scalar_tac
                  exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
                · rw [ite_eq_right h8]
                  by_cases h9 : c_den = 0#u64
                  · rw [ite_eq_left h9, WP.spec_ok]; have : c_den.val = 0 := by rw [h9]; rfl
                    exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
                  · rw [ite_eq_right h9]
                    by_cases h10 : c_num < c_den
                    · rw [ite_eq_left h10, WP.spec_ok]; have : c_num.val < c_den.val := by scalar_tac
                      exact ⟨⟨fun h => by unfold regevLMinT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
                    · rw [ite_eq_right h10]
                      have hn1 : 1 ≤ n.val := by have : n.val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h)); omega
                      have hnle : n.val ≤ 10000000 := by scalar_tac
                      have hd1 : 1 ≤ d.val := by have : d.val ≠ 0 := fun h => h3 (UScalar.eq_of_val_eq (by simpa using h)); omega
                      have hdle : d.val ≤ 65536 := by scalar_tac
                      have hm1 : 1 ≤ m_samples.val := by have : m_samples.val ≠ 0 := fun h => h5 (UScalar.eq_of_val_eq (by simpa using h)); omega
                      have hmle : m_samples.val ≤ 65536 := by scalar_tac
                      have hq2 : 2 ≤ q_spur.val := by scalar_tac
                      have hqle : q_spur.val ≤ 256 := by scalar_tac
                      have hcd1 : 1 ≤ c_den.val := by have : c_den.val ≠ 0 := fun h => h9 (UScalar.eq_of_val_eq (by simpa using h)); omega
                      have hcn_ge : c_den.val ≤ c_num.val := by scalar_tac
                      obtain ⟨_, hd_ok, _, _, hd_some⟩ := s5_log2_upper_q32_spec d
                      obtain ⟨v, rfl, hv_le⟩ := hd_some hd1
                      rw [hd_ok, bind_ok]; dsimp only
                      have hm1_b : m_samples.val + (1#u64 : Std.U64).val ≤ U64.max := by
                        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
                      apply WP.spec_bind (U64.add_spec hm1_b); intro i hi
                      obtain ⟨_, hm_ok, _, _, hm_some⟩ := s5_log2_upper_q32_spec i
                      obtain ⟨v1, rfl, hv1_le⟩ := hm_some (by omega)
                      rw [hm_ok, bind_ok]; dsimp only
                      obtain ⟨_, hc_ok, _, _, hc_some⟩ := s5_log2_ratio_upper_q32_spec c_num c_den
                      obtain ⟨v2, rfl, hv2_le⟩ := hc_some ⟨hcd1, hcn_ge⟩
                      rw [hc_ok, bind_ok]; dsimp only; simp only [lift, bind_ok]
                      have hcv1 : (UScalar.cast .U128 v1).val = v1.val := by scalar_tac
                      have hi2_b : (UScalar.cast .U128 v1).val + (1#u128 : Std.U128).val ≤ U128.max := by
                        rw [u128_max_val, hcv1]; have : (1#u128).val = 1 := rfl; omega
                      apply WP.spec_bind (U128.add_spec hi2_b); intro i2 hi2
                      apply WP.spec_bind (U128.div_spec i2 (by decide : (2#u128 : Std.U128).val ≠ 0)); intro half_lg_mp1 hhlm
                      have h1u128 : (1#u128 : Std.U128).val = 1 := rfl
                      have h2u128 : (2#u128 : Std.U128).val = 2 := rfl
                      have hcn : (UScalar.cast .U128 n).val = n.val := by scalar_tac
                      have hcq : (UScalar.cast .U128 q_spur).val = q_spur.val := by scalar_tac
                      have hi5_b : (UScalar.cast .U128 n).val + (UScalar.cast .U128 q_spur).val ≤ U128.max := by
                        rw [u128_max_val, hcn, hcq]; omega
                      apply WP.spec_bind (U128.add_spec hi5_b); intro i5 hi5
                      have hnq_b : (1#u128 : Std.U128).val ≤ i5.val := by rw [h1u128]; omega
                      apply WP.spec_bind (U128.sub_spec hnq_b); intro nq hnq
                      have hnq_le : nq.val ≤ 10000256 := by have := hnq.1; rw [hi5, hcn, hcq, h1u128] at this; omega
                      have hcq1 : (UScalar.cast .U128 Q32_ONE).val = 4294967296 := by unfold Q32_ONE; decide
                      have hnn_b : nq.val * (UScalar.cast .U128 Q32_ONE).val ≤ U128.max := by
                        rw [u128_max_val, hcq1]; omega
                      apply WP.spec_bind (U128.mul_spec hnn_b); intro n_num hnn
                      have hnn_le : n_num.val ≤ 10000256 * 4294967296 := by rw [hnn, hcq1]; omega
                      have hcm : (UScalar.cast .U128 m_samples).val = m_samples.val := by scalar_tac
                      have hi8_b : (1#u128 : Std.U128).val ≤ (UScalar.cast .U128 m_samples).val := by rw [h1u128, hcm]; omega
                      apply WP.spec_bind (U128.sub_spec hi8_b); intro i8 hi8
                      have hi8_le : i8.val ≤ 65536 := by have := hi8.1; rw [hcm, h1u128] at this; omega
                      have hi9_b : n_num.val + i8.val ≤ U128.max := by rw [u128_max_val]; omega
                      apply WP.spec_bind (U128.add_spec hi9_b); intro i9 hi9
                      apply WP.spec_bind (U128.div_spec i9 (by omega : (UScalar.cast .U128 m_samples).val ≠ 0)); intro n_term hnt
                      have hnt_le : n_term.val ≤ 10000256 * 4294967296 + 65536 := by
                        rw [hnt]; exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
                      have hc6s : (UScalar.cast .U128 Q32_LOG2_6SQRT2_HI).val = 13249813050 := by unfold Q32_LOG2_6SQRT2_HI; decide
                      have hcv2 : (UScalar.cast .U128 v2).val = v2.val := by scalar_tac
                      have hcv : (UScalar.cast .U128 v).val = v.val := by scalar_tac
                      have hcg : (UScalar.cast .U128 log2_gamma_q32).val = log2_gamma_q32.val := by scalar_tac
                      have hct : (UScalar.cast .U128 log2_t_q32).val = log2_t_q32.val := by scalar_tac
                      have hg_b : log2_gamma_q32.val < 2 ^ 64 := by simpa using log2_gamma_q32.hBounds
                      have ht_b : log2_t_q32.val < 2 ^ 64 := by simpa using log2_t_q32.hBounds
                      have hhlm_le : half_lg_mp1.val ≤ 128 * 4294967296 := by
                        rw [hhlm, hi2, hcv1, h1u128, h2u128]; omega
                      have hi13_b : (2#u128 : Std.U128).val * (UScalar.cast .U128 v2).val ≤ U128.max := by
                        rw [u128_max_val, h2u128, hcv2]; omega
                      apply WP.spec_bind (U128.mul_spec hi13_b); intro i13 hi13
                      have hi13_le : i13.val ≤ 2 * (128 * 4294967296) := by
                        rw [hi13, h2u128, hcv2]; omega
                      have hi14_b : (UScalar.cast .U128 Q32_LOG2_6SQRT2_HI).val + i13.val ≤ U128.max := by
                        rw [u128_max_val, hc6s]; omega
                      apply WP.spec_bind (U128.add_spec hi14_b); intro i14 hi14
                      have hi16_b : i14.val + (UScalar.cast .U128 v).val ≤ U128.max := by rw [u128_max_val, hcv]; omega
                      apply WP.spec_bind (U128.add_spec hi16_b); intro i16 hi16
                      have hi17_b : i16.val + half_lg_mp1.val ≤ U128.max := by rw [u128_max_val]; omega
                      apply WP.spec_bind (U128.add_spec hi17_b); intro i17 hi17
                      have hi18_b : i17.val + n_term.val ≤ U128.max := by rw [u128_max_val]; omega
                      apply WP.spec_bind (U128.add_spec hi18_b); intro i18 hi18
                      have hi20_b : i18.val + (UScalar.cast .U128 log2_gamma_q32).val ≤ U128.max := by rw [u128_max_val, hcg]; omega
                      apply WP.spec_bind (U128.add_spec hi20_b); intro i20 hi20
                      have htot_b : i20.val + (UScalar.cast .U128 log2_t_q32).val ≤ U128.max := by rw [u128_max_val, hct]; omega
                      apply WP.spec_bind (U128.add_spec htot_b); intro total_q32 htot
                      apply WP.spec_bind (U128.div_spec total_q32 (by omega : (UScalar.cast .U128 Q32_ONE).val ≠ 0)); intro i23 hi23
                      have hi23_le : i23.val ≤ 2 ^ 63 := by
                        rw [hi23, hcq1]; apply Nat.div_le_of_le_mul; omega
                      have hlmin_b : i23.val + (1#u128 : Std.U128).val ≤ U128.max := by
                        rw [u128_max_val, h1u128]; omega
                      apply WP.spec_bind (U128.add_spec hlmin_b); intro l_min hlmin
                      have hlmin_le : l_min.val ≤ 18446744073709551615 := by rw [hlmin, h1u128]; omega
                      have hnot_gt : ¬(l_min > 18446744073709551615#u128) := by scalar_tac
                      rw [ite_eq_right hnot_gt, WP.spec_ok]
                      have hdom : regevLMinT1ValidDomain n.val d.val m_samples.val q_spur.val c_num.val c_den.val :=
                        ⟨hn1, hnle, hd1, hdle, hm1, hmle, hq2, hqle, hcd1, hcn_ge⟩
                      refine ⟨⟨fun _ => rfl, fun _ => hdom⟩, ?_⟩
                      intro lm hlm
                      have hlm_eq := Option.some.inj hlm
                      subst hlm_eq
                      have hc64 : (UScalar.cast .U64 l_min).val = l_min.val % 2 ^ 64 := by scalar_tac
                      rw [hc64, Nat.mod_eq_of_lt (by omega), hlmin, h1u128]; omega

-- ============================================================================
-- 7. `rv24_noise_robust_a_min_ok` & `short_dlp_lattice_rank_ok`
-- ============================================================================

def rv24NoiseRobustSpec
    (a c an ad gn gd : ℕ) (uniform_corrupt : Bool) : Prop :=
  1 ≤ ad ∧ 1 ≤ gd ∧ 1 ≤ gn ∧ an ≤ 100000 ∧ ad ≤ 100000 ∧ gn ≤ 100000 ∧ gd ≤ 100000 ∧
  gn * ad ≤ an * gd ∧ c ≤ a ∧
  4294967296 * (gn * gn + gn * gd + 2 * (gd * gd)) ≤ 2 * (gn * gd) * (a - c) ∧
  let d_num := an * gd - gn * ad
  let d_den := ad * gd
  if uniform_corrupt = true then
    d_den ≤ 1000000000 ∧ a ≤ 72057594037927936 ∧
    d_num * d_num + 3 * (d_num * d_den) + 2 * (d_den * d_den) ≤ 79228162514264337593543950335 ∧
    4294967296 * (d_num * d_num + 3 * (d_num * d_den) + 2 * (d_den * d_den)) ≤ 2 * (d_den * d_den) * a
  else
    4294967296 * (d_num + 3 * d_den) ≤ 2 * d_den * a

theorem s5_rv24_noise_robust_a_min_ok_iff
    (a_q32 c_q32 alpha_num alpha_den gamma_num gamma_den : Std.U64) (uniform_corrupt : Bool) :
    ∃ ok_b, rv24_noise_robust_a_min_ok a_q32 c_q32 alpha_num alpha_den gamma_num gamma_den uniform_corrupt = ok ok_b ∧
      (ok_b = true ↔ rv24NoiseRobustSpec a_q32.val c_q32.val alpha_num.val alpha_den.val gamma_num.val gamma_den.val uniform_corrupt) := by
  refine wp_to_exists ?_
  unfold rv24_noise_robust_a_min_ok rv24NoiseRobustSpec
  have hq1 := val_Q32_ONE
  by_cases h1 : alpha_den = 0#u64
  · rw [ite_eq_left h1, WP.spec_ok]; have : alpha_den.val = 0 := by rw [h1]; rfl
    exact ⟨fun h => (by cases h), fun h => by omega⟩
  · rw [ite_eq_right h1]
    by_cases h2 : gamma_den = 0#u64
    · rw [ite_eq_left h2, WP.spec_ok]; have : gamma_den.val = 0 := by rw [h2]; rfl
      exact ⟨fun h => (by cases h), fun h => by omega⟩
    · rw [ite_eq_right h2]
      by_cases h3 : gamma_num = 0#u64
      · rw [ite_eq_left h3, WP.spec_ok]; have : gamma_num.val = 0 := by rw [h3]; rfl
        exact ⟨fun h => (by cases h), fun h => by omega⟩
      · rw [ite_eq_right h3]
        by_cases h4 : alpha_num > 100000#u64
        · rw [ite_eq_left h4, WP.spec_ok]; have : alpha_num.val > 100000 := by scalar_tac
          exact ⟨fun h => (by cases h), fun h => by omega⟩
        · rw [ite_eq_right h4]
          by_cases h5 : alpha_den > 100000#u64
          · rw [ite_eq_left h5, WP.spec_ok]; have : alpha_den.val > 100000 := by scalar_tac
            exact ⟨fun h => (by cases h), fun h => by omega⟩
          · rw [ite_eq_right h5]
            by_cases h6 : gamma_num > 100000#u64
            · rw [ite_eq_left h6, WP.spec_ok]; have : gamma_num.val > 100000 := by scalar_tac
              exact ⟨fun h => (by cases h), fun h => by omega⟩
            · rw [ite_eq_right h6]
              by_cases h7 : gamma_den > 100000#u64
              · rw [ite_eq_left h7, WP.spec_ok]; have : gamma_den.val > 100000 := by scalar_tac
                exact ⟨fun h => (by cases h), fun h => by omega⟩
              · rw [ite_eq_right h7]; simp only [lift, bind_ok]
                have had1 : 1 ≤ alpha_den.val := by have : alpha_den.val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h)); omega
                have hgd1 : 1 ≤ gamma_den.val := by have : gamma_den.val ≠ 0 := fun h => h2 (UScalar.eq_of_val_eq (by simpa using h)); omega
                have hgn1 : 1 ≤ gamma_num.val := by have : gamma_num.val ≠ 0 := fun h => h3 (UScalar.eq_of_val_eq (by simpa using h)); omega
                have han_le : alpha_num.val ≤ 100000 := by scalar_tac
                have had_le : alpha_den.val ≤ 100000 := by scalar_tac
                have hgn_le : gamma_num.val ≤ 100000 := by scalar_tac
                have hgd_le : gamma_den.val ≤ 100000 := by scalar_tac
                have hcan : (UScalar.cast .U128 alpha_num).val = alpha_num.val := by scalar_tac
                have hcad : (UScalar.cast .U128 alpha_den).val = alpha_den.val := by scalar_tac
                have hcgn : (UScalar.cast .U128 gamma_num).val = gamma_num.val := by scalar_tac
                have hcgd : (UScalar.cast .U128 gamma_den).val = gamma_den.val := by scalar_tac
                have h1b : (UScalar.cast .U128 alpha_num).val * (UScalar.cast .U128 gamma_den).val ≤ U128.max := by rw [u128_max_val, hcan, hcgd]; nlinarith
                apply WP.spec_bind (U128.mul_spec h1b); intro an_gd han_gd
                have h2b : (UScalar.cast .U128 gamma_num).val * (UScalar.cast .U128 alpha_den).val ≤ U128.max := by rw [u128_max_val, hcgn, hcad]; nlinarith
                apply WP.spec_bind (U128.mul_spec h2b); intro gn_ad hgn_ad
                by_cases h8 : an_gd < gn_ad
                · rw [ite_eq_left h8, WP.spec_ok]; have : alpha_num.val * gamma_den.val < gamma_num.val * alpha_den.val := by scalar_tac
                  exact ⟨fun h => (by cases h), fun h => by omega⟩
                · rw [ite_eq_right h8]
                  have hge_ag : gamma_num.val * alpha_den.val ≤ alpha_num.val * gamma_den.val := by scalar_tac
                  by_cases h9 : a_q32 < c_q32
                  · rw [ite_eq_left h9, WP.spec_ok]; have : a_q32.val < c_q32.val := by scalar_tac
                    exact ⟨fun h => (by cases h), fun h => by omega⟩
                  · rw [ite_eq_right h9]
                    have hac : c_q32.val ≤ a_q32.val := by scalar_tac
                    apply WP.spec_bind (U64.sub_spec hac); intro i hi
                    have hcdiff : (UScalar.cast .U128 i).val = a_q32.val - c_q32.val := by
                      have hci : (UScalar.cast .U128 i).val = i.val := by scalar_tac
                      rw [hci, hi.1]
                    have h2u128 : (2#u128 : Std.U128).val = 2 := rfl
                    have h3u128 : (3#u128 : Std.U128).val = 3 := rfl
                    have h3b : (UScalar.cast .U128 gamma_num).val * (UScalar.cast .U128 gamma_den).val ≤ U128.max := by rw [u128_max_val, hcgn, hcgd]; nlinarith
                    apply WP.spec_bind (U128.mul_spec h3b); intro gn_gd hgn_gd
                    have h4b : (2#u128 : Std.U128).val * gn_gd.val ≤ U128.max := by
                      rw [u128_max_val, h2u128, hgn_gd, hcgn, hcgd]; nlinarith
                    apply WP.spec_bind (U128.mul_spec h4b); intro i1 hi1
                    have ha_b : a_q32.val < 2 ^ 64 := by simpa using a_q32.hBounds
                    have h5b : i1.val * (UScalar.cast .U128 i).val ≤ U128.max := by
                      rw [u128_max_val, hi1, h2u128, hgn_gd, hcgn, hcgd, hcdiff]
                      have h1 : 2 * (gamma_num.val * gamma_den.val) ≤ 20000000000 := by
                        have := Nat.mul_le_mul hgn_le hgd_le; omega
                      have h2 := Nat.mul_le_mul h1 (by omega : a_q32.val - c_q32.val ≤ 2 ^ 64)
                      omega
                    apply WP.spec_bind (U128.mul_spec h5b); intro lhs1 hlhs1
                    have hgn_gd_le : gn_gd.val ≤ 100000 * 100000 := by
                      rw [hgn_gd, hcgn, hcgd]; exact Nat.mul_le_mul hgn_le hgd_le
                    have h6b_le : gamma_num.val * gamma_num.val ≤ 100000 * 100000 := Nat.mul_le_mul hgn_le hgn_le
                    have h6b : (UScalar.cast .U128 gamma_num).val * (UScalar.cast .U128 gamma_num).val ≤ U128.max := by
                      rw [u128_max_val, hcgn]; omega
                    apply WP.spec_bind (U128.mul_spec h6b); intro i2 hi2
                    have hi2_le : i2.val ≤ 100000 * 100000 := by rw [hi2, hcgn]; exact h6b_le
                    have h7b : i2.val + gn_gd.val ≤ U128.max := by rw [u128_max_val]; omega
                    apply WP.spec_bind (U128.add_spec h7b); intro i3 hi3
                    have h8b_le : gamma_den.val * gamma_den.val ≤ 100000 * 100000 := Nat.mul_le_mul hgd_le hgd_le
                    have h8b : (UScalar.cast .U128 gamma_den).val * (UScalar.cast .U128 gamma_den).val ≤ U128.max := by
                      rw [u128_max_val, hcgd]; omega
                    apply WP.spec_bind (U128.mul_spec h8b); intro i4 hi4
                    have hi4_le : i4.val ≤ 100000 * 100000 := by rw [hi4, hcgd]; exact h8b_le
                    have h9b : (2#u128 : Std.U128).val * i4.val ≤ U128.max := by rw [u128_max_val, h2u128]; omega
                    apply WP.spec_bind (U128.mul_spec h9b); intro i5 hi5
                    have hi5_le : i5.val ≤ 2 * (100000 * 100000) := by rw [hi5, h2u128]; omega
                    have h10b : i3.val + i5.val ≤ U128.max := by rw [u128_max_val]; omega
                    apply WP.spec_bind (U128.add_spec h10b); intro rhs1_num hrhs1n
                    have hcq1 : (UScalar.cast .U128 Q32_ONE).val = 4294967296 := by unfold Q32_ONE; decide
                    have h11b : (UScalar.cast .U128 Q32_ONE).val * rhs1_num.val ≤ U128.max := by
                      rw [u128_max_val, hcq1]; omega
                    apply WP.spec_bind (U128.mul_spec h11b); intro rhs1 hrhs1
                    have hlhs1_v : lhs1.val = 2 * (gamma_num.val * gamma_den.val) * (a_q32.val - c_q32.val) := by
                      rw [hlhs1, hi1, h2u128, hgn_gd, hcgn, hcgd, hcdiff]
                    have hrhs1_v : rhs1.val = 4294967296 * (gamma_num.val * gamma_num.val + gamma_num.val * gamma_den.val + 2 * (gamma_den.val * gamma_den.val)) := by
                      rw [hrhs1, hcq1, hrhs1n, hi3, hi2, hgn_gd, hi5, h2u128, hi4, hcgn, hcgd]
                    by_cases h10 : lhs1 < rhs1
                    · rw [ite_eq_left h10, WP.spec_ok]; have : lhs1.val < rhs1.val := by scalar_tac
                      exact ⟨fun h => (by cases h), fun h => by omega⟩
                    · rw [ite_eq_right h10]
                      have hcond1 : rhs1.val ≤ lhs1.val := by scalar_tac
                      have hdsub : gn_ad.val ≤ an_gd.val := by rw [hgn_ad, han_gd, hcan, hcad, hcgn, hcgd]; exact hge_ag
                      apply WP.spec_bind (U128.sub_spec hdsub); intro d_num hd_num
                      have h12b_le : alpha_den.val * gamma_den.val ≤ 100000 * 100000 := Nat.mul_le_mul had_le hgd_le
                      have h12b : (UScalar.cast .U128 alpha_den).val * (UScalar.cast .U128 gamma_den).val ≤ U128.max := by
                        rw [u128_max_val, hcad, hcgd]; omega
                      apply WP.spec_bind (U128.mul_spec h12b); intro d_den hd_den
                      have hdn_v : d_num.val = alpha_num.val * gamma_den.val - gamma_num.val * alpha_den.val := by
                        rw [hd_num.1, han_gd, hgn_ad, hcan, hcad, hcgn, hcgd]
                      have hdd_v : d_den.val = alpha_den.val * gamma_den.val := by rw [hd_den, hcad, hcgd]
                      have hdn_le_10 : d_num.val ≤ 100000 * 100000 := by
                        have := Nat.mul_le_mul han_le hgd_le; rw [hdn_v]; omega
                      have hdd_le_10 : d_den.val ≤ 100000 * 100000 := by rw [hdd_v]; exact h12b_le
                      have hca : (UScalar.cast .U128 a_q32).val = a_q32.val := by scalar_tac
                      cases uniform_corrupt
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        have h13b : (2#u128 : Std.U128).val * d_den.val ≤ U128.max := by
                          rw [u128_max_val, h2u128]; omega
                        apply WP.spec_bind (U128.mul_spec h13b); intro i7 hi7
                        have hi7_le : i7.val ≤ 2 * (100000 * 100000) := by rw [hi7, h2u128]; omega
                        have h14b : i7.val * (UScalar.cast .U128 a_q32).val ≤ U128.max := by
                          rw [u128_max_val, hca]
                          have := Nat.mul_le_mul hi7_le (by omega : a_q32.val ≤ 2 ^ 64)
                          omega
                        apply WP.spec_bind (U128.mul_spec h14b); intro lhs2 hlhs2
                        have h15b : (3#u128 : Std.U128).val * d_den.val ≤ U128.max := by
                          rw [u128_max_val, h3u128]; omega
                        apply WP.spec_bind (U128.mul_spec h15b); intro i10 hi10
                        have hi10_le : i10.val ≤ 3 * (100000 * 100000) := by rw [hi10, h3u128]; omega
                        have h16b : d_num.val + i10.val ≤ U128.max := by rw [u128_max_val]; omega
                        apply WP.spec_bind (U128.add_spec h16b); intro i11 hi11
                        have h17b : (UScalar.cast .U128 Q32_ONE).val * i11.val ≤ U128.max := by
                          rw [u128_max_val, hcq1]; omega
                        apply WP.spec_bind (U128.mul_spec h17b); intro rhs2 hrhs2
                        rw [WP.spec_ok]
                        have hlhs2_v : lhs2.val = 2 * (alpha_den.val * gamma_den.val) * a_q32.val := by
                          rw [hlhs2, hi7, h2u128, hdd_v, hca]
                        have hrhs2_v : rhs2.val = 4294967296 * ((alpha_num.val * gamma_den.val - gamma_num.val * alpha_den.val) + 3 * (alpha_den.val * gamma_den.val)) := by
                          rw [hrhs2, hcq1, hi11, hdn_v, hi10, h3u128, hdd_v]
                        constructor
                        · intro hok2
                          have hge2 : rhs2.val ≤ lhs2.val := decide_eq_true_eq.mp hok2
                          exact ⟨had1, hgd1, hgn1, han_le, had_le, hgn_le, hgd_le, hge_ag, hac, by omega, by omega⟩
                        · intro hsp
                          have hge2 : rhs2.val ≤ lhs2.val := by
                            have := hsp.2.2.2.2.2.2.2.2.2.2; omega
                          exact decide_eq_true hge2
                      · simp only [↓reduceIte]
                        by_cases hdd_big : d_den > 1000000000#u128
                        · rw [ite_eq_left hdd_big, WP.spec_ok]
                          have hgt : d_den.val > 1000000000 := hdd_big
                          exact ⟨fun h => (by cases h), fun h => by have := h.2.2.2.2.2.2.2.2.2.2; omega⟩
                        · rw [ite_eq_right hdd_big]
                          have hdd_le : d_den.val ≤ 1000000000 := by
                            have : ¬(d_den.val > 1000000000) := hdd_big; omega
                          by_cases ha_big : (UScalar.cast .U128 a_q32) > 72057594037927936#u128
                          · rw [ite_eq_left ha_big, WP.spec_ok]
                            have hgt : a_q32.val > 72057594037927936 := by
                              have h1 : (UScalar.cast .U128 a_q32).val > 72057594037927936 := ha_big
                              rw [hca] at h1; exact h1
                            exact ⟨fun h => (by cases h), fun h => by have := h.2.2.2.2.2.2.2.2.2.2; omega⟩
                          · rw [ite_eq_right ha_big]
                            have ha_le : a_q32.val ≤ 72057594037927936 := by
                              have h1 : ¬((UScalar.cast .U128 a_q32).val > 72057594037927936) := ha_big
                              rw [hca] at h1; omega
                            have hdd2_le : d_den.val * d_den.val ≤ 1000000000 * 1000000000 := Nat.mul_le_mul hdd_le hdd_le
                            have h13b : d_den.val * d_den.val ≤ U128.max := by rw [u128_max_val]; omega
                            apply WP.spec_bind (U128.mul_spec h13b); intro d_den2 hdd2
                            have h14b : (2#u128 : Std.U128).val * d_den2.val ≤ U128.max := by
                              rw [u128_max_val, h2u128, hdd2]; omega
                            apply WP.spec_bind (U128.mul_spec h14b); intro i8 hi8
                            have hi8_le : i8.val ≤ 2 * (1000000000 * 1000000000) := by rw [hi8, h2u128, hdd2]; omega
                            have h15b : i8.val * (UScalar.cast .U128 a_q32).val ≤ U128.max := by
                              rw [u128_max_val, hca]
                              have := Nat.mul_le_mul hi8_le ha_le; omega
                            apply WP.spec_bind (U128.mul_spec h15b); intro lhs2 hlhs2
                            have hdn2_le : d_num.val * d_num.val ≤ (100000 * 100000) * (100000 * 100000) :=
                              Nat.mul_le_mul hdn_le_10 hdn_le_10
                            have h16b : d_num.val * d_num.val ≤ U128.max := by rw [u128_max_val]; omega
                            apply WP.spec_bind (U128.mul_spec h16b); intro i10 hi10
                            have hdndd_le : d_num.val * d_den.val ≤ (100000 * 100000) * 1000000000 :=
                              Nat.mul_le_mul hdn_le_10 hdd_le
                            have h17b : d_num.val * d_den.val ≤ U128.max := by rw [u128_max_val]; omega
                            apply WP.spec_bind (U128.mul_spec h17b); intro i11 hi11
                            have h18b : (3#u128 : Std.U128).val * i11.val ≤ U128.max := by
                              rw [u128_max_val, h3u128, hi11]; omega
                            apply WP.spec_bind (U128.mul_spec h18b); intro i12 hi12
                            have h19b : i10.val + i12.val ≤ U128.max := by
                              rw [u128_max_val, hi10, hi12, h3u128, hi11]; omega
                            apply WP.spec_bind (U128.add_spec h19b); intro i13 hi13
                            have h20b : i13.val + i8.val ≤ U128.max := by
                              rw [u128_max_val, hi13, hi10, hi12, h3u128, hi11]; omega
                            apply WP.spec_bind (U128.add_spec h20b); intro rhs2_poly hr2p
                            have hr2p_v : rhs2_poly.val = d_num.val * d_num.val + 3 * (d_num.val * d_den.val) + 2 * (d_den.val * d_den.val) := by
                              rw [hr2p, hi13, hi10, hi12, h3u128, hi11, hi8, h2u128, hdd2]
                            by_cases hpoly_big : rhs2_poly > 79228162514264337593543950335#u128
                            · rw [ite_eq_left hpoly_big, WP.spec_ok]
                              have hgt : rhs2_poly.val > 79228162514264337593543950335 := hpoly_big
                              exact ⟨fun h => (by cases h), fun h => by have := h.2.2.2.2.2.2.2.2.2.2; rw [← hdn_v, ← hdd_v] at this; omega⟩
                            · rw [ite_eq_right hpoly_big]
                              have hpoly_le : rhs2_poly.val ≤ 79228162514264337593543950335 := by
                                have : ¬(rhs2_poly.val > 79228162514264337593543950335) := hpoly_big; omega
                              have h21b : (UScalar.cast .U128 Q32_ONE).val * rhs2_poly.val ≤ U128.max := by
                                rw [u128_max_val, hcq1]; omega
                              apply WP.spec_bind (U128.mul_spec h21b); intro rhs2 hrhs2
                              rw [WP.spec_ok]
                              have hlhs2_v : lhs2.val = 2 * (d_den.val * d_den.val) * a_q32.val := by
                                rw [hlhs2, hi8, h2u128, hdd2, hca]
                              have hrhs2_v : rhs2.val = 4294967296 * rhs2_poly.val := by rw [hrhs2, hcq1]
                              constructor
                              · intro hok2
                                have hge2 : rhs2.val ≤ lhs2.val := decide_eq_true_eq.mp hok2
                                refine ⟨had1, hgd1, hgn1, han_le, had_le, hgn_le, hgd_le, hge_ag, hac, by omega, ?_⟩
                                rw [← hdn_v, ← hdd_v]
                                exact ⟨hdd_le, ha_le, by omega, by omega⟩
                              · intro hsp
                                have h2 := hsp.2.2.2.2.2.2.2.2.2.2
                                rw [← hdn_v, ← hdd_v] at h2
                                have hge2 : rhs2.val ≤ lhs2.val := by omega
                                exact decide_eq_true hge2

theorem s5_short_dlp_lattice_rank_ok_iff
    (s k_dim beta : Std.U64) (exact_svp : Bool) :
    ∃ ok_b, short_dlp_lattice_rank_ok s k_dim beta exact_svp = ok ok_b ∧
      (ok_b = true ↔
        (1 ≤ s.val ∧ s.val < 65536 ∧ s.val + 1 ≤ k_dim.val ∧ k_dim.val ≤ 65536 ∧
         2 ≤ beta.val ∧ beta.val ≤ 256 ∧ (exact_svp = false ∨ k_dim.val ≤ beta.val))) := by
  refine wp_to_exists ?_
  unfold short_dlp_lattice_rank_ok
  have hmk := val_MAX_RANK_K
  have hmb := val_MAX_BETA
  by_cases h1 : s >= 1#u64
  · rw [ite_eq_left h1]
    by_cases h2 : s < MAX_RANK_K
    · rw [ite_eq_left h2]
      have hs_lt : s.val < 65536 := by scalar_tac
      have hab : s.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hab); intro i hi
      cases exact_svp <;> (split_ifs <;> rw [WP.spec_ok] <;> scalar_tac)
    · rw [ite_eq_right h2, WP.spec_ok]; scalar_tac
  · rw [ite_eq_right h1, WP.spec_ok]; scalar_tac

-- ============================================================================
-- 8. `acciaro_zeta_p_gen_ub_ppb`, `acciaro_t1_p_batch_floor_ppb`, `regev_legacy_p_batch_floor_ppb`
-- ============================================================================

private theorem acciaro_len : ACCIARO_P_GEN_UB_PPB.val.length = 17 := by
  rw [ACCIARO_P_GEN_UB_PPB.property, val_17_usize]

private theorem acciaro_table_all :
    (ACCIARO_P_GEN_UB_PPB.val.all (fun x => decide (x.val ≤ 1000000000))) = true := by
  unfold ACCIARO_P_GEN_UB_PPB; rfl

private theorem acciaro_table_le_ppb (idx : ℕ) (hidx : idx < 17) :
    (ACCIARO_P_GEN_UB_PPB.val[idx]'(by rw [acciaro_len]; omega)).val ≤ 1000000000 := by
  have hall := List.all_eq_true.mp acciaro_table_all
  have hmem := List.getElem_mem (l := ACCIARO_P_GEN_UB_PPB.val) (n := idx) (by rw [acciaro_len]; omega)
  exact decide_eq_true_eq.mp (hall _ hmem)

private theorem pow2_u64_loop_spec (lim denom i : Std.U64)
    (hlim : lim.val ≤ 31) (hi : i.val ≤ lim.val) (hd : denom.val = 2 ^ i.val) :
    acciaro_zeta_p_gen_ub_ppb_loop lim denom i ⦃ r => r.val = 2 ^ lim.val ⦄ := by
  unfold acciaro_zeta_p_gen_ub_ppb_loop
  apply loop.spec_decr_nat
    (measure := fun st : Std.U64 × Std.U64 => lim.val - st.2.val)
    (inv := fun st : Std.U64 × Std.U64 => st.2.val ≤ lim.val ∧ st.1.val = 2 ^ st.2.val)
  · rintro ⟨d0, i0⟩ ⟨hi0, hd0⟩
    dsimp only at hi0 hd0 ⊢
    unfold acciaro_zeta_p_gen_ub_ppb_loop.body
    by_cases hlt : i0 < lim
    · rw [ite_eq_left hlt]
      have hiv : i0.val < lim.val := by scalar_tac
      have hp_le : 2 ^ i0.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2v : (2#u64 : Std.U64).val = 2 := rfl
      have hmb : d0.val * (2#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val, hd0, h2v]; omega
      apply WP.spec_bind (U64.mul_spec hmb); intro d1 hd1
      have hib : i0.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hib); intro i1 hi1
      rw [WP.spec_ok]; dsimp only
      have hi1_v : i1.val = i0.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      have hd1_v : d1.val = 2 ^ i1.val := by
        rw [h2v] at hd1; rw [hi1_v, Nat.pow_succ]; omega
      exact ⟨⟨by omega, hd1_v⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only
      have : i0.val = lim.val := by scalar_tac
      rw [hd0, this]
  · exact ⟨hi, hd⟩

theorem s5_acciaro_zeta_p_gen_ub_ppb_spec (delta_gen : Std.U64) :
    ∃ out, acciaro_zeta_p_gen_ub_ppb delta_gen = ok out ∧
      (delta_gen.val = 0 ↔ out = none) ∧
      (∀ v, out = some v → v.val ≤ 1000000000) ∧
      (delta_gen.val ≥ 32 → out = some 1#u64) := by
  refine wp_to_exists ?_
  unfold acciaro_zeta_p_gen_ub_ppb
  have hps := val_PPB_SCALE
  by_cases h0 : delta_gen = 0#u64
  · rw [ite_eq_left h0, WP.spec_ok]; have hv0 : delta_gen.val = 0 := (by rw [h0]; rfl)
    exact ⟨⟨fun _ => rfl, fun _ => hv0⟩, fun _ h => (by cases h), fun h => by omega⟩
  · rw [ite_eq_right h0]
    have hdg1 : 1 ≤ delta_gen.val := by
      have : delta_gen.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h)); omega
    by_cases h16 : delta_gen <= 16#u64
    · rw [ite_eq_left h16]; simp only [lift, bind_ok]
      have hdg16 : delta_gen.val ≤ 16 := by scalar_tac
      have hci : (UScalar.cast .Usize delta_gen).val = delta_gen.val := cast_u64_usize_val delta_gen (by omega)
      have hlt : (UScalar.cast .Usize delta_gen).val < ACCIARO_P_GEN_UB_PPB.length := by
        change (UScalar.cast .Usize delta_gen).val < ACCIARO_P_GEN_UB_PPB.val.length
        rw [hci, acciaro_len]; omega
      apply WP.spec_bind (Array.index_usize_spec ACCIARO_P_GEN_UB_PPB (UScalar.cast .Usize delta_gen) hlt)
      intro v hv; rw [WP.spec_ok]
      have hv_eq : v = ACCIARO_P_GEN_UB_PPB.val[delta_gen.val]'(by rw [acciaro_len]; omega) := by
        simpa [hci] using hv
      refine ⟨⟨fun h => by omega, fun h => by cases h⟩, ?_, fun h => by omega⟩
      intro w hw; have := Option.some.inj hw; subst this; rw [hv_eq]
      exact acciaro_table_le_ppb delta_gen.val (by omega)
    · rw [ite_eq_right h16]
      by_cases h32 : delta_gen >= 32#u64
      · rw [ite_eq_left h32, WP.spec_ok]
        exact ⟨⟨fun h => by omega, fun h => by cases h⟩,
          fun w hw => by have := Option.some.inj hw; subst this; decide, fun _ => rfl⟩
      · rw [ite_eq_right h32]
        have hdg31 : delta_gen.val ≤ 31 := by scalar_tac
        have hlp := pow2_u64_loop_spec delta_gen 1#u64 0#u64 hdg31 (Nat.zero_le _) (by decide)
        apply WP.spec_bind hlp; intro denom hd
        have hd_pos : 1 ≤ denom.val := by rw [hd]; exact Nat.one_le_pow _ _ (by norm_num)
        have hd_le : denom.val ≤ 2 ^ 31 := by rw [hd]; exact Nat.pow_le_pow_right (by norm_num) hdg31
        have hab : (2000000000#u64 : Std.U64).val + denom.val ≤ U64.max := by
          rw [u64_max_val]; have : (2000000000#u64).val = 2000000000 := rfl; omega
        apply WP.spec_bind (U64.add_spec hab); intro i hi
        have hsb : (1#u64 : Std.U64).val ≤ i.val := by have : (1#u64).val = 1 := rfl; omega
        apply WP.spec_bind (U64.sub_spec hsb); intro i1 hi1
        apply WP.spec_bind (U64.div_spec i1 (by omega : denom.val ≠ 0)); intro ub hub
        by_cases hgt : ub > PPB_SCALE
        · rw [ite_eq_left hgt, WP.spec_ok]
          exact ⟨⟨fun h => by omega, fun h => by cases h⟩,
            fun w hw => by have := Option.some.inj hw; subst this; omega, fun h => by omega⟩
        · rw [ite_eq_right hgt, WP.spec_ok]
          have hle : ub.val ≤ 1000000000 := by scalar_tac
          exact ⟨⟨fun h => by omega, fun h => by cases h⟩,
            fun w hw => by have := Option.some.inj hw; subst this; exact hle, fun h => by omega⟩

private theorem ppb_pow_loop0_spec (base_ppb pow_b steps idx : Std.U64)
    (hsteps : steps.val ≤ 64) (hidx : idx.val ≤ steps.val)
    (hpow : pow_b.val ≤ 1000000000) (hbase : base_ppb.val ≤ 1000000000) :
    acciaro_t1_p_batch_floor_ppb_loop0 base_ppb pow_b steps idx ⦃ r => r.val ≤ 1000000000 ⦄ := by
  unfold acciaro_t1_p_batch_floor_ppb_loop0
  have hps := val_PPB_SCALE
  apply loop.spec_decr_nat
    (measure := fun st : Std.U64 × Std.U64 => steps.val - st.2.val)
    (inv := fun st : Std.U64 × Std.U64 => st.2.val ≤ steps.val ∧ st.1.val ≤ 1000000000)
  · rintro ⟨pb0, idx0⟩ ⟨hidx0, hpb0⟩
    dsimp only at hidx0 hpb0 ⊢
    unfold acciaro_t1_p_batch_floor_ppb_loop0.body
    by_cases hlt : idx0 < steps
    · rw [ite_eq_left hlt]; simp only [lift, bind_ok]
      have hiv : idx0.val < steps.val := by scalar_tac
      have hcp : (UScalar.cast .U128 pb0).val = pb0.val := by scalar_tac
      have hcb : (UScalar.cast .U128 base_ppb).val = base_ppb.val := by scalar_tac
      have hcps : (UScalar.cast .U128 PPB_SCALE).val = 1000000000 := by unfold PPB_SCALE; decide
      have hpb_prod : pb0.val * base_ppb.val ≤ 1000000000 * 1000000000 := Nat.mul_le_mul hpb0 hbase
      have hpb : (UScalar.cast .U128 pb0).val * (UScalar.cast .U128 base_ppb).val ≤ U128.max := by
        rw [u128_max_val, hcp, hcb]; omega
      apply WP.spec_bind (U128.mul_spec hpb); intro prod hprod
      have hprod_le : prod.val ≤ 1000000000 * 1000000000 := by rw [hprod, hcp, hcb]; exact hpb_prod
      have hi3_b : prod.val + (UScalar.cast .U128 PPB_SCALE).val ≤ U128.max := by rw [u128_max_val, hcps]; omega
      apply WP.spec_bind (U128.add_spec hi3_b); intro i3 hi3
      have hi4_b : (1#u128 : Std.U128).val ≤ i3.val := by have : (1#u128).val = 1 := rfl; omega
      apply WP.spec_bind (U128.sub_spec hi4_b); intro i4 hi4
      apply WP.spec_bind (U128.div_spec i4 (by omega : (UScalar.cast .U128 PPB_SCALE).val ≠ 0)); intro nxt hnxt
      have hpb1_spec :
          (if nxt > UScalar.cast .U128 PPB_SCALE then ok PPB_SCALE else ok (UScalar.cast .U64 nxt)) ⦃ p1 =>
            p1.val ≤ 1000000000 ⦄ := by
        by_cases hgt : nxt > UScalar.cast .U128 PPB_SCALE
        · rw [ite_eq_left hgt, WP.spec_ok]; omega
        · rw [ite_eq_right hgt, WP.spec_ok]
          have hle : nxt.val ≤ 1000000000 := by scalar_tac
          have hc64 : (UScalar.cast .U64 nxt).val = nxt.val % 2 ^ 64 := by scalar_tac
          rw [hc64, Nat.mod_eq_of_lt (by omega)]; exact hle
      apply WP.spec_bind hpb1_spec; intro pow_b1 hpb1
      have hib : idx0.val + (1#u64 : Std.U64).val ≤ U64.max := by
        rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega
      apply WP.spec_bind (U64.add_spec hib); intro idx1 hidx1
      rw [WP.spec_ok]; dsimp only
      have hi1_v : idx1.val = idx0.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      exact ⟨⟨by omega, hpb1⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only; exact hpb0
  · exact ⟨hidx, hpow⟩

private theorem t1_loop1_eq : acciaro_t1_p_batch_floor_ppb_loop1 = acciaro_t1_p_batch_floor_ppb_loop0 := rfl
private theorem t1_loop3_eq : acciaro_t1_p_batch_floor_ppb_loop3 = acciaro_t1_p_batch_floor_ppb_loop0 := rfl
private theorem t1_loop5_eq : acciaro_t1_p_batch_floor_ppb_loop5 = acciaro_t1_p_batch_floor_ppb_loop0 := rfl
private theorem t1_loop6_eq : acciaro_t1_p_batch_floor_ppb_loop6 = acciaro_t1_p_batch_floor_ppb_loop0 := rfl
private theorem t1_loop8_eq : acciaro_t1_p_batch_floor_ppb_loop8 = acciaro_t1_p_batch_floor_ppb_loop0 := rfl
private theorem t1_loop2_eq : acciaro_t1_p_batch_floor_ppb_loop2 = acciaro_zeta_p_gen_ub_ppb_loop := rfl
private theorem t1_loop4_eq : acciaro_t1_p_batch_floor_ppb_loop4 = acciaro_zeta_p_gen_ub_ppb_loop := rfl
private theorem t1_loop7_eq : acciaro_t1_p_batch_floor_ppb_loop7 = acciaro_zeta_p_gen_ub_ppb_loop := rfl

private theorem t1_tail_spec (d e_grh_ppb p_gauss_ppb delta_err_ppb p_qw p_gen p_spur : Std.U64)
    (he : e_grh_ppb.val < 1000000000) (hpg : p_gauss_ppb.val < 1000000000) (hde : delta_err_ppb.val < 1000000000)
    (hpqw : p_qw.val ≤ 1000000000) (hpgen : p_gen.val ≤ 1000000000) (hpspur : p_spur.val ≤ 1000000000) :
    (do
      let i ← e_grh_ppb + 1#u64
      let i1 ← i / 2#u64
      let base_ppb ← 500000000#u64 + i1
      let steps ← if d > 64#u64 then ok 64#u64 else ok d
      let pow_b ← acciaro_t1_p_batch_floor_ppb_loop0 base_ppb PPB_SCALE steps 0#u64
      let i2 ← lift (UScalar.cast .U128 p_qw)
      let i3 ← lift (UScalar.cast .U128 pow_b)
      let i4 ← i2 + i3
      let i5 ← lift (UScalar.cast .U128 p_gen)
      let i6 ← i4 + i5
      let i7 ← lift (UScalar.cast .U128 p_spur)
      let i8 ← i6 + i7
      let i9 ← lift (UScalar.cast .U128 p_gauss_ppb)
      let i10 ← i8 + i9
      let i11 ← lift (UScalar.cast .U128 delta_err_ppb)
      let total_fail ← i10 + i11
      let i12 ← lift (UScalar.cast .U128 PPB_SCALE)
      if total_fail >= i12 then ok (some 0#u64)
      else let i13 ← lift (UScalar.cast .U64 total_fail); let i14 ← PPB_SCALE - i13; ok (some i14))
    ⦃ out => (∃ p, out = some p ∧ p.val ≤ 1000000000 ∧
        p.val + p_qw.val + p_gen.val + p_spur.val + p_gauss_ppb.val + delta_err_ppb.val ≤ 1000000000) ∨
        (out = some 0#u64) ⦄ := by
  have hps := val_PPB_SCALE
  have h1u64 : (1#u64 : Std.U64).val = 1 := rfl
  have h2u64 : (2#u64 : Std.U64).val = 2 := rfl
  have h1b : e_grh_ppb.val + (1#u64 : Std.U64).val ≤ U64.max := by rw [u64_max_val, h1u64]; omega
  apply WP.spec_bind (U64.add_spec h1b); intro i hi
  apply WP.spec_bind (U64.div_spec i (by decide : (2#u64 : Std.U64).val ≠ 0)); intro i1 hi1
  have hi1_le : i1.val ≤ 500000000 := by rw [hi1, hi, h1u64, h2u64]; omega
  have hbb : (500000000#u64 : Std.U64).val + i1.val ≤ U64.max := by
    rw [u64_max_val]; have : (500000000#u64).val = 500000000 := rfl; omega
  apply WP.spec_bind (U64.add_spec hbb); intro base_ppb hbase
  have hbase_le : base_ppb.val ≤ 1000000000 := by
    have : (500000000#u64).val = 500000000 := rfl; omega
  have hsteps_spec : (if d > 64#u64 then ok 64#u64 else ok d) ⦃ s => s.val ≤ 64 ⦄ := by
    split_ifs <;> rw [WP.spec_ok] <;> scalar_tac
  apply WP.spec_bind hsteps_spec; intro steps hsteps
  have hlp := ppb_pow_loop0_spec base_ppb PPB_SCALE steps 0#u64 hsteps (Nat.zero_le _) (by omega) hbase_le
  apply WP.spec_bind hlp; intro pow_b hpow_b
  simp only [lift, bind_ok]
  have hc1 : (UScalar.cast .U128 p_qw).val = p_qw.val := by scalar_tac
  have hc2 : (UScalar.cast .U128 pow_b).val = pow_b.val := by scalar_tac
  have hc3 : (UScalar.cast .U128 p_gen).val = p_gen.val := by scalar_tac
  have hc4 : (UScalar.cast .U128 p_spur).val = p_spur.val := by scalar_tac
  have hc5 : (UScalar.cast .U128 p_gauss_ppb).val = p_gauss_ppb.val := by scalar_tac
  have hc6 : (UScalar.cast .U128 delta_err_ppb).val = delta_err_ppb.val := by scalar_tac
  have hcps : (UScalar.cast .U128 PPB_SCALE).val = 1000000000 := by unfold PPB_SCALE; decide
  have ha1 : (UScalar.cast .U128 p_qw).val + (UScalar.cast .U128 pow_b).val ≤ U128.max := by rw [u128_max_val, hc1, hc2]; omega
  apply WP.spec_bind (U128.add_spec ha1); intro i4 hi4
  have ha2 : i4.val + (UScalar.cast .U128 p_gen).val ≤ U128.max := by rw [u128_max_val, hi4, hc1, hc2, hc3]; omega
  apply WP.spec_bind (U128.add_spec ha2); intro i6 hi6
  have ha3 : i6.val + (UScalar.cast .U128 p_spur).val ≤ U128.max := by rw [u128_max_val, hi6, hi4, hc1, hc2, hc3, hc4]; omega
  apply WP.spec_bind (U128.add_spec ha3); intro i8 hi8
  have ha4 : i8.val + (UScalar.cast .U128 p_gauss_ppb).val ≤ U128.max := by rw [u128_max_val, hi8, hi6, hi4, hc1, hc2, hc3, hc4, hc5]; omega
  apply WP.spec_bind (U128.add_spec ha4); intro i10 hi10
  have ha5 : i10.val + (UScalar.cast .U128 delta_err_ppb).val ≤ U128.max := by rw [u128_max_val, hi10, hi8, hi6, hi4, hc1, hc2, hc3, hc4, hc5, hc6]; omega
  apply WP.spec_bind (U128.add_spec ha5); intro total_fail htf
  by_cases hge : total_fail >= UScalar.cast .U128 PPB_SCALE
  · rw [ite_eq_left hge, WP.spec_ok]; exact Or.inr rfl
  · rw [ite_eq_right hge]
    have htf_lt : total_fail.val < 1000000000 := by scalar_tac
    have hcf : (UScalar.cast .U64 total_fail).val = total_fail.val := by
      have hc64 : (UScalar.cast .U64 total_fail).val = total_fail.val % 2 ^ 64 := by scalar_tac
      rw [hc64, Nat.mod_eq_of_lt (by omega)]
    have hsub : (UScalar.cast .U64 total_fail).val ≤ PPB_SCALE.val := by omega
    apply WP.spec_bind (U64.sub_spec hsub); intro i14 hi14
    rw [WP.spec_ok]
    exact Or.inl ⟨i14, rfl, by omega, by omega⟩

def acciaroT1ValidDomain (delta_gen d q_spur e_grh p_gauss delta_err : ℕ) : Prop :=
  1 ≤ delta_gen ∧ 1 ≤ d ∧ d ≤ 65536 ∧ 2 ≤ q_spur ∧
  e_grh < 1000000000 ∧ p_gauss < 1000000000 ∧ delta_err < 1000000000

theorem s5_acciaro_t1_p_batch_floor_ppb_spec
    (delta_gen d q_spur q_w e_grh_ppb p_gauss_ppb delta_err_ppb : Std.U64) :
    ∃ out, acciaro_t1_p_batch_floor_ppb delta_gen d q_spur q_w e_grh_ppb p_gauss_ppb delta_err_ppb = ok out ∧
      (acciaroT1ValidDomain delta_gen.val d.val q_spur.val e_grh_ppb.val p_gauss_ppb.val delta_err_ppb.val ↔ out.isSome = true) ∧
      (∀ p, out = some p → p.val ≤ 1000000000 ∧
        (0 < p.val → p.val + p_gauss_ppb.val + delta_err_ppb.val ≤ 1000000000)) := by
  refine wp_to_exists ?_
  unfold acciaro_t1_p_batch_floor_ppb
  have hmk := val_MAX_RANK_K
  have hps := val_PPB_SCALE
  by_cases h1 : delta_gen = 0#u64
  · rw [ite_eq_left h1, WP.spec_ok]; have : delta_gen.val = 0 := by rw [h1]; rfl
    exact ⟨⟨fun h => by unfold acciaroT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
  · rw [ite_eq_right h1]
    by_cases h2 : d = 0#u64
    · rw [ite_eq_left h2, WP.spec_ok]; have : d.val = 0 := by rw [h2]; rfl
      exact ⟨⟨fun h => by unfold acciaroT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
    · rw [ite_eq_right h2]
      by_cases h3 : d > MAX_RANK_K
      · rw [ite_eq_left h3, WP.spec_ok]; have : d.val > 65536 := by scalar_tac
        exact ⟨⟨fun h => by unfold acciaroT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
      · rw [ite_eq_right h3]
        by_cases h4 : q_spur < 2#u64
        · rw [ite_eq_left h4, WP.spec_ok]; have : q_spur.val < 2 := by scalar_tac
          exact ⟨⟨fun h => by unfold acciaroT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
        · rw [ite_eq_right h4]
          by_cases h5 : e_grh_ppb >= PPB_SCALE
          · rw [ite_eq_left h5, WP.spec_ok]; have : e_grh_ppb.val ≥ 1000000000 := by scalar_tac
            exact ⟨⟨fun h => by unfold acciaroT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
          · rw [ite_eq_right h5]
            by_cases h6 : p_gauss_ppb >= PPB_SCALE
            · rw [ite_eq_left h6, WP.spec_ok]; have : p_gauss_ppb.val ≥ 1000000000 := by scalar_tac
              exact ⟨⟨fun h => by unfold acciaroT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
            · rw [ite_eq_right h6]
              by_cases h7 : delta_err_ppb >= PPB_SCALE
              · rw [ite_eq_left h7, WP.spec_ok]; have : delta_err_ppb.val ≥ 1000000000 := by scalar_tac
                exact ⟨⟨fun h => by unfold acciaroT1ValidDomain at h; omega, fun h => by cases h⟩, fun _ h => by cases h⟩
              · rw [ite_eq_right h7]
                have hdg1 : 1 ≤ delta_gen.val := by have : delta_gen.val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h)); omega
                have hd1 : 1 ≤ d.val := by have : d.val ≠ 0 := fun h => h2 (UScalar.eq_of_val_eq (by simpa using h)); omega
                have hdle : d.val ≤ 65536 := by scalar_tac
                have hqs2 : 2 ≤ q_spur.val := by scalar_tac
                have he_lt : e_grh_ppb.val < 1000000000 := by scalar_tac
                have hpg_lt : p_gauss_ppb.val < 1000000000 := by scalar_tac
                have hde_lt : delta_err_ppb.val < 1000000000 := by scalar_tac
                have hdom : acciaroT1ValidDomain delta_gen.val d.val q_spur.val e_grh_ppb.val p_gauss_ppb.val delta_err_ppb.val :=
                  ⟨hdg1, hd1, hdle, hqs2, he_lt, hpg_lt, hde_lt⟩
                obtain ⟨o_gen, hgen_ok, hgen_none, hgen_le, _⟩ := s5_acciaro_zeta_p_gen_ub_ppb_spec delta_gen
                have ho_ne : o_gen ≠ none := fun h => by have := hgen_none.mpr h; omega
                rcases Option.ne_none_iff_exists'.mp ho_ne with ⟨p_gen, rfl⟩
                have hpgen_le : p_gen.val ≤ 1000000000 := hgen_le p_gen rfl
                rw [hgen_ok, bind_ok]; dsimp only
                have finish : ∀ {out : Option Std.U64} {p_qw p_spur : Std.U64},
                    ((∃ p, out = some p ∧ p.val ≤ 1000000000 ∧
                        p.val + p_qw.val + p_gen.val + p_spur.val + p_gauss_ppb.val + delta_err_ppb.val ≤ 1000000000) ∨
                      out = some 0#u64) →
                    (acciaroT1ValidDomain delta_gen.val d.val q_spur.val e_grh_ppb.val p_gauss_ppb.val delta_err_ppb.val ↔ out.isSome = true) ∧
                    (∀ p, out = some p → p.val ≤ 1000000000 ∧
                      (0 < p.val → p.val + p_gauss_ppb.val + delta_err_ppb.val ≤ 1000000000)) := by
                  intro out p_qw p_spur h
                  rcases h with ⟨p, rfl, hple, hsum⟩ | rfl
                  · exact ⟨⟨fun _ => rfl, fun _ => hdom⟩,
                      fun q hq => by have := Option.some.inj hq; subst this; exact ⟨hple, fun _ => by omega⟩⟩
                  · exact ⟨⟨fun _ => rfl, fun _ => hdom⟩,
                      fun q hq => by have := Option.some.inj hq; subst this; exact ⟨by decide, fun h0 => by have : (0#u64).val = 0 := rfl; omega⟩⟩
                have hdiv_pow2_k : ∀ {q : Std.U64} {k : Std.U64 → Result (Option Std.U64)} {Q : Option Std.U64 → Prop},
                    q.val < 30 →
                    (∀ r, r.val ≤ 1000000000 → k r ⦃ Q ⦄) →
                    (do
                      let pw ← acciaro_zeta_p_gen_ub_ppb_loop q 1#u64 0#u64
                      let i ← PPB_SCALE + pw
                      let i1 ← i - 1#u64
                      let r ← i1 / pw
                      k r) ⦃ Q ⦄ := by
                  intro q k Q hqlt hk
                  have hlp := pow2_u64_loop_spec q 1#u64 0#u64 (by omega) (Nat.zero_le _) (by decide)
                  apply WP.spec_bind hlp; intro pw hpw
                  have hpw_pos : 1 ≤ pw.val := by rw [hpw]; exact Nat.one_le_pow _ _ (by norm_num)
                  have hpw_le : pw.val ≤ 2 ^ 29 := by rw [hpw]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
                  have hab : PPB_SCALE.val + pw.val ≤ U64.max := by rw [u64_max_val, hps]; omega
                  apply WP.spec_bind (U64.add_spec hab); intro i hi
                  have h1u64 : (1#u64 : Std.U64).val = 1 := rfl
                  have hsb : (1#u64 : Std.U64).val ≤ i.val := by rw [h1u64]; omega
                  apply WP.spec_bind (U64.sub_spec hsb); intro i1 hi1
                  apply WP.spec_bind (U64.div_spec i1 (by omega : pw.val ≠ 0)); intro r hr
                  have hr_le : r.val ≤ 1000000000 := by
                    rw [hr, hi1.1, hi, hps, h1u64]
                    apply Nat.div_le_of_le_mul; omega
                  exact hk r hr_le
                by_cases hqs30 : q_spur >= 30#u64
                · rw [ite_eq_left hqs30]
                  by_cases hqw30 : q_w >= 30#u64
                  · rw [ite_eq_left hqw30]
                    exact WP.spec_mono (t1_tail_spec d e_grh_ppb p_gauss_ppb delta_err_ppb 1#u64 p_gen 1#u64 he_lt hpg_lt hde_lt (by decide) hpgen_le (by decide)) (fun _ h => finish h)
                  · rw [ite_eq_right hqw30]
                    by_cases hqw0 : q_w = 0#u64
                    · rw [ite_eq_left hqw0, t1_loop1_eq]
                      exact WP.spec_mono (t1_tail_spec d e_grh_ppb p_gauss_ppb delta_err_ppb PPB_SCALE p_gen 1#u64 he_lt hpg_lt hde_lt (by omega) hpgen_le (by decide)) (fun _ h => finish h)
                    · rw [ite_eq_right hqw0, t1_loop2_eq, t1_loop3_eq]
                      have hqwlt : q_w.val < 30 := by scalar_tac
                      exact hdiv_pow2_k hqwlt (fun p_qw hpqw =>
                        WP.spec_mono (t1_tail_spec d e_grh_ppb p_gauss_ppb delta_err_ppb p_qw p_gen 1#u64 he_lt hpg_lt hde_lt hpqw hpgen_le (by decide)) (fun _ h => finish h))
                · rw [ite_eq_right hqs30, t1_loop4_eq]
                  have hqslt : q_spur.val < 30 := by scalar_tac
                  refine hdiv_pow2_k hqslt (fun p_spur hpspur => ?_)
                  by_cases hqw30 : q_w >= 30#u64
                  · rw [ite_eq_left hqw30, t1_loop5_eq]
                    exact WP.spec_mono (t1_tail_spec d e_grh_ppb p_gauss_ppb delta_err_ppb 1#u64 p_gen p_spur he_lt hpg_lt hde_lt (by decide) hpgen_le hpspur) (fun _ h => finish h)
                  · rw [ite_eq_right hqw30]
                    by_cases hqw0 : q_w = 0#u64
                    · rw [ite_eq_left hqw0, t1_loop6_eq]
                      exact WP.spec_mono (t1_tail_spec d e_grh_ppb p_gauss_ppb delta_err_ppb PPB_SCALE p_gen p_spur he_lt hpg_lt hde_lt (by omega) hpgen_le hpspur) (fun _ h => finish h)
                    · rw [ite_eq_right hqw0, t1_loop7_eq, t1_loop8_eq]
                      have hqwlt : q_w.val < 30 := by scalar_tac
                      exact hdiv_pow2_k hqwlt (fun p_qw hpqw =>
                        WP.spec_mono (t1_tail_spec d e_grh_ppb p_gauss_ppb delta_err_ppb p_qw p_gen p_spur he_lt hpg_lt hde_lt hpqw hpgen_le hpspur) (fun _ h => finish h))

theorem s5_regev_legacy_p_batch_floor_ppb_iff (delta_err_ppb : Std.U64) :
    ∃ out, regev_legacy_p_batch_floor_ppb delta_err_ppb = ok out ∧
      (delta_err_ppb.val ≥ 250000000 ↔ out = none) ∧
      (delta_err_ppb.val < 250000000 → ∃ p, out = some p ∧ p.val = 250000000 - delta_err_ppb.val) := by
  refine wp_to_exists ?_
  unfold regev_legacy_p_batch_floor_ppb
  by_cases hge : delta_err_ppb >= 250000000#u64
  · rw [ite_eq_left hge, WP.spec_ok]
    have : delta_err_ppb.val ≥ 250000000 := by scalar_tac
    exact ⟨⟨fun _ => rfl, fun _ => this⟩, fun h => by omega⟩
  · rw [ite_eq_right hge]
    have hlt : delta_err_ppb.val < 250000000 := by scalar_tac
    have hsub : delta_err_ppb.val ≤ (250000000#u64 : Std.U64).val := by
      have : (250000000#u64).val = 250000000 := rfl; omega
    apply WP.spec_bind (U64.sub_spec hsub); intro i hi
    rw [WP.spec_ok]
    have : (250000000#u64).val = 250000000 := rfl
    exact ⟨⟨fun h => by omega, fun h => by cases h⟩, fun _ => ⟨i, rfl, by omega⟩⟩

end ForShor2.PrimalSlideBridge

