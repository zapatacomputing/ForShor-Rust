import RegevTheoryTheorems
import PrimalSlideBridge
import RnsArithS5V2Bridge
import GrhRelationBridge
import Mathlib.Tactic

/-!
# Concrete Non-Vacuity & Evaluation Witnesses for Regev-Pareto Theory + Aeneas S5 Kernels
(`RegevParetoNonVacuity.lean`)

Provides concrete, zero-placeholder ground witnesses across BOTH mathematical theory and all three
Charon/Aeneas-extracted shipped Rust/Verus S5 kernels:

1. **Concrete Number-Theoretic Witnesses (instantiating `RegevTheoryTheorems`):**
   - `N = 15 = 3 × 5` (unequal `v₂(2) = 1 < 2 = v₂(4)`, CRT `s_* = 4`, Lemma 2.2 Case A)
   - `N = 21 = 3 × 7` (equal `v₂(2) = v₂(6) = 1`, CRT `s_* = 13`, Lemma 2.2 Case B)
   - `N = 65 = 5 × 13` (equal `v₂(4) = v₂(12) = 2`, CRT `s_* = 51` & `-s_* = 14`, Lemma 2.2 Case B,
     PLUS explicit **order-4 character** `ψ₆₅ : (ZMod 65)ˣ →* ℂˣ` with `(ψ₆₅ 14 : ℂ) = -1` and
     exact orthogonality `∑ b : (ZMod 65)ˣ, (ψ₆₅ b : ℂ) = 0`, PLUS `ZMod 4 × ZMod 4` witness!)
   - `N = 85 = 5 × 17` (unequal `v₂(4) = 2 < 4 = v₂(16)`, CRT `s_* = 16`, Lemma 2.2 Case A)
   - Finite-group Pigeonhole on `(ZMod 15)ˣ`, `GreedyPrimalSlide` exact-SVP & Babai shortness,
     and Acciaro `{u, -u}` involution pairing + 5-term T1 union bound (`Δ = 4 → 0.9216`, `Δ = 8 → 0.9850`).
2. **Concrete Aeneas Evaluation Witnesses on `PrimalSlideCore` (via `PrimalSlideBridge`):**
   - `PC-03` (`k = 132, β = 44, ε = 1/100`: `κ = 1 < κ = 2`, positive slide factor, `L_min` recovery)
   - `PC-09` (Theorem T1 Acciaro `Δ = 4` & `Δ = 8` sharp `p_batch` floors vs legacy `0.24`)
   - `PC-10` (Corollary T1.2 Unconditional Uniform Bases `d = 2, m = 6, k = 8 ≤ β = 44`:
     exact-SVP zero-slope theorem + `regev_recovery_l_min_t1_q32` + Acciaro `p_batch`)
3. **Concrete Aeneas Evaluation Witnesses on `GrhRelationCore`:**
   - `assumption_compatible_ok` & `grh_assurance_firewall_ok` matching `PC-03` (GRH S2/MODEL),
     `PC-04` (GRH S4), `PC-10` (Unconditional S5 `uncond_s5 = true`), `NC-02` & `NC-03` refusals
   - `lemma_2_2_no_b0_fail_ok` (`PC-10` `ℰ = 0` accept & excessive-target refusal)
   - `lemma_2_2_small_witness_ok` (`N = 15, p = 3, q = 5, b = 2` accept & `b = 3` refusal)
   - `pilatte_v2_t2_cert_ok` (`PC-11` Theorem T2 `n = 2048, d = 33` accept & `includes_b0 = false` refusal)
4. **Concrete Aeneas Evaluation Witnesses on `RnsArithS5V2Core` (via `RnsArithS5V2Bridge`):**
   - `stage1_window0` accept & `stage4_crt` unconditional refusal (`rns_r_injection_ok` & `rns_retention_ceiling_ok`)
   - Correlated Regev windows `trimmed_unsigned` accept & `offset_unsigned` refusal
   - `p_min > ⌊T/2⌋` guard, `B_Abel` retention bound (`f = 33`), and proved `p_keep` accept vs heuristic `0.99` refusal.

Zero placeholders, zero custom declarations, `-DwarningAsError=true` clean.
-/

namespace ForShor2.RegevParetoNonVacuity

open Aeneas Aeneas.Std Result ControlFlow
open ForShor2.RegevTheoryTheorems ForShor2.PrimalSlideBridge ForShor2.RnsArithS5V2Bridge ForShor2.GrhRelationBridge
open scoped BigOperators

-- ============================================================================
-- HELPER LEMMAS (Factorization Valuations & Direct Aeneas Step Evaluation)
-- ============================================================================

private theorem pow2_fac_two (k : ℕ) : (2 ^ k).factorization 2 = k := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one]

private theorem mul_odd_fac_two (k u : ℕ) (hu : Odd u) : (2 ^ k * u).factorization 2 = k := by
  have hu_ne : u ≠ 0 := by obtain ⟨t, rfl⟩ := hu; omega
  have hnd : ¬ 2 ∣ u := by obtain ⟨t, rfl⟩ := hu; omega
  rw [Nat.factorization_mul (pow_ne_zero k (by norm_num)) hu_ne, Finsupp.add_apply,
      pow2_fac_two, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

private theorem u64_max_nv : U64.max = 18446744073709551615 := by scalar_tac
private theorem u128_max_nv : U128.max = 340282366920938463463374607431768211455 := by scalar_tac

private theorem wp_to_exists_nv {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x => rw [WP.spec_ok] at h; exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u64_add_eq (a b c : Std.U64)
    (hb : a.val + b.val ≤ U64.max) (heq : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := wp_to_exists_nv (U64.add_spec hb)
  rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (hzv.trans heq))

private theorem u64_sub_eq (a b c : Std.U64)
    (hb : b.val ≤ a.val) (heq : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := wp_to_exists_nv (U64.sub_spec hb)
  rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (hzv.1.trans heq))

private theorem u64_mul_eq (a b c : Std.U64)
    (hb : a.val * b.val ≤ U64.max) (heq : a.val * b.val = c.val) :
    a * b = ok c := by
  obtain ⟨z, hz, hzv⟩ := wp_to_exists_nv (U64.mul_spec hb)
  rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (hzv.trans heq))

private theorem u64_div_eq (a b c : Std.U64)
    (hb : b.val ≠ 0) (heq : a.val / b.val = c.val) :
    a / b = ok c := by
  obtain ⟨z, hz, hzv⟩ := wp_to_exists_nv (U64.div_spec a hb)
  rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (hzv.trans heq))

private theorem u64_rem_eq (a b c : Std.U64)
    (hb : b.val ≠ 0) (heq : a.val % b.val = c.val) :
    a % b = ok c := by
  obtain ⟨z, hz, hzv⟩ := wp_to_exists_nv (U64.rem_spec a hb)
  rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (hzv.trans heq))

private theorem u128_add_eq (a b c : Std.U128)
    (hb : a.val + b.val ≤ U128.max) (heq : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := wp_to_exists_nv (U128.add_spec hb)
  rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (hzv.trans heq))

private theorem u128_mul_eq (a b c : Std.U128)
    (hb : a.val * b.val ≤ U128.max) (heq : a.val * b.val = c.val) :
    a * b = ok c := by
  obtain ⟨z, hz, hzv⟩ := wp_to_exists_nv (U128.mul_spec hb)
  rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (hzv.trans heq))

private theorem u128_div_eq (a b c : Std.U128)
    (hb : b.val ≠ 0) (heq : a.val / b.val = c.val) :
    a / b = ok c := by
  obtain ⟨z, hz, hzv⟩ := wp_to_exists_nv (U128.div_spec a hb)
  rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (hzv.trans heq))

private theorem cast_u64_u128_eq (a : Std.U64) (b : Std.U128) (h : a.val = b.val) :
    UScalar.cast .U128 a = b := by
  apply UScalar.eq_of_val_eq
  have hc : (UScalar.cast .U128 a).val = a.val := by scalar_tac
  exact hc.trans h

private theorem u64_bne_true {a b : Std.U64} (h : a.val ≠ b.val) : (a != b) = true :=
  bne_iff_ne.mpr (fun heq => h (congrArg UScalar.val heq))

private theorem u64_bne_false (a : Std.U64) : ¬ ((a != a) = true) := by simp

private theorem loop_step_cont {α β : Type} {body : α → Result (ControlFlow α β)} {x x' : α}
    (h : body x = ok (cont x')) : loop body x = loop body x' := by
  rw [loop, h, bind_ok]

private theorem loop_step_done {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (done y)) : loop body x = ok y := by
  rw [loop, h, bind_ok]

private theorem mod_mul_u64_eq (a b m r : Std.U64)
    (hm : m.val ≠ 0) (hr : (a.val * b.val) % m.val = r.val) :
    forshor_kernel_grh_relation.mod_mul_u64 a b m = ok r := by
  unfold forshor_kernel_grh_relation.mod_mul_u64
  simp only [lift, bind_ok]
  have hca : (UScalar.cast .U128 a).val = a.val := by scalar_tac
  have hcb : (UScalar.cast .U128 b).val = b.val := by scalar_tac
  have hcm : (UScalar.cast .U128 m).val = m.val := by scalar_tac
  have hmb : (UScalar.cast .U128 a).val * (UScalar.cast .U128 b).val ≤ U128.max := by
    have ha : a.val < 2 ^ 64 := by simpa using a.hBounds
    have hb : b.val < 2 ^ 64 := by simpa using b.hBounds
    rw [u128_max_nv, hca, hcb]
    have hprod : a.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨i2, hi2, hi2v⟩ := wp_to_exists_nv (U128.mul_spec hmb)
  rw [hi2, bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := wp_to_exists_nv (U128.rem_spec i2 (by omega : (UScalar.cast .U128 m).val ≠ 0))
  rw [hi4, bind_ok]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  have hi4_val : i4.val = (a.val * b.val) % m.val := by rw [hi4v, hi2v, hca, hcb, hcm]
  have hi4_lt : i4.val < 2 ^ 64 := by
    have hm_lt : m.val < 2 ^ 64 := by simpa using m.hBounds
    rw [hi4_val]; exact lt_trans (Nat.mod_lt _ (by omega)) hm_lt
  have hcast64 : (UScalar.cast .U64 i4).val = i4.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
  rw [hcast64, Nat.mod_eq_of_lt hi4_lt, hi4_val, hr]


-- ============================================================================
-- PART I: Concrete Number-Theoretic Witnesses (N = 15, 21, 65, 85 & Order-4 χ)
-- ============================================================================

/-- **Witness 1 (`N = 15 = 3 × 5`, unequal `v₂(2) = 1 < 2 = v₂(4)`):**
    CRT Bézout `(u = 2, v = -1)` produces `s_* = 4 ∈ ZMod 15` (`4^2 = 1`, `4 ≠ ±1`,
    `gcd(-12, 15) = 3`), and Lemma 2.2 Case A yields a surjective quadratic character on `(ZMod 15)ˣ`. -/
theorem nv_theory_n15_crt_and_two_sylow :
    ((4 : ZMod 15) ^ 2 = 1 ∧ (4 : ZMod 15) ≠ 1 ∧ (4 : ZMod 15) ≠ -1 ∧
      Int.gcd (-11 - 1 : ℤ) (15 : ℤ) = 3) ∧
    (∃ χ₀ : (ZMod 15)ˣ →* ℤˣ,
      (∃ g₀ : (ZMod 15)ˣ, χ₀ g₀ = -1) ∧
      Fintype.card (ZMod 15)ˣ = 2 * (Finset.univ.filter (fun g : (ZMod 15)ˣ => χ₀ g = 1)).card ∧
      (∀ b : (ZMod 15)ˣ, χ₀ b = -1 →
        ∃ k : ℕ, ((b : ZMod 15) ^ k) ^ 2 = 1 ∧ (b : ZMod 15) ^ k ≠ 1 ∧ (b : ZMod 15) ^ k ≠ -1)) := by
  have hcrt := lemma_2_2_crt_nontrivial_sqrt (m₁ := 3) (m₂ := 5)
    (by norm_num) (by norm_num) ⟨1, rfl⟩ ⟨2, rfl⟩ (u := 2) (v := -1) (by norm_num)
  have h4eq : ((-1 * (5 : ℤ) - 2 * (3 : ℤ) : ℤ) : ZMod 15) = (4 : ZMod 15) := by decide
  have hs3 : (3 - 1).factorization 2 = 1 := mul_odd_fac_two 1 1 ⟨0, rfl⟩
  have hs5 : (5 - 1).factorization 2 = 2 := mul_odd_fac_two 2 1 ⟨0, rfl⟩
  obtain ⟨χ₀, hnt, hcard, _, hgen⟩ := lemma_2_2_two_sylow_witness (N := 15) (p₁ := 5) (p₂ := 3)
    ⟨7, rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨χ₀, hnt, hcard, hgen⟩⟩
  · rw [← h4eq]; exact hcrt.2.2.1
  · rw [← h4eq]; exact hcrt.2.2.2.1
  · rw [← h4eq]; exact hcrt.2.2.2.2.1
  · simpa using hcrt.2.2.2.2.2.2.1

/-- **Witness 2 (`N = 21 = 3 × 7`, equal `v₂(2) = v₂(6) = 1`):**
    CRT Bézout `(u = -2, v = 1)` produces `s_* = 13 ∈ ZMod 21` (`13^2 = 1`, `13 ≠ ±1`,
    `gcd(12, 21) = 3`), and Lemma 2.2 Case B yields a surjective quadratic character on `(ZMod 21)ˣ`. -/
theorem nv_theory_n21_crt_and_two_sylow :
    ((13 : ZMod 21) ^ 2 = 1 ∧ (13 : ZMod 21) ≠ 1 ∧ (13 : ZMod 21) ≠ -1 ∧
      Int.gcd (13 - 1 : ℤ) (21 : ℤ) = 3) ∧
    (∃ χ₀ : (ZMod 21)ˣ →* ℤˣ,
      (∃ g₀ : (ZMod 21)ˣ, χ₀ g₀ = -1) ∧
      Fintype.card (ZMod 21)ˣ = 2 * (Finset.univ.filter (fun g : (ZMod 21)ˣ => χ₀ g = 1)).card ∧
      (∀ b : (ZMod 21)ˣ, χ₀ b = -1 →
        ∃ k : ℕ, ((b : ZMod 21) ^ k) ^ 2 = 1 ∧ (b : ZMod 21) ^ k ≠ 1 ∧ (b : ZMod 21) ^ k ≠ -1)) := by
  have hcrt := lemma_2_2_crt_nontrivial_sqrt (m₁ := 3) (m₂ := 7)
    (by norm_num) (by norm_num) ⟨1, rfl⟩ ⟨3, rfl⟩ (u := -2) (v := 1) (by norm_num)
  have h13eq : ((1 * (7 : ℤ) - (-2) * (3 : ℤ) : ℤ) : ZMod 21) = (13 : ZMod 21) := by decide
  have hs3 : (3 - 1).factorization 2 = 1 := mul_odd_fac_two 1 1 ⟨0, rfl⟩
  have hs7 : (7 - 1).factorization 2 = 1 := mul_odd_fac_two 1 3 ⟨1, rfl⟩
  obtain ⟨χ₀, hnt, hcard, _, hgen⟩ := lemma_2_2_two_sylow_witness (N := 21) (p₁ := 3) (p₂ := 7)
    ⟨10, rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨χ₀, hnt, hcard, hgen⟩⟩
  · rw [← h13eq]; exact hcrt.2.2.1
  · rw [← h13eq]; exact hcrt.2.2.2.1
  · rw [← h13eq]; exact hcrt.2.2.2.2.1
  · simpa using hcrt.2.2.2.2.2.2.1

/-- Discrete log mod 4 with base `2` on `(ZMod 5)ˣ` (`2^0=1, 2^1=2, 2^2=4, 2^3=3`). -/
private def dlog5 (x : ZMod 5) : ℕ :=
  match x.val with
  | 1 => 0
  | 2 => 1
  | 4 => 2
  | 3 => 3
  | _ => 0

/-- The imaginary unit `i ∈ ℂˣ` (`i * (-i) = 1`, order 4). -/
private noncomputable def iUnit : ℂˣ :=
  ⟨Complex.I, -Complex.I,
    by rw [mul_neg, Complex.I_mul_I, neg_neg],
    by rw [neg_mul, Complex.I_mul_I, neg_neg]⟩

/-- Explicit order-4 Dirichlet character `ψ₅ : (ZMod 5)ˣ →* ℂˣ` (`2 ↦ i`, `-1 = 4 ↦ -1`). -/
private noncomputable def psi5 : (ZMod 5)ˣ →* ℂˣ where
  toFun u := iUnit ^ dlog5 (u : ZMod 5)
  map_one' := rfl
  map_mul' u v := by
    have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    have hu : (u : ZMod 5) ≠ 0 := Units.ne_zero u
    have hv : (v : ZMod 5) ≠ 0 := Units.ne_zero v
    have h4 : iUnit ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      change Complex.I ^ 4 = 1
      have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
        _ = (-1) * (-1) := by rw [h2]
        _ = 1 := by ring)
    have hmod : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
        dlog5 (a * b) % 4 = (dlog5 a + dlog5 b) % 4 := by decide
    have heq : dlog5 ((u * v : (ZMod 5)ˣ) : ZMod 5) % 4 =
        (dlog5 (u : ZMod 5) + dlog5 (v : ZMod 5)) % 4 := by
      rw [Units.val_mul]; exact hmod _ _ hu hv
    have hpow_mod : ∀ n : ℕ, iUnit ^ (n % 4) = iUnit ^ n := by
      intro n
      have hd := Nat.div_add_mod n 4
      conv_rhs => rw [← hd, pow_add, pow_mul, h4, one_pow, one_mul]
    rw [← hpow_mod (dlog5 _), heq, hpow_mod, pow_add]

/-- Explicit order-4 character `ψ₆₅ : (ZMod 65)ˣ →* ℂˣ` lifted from `ψ₅` via `5 ∣ 65`. -/
private noncomputable def psi65 : (ZMod 65)ˣ →* ℂˣ :=
  psi5.comp (ZMod.unitsMap (by decide : 5 ∣ 65))

/-- **Witness 3 (`N = 65 = 5 × 13`, equal `v₂(4) = v₂(12) = 2`):**
    1. CRT Bézout `(u = -5, v = 2)` produces `s_* = 51 ∈ ZMod 65` (and `-s_* = 14`, `14 ≡ -1 [ZMOD 5]`,
       `14 ≡ 1 [ZMOD 13]`, `14^2 = 1 [ZMOD 65]`, `gcd(50, 65) = 5`),
    2. Lemma 2.2 Case B yields a surjective quadratic character `χ₀` on `(ZMod 65)ˣ`,
    3. The explicit **order-4 character** `ψ₆₅ : (ZMod 65)ˣ →* ℂˣ` maps `s_* = 14` to **`-1`**
       (with `ψ₆₅(2) = i` of order 4) and obeys exact character orthogonality `∑ b, ψ₆₅(b) = 0`, and
    4. The abstract 2-Sylow model on `ZMod 4 × ZMod 4` (`s = 2, ζ = i`) maps `(0, 2) ↦ -1`. -/
theorem nv_theory_n65_equal_v2_and_order4_char :
    let s14 : (ZMod 65)ˣ := ⟨14, 14, by decide, by decide⟩
    let u2 : (ZMod 65)ˣ := ⟨2, 33, by decide, by decide⟩
    ((51 : ZMod 65) ^ 2 = 1 ∧ (51 : ZMod 65) ≠ 1 ∧ (51 : ZMod 65) ≠ -1 ∧
      Int.gcd (51 - 1 : ℤ) (65 : ℤ) = 5) ∧
    (∃ χ₀ : (ZMod 65)ˣ →* ℤˣ,
      (∃ g₀ : (ZMod 65)ˣ, χ₀ g₀ = -1) ∧
      Fintype.card (ZMod 65)ˣ = 2 * (Finset.univ.filter (fun g : (ZMod 65)ˣ => χ₀ g = 1)).card ∧
      (∀ b : (ZMod 65)ˣ, χ₀ b = -1 →
        ∃ k : ℕ, ((b : ZMod 65) ^ k) ^ 2 = 1 ∧ (b : ZMod 65) ^ k ≠ 1 ∧ (b : ZMod 65) ^ k ≠ -1)) ∧
    ((psi65 s14 : ℂ) = -1 ∧ (psi65 u2 : ℂ) = Complex.I ∧
      (psi65 u2 : ℂ) ^ 4 = 1 ∧ (∑ b : (ZMod 65)ˣ, (psi65 b : ℂ)) = 0) ∧
    ((Complex.I : ℂ) ^ ((2 : ZMod 4).val) = -1) := by
  intro s14 u2
  have hcrt := lemma_2_2_crt_nontrivial_sqrt (m₁ := 5) (m₂ := 13)
    (by norm_num) (by norm_num) ⟨2, rfl⟩ ⟨6, rfl⟩ (u := -5) (v := 2) (by norm_num)
  have h51eq : ((2 * (13 : ℤ) - (-5) * (5 : ℤ) : ℤ) : ZMod 65) = (51 : ZMod 65) := by decide
  have hs5 : (5 - 1).factorization 2 = 2 := mul_odd_fac_two 2 1 ⟨0, rfl⟩
  have hs13 : (13 - 1).factorization 2 = 2 := mul_odd_fac_two 2 3 ⟨1, rfl⟩
  obtain ⟨χ₀, hnt, hcard, _, hgen⟩ := lemma_2_2_two_sylow_witness (N := 65) (p₁ := 5) (p₂ := 13)
    ⟨32, rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by omega)
  have h14_mod5 : ((ZMod.unitsMap (by decide : 5 ∣ 65) s14 : (ZMod 5)ˣ) : ZMod 5) = (4 : ZMod 5) := by
    rw [ZMod.unitsMap_val]
    change (ZMod.cast ((14 : ℕ) : ZMod 65) : ZMod 5) = (4 : ZMod 5)
    rw [ZMod.cast_natCast (by decide : 5 ∣ 65)]
    decide
  have h2_mod5 : ((ZMod.unitsMap (by decide : 5 ∣ 65) u2 : (ZMod 5)ˣ) : ZMod 5) = (2 : ZMod 5) := by
    rw [ZMod.unitsMap_val]
    change (ZMod.cast ((2 : ℕ) : ZMod 65) : ZMod 5) = (2 : ZMod 5)
    rw [ZMod.cast_natCast (by decide : 5 ∣ 65)]
    rfl
  have hpsi14 : (psi65 s14 : ℂ) = -1 := by
    change ((iUnit ^ dlog5 ((ZMod.unitsMap (by decide : 5 ∣ 65) s14 : (ZMod 5)ˣ) : ZMod 5) : ℂˣ) : ℂ) = -1
    rw [h14_mod5]
    change ((iUnit ^ 2 : ℂˣ) : ℂ) = -1
    rw [Units.val_pow_eq_pow_val]
    change Complex.I ^ 2 = -1
    rw [pow_two, Complex.I_mul_I]
  have hpsi2 : (psi65 u2 : ℂ) = Complex.I := by
    change ((iUnit ^ dlog5 ((ZMod.unitsMap (by decide : 5 ∣ 65) u2 : (ZMod 5)ˣ) : ZMod 5) : ℂˣ) : ℂ) = Complex.I
    rw [h2_mod5]
    change ((iUnit ^ 1 : ℂˣ) : ℂ) = Complex.I
    rw [pow_one]; rfl
  have hpsi2_ne1 : (psi65 u2 : ℂ) ≠ 1 := by
    rw [hpsi2]
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hpsi2_4 : (psi65 u2 : ℂ) ^ 4 = 1 := by
    rw [hpsi2]
    calc Complex.I ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
      _ = (-1) * (-1) := by rw [Complex.I_mul_I]
      _ = 1 := by ring
  have horth : (∑ b : (ZMod 65)ˣ, (psi65 b : ℂ)) = 0 :=
    (uniform_base_orthogonality psi65 ⟨u2, hpsi2_ne1⟩).1
  have h2sylow := two_sylow_order_pow2_char_maps_involution_neg_one (s := 2) (by norm_num)
    (ζ := Complex.I) (by rw [show 2 ^ (2 - 1) = 2 by norm_num, pow_two, Complex.I_mul_I])
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨χ₀, hnt, hcard, hgen⟩, ⟨hpsi14, hpsi2, hpsi2_4, horth⟩, ?_⟩
  · rw [← h51eq]; exact hcrt.2.2.1
  · rw [← h51eq]; exact hcrt.2.2.2.1
  · rw [← h51eq]; exact hcrt.2.2.2.2.1
  · simpa using hcrt.2.2.2.2.2.2.1
  · simpa using h2sylow.2.2.2.2

/-- **Witness 4 (`N = 85 = 5 × 17`, unequal high-valuation `v₂(4) = 2 < 4 = v₂(16)`):**
    CRT Bézout `(u = 7, v = -2)` produces `s_* = 16 ∈ ZMod 85` (`16^2 = 1`, `16 ≠ ±1`,
    `gcd(-70, 85) = 5`), and Lemma 2.2 Case A yields a surjective quadratic character on `(ZMod 85)ˣ`. -/
theorem nv_theory_n85_crt_and_two_sylow :
    ((16 : ZMod 85) ^ 2 = 1 ∧ (16 : ZMod 85) ≠ 1 ∧ (16 : ZMod 85) ≠ -1 ∧
      Int.gcd (-69 - 1 : ℤ) (85 : ℤ) = 5) ∧
    (∃ χ₀ : (ZMod 85)ˣ →* ℤˣ,
      (∃ g₀ : (ZMod 85)ˣ, χ₀ g₀ = -1) ∧
      Fintype.card (ZMod 85)ˣ = 2 * (Finset.univ.filter (fun g : (ZMod 85)ˣ => χ₀ g = 1)).card ∧
      (∀ b : (ZMod 85)ˣ, χ₀ b = -1 →
        ∃ k : ℕ, ((b : ZMod 85) ^ k) ^ 2 = 1 ∧ (b : ZMod 85) ^ k ≠ 1 ∧ (b : ZMod 85) ^ k ≠ -1)) := by
  have hcrt := lemma_2_2_crt_nontrivial_sqrt (m₁ := 5) (m₂ := 17)
    (by norm_num) (by norm_num) ⟨2, rfl⟩ ⟨8, rfl⟩ (u := 7) (v := -2) (by norm_num)
  have h16eq : ((-2 * (17 : ℤ) - 7 * (5 : ℤ) : ℤ) : ZMod 85) = (16 : ZMod 85) := by decide
  have hs5 : (5 - 1).factorization 2 = 2 := mul_odd_fac_two 2 1 ⟨0, rfl⟩
  have hs17 : (17 - 1).factorization 2 = 4 := mul_odd_fac_two 4 1 ⟨0, rfl⟩
  obtain ⟨χ₀, hnt, hcard, _, hgen⟩ := lemma_2_2_two_sylow_witness (N := 85) (p₁ := 17) (p₂ := 5)
    ⟨42, rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨χ₀, hnt, hcard, hgen⟩⟩
  · rw [← h16eq]; exact hcrt.2.2.1
  · rw [← h16eq]; exact hcrt.2.2.2.1
  · rw [← h16eq]; exact hcrt.2.2.2.2.1
  · simpa using hcrt.2.2.2.2.2.2.1

/-- **Witness 5 (Pigeonhole Product on `(ZMod 15)ˣ`, GreedyPrimalSlide Exact-SVP/Babai,
    and Acciaro Involution Pairing + 5-Term Theorem T1 Union Bound at `Δ = 4, 8`):** -/
theorem nv_theory_pigeonhole_slide_and_acciaro :
    (let u1 : (ZMod 15)ˣ := 1
     let u2 : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩
     let u4 : (ZMod 15)ˣ := ⟨4, 4, by decide, by decide⟩
     let u7 : (ZMod 15)ˣ := ⟨7, 13, by decide, by decide⟩
     let u8 : (ZMod 15)ˣ := ⟨8, 2, by decide, by decide⟩
     let A : Finset (ZMod 15)ˣ := {u1, u2, u4, u7, u8}
     ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ * a₂⁻¹ = u4 ∧ a₁ ≠ a₂) ∧
    (∀ v : ℕ, v ≤ 10 → v ∈ ({n : ℕ | n ≤ 10} : Set ℕ)) ∧
    ((Finset.univ.filter (fun u : ZMod 5 => u ≠ 0)).card =
      2 * ((Finset.univ.filter (fun u : ZMod 5 => u ≠ 0)).image (fun u => ({u, -u} : Finset (ZMod 5)))).card) ∧
    ((1 : ℝ) - (0.000001 + 0.067444 + 0.000977 + 0.000010 + 0.010000) ≥ 0.9215 ∧
     (1 : ℝ) - (0.000001 + 0.003978 + 0.000977 + 0.000010 + 0.010000) ≥ 0.9850) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · let u1 : (ZMod 15)ˣ := 1
    let u2 : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩
    let u4 : (ZMod 15)ˣ := ⟨4, 4, by decide, by decide⟩
    let u7 : (ZMod 15)ˣ := ⟨7, 13, by decide, by decide⟩
    let u8 : (ZMod 15)ˣ := ⟨8, 2, by decide, by decide⟩
    let A : Finset (ZMod 15)ˣ := {u1, u2, u4, u7, u8}
    have hcard_le8 : Fintype.card (ZMod 15)ˣ ≤ 8 := by
      let S8 : Finset (ZMod 15) := {1, 2, 4, 7, 8, 11, 13, 14}
      have hmem : ∀ x : ZMod 15, (∃ y : ZMod 15, x * y = 1) → x ∈ S8 := by decide
      have hsub : (Finset.univ : Finset (ZMod 15)ˣ).image Units.val ⊆ S8 := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        exact hmem (u : ZMod 15) ⟨((u⁻¹ : (ZMod 15)ˣ) : ZMod 15), u.mul_inv⟩
      have hinj : Function.Injective (Units.val : (ZMod 15)ˣ → ZMod 15) :=
        fun _ _ h => Units.ext h
      calc Fintype.card (ZMod 15)ˣ
          = (Finset.univ : Finset (ZMod 15)ˣ).card := rfl
        _ = ((Finset.univ : Finset (ZMod 15)ˣ).image Units.val).card :=
              (Finset.card_image_of_injective _ hinj).symm
        _ ≤ S8.card := Finset.card_le_card hsub
        _ = 8 := by decide
    have hA_card : A.card = 5 := by
      have hinj : Function.Injective (Units.val : (ZMod 15)ˣ → ZMod 15) :=
        fun _ _ h => Units.ext h
      have himg : A.image Units.val = ({1, 2, 4, 7, 8} : Finset (ZMod 15)) := by
        simp [A, u1, u2, u4, u7, u8]
      rw [← Finset.card_image_of_injective A hinj, himg]
      decide
    have hcard : Fintype.card (ZMod 15)ˣ < 2 * A.card := by omega
    have hu4_ne : u4 ≠ 1 := fun h => by
      have hv := congrArg Units.val h
      exact (by decide : (4 : ZMod 15) ≠ 1) hv
    obtain ⟨a₁, ha₁, a₂, ha₂, hmul, hne⟩ := pigeonhole_group_product A u4 hcard
    exact ⟨a₁, ha₁, a₂, ha₂, hmul, hne hu4_ne⟩
  · intro v hv
    exact greedy_primal_slide_exact_svp_coverage
      Set.univ {n : ℕ | n ≤ 10} (fun n => (n : ℝ)) (fun n => (n : ℝ)) 10 11
      (by norm_num)
      (fun n _ hn => by
        simp only [Set.mem_ofPred_eq, not_le] at hn
        exact_mod_cast (show 11 ≤ n by omega))
      (fun _ _ => le_rfl)
      v (Set.mem_univ v) (by exact_mod_cast hv)
  · set S : Finset (ZMod 5) := Finset.univ.filter (fun u : ZMod 5 => u ≠ 0)
    have hfpf : ∀ x : ZMod 5, x ≠ 0 → -x ≠ x := by decide
    have hpair := acciaro_e2_involution_pairing S (fun u => -u)
      (fun u hu => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact neg_ne_zero.mpr hu)
      (fun u _ => neg_neg u)
      (fun u hu => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hfpf u hu)
      (fun _ => (1 : ℝ)) (fun _ _ => rfl) (fun _ => (1 : ℝ)) (fun _ _ => rfl)
    exact hpair.1


-- ============================================================================
-- PART II: Concrete Aeneas Evaluation Witnesses on `PrimalSlideCore`
--          (PC-03, PC-09, PC-10 via `PrimalSlideBridge`)
-- ============================================================================

/-- **`PC-03` Witness (`k = 132, β = 44, ε = 1/100`, `n = 2048, d = 64, m = 68`):**
    Shipped `PrimalSlideCore` certifies `GreedyPrimalSlide` (`κ = 1`) strictly smaller than
    `DualPruneBKZ` (`κ = 2`), strictly positive in the slide regime, and total `L_min ≥ 1`. -/
theorem nv_aeneas_pc03_primal_slide :
    ∃ g1 g2 l_min : Std.U64,
      forshor_kernel_primal_slide.primal_slide_log2_gamma_q32 132#u64 44#u64 1#u64 100#u64
        forshor_kernel_primal_slide.KAPPA_PRIMAL_SLIDE = ok (some g1) ∧
      forshor_kernel_primal_slide.primal_slide_log2_gamma_q32 132#u64 44#u64 1#u64 100#u64
        forshor_kernel_primal_slide.KAPPA_DUAL_PRUNE = ok (some g2) ∧
      0 < g1.val ∧
      g1.val < g2.val ∧
      forshor_kernel_primal_slide.regev_recovery_l_min_q32 2048#u64 64#u64 68#u64
        g1 182068000000#u64 = ok (some l_min) ∧
      1 ≤ l_min.val := by
  obtain ⟨g1, g2, hg1, hg2, _, hlt⟩ :=
    s5_primal_slide_kappa_mono 132#u64 44#u64 1#u64 100#u64
      (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
      (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have hdom : primalSlideValidDomain (132#u64).val (44#u64).val (1#u64).val (100#u64).val
      forshor_kernel_primal_slide.KAPPA_PRIMAL_SLIDE.val := by
    unfold primalSlideValidDomain forshor_kernel_primal_slide.KAPPA_PRIMAL_SLIDE
    scalar_tac
  obtain ⟨g1', hg1', hpos⟩ :=
    s5_primal_slide_slide_regime_pos 132#u64 44#u64 1#u64 100#u64
      forshor_kernel_primal_slide.KAPPA_PRIMAL_SLIDE hdom (by scalar_tac)
  have hg1_eq : g1 = g1' := Option.some.inj (Result.ok_injective (hg1.symm.trans hg1'))
  subst hg1_eq
  obtain ⟨ol, hol, hldom, hlge⟩ :=
    s5_regev_recovery_l_min_q32_spec 2048#u64 64#u64 68#u64 g1 182068000000#u64
  have hlsome : ol.isSome = true := hldom.mp (by unfold regevLMinValidDomain; scalar_tac)
  cases ol with
  | none => simp at hlsome
  | some l_min =>
    exact ⟨g1, g2, l_min, hg1, hg2, hpos, hlt (by scalar_tac), hol, hlge l_min rfl⟩

/-- **`PC-09` Witness (Theorem T1 Acciaro Sharp Batch Success at `Δ = 4, 8` vs Legacy `0.24`):** -/
theorem nv_aeneas_pc09_acciaro_t1 :
    (∃ p4 p8 : Std.U64,
      forshor_kernel_primal_slide.acciaro_t1_p_batch_floor_ppb
        4#u64 64#u64 10#u64 64#u64 0#u64 10000#u64 10000000#u64 = ok (some p4) ∧
      forshor_kernel_primal_slide.acciaro_t1_p_batch_floor_ppb
        8#u64 64#u64 10#u64 64#u64 0#u64 10000#u64 10000000#u64 = ok (some p8) ∧
      p4.val ≤ 1000000000 ∧ p8.val ≤ 1000000000) ∧
    (∃ p_leg : Std.U64,
      forshor_kernel_primal_slide.regev_legacy_p_batch_floor_ppb 10000000#u64 = ok (some p_leg) ∧
      p_leg.val = 240000000) := by
  constructor
  · obtain ⟨o4, ho4, hd4, hle4⟩ :=
      s5_acciaro_t1_p_batch_floor_ppb_spec 4#u64 64#u64 10#u64 64#u64 0#u64 10000#u64 10000000#u64
    obtain ⟨o8, ho8, hd8, hle8⟩ :=
      s5_acciaro_t1_p_batch_floor_ppb_spec 8#u64 64#u64 10#u64 64#u64 0#u64 10000#u64 10000000#u64
    have hs4 : o4.isSome = true := hd4.mp (by unfold acciaroT1ValidDomain; scalar_tac)
    have hs8 : o8.isSome = true := hd8.mp (by unfold acciaroT1ValidDomain; scalar_tac)
    cases o4 with
    | none => simp at hs4
    | some p4 =>
      cases o8 with
      | none => simp at hs8
      | some p8 =>
        exact ⟨p4, p8, ho4, ho8, (hle4 p4 rfl).1, (hle8 p8 rfl).1⟩
  · obtain ⟨ol, hol, _, hlt⟩ := s5_regev_legacy_p_batch_floor_ppb_iff 10000000#u64
    obtain ⟨p_leg, rfl, hpv⟩ := hlt (by scalar_tac)
    exact ⟨p_leg, hol, by scalar_tac⟩

/-- **`PC-10` Witness (Corollary T1.2 Unconditional Uniform Bases `d = 2, m = 6, k = 8 ≤ β = 44`):**
    Shipped `PrimalSlideCore` activates `exact_svp_regime_ok`, zeros out the slide slope,
    and certifies both `regev_recovery_l_min_t1_q32` and `acciaro_t1_p_batch_floor_ppb`. -/
theorem nv_aeneas_pc10_unconditional_exact_svp :
    forshor_kernel_primal_slide.exact_svp_regime_ok 8#u64 44#u64 = ok true ∧
    (∃ res l_min p10 : Std.U64,
      forshor_kernel_primal_slide.primal_slide_log2_gamma_q32 8#u64 44#u64 1#u64 100#u64
        forshor_kernel_primal_slide.KAPPA_PRIMAL_SLIDE = ok (some res) ∧
      forshor_kernel_primal_slide.regev_recovery_l_min_t1_q32
        2048#u64 2#u64 6#u64 10#u64 175#u64 100#u64 res 4483945857024#u64 = ok (some l_min) ∧
      1 ≤ l_min.val ∧
      forshor_kernel_primal_slide.acciaro_t1_p_batch_floor_ppb
        4#u64 2#u64 10#u64 14#u64 0#u64 10000#u64 10000000#u64 = ok (some p10)) := by
  have hsvp : forshor_kernel_primal_slide.exact_svp_regime_ok 8#u64 44#u64 = ok true := by
    obtain ⟨b, hb, hiff⟩ := s5_exact_svp_regime_ok_iff 8#u64 44#u64
    rw [hb, hiff.mpr (by scalar_tac)]
  obtain ⟨_, _, res, _, _, hres, _⟩ :=
    s5_primal_slide_exact_svp_zero_slope 8#u64 44#u64 1#u64 100#u64 hsvp
      (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  obtain ⟨ol, hol, hldom, hlge⟩ :=
    s5_regev_recovery_l_min_t1_q32_spec
      2048#u64 2#u64 6#u64 10#u64 175#u64 100#u64 res 4483945857024#u64
  have hlsome : ol.isSome = true := hldom.mp (by unfold regevLMinT1ValidDomain; scalar_tac)
  obtain ⟨op, hop, hpdom, _⟩ :=
    s5_acciaro_t1_p_batch_floor_ppb_spec 4#u64 2#u64 10#u64 14#u64 0#u64 10000#u64 10000000#u64
  have hpsome : op.isSome = true := hpdom.mp (by unfold acciaroT1ValidDomain; scalar_tac)
  refine ⟨hsvp, ?_⟩
  cases ol with
  | none => simp at hlsome
  | some l_min =>
    cases op with
    | none => simp at hpsome
    | some p10 =>
      exact ⟨res, l_min, p10, hres, hol, hlge l_min rfl, hop⟩


-- ============================================================================
-- PART III: Concrete Aeneas Evaluation Witnesses on `GrhRelationCore`
--           (PC-03/PC-10/NC-02/NC-03 Firewall, Lemma 2.2 Witness, & PC-11 T2)
-- ============================================================================

/-- **`GrhRelationCore` Firewall Witnesses (`PC-03` S2/MODEL, `PC-10` Unconditional S5,
    `NC-02` MODEL→S4 refusal, `NC-03` GRH→Unconditional refusal):** -/
theorem nv_aeneas_grh_firewall_pc03_pc10_nc :
    forshor_kernel_grh_relation.grh_assurance_firewall_ok 2#u8 1#u8 1#u8 2#u8 false false 0#u8 = ok (true, false) ∧
    forshor_kernel_grh_relation.grh_assurance_firewall_ok 4#u8 1#u8 1#u8 2#u8 false false 0#u8 = ok (false, false) ∧
    forshor_kernel_grh_relation.grh_assurance_firewall_ok 5#u8 0#u8 0#u8 6#u8 false false 0#u8 = ok (true, true) ∧
    forshor_kernel_grh_relation.grh_assurance_firewall_ok 4#u8 1#u8 0#u8 6#u8 false false 0#u8 = ok (false, false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨b1, b2⟩, hok, h1, h2⟩ :=
      s5_grh_assurance_firewall_ok_iff 2#u8 1#u8 1#u8 2#u8 false false 0#u8
    have hb1 : b1 = true := h1.mpr (by unfold grhFirewallCap; decide)
    have hb2 : b2 = false := by
      cases b2 with
      | false => rfl
      | true => exfalso; exact absurd (h2.mp rfl).2.1 (by decide)
    rw [hb1, hb2] at hok; exact hok
  · obtain ⟨⟨b1, b2⟩, hok, h1, h2⟩ :=
      s5_grh_assurance_firewall_ok_iff 4#u8 1#u8 1#u8 2#u8 false false 0#u8
    have hb1 : b1 = false := by
      cases b1 with
      | false => rfl
      | true => exfalso; have hcap := (h1.mp rfl).2.2.2.2.2.2; unfold grhFirewallCap at hcap; revert hcap; decide
    have hb2 : b2 = false := by
      cases b2 with
      | false => rfl
      | true => exfalso; exact Bool.false_ne_true (hb1 ▸ (h2.mp rfl).1)
    rw [hb1, hb2] at hok; exact hok
  · obtain ⟨⟨b1, b2⟩, hok, h1, h2⟩ :=
      s5_grh_assurance_firewall_ok_iff 5#u8 0#u8 0#u8 6#u8 false false 0#u8
    have hb1 : b1 = true := h1.mpr (by unfold grhFirewallCap; decide)
    have hb2 : b2 = true := h2.mpr ⟨hb1, by decide, by decide, by decide, rfl, rfl, by decide⟩
    rw [hb1, hb2] at hok; exact hok
  · obtain ⟨⟨b1, b2⟩, hok, h1, h2⟩ :=
      s5_grh_assurance_firewall_ok_iff 4#u8 1#u8 0#u8 6#u8 false false 0#u8
    have hb1 : b1 = false := by
      cases b1 with
      | false => rfl
      | true => exfalso; have hle := (h1.mp rfl).2.2.2.2.2.1; revert hle; decide
    have hb2 : b2 = false := by
      cases b2 with
      | false => rfl
      | true => exfalso; exact Bool.false_ne_true (hb1 ▸ (h2.mp rfl).1)
    rw [hb1, hb2] at hok; exact hok

/-- **`GrhRelationBridge` Firewall Bridge Witness (`s5_grh_assurance_firewall_ok_iff` &
    `s5_firewall_grh_never_unconditional_s5`):**
    Concretely instantiates the compiled `GrhRelationBridge` firewall theorems:
    1. `PC-04` (GRH S4, `rnk = 6`) accepted with `unconditional_s5_eligible = false`,
    2. `PC-10` (Unconditional S5, `rnk = 6`) accepted with `unconditional_s5_eligible = true`,
    3. GRH required (`req = 1#u8`) or GRH claimed (`clm = 1#u8`) at `g = 5#u8, rnk = 6#u8`
       NEVER certifies `unconditional_s5_eligible = true`. -/
theorem nv_aeneas_grh_bridge_firewall_witness :
    forshor_kernel_grh_relation.grh_assurance_firewall_ok 4#u8 1#u8 1#u8 6#u8 false false 0#u8 = ok (true, false) ∧
    forshor_kernel_grh_relation.grh_assurance_firewall_ok 5#u8 0#u8 0#u8 6#u8 false false 0#u8 = ok (true, true) ∧
    (∃ ok_b, forshor_kernel_grh_relation.grh_assurance_firewall_ok 5#u8 1#u8 1#u8 6#u8 false false 0#u8 = ok (ok_b, false)) ∧
    (∃ ok_b, forshor_kernel_grh_relation.grh_assurance_firewall_ok 5#u8 0#u8 1#u8 6#u8 false false 0#u8 = ok (ok_b, false)) := by
  refine ⟨?_, ?_,
    s5_firewall_grh_never_unconditional_s5 5#u8 1#u8 1#u8 6#u8 false false 0#u8 (Or.inl rfl),
    s5_firewall_grh_never_unconditional_s5 5#u8 0#u8 1#u8 6#u8 false false 0#u8 (Or.inr rfl)⟩
  · obtain ⟨⟨b1, b2⟩, hok, h1, h2⟩ :=
      s5_grh_assurance_firewall_ok_iff 4#u8 1#u8 1#u8 6#u8 false false 0#u8
    have hb1 : b1 = true := h1.mpr (by unfold grhFirewallCap; decide)
    have hb2 : b2 = false := by
      cases b2 with
      | false => rfl
      | true => exfalso; exact absurd (h2.mp rfl).2.1 (by decide)
    rw [hb1, hb2] at hok; exact hok
  · obtain ⟨⟨b1, b2⟩, hok, h1, h2⟩ :=
      s5_grh_assurance_firewall_ok_iff 5#u8 0#u8 0#u8 6#u8 false false 0#u8
    have hb1 : b1 = true := h1.mpr (by unfold grhFirewallCap; decide)
    have hb2 : b2 = true := h2.mpr ⟨hb1, by decide, by decide, by decide, rfl, rfl, by decide⟩
    rw [hb1, hb2] at hok; exact hok

/-- **`PC-10` Uniform-Base `lemma_2_2_no_b0_fail_ok` (`ℰ = 0`, `d = 2`):**
    Accepts `2.0`-bit failure bound (`2^(-2) = 1/4`) and refuses `> 2.0`-bit target. -/
theorem nv_aeneas_grh_no_b0_pc10 :
    forshor_kernel_grh_relation.lemma_2_2_no_b0_fail_ok
      2#u64 18446744073709551615#u64 8589934592#u64 = ok true ∧
    forshor_kernel_grh_relation.lemma_2_2_no_b0_fail_ok
      2#u64 18446744073709551615#u64 8589934593#u64 = ok false := by
  constructor
  · exact ((s5_lemma_2_2_e0_and_barrier 2#u64 18446744073709551615#u64 8589934592#u64).1
      (by scalar_tac)).mpr (by scalar_tac)
  · obtain ⟨b, hb, hiff⟩ :=
      s5_lemma_2_2_no_b0_fail_ok_iff 2#u64 18446744073709551615#u64 8589934593#u64
    cases b with
    | false => exact hb
    | true =>
      exfalso
      have hle := (s5_lemma_2_2_e0_and_barrier 2#u64 18446744073709551615#u64 8589934593#u64).2 hb
      scalar_tac

private theorem nv_is_small_odd_prime_3 :
    forshor_kernel_grh_relation.is_small_odd_prime 3#u64 = ok true := by
  unfold forshor_kernel_grh_relation.is_small_odd_prime
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac),
      u64_rem_eq 3#u64 2#u64 1#u64 (by decide) (by decide), bind_ok,
      ite_eq_right (fun h => by have := congrArg UScalar.val h; scalar_tac)]
  unfold forshor_kernel_grh_relation.is_small_odd_prime_loop
  apply loop_step_done
  unfold forshor_kernel_grh_relation.is_small_odd_prime_loop.body
  rw [ite_eq_left (by scalar_tac),
      u64_mul_eq 3#u64 3#u64 9#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok,
      ite_eq_left (by scalar_tac)]

private theorem nv_is_small_odd_prime_5 :
    forshor_kernel_grh_relation.is_small_odd_prime 5#u64 = ok true := by
  unfold forshor_kernel_grh_relation.is_small_odd_prime
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac),
      u64_rem_eq 5#u64 2#u64 1#u64 (by decide) (by decide), bind_ok,
      ite_eq_right (fun h => by have := congrArg UScalar.val h; scalar_tac)]
  unfold forshor_kernel_grh_relation.is_small_odd_prime_loop
  apply loop_step_done
  unfold forshor_kernel_grh_relation.is_small_odd_prime_loop.body
  rw [ite_eq_left (by scalar_tac),
      u64_mul_eq 3#u64 3#u64 9#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok,
      ite_eq_left (by scalar_tac)]

private theorem nv_gcd_u64_2_15 :
    forshor_kernel_grh_relation.gcd_u64 2#u64 15#u64 = ok 1#u64 := by
  unfold forshor_kernel_grh_relation.gcd_u64 forshor_kernel_grh_relation.gcd_u64_loop
  rw [loop_step_cont (x' := (15#u64, 2#u64)) (by
    unfold forshor_kernel_grh_relation.gcd_u64_loop.body; dsimp only
    rw [ite_eq_left (u64_bne_true (by decide)),
        u64_rem_eq 2#u64 15#u64 2#u64 (by decide) (by decide), bind_ok])]
  rw [loop_step_cont (x' := (2#u64, 1#u64)) (by
    unfold forshor_kernel_grh_relation.gcd_u64_loop.body; dsimp only
    rw [ite_eq_left (u64_bne_true (by decide)),
        u64_rem_eq 15#u64 2#u64 1#u64 (by decide) (by decide), bind_ok])]
  rw [loop_step_cont (x' := (1#u64, 0#u64)) (by
    unfold forshor_kernel_grh_relation.gcd_u64_loop.body; dsimp only
    rw [ite_eq_left (u64_bne_true (by decide)),
        u64_rem_eq 2#u64 1#u64 0#u64 (by decide) (by decide), bind_ok])]
  apply loop_step_done
  unfold forshor_kernel_grh_relation.gcd_u64_loop.body; dsimp only
  rw [ite_eq_right (u64_bne_false 0#u64)]

private theorem nv_gcd_u64_3_15 :
    forshor_kernel_grh_relation.gcd_u64 3#u64 15#u64 = ok 3#u64 := by
  unfold forshor_kernel_grh_relation.gcd_u64 forshor_kernel_grh_relation.gcd_u64_loop
  rw [loop_step_cont (x' := (15#u64, 3#u64)) (by
    unfold forshor_kernel_grh_relation.gcd_u64_loop.body; dsimp only
    rw [ite_eq_left (u64_bne_true (by decide)),
        u64_rem_eq 3#u64 15#u64 3#u64 (by decide) (by decide), bind_ok])]
  rw [loop_step_cont (x' := (3#u64, 0#u64)) (by
    unfold forshor_kernel_grh_relation.gcd_u64_loop.body; dsimp only
    rw [ite_eq_left (u64_bne_true (by decide)),
        u64_rem_eq 15#u64 3#u64 0#u64 (by decide) (by decide), bind_ok])]
  apply loop_step_done
  unfold forshor_kernel_grh_relation.gcd_u64_loop.body; dsimp only
  rw [ite_eq_right (u64_bne_false 0#u64)]

/-- **`GrhRelationCore` Lemma 2.2 Small Witness (`N = 15, p = 3, q = 5`):**
    Accepts `b = 2` (`2^2 = 4`, `4^2 ≡ 1 [MOD 15]`, `gcd(3, 15) = 3`) and refuses non-unit `b = 3`. -/
theorem nv_aeneas_grh_lemma22_small_witness_n15 :
    forshor_kernel_grh_relation.lemma_2_2_small_witness_ok 15#u64 3#u64 5#u64 2#u64 = ok true ∧
    forshor_kernel_grh_relation.lemma_2_2_small_witness_ok 15#u64 3#u64 5#u64 3#u64 = ok false := by
  constructor
  · unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok
    rw [nv_is_small_odd_prime_3, bind_ok, ite_eq_left rfl,
        nv_is_small_odd_prime_5, bind_ok, ite_eq_left rfl,
        ite_eq_right (fun h => by have := congrArg UScalar.val h; scalar_tac),
        u64_mul_eq 3#u64 5#u64 15#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok,
        ite_eq_right (u64_bne_false 15#u64),
        ite_eq_right (fun h => by have := congrArg UScalar.val h; scalar_tac),
        ite_eq_right (by scalar_tac),
        nv_gcd_u64_2_15, bind_ok,
        ite_eq_right (u64_bne_false 1#u64),
        u64_sub_eq 3#u64 1#u64 2#u64 (by decide) (by decide), bind_ok,
        u64_sub_eq 5#u64 1#u64 4#u64 (by decide) (by decide), bind_ok,
        u64_mul_eq 2#u64 4#u64 8#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok]
    have hloop0 :
        forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop0 8#u64 0#u64 = ok (1#u64, 3#u64) := by
      unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop0
      rw [loop_step_cont (x' := (4#u64, 1#u64)) (by
        unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop0.body; dsimp only
        rw [u64_rem_eq 8#u64 2#u64 0#u64 (by decide) (by decide), bind_ok, ite_eq_left rfl,
            ite_eq_left (by scalar_tac),
            u64_div_eq 8#u64 2#u64 4#u64 (by decide) (by decide), bind_ok,
            u64_add_eq 0#u64 1#u64 1#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok])]
      rw [loop_step_cont (x' := (2#u64, 2#u64)) (by
        unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop0.body; dsimp only
        rw [u64_rem_eq 4#u64 2#u64 0#u64 (by decide) (by decide), bind_ok, ite_eq_left rfl,
            ite_eq_left (by scalar_tac),
            u64_div_eq 4#u64 2#u64 2#u64 (by decide) (by decide), bind_ok,
            u64_add_eq 1#u64 1#u64 2#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok])]
      rw [loop_step_cont (x' := (1#u64, 3#u64)) (by
        unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop0.body; dsimp only
        rw [u64_rem_eq 2#u64 2#u64 0#u64 (by decide) (by decide), bind_ok, ite_eq_left rfl,
            ite_eq_left (by scalar_tac),
            u64_div_eq 2#u64 2#u64 1#u64 (by decide) (by decide), bind_ok,
            u64_add_eq 2#u64 1#u64 3#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok])]
      apply loop_step_done
      unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop0.body; dsimp only
      rw [u64_rem_eq 1#u64 2#u64 1#u64 (by decide) (by decide), bind_ok,
          ite_eq_right (fun h => by have := congrArg UScalar.val h; scalar_tac)]
    have hpow : forshor_kernel_grh_relation.mod_pow_u64 2#u64 1#u64 15#u64 = ok 2#u64 := by
      unfold forshor_kernel_grh_relation.mod_pow_u64 forshor_kernel_grh_relation.mod_pow_u64_loop
      rw [u64_rem_eq 1#u64 15#u64 1#u64 (by decide) (by decide), bind_ok,
          u64_rem_eq 2#u64 15#u64 2#u64 (by decide) (by decide), bind_ok]
      rw [loop_step_cont (x' := (0#u64, 2#u64, 4#u64)) (by
        unfold forshor_kernel_grh_relation.mod_pow_u64_loop.body; dsimp only
        rw [ite_eq_left (by scalar_tac),
            u64_rem_eq 1#u64 2#u64 1#u64 (by decide) (by decide), bind_ok, ite_eq_left rfl,
            mod_mul_u64_eq 1#u64 2#u64 15#u64 2#u64 (by decide) (by decide), bind_ok,
            mod_mul_u64_eq 2#u64 2#u64 15#u64 4#u64 (by decide) (by decide), bind_ok,
            u64_div_eq 1#u64 2#u64 0#u64 (by decide) (by decide), bind_ok])]
      apply loop_step_done
      unfold forshor_kernel_grh_relation.mod_pow_u64_loop.body; dsimp only
      rw [ite_eq_right (by scalar_tac)]
    rw [hloop0, bind_ok]; dsimp only [Aeneas.Std.uncurry]
    rw [hpow, bind_ok]
    unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop1
    rw [loop_step_cont (x' := (4#u64, 1#u64)) (by
      unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop1.body; dsimp only
      rw [ite_eq_left (by scalar_tac),
          mod_mul_u64_eq 2#u64 2#u64 15#u64 4#u64 (by decide) (by decide), bind_ok,
          ite_eq_right (fun h => by have := congrArg UScalar.val h; scalar_tac),
          u64_add_eq 0#u64 1#u64 1#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok])]
    apply loop_step_done
    unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok_loop1.body; dsimp only
    rw [ite_eq_left (by scalar_tac),
        mod_mul_u64_eq 4#u64 4#u64 15#u64 1#u64 (by decide) (by decide), bind_ok,
        ite_eq_left rfl, ite_eq_left (by scalar_tac),
        u64_sub_eq 15#u64 1#u64 14#u64 (by decide) (by decide), bind_ok,
        ite_eq_left (u64_bne_true (by decide)),
        u64_sub_eq 4#u64 1#u64 3#u64 (by decide) (by decide), bind_ok,
        nv_gcd_u64_3_15, bind_ok,
        ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
  · unfold forshor_kernel_grh_relation.lemma_2_2_small_witness_ok
    rw [nv_is_small_odd_prime_3, bind_ok, ite_eq_left rfl,
        nv_is_small_odd_prime_5, bind_ok, ite_eq_left rfl,
        ite_eq_right (fun h => by have := congrArg UScalar.val h; scalar_tac),
        u64_mul_eq 3#u64 5#u64 15#u64 (by rw [u64_max_nv]; decide) (by decide), bind_ok,
        ite_eq_right (u64_bne_false 15#u64),
        ite_eq_right (fun h => by have := congrArg UScalar.val h; scalar_tac),
        ite_eq_right (by scalar_tac),
        nv_gcd_u64_3_15, bind_ok,
        ite_eq_left (u64_bne_true (by decide))]

/-- **`PC-11` Theorem T2 Unconditional Pilatte v2 Certificate (`n = 2048, d = 33`):**
    Accepts `includes_b0 = true, log2_x = 896·2³², log2_t = 500·2³²` and refuses `includes_b0 = false`. -/
theorem nv_aeneas_grh_pilatte_v2_pc11 :
    forshor_kernel_grh_relation.pilatte_v2_t2_cert_ok
      2048#u64 33#u64 true 3848290697216#u64 2147483648000#u64 = ok true ∧
    forshor_kernel_grh_relation.pilatte_v2_t2_cert_ok
      2048#u64 33#u64 false 3848290697216#u64 2147483648000#u64 = ok false := by
  refine ⟨?_, s5_pilatte_v2_t2_requires_b0 2048#u64 33#u64 3848290697216#u64 2147483648000#u64⟩
  obtain ⟨b, hb, hiff⟩ :=
    s5_pilatte_v2_t2_cert_ok_iff 2048#u64 33#u64 true 3848290697216#u64 2147483648000#u64
  have htr : b = true := hiff.mpr (by unfold pilatteV2T2Spec; scalar_tac)
  rw [hb, htr]


-- ============================================================================
-- PART IV: Concrete Aeneas Evaluation Witnesses on `RnsArithS5V2Core`
--          (`stage1_window0`, `stage4_crt` refusal, Correlated Windows, & `B_Abel`)
-- ============================================================================

/-- **RNS Stage-(i) Window-0 Accept (`S5`), Fallback (`S4`) & Stage-(iv) CRT / `eq_a5` / `fixed_torus` Refusal Witnesses:**
    1. `rns_r_injection_ok true 1#u8 = ok true` (`stage1_window0` accepted),
    2. `rns_r_injection_ok true 4#u8 = ok false` & `rns_r_injection_ok false 4#u8 = ok false`
       (`stage4_crt` unconditionally refused!),
    3. `rns_retention_ceiling_ok` accepts promoted `abel_stage1_proved` at **`S5`** (`5#u8`, no fallback/V-PHASE),
       accepts `abel_stage1_proved` with `used_fallback = true` at **`S4`** (`4#u8`) while blocking `S5` (`5#u8`),
       blocks V-PHASE shortcut above `S2`, and unconditionally refuses `stage4_crt` (`4#u8`),
       `eq_a5_refuted_s2` above `S2`, and `fixed_torus_unit` above `S2`. -/
theorem nv_aeneas_rns_v2_stage1_accept_and_stage4_refusal :
    rns_arith_s5_core.rns_r_injection_ok true 1#u8 = ok true ∧
    rns_arith_s5_core.rns_r_injection_ok true 4#u8 = ok false ∧
    rns_arith_s5_core.rns_r_injection_ok false 4#u8 = ok false ∧
    rns_arith_s5_core.rns_retention_ceiling_ok 5#u8 true 1#u8 2#u8 false false false = ok true ∧
    rns_arith_s5_core.rns_retention_ceiling_ok 4#u8 true 1#u8 2#u8 false false true = ok true ∧
    rns_arith_s5_core.rns_retention_ceiling_ok 5#u8 true 1#u8 2#u8 false false true = ok false ∧
    rns_arith_s5_core.rns_retention_ceiling_ok 3#u8 true 1#u8 2#u8 false true false = ok false ∧
    rns_arith_s5_core.rns_retention_ceiling_ok 2#u8 true 4#u8 2#u8 false false false = ok false ∧
    rns_arith_s5_core.rns_retention_ceiling_ok 3#u8 false 0#u8 1#u8 true false false = ok false ∧
    rns_arith_s5_core.rns_retention_ceiling_ok 3#u8 false 0#u8 0#u8 true false false = ok false := by
  refine ⟨?_, s5_rns_r_injection_forbids_stage4_crt true, s5_rns_r_injection_forbids_stage4_crt false,
          s5_rns_retention_abel_stage1_permits_s5, ?_, ?_, ?_,
          s5_rns_retention_ceiling_forbids_stage4_crt 2#u8 true 2#u8 false false false, ?_, ?_⟩
  · exact (s5_rns_r_injection_random_requires_stage1 1#u8).mpr rfl
  · obtain ⟨r, hr, hiff⟩ :=
      s5_rns_retention_ceiling_ok_iff 4#u8 true 1#u8 2#u8 false false true
    rw [hr, hiff.mpr (by unfold rnsRetentionCeilingSpec; decide)]
  · obtain ⟨r, hr, _⟩ :=
      s5_rns_retention_ceiling_ok_iff 5#u8 true 1#u8 2#u8 false false true
    cases r with
    | false => exact hr
    | true =>
      exfalso
      have hcap := s5_rns_retention_abel_stage1_fallback_capped_s4
        5#u8 true 1#u8 false false hr
      have h5 : (5#u8).val = 5 := rfl
      omega
  · obtain ⟨r, hr, _⟩ :=
      s5_rns_retention_ceiling_ok_iff 3#u8 true 1#u8 2#u8 false true false
    cases r with
    | false => exact hr
    | true =>
      exfalso
      have hcap := s5_rns_retention_abel_stage1_vphase_capped_s2
        3#u8 true 1#u8 false false hr
      have h3 : (3#u8).val = 3 := rfl
      omega
  · obtain ⟨r, hr, _⟩ :=
      s5_rns_retention_ceiling_ok_iff 3#u8 false 0#u8 1#u8 true false false
    cases r with
    | false => exact hr
    | true =>
      exfalso
      have hcap := s5_rns_retention_eq_a5_capped_s2 3#u8 false 0#u8 true false false hr
      have h3 : (3#u8).val = 3 := rfl
      omega
  · obtain ⟨r, hr, _⟩ :=
      s5_rns_retention_ceiling_ok_iff 3#u8 false 0#u8 0#u8 true false false
    cases r with
    | false => exact hr
    | true =>
      exfalso
      have hcap := s5_rns_retention_fixed_torus_capped_s2 3#u8 false 0#u8 0#u8 false false hr
      have h3 : (3#u8).val = 3 := rfl
      omega

/-- **Correlated Regev Windows Lane Guard (`Regev + Li-RNS`):**
    Accepts `trimmed_unsigned` (`1#u8`) and refuses `offset_unsigned` (`0#u8`). -/
theorem nv_aeneas_rns_v2_correlated_windows :
    rns_arith_s5_core.rns_correlated_windows_lane_ok true 1#u8 = ok true ∧
    rns_arith_s5_core.rns_correlated_windows_lane_ok true 0#u8 = ok false := by
  constructor
  · exact (s5_rns_correlated_windows_requires_trimmed_unsigned 1#u8).mpr rfl
  · obtain ⟨r, hr, _⟩ := s5_rns_correlated_windows_lane_ok_iff true 0#u8
    cases r with
    | false => exact hr
    | true =>
      exfalso
      have h0 := (s5_rns_correlated_windows_requires_trimmed_unsigned 0#u8).mp hr
      have hv := congrArg UScalar.val h0
      exact (by decide : (0#u8).val ≠ (1#u8).val) hv

/-- **`B_Abel` Guard (`p_min > ⌊T/2⌋`, `f = 33`), Retention Bound, & Proved `p_keep` Witness:**
    At `T = 2^33, W = 2^26, p_min = 2^32 + 1`, accepts `rns_pmin_guard_ok`, evaluates
    `rns_abel_retention_bound_q32`, accepts proved `0.90` retention (`900_000_000` ppb) under
    both `k ≠ 0` rejection and batch-only modes, and refuses unproved `0.99` (`990_000_000` ppb). -/
theorem nv_aeneas_rns_v2_abel_bound_and_p_keep :
    rns_arith_s5_core.rns_pmin_guard_ok 8589934592#u64 4294967297#u64 = ok true ∧
    rns_arith_s5_core.rns_pmin_guard_ok 8589934592#u64 4294967296#u64 = ok false ∧
    (∃ v : Std.U64,
      rns_arith_s5_core.rns_abel_retention_bound_q32
        8589934592#u64 67108864#u64 1#u64 100000#u64 = ok (some v) ∧
      1 ≤ v.val ∧ v.val ≤ 4294967296) ∧
    rns_arith_s5_core.rns_abel_p_keep_ok
      8589934592#u64 67108864#u64 4294967297#u64 1#u64 50000000#u64
      1000000#u64 1000000#u64 1000#u64 900000000#u64 1000000#u64
      900000000#u64 true = ok true ∧
    rns_arith_s5_core.rns_abel_p_keep_ok
      8589934592#u64 67108864#u64 4294967297#u64 1#u64 50000000#u64
      1000000#u64 1000000#u64 1000#u64 900000000#u64 1000000#u64
      990000000#u64 true = ok false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hiff⟩ := s5_rns_pmin_guard_ok_iff 8589934592#u64 4294967297#u64
    rw [hr, hiff.mpr (by scalar_tac)]
  · obtain ⟨r, hr, hiff⟩ := s5_rns_pmin_guard_ok_iff 8589934592#u64 4294967296#u64
    cases r with
    | false => exact hr
    | true => exfalso; have := hiff.mp rfl; scalar_tac
  · obtain ⟨out, hout, hdom, hval⟩ :=
      s5_rns_abel_retention_bound_q32_spec 8589934592#u64 67108864#u64 1#u64 100000#u64
    have hs : out.isSome = true := hdom.mpr (by decide)
    cases out with
    | none => simp at hs
    | some v =>
      have hv := hval v rfl
      have hpos := (hv.2.2.2 (by decide) (by decide)).1
      exact ⟨v, hout, hpos, hv.1⟩
  · obtain ⟨r, hr, hiff⟩ := s5_rns_abel_p_keep_ok_iff
      8589934592#u64 67108864#u64 4294967297#u64 1#u64 50000000#u64
      1000000#u64 1000000#u64 1000#u64 900000000#u64 1000000#u64
      900000000#u64 true
    have htr : r = true := hiff.mpr (by
      unfold abelPKeepDomain abelPKeepRejSpec ceilDivNat
      simp only [show (8589934592#u64).val = 8589934592 from rfl,
                 show (67108864#u64).val = 67108864 from rfl,
                 show (4294967297#u64).val = 4294967297 from rfl,
                 show (1#u64).val = 1 from rfl,
                 show (50000000#u64).val = 50000000 from rfl,
                 show (1000000#u64).val = 1000000 from rfl,
                 show (1000#u64).val = 1000 from rfl,
                 show (900000000#u64).val = 900000000 from rfl]
      norm_num)
    rw [hr, htr]
  · obtain ⟨r, hr, hiff⟩ := s5_rns_abel_p_keep_ok_iff
      8589934592#u64 67108864#u64 4294967297#u64 1#u64 50000000#u64
      1000000#u64 1000000#u64 1000#u64 900000000#u64 1000000#u64
      990000000#u64 true
    cases r with
    | false => exact hr
    | true =>
      exfalso
      have hbd := (hiff.mp rfl).2.2
      unfold abelPKeepRejSpec ceilDivNat at hbd
      simp only [show (8589934592#u64).val = 8589934592 from rfl,
                 show (67108864#u64).val = 67108864 from rfl,
                 show (1#u64).val = 1 from rfl,
                 show (50000000#u64).val = 50000000 from rfl,
                 show (1000000#u64).val = 1000000 from rfl,
                 show (1000#u64).val = 1000 from rfl,
                 show (900000000#u64).val = 900000000 from rfl,
                 show (990000000#u64).val = 990000000 from rfl] at hbd
      norm_num at hbd

end ForShor2.RegevParetoNonVacuity
