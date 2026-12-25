import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# ForShor 2.0 Regev-Pareto Core Mathematical Theorems (`RegevTheoryTheorems.lean`)

Complete, self-contained Lean 4 (`v4.36.0`) + Mathlib proofs of the five core mathematical
foundations underlying `docs/theory/grh_regev_factoring.tex` (Theorems 1', 2', T1, Corollary T1.2,
and Lemmas 2.2, 3.1, 4.1):

1. **Lemma 2.2 (`lemma_2_2_crt_nontrivial_sqrt`, `lemma_2_2_two_sylow_witness`,
   `card_eq_two_mul_card_ker_quad_char`, `two_sylow_order_pow2_char_maps_involution_neg_one`):**
   - CRT Bézout construction of a non-trivial square root `s_*` of `1 mod (m₁ * m₂)` for all odd
     coprime `m₁, m₂ ≥ 3`, proving `s_* ≡ 1 [ZMOD m₁]`, `s_* ≡ -1 [ZMOD m₂]`, `s_*^2 = 1`,
     `s_* ≠ ±1`, `IsUnit s_*`, and exact factor recovery `Int.gcd (x - 1) (m₁ * m₂) = m₁`.
   - Unified 2-Sylow Quadratic Character Lemma (verbatim Lemma 2.2 of `grh_regev_factoring.tex`):
     for every odd composite `N` with two distinct odd prime factors `p₁, p₂ ∣ N`, constructs the
     non-principal quadratic character `χ₀ : (ZMod N)ˣ →* ℤˣ` (Case A unequal `v₂`, Case B equal
     `v₂`), proves exact kernel halving `|G| = 2 |ker χ₀|`, and proves that EVERY `b ∈ (ZMod N)ˣ`
     with `χ₀ b = -1` generates a non-trivial square root of `1 mod N` inside `⟨b⟩`.
   - Explicit order-`2^s` character on `ZMod (2^s) × ZMod (2^s)` sending `(0, 2^(s-1)) ↦ -1`
     for all `s ≥ 1` (covering equal 2-adic valuation `v₂(p-1) = v₂(q-1) = s ≥ 2`, e.g. `N = 65`).
2. **Theorem 2 (`pigeonhole_group_product`, `parseval_support_lower_bound`,
   `subgroup_parseval_lift_factor`, `subgroup_index_ratio_le_one`):**
   - Finite-group Pigeonhole (`2 |A| > |H| → ∃ a₁, a₂ ∈ A, a₁ * a₂⁻¹ = s_*`, distinct when `s_* ≠ 1`),
     Cauchy-Schwarz Parseval support-size theorem (`|H| * V < 1 → 2 |A| > |H|`), exact fiberwise
     Subgroup-Parseval lift identity & `[G : H]` monotonicity bound (`orderOf (res χ) ∣ orderOf χ`).
3. **Theorem 3 (`uniform_base_orthogonality`, `uniform_base_quad_char_half_prob` — Corollary T1.2):**
   - Exact finite-group character orthogonality `∑ b : G, (χ b : ℂ) = 0` for any nontrivial
     `χ : G →* ℂˣ`, giving `𝔼[χ(b)] = 0` unconditionally on classical-constant boards.
4. **Theorem 4 (`greedy_primal_slide_coverage`, `greedy_primal_slide_exact_svp_coverage`,
   `greedy_primal_slide_babai_shortness`, `greedy_primal_slide_nontrivial_root_preserved` — Lemma 3.1):**
   - Algebraic coverage proof for `κ = 1` `GreedyPrimalSlide`, exact-SVP specialization `Γ = 1`,
     Babai size-reduction shortness bound `((k + 3) / 4) * (Γ₁ * T')^2`, and deterministic
     preservation of non-trivial root vectors outside `ℒ₀`.
5. **Theorem 5 (`acciaro_e2_involution_pairing`, `acciaro_e2_paired_bound`,
   `t1_batch_union_bound`, `t1_five_term_batch_union_bound` — Theorem T1 & Lemma 4.1):**
   - Exact unordered-pair `{u, inv u}` partition halving `|S| = 2 |P|` and `∑_{u∈S} f u = 2 ∑_{p∈P} ...`,
     the `E₂` `< 2^(-q)` paired bound, and discrete probability-space 3-term & 5-term union bounds.

Zero placeholders, zero custom declarations, `-DwarningAsError=true` clean.
-/

namespace ForShor2.RegevTheoryTheorems

open scoped BigOperators

-- ============================================================================
-- SECTION 1: Lemma 2.2 — CRT Non-Trivial Square Root, Exact Kernel Halving,
--            Unified 2-Sylow Quadratic Character, and Order-2^s Character
-- ============================================================================

private theorem int_units_eq_one_or_neg_one (u : ℤˣ) : u = 1 ∨ u = -1 := by
  have hmul : (u : ℤ) * ((u⁻¹ : ℤˣ) : ℤ) = 1 := Units.mul_inv u
  have hcases : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
    by_cases hpos : (0 : ℤ) < (u : ℤ)
    · have hinv : (0 : ℤ) < ((u⁻¹ : ℤˣ) : ℤ) := by nlinarith
      exact Or.inl (by nlinarith)
    · by_cases h0 : (u : ℤ) = 0
      · rw [h0, zero_mul] at hmul; omega
      · have hneg : (u : ℤ) < 0 := by omega
        have hinv : ((u⁻¹ : ℤˣ) : ℤ) < 0 := by nlinarith
        exact Or.inr (by nlinarith)
  rcases hcases with h1 | hm1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext hm1)

private theorem odd_dvd_two_eq_one {d : ℕ} (hodd : Odd d) (hd2 : d ∣ 2) : d = 1 := by
  have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
  obtain ⟨k, hk⟩ := hodd
  omega

/-- **Theorem 1a (CRT Bézout Non-Trivial Square Root & Exact Factor Recovery):**
    Given odd coprime integers `m₁, m₂ ≥ 3` (`N = m₁ * m₂`) and a Bézout witness
    `u * m₁ + v * m₂ = 1`, `x := v * m₂ - u * m₁` defines `s_* := (x : ZMod (m₁ * m₂))`
    satisfying `s_* ≡ 1 [ZMOD m₁]`, `s_* ≡ -1 [ZMOD m₂]`, `s_* ^ 2 = 1`, `s_* ≠ ±1`,
    `IsUnit s_*`, `Int.gcd (x - 1) (m₁ * m₂) = m₁`, and `Int.gcd (x + 1) (m₁ * m₂) = m₂`. -/
theorem lemma_2_2_crt_nontrivial_sqrt
    {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂) (hodd₁ : Odd m₁) (hodd₂ : Odd m₂)
    {u v : ℤ} (hbez : u * (m₁ : ℤ) + v * (m₂ : ℤ) = 1) :
    let x : ℤ := v * (m₂ : ℤ) - u * (m₁ : ℤ)
    let s : ZMod (m₁ * m₂) := (x : ZMod (m₁ * m₂))
    ((x : ZMod m₁) = 1) ∧
    ((x : ZMod m₂) = -1) ∧
    s ^ 2 = 1 ∧
    s ≠ 1 ∧
    s ≠ -1 ∧
    IsUnit s ∧
    Int.gcd (x - 1) ((m₁ * m₂ : ℕ) : ℤ) = m₁ ∧
    Int.gcd (x + 1) ((m₁ * m₂ : ℕ) : ℤ) = m₂ := by
  intro x s
  have hx_sub : x - 1 = -2 * u * (m₁ : ℤ) := by dsimp [x]; linarith
  have hx_add : x + 1 = 2 * v * (m₂ : ℤ) := by dsimp [x]; linarith
  have hmod1 : (x : ZMod m₁) = 1 := by
    have h0 : ((x - 1 : ℤ) : ZMod m₁) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) m₁).mpr ⟨-2 * u, by rw [hx_sub]; ring⟩
    rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at h0
    exact h0
  have hmod2 : (x : ZMod m₂) = -1 := by
    have h0 : ((x + 1 : ℤ) : ZMod m₂) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x + 1) m₂).mpr ⟨2 * v, by rw [hx_add]; ring⟩
    rw [Int.cast_add, Int.cast_one, add_eq_zero_iff_eq_neg] at h0
    exact h0
  have hsq : s ^ 2 = 1 := by
    have hsq_eq : x ^ 2 - 1 = ((m₁ * m₂ : ℕ) : ℤ) * (-4 * u * v) := by
      rw [Nat.cast_mul]
      calc x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
        _ = (-2 * u * (m₁ : ℤ)) * (2 * v * (m₂ : ℤ)) := by rw [hx_sub, hx_add]
        _ = (m₁ : ℤ) * (m₂ : ℤ) * (-4 * u * v) := by ring
    have h0 : ((x ^ 2 - 1 : ℤ) : ZMod (m₁ * m₂)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - 1) (m₁ * m₂)).mpr ⟨-4 * u * v, hsq_eq⟩
    rw [Int.cast_sub, Int.cast_pow, Int.cast_one, sub_eq_zero] at h0
    exact h0
  have hne1 : s ≠ 1 := by
    intro hs1
    have h0 : ((x - 1 : ℤ) : ZMod (m₁ * m₂)) = 0 := by
      rw [Int.cast_sub, Int.cast_one, sub_eq_zero]; exact hs1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) (m₁ * m₂)).mp h0
    rw [Nat.cast_mul, hx_sub] at hk
    have hm1_ne : (m₁ : ℤ) ≠ 0 := by omega
    have h2u : -2 * u = (m₂ : ℤ) * k :=
      mul_left_cancel₀ hm1_ne (by linarith)
    have hdvd2 : (m₂ : ℤ) ∣ 2 := ⟨2 * v - k * (m₁ : ℤ), by
      have : 2 * u = -(m₂ : ℤ) * k := by linarith
      calc (2 : ℤ) = 2 * (u * (m₁ : ℤ) + v * (m₂ : ℤ)) := by rw [hbez]; ring
        _ = (2 * u) * (m₁ : ℤ) + 2 * v * (m₂ : ℤ) := by ring
        _ = (-(m₂ : ℤ) * k) * (m₁ : ℤ) + 2 * v * (m₂ : ℤ) := by rw [this]
        _ = (m₂ : ℤ) * (2 * v - k * (m₁ : ℤ)) := by ring⟩
    have hm2_le : (m₂ : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
    omega
  have hnem1 : s ≠ -1 := by
    intro hsm1
    have h0 : ((x + 1 : ℤ) : ZMod (m₁ * m₂)) = 0 := by
      rw [Int.cast_add, Int.cast_one, add_eq_zero_iff_eq_neg]; exact hsm1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + 1) (m₁ * m₂)).mp h0
    rw [Nat.cast_mul, hx_add] at hk
    have hm2_ne : (m₂ : ℤ) ≠ 0 := by omega
    have h2v : 2 * v = (m₁ : ℤ) * k :=
      mul_left_cancel₀ hm2_ne (by linarith)
    have hdvd2 : (m₁ : ℤ) ∣ 2 := ⟨2 * u + k * (m₂ : ℤ), by
      calc (2 : ℤ) = 2 * (u * (m₁ : ℤ) + v * (m₂ : ℤ)) := by rw [hbez]; ring
        _ = 2 * u * (m₁ : ℤ) + (2 * v) * (m₂ : ℤ) := by ring
        _ = 2 * u * (m₁ : ℤ) + ((m₁ : ℤ) * k) * (m₂ : ℤ) := by rw [h2v]
        _ = (m₁ : ℤ) * (2 * u + k * (m₂ : ℤ)) := by ring⟩
    have hm1_le : (m₁ : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
    omega
  have hunit : IsUnit s :=
    ⟨⟨s, s, by rw [← pow_two]; exact hsq, by rw [← pow_two]; exact hsq⟩, rfl⟩
  have hgcd1 : Int.gcd (x - 1) ((m₁ * m₂ : ℕ) : ℤ) = m₁ := by
    set g := Int.gcd (x - 1) ((m₁ * m₂ : ℕ) : ℤ)
    have hm1_dvd_g : m₁ ∣ g := by
      rw [show g = Nat.gcd (x - 1).natAbs ((m₁ * m₂ : ℕ) : ℤ).natAbs from rfl]
      refine Nat.dvd_gcd ?_ ?_
      · exact Int.ofNat_dvd_left.mp ⟨-2 * u, by rw [hx_sub]; ring⟩
      · rw [Int.natAbs_natCast]; exact dvd_mul_right m₁ m₂
    obtain ⟨d, hd⟩ := hm1_dvd_g
    have hg_l : (g : ℤ) ∣ x - 1 := Int.gcd_dvd_left (x - 1) ((m₁ * m₂ : ℕ) : ℤ)
    have hg_r : (g : ℤ) ∣ ((m₁ * m₂ : ℕ) : ℤ) := Int.gcd_dvd_right (x - 1) ((m₁ * m₂ : ℕ) : ℤ)
    obtain ⟨k₁, hk₁⟩ := hg_l
    obtain ⟨k₂, hk₂⟩ := hg_r
    rw [hd, Nat.cast_mul] at hk₁ hk₂
    rw [hx_sub] at hk₁
    rw [Nat.cast_mul] at hk₂
    have hm1_ne : (m₁ : ℤ) ≠ 0 := by omega
    have hd_2u : -2 * u = (d : ℤ) * k₁ := mul_left_cancel₀ hm1_ne (by linarith)
    have hd_m2z : (m₂ : ℤ) = (d : ℤ) * k₂ := mul_left_cancel₀ hm1_ne (by linarith)
    have hd_m2 : d ∣ m₂ := Int.ofNat_dvd.mp ⟨k₂, hd_m2z⟩
    have hd_odd : Odd d := by
      rw [Nat.odd_iff]
      by_contra hne
      have h2d : 2 ∣ d := by omega
      have h2m2 : 2 ∣ m₂ := dvd_trans h2d hd_m2
      obtain ⟨t, ht⟩ := hodd₂
      omega
    have hd_dvd2z : (d : ℤ) ∣ 2 := ⟨2 * v * k₂ - k₁ * (m₁ : ℤ), by
      have : 2 * u = -(d : ℤ) * k₁ := by linarith
      calc (2 : ℤ) = 2 * (u * (m₁ : ℤ) + v * (m₂ : ℤ)) := by rw [hbez]; ring
        _ = (2 * u) * (m₁ : ℤ) + 2 * v * (m₂ : ℤ) := by ring
        _ = (-(d : ℤ) * k₁) * (m₁ : ℤ) + 2 * v * ((d : ℤ) * k₂) := by rw [this, hd_m2z]
        _ = (d : ℤ) * (2 * v * k₂ - k₁ * (m₁ : ℤ)) := by ring⟩
    have hd_dvd2 : d ∣ 2 := Int.ofNat_dvd.mp hd_dvd2z
    have hd1 : d = 1 := odd_dvd_two_eq_one hd_odd hd_dvd2
    rw [hd, hd1, mul_one]
  have hgcd2 : Int.gcd (x + 1) ((m₁ * m₂ : ℕ) : ℤ) = m₂ := by
    set g := Int.gcd (x + 1) ((m₁ * m₂ : ℕ) : ℤ)
    have hm2_dvd_g : m₂ ∣ g := by
      rw [show g = Nat.gcd (x + 1).natAbs ((m₁ * m₂ : ℕ) : ℤ).natAbs from rfl]
      refine Nat.dvd_gcd ?_ ?_
      · exact Int.ofNat_dvd_left.mp ⟨2 * v, by rw [hx_add]; ring⟩
      · rw [Int.natAbs_natCast]; exact dvd_mul_left m₂ m₁
    obtain ⟨d, hd⟩ := hm2_dvd_g
    have hg_l : (g : ℤ) ∣ x + 1 := Int.gcd_dvd_left (x + 1) ((m₁ * m₂ : ℕ) : ℤ)
    have hg_r : (g : ℤ) ∣ ((m₁ * m₂ : ℕ) : ℤ) := Int.gcd_dvd_right (x + 1) ((m₁ * m₂ : ℕ) : ℤ)
    obtain ⟨k₁, hk₁⟩ := hg_l
    obtain ⟨k₂, hk₂⟩ := hg_r
    rw [hd, Nat.cast_mul] at hk₁ hk₂
    rw [hx_add] at hk₁
    rw [Nat.cast_mul] at hk₂
    have hm2_ne : (m₂ : ℤ) ≠ 0 := by omega
    have hd_2v : 2 * v = (d : ℤ) * k₁ := mul_left_cancel₀ hm2_ne (by linarith)
    have hd_m1z : (m₁ : ℤ) = (d : ℤ) * k₂ := mul_left_cancel₀ hm2_ne (by linarith)
    have hd_m1 : d ∣ m₁ := Int.ofNat_dvd.mp ⟨k₂, hd_m1z⟩
    have hd_odd : Odd d := by
      rw [Nat.odd_iff]
      by_contra hne
      have h2d : 2 ∣ d := by omega
      have h2m1 : 2 ∣ m₁ := dvd_trans h2d hd_m1
      obtain ⟨t, ht⟩ := hodd₁
      omega
    have hd_dvd2z : (d : ℤ) ∣ 2 := ⟨2 * u * k₂ + k₁ * (m₂ : ℤ), by
      calc (2 : ℤ) = 2 * (u * (m₁ : ℤ) + v * (m₂ : ℤ)) := by rw [hbez]; ring
        _ = 2 * u * (m₁ : ℤ) + (2 * v) * (m₂ : ℤ) := by ring
        _ = 2 * u * ((d : ℤ) * k₂) + ((d : ℤ) * k₁) * (m₂ : ℤ) := by rw [hd_m1z, hd_2v]
        _ = (d : ℤ) * (2 * u * k₂ + k₁ * (m₂ : ℤ)) := by ring⟩
    have hd_dvd2 : d ∣ 2 := Int.ofNat_dvd.mp hd_dvd2z
    have hd1 : d = 1 := odd_dvd_two_eq_one hd_odd hd_dvd2
    rw [hd, hd1, mul_one]
  exact ⟨hmod1, hmod2, hsq, hne1, hnem1, hunit, hgcd1, hgcd2⟩

/-- Bézout-discharged CRT non-trivial square root corollary from `Nat.Coprime m₁ m₂`. -/
theorem lemma_2_2_crt_nontrivial_sqrt_of_coprime
    {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂) (hodd₁ : Odd m₁) (hodd₂ : Odd m₂)
    (hcop : Nat.Coprime m₁ m₂) :
    ∃ s : ZMod (m₁ * m₂), s ^ 2 = 1 ∧ s ≠ 1 ∧ s ≠ -1 ∧ IsUnit s := by
  have hbez : Nat.gcdA m₁ m₂ * (m₁ : ℤ) + Nat.gcdB m₁ m₂ * (m₂ : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    linarith
  have hcrt := lemma_2_2_crt_nontrivial_sqrt hm₁ hm₂ hodd₁ hodd₂ hbez
  exact ⟨_, hcrt.2.2.1, hcrt.2.2.2.1, hcrt.2.2.2.2.1, hcrt.2.2.2.2.2.1⟩

private theorem int_units_neg_one_mul_neg_one : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 :=
  Units.ext (by simp)

private theorem int_units_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := fun h => by
  have hv := congrArg Units.val h
  simp at hv

private theorem int_units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 :=
  Ne.symm int_units_one_ne_neg_one

/-- **Exact Kernel Partition for Any Nontrivial Quadratic Character `χ : G →* ℤˣ`:**
    Whenever `∃ g₀ : G, χ g₀ = -1`, `|G| = 2 * |ker χ|` (both as `Finset.filter` card and as `Nat.card`). -/
theorem card_eq_two_mul_card_ker_quad_char
    {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℤˣ) (hnt : ∃ g₀ : G, χ g₀ = -1) :
    Fintype.card G = 2 * (Finset.univ.filter (fun g : G => χ g = 1)).card ∧
    Nat.card G = 2 * Nat.card χ.ker := by
  obtain ⟨g₀, hg₀⟩ := hnt
  have hcard_eq :
      (Finset.univ.filter (fun g : G => χ g = 1)).card =
      (Finset.univ.filter (fun g : G => ¬ χ g = 1)).card := by
    refine Finset.card_equiv (Equiv.mulLeft g₀) (fun g => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change χ g = 1 ↔ ¬ χ (g₀ * g) = 1
    rw [map_mul, hg₀]
    rcases int_units_eq_one_or_neg_one (χ g) with h | h
    · rw [h, mul_one]
      exact ⟨fun _ => int_units_neg_one_ne_one, fun _ => rfl⟩
    · rw [h, int_units_neg_one_mul_neg_one]
      exact ⟨fun h1 => absurd h1 int_units_neg_one_ne_one, fun h1 => absurd rfl h1⟩
  have hsum :
      (Finset.univ.filter (fun g : G => χ g = 1)).card +
      (Finset.univ.filter (fun g : G => ¬ χ g = 1)).card = Fintype.card G :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) (fun g => χ g = 1)
  have hfin : Fintype.card G = 2 * (Finset.univ.filter (fun g : G => χ g = 1)).card := by omega
  have hnat : Nat.card G = 2 * Nat.card χ.ker := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt :
        (Finset.univ.filter (fun g : G => g ∈ χ.ker)) =
        (Finset.univ.filter (fun g : G => χ g = 1)) := by
      ext g; simp [MonoidHom.mem_ker]
    rw [hfilt]
    exact hfin
  exact ⟨hfin, hnat⟩

/-- Multiplicative quadratic character `(ZMod p)ˣ →* ℤˣ` from Mathlib's `quadraticChar`. -/
def quadCharUnit (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ℤˣ where
  toFun u := if quadraticChar (ZMod p) (u : ZMod p) = 1 then 1 else -1
  map_one' := by simp [MulChar.map_one]
  map_mul' u v := by
    have hu := quadraticChar_dichotomy (Units.ne_zero u)
    have hv := quadraticChar_dichotomy (Units.ne_zero v)
    simp only [Units.val_mul, map_mul]
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rw [hu, hv, mul_one, ite_eq_left rfl, mul_one]
    · rw [hu, hv, one_mul, ite_eq_right (by norm_num), ite_eq_left rfl, one_mul]
    · rw [hu, hv, mul_one, ite_eq_right (by norm_num), ite_eq_left rfl, mul_one]
    · rw [hu, hv, ite_eq_left (by norm_num), ite_eq_right (by norm_num), int_units_neg_one_mul_neg_one]

private theorem quadCharUnit_eq_neg_one_iff (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    quadCharUnit p u = -1 ↔ quadraticChar (ZMod p) (u : ZMod p) = -1 := by
  have hu := quadraticChar_dichotomy (Units.ne_zero u)
  change (if quadraticChar (ZMod p) (u : ZMod p) = 1 then (1 : ℤˣ) else -1) = -1 ↔ _
  rcases hu with hu | hu
  · rw [hu, ite_eq_left rfl]
    exact ⟨fun h => absurd h int_units_one_ne_neg_one, fun h => by norm_num at h⟩
  · rw [hu, ite_eq_right (by norm_num)]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem quadCharUnit_eq_one_iff (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    quadCharUnit p u = 1 ↔ quadraticChar (ZMod p) (u : ZMod p) = 1 := by
  have hu := quadraticChar_dichotomy (Units.ne_zero u)
  change (if quadraticChar (ZMod p) (u : ZMod p) = 1 then (1 : ℤˣ) else -1) = 1 ↔ _
  rcases hu with hu | hu
  · rw [hu, ite_eq_left rfl]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [hu, ite_eq_right (by norm_num)]
    exact ⟨fun h => absurd h int_units_neg_one_ne_one, fun h => by norm_num at h⟩

private theorem two_factorization_ne_two {q : ℕ} (hq : q ≠ 2) : (2 : ℕ).factorization q = 0 := by
  by_cases hp : q.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ q := hp.two_le
    omega
  · exact Nat.factorization_eq_zero_of_not_prime 2 hp

private theorem two_val_orderOf_of_quadChar_neg_one
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (u : (ZMod p)ˣ)
    (hneg : quadraticChar (ZMod p) (u : ZMod p) = -1) :
    (orderOf u).factorization 2 = (p - 1).factorization 2 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hh_eq : 2 * (p / 2) = p - 1 := by omega
  have hh_ne : p / 2 ≠ 0 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hpow_ne : u ^ (p / 2) ≠ 1 := by
    intro h1
    have hval : (u : ZMod p) ^ (p / 2) = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
    have hqc := quadraticChar_eq_pow_of_char_ne_two hchar (Units.ne_zero u)
    rw [ZMod.card p, hval, ite_eq_left rfl] at hqc
    omega
  have hndvd : ¬ (orderOf u ∣ p / 2) := fun hd => hpow_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hdvd_pm1 : orderOf u ∣ p - 1 := ZMod.orderOf_units_dvd_card_sub_one u
  have hd_ne : orderOf u ≠ 0 := (orderOf_pos u).ne'
  have hpm1_ne : p - 1 ≠ 0 := by omega
  have hle_all : (orderOf u).factorization ≤ (p - 1).factorization :=
    (Nat.factorization_le_iff_dvd hd_ne hpm1_ne).mpr hdvd_pm1
  have hle2 : (orderOf u).factorization 2 ≤ (p - 1).factorization 2 := hle_all 2
  have hpm1_fac : (p - 1).factorization = (2 : ℕ).factorization + (p / 2).factorization := by
    rw [← hh_eq, Nat.factorization_mul (by norm_num) hh_ne]
  have h2self : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  by_contra hne2
  have hlt2 : (orderOf u).factorization 2 < (p - 1).factorization 2 := lt_of_le_of_ne hle2 hne2
  have hle_h : (orderOf u).factorization ≤ (p / 2).factorization := by
    intro q
    by_cases hq2 : q = 2
    · subst hq2
      have hsum : (p - 1).factorization 2 = 1 + (p / 2).factorization 2 := by
        rw [hpm1_fac, Finsupp.add_apply, h2self]
      omega
    · have h2q : (2 : ℕ).factorization q = 0 := two_factorization_ne_two hq2
      have hq_le := hle_all q
      rw [hpm1_fac, Finsupp.add_apply, h2q, zero_add] at hq_le
      exact hq_le
  exact hndvd ((Nat.factorization_le_iff_dvd hd_ne hh_ne).mp hle_h)

private theorem two_val_orderOf_lt_of_quadChar_one
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (u : (ZMod p)ˣ)
    (hone : quadraticChar (ZMod p) (u : ZMod p) = 1) :
    (orderOf u).factorization 2 < (p - 1).factorization 2 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hh_eq : 2 * (p / 2) = p - 1 := by omega
  have hh_ne : p / 2 ≠ 0 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hpow_eq : (u : ZMod p) ^ (p / 2) = 1 := by
    have hqc := quadraticChar_eq_pow_of_char_ne_two hchar (Units.ne_zero u)
    rw [ZMod.card p] at hqc
    by_contra hne
    rw [ite_eq_right hne] at hqc
    omega
  have hu_pow : u ^ (p / 2) = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hpow_eq)
  have hdvd_h : orderOf u ∣ p / 2 := orderOf_dvd_of_pow_eq_one hu_pow
  have hd_ne : orderOf u ≠ 0 := (orderOf_pos u).ne'
  have hle2 : (orderOf u).factorization 2 ≤ (p / 2).factorization 2 :=
    (Nat.factorization_le_iff_dvd hd_ne hh_ne).mpr hdvd_h 2
  have hpm1_fac : (p - 1).factorization 2 = 1 + (p / 2).factorization 2 := by
    rw [← hh_eq, Nat.factorization_mul (by norm_num) hh_ne, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
  omega

/-- Asymmetric 2-adic valuation of projected orders yields a non-trivial square root inside `⟨b⟩`. -/
private theorem nontrivial_sqrt_of_ne_two_val_order
    {N p₁ p₂ : ℕ} (hN : N ≠ 0) (hp₁ : 3 ≤ p₁) (hp₂ : 3 ≤ p₂)
    (hdvd₁ : p₁ ∣ N) (hdvd₂ : p₂ ∣ N) (b : (ZMod N)ˣ)
    (hne : (orderOf (ZMod.unitsMap hdvd₁ b)).factorization 2 ≠
           (orderOf (ZMod.unitsMap hdvd₂ b)).factorization 2) :
    ∃ k : ℕ, ((b : ZMod N) ^ k) ^ 2 = 1 ∧ (b : ZMod N) ^ k ≠ 1 ∧ (b : ZMod N) ^ k ≠ -1 := by
  have : NeZero N := ⟨hN⟩
  have : NeZero p₁ := ⟨by omega⟩
  have : NeZero p₂ := ⟨by omega⟩
  set d := orderOf b
  have hd_pos : 0 < d := orderOf_pos b
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have h1_dvd : orderOf (ZMod.unitsMap hdvd₁ b) ∣ d := orderOf_map_dvd (ZMod.unitsMap hdvd₁) b
  have h2_dvd : orderOf (ZMod.unitsMap hdvd₂ b) ∣ d := orderOf_map_dvd (ZMod.unitsMap hdvd₂) b
  have h1_le : (orderOf (ZMod.unitsMap hdvd₁ b)).factorization 2 ≤ d.factorization 2 :=
    (Nat.factorization_le_iff_dvd (orderOf_pos _).ne' hd_ne).mpr h1_dvd 2
  have h2_le : (orderOf (ZMod.unitsMap hdvd₂ b)).factorization 2 ≤ d.factorization 2 :=
    (Nat.factorization_le_iff_dvd (orderOf_pos _).ne' hd_ne).mpr h2_dvd 2
  have hex : ∃ (m : ℕ) (_ : 3 ≤ m) (hmd : m ∣ N),
      (orderOf (ZMod.unitsMap hmd b)).factorization 2 < d.factorization 2 := by
    by_cases hlt1 : (orderOf (ZMod.unitsMap hdvd₁ b)).factorization 2 < d.factorization 2
    · exact ⟨p₁, hp₁, hdvd₁, hlt1⟩
    · exact ⟨p₂, hp₂, hdvd₂, by omega⟩
  obtain ⟨m, hm3, hmd, hdm_lt⟩ := hex
  have : NeZero m := ⟨by omega⟩
  set dm := orderOf (ZMod.unitsMap hmd b)
  have hdm_ne : dm ≠ 0 := (orderOf_pos _).ne'
  have hdm_dvd : dm ∣ d := orderOf_map_dvd (ZMod.unitsMap hmd) b
  have h2_dvd_d : 2 ∣ d := by
    by_contra hnd
    have hz : d.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  set k := d / 2
  have hk_eq : 2 * k = d := Nat.mul_div_cancel' h2_dvd_d
  have hk_pos : 0 < k := by omega
  have hk_lt : k < d := by omega
  have hdm_dvd_k : dm ∣ k := by
    have hle_all : dm.factorization ≤ d.factorization :=
      (Nat.factorization_le_iff_dvd hdm_ne hd_ne).mpr hdm_dvd
    have hd_fac : d.factorization = (2 : ℕ).factorization + k.factorization := by
      rw [← hk_eq, Nat.factorization_mul (by norm_num) hk_pos.ne']
    have hle_k : dm.factorization ≤ k.factorization := by
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        have hsum : d.factorization 2 = 1 + k.factorization 2 := by
          rw [hd_fac, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
        omega
      · have h2q : (2 : ℕ).factorization q = 0 := two_factorization_ne_two hq2
        have hq_le := hle_all q
        rw [hd_fac, Finsupp.add_apply, h2q, zero_add] at hq_le
        exact hq_le
    exact (Nat.factorization_le_iff_dvd hdm_ne hk_pos.ne').mp hle_k
  refine ⟨k, ?_, ?_, ?_⟩
  · have hpow_d : (b : ZMod N) ^ d = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    rw [← pow_mul, show k * 2 = d by omega, hpow_d]
  · intro h1
    have hu1 : b ^ k = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)
    exact pow_ne_one_of_lt_orderOf hk_pos.ne' hk_lt hu1
  · intro hm1
    have hcast := congrArg (ZMod.castHom hmd (ZMod m)) hm1
    rw [map_neg, map_one, map_pow] at hcast
    have hunit_k : ZMod.unitsMap hmd b ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hdm_dvd_k
    have hval_k : (ZMod.castHom hmd (ZMod m) (b : ZMod N)) ^ k = 1 := by
      have hv := congrArg Units.val hunit_k
      simpa [ZMod.unitsMap_val, ZMod.castHom_apply, Units.val_pow_eq_pow_val] using hv
    rw [hval_k] at hcast
    have h2zero : ((2 : ℕ) : ZMod m) = 0 := by
      have h11 : (1 : ZMod m) + 1 = 0 := by
        calc (1 : ZMod m) + 1 = -1 + 1 := by rw [← hcast]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using h11
    have hm_dvd2 : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2zero
    have hm_le2 : m ≤ 2 := Nat.le_of_dvd (by norm_num) hm_dvd2
    omega

/-- **Theorem 1b (Unified 2-Sylow Quadratic Character Lemma — Lemma 2.2 of `grh_regev_factoring.tex`):**
    For EVERY odd composite `N` with two distinct odd prime factors `p₁, p₂ ∣ N`
    (`v₂(p₂ - 1) ≤ v₂(p₁ - 1)`), there exists a non-principal quadratic character
    `χ₀ : (ZMod N)ˣ →* ℤˣ` (Case A: `χ₀ = (·/p₁)` when `v₂(p₂-1) < v₂(p₁-1)`;
    Case B: `χ₀ = (·/p₁)(·/p₂)` when `v₂(p₂-1) = v₂(p₁-1)`) such that:
    1. `∃ g₀ : (ZMod N)ˣ, χ₀ g₀ = -1` (nontrivial / surjective onto `ℤˣ`),
    2. `Fintype.card (ZMod N)ˣ = 2 * (Finset.univ.filter (fun g => χ₀ g = 1)).card`
       and `Nat.card (ZMod N)ˣ = 2 * Nat.card χ₀.ker` (exact kernel halving), and
    3. For EVERY `b : (ZMod N)ˣ` with `χ₀ b = -1`, the cyclic subgroup `⟨b⟩` contains a
       non-trivial square root `s_* = b^k` of `1 mod N` (`s_*^2 = 1`, `s_* ≠ 1`, `s_* ≠ -1`). -/
theorem lemma_2_2_two_sylow_witness
    {N p₁ p₂ : ℕ} [NeZero N] (hN : Odd N) (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) (hdvd₁ : p₁ ∣ N) (hdvd₂ : p₂ ∣ N)
    (hs : (p₂ - 1).factorization 2 ≤ (p₁ - 1).factorization 2) :
    ∃ χ₀ : (ZMod N)ˣ →* ℤˣ,
      (∃ g₀ : (ZMod N)ˣ, χ₀ g₀ = -1) ∧
      Fintype.card (ZMod N)ˣ = 2 * (Finset.univ.filter (fun g : (ZMod N)ˣ => χ₀ g = 1)).card ∧
      Nat.card (ZMod N)ˣ = 2 * Nat.card χ₀.ker ∧
      (∀ b : (ZMod N)ˣ, χ₀ b = -1 →
        ∃ k : ℕ, ((b : ZMod N) ^ k) ^ 2 = 1 ∧ (b : ZMod N) ^ k ≠ 1 ∧ (b : ZMod N) ^ k ≠ -1) := by
  have hN_ne : N ≠ 0 := NeZero.ne N
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have hp1_ne2 : p₁ ≠ 2 := by
    intro h2; subst h2; obtain ⟨t, ht⟩ := hN; obtain ⟨c, hc⟩ := hdvd₁; omega
  have hp2_ne2 : p₂ ≠ 2 := by
    intro h2; subst h2; obtain ⟨t, ht⟩ := hN; obtain ⟨c, hc⟩ := hdvd₂; omega
  have hp1_ge3 : 3 ≤ p₁ := by have := hp₁.two_le; omega
  have hp2_ge3 : 3 ≤ p₂ := by have := hp₂.two_le; omega
  -- Construct CRT witness `g₀ ∈ (ZMod N)ˣ` with `χ₁(g₀) = -1` and `χ₂(g₀) = +1`
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hp12_dvd : p₁ * p₂ ∣ N := hcop.mul_dvd_of_dvd_of_dvd hdvd₁ hdvd₂
  have hchar1 : ringChar (ZMod p₁) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp1_ne2
  obtain ⟨u₁, hu₁⟩ := quadraticChar_exists_neg_one' hchar1
  let r : ZMod (p₁ * p₂) := (ZMod.chineseRemainder hcop).symm ((u₁ : ZMod p₁), (1 : ZMod p₂))
  let r_inv : ZMod (p₁ * p₂) := (ZMod.chineseRemainder hcop).symm (((u₁⁻¹ : (ZMod p₁)ˣ) : ZMod p₁), (1 : ZMod p₂))
  have hr_mul : r * r_inv = 1 := by
    dsimp [r, r_inv]
    rw [← map_mul, Prod.mk_mul_mk, Units.mul_inv, mul_one]
    exact map_one (ZMod.chineseRemainder hcop).symm
  have hr_mul' : r_inv * r = 1 := by
    dsimp [r, r_inv]
    rw [← map_mul, Prod.mk_mul_mk, Units.inv_mul, mul_one]
    exact map_one (ZMod.chineseRemainder hcop).symm
  let u12 : (ZMod (p₁ * p₂))ˣ := ⟨r, r_inv, hr_mul, hr_mul'⟩
  have hu12_eq : ZMod.chineseRemainder hcop (u12 : ZMod (p₁ * p₂)) = ((u₁ : ZMod p₁), (1 : ZMod p₂)) :=
    (ZMod.chineseRemainder hcop).apply_symm_apply _
  have hu12_p1 : ZMod.unitsMap (dvd_mul_right p₁ p₂) u12 = u₁ := by
    apply Units.ext
    have h1 : (ZMod.cast (u12 : ZMod (p₁ * p₂)) : ZMod p₁ × ZMod p₂).1 = (u₁ : ZMod p₁) :=
      congrArg Prod.fst hu12_eq
    rw [Prod.fst_zmod_cast] at h1
    exact h1
  have hu12_p2 : ZMod.unitsMap (dvd_mul_left p₂ p₁) u12 = 1 := by
    apply Units.ext
    have h2 : (ZMod.cast (u12 : ZMod (p₁ * p₂)) : ZMod p₁ × ZMod p₂).2 = (1 : ZMod p₂) :=
      congrArg Prod.snd hu12_eq
    rw [Prod.snd_zmod_cast] at h2
    exact h2
  obtain ⟨g₀, hg₀⟩ := ZMod.unitsMap_surjective hp12_dvd u12
  have hg₀_p1 : ZMod.unitsMap hdvd₁ g₀ = u₁ := by
    have hcomp := congrFun (congrArg DFunLike.coe (ZMod.unitsMap_comp (dvd_mul_right p₁ p₂) hp12_dvd)) g₀
    dsimp [MonoidHom.comp_apply] at hcomp
    rw [← hcomp, hg₀, hu12_p1]
  have hg₀_p2 : ZMod.unitsMap hdvd₂ g₀ = 1 := by
    have hcomp := congrFun (congrArg DFunLike.coe (ZMod.unitsMap_comp (dvd_mul_left p₂ p₁) hp12_dvd)) g₀
    dsimp [MonoidHom.comp_apply] at hcomp
    rw [← hcomp, hg₀, hu12_p2]
  let χ₁ : (ZMod N)ˣ →* ℤˣ := (quadCharUnit p₁).comp (ZMod.unitsMap hdvd₁)
  let χ₂ : (ZMod N)ˣ →* ℤˣ := (quadCharUnit p₂).comp (ZMod.unitsMap hdvd₂)
  have hχ₁_g0 : χ₁ g₀ = -1 := by
    change quadCharUnit p₁ (ZMod.unitsMap hdvd₁ g₀) = -1
    rw [hg₀_p1]; exact (quadCharUnit_eq_neg_one_iff p₁ u₁).mpr hu₁
  have hχ₂_g0 : χ₂ g₀ = 1 := by
    change quadCharUnit p₂ (ZMod.unitsMap hdvd₂ g₀) = 1
    rw [hg₀_p2, map_one]
  by_cases hlt : (p₂ - 1).factorization 2 < (p₁ - 1).factorization 2
  · -- Case A: unique higher 2-adic valuation `v₂(p₁ - 1) > v₂(p₂ - 1)`
    have hker := card_eq_two_mul_card_ker_quad_char χ₁ ⟨g₀, hχ₁_g0⟩
    refine ⟨χ₁, ⟨g₀, hχ₁_g0⟩, hker.1, hker.2, ?_⟩
    intro b hb
    have hq1 : quadraticChar (ZMod p₁) (ZMod.unitsMap hdvd₁ b : ZMod p₁) = -1 :=
      (quadCharUnit_eq_neg_one_iff p₁ _).mp hb
    have hv1 : (orderOf (ZMod.unitsMap hdvd₁ b)).factorization 2 = (p₁ - 1).factorization 2 :=
      two_val_orderOf_of_quadChar_neg_one hp1_ne2 _ hq1
    have hv2 : (orderOf (ZMod.unitsMap hdvd₂ b)).factorization 2 ≤ (p₂ - 1).factorization 2 := by
      have hd2 := ZMod.orderOf_units_dvd_card_sub_one (ZMod.unitsMap hdvd₂ b)
      exact (Nat.factorization_le_iff_dvd (orderOf_pos _).ne' (by omega)).mpr hd2 2
    exact nontrivial_sqrt_of_ne_two_val_order hN_ne hp1_ge3 hp2_ge3 hdvd₁ hdvd₂ b (by omega)
  · -- Case B: equal 2-adic valuation `v₂(p₁ - 1) = v₂(p₂ - 1)`
    have heq_s : (p₂ - 1).factorization 2 = (p₁ - 1).factorization 2 := by omega
    let χ₀ : (ZMod N)ˣ →* ℤˣ :=
      { toFun := fun b => χ₁ b * χ₂ b
        map_one' := by simp
        map_mul' := fun x y => by simp only [map_mul]; exact mul_mul_mul_comm _ _ _ _ }
    have hχ₀_g0 : χ₀ g₀ = -1 := by
      change χ₁ g₀ * χ₂ g₀ = -1
      rw [hχ₁_g0, hχ₂_g0, mul_one]
    have hker := card_eq_two_mul_card_ker_quad_char χ₀ ⟨g₀, hχ₀_g0⟩
    refine ⟨χ₀, ⟨g₀, hχ₀_g0⟩, hker.1, hker.2, ?_⟩
    intro b hb
    change χ₁ b * χ₂ b = -1 at hb
    rcases int_units_eq_one_or_neg_one (χ₁ b) with h1 | h1 <;>
    rcases int_units_eq_one_or_neg_one (χ₂ b) with h2 | h2
    · rw [h1, h2, mul_one] at hb; exact absurd hb int_units_one_ne_neg_one
    · have hq1 : quadraticChar (ZMod p₁) (ZMod.unitsMap hdvd₁ b : ZMod p₁) = 1 :=
        (quadCharUnit_eq_one_iff p₁ _).mp h1
      have hq2 : quadraticChar (ZMod p₂) (ZMod.unitsMap hdvd₂ b : ZMod p₂) = -1 :=
        (quadCharUnit_eq_neg_one_iff p₂ _).mp h2
      have hv1 := two_val_orderOf_lt_of_quadChar_one hp1_ne2 _ hq1
      have hv2 := two_val_orderOf_of_quadChar_neg_one hp2_ne2 _ hq2
      exact nontrivial_sqrt_of_ne_two_val_order hN_ne hp1_ge3 hp2_ge3 hdvd₁ hdvd₂ b (by omega)
    · have hq1 : quadraticChar (ZMod p₁) (ZMod.unitsMap hdvd₁ b : ZMod p₁) = -1 :=
        (quadCharUnit_eq_neg_one_iff p₁ _).mp h1
      have hq2 : quadraticChar (ZMod p₂) (ZMod.unitsMap hdvd₂ b : ZMod p₂) = 1 :=
        (quadCharUnit_eq_one_iff p₂ _).mp h2
      have hv1 := two_val_orderOf_of_quadChar_neg_one hp1_ne2 _ hq1
      have hv2 := two_val_orderOf_lt_of_quadChar_one hp2_ne2 _ hq2
      exact nontrivial_sqrt_of_ne_two_val_order hN_ne hp1_ge3 hp2_ge3 hdvd₁ hdvd₂ b (by omega)
    · rw [h1, h2, int_units_neg_one_mul_neg_one] at hb; exact absurd hb int_units_one_ne_neg_one

/-- **Order-`2^s` 2-Sylow Character on `ZMod (2^s) × ZMod (2^s)` (`s ≥ 1`):**
    When `v₂(p - 1) = v₂(q - 1) = s ≥ 2`, the order-2 element `(0, 2^(s-1))` is EVEN and therefore
    killed by any order-2 character `ZMod (2^s) → ZMod 2`; instead, an order-`2^s` character
    `ψ_ζ(a, b) = ζ^(b.val)` (for any `ζ : ℂ` with `ζ^(2^(s-1)) = -1`, e.g. `ζ = I` at `s = 2`)
    is a multiplicative homomorphism mapping `(0, 2^(s-1))` to `-1` and `(0, 0)` to `+1`. -/
theorem two_sylow_order_pow2_char_maps_involution_neg_one
    {s : ℕ} (hs : 1 ≤ s) {ζ : ℂ} (hζ : ζ ^ (2 ^ (s - 1)) = -1) :
    let ψ : ZMod (2 ^ s) × ZMod (2 ^ s) → ℂ := fun p => ζ ^ p.2.val
    let s_star : ZMod (2 ^ s) × ZMod (2 ^ s) := (0, ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)))
    (∀ x y, ψ (x + y) = ψ x * ψ y) ∧
    ψ (0, 0) = 1 ∧
    s_star + s_star = 0 ∧
    s_star ≠ 0 ∧
    ψ s_star = -1 := by
  intro ψ s_star
  have hpow2s : 2 ^ s = 2 ^ (s - 1) * 2 := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  have hζ2s : ζ ^ (2 ^ s) = 1 := by
    rw [hpow2s, pow_mul, hζ]; ring
  have hpow_mod : ∀ n : ℕ, ζ ^ (n % 2 ^ s) = ζ ^ n := by
    intro n
    have hdiv := Nat.div_add_mod n (2 ^ s)
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ2s, one_pow, one_mul]
  have : NeZero (2 ^ s) := ⟨pow_ne_zero s (by norm_num)⟩
  have hmul : ∀ x y, ψ (x + y) = ψ x * ψ y := by
    intro x y
    change ζ ^ (x.2 + y.2).val = ζ ^ x.2.val * ζ ^ y.2.val
    rw [ZMod.val_add, hpow_mod, pow_add]
  have h0 : ψ (0, 0) = 1 := by
    dsimp [ψ]; simp
  have hinv : s_star + s_star = 0 := by
    ext
    · change (0 : ZMod (2 ^ s)) + 0 = 0; simp
    · change ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) + ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) = 0
      rw [← Nat.cast_add, show 2 ^ (s - 1) + 2 ^ (s - 1) = 2 ^ s by omega, ZMod.natCast_self]
  have hne0 : s_star ≠ 0 := by
    intro h
    have h2 := congrArg Prod.snd h
    dsimp [s_star] at h2
    have hdvd : 2 ^ s ∣ 2 ^ (s - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h2
    have hle : 2 ^ s ≤ 2 ^ (s - 1) := Nat.le_of_dvd (pow_pos (by norm_num) _) hdvd
    have hpos : 0 < 2 ^ (s - 1) := pow_pos (by norm_num) _
    omega
  have hval_lt : 2 ^ (s - 1) < 2 ^ s := by
    have hpos : 0 < 2 ^ (s - 1) := pow_pos (by norm_num) _
    omega
  have hneg1 : ψ s_star = -1 := by
    dsimp [ψ, s_star]
    rw [ZMod.val_natCast_of_lt hval_lt, hζ]
  exact ⟨hmul, h0, hinv, hne0, hneg1⟩


-- ============================================================================
-- SECTION 2: Theorem 2 — Finite-Group Pigeonhole, Cauchy-Schwarz Parseval
--            Support Lower Bound, and Subgroup-Parseval Lift Factor
-- ============================================================================

/-- **Theorem 2a (Finite-Group Pigeonhole Product):**
    For any finite group `H`, subset `A : Finset H`, and target element `s_* : H`,
    if `2 * A.card > Fintype.card H`, then `∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ * a₂⁻¹ = s_*`
    (with `a₁ ≠ a₂` whenever `s_* ≠ 1`). -/
theorem pigeonhole_group_product
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (A : Finset H) (s_star : H) (hcard : Fintype.card H < 2 * A.card) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ * a₂⁻¹ = s_star ∧ (s_star ≠ 1 → a₁ ≠ a₂) := by
  let B : Finset H := A.image (fun x => s_star * x)
  have hB_card : B.card = A.card :=
    Finset.card_image_of_injective A (mul_right_injective s_star)
  have hnot_disj : ¬ Disjoint A B := by
    intro hdisj
    have hunion : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ B).card ≤ Fintype.card H := Finset.card_le_univ (A ∪ B)
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨a₁, ha₁A, ha₁B⟩ := hnot_disj
  obtain ⟨a₂, ha₂A, heq⟩ := Finset.mem_image.mp ha₁B
  refine ⟨a₁, ha₁A, a₂, ha₂A, ?_, ?_⟩
  · rw [← heq, mul_inv_cancel_right]
  · intro hne heq12
    subst heq12
    have : s_star = 1 := by
      calc s_star = s_star * a₁ * a₁⁻¹ := (mul_inv_cancel_right s_star a₁).symm
        _ = a₁ * a₁⁻¹ := by rw [heq]
        _ = 1 := mul_inv_cancel a₁
    exact hne this

/-- **Theorem 2b (Cauchy-Schwarz Parseval Support Bound — Theorem 2' End-Game):**
    For any probability vector `w : H → ℝ` summing to `1` on a finite group `H` with
    support `A := {s ∈ H | w s ≠ 0}` and `L²`-deviation `V := ∑ s, (w s - 1 / |H|)^2`:
    1. `∑ s : H, w s ^ 2 = 1 / |H| + V`,
    2. `1 ≤ |A| * (1 / |H| + V)`, and
    3. If `|H| * V < 1`, then `Fintype.card H < 2 * A.card` (triggering `pigeonhole_group_product`!). -/
theorem parseval_support_lower_bound
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (w : H → ℝ) (hsum : (∑ s : H, w s) = 1) :
    let A : Finset H := Finset.univ.filter (fun s => w s ≠ 0)
    let V : ℝ := ∑ s : H, (w s - 1 / (Fintype.card H : ℝ)) ^ 2
    (∑ s : H, w s ^ 2) = 1 / (Fintype.card H : ℝ) + V ∧
    (1 : ℝ) ≤ (A.card : ℝ) * (1 / (Fintype.card H : ℝ) + V) ∧
    ((Fintype.card H : ℝ) * V < 1 → Fintype.card H < 2 * A.card) := by
  intro A V
  have hH_pos_nat : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr hH_pos_nat
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := hH_pos.ne'
  have hvar : (∑ s : H, w s ^ 2) = 1 / (Fintype.card H : ℝ) + V := by
    dsimp [V]
    have hexp :
        (∑ s : H, (w s - 1 / (Fintype.card H : ℝ)) ^ 2) =
        (∑ s : H, w s ^ 2) - 2 * (1 / (Fintype.card H : ℝ)) * (∑ s : H, w s)
          + (Fintype.card H : ℝ) * (1 / (Fintype.card H : ℝ)) ^ 2 := by
      have hterm : ∀ s : H,
          (w s - 1 / (Fintype.card H : ℝ)) ^ 2 =
          w s ^ 2 - 2 * (1 / (Fintype.card H : ℝ)) * w s + (1 / (Fintype.card H : ℝ)) ^ 2 := by
        intro s; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hsum]
    field_simp [hH_ne]
    ring
  have hsumA : (∑ s ∈ A, w s) = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ A) (fun s _ hs => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
      exact hs)
  have hsumA_sq : (∑ s ∈ A, w s ^ 2) = ∑ s : H, w s ^ 2 :=
    Finset.sum_subset (Finset.subset_univ A) (fun s _ hs => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
      rw [hs]; ring)
  -- Self-contained Cauchy-Schwarz on `A`: `(∑_{s ∈ A} w s)^2 ≤ |A| * ∑_{s ∈ A} w s ^ 2`
  have hcs : (∑ s ∈ A, w s) ^ 2 ≤ (A.card : ℝ) * ∑ s ∈ A, w s ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ i ∈ A, ∑ j ∈ A, (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∀ i ∈ A, (∑ j ∈ A, (w i - w j) ^ 2) =
        (A.card : ℝ) * w i ^ 2 - 2 * w i * ∑ j ∈ A, w j + ∑ j ∈ A, w j ^ 2 := by
      intro i _
      have hsub : ∀ j : H, (w i - w j) ^ 2 = w i ^ 2 - 2 * w i * w j + w j ^ 2 := fun j => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               Finset.sum_const, nsmul_eq_mul]
    have hexp :
        (∑ i ∈ A, ∑ j ∈ A, (w i - w j) ^ 2) =
        2 * ((A.card : ℝ) * ∑ i ∈ A, w i ^ 2 - (∑ i ∈ A, w i) ^ 2) := by
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
               Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hbound : (1 : ℝ) ≤ (A.card : ℝ) * (1 / (Fintype.card H : ℝ) + V) := by
    rw [hsumA, one_pow, hsumA_sq, hvar] at hcs
    exact hcs
  refine ⟨hvar, hbound, ?_⟩
  intro hHV
  have hreal : (Fintype.card H : ℝ) < 2 * (A.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hbound hH_pos.le
    have hlhs : (Fintype.card H : ℝ) * ((A.card : ℝ) * (1 / (Fintype.card H : ℝ) + V))
        = (A.card : ℝ) * (1 + (Fintype.card H : ℝ) * V) := by
      field_simp [hH_ne]
    rw [mul_one, hlhs] at hmul
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
      by_contra hle
      have hA0 : (A.card : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      rw [hA0, zero_mul] at hmul
      linarith
    nlinarith
  exact_mod_cast hreal

/-- **Theorem 2c (Subgroup-Parseval Exact Lift Identity & `[G : H]` Contraction):**
    For any surjective homomorphism `res : G_hat →* H_hat` between finite groups (the character
    restriction `Ĝ → Ĥ_sub` with `|ker res| = [G : H_sub] ≥ 1`), any threshold `R : ℕ`, and any
    nonnegative weight `f : H_hat → ℝ`:
    1. Every fiber `res⁻¹(y)` has exact cardinality `Nat.card res.ker ≥ 1`,
    2. `∑_{res(χ) ∈ t} f(res χ) = |ker res| * ∑_{y ∈ t} f y` for every `t : Finset H_hat`,
    3. `orderOf (res χ) ∣ orderOf χ`, so `R < orderOf (res χ) → R < orderOf χ`, and
    4. `∑_{ord(χ̄) > R} f χ̄ ≤ (1 / |ker res|) * ∑_{ord(χ) > R} f (res χ) ≤ ∑_{ord(χ) > R} f (res χ)`. -/
theorem subgroup_parseval_lift_factor
    {G_hat H_hat : Type*} [Group G_hat] [Fintype G_hat] [DecidableEq G_hat]
    [Group H_hat] [Fintype H_hat] [DecidableEq H_hat]
    (res : G_hat →* H_hat) (hsurj : Function.Surjective res)
    (R : ℕ) (f : H_hat → ℝ) (hf : ∀ y, 0 ≤ f y) :
    1 ≤ Nat.card res.ker ∧
    (∀ y : H_hat, (Finset.univ.filter (fun x : G_hat => res x = y)).card = Nat.card res.ker) ∧
    (∀ t : Finset H_hat,
      (∑ x ∈ Finset.univ.filter (fun x : G_hat => res x ∈ t), f (res x)) =
      (Nat.card res.ker : ℝ) * ∑ y ∈ t, f y) ∧
    (∑ y ∈ Finset.univ.filter (fun y : H_hat => R < orderOf y), f y) ≤
      (1 / (Nat.card res.ker : ℝ)) *
        (∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x)) ∧
    (∑ y ∈ Finset.univ.filter (fun y : H_hat => R < orderOf y), f y) ≤
      (∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x)) := by
  have hker_card :
      (Finset.univ.filter (fun x : G_hat => res x = 1)).card = Nat.card res.ker := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hker_pos : 1 ≤ Nat.card res.ker := by
    rw [← hker_card]
    exact Finset.card_pos.mpr ⟨1, by simp⟩
  have hfiber : ∀ y : H_hat,
      (Finset.univ.filter (fun x : G_hat => res x = y)).card = Nat.card res.ker := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hsurj y
    rw [← hker_card]
    symm
    refine Finset.card_equiv (Equiv.mulLeft x₀) (fun k => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change res k = 1 ↔ res (x₀ * k) = y
    rw [map_mul, hx₀]
    exact ⟨fun hk => by rw [hk, mul_one], fun h => mul_left_cancel (a := y) (h.trans (mul_one y).symm)⟩
  have hlift : ∀ t : Finset H_hat,
      (∑ x ∈ Finset.univ.filter (fun x : G_hat => res x ∈ t), f (res x)) =
      (Nat.card res.ker : ℝ) * ∑ y ∈ t, f y := by
    intro t
    have hfib := Finset.sum_fiberwise_eq_sum_filter' (Finset.univ : Finset G_hat) t res f
    rw [← hfib]
    have hterm : ∀ y ∈ t,
        (∑ _x ∈ Finset.univ.filter (fun x : G_hat => res x = y), f y) =
        (Nat.card res.ker : ℝ) * f y := by
      intro y _
      rw [Finset.sum_const, hfiber y, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  set tR : Finset H_hat := Finset.univ.filter (fun y : H_hat => R < orderOf y)
  have hsub :
      Finset.univ.filter (fun x : G_hat => res x ∈ tR) ⊆
      Finset.univ.filter (fun x : G_hat => R < orderOf x) := by
    intro x hx
    simp only [tR, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hdvd : orderOf (res x) ∣ orderOf x := orderOf_map_dvd res x
    have hle : orderOf (res x) ≤ orderOf x := Nat.le_of_dvd (orderOf_pos x) hdvd
    omega
  have hsum_le :
      (∑ x ∈ Finset.univ.filter (fun x : G_hat => res x ∈ tR), f (res x)) ≤
      (∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf (res x))
  have hker_rpos : (0 : ℝ) < (Nat.card res.ker : ℝ) := by exact_mod_cast hker_pos
  have hker_ge1 : (1 : ℝ) ≤ (Nat.card res.ker : ℝ) := by exact_mod_cast hker_pos
  have hdiv_le :
      (∑ y ∈ tR, f y) ≤
      (1 / (Nat.card res.ker : ℝ)) *
        (∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x)) := by
    have h1 := hlift tR
    rw [h1] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (one_div_pos.mpr hker_rpos))
    have hcancel : (1 / (Nat.card res.ker : ℝ)) * ((Nat.card res.ker : ℝ) * ∑ y ∈ tR, f y)
        = ∑ y ∈ tR, f y := by
      field_simp [hker_rpos.ne']
    rw [hcancel] at hmul
    exact hmul
  have hsum_nn :
      (0 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x) :=
    Finset.sum_nonneg (fun x _ => hf (res x))
  have hdrop :
      (∑ y ∈ tR, f y) ≤
      ∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x) := by
    have hinv_le1 : (1 / (Nat.card res.ker : ℝ)) ≤ 1 := by
      rw [div_le_one hker_rpos]; exact hker_ge1
    calc (∑ y ∈ tR, f y)
        ≤ (1 / (Nat.card res.ker : ℝ)) *
            (∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x)) := hdiv_le
      _ ≤ 1 * (∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x)) :=
            mul_le_mul_of_nonneg_right hinv_le1 hsum_nn
      _ = ∑ x ∈ Finset.univ.filter (fun x : G_hat => R < orderOf x), f (res x) := one_mul _
  exact ⟨hker_pos, hfiber, hlift, hdiv_le, hdrop⟩

/-- **Lagrange Subgroup Ratio Bound (`|H| / |G| = 1 / [G : H] ≤ 1`):** -/
theorem subgroup_index_ratio_le_one
    {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    Nat.card H * H.index = Nat.card G ∧
    1 ≤ H.index ∧
    (Nat.card H : ℝ) / (Nat.card G : ℝ) ≤ 1 := by
  have hlag : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
  have hG_pos : 0 < Nat.card G := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hidx_pos : 1 ≤ H.index := by
    by_contra h0
    have hi0 : H.index = 0 := by omega
    rw [hi0, mul_zero] at hlag
    omega
  have hH_le_G : Nat.card H ≤ Nat.card G := by
    calc Nat.card H = Nat.card H * 1 := (mul_one _).symm
      _ ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ hidx_pos
      _ = Nat.card G := hlag
  have hGr_pos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr hG_pos
  have hdiv : (Nat.card H : ℝ) / (Nat.card G : ℝ) ≤ 1 := by
    rw [div_le_one hGr_pos]; exact_mod_cast hH_le_G
  exact ⟨hlag, hidx_pos, hdiv⟩


-- ============================================================================
-- SECTION 3: Theorem 3 — Uniform-Base Character Orthogonality (Corollary T1.2)
-- ============================================================================

/-- **Theorem 3 (Uniform-Base Character Orthogonality — Corollary T1.2):**
    For any finite group `G` and any nontrivial multiplicative character `χ : G →* ℂˣ`
    (with `∃ g₀ : G, (χ g₀ : ℂ) ≠ 1`), both the sum `∑ b : G, (χ b : ℂ)` and the uniform
    expectation `(1 / |G|) * ∑ b : G, (χ b : ℂ)` vanish identically (`ℰ ≡ 0` unconditionally!). -/
theorem uniform_base_orthogonality
    {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂˣ) (hnt : ∃ g₀ : G, (χ g₀ : ℂ) ≠ 1) :
    (∑ b : G, (χ b : ℂ)) = 0 ∧
    ((1 : ℂ) / (Fintype.card G : ℂ)) * (∑ b : G, (χ b : ℂ)) = 0 := by
  obtain ⟨g₀, hg₀⟩ := hnt
  set S : ℂ := ∑ b : G, (χ b : ℂ)
  have hshift : (χ g₀ : ℂ) * S = S := by
    calc (χ g₀ : ℂ) * S
        = ∑ b : G, (χ g₀ : ℂ) * (χ b : ℂ) := Finset.mul_sum Finset.univ _ _
      _ = ∑ b : G, (χ (g₀ * b) : ℂ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [map_mul, Units.val_mul]
      _ = ∑ b : G, (χ b : ℂ) :=
            Fintype.sum_equiv (Equiv.mulLeft g₀)
              (fun b => (χ (g₀ * b) : ℂ)) (fun b => (χ b : ℂ)) (fun _ => rfl)
  have hmul0 : ((χ g₀ : ℂ) - 1) * S = 0 := by
    linear_combination hshift
  have hne0 : (χ g₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hg₀
  have hS0 : S = 0 := (mul_eq_zero.mp hmul0).resolve_left hne0
  exact ⟨hS0, by rw [hS0, mul_zero]⟩

/-- Uniform-base quadratic character probability `ℙ(χ₀(b) = +1) = 1/2` (Corollary T1.2). -/
theorem uniform_base_quad_char_half_prob
    {G : Type*} [Group G] [Fintype G]
    (χ₀ : G →* ℤˣ) (hnt : ∃ g₀ : G, χ₀ g₀ = -1) :
    ((Finset.univ.filter (fun b : G => χ₀ b = 1)).card : ℝ) / (Fintype.card G : ℝ) = 1 / 2 := by
  have hcard := (card_eq_two_mul_card_ker_quad_char χ₀ hnt).1
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hreal : (Fintype.card G : ℝ) =
      2 * ((Finset.univ.filter (fun b : G => χ₀ b = 1)).card : ℝ) := by
    exact_mod_cast hcard
  field_simp [hG_pos.ne']
  linarith


-- ============================================================================
-- SECTION 4: Theorem 4 — GreedyPrimalSlide Coverage, Exact-SVP Specialization,
--            Babai Shortness, and Nontrivial-Root Preservation (Lemma 3.1)
-- ============================================================================

/-- **Theorem 4a (`GreedyPrimalSlide` Sublattice Coverage — Lemma 3.1 of `grh_regev_factoring.tex`):**
    If the stopping Gram-Schmidt norm obeys `‖b_{ℓ+1}^*‖ > Γ * T'` (`0 < Γ`), every vector
    `v ∈ ℒ \ S_ℓ` obeys `‖b_{ℓ+1}^*‖ ≤ Γ * ‖π_ℓ(v)‖`, and orthogonal projection is
    non-expansive (`‖π_ℓ(v)‖ ≤ ‖v‖`), then EVERY `v ∈ ℒ` with `‖v‖ ≤ T'` lies in `S_ℓ`. -/
theorem greedy_primal_slide_coverage
    {V : Type*} (L S : Set V) (norm_v proj_v : V → ℝ)
    (Γ T' b_next_star : ℝ)
    (hΓ : 0 < Γ)
    (hstop : Γ * T' < b_next_star)
    (hsvp : ∀ v ∈ L, v ∉ S → b_next_star ≤ Γ * proj_v v)
    (hproj : ∀ v ∈ L, proj_v v ≤ norm_v v) :
    ∀ v ∈ L, norm_v v ≤ T' → v ∈ S := by
  intro v hvL hvT
  by_contra hvS
  have h1 : b_next_star ≤ Γ * proj_v v := hsvp v hvL hvS
  have h2 : Γ * proj_v v ≤ Γ * norm_v v := mul_le_mul_of_nonneg_left (hproj v hvL) hΓ.le
  have h3 : Γ * norm_v v ≤ Γ * T' := mul_le_mul_of_nonneg_left hvT hΓ.le
  linarith

/-- **Theorem 4b (Exact-SVP Specialization `Γ = 1`):**
    When `k ≤ β`, `GreedyPrimalSlide` runs exact SVP (`Γ₁ = 1`), recovering every `v ∈ ℒ`
    with `‖v‖ ≤ T'` whenever `‖b_{ℓ+1}^*‖ > T'`. -/
theorem greedy_primal_slide_exact_svp_coverage
    {V : Type*} (L S : Set V) (norm_v proj_v : V → ℝ)
    (T' b_next_star : ℝ)
    (hstop : T' < b_next_star)
    (hsvp : ∀ v ∈ L, v ∉ S → b_next_star ≤ proj_v v)
    (hproj : ∀ v ∈ L, proj_v v ≤ norm_v v) :
    ∀ v ∈ L, norm_v v ≤ T' → v ∈ S :=
  greedy_primal_slide_coverage L S norm_v proj_v 1 T' b_next_star
    zero_lt_one (by simpa using hstop) (fun v hvL hvS => by simpa using hsvp v hvL hvS) hproj

/-- **Theorem 4c (Babai Size-Reduction Shortness Bound — Proof of Lemma 3.1):**
    If every retained Gram-Schmidt vector obeys `‖b_j^*‖² ≤ (Γ₁ * T')²` and every Babai
    size-reduction coefficient obeys `|μ_{i,j}| ≤ 1/2`, then
    `‖b_i‖² = ‖b_i^*‖² + ∑_{j < i} μ_{i,j}² ‖b_j^*‖² ≤ ((k + 3) / 4) * (Γ₁ * T')²`. -/
theorem greedy_primal_slide_babai_shortness
    {k : ℕ} (i : Fin k) (b_star_sq : Fin k → ℝ) (mu : Fin k → Fin k → ℝ)
    (Γ₁ T' : ℝ)
    (hb_nn : ∀ j, 0 ≤ b_star_sq j)
    (hb_le : ∀ j, b_star_sq j ≤ (Γ₁ * T') ^ 2)
    (hmu : ∀ j, |mu i j| ≤ 1 / 2) :
    b_star_sq i +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (mu i j) ^ 2 * b_star_sq j
      ≤ ((k + 3 : ℝ) / 4) * (Γ₁ * T') ^ 2 := by
  have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
      (mu i j) ^ 2 * b_star_sq j ≤ (1 / 4 : ℝ) * (Γ₁ * T') ^ 2 := by
    intro j _
    have hmu_sq : (mu i j) ^ 2 ≤ 1 / 4 := by
      have ⟨hlo, hhi⟩ := abs_le.mp (hmu j)
      nlinarith
    exact mul_le_mul hmu_sq (hb_le j) (hb_nn j) (by norm_num)
  have hsum_le :
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (mu i j) ^ 2 * b_star_sq j)
      ≤ ((Finset.univ.filter (fun j : Fin k => j.val < i.val)).card : ℝ) *
          ((1 / 4 : ℝ) * (Γ₁ * T') ^ 2) := by
    calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
                (1 / 4 : ℝ) * (Γ₁ * T') ^ 2 := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (Finset.univ.filter (fun j : Fin k => j.val < i.val)).card ≤ k - 1 := by
    have hsub : Finset.univ.filter (fun j : Fin k => j.val < i.val) ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; omega, Finset.mem_univ j⟩
    calc (Finset.univ.filter (fun j : Fin k => j.val < i.val)).card
        ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hk1 : 1 ≤ k := by have := i.isLt; omega
  have hcard_r : ((Finset.univ.filter (fun j : Fin k => j.val < i.val)).card : ℝ) ≤ (k : ℝ) - 1 := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hcard_le
  have hbi := hb_le i
  have hsq_nn : 0 ≤ (Γ₁ * T') ^ 2 := sq_nonneg _
  nlinarith

/-- **Theorem 4d (Deterministic Non-Trivial Root Preservation — Theorem T1 Proof):**
    If `ℒ₀` is a subgroup of `V` and the `GreedyPrimalSlide` output generators `gens` span a
    sublattice containing a vector `e ∉ ℒ₀`, then at least one generator `g ∈ gens` lies outside
    `ℒ₀` deterministically (zero separate `1/2` odd-order penalty). -/
theorem greedy_primal_slide_nontrivial_root_preserved
    {V : Type*} [AddCommGroup V] (L₀ : AddSubgroup V) (gens : Finset V) (e : V)
    (he_span : e ∈ AddSubgroup.closure (gens : Set V)) (he_not : e ∉ L₀) :
    ∃ g ∈ gens, g ∉ L₀ := by
  by_contra hall
  push Not at hall
  have hle : AddSubgroup.closure (gens : Set V) ≤ L₀ := by
    rw [AddSubgroup.closure_le]
    intro g hg
    exact hall g hg
  exact he_not (hle he_span)


-- ============================================================================
-- SECTION 5: Theorem 5 — Acciaro E₂ Fixed-Point-Free Involution Pairing
--            and Discrete Probability-Space Batch Union Bounds (Theorem T1)
-- ============================================================================

/-- **Theorem 5a (Exact Fixed-Point-Free Involution Pairing `{u, inv u}` — Lemma 4.1(2)):**
    Given any finite set `S : Finset U` and fixed-point-free involution `inv : U → U` on `S`,
    the set of unordered pairs `P := S.image (fun u => ({u, inv u} : Finset U))` partitions `S`
    into disjoint 2-element sets:
    1. `S.card = 2 * P.card`, and
    2. For every `inv`-invariant function `f : U → ℝ`, `∑ u ∈ S, f u = 2 * ∑ pair ∈ P, ...`,
       so any `pair`-level union bound `∀ u ∈ S, g {u, inv u} = f u` halves the sum identically. -/
theorem acciaro_e2_involution_pairing
    {U : Type*} [DecidableEq U] (S : Finset U) (inv : U → U)
    (hclosed : ∀ u ∈ S, inv u ∈ S)
    (hinvol : ∀ u ∈ S, inv (inv u) = u)
    (hfpf : ∀ u ∈ S, inv u ≠ u)
    (f : U → ℝ) (hfsym : ∀ u ∈ S, f (inv u) = f u)
    (g : Finset U → ℝ) (hg : ∀ u ∈ S, g ({u, inv u} : Finset U) = f u) :
    let P : Finset (Finset U) := S.image (fun u => ({u, inv u} : Finset U))
    S.card = 2 * P.card ∧
    (∑ u ∈ S, f u) = 2 * (∑ pair ∈ P, g pair) := by
  intro P
  have hbi : P.biUnion id = S := by
    ext x
    simp only [P, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨pair, ⟨u, huS, rfl⟩, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huS
      · exact hclosed u huS
    · intro hxS
      exact ⟨{x, inv x}, ⟨x, hxS, rfl⟩, by simp⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset U)) id := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [P, Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
    obtain ⟨u, huS, rfl⟩ := hp₁
    obtain ⟨v, hvS, rfl⟩ := hp₂
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
    apply hne
    rcases hxu with rfl | rfl <;> rcases hxv with h | h
    · subst h; rfl
    · rw [h, hinvol v hvS]; ext z; simp [or_comm]
    · rw [← h, hinvol u huS]; ext z; simp [or_comm]
    · have huv : u = v := by rw [← hinvol u huS, h, hinvol v hvS]
      subst huv; rfl
  have hpair_card : ∀ pair ∈ P, pair.card = 2 := by
    intro pair hp
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.card_pair_eq_two_iff.mpr (Ne.symm (hfpf u huS))
  have hcard : S.card = 2 * P.card := by
    rw [← hbi, Finset.card_biUnion hdisj]
    calc (∑ pair ∈ P, pair.card) = ∑ _pair ∈ P, 2 := Finset.sum_congr rfl hpair_card
      _ = P.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * P.card := mul_comm _ _
  have hsum : (∑ u ∈ S, f u) = 2 * (∑ pair ∈ P, g pair) := by
    rw [← hbi, Finset.sum_biUnion hdisj]
    have hterm : ∀ pair ∈ P, (∑ u ∈ pair, f u) = 2 * g pair := by
      intro pair hp
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hp
      have hne : u ≠ inv u := Ne.symm (hfpf u huS)
      rw [Finset.sum_pair hne, hfsym u huS, hg u huS]
      ring
    simp only [id_eq]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  exact ⟨hcard, hsum⟩

/-- **Theorem 5b (Acciaro `E₂` Paired Bound `< 2^(-q)` — Eq. (13) of `grh_regev_factoring.tex`):**
    If `|S| = 2 |P| ≤ detL - 1`, each unordered pair `{u, -u} ∈ P` has probability `≤ B`,
    and `B * (2^(q - 1) * detL) ≤ 1` (`detL ≥ 1`, `q ≥ 1`), then
    `∑ pair ∈ P, p_pair pair ≤ ((detL - 1) / 2) * B < 1 / 2^q`. -/
theorem acciaro_e2_paired_bound
    {α : Type*} (P : Finset α) (p_pair : α → ℝ) (detL q : ℕ) (B : ℝ)
    (hdet : 1 ≤ detL) (hq : 1 ≤ q) (hB_pos : 0 < B)
    (hP_card : 2 * P.card ≤ detL - 1)
    (hp : ∀ pair ∈ P, p_pair pair ≤ B)
    (hB_ub : B * ((2 : ℝ) ^ (q - 1) * (detL : ℝ)) ≤ 1) :
    (∑ pair ∈ P, p_pair pair) ≤ (((detL : ℝ) - 1) / 2) * B ∧
    (∑ pair ∈ P, p_pair pair) < 1 / (2 : ℝ) ^ q := by
  have hsum_le : (∑ pair ∈ P, p_pair pair) ≤ (P.card : ℝ) * B := by
    calc (∑ pair ∈ P, p_pair pair) ≤ ∑ _pair ∈ P, B := Finset.sum_le_sum hp
      _ = (P.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_r : (P.card : ℝ) ≤ ((detL : ℝ) - 1) / 2 := by
    have hnat : (2 * P.card : ℝ) ≤ ((detL - 1 : ℕ) : ℝ) := by exact_mod_cast hP_card
    rw [Nat.cast_sub hdet, Nat.cast_one] at hnat
    linarith
  have hstep1 : (∑ pair ∈ P, p_pair pair) ≤ (((detL : ℝ) - 1) / 2) * B :=
    le_trans hsum_le (mul_le_mul_of_nonneg_right hcard_r hB_pos.le)
  have hpow2 : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
    ring
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hstep2 : (((detL : ℝ) - 1) / 2) * B < 1 / (2 : ℝ) ^ q := by
    rw [lt_div_iff₀ h2q_pos]
    have hlhs : (((detL : ℝ) - 1) / 2) * B * (2 : ℝ) ^ q
        = B * ((2 : ℝ) ^ (q - 1) * (detL : ℝ)) - B * (2 : ℝ) ^ (q - 1) := by
      rw [hpow2]; ring
    have hsub_pos : 0 < B * (2 : ℝ) ^ (q - 1) := mul_pos hB_pos (by positivity)
    linarith
  exact ⟨hstep1, lt_of_le_of_lt hstep1 hstep2⟩

/-- Helper: 2-event union bound on a finite discrete measure space `(Ω, μ)`. -/
private theorem finset_sum_union_le_of_nonneg
    {Ω : Type*} [DecidableEq Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (A B : Finset Ω) :
    (∑ ω ∈ A ∪ B, μ ω) ≤ (∑ ω ∈ A, μ ω) + (∑ ω ∈ B, μ ω) := by
  have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := μ)
  have hinter : 0 ≤ ∑ ω ∈ A ∩ B, μ ω := Finset.sum_nonneg (fun ω _ => hμ ω)
  linarith

/-- **Theorem 5c (3-Term Discrete Probability-Space Batch Union Bound):**
    For any finite probability space `(Ω, μ)` (`μ ≥ 0`, `∑_{ω ∈ Ω} μ ω = 1`) and any three
    failure events `E₁, E₂, E₃ ⊆ Ω` with probabilities bounded by `p₁, p₂, p₃`, the
    complementary success event `Ω \ (E₁ ∪ E₂ ∪ E₃)` has probability
    `p_batch ≥ 1 - (p₁ + p₂ + p₃)`. -/
theorem t1_batch_union_bound
    {Ω : Type*} [DecidableEq Ω] (Ωset E₁ E₂ E₃ : Finset Ω) (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (htot : (∑ ω ∈ Ωset, μ ω) = 1)
    (hE₁ : E₁ ⊆ Ωset) (hE₂ : E₂ ⊆ Ωset) (hE₃ : E₃ ⊆ Ωset)
    (p₁ p₂ p₃ : ℝ)
    (hp₁ : (∑ ω ∈ E₁, μ ω) ≤ p₁)
    (hp₂ : (∑ ω ∈ E₂, μ ω) ≤ p₂)
    (hp₃ : (∑ ω ∈ E₃, μ ω) ≤ p₃) :
    1 - (p₁ + p₂ + p₃) ≤ ∑ ω ∈ Ωset \ (E₁ ∪ E₂ ∪ E₃), μ ω := by
  have hsub : E₁ ∪ E₂ ∪ E₃ ⊆ Ωset :=
    Finset.union_subset (Finset.union_subset hE₁ hE₂) hE₃
  have hsdiff :
      (∑ ω ∈ Ωset \ (E₁ ∪ E₂ ∪ E₃), μ ω) + (∑ ω ∈ E₁ ∪ E₂ ∪ E₃, μ ω) = 1 := by
    rw [Finset.sum_sdiff hsub, htot]
  have hu12 := finset_sum_union_le_of_nonneg μ hμ E₁ E₂
  have hu123 := finset_sum_union_le_of_nonneg μ hμ (E₁ ∪ E₂) E₃
  linarith

/-- **Theorem 5d (5-Term Theorem T1 Batch Union Bound — Eq. (17) of `grh_regev_factoring.tex`):**
    Exact 5-event union bound matching `(p_base, p_gen, p_spur, p_gauss, p_circ)`:
    `∑ ω ∈ Ω \ (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅), μ ω ≥ 1 - (p₁ + p₂ + p₃ + p₄ + p₅)`. -/
theorem t1_five_term_batch_union_bound
    {Ω : Type*} [DecidableEq Ω] (Ωset E₁ E₂ E₃ E₄ E₅ : Finset Ω) (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (htot : (∑ ω ∈ Ωset, μ ω) = 1)
    (hE₁ : E₁ ⊆ Ωset) (hE₂ : E₂ ⊆ Ωset) (hE₃ : E₃ ⊆ Ωset)
    (hE₄ : E₄ ⊆ Ωset) (hE₅ : E₅ ⊆ Ωset)
    (p₁ p₂ p₃ p₄ p₅ : ℝ)
    (hp₁ : (∑ ω ∈ E₁, μ ω) ≤ p₁) (hp₂ : (∑ ω ∈ E₂, μ ω) ≤ p₂)
    (hp₃ : (∑ ω ∈ E₃, μ ω) ≤ p₃) (hp₄ : (∑ ω ∈ E₄, μ ω) ≤ p₄)
    (hp₅ : (∑ ω ∈ E₅, μ ω) ≤ p₅) :
    1 - (p₁ + p₂ + p₃ + p₄ + p₅) ≤
      ∑ ω ∈ Ωset \ (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅), μ ω := by
  have hsub : E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ⊆ Ωset :=
    Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset (Finset.union_subset hE₁ hE₂) hE₃) hE₄) hE₅
  have hsdiff :
      (∑ ω ∈ Ωset \ (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅), μ ω) +
        (∑ ω ∈ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅, μ ω) = 1 := by
    rw [Finset.sum_sdiff hsub, htot]
  have h12 := finset_sum_union_le_of_nonneg μ hμ E₁ E₂
  have h123 := finset_sum_union_le_of_nonneg μ hμ (E₁ ∪ E₂) E₃
  have h1234 := finset_sum_union_le_of_nonneg μ hμ (E₁ ∪ E₂ ∪ E₃) E₄
  have h12345 := finset_sum_union_le_of_nonneg μ hμ (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅
  linarith

end ForShor2.RegevTheoryTheorems
