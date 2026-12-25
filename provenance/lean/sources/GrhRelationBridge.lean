import GrhRelationCore

/-!
# ForShor 2.0 GRH Relation, Lemma 2.2, Subgroup-Parseval, Corollary T1.2 & Pilatte v2 S5 Bridge
(`GrhRelationBridge.lean`)

Formal soundness, anti-promotion firewall, and bidirectional (`↔`) correspondence theorems over
the Charon/Aeneas-extracted shipped Verus kernel `GrhRelationCore.lean`
(`crates/kernel/forshor-kernel-grh-relation/src/lib.rs`).

Zero `sorry`, zero custom axioms, compiled with `-DwarningAsError=true`.
-/

namespace ForShor2.GrhRelationBridge

open Aeneas Aeneas.Std Result ControlFlow forshor_kernel_grh_relation

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with | ret x => rw [WP.spec_ok] at h; exact ⟨x, rfl, h⟩ | vis => simp at h | div => simp at h

private theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {y : β}
    (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases m using Result.cases with | ret x => simp at h; exact ⟨x, rfl, h⟩ | vis => simp at h | div => simp at h

private theorem ite_false_eq_true {c : Prop} [Decidable c] {m : Result Bool}
    (h : (if c then ok false else m) = ok true) : ¬c ∧ m = ok true := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact absurd (Result.ok_injective h) Bool.false_ne_true
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_none_eq_some {α : Type} {c : Prop} [Decidable c] {m : Result (Option α)} {y : α}
    (h : (if c then ok none else m) = ok (some y)) : ¬c ∧ m = ok (some y) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact absurd (Result.ok_injective h) (by simp)
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem u64_max_val : U64.max = 18446744073709551615 := by scalar_tac
private theorem u128_max_val : U128.max = 340282366920938463463374607431768211455 := by scalar_tac
private theorem cast_u64_u128_val (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by scalar_tac
private theorem cast_u128_u64_val (x : Std.U128) (hx : x.val < 2 ^ 64) : (UScalar.cast .U64 x).val = x.val := by
  have h : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
  rw [h, Nat.mod_eq_of_lt hx]
private theorem uscalar_add_ok {ty : UScalarTy} {a b r : UScalar ty} (h : a + b = ok r) : r.val = a.val + b.val := by
  have he := UScalar.add_equiv a b; rw [h] at he; exact he.2.1
private theorem uscalar_sub_ok {ty : UScalarTy} {a b r : UScalar ty} (h : a - b = ok r) :
    r.val = a.val - b.val ∧ b.val ≤ a.val := by
  have he := UScalar.sub_equiv a b; rw [h] at he; rcases he with ⟨h1, h2, _⟩; exact ⟨by omega, h1⟩
private theorem uscalar_mul_ok {ty : UScalarTy} {a b r : UScalar ty} (h : a * b = ok r) : r.val = a.val * b.val := by
  have he := UScalar.mul_equiv a b; change match (UScalar.mul a b).match with | _ => _ at he
  change UScalar.mul a b = ok r at h; rw [h] at he; exact he.2.1
private theorem uscalar_div_ok {ty : UScalarTy} {a b r : UScalar ty} (h : a / b = ok r) :
    r.val = a.val / b.val ∧ b.val ≠ 0 := by
  by_cases hb : b.val = 0
  · exfalso; change UScalar.div a b = ok r at h; unfold UScalar.div at h
    have hbv : b.bv = 0 := BitVec.eq_of_toNat_eq hb; simp [hbv] at h
  · obtain ⟨z, hz, hzv⟩ := UScalar.div_spec a hb
    have hr : r = z := Result.ok_injective (h.symm.trans hz); rw [hr]; exact ⟨hzv, hb⟩

-- ============================================================================
-- 1. Assumption & Assurance Anti-Promotion Firewall
-- ============================================================================

theorem s5_assumption_compatible_ok_iff (claimed_assump required_assump : Std.U8) :
    ∃ ok_b, assumption_compatible_ok claimed_assump required_assump = ok ok_b ∧
      (ok_b = true ↔ claimed_assump.val ≤ 2 ∧ required_assump.val ≤ 2 ∧ required_assump.val ≤ claimed_assump.val) :=
  wp_to_exists (by unfold assumption_compatible_ok; split_ifs <;> rw [WP.spec_ok] <;> scalar_tac)

/-- GRH (`1`) cannot claim Unconditional (`0`); HeuristicConj35 (`2`) cannot claim Unconditional or GRH. -/
theorem s5_assumption_no_downgrade :
    assumption_compatible_ok 0#u8 1#u8 = ok false ∧
    assumption_compatible_ok 0#u8 2#u8 = ok false ∧
    assumption_compatible_ok 1#u8 2#u8 = ok false := ⟨rfl, rfl, rfl⟩

def grhFirewallCap (req rnk : ℕ) (fb mx : Bool) (ct : ℕ) : ℕ :=
  if req = 2 ∨ rnk ≤ 1 then 0 else if rnk = 2 ∨ ct = 2 ∨ mx = true then 2 else if fb = true then 4 else 5

theorem s5_grh_assurance_firewall_ok_iff (g req clm rnk : Std.U8) (fb mx : Bool) (ct : Std.U8) :
    ∃ res, grh_assurance_firewall_ok g req clm rnk fb mx ct = ok res ∧
      (res.1 = true ↔ g.val ≤ 5 ∧ rnk.val ≤ 6 ∧ ct.val ≤ 2 ∧ clm.val ≤ 2 ∧ req.val ≤ 2 ∧
        req.val ≤ clm.val ∧ g.val ≤ grhFirewallCap req.val rnk.val fb mx ct.val) ∧
      (res.2 = true ↔ res.1 = true ∧ req.val = 0 ∧ clm.val = 0 ∧ 3 ≤ rnk.val ∧
        fb = false ∧ mx = false ∧ ct.val ≤ 1) :=
  wp_to_exists (by
    unfold grh_assurance_firewall_ok
    by_cases hg : g > 5#u8
    · rw [ite_eq_left hg, WP.spec_ok]; exact ⟨by scalar_tac, by simp⟩
    · rw [ite_eq_right hg]; by_cases hb : rnk > 6#u8
      · rw [ite_eq_left hb, WP.spec_ok]; exact ⟨by scalar_tac, by simp⟩
      · rw [ite_eq_right hb]; by_cases hc : ct >= 3#u8
        · rw [ite_eq_left hc, WP.spec_ok]; exact ⟨by scalar_tac, by simp⟩
        · rw [ite_eq_right hc]
          obtain ⟨ab, hab_ok, hab_iff⟩ := s5_assumption_compatible_ok_iff clm req
          rw [hab_ok, bind_ok]
          cases ab
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff, not_and]
            exact ⟨fun _ _ _ h1 h2 h3 _ => Bool.false_ne_true (hab_iff.mpr ⟨h1, h2, h3⟩), fun hf => False.elim hf⟩
          · simp only [↓reduceIte]; have ⟨hca, hra, hrc⟩ := hab_iff.mp rfl
            have hcap :
                (if req = 2#u8 then ok 0#u8 else if rnk <= 1#u8 then ok 0#u8 else if rnk = 2#u8 then ok 2#u8
                 else if ct = 2#u8 then ok 2#u8 else if mx then ok 2#u8 else if fb then ok 4#u8 else ok 5#u8)
                ⦃ cap => cap.val = grhFirewallCap req.val rnk.val fb mx ct.val ⦄ := by
              unfold grhFirewallCap; cases mx <;> cases fb <;> split_ifs <;> rw [WP.spec_ok] <;> first | rfl | (exfalso; scalar_tac)
            apply WP.spec_bind hcap; intro cap hcap_v
            split_ifs <;> rw [WP.spec_ok] <;> exact ⟨by rw [← hcap_v]; scalar_tac, by scalar_tac⟩)

/-- GRH (`1#u8`, required or claimed) can NEVER certify `unconditional_s5_eligible = true`. -/
theorem s5_firewall_grh_never_unconditional_s5 (g req clm rnk : Std.U8) (fb mx : Bool) (ct : Std.U8)
    (hgrh : req = 1#u8 ∨ clm = 1#u8) : ∃ ok_b, grh_assurance_firewall_ok g req clm rnk fb mx ct = ok (ok_b, false) := by
  obtain ⟨⟨ok_b, u⟩, hok, _, hu⟩ := s5_grh_assurance_firewall_ok_iff g req clm rnk fb mx ct
  have hf : u = false := by cases u with | false => rfl | true => exfalso; have ⟨_, hr0, hc0, _⟩ := hu.mp rfl; rcases hgrh with rfl | rfl <;> simp at hr0 hc0
  rw [hf] at hok; exact ⟨ok_b, hok⟩

/-- `HeuristicConj35` (`2#u8`) caps grade at `S0` and NEVER certifies `unconditional_s5_eligible = true`. -/
theorem s5_firewall_heuristic_s0_cap_and_no_s5 (g clm rnk : Std.U8) (fb mx : Bool) (ct : Std.U8) :
    ∃ ok_b, grh_assurance_firewall_ok g 2#u8 clm rnk fb mx ct = ok (ok_b, false) ∧ (ok_b = true → g.val = 0) := by
  obtain ⟨⟨ok_b, u⟩, hok, h1, hu⟩ := s5_grh_assurance_firewall_ok_iff g 2#u8 clm rnk fb mx ct
  have hf : u = false := by cases u with | false => rfl | true => exfalso; exact absurd (hu.mp rfl).2.1 (by decide)
  rw [hf] at hok; refine ⟨ok_b, hok, fun ht => ?_⟩
  have hle := (h1.mp ht).2.2.2.2.2.2; unfold grhFirewallCap at hle; have h2 : (2#u8 : Std.U8).val = 2 := rfl; simp [h2] at hle; exact hle

/-- BRBC/HvdH `MODEL` basis (`rnk = 2`), tier-2 coercion (`ct = 2`), or unverified MX enforce `S2` cap & no uncond S5. -/
theorem s5_firewall_model_coercion_mx_s2_cap (g req clm rnk : Std.U8) (fb mx : Bool) (ct : Std.U8)
    (hcap : rnk = 2#u8 ∨ ct = 2#u8 ∨ mx = true) :
    ∃ ok_b, grh_assurance_firewall_ok g req clm rnk fb mx ct = ok (ok_b, false) ∧ (ok_b = true → g.val ≤ 2) := by
  obtain ⟨⟨ok_b, u⟩, hok, h1, hu⟩ := s5_grh_assurance_firewall_ok_iff g req clm rnk fb mx ct
  have hf : u = false := by
    cases u with | false => rfl | true => exfalso; have ⟨_, _, _, hr3, _, hmx, hct⟩ := hu.mp rfl; rcases hcap with rfl | rfl | rfl <;> simp_all
  rw [hf] at hok; refine ⟨ok_b, hok, fun ht => ?_⟩
  have hle := (h1.mp ht).2.2.2.2.2.2; unfold grhFirewallCap at hle
  rcases hcap with rfl | rfl | rfl <;> (split_ifs at hle <;> first | omega | (exfalso; simp_all))

/-- RNS fallback (`used_fallback = true`) enforces `S4` ceiling and forbids `unconditional_s5_eligible = true`. -/
theorem s5_firewall_rns_fallback_s4_cap (g req clm rnk : Std.U8) (mx : Bool) (ct : Std.U8) :
    ∃ ok_b, grh_assurance_firewall_ok g req clm rnk true mx ct = ok (ok_b, false) ∧ (ok_b = true → g.val ≤ 4) := by
  obtain ⟨⟨ok_b, u⟩, hok, h1, hu⟩ := s5_grh_assurance_firewall_ok_iff g req clm rnk true mx ct
  have hf : u = false := by cases u with | false => rfl | true => exfalso; exact Bool.false_ne_true (hu.mp rfl).2.2.2.2.1.symm
  rw [hf] at hok; refine ⟨ok_b, hok, fun ht => ?_⟩
  have hle := (h1.mp ht).2.2.2.2.2.2; unfold grhFirewallCap at hle; split_ifs at hle <;> first | omega | contradiction

/-- Unbacked/symbolic basis (`agg_basis_rank ≤ 1`) enforces `S0` ceiling and forbids `unconditional_s5_eligible`. -/
theorem s5_firewall_low_basis_s0_cap (g req clm rnk : Std.U8) (fb mx : Bool) (ct : Std.U8) (hlow : rnk.val ≤ 1) :
    ∃ ok_b, grh_assurance_firewall_ok g req clm rnk fb mx ct = ok (ok_b, false) ∧ (ok_b = true → g.val = 0) := by
  obtain ⟨⟨ok_b, u⟩, hok, h1, hu⟩ := s5_grh_assurance_firewall_ok_iff g req clm rnk fb mx ct
  have hf : u = false := by cases u with | false => rfl | true => exfalso; have := (hu.mp rfl).2.2.2.1; omega
  rw [hf] at hok; refine ⟨ok_b, hok, fun ht => ?_⟩
  have hle := (h1.mp ht).2.2.2.2.2.2; unfold grhFirewallCap at hle; rw [ite_eq_left (Or.inr hlow)] at hle; omega

-- ============================================================================
-- 2. EHP (2022) GRH Prime Character Sum Certifier
-- ============================================================================

private theorem ehp_tail_le_half {log2_x_q32 lg_num denom neg_lb : Std.U64}
    (h : ((log2_x_q32 / 2#u64) >>= fun half => ((UScalar.cast .U128 lg_num) + (UScalar.cast .U128 denom)) >>= fun tot =>
      if UScalar.cast .U128 half <= tot then ok (some 0#u64) else (half - UScalar.cast .U64 tot) >>= fun r => ok (some r)) = ok (some neg_lb)) :
    neg_lb.val ≤ log2_x_q32.val / 2 := by
  obtain ⟨half, hhalf, h1⟩ := bind_eq_ok h
  have hhv := (uscalar_div_ok hhalf).1; have h2v : (2#u64 : Std.U64).val = 2 := rfl; rw [h2v] at hhv
  obtain ⟨tot, _, h2⟩ := bind_eq_ok h1
  by_cases hle : UScalar.cast .U128 half <= tot
  · rw [ite_eq_left hle] at h2; have := Option.some.inj (Result.ok_injective h2); subst this; exact Nat.zero_le _
  · rw [ite_eq_right hle] at h2; obtain ⟨res, hres, h3⟩ := bind_eq_ok h2
    have := Option.some.inj (Result.ok_injective h3); subst this; have := (uscalar_sub_ok hres).1; omega

/-- EHP GRH prime-sum bound refuses out-of-domain inputs and NEVER exceeds the GRH `X^{-1/2}` barrier. -/
theorem s5_ehp_neg_log2_lower_q32_sound (n_bits log2_x_q32 : Std.U64) :
    ((n_bits.val < 4 ∨ n_bits.val > 10000000 ∨ log2_x_q32.val < 17555519227) → ehp_neg_log2_lower_q32 n_bits log2_x_q32 = ok none) ∧
    (∀ neg_lb, ehp_neg_log2_lower_q32 n_bits log2_x_q32 = ok (some neg_lb) →
      4 ≤ n_bits.val ∧ n_bits.val ≤ 10000000 ∧ 17555519227 ≤ log2_x_q32.val ∧ neg_lb.val ≤ log2_x_q32.val / 2) := by
  constructor
  · intro hbad; unfold ehp_neg_log2_lower_q32
    by_cases h1 : n_bits < 4#u64
    · exact ite_eq_left h1
    · rw [ite_eq_right h1]; by_cases h2 : n_bits > 10000000#u64
      · exact ite_eq_left h2
      · rw [ite_eq_right h2]; exact ite_eq_left (by scalar_tac)
  · intro neg_lb h; unfold ehp_neg_log2_lower_q32 at h
    obtain ⟨hn1, h⟩ := ite_none_eq_some h; obtain ⟨hn2, h⟩ := ite_none_eq_some h; obtain ⟨hx1, h⟩ := ite_none_eq_some h
    refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_⟩
    simp only [lift, bind_ok] at h
    have htail : ∀ {denom : Std.U64} {v1 lnx_hi lnx_lo : Std.U128},
        (ehp_poly_f_q16 n_bits log2_x_q32 v1 lnx_hi lnx_lo >>= fun o7 =>
          match o7 with
          | none => ok none
          | some v8 =>
            (if v8 = 0#u128 then ok 1#u128 else ok v8) >>= fun v9 =>
            checked_mul_u128 lnx_hi v9 >>= fun o8 =>
            match o8 with
            | none => ok none
            | some v10 =>
              (if v10 = 0#u128 then ok 1#u128 else ok v10) >>= fun v11 =>
              log2_upper_u128_q32 v11 >>= fun o9 =>
              match o9 with
              | none => ok none
              | some v12 =>
                (32#u64 * 4294967296#u64) >>= fun off32 =>
                (if v12 > off32 then v12 - off32 else ok 0#u64) >>= fun lg_num =>
                (log2_x_q32 / 2#u64) >>= fun half =>
                ((UScalar.cast .U128 lg_num) + (UScalar.cast .U128 denom)) >>= fun tot =>
                if UScalar.cast .U128 half <= tot then ok (some 0#u64)
                else (half - UScalar.cast .U64 tot) >>= fun r => ok (some r)) = ok (some neg_lb) →
        neg_lb.val ≤ log2_x_q32.val / 2 := by
      intro _ _ _ _ ht
      obtain ⟨o7, _, ht⟩ := bind_eq_ok ht; cases o7 with | none => exact absurd (Result.ok_injective ht) (by simp) | some _ => ?_
      obtain ⟨_, _, ht⟩ := bind_eq_ok ht; obtain ⟨o8, _, ht⟩ := bind_eq_ok ht
      cases o8 with | none => exact absurd (Result.ok_injective ht) (by simp) | some _ => ?_
      obtain ⟨_, _, ht⟩ := bind_eq_ok ht; obtain ⟨o9, _, ht⟩ := bind_eq_ok ht
      cases o9 with | none => exact absurd (Result.ok_injective ht) (by simp) | some _ => ?_
      obtain ⟨_, _, ht⟩ := bind_eq_ok ht; obtain ⟨_, _, ht⟩ := bind_eq_ok ht; exact ehp_tail_le_half ht
    obtain ⟨o, _, h⟩ := bind_eq_ok h; cases o with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
    obtain ⟨o1, _, h⟩ := bind_eq_ok h; cases o1 with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
    obtain ⟨o2, _, h⟩ := bind_eq_ok h; cases o2 with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨o3, _, h⟩ := bind_eq_ok h
    cases o3 with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, h⟩ := ite_none_eq_some h
    obtain ⟨o4, _, h⟩ := bind_eq_ok h; cases o4 with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
    obtain ⟨o5, _, h⟩ := bind_eq_ok h; cases o5 with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨o6, _, h⟩ := bind_eq_ok h
    cases o6 with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, h⟩ := ite_none_eq_some h
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, h⟩ := ite_none_eq_some h; obtain ⟨gap, _, h⟩ := bind_eq_ok h
    by_cases hg0 : gap = 0#u64
    · rw [ite_eq_left hg0] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h; exact htail h
    · rw [ite_eq_right hg0] at h; by_cases hg34 : gap >= 34#u64
      · rw [ite_eq_left hg34] at h; exact htail h
      · rw [ite_eq_right hg34] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; exact htail h

theorem s5_ehp_grh_prime_sum_cert_ok_sound (n_bits log2_x_q32 target_neg_log2_q32 : Std.U64) :
    ((n_bits.val < 4 ∨ n_bits.val > 10000000 ∨ log2_x_q32.val < 17555519227) →
      ehp_grh_prime_sum_cert_ok n_bits log2_x_q32 target_neg_log2_q32 = ok false) ∧
    (ehp_grh_prime_sum_cert_ok n_bits log2_x_q32 target_neg_log2_q32 = ok true ↔
      ∃ neg_lb, ehp_neg_log2_lower_q32 n_bits log2_x_q32 = ok (some neg_lb) ∧ target_neg_log2_q32.val ≤ neg_lb.val) ∧
    (ehp_grh_prime_sum_cert_ok n_bits log2_x_q32 target_neg_log2_q32 = ok true →
      4 ≤ n_bits.val ∧ n_bits.val ≤ 10000000 ∧ 17555519227 ≤ log2_x_q32.val ∧ target_neg_log2_q32.val ≤ log2_x_q32.val / 2) := by
  have ⟨hnone, hlb⟩ := s5_ehp_neg_log2_lower_q32_sound n_bits log2_x_q32
  have hiff : ehp_grh_prime_sum_cert_ok n_bits log2_x_q32 target_neg_log2_q32 = ok true ↔
      ∃ neg_lb, ehp_neg_log2_lower_q32 n_bits log2_x_q32 = ok (some neg_lb) ∧ target_neg_log2_q32.val ≤ neg_lb.val := by
    unfold ehp_grh_prime_sum_cert_ok; constructor
    · intro h; obtain ⟨o, ho, hm⟩ := bind_eq_ok h
      cases o with | none => exact absurd (Result.ok_injective hm) Bool.false_ne_true
                   | some neg_lb => exact ⟨neg_lb, ho, decide_eq_true_eq.mp (Result.ok_injective hm)⟩
    · rintro ⟨neg_lb, ho, hle⟩; rw [ho, bind_ok]; exact congrArg ok (decide_eq_true hle)
  refine ⟨fun hbad => by unfold ehp_grh_prime_sum_cert_ok; rw [hnone hbad, bind_ok], hiff, fun ht => ?_⟩
  obtain ⟨neg_lb, ho, hle⟩ := hiff.mp ht; have ⟨h1, h2, h3, h4⟩ := hlb neg_lb ho; exact ⟨h1, h2, h3, le_trans hle h4⟩

-- ============================================================================
-- 3. Lemma 2.2: 2-Sylow Failure Bound & Finite Witness Replay
-- ============================================================================

private theorem pow2_u64_loop_spec (lim : Std.U64) (hlim : lim.val ≤ 33) :
    lemma_2_2_no_b0_fail_ok_loop lim 1#u64 0#u64 ⦃ pw => pw.val = 2 ^ lim.val ⦄ := by
  unfold lemma_2_2_no_b0_fail_ok_loop
  apply loop.spec_decr_nat (measure := fun st : Std.U64 × Std.U64 => lim.val - st.2.val)
    (inv := fun st : Std.U64 × Std.U64 => st.2.val ≤ lim.val ∧ st.1.val = 2 ^ st.2.val)
  · rintro ⟨pw0, j0⟩ ⟨hj0, hpw0⟩; dsimp only at hj0 hpw0 ⊢; unfold lemma_2_2_no_b0_fail_ok_loop.body
    by_cases hlt : j0 < lim
    · rw [ite_eq_left hlt]; have hjv : j0.val < lim.val := by scalar_tac
      have hp_le : 2 ^ j0.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2v : (2#u64 : Std.U64).val = 2 := rfl
      apply WP.spec_bind (U64.mul_spec (by rw [u64_max_val, hpw0, h2v]; omega)); intro pw1 hpw1
      apply WP.spec_bind (U64.add_spec (by rw [u64_max_val]; have : (1#u64).val = 1 := rfl; omega)); intro j1 hj1
      rw [WP.spec_ok]; dsimp only
      have hj1v : j1.val = j0.val + 1 := by have : (1#u64).val = 1 := rfl; omega
      exact ⟨⟨by omega, by rw [hpw1, hpw0, h2v, hj1v, Nat.pow_succ]⟩, by omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; dsimp only; have hjeq : j0.val = lim.val := by scalar_tac
      rw [hpw0, hjeq]
  · exact ⟨Nat.zero_le _, by decide⟩

def lemma22NoB0FailSpec (d e_neg fail_neg : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ 65536 ∧
  if e_neg = 18446744073709551615 then fail_neg ≤ d * 4294967296
  else let e_int := e_neg / 4294967296
       let pen := if e_int = 0 then 4294967296 else if e_int ≥ 34 then 1 else (6196328019 + 2 ^ e_int - 1) / 2 ^ e_int
       if pen ≥ 4294967296 then fail_neg = 0 else fail_neg ≤ d * (4294967296 - pen)

theorem s5_lemma_2_2_no_b0_fail_ok_iff (d e_grh fail_neg : Std.U64) :
    ∃ ok_b, lemma_2_2_no_b0_fail_ok d e_grh fail_neg = ok ok_b ∧
      (ok_b = true ↔ lemma22NoB0FailSpec d.val e_grh.val fail_neg.val) :=
  wp_to_exists (by
    unfold lemma_2_2_no_b0_fail_ok lemma22NoB0FailSpec
    by_cases hd0 : d = 0#u64
    · rw [ite_eq_left hd0, WP.spec_ok]; have : d.val = 0 := by rw [hd0]; rfl
      exact ⟨fun h => (by cases h), fun h => by omega⟩
    · rw [ite_eq_right hd0]; by_cases hdm : d > 65536#u64
      · rw [ite_eq_left hdm, WP.spec_ok]; have : d.val > 65536 := by scalar_tac
        exact ⟨fun h => (by cases h), fun h => by omega⟩
      · rw [ite_eq_right hdm]
        have hd1 : 1 ≤ d.val := by have : d.val ≠ 0 := fun h => hd0 (UScalar.eq_of_val_eq (by simpa using h)); omega
        have hdle : d.val ≤ 65536 := by scalar_tac
        have hcd := cast_u64_u128_val d; have hcf := cast_u64_u128_val fail_neg
        have hcq : (UScalar.cast .U128 4294967296#u64).val = 4294967296 := by decide
        by_cases hemax : e_grh = 18446744073709551615#u64
        · rw [ite_eq_left hemax]; simp only [lift, bind_ok]
          have hemv : e_grh.val = 18446744073709551615 := by rw [hemax]; rfl
          apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hcd, hcq]; omega)); intro i2 hi2
          rw [WP.spec_ok, ite_eq_left hemv, decide_eq_true_eq]
          exact ⟨fun h => ⟨hd1, hdle, by scalar_tac⟩, fun ⟨_, _, h⟩ => by scalar_tac⟩
        · rw [ite_eq_right hemax]
          have hem_ne : e_grh.val ≠ 18446744073709551615 := fun h => hemax (UScalar.eq_of_val_eq (by simpa using h))
          rw [ite_eq_right hem_ne]
          apply WP.spec_bind (U64.div_spec e_grh (by decide : (4294967296#u64 : Std.U64).val ≠ 0))
          intro e_int hei; have heiv : e_int.val = e_grh.val / 4294967296 := by simpa using hei
          by_cases he0 : e_int = 0#u64
          · rw [ite_eq_left he0, ite_eq_left le_rfl, WP.spec_ok]
            have h0 : e_grh.val / 4294967296 = 0 := by rw [← heiv, he0]; rfl
            simp only [h0, ↓reduceIte, le_refl, decide_eq_true_eq]
            exact ⟨fun h => ⟨hd1, hdle, by rw [h]; rfl⟩, fun ⟨_, _, h⟩ => UScalar.eq_of_val_eq (by simpa using h)⟩
          · rw [ite_eq_right he0]; have he_pos : e_int.val ≠ 0 := fun h => he0 (UScalar.eq_of_val_eq (by simpa using h))
            by_cases he34 : e_int >= 34#u64
            · rw [ite_eq_left he34, ite_eq_right (by decide : ¬(1#u64 >= 4294967296#u64))]
              have hge34 : e_grh.val / 4294967296 ≥ 34 := by rw [← heiv]; scalar_tac
              apply WP.spec_bind (U64.sub_spec (by decide : (1#u64 : Std.U64).val ≤ (4294967296#u64 : Std.U64).val))
              intro pd hpd; simp only [lift, bind_ok]; have hcpd := cast_u64_u128_val pd
              have hpdv : pd.val = 4294967295 := by have := hpd.1; have h1 : (4294967296#u64).val = 4294967296 := rfl; have h2 : (1#u64).val = 1 := rfl; omega
              apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hcd, hcpd, hpdv]; omega)); intro ach hach
              rw [WP.spec_ok, decide_eq_true_eq]
              simp only [show e_grh.val / 4294967296 ≠ 0 by omega, hge34, ↓reduceIte, show ¬(1 ≥ 4294967296) by decide]
              exact ⟨fun h => ⟨hd1, hdle, by scalar_tac⟩, fun ⟨_, _, h⟩ => by scalar_tac⟩
            · rw [ite_eq_right he34]; have he_lt34 : e_int.val < 34 := by scalar_tac
              apply WP.spec_bind (pow2_u64_loop_spec e_int (by omega)); intro pw hpw; simp only [lift, bind_ok]
              have hcpw := cast_u64_u128_val pw
              have hci : (UScalar.cast .U128 6196328019#u64).val = 6196328019 := by decide
              have hpw_pos : 1 ≤ pw.val := by rw [hpw]; exact Nat.one_le_pow _ _ (by norm_num)
              have hpw_le : pw.val ≤ 2 ^ 33 := by rw [hpw]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
              apply WP.spec_bind (U128.add_spec (by rw [u128_max_val, hci, hcpw]; omega)); intro i2 hi2
              apply WP.spec_bind (U128.sub_spec (by have : (1#u128).val = 1 := rfl; rw [hi2, hcpw]; omega)); intro i3 hi3
              apply WP.spec_bind (U128.div_spec i3 (by rw [hcpw]; omega)); intro i5 hi5
              have hi5v : i5.val = (6196328019 + 2 ^ e_int.val - 1) / 2 ^ e_int.val := by
                have h2 : (1#u128 : Std.U128).val = 1 := rfl; rw [hi5, hi3.1, hi2, hci, hcpw, hpw, h2]
              have hi5_le : i5.val ≤ 6196328019 := by
                rw [hi5v]; apply Nat.div_le_of_le_mul; have h1 : 1 ≤ 2 ^ e_int.val := Nat.one_le_pow _ _ (by norm_num); omega
              have hpenv : (UScalar.cast .U64 i5).val = (6196328019 + 2 ^ e_int.val - 1) / 2 ^ e_int.val := by
                rw [cast_u128_u64_val i5 (by omega), hi5v]
              simp only [show e_grh.val / 4294967296 ≠ 0 by omega, show ¬(e_grh.val / 4294967296 ≥ 34) by omega, ↓reduceIte]
              rw [← heiv]
              by_cases hpg : UScalar.cast .U64 i5 >= 4294967296#u64
              · rw [ite_eq_left hpg, WP.spec_ok, decide_eq_true_eq]
                have hge : (6196328019 + 2 ^ e_int.val - 1) / 2 ^ e_int.val ≥ 4294967296 := by rw [← hpenv]; scalar_tac
                rw [ite_eq_left hge]
                exact ⟨fun h => ⟨hd1, hdle, by rw [h]; rfl⟩, fun ⟨_, _, h⟩ => UScalar.eq_of_val_eq (by simpa using h)⟩
              · rw [ite_eq_right hpg]
                have hlt : (6196328019 + 2 ^ e_int.val - 1) / 2 ^ e_int.val < 4294967296 := by rw [← hpenv]; scalar_tac
                rw [ite_eq_right (by omega : ¬((6196328019 + 2 ^ e_int.val - 1) / 2 ^ e_int.val ≥ 4294967296))]
                apply WP.spec_bind (U64.sub_spec (by have : (4294967296#u64).val = 4294967296 := rfl; omega)); intro pd hpd
                have hcpd := cast_u64_u128_val pd
                have hpdv : pd.val = 4294967296 - (6196328019 + 2 ^ e_int.val - 1) / 2 ^ e_int.val := by
                  have : (4294967296#u64).val = 4294967296 := rfl; omega
                have hmulb : d.val * pd.val ≤ 65536 * 4294967296 := Nat.mul_le_mul hdle (by omega)
                apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hcd, hcpd]; omega)); intro ach hach
                rw [WP.spec_ok, decide_eq_true_eq]
                exact ⟨fun h => ⟨hd1, hdle, by scalar_tac⟩, fun ⟨_, _, h⟩ => by scalar_tac⟩)

/-- Unconditional uniform-base (`E = 0` via `u64::MAX`) exact `(1/2)^d` failure guard & upper barrier. -/
theorem s5_lemma_2_2_e0_and_barrier (d e_grh fail_neg : Std.U64) :
    ((1 ≤ d.val ∧ d.val ≤ 65536) →
      (lemma_2_2_no_b0_fail_ok d 18446744073709551615#u64 fail_neg = ok true ↔ fail_neg.val ≤ d.val * 4294967296)) ∧
    (lemma_2_2_no_b0_fail_ok d e_grh fail_neg = ok true → 1 ≤ d.val ∧ d.val ≤ 65536 ∧ fail_neg.val ≤ d.val * 4294967296) := by
  constructor
  · rintro ⟨hd1, hdle⟩; obtain ⟨b, hb, hiff⟩ := s5_lemma_2_2_no_b0_fail_ok_iff d 18446744073709551615#u64 fail_neg
    rw [hb]; unfold lemma22NoB0FailSpec at hiff; have hm : (18446744073709551615#u64 : Std.U64).val = 18446744073709551615 := rfl
    rw [hm, ite_eq_left rfl] at hiff
    exact ⟨fun h => (hiff.mp (Result.ok_injective h)).2.2, fun h => congrArg ok (hiff.mpr ⟨hd1, hdle, h⟩)⟩
  · intro h; obtain ⟨b, hb, hiff⟩ := s5_lemma_2_2_no_b0_fail_ok_iff d e_grh fail_neg
    have ⟨hd1, hdle, hsp⟩ := hiff.mp (Result.ok_injective (hb.symm.trans h)); refine ⟨hd1, hdle, ?_⟩
    by_cases hm : e_grh.val = 18446744073709551615
    · rw [ite_eq_left hm] at hsp; exact hsp
    · rw [ite_eq_right hm] at hsp; dsimp only at hsp
      set pen := if e_grh.val / 4294967296 = 0 then 4294967296 else if e_grh.val / 4294967296 ≥ 34 then 1 else (6196328019 + 2 ^ (e_grh.val / 4294967296) - 1) / 2 ^ (e_grh.val / 4294967296)
      by_cases hp : pen ≥ 4294967296
      · rw [ite_eq_left hp] at hsp; rw [hsp]; exact Nat.zero_le _
      · rw [ite_eq_right hp] at hsp; exact le_trans hsp (Nat.mul_le_mul_left d.val (Nat.sub_le _ _))

private theorem gcd_u64_spec (a b : Std.U64) : gcd_u64 a b ⦃ g => g.val = Nat.gcd a.val b.val ⦄ := by
  unfold gcd_u64 gcd_u64_loop
  apply loop.spec_decr_nat (measure := fun st : Std.U64 × Std.U64 => st.2.val)
    (inv := fun st : Std.U64 × Std.U64 => Nat.gcd st.1.val st.2.val = Nat.gcd a.val b.val)
  · rintro ⟨a1, b1⟩ hinv; dsimp only at hinv ⊢; unfold gcd_u64_loop.body
    by_cases hb : (b1 != 0#u64) = true
    · rw [ite_eq_left hb]
      have hnz : b1.val ≠ 0 := fun h => bne_iff_ne.mp hb (UScalar.eq_of_val_eq (by simpa using h))
      apply WP.spec_bind (UScalar.rem_spec a1 hnz); intro r hr; rw [WP.spec_ok]; dsimp only
      have hrv : r.val = a1.val % b1.val := by simpa using hr
      rw [hrv, Nat.gcd_comm b1.val, ← Nat.gcd_rec]
      exact ⟨by rw [Nat.gcd_comm]; exact hinv, Nat.mod_lt _ (Nat.pos_of_ne_zero hnz)⟩
    · rw [ite_eq_right hb, WP.spec_ok]; dsimp only
      have hb0 : b1.val = 0 := by
        have hbe : b1 = 0#u64 := (by by_contra hne; exact hb (bne_iff_ne.mpr hne))
        rw [hbe]; rfl
      rw [hb0, Nat.gcd_zero_right] at hinv; exact hinv
  · exact rfl

private theorem is_small_odd_prime_sound (p : Std.U64) :
    is_small_odd_prime p ⦃ ok_b => ok_b = true → 3 ≤ p.val ∧ p.val ≤ 1000000 ∧ p.val % 2 = 1 ∧ Nat.Prime p.val ⦄ := by
  unfold is_small_odd_prime
  by_cases hlt : p < 3#u64
  · rw [ite_eq_left hlt, WP.spec_ok]; intro h; cases h
  · rw [ite_eq_right hlt]; by_cases hgt : p > 1000000#u64
    · rw [ite_eq_left hgt, WP.spec_ok]; intro h; cases h
    · rw [ite_eq_right hgt]; have hp3 : 3 ≤ p.val := by scalar_tac
      have hple : p.val ≤ 1000000 := by scalar_tac
      apply WP.spec_bind (UScalar.rem_spec p (by decide : (2#u64 : Std.U64).val ≠ 0)); intro r hr
      have hrv : r.val = p.val % 2 := by simpa using hr
      by_cases hev : r = 0#u64
      · rw [ite_eq_left hev, WP.spec_ok]; intro h; cases h
      · rw [ite_eq_right hev]
        have hodd : p.val % 2 = 1 := by have : r.val ≠ 0 := fun h => hev (UScalar.eq_of_val_eq (by simpa using h)); omega
        have hprime_of : ∀ D : ℕ, D * D > p.val → (∀ k, 2 ≤ k → k < D → ¬(k ∣ p.val)) → Nat.Prime p.val := by
          intro D hD hnd; rw [Nat.prime_def_lt']; refine ⟨by omega, fun m hm2 _ ⟨q, hq⟩ => ?_⟩
          have hq2 : 2 ≤ q := by nlinarith
          by_cases hmD : m < D
          · exact hnd m hm2 hmD ⟨q, hq⟩
          · exact hnd q hq2 (by nlinarith) ⟨m, by rw [mul_comm]; exact hq⟩
        unfold is_small_odd_prime_loop
        apply loop.spec_decr_nat (measure := fun d1 : Std.U64 => 1002 - d1.val)
          (inv := fun d1 : Std.U64 => 3 ≤ d1.val ∧ d1.val ≤ 1002 ∧ d1.val % 2 = 1 ∧ ∀ k, 2 ≤ k → k < d1.val → ¬(k ∣ p.val))
        · intro d1 ⟨hd3, hdle, hdodd, hnd⟩; unfold is_small_odd_prime_loop.body
          by_cases h1000 : d1 <= 1000#u64
          · rw [ite_eq_left h1000]; have hd1000 : d1.val ≤ 1000 := by scalar_tac
            apply WP.spec_bind (U64.mul_spec (by rw [u64_max_val]; nlinarith)); intro sq hsq
            by_cases hsqgt : sq > p
            · rw [ite_eq_left hsqgt, WP.spec_ok]; intro _; exact ⟨hp3, hple, hodd, hprime_of d1.val (by rw [← hsq]; scalar_tac) hnd⟩
            · rw [ite_eq_right hsqgt]
              apply WP.spec_bind (UScalar.rem_spec p (by omega : d1.val ≠ 0)); intro rem hrem
              by_cases hrem0 : rem = 0#u64
              · rw [ite_eq_left hrem0, WP.spec_ok]; intro h; cases h
              · rw [ite_eq_right hrem0]
                have hnd_d1 : ¬(d1.val ∣ p.val) := by
                  intro ⟨q, hq⟩; apply hrem0; apply UScalar.eq_of_val_eq
                  have hrv' : rem.val = p.val % d1.val := by simpa using hrem
                  rw [hrv', hq, Nat.mul_mod_right]; rfl
                apply WP.spec_bind (U64.add_spec (by rw [u64_max_val]; have : (2#u64).val = 2 := rfl; omega))
                intro d2 hd2; rw [WP.spec_ok]; have hd2v : d2.val = d1.val + 2 := by have : (2#u64).val = 2 := rfl; omega
                refine ⟨⟨by omega, by omega, by omega, fun k hk2 hklt hkdv => ?_⟩, by omega⟩
                by_cases hke : k < d1.val
                · exact hnd k hk2 hke hkdv
                · by_cases hkeq : k = d1.val
                  · subst hkeq; exact hnd_d1 hkdv
                  · rcases hkdv with ⟨q, hq⟩; have hk2m : k % 2 = 0 := by omega
                    have hpm : p.val % 2 = 0 := by rw [hq, Nat.mul_mod, hk2m, zero_mul]; rfl
                    omega
          · rw [ite_eq_right h1000, WP.spec_ok]; intro _; have hd1001 : 1001 ≤ d1.val := by scalar_tac
            exact ⟨hp3, hple, hodd, hprime_of d1.val (by nlinarith) hnd⟩
        · refine ⟨by decide, by decide, by decide, fun k hk2 hk3 ⟨q, hq⟩ => ?_⟩
          have hk2eq : k = 2 := by have : (3#u64).val = 3 := rfl; omega
          subst hk2eq; omega

private theorem mod_mul_u64_spec (a b m : Std.U64) (hm : 2 ≤ m.val) :
    mod_mul_u64 a b m ⦃ r => r.val = (a.val * b.val) % m.val ∧ r.val < m.val ⦄ := by
  unfold mod_mul_u64; simp only [lift, bind_ok]
  have hca := cast_u64_u128_val a; have hcb := cast_u64_u128_val b; have hcm := cast_u64_u128_val m
  have ha : a.val ≤ 18446744073709551615 := by scalar_tac
  have hb : b.val ≤ 18446744073709551615 := by scalar_tac
  have hmb : (UScalar.cast .U128 a).val * (UScalar.cast .U128 b).val ≤ U128.max := by
    rw [u128_max_val, hca, hcb]; exact Nat.le_trans (Nat.mul_le_mul ha hb) (by norm_num)
  apply WP.spec_bind (U128.mul_spec hmb); intro prod hprod
  apply WP.spec_bind (UScalar.rem_spec prod (by rw [hcm]; omega)); intro rem hrem; rw [WP.spec_ok]
  have hremv : rem.val = (a.val * b.val) % m.val := by rw [hrem, hprod, hca, hcb, hcm]
  have hlt : rem.val < m.val := by rw [hremv]; exact Nat.mod_lt _ (by omega)
  have hm64 : m.val < 2 ^ 64 := by simpa using m.hBounds
  rw [cast_u128_u64_val rem (by omega)]; exact ⟨hremv, hlt⟩

private theorem mod_pow_u64_lt (base exp m : Std.U64) (hm : 2 ≤ m.val) : mod_pow_u64 base exp m ⦃ r => r.val < m.val ⦄ := by
  unfold mod_pow_u64
  apply WP.spec_bind (UScalar.rem_spec 1#u64 (by omega : m.val ≠ 0)); intro acc0 hacc0
  apply WP.spec_bind (UScalar.rem_spec base (by omega : m.val ≠ 0)); intro cur0 hcur0
  unfold mod_pow_u64_loop
  apply loop.spec_decr_nat (measure := fun st : Std.U64 × Std.U64 × Std.U64 => st.1.val)
    (inv := fun st : Std.U64 × Std.U64 × Std.U64 => st.2.1.val < m.val ∧ st.2.2.val < m.val)
  · rintro ⟨e1, a1, c1⟩ ⟨ha1, hc1⟩; dsimp only at ha1 hc1 ⊢; unfold mod_pow_u64_loop.body
    by_cases hgt : e1 > 0#u64
    · rw [ite_eq_left hgt]; have hepos : 0 < e1.val := by scalar_tac
      apply WP.spec_bind (UScalar.rem_spec e1 (by decide : (2#u64 : Std.U64).val ≠ 0)); intro rem _
      have ha2 : (if rem = 1#u64 then mod_mul_u64 a1 c1 m else ok a1) ⦃ a2 => a2.val < m.val ⦄ := by
        split_ifs
        · exact WP.spec_mono (mod_mul_u64_spec a1 c1 m hm) (fun _ h => h.2)
        · rw [WP.spec_ok]; exact ha1
      apply WP.spec_bind ha2; intro a2 ha2lt; apply WP.spec_bind (mod_mul_u64_spec c1 c1 m hm); intro c2 hc2
      apply WP.spec_bind (U64.div_spec e1 (by decide : (2#u64 : Std.U64).val ≠ 0)); intro e2 he2
      rw [WP.spec_ok]; dsimp only; have : e2.val = e1.val / 2 := by simpa using he2
      exact ⟨⟨ha2lt, hc2.2⟩, by omega⟩
    · rw [ite_eq_right hgt, WP.spec_ok]; exact ha1
  · exact ⟨by rw [show acc0.val = 1 % m.val by simpa using hacc0]; exact Nat.mod_lt _ (by omega),
           by rw [show cur0.val = base.val % m.val by simpa using hcur0]; exact Nat.mod_lt _ (by omega)⟩

/-- Number-theoretic soundness of Lemma 2.2 finite 2-Sylow witness replay (`p, q` distinct odd primes, `s^2 ≡ 1`, nontrivial gcd). -/
theorem s5_lemma_2_2_small_witness_ok_sound (n p q b : Std.U64) (h : lemma_2_2_small_witness_ok n p q b = ok true) :
    Nat.Prime p.val ∧ Nat.Prime q.val ∧ p.val ≠ q.val ∧ 3 ≤ p.val ∧ p.val ≤ 1000000 ∧
    3 ≤ q.val ∧ q.val ≤ 1000000 ∧ n.val = p.val * q.val ∧ 1 ≤ b.val ∧ b.val < n.val ∧ Nat.gcd b.val n.val = 1 ∧
    ∃ s, (s * s) % n.val = 1 ∧ 2 ≤ s ∧ s < n.val - 1 ∧ 1 < Nat.gcd (s - 1) n.val ∧ Nat.gcd (s - 1) n.val < n.val := by
  unfold lemma_2_2_small_witness_ok at h; obtain ⟨b1, hb1_ok, h⟩ := bind_eq_ok h
  cases b1 with | false => exact absurd (Result.ok_injective h) Bool.false_ne_true | true => ?_
  simp only [↓reduceIte] at h
  obtain ⟨_, hb1_eq, hb1_sp⟩ := wp_to_exists (is_small_odd_prime_sound p)
  have ⟨hp3, hple, _, hpP⟩ := hb1_sp (Result.ok_injective (hb1_eq.symm.trans hb1_ok))
  obtain ⟨b2, hb2_ok, h⟩ := bind_eq_ok h
  cases b2 with | false => exact absurd (Result.ok_injective h) Bool.false_ne_true | true => ?_
  simp only [↓reduceIte] at h
  obtain ⟨_, hb2_eq, hb2_sp⟩ := wp_to_exists (is_small_odd_prime_sound q)
  have ⟨hq3, hqle, _, hqP⟩ := hb2_sp (Result.ok_injective (hb2_eq.symm.trans hb2_ok))
  obtain ⟨hpq, h⟩ := ite_false_eq_true h; have hpne : p.val ≠ q.val := fun he => hpq (UScalar.eq_of_val_eq he)
  obtain ⟨pq, hpq_ok, h⟩ := bind_eq_ok h; obtain ⟨hnpq_ne, h⟩ := ite_false_eq_true h
  have hnpq : n.val = p.val * q.val := by
    have hnpq' : n = pq := (by by_contra hne; exact hnpq_ne (bne_iff_ne.mpr hne))
    rw [hnpq', uscalar_mul_ok hpq_ok]
  have hn9 : 9 ≤ n.val := by nlinarith
  obtain ⟨hb0, h⟩ := ite_false_eq_true h; obtain ⟨hblt', h⟩ := ite_false_eq_true h
  have hb1' : 1 ≤ b.val := by have : b.val ≠ 0 := fun he => hb0 (UScalar.eq_of_val_eq (by simpa using he)); omega
  have hblt : b.val < n.val := by scalar_tac
  obtain ⟨gbn, hgbn_ok, h⟩ := bind_eq_ok h; obtain ⟨hg1, h⟩ := ite_false_eq_true h
  have hcop : Nat.gcd b.val n.val = 1 := by
    obtain ⟨g', hg', hgv⟩ := wp_to_exists (gcd_u64_spec b n)
    have h1 : gbn = 1#u64 := by by_contra hne; exact hg1 (bne_iff_ne.mpr hne)
    rw [← hgv, ← Result.ok_injective (hgbn_ok.symm.trans hg'), h1]; rfl
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨om1, tw⟩, _, h⟩ := bind_eq_ok h; dsimp only [Aeneas.Std.uncurry] at h
  obtain ⟨x0, hx0_ok, h⟩ := bind_eq_ok h; obtain ⟨x0', hx0', hx0lt⟩ := wp_to_exists (mod_pow_u64_lt b om1 n (by omega))
  have hx0_id : x0 = x0' := Result.ok_injective (hx0_ok.symm.trans hx0'); subst hx0_id
  have hloop : lemma_2_2_small_witness_ok_loop1 n tw x0 0#u64
      ⦃ res => res = true → ∃ s, (s * s) % n.val = 1 ∧ 2 ≤ s ∧ s < n.val - 1 ∧ 1 < Nat.gcd (s - 1) n.val ∧ Nat.gcd (s - 1) n.val < n.val ⦄ := by
    unfold lemma_2_2_small_witness_ok_loop1
    apply loop.spec_decr_nat (measure := fun st : Std.U64 × Std.U64 => tw.val - st.2.val)
      (inv := fun st : Std.U64 × Std.U64 => st.2.val ≤ tw.val ∧ st.1.val < n.val)
    · rintro ⟨x1, k1⟩ ⟨hk1, hx1lt⟩; dsimp only at hk1 hx1lt ⊢; unfold lemma_2_2_small_witness_ok_loop1.body
      by_cases hlt : k1 < tw
      · rw [ite_eq_left hlt]; have hkv : k1.val < tw.val := by scalar_tac
        apply WP.spec_bind (mod_mul_u64_spec x1 x1 n (by omega)); intro sq ⟨hsqeq, hsqlt⟩
        have hstep : (do let k2 ← k1 + 1#u64; ok (cont (sq, k2)))
            ⦃ r => match r with
              | done y => y = true → ∃ s, (s * s) % n.val = 1 ∧ 2 ≤ s ∧ s < n.val - 1 ∧ 1 < Nat.gcd (s - 1) n.val ∧ Nat.gcd (s - 1) n.val < n.val
              | cont x' => (x'.2.val ≤ tw.val ∧ x'.1.val < n.val) ∧ tw.val - x'.2.val < tw.val - k1.val ⦄ := by
          have htwb : tw.val ≤ U64.max := by scalar_tac
          have h1v : (1#u64 : Std.U64).val = 1 := rfl
          apply WP.spec_bind (U64.add_spec (by omega)); intro k2 hk2; rw [WP.spec_ok]; dsimp only
          have : k2.val = k1.val + 1 := by omega
          exact ⟨⟨by omega, hsqlt⟩, by omega⟩
        by_cases hsq1 : sq = 1#u64
        · rw [ite_eq_left hsq1]; by_cases hx2 : x1 >= 2#u64
          · rw [ite_eq_left hx2]; apply WP.spec_bind (U64.sub_spec (by have : (1#u64).val = 1 := rfl; omega)); intro nm1 hnm1
            by_cases hxne : (x1 != nm1) = true
            · rw [ite_eq_left hxne]; have hx1ge2 : 2 ≤ x1.val := by scalar_tac
              have hx1ne : x1.val ≠ n.val - 1 := by
                intro heq; apply (bne_iff_ne.mp hxne); apply UScalar.eq_of_val_eq
                have hnm1v : nm1.val = n.val - 1 := by have : (1#u64).val = 1 := rfl; omega
                omega
              apply WP.spec_bind (U64.sub_spec (by have : (1#u64).val = 1 := rfl; omega)); intro xm1 hxm1
              apply WP.spec_bind (gcd_u64_spec xm1 n); intro g hg
              have hgv : g.val = Nat.gcd (x1.val - 1) n.val := by
                have hxm1v : xm1.val = x1.val - 1 := by have : (1#u64).val = 1 := rfl; omega
                rw [hg, hxm1v]
              by_cases hg1' : g > 1#u64
              · rw [ite_eq_left hg1']; by_cases hgn : g < n
                · rw [ite_eq_left hgn, WP.spec_ok]; intro _; exact ⟨x1.val, by rw [← hsqeq, hsq1]; rfl, hx1ge2, by omega, by rw [← hgv]; scalar_tac, by rw [← hgv]; scalar_tac⟩
                · rw [ite_eq_right hgn]; exact WP.spec_mono hstep (fun cf => by cases cf <;> exact id)
              · rw [ite_eq_right hg1']; exact WP.spec_mono hstep (fun cf => by cases cf <;> exact id)
            · rw [ite_eq_right hxne]; exact WP.spec_mono hstep (fun cf => by cases cf <;> exact id)
          · rw [ite_eq_right hx2]; exact WP.spec_mono hstep (fun cf => by cases cf <;> exact id)
        · rw [ite_eq_right hsq1]; exact WP.spec_mono hstep (fun cf => by cases cf <;> exact id)
      · rw [ite_eq_right hlt, WP.spec_ok]; intro hf; cases hf
    · exact ⟨Nat.zero_le _, hx0lt⟩
  obtain ⟨res, hres_ok, hres_sp⟩ := wp_to_exists hloop
  exact ⟨hpP, hqP, hpne, hp3, hple, hq3, hqle, hnpq, hb1', hblt, hcop, hres_sp (Result.ok_injective (hres_ok.symm.trans h))⟩

-- ============================================================================
-- 4. Subgroup-Parseval (T1.2, T2', T1') & Pilatte (v1 / v2 T2) Certifiers
-- ============================================================================

private theorem subgroup_parseval_min_l1_sound {d r log2_rho_neg neg_wr neg_wl v : Std.U64} {is_t1p : Bool}
    (h : subgroup_parseval_min_log2_l1_q32 d r log2_rho_neg neg_wr neg_wl is_t1p = ok (some v)) :
    1 ≤ d.val ∧ d.val ≤ 65536 ∧ 1 ≤ r.val ∧ r.val ≤ 4096 ∧ log2_rho_neg.val + neg_wl.val + 65536 ≤ v.val := by
  unfold subgroup_parseval_min_log2_l1_q32 at h
  obtain ⟨h1, h⟩ := ite_none_eq_some h; obtain ⟨h2, h⟩ := ite_none_eq_some h
  obtain ⟨h3, h⟩ := ite_none_eq_some h; obtain ⟨h4, h⟩ := ite_none_eq_some h
  refine ⟨by have : d.val ≠ 0 := fun he => h1 (UScalar.eq_of_val_eq (by simpa using he)); omega, by scalar_tac,
          by have : r.val ≠ 0 := fun he => h3 (UScalar.eq_of_val_eq (by simpa using he)); omega, by scalar_tac, ?_⟩
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨l1a, hl1a, h⟩ := bind_eq_ok h
  have hl1av : l1a.val = log2_rho_neg.val + neg_wl.val := by rw [uscalar_add_ok hl1a, cast_u64_u128_val, cast_u64_u128_val]
  obtain ⟨o, _, h⟩ := bind_eq_ok h; cases o with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have hfin : ∀ {l1b : Std.U128},
      ((if l1a >= l1b then ok l1a else ok l1b) >>= fun best => (best + 65536#u128) >>= fun out128 =>
        if out128 > 18446744073709551615#u128 then ok none else ok (some (UScalar.cast .U64 out128))) = ok (some v) →
      log2_rho_neg.val + neg_wl.val + 65536 ≤ v.val := by
    intro l1b hf; obtain ⟨best, hbest, hf⟩ := bind_eq_ok hf
    have hbl : l1a.val ≤ best.val := by
      by_cases hge : l1a >= l1b
      · rw [ite_eq_left hge] at hbest; have := Result.ok_injective hbest; subst this; exact le_rfl
      · rw [ite_eq_right hge] at hbest; have := Result.ok_injective hbest; subst this; scalar_tac
    obtain ⟨out128, hout, hf⟩ := bind_eq_ok hf; obtain ⟨hle, hf⟩ := ite_none_eq_some hf
    have houtv : out128.val = best.val + 65536 := by rw [uscalar_add_ok hout]; rfl
    have hle64 : out128.val ≤ 18446744073709551615 := by scalar_tac
    have hv := Option.some.inj (Result.ok_injective hf); subst hv; rw [cast_u128_u64_val out128 (by omega), houtv]; omega
  by_cases hr1 : r = 1#u64
  · rw [ite_eq_left hr1] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; exact hfin h
  · rw [ite_eq_right hr1] at h; by_cases hr18 : r >= 18#u64
    · rw [ite_eq_left hr18] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨o1, _, h⟩ := bind_eq_ok h
      cases o1 with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; exact hfin h
    · rw [ite_eq_right hr18] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨o1, _, h⟩ := bind_eq_ok h
      cases o1 with | none => exact absurd (Result.ok_injective h) (by simp) | some _ => ?_
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; exact hfin h

/-- Corollary T1.2 unconditional uniform-base certifier soundness (`E = 0` uniform bases). -/
theorem s5_uncond_uniform_t12_cert_ok_sound (n d r q_w log2_t_q32 : Std.U64)
    (h : uncond_uniform_t12_cert_ok n d r q_w log2_t_q32 = ok true) :
    16 ≤ n.val ∧ n.val ≤ 10000000 ∧ 2 ≤ d.val ∧ d.val ≤ 65536 ∧ 1 ≤ r.val ∧ r.val ≤ 4096 ∧
    d.val ≤ q_w.val ∧ q_w.val ≤ 65536 ∧
    ((n.val + q_w.val) * 4294967296 + d.val - 1) / d.val + 4294967296 + 6807362106 + 65536 ≤ log2_t_q32.val := by
  unfold uncond_uniform_t12_cert_ok at h
  obtain ⟨g1, h⟩ := ite_false_eq_true h; obtain ⟨g2, h⟩ := ite_false_eq_true h
  obtain ⟨g3, h⟩ := ite_false_eq_true h; obtain ⟨g4, h⟩ := ite_false_eq_true h
  obtain ⟨g5, h⟩ := ite_false_eq_true h; obtain ⟨g6, h⟩ := ite_false_eq_true h
  obtain ⟨g7, h⟩ := ite_false_eq_true h; obtain ⟨g8, h⟩ := ite_false_eq_true h
  simp only [lift, bind_ok] at h
  obtain ⟨_, hnpq, h⟩ := bind_eq_ok h; obtain ⟨_, hi3, h⟩ := bind_eq_ok h; obtain ⟨_, hi5, h⟩ := bind_eq_ok h
  obtain ⟨_, hi6, h⟩ := bind_eq_ok h; obtain ⟨_, hi8, h⟩ := bind_eq_ok h; obtain ⟨rho128, hrho, h⟩ := bind_eq_ok h
  obtain ⟨hle, h⟩ := ite_false_eq_true h
  have hrho_eq : rho128.val = ((n.val + q_w.val) * 4294967296 + d.val - 1) / d.val + 4294967296 := by
    have hq : (4294967296#u64 : Std.U64).val = 4294967296 := rfl; have h1 : (1#u128 : Std.U128).val = 1 := rfl
    simp only [uscalar_add_ok hrho, (uscalar_div_ok hi8).1, (uscalar_sub_ok hi6).1, uscalar_add_ok hi5,
               uscalar_mul_ok hi3, uscalar_add_ok hnpq, cast_u64_u128_val, hq, h1]
  have hle64 : rho128.val ≤ 18446744073709551615 := by scalar_tac
  obtain ⟨o, ho, h⟩ := bind_eq_ok h; cases o with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some v => ?_
  have hl1 := (subgroup_parseval_min_l1_sound ho).2.2.2.2
  obtain ⟨o1, _, h⟩ := bind_eq_ok h; cases o1 with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some _ => ?_
  obtain ⟨o2, _, h⟩ := bind_eq_ok h; cases o2 with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some _ => ?_
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨min_t, hmt, h⟩ := bind_eq_ok h
  have hge : min_t.val ≤ (UScalar.cast .U128 log2_t_q32).val := decide_eq_true_eq.mp (Result.ok_injective h)
  have hmtv := uscalar_add_ok hmt; rw [cast_u64_u128_val] at hge hmtv
  have hwl : (6807362106#u64 : Std.U64).val = 6807362106 := rfl
  rw [cast_u128_u64_val rho128 (by omega), hrho_eq, hwl] at hl1
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
         by have : r.val ≠ 0 := fun he => g5 (UScalar.eq_of_val_eq (by simpa using he)); omega,
         by scalar_tac, by scalar_tac, by scalar_tac, by omega⟩

/-- Subgroup-Parseval Theorem 2' (`q_w` general) soundness: enforces EHP GRH prime-sum cert & `log2_t` lower bound. -/
theorem s5_subgroup_parseval_t2p_cert_qw_ok_sound (n d r q_w log2_x_q32 log2_t_q32 : Std.U64)
    (h : subgroup_parseval_t2p_cert_qw_ok n d r q_w log2_x_q32 log2_t_q32 = ok true) :
    256 ≤ n.val ∧ n.val ≤ 10000000 ∧ 2 ≤ d.val ∧ d.val ≤ 65536 ∧
    1 ≤ r.val ∧ r.val ≤ 4096 ∧ 1 ≤ q_w.val ∧ q_w.val ≤ 65536 ∧ 17555519227 ≤ log2_x_q32.val ∧
    let rho_neg := ((n.val + q_w.val) * 4294967296 + d.val - 1) / d.val + 4294967296
    (∃ target_ehp : Std.U64, target_ehp.val = rho_neg + 4947815612 ∧ ehp_grh_prime_sum_cert_ok n log2_x_q32 target_ehp = ok true) ∧
    rho_neg + 4947815612 ≤ log2_x_q32.val / 2 ∧ rho_neg + 14267572528 + 65536 ≤ log2_t_q32.val := by
  unfold subgroup_parseval_t2p_cert_qw_ok at h
  obtain ⟨g1, h⟩ := ite_false_eq_true h; obtain ⟨g2, h⟩ := ite_false_eq_true h
  obtain ⟨g3, h⟩ := ite_false_eq_true h; obtain ⟨g4, h⟩ := ite_false_eq_true h
  obtain ⟨g5, h⟩ := ite_false_eq_true h; obtain ⟨g6, h⟩ := ite_false_eq_true h
  obtain ⟨g7, h⟩ := ite_false_eq_true h; obtain ⟨g8, h⟩ := ite_false_eq_true h
  simp only [lift, bind_ok] at h
  obtain ⟨_, hnpq, h⟩ := bind_eq_ok h; obtain ⟨_, hi3, h⟩ := bind_eq_ok h; obtain ⟨_, hi5, h⟩ := bind_eq_ok h
  obtain ⟨_, hi6, h⟩ := bind_eq_ok h; obtain ⟨_, hi8, h⟩ := bind_eq_ok h; obtain ⟨rho128, hrho, h⟩ := bind_eq_ok h
  obtain ⟨tgt128, htgt, h⟩ := bind_eq_ok h; obtain ⟨hle, h⟩ := ite_false_eq_true h
  have htgt_le : tgt128.val ≤ 18446744073709551615 := by scalar_tac
  have htgt_eq : tgt128.val = rho128.val + 4947815612 := by rw [uscalar_add_ok htgt, cast_u64_u128_val]; rfl
  have hrho_eq : rho128.val = ((n.val + q_w.val) * 4294967296 + d.val - 1) / d.val + 4294967296 := by
    have hq : (4294967296#u64 : Std.U64).val = 4294967296 := rfl; have h1 : (1#u128 : Std.U128).val = 1 := rfl
    simp only [uscalar_add_ok hrho, (uscalar_div_ok hi8).1, (uscalar_sub_ok hi6).1, uscalar_add_ok hi5,
               uscalar_mul_ok hi3, uscalar_add_ok hnpq, cast_u64_u128_val, hq, h1]
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with | false => exact absurd (Result.ok_injective h) Bool.false_ne_true | true => ?_
  rw [ite_eq_left rfl] at h
  have hcast_tgt : (UScalar.cast .U64 tgt128).val = ((n.val + q_w.val) * 4294967296 + d.val - 1) / d.val + 4294967296 + 4947815612 := by
    rw [cast_u128_u64_val tgt128 (by omega), htgt_eq, hrho_eq]
  have ⟨_, _, hx17, hsqrt⟩ := (s5_ehp_grh_prime_sum_cert_ok_sound n log2_x_q32 (UScalar.cast .U64 tgt128)).2.2 hb
  rw [hcast_tgt] at hsqrt
  obtain ⟨o, ho, h⟩ := bind_eq_ok h; cases o with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some v => ?_
  have hl1 := (subgroup_parseval_min_l1_sound ho).2.2.2.2
  obtain ⟨o1, _, h⟩ := bind_eq_ok h; cases o1 with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some _ => ?_
  obtain ⟨o2, _, h⟩ := bind_eq_ok h; cases o2 with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some _ => ?_
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨min_t, hmt, h⟩ := bind_eq_ok h
  have hge : min_t.val ≤ (UScalar.cast .U128 log2_t_q32).val := decide_eq_true_eq.mp (Result.ok_injective h)
  have hmtv := uscalar_add_ok hmt; rw [cast_u64_u128_val] at hge hmtv
  have hwl : (14267572528#u64 : Std.U64).val = 14267572528 := rfl
  rw [cast_u128_u64_val rho128 (by omega), hrho_eq, hwl] at hl1
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
    by have : r.val ≠ 0 := fun he => g5 (UScalar.eq_of_val_eq (by simpa using he)); omega, by scalar_tac,
    by have : q_w.val ≠ 0 := fun he => g7 (UScalar.eq_of_val_eq (by simpa using he)); omega, by scalar_tac,
    hx17, ⟨UScalar.cast .U64 tgt128, hcast_tgt, hb⟩, hsqrt, by omega⟩

/-- Standard Subgroup-Parseval Theorem 2' (`d ≥ 4`, `q_w = 1`) exact characterization. -/
theorem s5_subgroup_parseval_t2p_cert_ok_iff (n d r log2_x_q32 log2_t_q32 : Std.U64) :
    subgroup_parseval_t2p_cert_ok n d r log2_x_q32 log2_t_q32 = ok true ↔
      4 ≤ d.val ∧ subgroup_parseval_t2p_cert_qw_ok n d r 1#u64 log2_x_q32 log2_t_q32 = ok true := by
  unfold subgroup_parseval_t2p_cert_ok
  by_cases hd : d < 4#u64
  · rw [ite_eq_left hd]; exact ⟨fun h => absurd (Result.ok_injective h) Bool.false_ne_true, fun ⟨_, _⟩ => by exfalso; scalar_tac⟩
  · rw [ite_eq_right hd]; exact ⟨fun h => ⟨by scalar_tac, h⟩, fun h => h.2⟩

/-- Subgroup-Parseval Theorem 1' (short basis + vector) soundness: EHP GRH cert & `log2_t_basis ≤ log2_t_vec`. -/
theorem s5_subgroup_parseval_t1p_cert_ok_sound (n d log2_x_q32 log2_t_basis_q32 log2_t_vec_q32 : Std.U64)
    (h : subgroup_parseval_t1p_cert_ok n d log2_x_q32 log2_t_basis_q32 log2_t_vec_q32 = ok true) :
    256 ≤ n.val ∧ n.val ≤ 10000000 ∧ 4 ≤ d.val ∧ d.val ≤ 65536 ∧
    17555519227 ≤ log2_x_q32.val ∧ log2_t_basis_q32.val ≤ log2_t_vec_q32.val ∧
    let rho_neg := ((n.val + 2) * 4294967296 + d.val - 1) / d.val + 4294967296
    (∃ target_ehp : Std.U64, target_ehp.val = rho_neg + 4947815612 ∧ ehp_grh_prime_sum_cert_ok n log2_x_q32 target_ehp = ok true) ∧
    rho_neg + 4947815612 ≤ log2_x_q32.val / 2 := by
  unfold subgroup_parseval_t1p_cert_ok at h
  obtain ⟨g1, h⟩ := ite_false_eq_true h; obtain ⟨g2, h⟩ := ite_false_eq_true h
  obtain ⟨g3, h⟩ := ite_false_eq_true h; obtain ⟨g4, h⟩ := ite_false_eq_true h
  have hn1 : 256 ≤ n.val := by scalar_tac
  have hn2 : n.val ≤ 10000000 := by scalar_tac
  have hd1 : 4 ≤ d.val := by scalar_tac
  have hd2 : d.val ≤ 65536 := by scalar_tac
  simp only [lift, bind_ok] at h
  obtain ⟨_, hnp2, h⟩ := bind_eq_ok h; obtain ⟨_, hi2, h⟩ := bind_eq_ok h; obtain ⟨_, hi4, h⟩ := bind_eq_ok h
  obtain ⟨_, hi5, h⟩ := bind_eq_ok h; obtain ⟨_, hi7, h⟩ := bind_eq_ok h; obtain ⟨rho128, hrho, h⟩ := bind_eq_ok h
  obtain ⟨tgt128, htgt, h⟩ := bind_eq_ok h; obtain ⟨hle, h⟩ := ite_false_eq_true h
  have htgt_le : tgt128.val ≤ 18446744073709551615 := by scalar_tac
  have hrho_eq : rho128.val = ((n.val + 2) * 4294967296 + d.val - 1) / d.val + 4294967296 := by
    have hq : (4294967296#u64 : Std.U64).val = 4294967296 := rfl
    have h2 : (2#u128 : Std.U128).val = 2 := rfl; have h1 : (1#u128 : Std.U128).val = 1 := rfl
    simp only [uscalar_add_ok hrho, (uscalar_div_ok hi7).1, (uscalar_sub_ok hi5).1, uscalar_add_ok hi4,
               uscalar_mul_ok hi2, uscalar_add_ok hnp2, cast_u64_u128_val, hq, h2, h1]
  have hcast_tgt : (UScalar.cast .U64 tgt128).val = ((n.val + 2) * 4294967296 + d.val - 1) / d.val + 4294967296 + 4947815612 := by
    rw [cast_u128_u64_val tgt128 (by omega), uscalar_add_ok htgt, hrho_eq, cast_u64_u128_val]; rfl
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with | false => exact absurd (Result.ok_injective h) Bool.false_ne_true | true => ?_
  rw [ite_eq_left rfl] at h
  have ⟨_, _, hx17, hsqrt⟩ := (s5_ehp_grh_prime_sum_cert_ok_sound n log2_x_q32 (UScalar.cast .U64 tgt128)).2.2 hb
  rw [hcast_tgt] at hsqrt
  obtain ⟨o, _, h⟩ := bind_eq_ok h; cases o with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some _ => ?_
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h; cases o1 with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some _ => ?_
  obtain ⟨o2, _, h⟩ := bind_eq_ok h; cases o2 with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some _ => ?_
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, h⟩ := ite_false_eq_true h; obtain ⟨min_vec, hmv, h⟩ := bind_eq_ok h
  have hge : min_vec.val ≤ (UScalar.cast .U128 log2_t_vec_q32).val := decide_eq_true_eq.mp (Result.ok_injective h)
  have hmv' := uscalar_add_ok hmv; rw [cast_u64_u128_val] at hge hmv'
  exact ⟨hn1, hn2, hd1, hd2, hx17, by omega, ⟨UScalar.cast .U64 tgt128, hcast_tgt, hb⟩, hsqrt⟩

/-- Pilatte (2024/2025) unconditional certifier: requires `includes_b0 = true` & exact `d^2`, `log2 X`, `log2 T` bounds. -/
theorem s5_pilatte_uncond_cert_ok_sound (n d : Std.U64) (includes_b0 : Bool) (log2_x_q32 log2_t_q32 : Std.U64) :
    (includes_b0 = false → pilatte_uncond_cert_ok n d includes_b0 log2_x_q32 log2_t_q32 = ok false) ∧
    (pilatte_uncond_cert_ok n d includes_b0 log2_x_q32 log2_t_q32 = ok true →
      includes_b0 = true ∧ 16 ≤ n.val ∧ n.val ≤ 10000000 ∧ 4 ≤ d.val ∧ d.val ≤ 65536 ∧
      n.val * 2977044472 ≤ d.val * d.val * 4294967296 ∧
      (∃ lg_d_lo : Std.U64, log2_lower_u64_q32 d = ok (some lg_d_lo) ∧ 1000 * d.val * lg_d_lo.val ≤ log2_x_q32.val) ∧
      42 * (d.val + 1) * 6196328019 ≤ log2_t_q32.val) := by
  refine ⟨fun hf => by subst hf; rfl, fun h => ?_⟩
  unfold pilatte_uncond_cert_ok at h
  cases includes_b0 with | false => exact absurd (Result.ok_injective h) Bool.false_ne_true | true => ?_
  rw [ite_eq_left rfl] at h
  obtain ⟨g1, h⟩ := ite_false_eq_true h; obtain ⟨g2, h⟩ := ite_false_eq_true h
  obtain ⟨g3, h⟩ := ite_false_eq_true h; obtain ⟨g4, h⟩ := ite_false_eq_true h
  simp only [lift, bind_ok] at h
  obtain ⟨d2, hd2, h⟩ := bind_eq_ok h; obtain ⟨i3, hi3, h⟩ := bind_eq_ok h; obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
  obtain ⟨hd2ge, h⟩ := ite_false_eq_true h
  have hi3_eq : i3.val = d.val * d.val * 4294967296 := by rw [uscalar_mul_ok hi3, uscalar_mul_ok hd2, cast_u64_u128_val, cast_u64_u128_val]; rfl
  have hi6_eq : i6.val = n.val * 2977044472 := by rw [uscalar_mul_ok hi6, cast_u64_u128_val, cast_u64_u128_val]; rfl
  obtain ⟨o, ho, h⟩ := bind_eq_ok h; cases o with | none => exact absurd (Result.ok_injective h) Bool.false_ne_true | some lg_d_lo => ?_
  obtain ⟨i8, hi8, h⟩ := bind_eq_ok h; obtain ⟨min_x, hmx, h⟩ := bind_eq_ok h; obtain ⟨hxge, h⟩ := ite_false_eq_true h
  have hmx_eq : min_x.val = 1000 * d.val * lg_d_lo.val := by rw [uscalar_mul_ok hmx, uscalar_mul_ok hi8, cast_u64_u128_val, cast_u64_u128_val]; rfl
  obtain ⟨dp1, hdp1, h⟩ := bind_eq_ok h; obtain ⟨i12, hi12, h⟩ := bind_eq_ok h; obtain ⟨min_t, hmt, h⟩ := bind_eq_ok h
  have ht_ge : min_t.val ≤ (UScalar.cast .U128 log2_t_q32).val := decide_eq_true_eq.mp (Result.ok_injective h)
  have hmt_eq : min_t.val = 42 * (d.val + 1) * 6196328019 := by rw [uscalar_mul_ok hmt, uscalar_mul_ok hi12, cast_u64_u128_val, uscalar_add_ok hdp1, cast_u64_u128_val]; rfl
  rw [cast_u64_u128_val] at ht_ge
  exact ⟨rfl, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
    ⟨lg_d_lo, ho, by have hxm : min_x.val ≤ (UScalar.cast .U128 log2_x_q32).val := (by scalar_tac); rw [cast_u64_u128_val] at hxm; omega⟩, by omega⟩

def pilatteV2T2Spec (n d : ℕ) (includes_b0 : Bool) (log2_x_q32 log2_t_q32 : ℕ) : Prop :=
  includes_b0 = true ∧ 256 ≤ n ∧ n ≤ 10000000 ∧ 4 ≤ d ∧ d ≤ 65536 ∧
  1442 * n * 4294967296 ≤ 100 * d * log2_x_q32 ∧ (2407 * n * 4294967296) / (420 * d) + 3 * d * 6196328019 ≤ log2_t_q32

/-- Pilatte v2 Theorem T2 unconditional certifier: FULL totality + exact bidirectional (`↔`) spec! -/
theorem s5_pilatte_v2_t2_cert_ok_iff (n d : Std.U64) (includes_b0 : Bool) (log2_x_q32 log2_t_q32 : Std.U64) :
    ∃ ok_b, pilatte_v2_t2_cert_ok n d includes_b0 log2_x_q32 log2_t_q32 = ok ok_b ∧
      (ok_b = true ↔ pilatteV2T2Spec n.val d.val includes_b0 log2_x_q32.val log2_t_q32.val) :=
  wp_to_exists (by
    unfold pilatte_v2_t2_cert_ok pilatteV2T2Spec
    cases includes_b0
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff, not_and]; intro h; cases h
    · simp only [↓reduceIte, true_and]
      by_cases h1 : n < 256#u64
      · rw [ite_eq_left h1, WP.spec_ok]; have : n.val < 256 := (by scalar_tac); exact ⟨fun h => (by cases h), fun h => by omega⟩
      · rw [ite_eq_right h1]; by_cases h2 : n > 10000000#u64
        · rw [ite_eq_left h2, WP.spec_ok]; have : n.val > 10000000 := (by scalar_tac); exact ⟨fun h => (by cases h), fun h => by omega⟩
        · rw [ite_eq_right h2]; by_cases h3 : d < 4#u64
          · rw [ite_eq_left h3, WP.spec_ok]; have : d.val < 4 := (by scalar_tac); exact ⟨fun h => (by cases h), fun h => by omega⟩
          · rw [ite_eq_right h3]; by_cases h4 : d > 65536#u64
            · rw [ite_eq_left h4, WP.spec_ok]; have : d.val > 65536 := (by scalar_tac); exact ⟨fun h => (by cases h), fun h => by omega⟩
            · rw [ite_eq_right h4]; simp only [lift, bind_ok]
              have hn1 : 256 ≤ n.val := by scalar_tac
              have hn2 : n.val ≤ 10000000 := by scalar_tac
              have hd1 : 4 ≤ d.val := by scalar_tac
              have hd2 : d.val ≤ 65536 := by scalar_tac
              have hcd := cast_u64_u128_val d; have hcn := cast_u64_u128_val n
              have hcx := cast_u64_u128_val log2_x_q32; have hct := cast_u64_u128_val log2_t_q32
              have hcq : (UScalar.cast .U128 4294967296#u64).val = 4294967296 := by decide
              have hci : (UScalar.cast .U128 6196328019#u64).val = 6196328019 := by decide
              have hxb : log2_x_q32.val ≤ 18446744073709551615 := by scalar_tac
              have hc100 : (100#u128 : Std.U128).val = 100 := rfl; have hc1442 : (1442#u128 : Std.U128).val = 1442 := rfl
              have hc2407 : (2407#u128 : Std.U128).val = 2407 := rfl; have hc420 : (420#u128 : Std.U128).val = 420 := rfl
              have hc3 : (3#u128 : Std.U128).val = 3 := rfl
              apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hcd, hc100]; omega)); intro i1 hi1
              have hi1v : i1.val = 100 * d.val := by rw [hi1, hcd, hc100]
              apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hi1v, hcx]; exact Nat.le_trans (Nat.mul_le_mul (by omega : 100 * d.val ≤ 6553600) hxb) (by norm_num))); intro lhs_x hlx
              apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hcn, hc1442]; omega)); intro i4 hi4
              have hi4v : i4.val = 1442 * n.val := by rw [hi4, hcn, hc1442]
              apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hi4v, hcq]; omega)); intro rhs_x hrx
              have hlxv : lhs_x.val = 100 * d.val * log2_x_q32.val := by rw [hlx, hi1v, hcx]
              have hrxv : rhs_x.val = 1442 * n.val * 4294967296 := by rw [hrx, hi4v, hcq]
              by_cases hxlt : lhs_x < rhs_x
              · rw [ite_eq_left hxlt, WP.spec_ok]; have : lhs_x.val < rhs_x.val := (by scalar_tac); exact ⟨fun h => (by cases h), fun h => by omega⟩
              · rw [ite_eq_right hxlt]; have hxge : rhs_x.val ≤ lhs_x.val := by scalar_tac
                apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hcn, hc2407]; omega)); intro i7 hi7
                have hi7v : i7.val = 2407 * n.val := by rw [hi7, hcn, hc2407]
                apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hi7v, hcq]; omega)); intro t1n ht1n
                apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hcd, hc420]; omega)); intro t1d ht1d
                have ht1dv : t1d.val = 420 * d.val := by rw [ht1d, hcd, hc420]
                apply WP.spec_bind (U128.div_spec t1n (by omega : t1d.val ≠ 0)); intro term1 ht1
                have ht1v : term1.val = (2407 * n.val * 4294967296) / (420 * d.val) := by rw [ht1, ht1n, hi7v, hcq, ht1dv]
                have ht1le : term1.val ≤ 2407 * 10000000 * 4294967296 := by rw [ht1v]; exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
                apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hcd, hc3]; omega)); intro i11 hi11
                have hi11v : i11.val = 3 * d.val := by rw [hi11, hcd, hc3]
                apply WP.spec_bind (U128.mul_spec (by rw [u128_max_val, hi11v, hci]; omega)); intro term2 ht2
                have ht2v : term2.val = 3 * d.val * 6196328019 := by rw [ht2, hi11v, hci]
                apply WP.spec_bind (U128.add_spec (by rw [u128_max_val]; omega)); intro rhs_t hrt
                rw [WP.spec_ok, decide_eq_true_eq]
                exact ⟨fun h => ⟨hn1, hn2, hd1, hd2, by omega, by scalar_tac⟩, fun ⟨_, _, _, _, _, ht⟩ => by scalar_tac⟩)

/-- Pilatte v2 Theorem T2 strictly refuses `includes_b0 = false` (`E:pilatte-requires-b0`). -/
theorem s5_pilatte_v2_t2_requires_b0 (n d log2_x_q32 log2_t_q32 : Std.U64) :
    pilatte_v2_t2_cert_ok n d false log2_x_q32 log2_t_q32 = ok false := rfl

end ForShor2.GrhRelationBridge
