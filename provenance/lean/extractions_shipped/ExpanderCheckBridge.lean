-- Lean S5 specification bridge for `ExpanderCheckCore.lean` (`expander_check` kernel).
import ExpanderCheckCore
import Mathlib.Tactic

open Aeneas Aeneas.Std Result ControlFlow expander_check

namespace ForShor2.ExpanderCheckBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u64_max_val : U64.max = 2 ^ 64 - 1 := by scalar_tac
private theorem u128_max_val : U128.max = 2 ^ 128 - 1 := by scalar_tac

private theorem cast_u64_u128_wp (x : Std.U64) :
    lift (UScalar.cast .U128 x) ⦃ y => y.val = x.val ⦄ := by
  unfold lift
  rw [WP.spec_ok]
  have hx : x.val < 2 ^ 64 := by scalar_tac
  have hbits : UScalarTy.U128.numBits = 128 := rfl
  rw [UScalar.cast_val_eq, hbits]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cast_usize_u128_wp (x : Std.Usize) (hx : x.val < 2 ^ 64) :
    lift (UScalar.cast .U128 x) ⦃ y => y.val = x.val ⦄ := by
  unfold lift
  rw [WP.spec_ok]
  have hbits : UScalarTy.U128.numBits = 128 := rfl
  rw [UScalar.cast_val_eq, hbits]
  exact Nat.mod_eq_of_lt (by omega)

/-- Pure mathematical specification of the bipartite vertex-expansion inequality
    `|Γ(S)| * γ_den ≥ (γ_den - γ_num) * d * |S|`. -/
def expansionBoundSpec (neigh d k gammaNum gammaDen : ℕ) : Bool :=
  decide ((gammaDen - gammaNum) * (d * k) ≤ neigh * gammaDen)

/-- S5 total specification of `expander_check::check_expansion_bound` over the
    shipped Aeneas extraction. -/
theorem s5_check_expansion_bound_spec
    (neigh d : Std.U64) (k : Std.Usize) (gamma_num gamma_den : Std.U64)
    (hk_lt : k.val < 2 ^ 64)
    (hgamma : gamma_num.val ≤ gamma_den.val)
    (hdk : d.val * k.val ≤ 2 ^ 128 - 1)
    (hrhs : (gamma_den.val - gamma_num.val) * (d.val * k.val) ≤ 2 ^ 128 - 1) :
    ∃ b : Bool,
      expander_check.check_expansion_bound neigh d k gamma_num gamma_den = ok b ∧
      b = expansionBoundSpec neigh.val d.val k.val gamma_num.val gamma_den.val :=
  wp_to_exists (by
    unfold expander_check.check_expansion_bound expansionBoundSpec
    have hu128 := u128_max_val
    have hn_lt : neigh.val < 2 ^ 64 := by scalar_tac
    have hgd_lt : gamma_den.val < 2 ^ 64 := by scalar_tac
    have hmul_lt : neigh.val * gamma_den.val < 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_lt_mul'' hn_lt hgd_lt
    have hlhs_ub : neigh.val * gamma_den.val ≤ 2 ^ 128 - 1 := by omega
    apply WP.spec_bind (cast_u64_u128_wp neigh); intro n128 hn128
    apply WP.spec_bind (cast_u64_u128_wp gamma_den); intro gd128 hgd128
    apply WP.spec_bind (U64.sub_spec (by omega)); intro i hi
    apply WP.spec_bind (cast_u64_u128_wp i); intro diff hdiff
    apply WP.spec_bind (cast_u64_u128_wp d); intro d128 hd128
    apply WP.spec_bind (cast_usize_u128_wp k hk_lt); intro k128 hk128
    apply WP.spec_bind (U128.mul_spec (by rw [hn128, hgd128, hu128]; exact hlhs_ub)); intro lhs hlhs
    apply WP.spec_bind (U128.mul_spec (by rw [hd128, hk128, hu128]; exact hdk)); intro dk hdk_eq
    apply WP.spec_bind (U128.mul_spec (by rw [hdiff, hi.1, hdk_eq, hd128, hk128, hu128]; exact hrhs)); intro rhs hrhs_eq
    rw [WP.spec_ok]
    have hlhs_val : lhs.val = neigh.val * gamma_den.val := by rw [hlhs, hn128, hgd128]
    have hrhs_val : rhs.val = (gamma_den.val - gamma_num.val) * (d.val * k.val) := by
      rw [hrhs_eq, hdiff, hi.1, hdk_eq, hd128, hk128]
    by_cases hge : (gamma_den.val - gamma_num.val) * (d.val * k.val) ≤ neigh.val * gamma_den.val
    · have hge' : decide (lhs ≥ rhs) = true := by scalar_tac
      have hspec' : decide ((gamma_den.val - gamma_num.val) * (d.val * k.val) ≤ neigh.val * gamma_den.val) = true :=
        decide_eq_true hge
      rw [hge', hspec']
    · have hge' : decide (lhs ≥ rhs) = false := by scalar_tac
      have hspec' : decide ((gamma_den.val - gamma_num.val) * (d.val * k.val) ≤ neigh.val * gamma_den.val) = false :=
        decide_eq_false hge
      rw [hge', hspec'])

/-- Positive non-vacuity witness: `neigh = 10`, `d = 4`, `k = 3`, `γ = 1/4`
    (`10 * 4 = 40 ≥ (4 - 1) * 4 * 3 = 36`). -/
theorem nv_expansion_bound_holds :
    ∃ b, expander_check.check_expansion_bound 10#u64 4#u64 3#usize 1#u64 4#u64 = ok b ∧ b = true := by
  obtain ⟨b, hok, hb⟩ := s5_check_expansion_bound_spec 10#u64 4#u64 3#usize 1#u64 4#u64
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨b, hok, by rw [hb]; decide⟩

/-- Negative control witness: `neigh = 8`, `d = 4`, `k = 3`, `γ = 1/4`
    (`8 * 4 = 32 < (4 - 1) * 4 * 3 = 36`). -/
theorem nv_expansion_bound_fails :
    ∃ b, expander_check.check_expansion_bound 8#u64 4#u64 3#usize 1#u64 4#u64 = ok b ∧ b = false := by
  obtain ⟨b, hok, hb⟩ := s5_check_expansion_bound_spec 8#u64 4#u64 3#usize 1#u64 4#u64
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨b, hok, by rw [hb]; decide⟩

#print axioms s5_check_expansion_bound_spec
#print axioms nv_expansion_bound_holds
#print axioms nv_expansion_bound_fails

end ForShor2.ExpanderCheckBridge
