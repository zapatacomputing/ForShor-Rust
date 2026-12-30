-- Lean S5 specification bridge for `MbQftCore.lean` (`forshor-kernel-mb-linear-qft` kernel).
import MbQftCore
import Mathlib.Tactic

open Aeneas Aeneas.Std Result ControlFlow forshor_kernel_mb_linear_qft

namespace ForShor2.MbQftBridge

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

/-- Pure mathematical specification of `adder_tof_u128`. -/
def adderTofSpec (q adderKind : ℕ) : ℕ :=
  if q ≤ 1 then 0 else if adderKind = 0 then q - 1 else 2 * (q - 1)

/-- Pure mathematical specification of `adder_cnot_u128`. -/
def adderCnotSpec (q adderKind : ℕ) : ℕ :=
  if q ≤ 1 then 1 else if adderKind = 0 then 6 * (q - 1) + 1 else 5 * (q - 1) + 1

/-- Pure mathematical specification of Mode A (`mode = 0`) live qubit count. -/
def mbQftQLiveModeASpec (n b adderKind : ℕ) : ℕ :=
  n + 7 * b + (if adderKind = 0 then 2 * b - 1 else 1)

/-- S5 total specification of `pos_sub_u64`. -/
theorem s5_pos_sub_u64_spec (x c : Std.U64) :
    ∃ out : Std.U64, pos_sub_u64 x c = ok out ∧ out.val = x.val - c.val :=
  wp_to_exists (by
    unfold pos_sub_u64
    by_cases hgt : x > c
    · rw [ite_eq_left hgt]
      apply WP.spec_mono (U64.sub_spec (by scalar_tac))
      intro r hr; exact hr.1
    · rw [ite_eq_right hgt, WP.spec_ok]
      have hle : x.val ≤ c.val := by scalar_tac
      have hz : (0#u64 : Std.U64).val = 0 := by decide
      omega)

/-- S5 total specification of `adder_tof_u128`. -/
theorem s5_adder_tof_u128_spec (q : Std.U64) (adder_kind : Std.U8) :
    ∃ out : Std.U128,
      adder_tof_u128 q adder_kind = ok out ∧
      out.val = adderTofSpec q.val adder_kind.val :=
  wp_to_exists (by
    unfold adder_tof_u128 adderTofSpec
    have hu128 := u128_max_val
    have hq_lt : q.val < 2 ^ 64 := by scalar_tac
    by_cases hq1 : q ≤ 1#u64
    · have hq1' : q.val ≤ 1 := by scalar_tac
      rw [ite_eq_left hq1, ite_eq_left hq1', WP.spec_ok]; decide
    · have hq1' : ¬ q.val ≤ 1 := by scalar_tac
      rw [ite_eq_right hq1, ite_eq_right hq1']
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      by_cases hk0 : adder_kind = 0#u8
      · have hk0' : adder_kind.val = 0 := by scalar_tac
        rw [ite_eq_left hk0, ite_eq_left hk0']
        apply WP.spec_bind (U64.sub_spec (by omega)); intro i hi
        rw [WP.spec_ok]
        have hi_lt : i.val < 2 ^ 64 := by scalar_tac
        have hbits : UScalarTy.U128.numBits = 128 := rfl
        rw [UScalar.cast_val_eq, hbits, Nat.mod_eq_of_lt (by omega), hi.1, h1]
      · have hk0' : adder_kind.val ≠ 0 := by scalar_tac
        rw [ite_eq_right hk0, ite_eq_right hk0']
        apply WP.spec_bind (U64.sub_spec (by omega)); intro i hi
        apply WP.spec_bind (cast_u64_u128_wp i); intro i1 hi1
        have h2 : (2#u128 : Std.U128).val = 2 := by decide
        apply WP.spec_mono (U128.mul_spec (by rw [h2, hi1, hi.1, h1, hu128]; omega))
        intro r hr
        rw [hr, h2, hi1, hi.1, h1])

private theorem s5_mb_qft_geometry_checked_mode_a_wp (n b m : Std.U64) (mode : Std.U8)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1048576)
    (hb_lo : 1 ≤ b.val) (hb_hi : b.val ≤ n.val)
    (hm : m = 0#u64) (hmode : mode = 0#u8) :
    mb_qft_geometry_checked n b m mode ⦃ r =>
      ∃ p l_blk q_cop a_last z : Std.U64,
        r = some (p, l_blk, q_cop, a_last, z) ∧
        p.val = 2 * b.val ∧
        l_blk.val = (n.val - 1) / b.val + 1 ∧
        q_cop.val = 2 * l_blk.val - 1 ∧
        a_last.val = n.val - ((n.val - 1) / b.val) * b.val ∧
        z.val = 0 ⦄ := by
  unfold mb_qft_geometry_checked
  have hu64 := u64_max_val
  have hn1 : ¬ n < 1#u64 := by scalar_tac
  have hn2 : ¬ n > 1048576#u64 := by scalar_tac
  have hb1 : ¬ b < 1#u64 := by scalar_tac
  have hb2 : ¬ b > n := by scalar_tac
  have hm1 : ¬ mode > 1#u8 := by scalar_tac
  have hmz : ¬ m != 0#u64 := by scalar_tac
  rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hb1, ite_eq_right hb2,
      ite_eq_right hm1, ite_eq_left hmode, ite_eq_right hmz]
  have h2 : (2#u64 : Std.U64).val = 2 := by decide
  have h1 : (1#u64 : Std.U64).val = 1 := by decide
  have hbnz : b.val ≠ 0 := by omega
  apply WP.spec_bind (U64.mul_spec (by rw [h2, hu64]; omega)); intro p hp
  apply WP.spec_bind (U64.sub_spec (by rw [h1]; omega)); intro nm1 hnm1
  have hnm1_eq : nm1.val = n.val - 1 := by rw [hnm1.1, h1]
  apply WP.spec_bind (U64.div_spec nm1 hbnz); intro l_minus_1 hlm1
  have hlm1_eq : l_minus_1.val = (n.val - 1) / b.val := by rw [hlm1, hnm1_eq]
  have hdiv_le : l_minus_1.val ≤ n.val - 1 := by rw [hlm1_eq]; exact Nat.div_le_self _ _
  have hmul_le : l_minus_1.val * b.val ≤ n.val - 1 := by
    rw [hlm1_eq]; exact Nat.div_mul_le_self (n.val - 1) b.val
  apply WP.spec_bind (U64.add_spec (by rw [h1, hu64]; omega)); intro l_blk hlblk
  have hlblk_eq : l_blk.val = l_minus_1.val + 1 := by rw [hlblk, h1]
  apply WP.spec_bind (U64.mul_spec (by rw [h2, hu64]; omega)); intro i hi
  have hi_eq : i.val = 2 * l_blk.val := by rw [hi, h2]
  apply WP.spec_bind (U64.sub_spec (by rw [h1]; omega)); intro q_cop hqcop
  apply WP.spec_bind (U64.mul_spec (by rw [hu64]; omega)); intro full_prefix hfp
  apply WP.spec_bind (U64.sub_spec (by rw [hfp]; omega)); intro a_last halast
  rw [ite_eq_left hmode, WP.spec_ok]
  refine ⟨p, l_blk, q_cop, a_last, 0#u64, rfl, ?_, ?_, ?_, ?_, by decide⟩
  · rw [hp, h2]
  · rw [hlblk_eq, hlm1_eq]
  · rw [hqcop.1, hi_eq, h1]
  · rw [halast.1, hfp, hlm1_eq]

/-- S5 total specification of `mb_qft_geometry_checked` in Mode A (`mode = 0#u8`, `m = 0#u64`). -/
theorem s5_mb_qft_geometry_checked_mode_a (n b : Std.U64)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1048576)
    (hb_lo : 1 ≤ b.val) (hb_hi : b.val ≤ n.val) :
    ∃ p l_blk q_cop a_last z : Std.U64,
      mb_qft_geometry_checked n b 0#u64 0#u8 = ok (some (p, l_blk, q_cop, a_last, z)) ∧
      p.val = 2 * b.val ∧
      l_blk.val = (n.val - 1) / b.val + 1 ∧
      q_cop.val = 2 * l_blk.val - 1 ∧
      a_last.val = n.val - ((n.val - 1) / b.val) * b.val ∧
      z.val = 0 := by
  have hwp := s5_mb_qft_geometry_checked_mode_a_wp n b 0#u64 0#u8 hn_lo hn_hi hb_lo hb_hi rfl rfl
  obtain ⟨r, hok, p, l_blk, q_cop, a_last, z, rfl, h1, h2, h3, h4, h5⟩ := wp_to_exists hwp
  exact ⟨p, l_blk, q_cop, a_last, z, hok, h1, h2, h3, h4, h5⟩

/-- S5 total specification of `mb_qft_q_live_checked` in Mode A (`mode = 0#u8`, `m = 0#u64`). -/
theorem s5_mb_qft_q_live_checked_mode_a (n b m : Std.U64) (mode adder_kind : Std.U8)
    (double_buffered : Bool)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1048576)
    (hb_lo : 1 ≤ b.val) (hb_hi : b.val ≤ n.val)
    (hm : m = 0#u64) (hmode : mode = 0#u8)
    (hk : adder_kind.val ≤ 1) :
    ∃ q_live : Std.U64,
      mb_qft_q_live_checked n b m mode adder_kind double_buffered = ok (some q_live) ∧
      q_live.val = mbQftQLiveModeASpec n.val b.val adder_kind.val := by
  have hwp : mb_qft_q_live_checked n b m mode adder_kind double_buffered ⦃ r =>
      ∃ q_live : Std.U64, r = some q_live ∧
        q_live.val = mbQftQLiveModeASpec n.val b.val adder_kind.val ⦄ := by
    unfold mb_qft_q_live_checked mbQftQLiveModeASpec
    have hu64 := u64_max_val
    have hk1 : ¬ adder_kind > 1#u8 := by scalar_tac
    have h7 : (7#u64 : Std.U64).val = 7 := by decide
    have h1 : (1#u64 : Std.U64).val = 1 := by decide
    rw [ite_eq_right hk1]
    apply WP.spec_bind (s5_mb_qft_geometry_checked_mode_a_wp n b m mode hn_lo hn_hi hb_lo hb_hi hm hmode)
    rintro geom ⟨p, l_blk, q_cop, a_last, z, rfl, hp, _, _, _, _⟩
    change (do
      let q_add ← if adder_kind = 0#u8 then p - 1#u64 else ok 1#u64
      if mode = 0#u8 then
        let i ← 7#u64 * b
        let i1 ← n + i
        let i2 ← i1 + q_add
        ok (some i2)
      else
        let mb ← m * b
        let bank_q ← if double_buffered then 12#u64 * mb else 6#u64 * mb
        let i ← n + bank_q
        let i1 ← 3#u64 * b
        let i2 ← i + i1
        let i3 ← i2 + q_add
        ok (some i3)) ⦃ r => ∃ q_live : Std.U64, r = some q_live ∧
          q_live.val = n.val + 7 * b.val + (if adder_kind.val = 0 then 2 * b.val - 1 else 1) ⦄
    by_cases hk0 : adder_kind = 0#u8
    · have hk0' : adder_kind.val = 0 := by scalar_tac
      rw [ite_eq_left hk0, ite_eq_left hk0']
      apply WP.spec_bind (U64.sub_spec (by rw [hp, h1]; omega)); intro q_add hqadd
      rw [ite_eq_left hmode]
      apply WP.spec_bind (U64.mul_spec (by rw [h7, hu64]; omega)); intro i hi
      apply WP.spec_bind (U64.add_spec (by rw [hi, h7, hu64]; omega)); intro i1 hi1
      apply WP.spec_bind (U64.add_spec (by rw [hi1, hi, h7, hqadd.1, hp, h1, hu64]; omega)); intro i2 hi2
      rw [WP.spec_ok]
      exact ⟨i2, rfl, by rw [hi2, hi1, hi, h7, hqadd.1, hp, h1]⟩
    · have hk0' : adder_kind.val ≠ 0 := by scalar_tac
      rw [ite_eq_right hk0, ite_eq_right hk0', bind_ok, ite_eq_left hmode]
      apply WP.spec_bind (U64.mul_spec (by rw [h7, hu64]; omega)); intro i hi
      apply WP.spec_bind (U64.add_spec (by rw [hi, h7, hu64]; omega)); intro i1 hi1
      apply WP.spec_bind (U64.add_spec (by rw [hi1, hi, h7, h1, hu64]; omega)); intro i2 hi2
      rw [WP.spec_ok]
      exact ⟨i2, rfl, by rw [hi2, hi1, hi, h7, h1]⟩
  obtain ⟨r, hok, q_live, rfl, hq⟩ := wp_to_exists hwp
  exact ⟨q_live, hok, hq⟩

/-- Concrete Mode A witness at `n = 2048, b = 32` with Gidney adders (`adder_kind = 0`):
    `q_live = 2048 + 9 * 32 - 1 = 2335`. -/
theorem nv_mb_qft_q_live_2048_gidney :
    ∃ q, mb_qft_q_live_checked 2048#u64 32#u64 0#u64 0#u8 0#u8 false = ok (some q) ∧
      q.val = 2335 := by
  obtain ⟨q, hok, hq⟩ := s5_mb_qft_q_live_checked_mode_a 2048#u64 32#u64 0#u64 0#u8 0#u8 false
    (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  exact ⟨q, hok, by rw [hq]; decide⟩

/-- Concrete Mode A witness at `n = 2048, b = 32` with Cuccaro adders (`adder_kind = 1`):
    `q_live = 2048 + 7 * 32 + 1 = 2273`. -/
theorem nv_mb_qft_q_live_2048_cuccaro :
    ∃ q, mb_qft_q_live_checked 2048#u64 32#u64 0#u64 0#u8 1#u8 false = ok (some q) ∧
      q.val = 2273 := by
  obtain ⟨q, hok, hq⟩ := s5_mb_qft_q_live_checked_mode_a 2048#u64 32#u64 0#u64 0#u8 1#u8 false
    (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  exact ⟨q, hok, by rw [hq]; decide⟩

#print axioms s5_pos_sub_u64_spec
#print axioms s5_adder_tof_u128_spec
#print axioms s5_mb_qft_geometry_checked_mode_a
#print axioms s5_mb_qft_q_live_checked_mode_a
#print axioms nv_mb_qft_q_live_2048_gidney
#print axioms nv_mb_qft_q_live_2048_cuccaro

end ForShor2.MbQftBridge
