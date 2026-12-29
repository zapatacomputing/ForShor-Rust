import B3AtlasBridge

/-!
# Non-vacuity witnesses for the atlas kernel bridge

Concrete site counts and pinned descriptors on which the bridge theorems fire:
the five exact per-site T charges of the shipped kernel, one exact sixty-digit
claim, one fail-closed control, and one negative control (the charge is NOT the
value one below it, so the rounding direction is pinned, not merely consistent).
-/

open Aeneas Aeneas.Std Result b3_atlas ForShorRust.B3AtlasBridge

namespace ForShorRust.B3AtlasNonVacuity

private theorem u128_eq_of_val {x y : Std.U128} (h : x.val = y.val) : x = y := by
  scalar_tac

def aStandalone : Atlas :=
  { id := AtlasId.Standalone,
    rule := toStr "standalone-b3-certified-digits/v1",
    sha256 := toStr "30fd0481b413753e564c48fc57ca430820447d312929cf388bdf70450d258a41",
    allowance_den := 225000000000#u128, t_num := 114001#u64, t_den := 100#u64 }

def aPow2Neg40 : Atlas :=
  { id := AtlasId.Pow2Neg40,
    rule := toStr "full-run-b3-certified-digits/v1",
    sha256 := toStr "da285fc20507e7a9f8d229bcd5261c1c8514c17cca40489bd8e3369823781873",
    allowance_den := 1099511627776#u128, t_num := 120101#u64, t_den := 100#u64 }

def aPow2Neg41 : Atlas :=
  { id := AtlasId.Pow2Neg41,
    rule := toStr "full-run-b3-certified-digits/v1",
    sha256 := toStr "a58a5ebf24fd8a6bb2054ee50452cc6755454667e28ff5223895b5430937f93d",
    allowance_den := 2199023255552#u128, t_num := 138401#u64, t_den := 100#u64 }

def aPow2Neg45 : Atlas :=
  { id := AtlasId.Pow2Neg45,
    rule := toStr "full-run-b3-certified-digits/v1",
    sha256 := toStr "255c5e7e21f7d4e077eba30efb6e71af7cfc9d295440ad18128d71e0741604cc",
    allowance_den := 35184372088832#u128, t_num := 150101#u64, t_den := 100#u64 }

/-- The witnesses below are the atlases the kernel actually ships. -/
theorem atlases_are_the_shipped_four :
    ATLASES.val = [aStandalone, aPow2Neg40, aPow2Neg41, aPow2Neg45] := by
  rw [s5_atlases_pinned]
  rfl

private theorem phase_t_witness (sites : Std.U64) (a : Atlas) (t0 : Std.U128)
    (hden : a.t_den.val ≠ 0)
    (hc : (sites.val * a.t_num.val + a.t_den.val - 1) / a.t_den.val = t0.val) :
    phase_t sites a = ok t0 := by
  obtain ⟨t, ht, hval, _⟩ := s5_phase_t_spec sites a hden
  rw [ht]
  congr 1
  exact u128_eq_of_val (by rw [hval, hc])

theorem phase_t_exact_standalone_63750 :
    phase_t 63750#u64 aStandalone = ok 72675638#u128 := by
  refine phase_t_witness 63750#u64 aStandalone 72675638#u128 ?_ ?_
  · simp only [aStandalone]; decide +kernel
  · simp only [aStandalone]; decide +kernel

theorem phase_t_exact_standalone_1017476460 :
    phase_t 1017476460#u64 aStandalone = ok 1159933339165#u128 := by
  refine phase_t_witness 1017476460#u64 aStandalone 1159933339165#u128 ?_ ?_
  · simp only [aStandalone]; decide +kernel
  · simp only [aStandalone]; decide +kernel

theorem phase_t_exact_pow2neg40 :
    phase_t 3547293750#u64 aPow2Neg40 = ok 4260335266688#u128 := by
  refine phase_t_witness 3547293750#u64 aPow2Neg40 4260335266688#u128 ?_ ?_
  · simp only [aPow2Neg40]; decide +kernel
  · simp only [aPow2Neg40]; decide +kernel

theorem phase_t_exact_pow2neg41 :
    phase_t 12158719300#u64 aPow2Neg41 = ok 16827789098393#u128 := by
  refine phase_t_witness 12158719300#u64 aPow2Neg41 16827789098393#u128 ?_ ?_
  · simp only [aPow2Neg41]; decide +kernel
  · simp only [aPow2Neg41]; decide +kernel

theorem phase_t_exact_pow2neg45 :
    phase_t 177466931907#u64 aPow2Neg45 = ok 266379639461727#u128 := by
  refine phase_t_witness 177466931907#u64 aPow2Neg45 266379639461727#u128 ?_ ?_
  · simp only [aPow2Neg45]; decide +kernel
  · simp only [aPow2Neg45]; decide +kernel

/-- Negative control: the charge rounds UP, so it is not the value one below. -/
theorem phase_t_pow2neg41_not_off_by_one :
    phase_t 12158719300#u64 aPow2Neg41 ≠ ok 16827789098392#u128 := by
  intro h
  rw [phase_t_exact_pow2neg41] at h
  have hv : (16827789098393#u128 : Std.U128) = (16827789098392#u128 : Std.U128) :=
    Result.ok_injective h
  have hval : (16827789098393#u128 : Std.U128).val = (16827789098392#u128 : Std.U128).val := by
    rw [hv]
  revert hval
  decide +kernel

/-- One exact sixty-digit claim: 63750 sites against the standalone atlas. -/
theorem claim_exact_standalone_63750 :
    ∃ d, claim_units60_ceil 63750#u64 aStandalone = ok d ∧
      pfx d.val 60 =
        283333333333333333333333333333333333333333333333333334 := by
  obtain ⟨d, hd, _, hpf, _⟩ :=
    s5_claim_in_domain 63750#u64 aStandalone
      (by simp only [aStandalone]; decide +kernel)
      (by rw [max_allowance_den_val]; simp only [aStandalone]; decide +kernel)
      (by simp only [aStandalone]; decide +kernel)
  refine ⟨d, hd, ?_⟩
  rw [hpf]
  simp only [aStandalone]
  decide +kernel

/-- Fail-closed control: one site beyond the standalone allowance yields sixty nines. -/
theorem claim_fail_closed_standalone :
    claim_units60_ceil 225000000000#u64 aStandalone = ok (Array.repeat 60#usize 9#u8) := by
  refine s5_claim_fail_closed 225000000000#u64 aStandalone (Or.inr (Or.inr ?_))
  simp only [aStandalone]
  decide +kernel

end ForShorRust.B3AtlasNonVacuity
