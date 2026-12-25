import OrderFindingS5BridgeAB

open Aeneas Aeneas.Std Result order_finding_s5

namespace ForShor2.OrderFindingS5Bridge

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def bit3Spec (bits w : ℕ) : ℕ :=
  if w = 0 then bits % 2 else if w = 1 then (bits / 2) % 2 else (bits / 4) % 2

def flipBit3Spec (bits w : ℕ) : ℕ :=
  if w = 0 then (if bits % 2 = 0 then bits + 1 else bits - 1)
  else if w = 1 then (if (bits / 2) % 2 = 0 then bits + 2 else bits - 2)
  else (if (bits / 4) % 2 = 0 then bits + 4 else bits - 4)

-- C1: ccx14_gate_ok
@[local step]
theorem ccx14_gate_ok_spec (op w0 w1 : Std.U8) :
    ccx14_gate_ok op w0 w1 ⦃ ok_b =>
      ok_b = true ↔ (((op.val = 1 ∨ op.val = 2) ∧ w0.val < 3) ∨
        (op.val = 3 ∧ w0.val < 3 ∧ w1.val < 3 ∧ w0.val ≠ w1.val)) ⦄ := by
  unfold ccx14_gate_ok; step* <;> simp_all <;> omega

theorem s5_ccx14_gate_ok_iff (op w0 w1 : Std.U8) :
    ∃ ok_b, ccx14_gate_ok op w0 w1 = ok ok_b ∧
      (ok_b = true ↔ (((op.val = 1 ∨ op.val = 2) ∧ w0.val < 3) ∨
        (op.val = 3 ∧ w0.val < 3 ∧ w1.val < 3 ∧ w0.val ≠ w1.val))) :=
  wp_to_exists (ccx14_gate_ok_spec op w0 w1)

-- C2: ccx14_counts_ok
theorem s5_ccx14_counts_ok_iff (h_cnt t_cnt cnot_cnt ancilla : Std.U64) :
    ∃ ok_b, ccx14_counts_ok h_cnt t_cnt cnot_cnt ancilla = ok ok_b ∧
      (ok_b = true ↔ h_cnt.val = 2 ∧ t_cnt.val = 7 ∧ cnot_cnt.val = 6 ∧ ancilla.val = 0) :=
  wp_to_exists (by unfold ccx14_counts_ok; step* <;> simp_all <;> omega)

@[local step]
private theorem bit3_val_spec (bits w : Std.U8) :
    bit3_val bits w ⦃ b => b.val = bit3Spec bits.val w.val ∧ b.val ≤ 1 ⦄ := by
  unfold bit3_val bit3Spec; step* <;> simp_all <;> omega

@[local step]
private theorem flip_bit3_val_spec (bits w : Std.U8) (hb : bits.val < 8) (hw : w.val < 3) :
    flip_bit3_val bits w ⦃ out => out.val = flipBit3Spec bits.val w.val ∧ out.val < 8 ⦄ := by
  unfold flip_bit3_val flipBit3Spec; step* <;> simp_all <;> omega

-- C3: ccx14_truth_step
theorem s5_ccx14_truth_step_iff (op w0 w1 bits phase_mod8 : Std.U8) :
    ∃ out, ccx14_truth_step op w0 w1 bits phase_mod8 = ok out ∧
      (out.isSome ↔ ((((op.val = 1 ∨ op.val = 2) ∧ w0.val < 3) ∨
        (op.val = 3 ∧ w0.val < 3 ∧ w1.val < 3 ∧ w0.val ≠ w1.val)) ∧
        bits.val < 8 ∧ phase_mod8.val < 8)) ∧
      (∀ nb np, out = some (nb, np) → nb.val < 8 ∧ np.val < 8 ∧
        (if op.val = 1 then nb.val = bits.val ∧ np.val = (phase_mod8.val + bit3Spec bits.val w0.val) % 8
         else if op.val = 2 then nb.val = bits.val ∧ np.val = (phase_mod8.val + 8 - bit3Spec bits.val w0.val) % 8
         else np.val = phase_mod8.val ∧ nb.val = (if bit3Spec bits.val w0.val = 1 then flipBit3Spec bits.val w1.val else bits.val))) :=
  wp_to_exists (by
    unfold ccx14_truth_step
    step* <;> simp_all <;> omega)

-- C4: ccx14_truth_row_ok
theorem s5_ccx14_truth_row_ok_iff (input out_bits phase_mod8 : Std.U8) :
    ∃ ok_b, ccx14_truth_row_ok input out_bits phase_mod8 = ok ok_b ∧
      (ok_b = true ↔ input.val < 8 ∧ out_bits.val = input.val ∧
        phase_mod8.val % 8 = 4 * (input.val % 2) * ((input.val / 2) % 2) * ((input.val / 4) % 2)) :=
  wp_to_exists (by
    unfold ccx14_truth_row_ok
    step* <;> simp_all
    all_goals try omega
    all_goals (
      have ha : input.val % 2 ≤ 1 := by omega
      have hb : (input.val / 2) % 2 ≤ 1 := by omega
      have ht : (input.val / 4) % 2 ≤ 1 := by omega
      have h1 : 4 * (input.val % 2) * ((input.val / 2) % 2) ≤ 4 := by nlinarith
      have h2 : 4 * (input.val % 2) * ((input.val / 2) % 2) * ((input.val / 4) % 2) ≤ 4 := by nlinarith
      scalar_tac))

-- C5: ccx14_t_charge
@[local step]
theorem ccx14_t_charge_spec (ccx_count t_per_ccx : Std.U64) :
    ccx14_t_charge ccx_count t_per_ccx ⦃ out =>
      (out.isSome ↔ t_per_ccx.val = 7 ∧ ccx_count.val * 7 ≤ U64.max) ∧
      (∀ v, out = some v → v.val = ccx_count.val * 7) ⦄ := by
  unfold ccx14_t_charge; rw [u64_max_val]; step* <;> simp_all <;> omega

theorem s5_ccx14_t_charge_iff (ccx_count t_per_ccx : Std.U64) :
    ∃ out, ccx14_t_charge ccx_count t_per_ccx = ok out ∧
      (out.isSome ↔ t_per_ccx.val = 7 ∧ ccx_count.val * 7 ≤ U64.max) ∧
      (∀ v, out = some v → v.val = ccx_count.val * 7) :=
  wp_to_exists (ccx14_t_charge_spec ccx_count t_per_ccx)

def ccx14ProgramGateSpec (idx : ℕ) : ℕ × ℕ × ℕ :=
  if idx = 0 then (0, 2, 0)
  else if idx = 1 then (3, 1, 2)
  else if idx = 2 then (2, 2, 0)
  else if idx = 3 then (3, 0, 2)
  else if idx = 4 then (1, 2, 0)
  else if idx = 5 then (3, 1, 2)
  else if idx = 6 then (2, 2, 0)
  else if idx = 7 then (3, 0, 2)
  else if idx = 8 then (1, 1, 0)
  else if idx = 9 then (1, 2, 0)
  else if idx = 10 then (3, 0, 1)
  else if idx = 11 then (1, 0, 0)
  else if idx = 12 then (2, 1, 0)
  else if idx = 13 then (3, 0, 1)
  else if idx = 14 then (0, 2, 0)
  else (255, 0, 0)

-- C6: ccx14_program_gate
theorem s5_ccx14_program_gate_iff (idx : Std.U8) :
    ∃ gate, ccx14_program_gate idx = ok gate ∧
      (gate.1.val, gate.2.1.val, gate.2.2.val) = ccx14ProgramGateSpec idx.val := by
  unfold ccx14_program_gate ccx14ProgramGateSpec
  split <;> refine ⟨_, rfl, ?_⟩
  all_goals try decide
  · rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have ne_of : ∀ {k : ℕ} {x : Std.U8}, x.val = k → idx ≠ x → idx.val ≠ k :=
      fun hxv hne hv => hne (UScalar.eq_of_val_eq (hv.trans hxv.symm))
    rw [ite_eq_right (ne_of (by decide) h0), ite_eq_right (ne_of (by decide) h1), ite_eq_right (ne_of (by decide) h2),
        ite_eq_right (ne_of (by decide) h3), ite_eq_right (ne_of (by decide) h4), ite_eq_right (ne_of (by decide) h5),
        ite_eq_right (ne_of (by decide) h6), ite_eq_right (ne_of (by decide) h7), ite_eq_right (ne_of (by decide) h8),
        ite_eq_right (ne_of (by decide) h9), ite_eq_right (ne_of (by decide) h10), ite_eq_right (ne_of (by decide) h11),
        ite_eq_right (ne_of (by decide) h12), ite_eq_right (ne_of (by decide) h13), ite_eq_right (ne_of (by decide) h14)]
    decide

-- Helper: checked_mul_u128_s5
@[local step]
private theorem checked_mul_u128_s5_spec (a b : Std.U128) :
    checked_mul_u128_s5 a b ⦃ out =>
      (out.isSome ↔ a.val * b.val ≤ U128.max) ∧ (∀ v, out = some v → v.val = a.val * b.val) ⦄ := by
  unfold checked_mul_u128_s5
  step* <;> simp_all
  · have hb : 1 ≤ b.val := by omega
    have hdiv := Nat.div_add_mod U128.max b.val
    have hmod : U128.max % b.val < b.val := Nat.mod_lt _ hb
    have hgt : lim.val + 1 ≤ a.val := by omega
    have hmul : (lim.val + 1) * b.val ≤ a.val * b.val := Nat.mul_le_mul_right b.val hgt
    have hlim : lim.val = U128.max / b.val := by rw [u128_max_val]; omega
    nlinarith
  · have hb : 1 ≤ b.val := by omega
    have hdiv := Nat.div_add_mod U128.max b.val
    have hlim : lim.val = U128.max / b.val := by rw [u128_max_val]; omega
    have hmul : a.val * b.val ≤ (U128.max / b.val) * b.val := by
      rw [← hlim]; exact Nat.mul_le_mul_right b.val (by omega)
    rw [Nat.mul_comm b.val (U128.max / b.val)] at hdiv; omega
  · have hb : 1 ≤ b.val := by omega
    have hdiv := Nat.div_add_mod U128.max b.val
    have hlim : lim.val = U128.max / b.val := by rw [u128_max_val]; omega
    have hmul : a.val * b.val ≤ (U128.max / b.val) * b.val := by
      rw [← hlim]; exact Nat.mul_le_mul_right b.val (by omega)
    rw [Nat.mul_comm b.val (U128.max / b.val)] at hdiv; omega

-- D1: plan_cost_prefix_checked
set_option maxHeartbeats 600000 in
theorem s5_plan_cost_prefix_checked_iff
    (live_q disjoint_q : Std.U64) (per_run_ands : Std.U128)
    (toffoli_to_t : Std.U64) (has_prefix : Bool) (prefix_m : Std.U64) :
    ∃ out, plan_cost_prefix_checked live_q disjoint_q per_run_ands toffoli_to_t has_prefix prefix_m = ok out ∧
      (out.isSome ↔ live_q.val ≤ disjoint_q.val ∧ (toffoli_to_t.val = 4 ∨ toffoli_to_t.val = 7) ∧
        (has_prefix = true → 1 ≤ prefix_m.val) ∧
        per_run_ands.val * toffoli_to_t.val ≤ U128.max ∧
        live_q.val * (per_run_ands.val * toffoli_to_t.val) ≤ U128.max ∧
        (has_prefix = true →
          per_run_ands.val * prefix_m.val ≤ U128.max ∧
          per_run_ands.val * prefix_m.val * toffoli_to_t.val ≤ U128.max ∧
          live_q.val * (per_run_ands.val * prefix_m.val * toffoli_to_t.val) ≤ U128.max)) ∧
      (∀ t qt ca ct cqt, out = some (t, qt, ca, ct, cqt) →
        t.val = per_run_ands.val * toffoli_to_t.val ∧ qt.val = live_q.val * t.val ∧
        (if has_prefix then ca.val = per_run_ands.val * prefix_m.val ∧ ct.val = ca.val * toffoli_to_t.val ∧ cqt.val = live_q.val * ct.val
         else ca.val = 0 ∧ ct.val = 0 ∧ cqt.val = 0)) :=
  wp_to_exists (by
    unfold plan_cost_prefix_checked
    cases has_prefix <;> (step* <;> simp_all <;> try omega)
    all_goals (
      first
      | (refine ⟨by omega, ?_⟩; rintro _ _ _ _ _ rfl rfl rfl rfl rfl; simp_all)
      | (rintro _ _ _ _ _ rfl rfl rfl rfl rfl; simp_all)))

-- D2: plan_cost_ip_modmul_checked
theorem s5_plan_cost_ip_modmul_checked_iff
    (live_q disjoint_q : Std.U64) (ands : Std.U128) (toffoli_to_t : Std.U64) (t_count : Std.U128) :
    ∃ out, plan_cost_ip_modmul_checked live_q disjoint_q ands toffoli_to_t t_count = ok out ∧
      (out.isSome ↔ live_q.val ≤ disjoint_q.val ∧ (toffoli_to_t.val = 4 ∨ toffoli_to_t.val = 7) ∧
        ands.val * toffoli_to_t.val = t_count.val ∧ live_q.val * t_count.val ≤ U128.max) ∧
      (∀ qt, out = some qt → qt.val = live_q.val * t_count.val) :=
  wp_to_exists (by
    unfold plan_cost_ip_modmul_checked
    step* <;> simp_all <;> try omega
    all_goals (have : t_count.val ≤ U128.max := by scalar_tac; omega))

-- D3: plan_cost_pebbling_checked
theorem s5_plan_cost_pebbling_checked_iff (live_q_peak fwd rev fu : Std.U64) :
    ∃ out, plan_cost_pebbling_checked live_q_peak fwd rev fu = ok out ∧
      (out.isSome ↔ live_q_peak.val * (fwd.val + rev.val + 2 * fu.val) ≤ U128.max) ∧
      (∀ ws qt, out = some (ws, qt) →
        ws.val = fwd.val + rev.val + 2 * fu.val ∧ qt.val = live_q_peak.val * ws.val) :=
  wp_to_exists (by
    unfold plan_cost_pebbling_checked
    step* <;> simp_all <;> try (rw [u128_max_val]; omega))

-- D4: plan_cost_order_finding_settle
set_option maxHeartbeats 600000 in
theorem s5_plan_cost_order_finding_settle_iff
    (phase_t ccx_count t_per_ccx named_q measured_sites : Std.U64) (err_le_budget : Bool) :
    ∃ out, plan_cost_order_finding_settle phase_t ccx_count t_per_ccx named_q measured_sites err_le_budget = ok out ∧
      (out.isSome ↔ err_le_budget = true ∧ (t_per_ccx.val = 0 ∨ t_per_ccx.val = 7) ∧
        ccx_count.val * t_per_ccx.val ≤ U64.max ∧
        phase_t.val + ccx_count.val * t_per_ccx.val ≤ U64.max ∧
        named_q.val + (if measured_sites.val > 0 then 1 else 0) ≤ U64.max) ∧
      (∀ ct comb tq, out = some (ct, comb, tq) →
        ct.val = ccx_count.val * t_per_ccx.val ∧ comb.val = phase_t.val + ct.val ∧
        tq.val = named_q.val + (if measured_sites.val > 0 then 1 else 0)) :=
  wp_to_exists (by
    unfold plan_cost_order_finding_settle
    cases err_le_budget <;> (step* <;> simp_all <;> try (rw [u64_max_val]; omega))
    all_goals (
      by_cases hms : 0 < measured_sites.val
      · simp only [hms, ↓reduceIte, bind_ok]; step* <;> simp_all <;> rw [u64_max_val] <;> omega
      · simp only [hms, ↓reduceIte, bind_ok]; step* <;> simp_all <;> rw [u64_max_val] <;> omega))

end ForShor2.OrderFindingS5Bridge
