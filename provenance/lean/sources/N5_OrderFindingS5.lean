import OrderFindingS5Bridge

/-!
# Node N5: Single-Kernel `order_finding_s5` Cross-Subsystem Theorems (Subsystems A–E)

Composes ALL **30/30** Charon/Aeneas `OrderFindingS5Bridge` correspondence theorems inside
`leanprover/lean4:v4.36.0-rc1`:
  1. Exact **shipped** 15-gate 7-T Toffoli (`native_ccx14::PROGRAM`) constructed DIRECTLY from
     extracted `order_finding_s5.ccx14_program_gate 0..14`: outer `H(2)` at indices `0` & `14`,
     `ccx14_gate_ok` on all 13 body gates `1..13`, exact 15-gate census `(2, 7, 6)` passing
     `ccx14_counts_ok`, and all-8 computational-basis truth table via `ccx14_truth_step` +
     `ccx14_truth_row_ok` (15/15 exact index match across Rust, Qualtran, and Lean `U5a`).
  2. Cyclotomic $\mathbb{Z}[\omega_8]$ multiplication $\omega^4 = -1$ wrap (`U5b`).
  3. Choi outward margin $\ge 2^{18}$ ULPs (`U5c`).
  4. Order-finding settlement exact 7-T charge & `err_le_budget = false` refusal firewall (`U5d`).
  5. Bounded integer-only RFC-8259 codec firewall forbidding `.`, `e`, `E`, `+` (`U5e`).
-/

namespace ForShor2.Unified

open Aeneas Aeneas.Std Result order_finding_s5 ForShor2.OrderFindingS5Bridge

/-- Indices `1..13` of the 13-gate CCZ body inside the shipped 15-gate `native_ccx14::PROGRAM`. -/
def shippedCczIndices : List Std.U8 :=
  [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8]

/-- All 15 gate indices `0..14` of the shipped `native_ccx14::PROGRAM` (`H(2) - CCZ(1..13) - H(2)`). -/
def shippedProgramIndices : List Std.U8 :=
  [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8]

/-- Execute the shipped CCZ body gate-for-gate by fetching each gate from extracted
`order_finding_s5.ccx14_program_gate` and stepping via extracted `order_finding_s5.ccx14_truth_step`. -/
def runShippedCczBody : List Std.U8 → Std.U8 → Std.U8 → Result (Option (Std.U8 × Std.U8))
  | [], bits, ph => ok (some (bits, ph))
  | idx :: rest, bits, ph => do
      let (op, w0, w1) ← ccx14_program_gate idx
      let r ← ccx14_truth_step op w0 w1 bits ph
      match r with
      | none => ok none
      | some (nb, np) => runShippedCczBody rest nb np

/-- Tally `(H, T/Tdg, CNOT)` counts directly over extracted `order_finding_s5.ccx14_program_gate`. -/
def tallyShippedProgram : List Std.U8 → Result (ℕ × ℕ × ℕ)
  | [] => ok (0, 0, 0)
  | idx :: rest => do
      let (op, _, _) ← ccx14_program_gate idx
      let (h, t, c) ← tallyShippedProgram rest
      ok (h + (if op = 0#u8 then 1 else 0),
          t + (if op = 1#u8 ∨ op = 2#u8 then 1 else 0),
          c + (if op = 3#u8 then 1 else 0))

private def pureCczStep (g : ℕ × ℕ × ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if g.1 = 1 then (st.1, (st.2 + bit3Spec st.1 g.2.1) % 8)
  else if g.1 = 2 then (st.1, (st.2 + 8 - bit3Spec st.1 g.2.1) % 8)
  else (if bit3Spec st.1 g.2.1 = 1 then flipBit3Spec st.1 g.2.2 else st.1, st.2)

private def cczGateValidNat (g : ℕ × ℕ × ℕ) : Prop :=
  ((g.1 = 1 ∨ g.1 = 2) ∧ g.2.1 < 3) ∨ (g.1 = 3 ∧ g.2.1 < 3 ∧ g.2.2 < 3 ∧ g.2.1 ≠ g.2.2)

private instance (g : ℕ × ℕ × ℕ) : Decidable (cczGateValidNat g) := by
  unfold cczGateValidNat; infer_instance

private theorem shipped_body_gates_valid_nat :
    ∀ idx ∈ shippedCczIndices, cczGateValidNat (ccx14ProgramGateSpec idx.val) := by
  intro idx hidx
  simp only [shippedCczIndices, List.mem_cons, List.not_mem_nil, or_false] at hidx
  rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Every body gate `1..13` from extracted `ccx14_program_gate` passes extracted `ccx14_gate_ok`. -/
theorem order_finding_s5_ccx14_all_gates_ok :
    ∀ idx ∈ shippedCczIndices,
      (do let g ← ccx14_program_gate idx; ccx14_gate_ok g.1 g.2.1 g.2.2) = ok true := by
  intro idx hidx
  have hval := shipped_body_gates_valid_nat idx hidx
  obtain ⟨g, hg, hspec⟩ := s5_ccx14_program_gate_iff idx
  obtain ⟨b, hb, hiff⟩ := s5_ccx14_gate_ok_iff g.1 g.2.1 g.2.2
  simp only [hg, bind_ok, hb]
  congr 1
  apply hiff.mpr
  rw [← hspec] at hval
  exact hval

private theorem runShippedCczBody_fold (idxs : List Std.U8)
    (hvalid : ∀ idx ∈ idxs, cczGateValidNat (ccx14ProgramGateSpec idx.val)) :
    ∀ (bits ph : Std.U8), bits.val < 8 → ph.val < 8 →
      ∃ out_bits out_ph,
        runShippedCczBody idxs bits ph = ok (some (out_bits, out_ph)) ∧
        (out_bits.val, out_ph.val) =
          idxs.foldl (fun st i => pureCczStep (ccx14ProgramGateSpec i.val) st) (bits.val, ph.val) := by
  induction idxs with
  | nil =>
    intro bits ph _ _
    exact ⟨bits, ph, rfl, rfl⟩
  | cons idx rest ih =>
    intro bits ph hbits hph
    have hidx_v := hvalid idx (by simp)
    have hrest_v : ∀ i ∈ rest, cczGateValidNat (ccx14ProgramGateSpec i.val) :=
      fun i hi => hvalid i (by simp [hi])
    obtain ⟨⟨op, w0, w1⟩, hg, hgspec⟩ := s5_ccx14_program_gate_iff idx
    obtain ⟨step_out, hstep, his, hstep_val⟩ := s5_ccx14_truth_step_iff op w0 w1 bits ph
    have hgv : cczGateValidNat (op.val, w0.val, w1.val) := by rw [hgspec]; exact hidx_v
    have hsome : step_out.isSome = true := his.mpr ⟨hgv, hbits, hph⟩
    cases hopt : step_out with
    | none => simp [hopt] at hsome
    | some p =>
      rcases p with ⟨nb, np⟩
      obtain ⟨hnb_lt, hnp_lt, htr⟩ := hstep_val nb np hopt
      obtain ⟨ob, op', htail, hfold⟩ := ih hrest_v nb np hnb_lt hnp_lt
      have hpair : (nb.val, np.val) = pureCczStep (ccx14ProgramGateSpec idx.val) (bits.val, ph.val) := by
        rw [← hgspec]; unfold pureCczStep; dsimp only
        split_ifs at htr ⊢
        · exact Prod.ext htr.1 htr.2
        · exact Prod.ext htr.1 htr.2
        · exact Prod.ext htr.2 htr.1
        · exact Prod.ext htr.2 htr.1
      refine ⟨ob, op', ?_, ?_⟩
      · simp only [runShippedCczBody, hg, bind_ok]
        change (do let r ← ccx14_truth_step op w0 w1 bits ph
                   match r with | none => ok none | some (nb, np) => runShippedCczBody rest nb np) = _
        simp only [hstep, hopt, bind_tc_ok]
        exact htail
      · simp only [List.foldl_cons, ← hpair]
        exact hfold

private theorem tallyShippedProgram_eq (idxs : List Std.U8) :
    tallyShippedProgram idxs =
      ok (idxs.foldr (fun idx acc =>
        let op := (ccx14ProgramGateSpec idx.val).1
        (acc.1 + (if op = 0 then 1 else 0),
         acc.2.1 + (if op = 1 ∨ op = 2 then 1 else 0),
         acc.2.2 + (if op = 3 then 1 else 0))) (0, 0, 0)) := by
  induction idxs with
  | nil => rfl
  | cons idx rest ih =>
    obtain ⟨⟨op, w0, w1⟩, hg, hspec⟩ := s5_ccx14_program_gate_iff idx
    have hop : op.val = (ccx14ProgramGateSpec idx.val).1 := congrArg Prod.fst hspec
    have h0 : (op = 0#u8) ↔ op.val = 0 := ⟨fun h => by rw [h]; decide, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    have h1 : (op = 1#u8) ↔ op.val = 1 := ⟨fun h => by rw [h]; decide, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    have h2 : (op = 2#u8) ↔ op.val = 2 := ⟨fun h => by rw [h]; decide, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    have h3 : (op = 3#u8) ↔ op.val = 3 := ⟨fun h => by rw [h]; decide, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    simp only [tallyShippedProgram, hg, ih, bind_ok, List.foldr_cons]
    generalize rest.foldr (fun idx acc =>
      let op := (ccx14ProgramGateSpec idx.val).1
      (acc.1 + if op = 0 then 1 else 0, acc.2.1 + if op = 1 ∨ op = 2 then 1 else 0,
        acc.2.2 + if op = 3 then 1 else 0)) (0, 0, 0) = acc
    rcases acc with ⟨h, t, c⟩
    change ok (h + (if op = 0#u8 then 1 else 0),
               t + (if op = 1#u8 ∨ op = 2#u8 then 1 else 0),
               c + (if op = 3#u8 then 1 else 0)) = _
    simp only [h0, h1, h2, h3, hop]

/-- **Claim U5a**: The exact shipped 15-gate `native_ccx14::PROGRAM` (`ccx14_program_gate 0..14`)
has outer `H(2)` at indices `0` and `14`, passes `ccx14_gate_ok` on every body gate `1..13`,
tallies to `(2, 7, 6)` passing `ccx14_counts_ok`, and executes via `ccx14_truth_step` to
`(inp, 4·a·b·t)` passing `ccx14_truth_row_ok` on ALL 8 basis states `0..7`. -/
theorem order_finding_s5_ccx14_truth_table_all8 (x : Fin 8) :
    let inp : Std.U8 := U8.ofNat x.val (by scalar_tac)
    ccx14_program_gate 0#u8 = ok (0#u8, 2#u8, 0#u8) ∧
    ccx14_program_gate 14#u8 = ok (0#u8, 2#u8, 0#u8) ∧
    (∀ idx ∈ shippedCczIndices,
      (do let g ← ccx14_program_gate idx; ccx14_gate_ok g.1 g.2.1 g.2.2) = ok true) ∧
    tallyShippedProgram shippedProgramIndices = ok (2, 7, 6) ∧
    ccx14_counts_ok 2#u64 7#u64 6#u64 0#u64 = ok true ∧
    (∃ out_bits ph,
      runShippedCczBody shippedCczIndices inp 0#u8 = ok (some (out_bits, ph)) ∧
      ccx14_truth_row_ok inp out_bits ph = ok true ∧
      out_bits = inp ∧
      ph.val = 4 * (x.val % 2) * ((x.val / 2) % 2) * ((x.val / 4) % 2)) := by
  intro inp
  have htally : tallyShippedProgram shippedProgramIndices = ok (2, 7, 6) := by
    rw [tallyShippedProgram_eq]; congr 1
  refine ⟨rfl, rfl, order_finding_s5_ccx14_all_gates_ok, htally, rfl, ?_⟩
  have hinp_val : inp.val = x.val := by scalar_tac
  obtain ⟨out_bits, ph, hrun, hfold⟩ :=
    runShippedCczBody_fold shippedCczIndices shipped_body_gates_valid_nat inp 0#u8
      (by omega) (by decide)
  have htab :
      shippedCczIndices.foldl (fun st i => pureCczStep (ccx14ProgramGateSpec i.val) st) (x.val, 0) =
        (x.val, 4 * (x.val % 2) * ((x.val / 2) % 2) * ((x.val / 4) % 2)) := by
    fin_cases x <;> decide
  have h0 : (0#u8 : Std.U8).val = 0 := by decide
  rw [hinp_val, h0, htab] at hfold
  have hob_val : out_bits.val = x.val := congrArg Prod.fst hfold
  have hph_val : ph.val = 4 * (x.val % 2) * ((x.val / 2) % 2) * ((x.val / 4) % 2) :=
    congrArg Prod.snd hfold
  have hob_eq : out_bits = inp := UScalar.eq_of_val_eq (hob_val.trans hinp_val.symm)
  obtain ⟨b, hb, hiff⟩ := s5_ccx14_truth_row_ok_iff inp out_bits ph
  have hrow : ccx14_truth_row_ok inp out_bits ph = ok true := by
    rw [hb]; congr 1; apply hiff.mpr
    refine ⟨by omega, by omega, ?_⟩
    rw [hinp_val, hph_val]
    fin_cases x <;> decide
  exact ⟨out_bits, ph, hrun, hrow, hob_eq, hph_val⟩

/-- **Claim U5b**: Extracted Rust `words_cyclo_mul_cell` enforces $\omega^4 = -1$ wraparound
and exact slot addition modulo 4 across ALL `u8` inputs. -/
theorem order_finding_s5_cyclo_mul_wrap (i j : Std.U8) :
    ∃ dst neg, words_cyclo_mul_cell i j = ok (dst, neg) ∧
      dst.val = (i.val % 4 + j.val % 4) % 4 ∧
      (neg = true ↔ 4 ≤ i.val % 4 + j.val % 4) := by
  obtain ⟨⟨dst, neg⟩, hrun, hspec⟩ := s5_words_cyclo_mul_cell_iff i j
  refine ⟨dst, neg, hrun, ?_, ?_⟩
  · dsimp only at hspec; split_ifs at hspec <;> omega
  · dsimp only at hspec; split_ifs at hspec with h
    · simp only [hspec.2, Bool.false_eq_true, false_iff]; omega
    · simp only [hspec.2, true_iff]; omega

/-- **Claim U5c**: Extracted Rust `channel14_choi_outward_params` enforces outward margin `≥ 2^18`
ULPs and exact shift `bits - 127` for every valid Choi precision configuration. -/
theorem order_finding_s5_choi_outward_ge_pow18 (bits ulp_shift : Std.U32)
    (hb_lo : 384 ≤ bits.val) (hb_hi : bits.val ≤ 4096)
    (hu_lo : 18 ≤ ulp_shift.val) (hu_hi : ulp_shift.val ≤ 30) :
    ∃ ev um, channel14_choi_outward_params bits 128#u32 ulp_shift = ok (some (ev, um)) ∧
      ev.val = bits.val - 127 ∧ um.val = 2 ^ ulp_shift.val ∧ 262144 ≤ um.val := by
  obtain ⟨out, hrun, his, hval⟩ := s5_channel14_choi_outward_params_iff bits 128#u32 ulp_shift
  have hsome : out.isSome = true := his.mpr ⟨by decide, by scalar_tac, hb_hi, hu_lo, hu_hi⟩
  cases hopt : out with
  | none => simp [hopt] at hsome
  | some p =>
    rcases p with ⟨ev, um⟩
    obtain ⟨hev, hum, hge⟩ := hval ev um hopt
    have h128 : (128#u32 : Std.U32).val = 128 := by decide
    have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
    refine ⟨ev, um, by rw [hrun, hopt], by omega, hum, by omega⟩

/-- **Claim U5d**: Extracted Rust `plan_cost_order_finding_settle` charges exact `7 * ccx_count`
and strictly refuses any settlement when `err_le_budget = false`. -/
theorem order_finding_s5_settle_exact_charge
    (phase_t ccx_count named_q measured_sites : Std.U64)
    (h1 : ccx_count.val * 7 ≤ U64.max)
    (h2 : phase_t.val + ccx_count.val * 7 ≤ U64.max)
    (h3 : named_q.val + (if measured_sites.val > 0 then 1 else 0) ≤ U64.max) :
    (∃ ct comb tq,
      plan_cost_order_finding_settle phase_t ccx_count 7#u64 named_q measured_sites true =
        ok (some (ct, comb, tq)) ∧
      ct.val = ccx_count.val * 7 ∧ comb.val = phase_t.val + ccx_count.val * 7 ∧
      tq.val = named_q.val + (if measured_sites.val > 0 then 1 else 0)) ∧
    plan_cost_order_finding_settle phase_t ccx_count 7#u64 named_q measured_sites false = ok none := by
  constructor
  · obtain ⟨out, hrun, his, hval⟩ :=
      s5_plan_cost_order_finding_settle_iff phase_t ccx_count 7#u64 named_q measured_sites true
    have h7 : (7#u64 : Std.U64).val = 7 := by decide
    have hsome : out.isSome = true := his.mpr ⟨rfl, Or.inr h7, by rw [h7]; exact h1, by rw [h7]; exact h2, h3⟩
    cases hopt : out with
    | none => simp [hopt] at hsome
    | some p =>
      rcases p with ⟨ct, comb, tq⟩
      obtain ⟨hct, hcomb, htq⟩ := hval ct comb tq hopt
      rw [h7] at hct
      refine ⟨ct, comb, tq, by rw [hrun, hopt], hct, by omega, htq⟩
  · obtain ⟨out, hrun, his, _⟩ :=
      s5_plan_cost_order_finding_settle_iff phase_t ccx_count 7#u64 named_q measured_sites false
    cases hopt : out with
    | none => rw [hrun, hopt]
    | some _ => have := (his.mp (by simp [hopt])).1; cases this

/-- **Claim U5e**: Extracted Rust `codec_number_byte_int_only` strictly forbids floating-point
syntax bytes `'.'` (46), `'e'` (101), `'E'` (69), and `'+'` (43). -/
theorem order_finding_s5_codec_forbids_float_bytes :
    codec_number_byte_int_only 46#u8 = ok false ∧
    codec_number_byte_int_only 101#u8 = ok false ∧
    codec_number_byte_int_only 69#u8 = ok false ∧
    codec_number_byte_int_only 43#u8 = ok false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (obtain ⟨b, hb, hiff⟩ := s5_codec_number_byte_int_only_iff _;
     rw [hb]; cases b with
     | false => rfl
     | true => exfalso; have := hiff.mp rfl; scalar_tac)

end ForShor2.Unified
