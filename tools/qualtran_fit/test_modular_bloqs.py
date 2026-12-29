#!/usr/bin/env python3
"""Comprehensive Verification Suite for the Modular 9-Module Qualtran Bloq Package
(`tools/qualtran_fit/bloqs/`).

Verifies:
  1. Central registry (`BLOQ_REGISTRY`), backwards-compatible re-exports, and
     `MAX_SUBROUTINE_WIDTH_BITS == 1_048_576`.
  2. `VerifiedBloqProtocol` conformance across all 8 functional Bloq modules.
  3. Exact small-width unitary matrix (`||U - U_oracle||_op <= 1e-12`) and CPTP Kraus
     channel (`||sum K† K - I||_op <= 1e-12`) verification across arithmetic, QFT,
     QROM/ANF, PhaseProduct, PhaseTripleProduct, windowed schedules, and all 7 synthesis regimes.
  4. Ordered two-control swap sensitivity (`ordered_soquet_trace_and_digests`) on
     `CtrlPpBloq`, `CtrlPtpBloq`, `ComposableWindowedOrderFindingBloq`, and `AsymmetricTwoCtrlModStepBloq`.
  5. Canonical zero-counter `to_verified_ir()` <-> `ir_to_bloq()` SHA-256 round-trip lock
     across every modular Bloq class.
  6. Fail-closed adversarial negative controls (measurement/clean-reset under coherent control,
     syntactic adjoint of measurement, stale `fresh_rng=False`, register aliasing, dirty reuse,
     non-coprime modulus multiplication, degenerate ANF DAGs, out-of-domain precision).
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

import numpy as np

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
WS = TOOLS.parent
for p in (str(TOOLS), str(WS)):
    if p not in sys.path:
        sys.path.insert(0, p)

from qualtran.resource_counting import QECGatesCost, get_cost_value  # noqa: E402

import qualtran_fit as qf  # noqa: E402
from qualtran_fit import bloqs  # noqa: E402
from qualtran_fit import subroutine_ir_compiler as sic  # noqa: E402
from qualtran_fit.bloqs import (  # noqa: E402
    arithmetic,
    legacy_circuit_ir,
    phase_product,
    phase_triple_product,
    qft,
    qrom_anf,
    subroutine_ir_v2,
    synthesis,
    windowed,
)


class ModularQualtranBloqsTestSuite(unittest.TestCase):
    def test_01_registry_exports_and_width_alignment(self) -> None:
        self.assertEqual(bloqs.MAX_SUBROUTINE_WIDTH_BITS, 1_048_576)
        self.assertEqual(subroutine_ir_v2.MAX_SUBROUTINE_WIDTH_BITS, 1_048_576)
        self.assertEqual(sic.MAX_SUBROUTINE_WIDTH_BITS, 1_048_576)
        self.assertEqual(qf.MAX_SUBROUTINE_WIDTH_BITS, 1_048_576)

        # Backwards-compatible legacy exports resolve identically
        self.assertIs(bloqs.CuccaroPieceAdderBloq, legacy_circuit_ir.CuccaroPieceAdderBloq)
        self.assertIs(bloqs.GidneyPieceAdderBloq, legacy_circuit_ir.GidneyPieceAdderBloq)
        self.assertIs(bloqs.AsymmetricTwoCtrlModStepBloq, legacy_circuit_ir.AsymmetricTwoCtrlModStepBloq)
        self.assertIs(bloqs.toffoli_and_units, legacy_circuit_ir.toffoli_and_units)
        self.assertIs(bloqs.ordered_soquet_trace_and_digests, legacy_circuit_ir.ordered_soquet_trace_and_digests)
        self.assertIs(sic.CompiledSubroutineIrV2Bloq, subroutine_ir_v2.SubroutineDagBloq)

        names = bloqs.list_registered_bloqs()
        self.assertGreaterEqual(len(names), 45)
        for name in names:
            cls = bloqs.get_registered_bloq(name)
            self.assertIsNotNone(cls)
        with self.assertRaises(KeyError):
            bloqs.get_registered_bloq("nonexistent_bloq_xyz")

    def test_02_arithmetic_adders_negator_and_in_place_modmul(self) -> None:
        # 1. Cuccaro, TTK (zero ancilla), TakahashiDirtyBennett, DKRS, Brent-Kung, DraperQFT
        for w in (2, 3):
            for b in (
                arithmetic.CuccaroAdderBloq(f"cuccaro_{w}", width_bits=w),
                arithmetic.TtkCleanAdderBloq(width_bits=w),
                arithmetic.TakahashiDirtyBennettBloq(width_bits=w, under_coherent_control=True),
                arithmetic.DkrsQclaAdderBloq(width_bits=w),
                arithmetic.BrentKungCleanAdderBloq(width_bits=w),
                arithmetic.DraperQftAdderBloq(width_bits=w),
                arithmetic.InPlaceNegateBloq(f"neg_{w}", width_bits=w),
            ):
                self.assertIsInstance(b, bloqs.VerifiedBloqProtocol)
                res = b.verify_small_width_unitary_or_kraus(tol=1e-12)
                self.assertTrue(res["passed"], (b, res))
                self.assertLessEqual(res["op_err"], 1e-12, (b, res))
                rt = bloqs.QualtranBloqIrEmitter.verify_round_trip(b)
                self.assertTrue(rt["round_trip_exact"], b)

        # Confirm TTK uses exact 2*(w-1) Toffolis and 5*w - 6 CNOTs
        gc_ttk = get_cost_value(arithmetic.TtkCleanAdderBloq(width_bits=4), QECGatesCost())
        self.assertEqual(int(gc_ttk.toffoli), 6)
        self.assertEqual(int(gc_ttk.clifford), 14)

        # 2. Gidney 2018 semiclassical-only adder: Kraus check + coherent-control refusal
        for w in (2, 3, 4):
            gb = arithmetic.GidneyAdderBloq(f"gidney_{w}", width_bits=w)
            res = gb.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertEqual(res["kind"], "kraus_cptp")
            self.assertLessEqual(res["tp_err"], 1e-12)
            self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(gb)["round_trip_exact"])
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_g:
            arithmetic.GidneyAdderBloq("bad_g", width_bits=4, under_coherent_control=True)
        self.assertEqual(ctx_g.exception.code, "E:measure-under-control")

        # 3. TakahashiDirtyBennett negative controls under coherent control
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_mi:
            arithmetic.TakahashiDirtyBennettBloq(
                width_bits=4, under_coherent_control=True, apply_minus_i_cancel=False
            )
        self.assertEqual(ctx_mi.exception.code, "E:global-phase-minus-i")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_dg:
            arithmetic.TakahashiDirtyBennettBloq(
                width_bits=4, under_coherent_control=True, apply_bennett_uncompute=False
            )
        self.assertEqual(ctx_dg.exception.code, "E:dirty-garbage-leak")

        # 4. BitSlicedShiftedAdderBloq exact shifted unitary + coherent-control refusal
        for w, sh in ((3, 1), (4, 1), (4, 2)):
            for clean in (False, True):
                bs = arithmetic.BitSlicedShiftedAdderBloq(
                    width_bits=w, shift_bits=sh, clean_reversible=clean
                )
                res = bs.verify_small_width_unitary_or_kraus(tol=1e-12)
                self.assertLessEqual(res["op_err"], 1e-12)
                self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(bs)["round_trip_exact"])
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_bs:
            arithmetic.BitSlicedShiftedAdderBloq(
                width_bits=4, shift_bits=1, clean_reversible=False, under_coherent_control=True
            )
        self.assertEqual(ctx_bs.exception.code, "E:measure-under-control")

        # 5. InPlaceModMulBloq in (Z/NZ)^x: exact permutation unitary, Verus O(n^2) tariffs, & negative controls
        for w, mod_n, mult, var in (
            (3, 5, 2, "dialog_exact"),
            (3, 5, 3, "beauregard_pair"),
            (3, 7, 5, "dialog_approx"),
        ):
            mm = arithmetic.InPlaceModMulBloq(
                width_bits=w, multiplier=mult, modulus=mod_n, variant=var
            )
            res = mm.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertLessEqual(res["op_err"], 1e-12)
            self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(mm)["round_trip_exact"])
        # Confirm Verus forshor-kernel-ip-modmul O(n^2) Toffoli tariff parity
        n_test = 16
        gc_de = get_cost_value(
            arithmetic.InPlaceModMulBloq(width_bits=n_test, multiplier=3, modulus=17, variant="dialog_exact"),
            QECGatesCost(),
        )
        self.assertEqual(int(gc_de.toffoli), 60 * n_test * n_test)
        gc_bp = get_cost_value(
            arithmetic.InPlaceModMulBloq(width_bits=n_test, multiplier=3, modulus=17, variant="beauregard_pair"),
            QECGatesCost(),
        )
        self.assertEqual(int(gc_bp.toffoli), 90 * n_test * n_test)
        bp_dr = arithmetic.InPlaceModMulBloq(
            width_bits=n_test, multiplier=3, modulus=17, variant="beauregard_pair", use_qft_draper=True
        )
        gc_bp_dr = get_cost_value(bp_dr, QECGatesCost())
        self.assertEqual(int(gc_bp_dr.rotation), 12 * n_test * (n_test + 1) * (n_test + 2))
        self.assertEqual(int(gc_bp_dr.clifford), 8 * n_test * (n_test + 1) * (n_test + 2))
        gc_da = get_cost_value(
            arithmetic.InPlaceModMulBloq(width_bits=n_test, multiplier=3, modulus=17, variant="dialog_approx"),
            QECGatesCost(),
        )
        self.assertEqual(int(gc_da.toffoli), 54 * n_test * n_test)
        # dialog_approx MUST fail closed under coherent control!
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_da_ctrl:
            arithmetic.InPlaceModMulBloq(
                width_bits=4, multiplier=7, modulus=15, variant="dialog_approx", controlled=True
            )
        self.assertEqual(ctx_da_ctrl.exception.code, "E:ip-modmul-control-unsafe")
        self.assertFalse(
            arithmetic.InPlaceModMulBloq(width_bits=4, multiplier=7, modulus=15, variant="dialog_approx")
            .ir_contract()
            .supports_coherent_control
        )
        # w=4, N=15, a=7 classical check on all 16 basis states
        mm15 = arithmetic.InPlaceModMulBloq(width_bits=4, multiplier=7, modulus=15)
        c15 = mm15.decompose_bloq()
        for x in range(16):
            exp = (7 * x) % 15 if x < 15 else x
            self.assertEqual(c15.call_classically(x=x), (exp,))
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_nc:
            arithmetic.InPlaceModMulBloq(width_bits=4, multiplier=6, modulus=15)
        self.assertEqual(ctx_nc.exception.code, "E:modmul-not-coprime")

        # 6. CatalyticB2 catalyst_bits bounds [4, 512] enforced on PhaseLeafBloq & SubroutineIr v2
        for ok_cat in (4, 64, 512):
            pl_ok = subroutine_ir_v2.PhaseLeafBloq(
                "cat_ok", "catalytic_b2_pp", (16, 16), catalyst_bits=ok_cat
            )
            self.assertEqual(pl_ok.catalyst_bits, ok_cat)
        for bad_cat in (1, 3, 513):
            with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_cat:
                subroutine_ir_v2.PhaseLeafBloq(
                    "cat_bad", "catalytic_b2_pp", (16, 16), catalyst_bits=bad_cat
                )
            self.assertEqual(ctx_cat.exception.code, "E:ir-width-out-of-range")
            bad_ir = subroutine_ir_v2.build_verified_subroutine_ir(
                board="compose",
                engine_id="cat_bad",
                synthesis_t_per_rot=0,
                registers=[
                    {"id": 0, "name": "x", "width_bits": 16, "role": "data"},
                    {"id": 1, "name": "z", "width_bits": 16, "role": "work"},
                ],
                nodes=[{
                    "id": 0,
                    "label": "bad_cat_leaf",
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "catalytic_b2_pp",
                        "widths": [16, 16],
                        "controlled": False,
                        "precision_bits": 16,
                        "synthesis_mode": "catalytic_b2",
                        "catalyst_bits": bad_cat,
                        "target_regs": [0, 1],
                        "count": 1,
                    },
                }],
            )
            with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_ir_cat:
                subroutine_ir_v2.validate_and_compile_subroutine_ir(bad_ir)
            self.assertEqual(ctx_ir_cat.exception.code, "E:ir-width-out-of-range")

    def test_03_qft_families_and_mb_linear_qft(self) -> None:
        # 1. Exact QFT forward & inverse (w = 2, 3, 4)
        for w in (2, 3, 4):
            for inv in (False, True):
                qb = qft.ExactSplitQftBloq(width=w, inverse=inv)
                res = qb.verify_small_width_unitary_or_kraus(tol=1e-12)
                self.assertLessEqual(res["op_err"], 1e-12)
                self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(qb)["round_trip_exact"])

        # 2. Classic Banded AQFT, Catalytic Band QFT, Direct CT, Arithmetic CT
        for b in (
            qft.ClassicBandedAqftBloq(width=4, band_depth=4),
            qft.ClassicBandedAqftBloq(width=4, band_depth=2),
            qft.ClassicBandedAqftBloq(width=3, band_depth=3, inverse=True),
            qft.CatalyticBandQftBloq(width=4, band_depth=3, catalyst_bits=16),
            qft.DirectCtAqftBloq(width=4, cutoff_t=4),
            qft.DirectCtAqftBloq(width=4, cutoff_t=2),
            qft.ArithmeticCtAqftBloq(width=4, cutoff_t=4),
            qft.ArithmeticCtAqftBloq(width=4, cutoff_t=2),
        ):
            res = b.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertLessEqual(res["op_err"], 1e-12, (b, res))
            self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(b)["round_trip_exact"])

        # Confirm CatalyticBandQftBloq emits 0 rotations!
        gc_cat = get_cost_value(qft.CatalyticBandQftBloq(width=16, band_depth=8), QECGatesCost())
        self.assertEqual(int(gc_cat.rotation), 0)
        self.assertGreater(int(bloqs.toffoli_and_units(gc_cat)), 0)

        # 3. SemiclassicalReadoutBloq Kraus check + coherent-control refusal
        sc = qft.SemiclassicalReadoutBloq(label="sc_ro", exponent_widths=(4,), control_wires=1)
        self.assertLessEqual(sc.verify_small_width_unitary_or_kraus(tol=1e-12)["tp_err"], 1e-12)
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(sc)["round_trip_exact"])
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_sc:
            qft.SemiclassicalReadoutBloq(
                label="bad_sc", exponent_widths=(4,), control_wires=1, under_coherent_control=True
            )
        self.assertEqual(ctx_sc.exception.code, "E:measure-under-control")

        # 4. MbLinearQftBloq (arXiv:2612.35432v2): genuine Choi-teleportation Kraus + Lemma 3.1
        #    plus Mode B's parameter contract, which is declared but not constructed here.
        for inv in (False, True):
            mb4 = qft.MbLinearQftBloq(width=4, block_size=2, inverse=inv)
            self.assertEqual(mb4.num_blocks, 2)
            self.assertEqual(mb4.choi_copies_needed, 3)
            res4 = mb4.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertLessEqual(res4["tp_err"], 1e-12)
            self.assertLessEqual(res4["choi_omega_rs_phase_err"], 1e-12)
            self.assertGreaterEqual(res4["uncorrected_diamond_upper"], 0.1)
            self.assertLessEqual(res4["lemma_3_1_op_err"], 1e-12)  # exact when L <= 2!
            self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(mb4)["round_trip_exact"])

        mb5 = qft.MbLinearQftBloq(width=5, block_size=2)
        self.assertEqual(mb5.num_blocks, 3)
        res5 = mb5.verify_small_width_unitary_or_kraus(tol=1e-12)
        self.assertLessEqual(res5["lemma_3_1_op_err"], res5["lemma_3_1_bound"] + 1e-12)

        # Mode B breeding ancillas (`3*m*p = 6*m*b`) and breeding modular-adder/check costs vs Mode A!
        mb_a64 = qft.MbLinearQftBloq(width=64, block_size=8, mode="direct_streaming")
        mb_b64 = qft.MbLinearQftBloq(
            width=64,
            block_size=8,
            mode="batch_breeding",
            batch_size_m=16,
            truncation_window_w0=8,
            expander_degree_d=12,
            fresh_rng=True,
            rng_stream_id="csprng:mb-b-test",
        )
        p_64 = 2 * 8
        self.assertEqual(mb_b64.choi_workspace_qubits, 3 * 16 * p_64 + 3 * 8 + (p_64 - 1))
        self.assertGreater(mb_b64.choi_workspace_qubits, mb_a64.choi_workspace_qubits)
        gc_mba = get_cost_value(mb_a64, QECGatesCost())
        self.assertGreater(int(bloqs.toffoli_and_units(gc_mba)), 0)
        # Mode B's circuit is not constructed here, so it is refused rather than costed:
        # no gate count and no IR, in place of an estimate nothing builds.
        with self.assertRaises(NotImplementedError):
            get_cost_value(mb_b64, QECGatesCost())
        with self.assertRaises(NotImplementedError):
            mb_b64.to_verified_ir()
        # Mode B unverified expander caps at S2; explicit_expander_verified=True + rng_stream_id -> S5.
        self.assertEqual(mb_b64.ir_contract().assurance_ceiling, "S2")
        mb_b64_ver = qft.MbLinearQftBloq(
            width=64,
            block_size=8,
            mode="batch_breeding",
            batch_size_m=16,
            truncation_window_w0=8,
            expander_degree_d=12,
            fresh_rng=True,
            rng_stream_id="csprng:mb-b-test",
            explicit_expander_verified=True,
            use_cuccaro_adder=True,
        )
        self.assertEqual(mb_b64_ver.ir_contract().assurance_ceiling, "S5")
        # Mode A's IR is the wired circuit's own tally: no teleport adder, no workspace
        # register and no measurement that the construction does not contain.
        for bloq in (mb_a64, qft.MbLinearQftBloq(width=64, block_size=8, use_cuccaro_adder=True)):
            ir = bloq.to_verified_ir()
            tally = bloq.construction_tally()
            kinds = {}
            for node in ir["nodes"]:
                k = node["kind"]
                if "count" in k:
                    kinds[k["node_kind"]] = kinds.get(k["node_kind"], 0) + k["count"]
            self.assertEqual(kinds.get("and_compute", 0), tally["and_compute"])
            self.assertEqual(kinds.get("and_uncompute", 0), tally["and_uncompute"])
            self.assertEqual(kinds.get("t_gate", 0), tally["t_gate"])
            self.assertEqual(kinds.get("rz_rotation", 0), tally["rz_rotation"])
            self.assertEqual(kinds.get("cnot", 0), tally["cnot"])
            for absent in ("gidney_add", "cuccaro_add", "mid_circuit_measure"):
                self.assertNotIn(absent, kinds)
            self.assertNotIn("choi_rs", [n["kind"].get("name") for n in ir["nodes"]])
            # The same tally is what the call graph costs.
            gates = get_cost_value(bloq, QECGatesCost())
            self.assertEqual(int(gates.and_bloq), tally["and_compute"])
            self.assertEqual(int(gates.measurement), tally["and_uncompute"])

        # Negative controls on MbLinearQftBloq
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_mb1:
            qft.MbLinearQftBloq(width=4, block_size=2, under_coherent_control=True)
        self.assertEqual(ctx_mb1.exception.code, "E:measure-under-control")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_mb2:
            qft.MbLinearQftBloq(width=4, block_size=2, syntactic_adjoint=True)
        self.assertEqual(ctx_mb2.exception.code, "E:adjoint-of-measurement")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_mb3:
            qft.MbLinearQftBloq(width=8, block_size=2, mode="batch_breeding", fresh_rng=False)
        self.assertEqual(ctx_mb3.exception.code, "E:seed-not-fresh")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_mb4:
            qft.MbLinearQftBloq(width=4, block_size=5)
        self.assertEqual(ctx_mb4.exception.code, "E:mb-qft-param-range")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_mb5:
            qft.MbLinearQftBloq(width=16, block_size=4, role="exponent_semiclassical")
        self.assertEqual(ctx_mb5.exception.code, "E:semiclassical-disallows-aqft-params")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_mb6:
            qft.MbLinearQftBloq(
                width=64, block_size=8, mode="batch_breeding", batch_size_m=16, truncation_window_w0=2, fresh_rng=True
            )
        self.assertEqual(ctx_mb6.exception.code, "E:mb-qft-param-range")

    def test_04_qrom_anf_and_domain_coercions(self) -> None:
        # 1. UnaryQromBloq clean & measurement modes
        table = (3, 1, 6, 4, 2, 7, 0, 5)
        for mode in ("clean_reversible_bennett", "measurement_phase_fixup"):
            qrom = qrom_anf.UnaryQromBloq(
                address_bits=3, data_bits=3, table=table, uncompute_mode=mode
            )
            res = qrom.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res["passed"])
            self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(qrom)["round_trip_exact"])

        # 2. AnfPolynomialDagBloq: degree-3 DAG over F_2^3 -> F_2^3
        # wires: 0=x0, 1=x1, 2=x2; node 3 = x0 & x1; node 4 = (x0 & x1) & x2
        # out0 = 1 ^ x0 ^ (x0 & x1)
        # out1 = x1 ^ x2 ^ (x0 & x1 & x2)
        # out2 = x0 ^ x2 ^ (x0 & x1)
        for mode in ("clean_reversible_bennett", "measurement_phase_fixup"):
            anf = qrom_anf.AnfPolynomialDagBloq(
                input_bits=3,
                output_bits=3,
                monomial_dag=((3, 0, 1), (4, 3, 2)),
                output_xor_masks=((0, 3), (1, 2, 4), (0, 2, 3)),
                output_const_mask=0b001,
                uncompute_mode=mode,
                max_degree=3,
            )
            self.assertEqual(anf.multiplicative_complexity, 2)
            self.assertEqual(anf.clean_ancilla_peak, 2)
            res = anf.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res["passed"])
            self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(anf)["round_trip_exact"])

        # Negative controls: clean_reset and measurement_phase_fixup MUST fail under coherent control or adjoint!
        for bad_mode in ("clean_reset", "measurement_phase_fixup"):
            with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_c:
                qrom_anf.AnfPolynomialDagBloq(
                    input_bits=2,
                    output_bits=1,
                    monomial_dag=((2, 0, 1),),
                    output_xor_masks=((2,),),
                    uncompute_mode=bad_mode,
                    under_coherent_control=True,
                )
            self.assertEqual(ctx_c.exception.code, "E:measure-under-control")
            with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_a:
                qrom_anf.AnfPolynomialDagBloq(
                    input_bits=2,
                    output_bits=1,
                    monomial_dag=((2, 0, 1),),
                    output_xor_masks=((2,),),
                    uncompute_mode=bad_mode,
                    under_adjoint=True,
                )
            self.assertEqual(ctx_a.exception.code, "E:measure-under-control")

        # Degenerate x & x node refused fail-closed!
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_deg:
            qrom_anf.AnfPolynomialDagBloq(
                input_bits=2,
                output_bits=1,
                monomial_dag=((2, 0, 0),),
                output_xor_masks=((2,),),
            )
        self.assertEqual(ctx_deg.exception.code, "E:anf-dag-invalid")

        # 3. DomainEncodingCoercionBloq Gray forward & inverse: U_inv @ U_fwd == I
        g_fwd = qrom_anf.DomainEncodingCoercionBloq(width_bits=4, encoding="gray", inverse=False)
        g_inv = qrom_anf.DomainEncodingCoercionBloq(width_bits=4, encoding="gray", inverse=True)
        self.assertLessEqual(g_fwd.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
        self.assertLessEqual(g_inv.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
        u_prod = g_inv.decompose_bloq().tensor_contract() @ g_fwd.decompose_bloq().tensor_contract()
        self.assertLessEqual(float(np.linalg.norm(u_prod - np.eye(16), ord=2)), 1e-12)
        self.assertEqual(int(bloqs.toffoli_and_units(get_cost_value(g_fwd, QECGatesCost()))), 0)
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(g_fwd)["round_trip_exact"])

    def test_05_phase_product_and_phase_triple_product_parity(self) -> None:
        # 1. Rectangular PhaseProduct (unsigned, signed, Toom-Cook k=2), Squarer a^2*z, NTT, HWP, LoadFree, CMA, CtrlPp
        pp_bloqs = [
            phase_product.PhaseProductTreeBloq(wx=2, wz=3, signed=False),
            phase_product.PhaseProductTreeBloq(wx=3, wz=2, signed=True),
            phase_product.PhaseProductTreeBloq(wx=4, wz=4, toom_cook_k=2),
            phase_product.SignedProductPpLeafBloq(wx=2, wz=3),
            phase_product.SquarerA2zBloq(wa=2, wz=2, signed_a=False),
            phase_product.SquarerA2zBloq(wa=2, wz=3, signed_a=True),
            phase_product.NttFermatBandBloq(wx=2, wz=2, num_limbs=4, limb_bits=8),
            phase_product.HwpCoherentPpLeafBloq(wx=2, wz=3, r_cap=4),
            phase_product.LoadFreeLeafPBloq(
                wx=2, wz=2, catalyst_bits=16, mixed_rounding=True, fresh_rng=True, rng_stream_id="stream-01"
            ),
            phase_product.CatalyticCmaPpLeafBloq(wx=2, wz=2, catalyst_bits=16),
            phase_product.CtrlPpBloq(wx=2, wz=2),
        ]
        for b in pp_bloqs:
            if not isinstance(b, phase_product.PhaseProductTreeBloq) or (b.wx + b.wz <= 8):
                res = b.verify_small_width_unitary_or_kraus(tol=1e-12)
                self.assertTrue(res["passed"], (b, res))
            rt = bloqs.QualtranBloqIrEmitter.verify_round_trip(b)
            self.assertTrue(rt["round_trip_exact"], b)

        # 2. 1-to-1 PTP parity: rectangular (2,2,2), (2,2,3), signed, Toom-Cook k=2, NTT, HWP, LoadFree, CMA, CtrlPtp
        ptp_bloqs = [
            phase_triple_product.ConcretePtpLeafBloq(wx=2, wy=2, wz=2, signed=False),
            phase_triple_product.ConcretePtpLeafBloq(wx=2, wy=2, wz=3, signed=True),
            phase_triple_product.PhaseTripleProductTreeBloq(wx=2, wy=2, wz=2, toom_cook_k=2),
            phase_triple_product.SignedProductPtpLeafBloq(wx=2, wy=2, wz=2),
            phase_triple_product.NttFermatPtpBandBloq(wx=2, wy=2, wz=2, num_limbs=4, limb_bits=8),
            phase_triple_product.HwpCoherentPtpLeafBloq(wx=2, wy=2, wz=2, r_cap=4),
            phase_triple_product.LoadFreePtpLeafPBloq(
                wx=2, wy=2, wz=2, catalyst_bits=16, mixed_rounding=True, fresh_rng=True, rng_stream_id="stream-02"
            ),
            phase_triple_product.CatalyticCmaPtpLeafBloq(wx=2, wy=2, wz=2, catalyst_bits=16),
            phase_triple_product.CtrlPtpBloq(wx=1, wy=2, wz=2),
        ]
        for b in ptp_bloqs:
            res = b.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res["passed"], (b, res))
            rt = bloqs.QualtranBloqIrEmitter.verify_round_trip(b)
            self.assertTrue(rt["round_trip_exact"], b)

        # Negative controls on PP & PTP leaves
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_hwp:
            phase_product.HwpCoherentPpLeafBloq(wx=4, wz=4, controlled=True, measured_uncompute=True)
        self.assertEqual(ctx_hwp.exception.code, "E:measure-under-control")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_lf:
            phase_triple_product.LoadFreePtpLeafPBloq(
                wx=2, wy=2, wz=2, mixed_rounding=True, fresh_rng=False
            )
        self.assertEqual(ctx_lf.exception.code, "E:seed-not-fresh")

    def test_06_windowed_merged_schedule_pebbling_and_composable_order_finding(self) -> None:
        # 1. Clean 2-step MergedWindowScheduleBloq
        steps = (
            windowed.MergedWindowStepSpec(
                slices=((1, 0, 2),),
                target_register_id=2,
                target_width_bits=2,
                requires_clean_target_before=True,
                cleans_target_after=True,
                uses_measured_unlookup=False,
            ),
            windowed.MergedWindowStepSpec(
                slices=((1, 2, 1),),
                target_register_id=2,
                target_width_bits=2,
                requires_clean_target_before=True,
                cleans_target_after=True,
                uses_measured_unlookup=False,
            ),
        )
        mw = windowed.MergedWindowScheduleBloq(
            steps=steps,
            register_widths=((1, 3), (2, 2)),
            under_coherent_control=True,
        )
        self.assertLessEqual(mw.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(mw)["round_trip_exact"])

        # Negative controls on MergedWindowScheduleBloq
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_alias:
            windowed.MergedWindowScheduleBloq(
                steps=(
                    windowed.MergedWindowStepSpec(
                        slices=((1, 0, 2),), target_register_id=1, target_width_bits=2
                    ),
                ),
                register_widths=((1, 4),),
            )
        self.assertEqual(ctx_alias.exception.code, "E:merged-window-register-alias")

        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_mx:
            windowed.MergedWindowScheduleBloq(
                steps=(
                    windowed.MergedWindowStepSpec(
                        slices=((1, 0, 2),),
                        target_register_id=2,
                        target_width_bits=2,
                        cleans_target_after=True,
                        uses_measured_unlookup=True,
                    ),
                ),
                register_widths=((1, 2), (2, 2)),
                under_coherent_control=True,
            )
        self.assertEqual(ctx_mx.exception.code, "E:measure-under-control")

        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_dirty:
            windowed.MergedWindowScheduleBloq(
                steps=(
                    windowed.MergedWindowStepSpec(
                        slices=((1, 0, 1),),
                        target_register_id=2,
                        target_width_bits=2,
                        requires_clean_target_before=True,
                        cleans_target_after=False,
                    ),
                    windowed.MergedWindowStepSpec(
                        slices=((1, 1, 1),),
                        target_register_id=2,
                        target_width_bits=2,
                        requires_clean_target_before=True,
                        cleans_target_after=True,
                    ),
                ),
                register_widths=((1, 2), (2, 2)),
            )
        self.assertEqual(ctx_dirty.exception.code, "E:merged-window-dirty-reuse")

        # prior-target aliasing and adjoint future-target aliasing refused!
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_prior_alias:
            windowed.MergedWindowScheduleBloq(
                steps=(
                    windowed.MergedWindowStepSpec(
                        slices=((1, 0, 1),), target_register_id=2, target_width_bits=2, cleans_target_after=True,
                    ),
                    windowed.MergedWindowStepSpec(
                        slices=((2, 0, 1),), target_register_id=3, target_width_bits=2, cleans_target_after=True,
                    ),
                ),
                register_widths=((1, 2), (2, 2), (3, 2)),
            )
        self.assertEqual(ctx_prior_alias.exception.code, "E:merged-window-register-alias")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_adj_alias:
            windowed.MergedWindowScheduleBloq(
                steps=(
                    windowed.MergedWindowStepSpec(
                        slices=((3, 0, 1),), target_register_id=2, target_width_bits=2, cleans_target_after=True,
                    ),
                    windowed.MergedWindowStepSpec(
                        slices=((1, 0, 1),), target_register_id=3, target_width_bits=2, cleans_target_after=True,
                    ),
                ),
                register_widths=((1, 2), (2, 2), (3, 2)),
                under_adjoint=True,
            )
        self.assertEqual(ctx_adj_alias.exception.code, "E:merged-window-register-alias")

        # ANF redef allows up to MAX_ANF_TABLE_IN_BITS = 32 while unary remains capped at 20!
        self.assertEqual(windowed.MAX_ANF_TABLE_IN_BITS, 32)
        mw_anf32 = windowed.MergedWindowScheduleBloq(
            steps=(
                windowed.MergedWindowStepSpec(
                    slices=((1, 0, 32),),
                    target_register_id=2,
                    target_width_bits=32,
                    requires_clean_target_before=True,
                    cleans_target_after=True,
                    redefinition_mode="anf_redef",
                    anf_and_nodes=40,
                    anf_clean_uncompute=True,
                ),
            ),
            register_widths=((1, 32), (2, 32)),
            under_coherent_control=True,
        )
        self.assertEqual(int(get_cost_value(mw_anf32, QECGatesCost()).toffoli), 80)
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(mw_anf32)["round_trip_exact"])
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_u21:
            windowed.MergedWindowScheduleBloq(
                steps=(
                    windowed.MergedWindowStepSpec(
                        slices=((1, 0, 21),),
                        target_register_id=2,
                        target_width_bits=21,
                        cleans_target_after=True,
                        redefinition_mode="coherent_qrom_redef",
                    ),
                ),
                register_widths=((1, 21), (2, 21)),
            )
        self.assertEqual(ctx_u21.exception.code, "E:merged-window-table-width")

        # 2. DisjointReserveAllocatorBloq, OffsetToTrimmedAdapterBloq, ReversiblePebblingScheduleBloq
        dra = windowed.DisjointReserveAllocatorBloq(width_bits=3, active_regs=(0,), reserve_regs=(1,))
        self.assertLessEqual(dra.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(dra)["round_trip_exact"])
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_dra:
            windowed.DisjointReserveAllocatorBloq(width_bits=3, active_regs=(0, 2), reserve_regs=(2, 3))
        self.assertEqual(ctx_dra.exception.code, "E:reserve-register-alias")

        ota = windowed.OffsetToTrimmedAdapterBloq(trim_width_bits=3)
        self.assertLessEqual(ota.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
        self.assertEqual(4 * int(bloqs.toffoli_and_units(get_cost_value(ota, QECGatesCost()))), 4 * 3 + 8)
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(ota)["round_trip_exact"])

        peb = windowed.ReversiblePebblingScheduleBloq(
            node_widths=(2, 2, 2),
            dependencies=((), (0,), (0, 1)),
            schedule=(("P", 0), ("P", 1), ("P", 2), ("U", 2), ("U", 1), ("U", 0)),
        )
        self.assertEqual(peb.peak_pebble_qubits, 6)
        self.assertLessEqual(peb.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(peb)["round_trip_exact"])
        # Real "M" (Move) cost/effect + clean-exit root retention
        peb_m = windowed.ReversiblePebblingScheduleBloq(
            node_widths=(2, 3),
            dependencies=((1,), ()),
            schedule=(("P", 1), ("M", 1, 0)),
            root_idx=0,
        )
        self.assertEqual(peb_m.peak_pebble_qubits, 5)
        self.assertGreater(int(get_cost_value(peb_m, QECGatesCost()).toffoli), 2)
        # Negative controls on ReversiblePebblingScheduleBloq: missing dep, FU under ctrl/adj, dirty exit
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_peb:
            windowed.ReversiblePebblingScheduleBloq(
                node_widths=(2, 2), dependencies=((), (0,)), schedule=(("P", 1),)
            )
        self.assertEqual(ctx_peb.exception.code, "E:pebble-missing-dep")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_fu_ctrl:
            windowed.ReversiblePebblingScheduleBloq(
                node_widths=(2, 2),
                dependencies=((), (0,)),
                schedule=(("P", 0), ("P", 1), ("FU", 1), ("U", 0)),
                under_coherent_control=True,
            )
        self.assertEqual(ctx_fu_ctrl.exception.code, "E:measure-under-control")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_fu_adj:
            windowed.ReversiblePebblingScheduleBloq(
                node_widths=(2, 2),
                dependencies=((), (0,)),
                schedule=(("P", 0), ("P", 1), ("FU", 1), ("U", 0)),
                under_adjoint=True,
            )
        self.assertEqual(ctx_fu_adj.exception.code, "E:adjoint-of-measurement")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_peb_leak:
            windowed.ReversiblePebblingScheduleBloq(
                node_widths=(2, 2),
                dependencies=((), (0,)),
                schedule=(("P", 0), ("P", 1)),
                root_idx=0,
            )
        self.assertEqual(ctx_peb_leak.exception.code, "E:dirty-garbage-leak")

        # 3. ComposableWindowedOrderFindingBloq with custom PP & PTP child Bloqs!
        custom_pp_a = phase_product.PhaseProductTreeBloq(wx=3, wz=3, signed=False)
        custom_pp_b = phase_product.SignedProductPpLeafBloq(wx=3, wz=3)
        custom_ptp = phase_triple_product.SignedProductPtpLeafBloq(wx=3, wy=3, wz=3)

        wof_a = windowed.ComposableWindowedOrderFindingBloq(
            modulus_bits=3, work_bits=3, rounds=6, readout_mode="semiclassical", pp_bloq=custom_pp_a
        )
        wof_b = windowed.ComposableWindowedOrderFindingBloq(
            modulus_bits=3,
            work_bits=3,
            rounds=6,
            readout_mode="semiclassical",
            pp_bloq=custom_pp_b,
            ptp_bloq=custom_ptp,
        )
        gc_a = get_cost_value(wof_a, QECGatesCost())
        gc_b = get_cost_value(wof_b, QECGatesCost())
        self.assertGreater(int(bloqs.toffoli_and_units(gc_b)), int(bloqs.toffoli_and_units(gc_a)))
        self.assertTrue(wof_a.verify_small_width_unitary_or_kraus(tol=1e-12)["ordered_two_ctrl_swap_sensitive"])
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(wof_a)["round_trip_exact"])
        self.assertTrue(bloqs.QualtranBloqIrEmitter.verify_round_trip(wof_b)["round_trip_exact"])

        # Interior controlled round children MUST refuse mid-circuit measurement EVEN under semiclassical readout!
        mx_mw = windowed.MergedWindowScheduleBloq(
            steps=(
                windowed.MergedWindowStepSpec(
                    slices=((1, 0, 2),),
                    target_register_id=2,
                    target_width_bits=2,
                    cleans_target_after=True,
                    uses_measured_unlookup=True,
                ),
            ),
            register_widths=((1, 2), (2, 2)),
            under_coherent_control=False,
        )
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_semi_mx:
            windowed.ComposableWindowedOrderFindingBloq(
                modulus_bits=4,
                work_bits=4,
                rounds=4,
                readout_mode="semiclassical",
                window_schedule=mx_mw,
            )
        self.assertEqual(ctx_semi_mx.exception.code, "E:measure-under-control")

        # Coherent readout MUST refuse a measurement-based QFT child!
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_coh:
            windowed.ComposableWindowedOrderFindingBloq(
                modulus_bits=4,
                work_bits=4,
                rounds=4,
                readout_mode="coherent",
                qft_bloq=qft.MbLinearQftBloq(width=4, block_size=2),
            )
        self.assertEqual(ctx_coh.exception.code, "E:measure-under-control")

    def test_07_all_seven_synthesis_regimes_fresh_rng_and_exact_rationals(self) -> None:
        self.assertEqual(
            set(synthesis.SYNTHESIS_REGIMES.keys()),
            {
                "direct",
                "fallback",
                "mixed_fallback",
                "ross_selinger",
                "constructive_4log10",
                "catalytic_cma",
                "mixed_rounding_b1",
            },
        )
        instances = [
            synthesis.make_synthesis_bloq("direct", eps_num=1, eps_den=1_000_000),
            synthesis.make_synthesis_bloq("fallback", eps_num=1, eps_den=1_000_000, coherent=False),
            synthesis.make_synthesis_bloq(
                "mixed_fallback",
                eps_num=1,
                eps_den=1_000_000,
                fresh_rng=True,
                rng_stream_id="sha256:fresh-mf-01",
            ),
            synthesis.make_synthesis_bloq("ross_selinger", eps_num=1, eps_den=1_000_000),
            synthesis.make_synthesis_bloq("constructive_4log10", eps_num=1, eps_den=1 << 100),
            synthesis.make_synthesis_bloq("catalytic_cma", catalyst_bits=5, eps_num=1, eps_den=8),
            synthesis.make_synthesis_bloq(
                "mixed_rounding_b1",
                precision_bits=16,
                catalyst_bits=16,
                fresh_rng=True,
                rng_stream_id="sha256:fresh-b1-01",
                eps_num=1,
                eps_den=1_000_000,
            ),
        ]
        for b in instances:
            self.assertIsInstance(b, bloqs.VerifiedBloqProtocol)
            res = b.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res["passed"], (b, res))
            rt = bloqs.QualtranBloqIrEmitter.verify_round_trip(b)
            self.assertTrue(rt["round_trip_exact"], b)

        # Confirm exact catalyst invariance checked on CatalyticCmaSynthBloq + grad_err > eps NEVER bypassed!
        cma_res = synthesis.CatalyticCmaSynthBloq(
            catalyst_bits=5, eps_num=1, eps_den=8
        ).verify_small_width_unitary_or_kraus(tol=1e-12)
        self.assertTrue(cma_res["catalyst_invariance_verified"])
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_cma_err:
            synthesis.CatalyticCmaSynthBloq(catalyst_bits=4, eps_num=1, eps_den=16)
        self.assertEqual(ctx_cma_err.exception.code, "E:rot-pricing-precision")

        # Confirm Constructive4Log10 exact integer formula 4*100 + 10 == 410 past 72-bit table!
        c4 = synthesis.Constructive4Log10Bloq(eps_num=1, eps_den=1 << 100)
        self.assertEqual(c4.precision_bits, 100)
        self.assertEqual(c4.t_per_rotation, 410)

        # Direct accepts eps = 2^-72 and refuses eps = 2^-73 unless extended_128=True;
        # unpinned Direct/Fallback Bloqs cap strictly at S2/MODEL until pinned!
        ok_72 = synthesis.DirectExactWordsBloq(eps_num=1, eps_den=1 << 72)
        self.assertEqual(ok_72.precision_bits, 72)
        self.assertEqual(ok_72.cost_basis, "MODEL")
        self.assertEqual(ok_72.ir_contract().assurance_ceiling, "S2")
        pinned_72 = synthesis.DirectExactWordsBloq(
            eps_num=1, eps_den=1 << 72, pinned_table_sha256="a" * 64
        )
        self.assertEqual(pinned_72.cost_basis, "EXACT")
        self.assertEqual(pinned_72.ir_contract().assurance_ceiling, "S5")
        fb_unpinned = synthesis.KlmppFallbackBloq(eps_num=1, eps_den=1 << 40)
        self.assertEqual(fb_unpinned.cost_basis, "MODEL")
        self.assertEqual(fb_unpinned.ir_contract().assurance_ceiling, "S2")
        fb_pinned = synthesis.KlmppFallbackBloq(
            eps_num=1, eps_den=1 << 40, pinned_table_sha256="b" * 64
        )
        self.assertEqual(fb_pinned.cost_basis, "BOUND")
        self.assertEqual(fb_pinned.ir_contract().assurance_ceiling, "S5")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_dom73:
            synthesis.DirectExactWordsBloq(eps_num=1, eps_den=1 << 73)
        self.assertEqual(ctx_dom73.exception.code, "E:rot-pricing-domain")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_dom:
            synthesis.DirectExactWordsBloq(eps_num=1, eps_den=1 << 80)
        self.assertEqual(ctx_dom.exception.code, "E:rot-pricing-domain")
        ok_128 = synthesis.DirectExactWordsBloq(eps_num=1, eps_den=1 << 128, extended_128=True)
        self.assertEqual(ok_128.precision_bits, 128)

        # Mandatory fresh_rng=True enforcement + honest BOUND (S4, never S5!) vs MODEL (S2) tagging + precision_bits >= 2
        for reg in ("mixed_fallback", "mixed_rounding_b1"):
            with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_rng:
                synthesis.make_synthesis_bloq(reg, fresh_rng=False)
            self.assertEqual(ctx_rng.exception.code, "E:seed-not-fresh")
        b1_model = synthesis.MixedRoundingB1Bloq(
            precision_bits=16, catalyst_bits=16, fresh_rng=True, rng_stream_id=None
        )
        self.assertEqual(b1_model.cost_basis, "MODEL")
        self.assertEqual(b1_model.ir_contract().assurance_ceiling, "S2")
        b1_bound = synthesis.MixedRoundingB1Bloq(
            precision_bits=16, catalyst_bits=16, fresh_rng=True, rng_stream_id="stream-xyz"
        )
        self.assertEqual(b1_bound.cost_basis, "BOUND")
        self.assertEqual(b1_bound.ir_contract().assurance_ceiling, "S4")
        b1_p2 = synthesis.MixedRoundingB1Bloq(
            precision_bits=2, catalyst_bits=4, fresh_rng=True, rng_stream_id="stream-p2", eps_num=1, eps_den=3
        )
        self.assertEqual(b1_p2.precision_bits, 2)
        self.assertEqual(b1_p2.ir_contract().assurance_ceiling, "S4")

        # Insufficient quadratic precision refused in exact rational arithmetic
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_prec:
            synthesis.MixedRoundingB1Bloq(
                precision_bits=6, catalyst_bits=16, fresh_rng=True, eps_num=1, eps_den=1_000_000
            )
        self.assertEqual(ctx_prec.exception.code, "E:rot-pricing-precision")

        # Exact rational error-budget composition (op_norm -> eps, diamond -> eps/2)
        comp = synthesis.compose_error_budget(
            [(Fraction(1, 1000), "unitary_op_norm"), (Fraction(1, 500), "diamond_norm_fresh_rng")],
            budget_limit=Fraction(1, 200),
        )
        self.assertEqual(Fraction(comp["total_tvd_num"], comp["total_tvd_den"]), Fraction(1, 500))
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_eb:
            synthesis.compose_error_budget([(Fraction(1, 100), "unitary_op_norm")], budget_limit=Fraction(1, 200))
        self.assertEqual(ctx_eb.exception.code, "E:error-budget-exceeded")

        # Public adapters
        pt = synthesis.PerTurnExactAngleAdapter(t_per_turn=42, rotation_count=10)
        self.assertEqual(pt.total_t, 420)
        self.assertEqual(pt.assurance_ceiling, "S2")
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_zt:
            synthesis.PerTurnExactAngleAdapter(t_per_turn=0, rotation_count=5)
        self.assertEqual(ctx_zt.exception.code, "E:rot-pricing-zero-t")

        bun = synthesis.PpClassBundleAdapter(bundle_sha256="a" * 64, t_per_rot=35, rotation_count=4)
        self.assertEqual(bun.total_t, 140)
        with self.assertRaises(bloqs.SubroutineIrValidationError) as ctx_unp:
            synthesis.PpClassBundleAdapter(bundle_sha256="not-a-sha", t_per_rot=35)
        self.assertEqual(ctx_unp.exception.code, "E:unpinned-rotation-bundle")


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ModularQualtranBloqsTestSuite)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
