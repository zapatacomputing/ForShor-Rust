#!/usr/bin/env python3
"""End-to-End Qualtran `CompiledCircuitIrBloq` & `submit_design_spec.py` Test Suite
for `zapatacomputing/ForShor-Rust` (`pp`, `ptp`, `full`, `compose`)."""
from __future__ import annotations

import argparse
import copy
import json
import os
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
WS = TOOLS.parent
for p in (str(TOOLS), str(WS)):
    if p not in sys.path:
        sys.path.insert(0, p)

import submit_design_spec as sds  # noqa: E402
from qualtran_fit import ir_compiler as ic  # noqa: E402

def _default_binary() -> Path | None:
    for var in ("FORSHOR_BIN", "FORSHOR_TEST_BINARY"):
        val = os.environ.get(var, "").strip()
        if val and Path(val).is_file():
            return Path(val).resolve()
    cand = WS / "target/release/forshor"
    return cand.resolve() if cand.is_file() else None


BINARY_OVERRIDE: Path | None = _default_binary()


def _load_board_jobs() -> dict[str, dict]:
    cat = json.loads((WS / "data/catalog.json").read_text(encoding="utf-8"))
    jobs: dict[str, dict] = {}
    for row in cat:
        prices = row.get("prices") or {}
        for b in ("pp", "ptp", "full"):
            if b in prices and b not in jobs:
                req = dict(row["request"])
                if (row.get("methods") or {}).get("adder") == "sliced":
                    req["sliced_add"] = True
                job = {"board": b, "request": req, "submitted": dict(row.get("submitted") or {})}
                if b == "full":
                    if row.get("parent"):
                        job["phaseProductEntry"] = row["parent"]
                    else:
                        job["experiment"] = True
                else:
                    job["submitted"] = {
                        k: v for k, v in job["submitted"].items()
                        if k in ("submitted_phase_leaf", "submitted_primitive")
                    }
                jobs[b] = job
    jobs["compose"] = {
        "board": "compose",
        "contract_version": 1,
        "modules": {"base": "leaf"},
        "use": {"default": "base"},
        "readout": "semiclassical",
        "power_order": "descending",
        "sizes": [{"n": 128, "work": 427, "rounds": 255}],
    }
    return jobs


class ForShorRustQualtranIrTests(unittest.TestCase):
    def test_all_four_boards_certify_with_zero_delta_in_qualtran(self) -> None:
        jobs = _load_board_jobs()
        archive = sds.default_lean_archive()
        for board in ("pp", "ptp", "full", "compose"):
            rec = sds.submit_spec(
                jobs[board],
                binary=BINARY_OVERRIDE,
                sandbox=True,
                lean_archive=archive,
            )
            self.assertEqual(rec["status"], "CERTIFIED", (board, rec))
            self.assertTrue(rec["rust_eq_qualtran_exact"])
            self.assertEqual(rec["s5_kernels_verified"], 6)
            if archive is not None and archive.is_dir():
                self.assertTrue(rec["lean_sfcheck_verified"])
                self.assertEqual(len(rec["sfcheck_audits"]), 3)
            qs = rec["qualtran_summary"]
            self.assertEqual(qs["delta_q"], 0)
            self.assertEqual(qs["delta_toffoli_and"], 0)
            self.assertEqual(qs["delta_rot"], 0)
            self.assertEqual(qs["delta_t"], 0)
            self.assertTrue(qs["circuit_ir_sha256_verified"])
            if board in ("ptp", "full", "compose"):
                self.assertTrue(qs["ordered_two_ctrl_swap_sensitive"])

    def test_negative_controls_tampered_ir_and_swapped_controls_refuse(self) -> None:
        jobs = _load_board_jobs()
        reply = sds.run_stage1_rust_gate(
            BINARY_OVERRIDE, jobs["ptp"], sandbox=False, lean_archive=sds.default_lean_archive()
        )
        cir = reply["circuit_ir"]
        # Tamper total_t_per_shot -> E:ir-cost-mismatch
        bad_t = copy.deepcopy(cir)
        bad_t["total_t_per_shot"] += 4
        with self.assertRaises(ic.CircuitIrValidationError) as ctx:
            ic.compile_and_verify_circuit_ir(bad_t)
        self.assertEqual(ctx.exception.code, "E:ir-cost-mismatch")

        # Tamper ordered_ctrl_sense 1 -> 2 (swapped controls) -> E:ir-ordered-ctrl-swapped
        bad_swap = copy.deepcopy(cir)
        bad_swap["ops"][0]["ordered_ctrl_sense"] = 2
        bad_swap["circuit_ir_sha256"] = ic.compute_circuit_ir_sha256(
            bad_swap["ops"], bad_swap["persistent_qubits"], bad_swap["t_per_rot"]
        )
        with self.assertRaises(ic.CircuitIrValidationError) as ctx2:
            ic.compile_and_verify_circuit_ir(bad_swap)
        self.assertEqual(ctx2.exception.code, "E:ir-ordered-ctrl-swapped")

        # Tamper circuit_ir_sha256 -> E:ir-sha256-mismatch
        bad_sha = copy.deepcopy(cir)
        bad_sha["circuit_ir_sha256"] = "0" * 64
        with self.assertRaises(ic.CircuitIrValidationError) as ctx3:
            ic.compile_and_verify_circuit_ir(bad_sha)
        self.assertEqual(ctx3.exception.code, "E:ir-sha256-mismatch")

    def test_lean_archive_and_ir_negative_controls(self) -> None:
        # Explicit nonexistent --lean-archive MUST raise E:lean-archive-missing.
        with self.assertRaises(sds.SubmissionPipelineError) as ctx_arch:
            sds.verify_lean_sfcheck_pins(WS, lean_archive=Path("/nonexistent_forshor_lean_archive_xyz"))
        self.assertEqual(ctx_arch.exception.code, "E:lean-archive-missing")

        # Omitted lean_archive (0 logs audited) MUST report lean_sfcheck_verified=False.
        s2_no_arch = sds.verify_lean_sfcheck_pins(WS, lean_archive=None)
        self.assertEqual(s2_no_arch["s5_kernels_verified"], 6)
        self.assertEqual(s2_no_arch["sfcheck_audits"], {})
        self.assertFalse(s2_no_arch["lean_sfcheck_verified"])

        # Mutating toffoli_to_t (4 -> 7) without recomputing sha256 MUST fail E:ir-sha256-mismatch.
        jobs = _load_board_jobs()
        reply = sds.run_stage1_rust_gate(
            BINARY_OVERRIDE, jobs["pp"], sandbox=False, lean_archive=sds.default_lean_archive()
        )
        bad_mult = copy.deepcopy(reply["circuit_ir"])
        bad_mult["toffoli_to_t"] = 7
        bad_mult["total_t_per_shot"] = 7 * bad_mult["total_toffoli_and"] + bad_mult["total_rotations"] * bad_mult["t_per_rot"]
        with self.assertRaises(ic.CircuitIrValidationError) as ctx_mult:
            ic.compile_and_verify_circuit_ir(bad_mult)
        self.assertEqual(ctx_mult.exception.code, "E:ir-sha256-mismatch")

        # gidney_add with ctrl1_reg != None MUST fail E:ir-measure-under-control.
        gidney_2ctrl = ic.build_circuit_ir(
            "test_gidney_2ctrl",
            32,
            0,
            [
                ic.make_quantum_op_ir(
                    "gidney_add", "g_2c", 8, "target",
                    ctrl0_reg="c0", ctrl1_reg="c1", toffoli_and_each=7,
                )
            ],
        )
        with self.assertRaises(ic.CircuitIrValidationError) as ctx_g2:
            ic.compile_and_verify_circuit_ir(gidney_2ctrl)
        self.assertEqual(ctx_g2.exception.code, "E:ir-measure-under-control")

        # gidney_add with toffoli_and_each < width_bits - 1 MUST fail E:ir-cost-underflow.
        gidney_cheap = ic.build_circuit_ir(
            "test_gidney_cheap",
            32,
            0,
            [
                ic.make_quantum_op_ir(
                    "gidney_add", "g_cheap", 16, "target",
                    ctrl0_reg="c0", toffoli_and_each=1,
                )
            ],
        )
        with self.assertRaises(ic.CircuitIrValidationError) as ctx_gc:
            ic.compile_and_verify_circuit_ir(gidney_cheap)
        self.assertEqual(ctx_gc.exception.code, "E:ir-cost-underflow")

        # cuccaro_add with toffoli_and_each < 2*(width_bits - 1) MUST fail E:ir-cost-underflow.
        cuccaro_cheap = ic.build_circuit_ir(
            "test_cuccaro_cheap",
            32,
            0,
            [
                ic.make_quantum_op_ir(
                    "cuccaro_add", "c_cheap", 16, "target",
                    ctrl0_reg="c0", toffoli_and_each=15,
                )
            ],
        )
        with self.assertRaises(ic.CircuitIrValidationError) as ctx_cc:
            ic.compile_and_verify_circuit_ir(cuccaro_cheap)
        self.assertEqual(ctx_cc.exception.code, "E:ir-cost-underflow")


def main() -> int:
    global BINARY_OVERRIDE
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--binary",
        type=Path,
        default=None,
        help="Path to forshor binary (or set FORSHOR_TEST_BINARY)",
    )
    args, _ = ap.parse_known_args()
    bin_path = args.binary
    if bin_path is None:
        env_bin = os.environ.get("FORSHOR_TEST_BINARY", "").strip()
        if env_bin:
            bin_path = Path(env_bin)
    if bin_path is None:
        ap.error("--binary or FORSHOR_TEST_BINARY is required")
    BINARY_OVERRIDE = bin_path.resolve()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ForShorRustQualtranIrTests)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
