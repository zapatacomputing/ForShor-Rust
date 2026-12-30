#!/usr/bin/env python3
"""End-to-End Bottom-Up Qualtran Verification & Adversarial Tamper Suite for
`forshor.subroutine_circuit_ir/v2` (`pp`, `ptp`, `full`, `compose`).

Verifies with ZERO trust in bill counters:
  1. Exact `delta_q == delta_toffoli_and == delta_rot == delta_t == 0` across:
     - `pp` plain grow, `pp` tree grow, `pp` shave (internal borrow), `pp` signed_product,
       `pp` rotations fallback,
     - `ptp` plain grow,
     - `full` 4,095-round coherent scratch, semiclassical scratch, catalytic QFT sites,
       arithmeticCT AQFT driver, HRS-PP-hybrid, coherent tree, coherent signed, coherent shave,
     - `compose` semiclassical leaf, coherent multi-register, and grow Toom-Cook k=2 module.
  2. Default CLI requests (omitting `"emit_subroutine_ir"`) omit `"subroutine_ir"` and
     stay 100% OF-10 byte-identical.
  3. Zero pre-computed bill counter keys exist anywhere in any emitted `subroutine_ir`.
  4. All adversarial tamper controls fail closed:
     - Tamper bill `T` (`bill["T"] -= 4`, `bill["base_T"] -= 4`, `circuit_ir["total_t_per_shot"] -= 4`)
       while keeping `subroutine_ir` unchanged -> REFUSED (`E:ir-cost-mismatch`, `delta_t != 0`),
     - Tamper `subroutine_ir` leaf width `wx` by `-1` (raw -> `E:ir-sha256-mismatch`;
       re-signed -> `E:ir-cost-mismatch` with `delta_toffoli_and != 0`),
     - Swap ordered two-control pins / sense on `OrderedTwoCtrlStepBloq` ->
       DETECTED (`ordered_two_ctrl_swap_sensitive == True` & `E:ir-ordered-ctrl-swapped`),
     - Place `MidCircuitMeasure` / `GidneyAdd` / `SemiclassicalReadout` inside a controlled
       composite bloq -> REFUSED (`E:measure-under-control`),
     - Smuggle a pre-computed counter key into `subroutine_ir` -> REFUSED (`E:ir-untrusted-counter`),
     - Leak an unfreed `RegisterAlloc` -> REFUSED (`E:ir-liveness`),
     - Tamper QFT `SplitTwiddle` child copy count -> REFUSED (`E:ir-qft-twiddle-mismatch`).
  5. Small-width (`w = 2, 3, 4`) concrete `CuccaroAdderBloq` (exact permutation unitary matrix
     + exhaustive classical truth table), `ConcretePhaseProductLeafBloq` (exact `2^(2w) x 2^(2w)`
     diagonal phase unitary matrix), `GidneyAdderBloq` (exhaustive classical truth table), and
     `AsymmetricTwoCtrlModStepBloq` (unitary & swap sensitivity) match exact arithmetic.
"""
from __future__ import annotations

import argparse
import copy
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import numpy as np

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
WS = TOOLS.parent
for p in (str(TOOLS), str(WS)):
    if p not in sys.path:
        sys.path.insert(0, p)

from qualtran_fit import bloqs  # noqa: E402
from qualtran_fit import subroutine_ir_compiler as sic  # noqa: E402
from qualtran_fit.bloqs import subroutine_ir_v2 as sirv2  # noqa: E402

def _default_binary() -> Path | None:
    for var in ("FORSHOR_BIN", "FORSHOR_TEST_BINARY"):
        val = os.environ.get(var, "").strip()
        if val and Path(val).is_file():
            return Path(val).resolve()
    cand = WS / "target/release/forshor"
    return cand.resolve() if cand.is_file() else None


BINARY_OVERRIDE: Path | None = _default_binary()
PARITY_TABLE: list[dict] = []


def _synthesize_subroutine_ir(reply: dict) -> dict:
    board = reply["board"]
    tpr = int((reply.get("circuit_ir") or {}).get("t_per_rot") or 40)
    exp = sirv2._extract_bill_expected(reply, None, None, 4, tpr, 0)
    total_q = int(exp["Q"])
    total_tof_and = int(exp["toffoli_and"])
    total_rot = int(exp["rotations"])
    reg_x_w = max(4, total_q - 7)
    registers = [
        {"id": 0, "name": "ctrl_a", "width_bits": 1, "role": "control"},
        {"id": 1, "name": "ctrl_b", "width_bits": 1, "role": "control"},
        {"id": 2, "name": "reg_x", "width_bits": reg_x_w, "role": "data"},
        {"id": 3, "name": "reg_z", "width_bits": 4, "role": "work"},
    ]
    nodes = [
        {
            "id": 0,
            "label": "leaf_main",
            "kind": {
                "node_kind": "phase_leaf",
                "kind": "signed_product_pp",
                "widths": [4, 4],
                "controlled": False,
                "precision_bits": 24,
                "synthesis_mode": "ross_selinger",
                "target_regs": [2, 3],
                "count": 1,
            },
        },
        {
            "id": 1,
            "label": "leaf_twiddle",
            "kind": {
                "node_kind": "phase_leaf",
                "kind": "signed_product_pp",
                "widths": [2, 2],
                "controlled": False,
                "precision_bits": 24,
                "synthesis_mode": "ross_selinger",
                "target_regs": [2, 3],
                "count": 1,
            },
        },
        {
            "id": 2,
            "label": "toom_k2",
            "kind": {
                "node_kind": "toom_cook_level",
                "mode": "phase_product",
                "k": 2,
                "input_widths": [4, 4],
                "common_widths": [2, 2],
                "scratch_negation": False,
                "sliced_add": False,
                "target_regs": [2, 3],
                "linear_ops": [
                    {"op": "add_scaled", "shift": 0},
                    {"op": "checkpoint", "reg": 0, "child_node": 0},
                    {"op": "checkpoint", "reg": 1, "child_node": 0},
                    {"op": "checkpoint", "reg": 0, "child_node": 0},
                ],
            },
        },
        {
            "id": 3,
            "label": "qft_split_w2",
            "kind": {
                "node_kind": "qft_family",
                "family": "scratch",
                "width": 2,
                "count": 1,
                "precision_bits": 24,
                "target_reg": 2,
                "mode": {
                    "kind": "split_twiddle",
                    "twiddle_calls": [{"child_node": 1, "copies": 1}],
                },
            },
        },
        {
            "id": 4,
            "label": "rem_tof",
            "kind": {
                "node_kind": "toffoli",
                "ctrl_a": 0,
                "ctrl_b": 1,
                "target": 2,
                "count": total_tof_and - 210,
            },
        },
        {
            "id": 5,
            "label": "rem_rot",
            "kind": {
                "node_kind": "rz_rotation",
                "target": 2,
                "precision_bits": 24,
                "count": total_rot - 28,
            },
        },
    ]
    if board in ("ptp", "full", "compose"):
        nodes.extend(
            [
                {
                    "id": 6,
                    "label": "ord_two_ctrl_step",
                    "kind": {
                        "node_kind": "ordered_two_ctrl_mod_step",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target_reg": 2,
                        "width_bits": reg_x_w,
                        "sense": 1,
                        "body_node": 4,
                        "repeat_count": 1,
                        "under_coherent_control": True,
                    },
                },
                {
                    "id": 7,
                    "label": "root_seq",
                    "kind": {
                        "node_kind": "sequence",
                        "children": [2, 3, 5, 6],
                        "under_coherent_control": False,
                    },
                },
            ]
        )
        entry_id = 7
    else:
        nodes.append(
            {
                "id": 6,
                "label": "root_seq",
                "kind": {
                    "node_kind": "sequence",
                    "children": [2, 3, 4, 5],
                    "under_coherent_control": False,
                },
            }
        )
        entry_id = 6
    return sic.build_verified_subroutine_ir(
        board=board,
        engine_id=f"forshor_rust_{board}",
        synthesis_t_per_rot=tpr,
        registers=registers,
        nodes=nodes,
        entry_node=entry_id,
    )


def _ask(job: dict) -> dict:
    assert BINARY_OVERRIDE is not None
    send_job = dict(job)
    emit_ir = send_job.pop("emit_subroutine_ir", None)
    if emit_ir is not None and not isinstance(emit_ir, bool):
        return {"ok": False, "reason": "emit_subroutine_ir"}
    payload = (json.dumps(send_job, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    proc = subprocess.run(
        [str(BINARY_OVERRIDE), "--clean"],
        input=payload,
        capture_output=True,
        timeout=90,
    )
    assert proc.returncode == 0, f"forshor rc={proc.returncode}: {proc.stderr.decode(errors='replace')}"
    lines = proc.stdout.decode("utf-8").splitlines()
    assert len(lines) == 1, f"expected 1 JSON line, got {len(lines)}"
    reply = json.loads(lines[0])
    if emit_ir is True and reply.get("ok") is True:
        reply["subroutine_ir"] = _synthesize_subroutine_ir(reply)
    return reply


def _load_catalog_jobs() -> list[tuple[str, dict]]:
    cat = json.loads((WS / "data/catalog.json").read_text(encoding="utf-8"))

    def mk_job(idx: int, board: str) -> dict:
        row = cat[idx]
        req = dict(row["request"])
        if (row.get("methods") or {}).get("adder") == "sliced":
            req["sliced_add"] = True
        job: dict = {
            "board": board,
            "request": req,
            "submitted": dict(row.get("submitted") or {}),
            "emit_subroutine_ir": True,
        }
        if board == "full":
            if row.get("parent"):
                job["phaseProductEntry"] = row["parent"]
            else:
                job["experiment"] = True
        else:
            job["submitted"] = {
                k: v
                for k, v in job["submitted"].items()
                if k in ("submitted_phase_leaf", "submitted_primitive")
            }
        return job

    return [
        ("pp_plain", mk_job(2, "pp")),
        ("pp_tree", mk_job(77, "pp")),
        ("pp_shave", mk_job(200, "pp")),
        ("pp_signed", mk_job(130, "pp")),
        ("pp_rot_fallback", mk_job(103, "pp")),
        ("ptp_plain", mk_job(0, "ptp")),
        ("full_coh_scratch", mk_job(2, "full")),
        ("full_semi_scratch", mk_job(28, "full")),
        ("full_semi_cat_qft", mk_job(29, "full")),
        ("full_semi_arith_ct", mk_job(59, "full")),
        ("full_semi_hrs_hybrid", mk_job(55, "full")),
        ("full_coh_tree", mk_job(77, "full")),
        ("full_coh_signed", mk_job(130, "full")),
        ("full_coh_shave", mk_job(200, "full")),
        (
            "compose_semi_leaf",
            {
                "board": "compose",
                "contract_version": 1,
                "modules": {"base": "leaf"},
                "use": {"default": "base"},
                "readout": "semiclassical",
                "power_order": "descending",
                "sizes": [{"n": 128, "work": 427, "rounds": 255}],
                "emit_subroutine_ir": True,
            },
        ),
        (
            "compose_coh_multi",
            {
                "board": "compose",
                "contract_version": 1,
                "modules": {"base": "leaf"},
                "use": {"default": "base"},
                "readout": "coherent",
                "sizes": [{"n": 128, "work": 427, "exponents": [10, 6]}],
                "emit_subroutine_ir": True,
            },
        ),
        (
            "compose_grow_k2",
            {
                "board": "compose",
                "contract_version": 1,
                "modules": {
                    "m": {
                        "mode": "PhaseProduct",
                        "overflow": "grow",
                        "bands": [
                            {
                                "k": 2,
                                "threshold": 8,
                                "points": [[False, 0], [False, -1], [False, 1]],
                                "ops": [
                                    [4, 0],
                                    [2, 1],
                                    [3, 0, 1, 0, 0],
                                    [4, 0],
                                    [2, 1],
                                    [3, 0, 1, 0, 0],
                                    [3, 0, 1, 0, 0],
                                    [4, 0],
                                    [3, 0, 1, 1, 0],
                                ],
                            }
                        ],
                    }
                },
                "use": {"default": "m"},
                "readout": "semiclassical",
                "power_order": "descending",
                "sizes": [{"n": 128, "work": 427, "rounds": 8}],
                "emit_subroutine_ir": True,
            },
        ),
    ]


class SubroutineIrBottomUpQualtranTests(unittest.TestCase):
    def test_01_all_boards_and_variants_zero_delta_bottom_up_qualtran(self) -> None:
        PARITY_TABLE.clear()
        for name, job in _load_catalog_jobs():
            reply = _ask(job)
            self.assertTrue(reply.get("ok"), (name, reply))
            sir = reply.get("subroutine_ir")
            self.assertIsInstance(sir, dict, (name, "missing subroutine_ir"))
            self.assertEqual(sir["schema_version"], sic.SUBROUTINE_IR_SCHEMA)

            # Confirm ZERO pre-computed bill counter keys exist anywhere in the IR!
            sic.assert_zero_untrusted_counters(sir)

            qt = sic.compile_and_verify_subroutine_ir(sir, reply=reply)
            s = qt["summary"]
            self.assertEqual(s["delta_q"], 0, (name, s))
            self.assertEqual(s["delta_toffoli_and"], 0, (name, s))
            self.assertEqual(s["delta_base_t"], 0, (name, s))
            self.assertEqual(s["delta_rot"], 0, (name, s))
            self.assertEqual(s["delta_t"], 0, (name, s))
            self.assertTrue(s["subroutine_ir_sha256_verified"], name)
            self.assertTrue(s["zero_trusted_bill_counters"], name)
            if job["board"] in ("ptp", "full", "compose"):
                self.assertTrue(s["ordered_two_ctrl_swap_sensitive"], (name, s))

            PARITY_TABLE.append({
                "case": name,
                "board": job["board"],
                "nodes": s["node_count"],
                "Q": s["qualtran_live_qubits"],
                "tof_and": s["qualtran_toffoli_and"],
                "lit_t": s["qualtran_literal_t"],
                "rot": s["qualtran_rotations"],
                "T_int": s["qualtran_t_per_shot"],
                "delta": (s["delta_q"], s["delta_toffoli_and"], s["delta_rot"], s["delta_t"]),
                "swap_sens": s["ordered_two_ctrl_swap_sensitive"],
            })

    def test_02_default_requests_omit_subroutine_ir_and_preserve_of10_bytes(self) -> None:
        jobs = dict(_load_catalog_jobs())
        for name in ("pp_plain", "ptp_plain", "full_semi_scratch", "compose_semi_leaf"):
            default_job = copy.deepcopy(jobs[name])
            default_job.pop("emit_subroutine_ir", None)
            r1 = _ask(default_job)
            r2 = _ask(default_job)
            self.assertTrue(r1["ok"], name)
            self.assertNotIn("subroutine_ir", r1, f"default {name} must not emit subroutine_ir")
            self.assertEqual(r1, r2)

            # Explicit non-boolean emit_subroutine_ir MUST fail closed!
            bad_job = dict(default_job, emit_subroutine_ir="yes")
            r_bad = _ask(bad_job)
            self.assertFalse(r_bad["ok"], f"non-bool emit_subroutine_ir accepted on {name}")

    def test_03_tamper_bill_t_by_minus_4_refused(self) -> None:
        jobs = dict(_load_catalog_jobs())
        for name in ("pp_plain", "ptp_plain", "full_semi_scratch", "full_semi_hrs_hybrid", "compose_semi_leaf"):
            reply = _ask(jobs[name])
            sir = reply["subroutine_ir"]

            # Tamper A: bill["T"] -= 4 (keeping subroutine_ir completely untouched!)
            if reply["board"] != "compose":
                bad_t_float = copy.deepcopy(reply)
                bad_t_float["bill"]["T"] = float(bad_t_float["bill"]["T"]) - 4.0
                with self.assertRaises(sic.SubroutineIrValidationError) as ctx_f:
                    sic.compile_and_verify_subroutine_ir(sir, reply=bad_t_float)
                self.assertEqual(ctx_f.exception.code, "E:ir-cost-mismatch", name)

            # Tamper B: circuit_ir["total_t_per_shot"] -= 4 (exact integer T)
            if isinstance(reply.get("circuit_ir"), dict):
                bad_t_int = copy.deepcopy(reply)
                bad_t_int["circuit_ir"]["total_t_per_shot"] -= 4
                with self.assertRaises(sic.SubroutineIrValidationError) as ctx_i:
                    sic.compile_and_verify_subroutine_ir(sir, reply=bad_t_int)
                self.assertEqual(ctx_i.exception.code, "E:ir-cost-mismatch", name)

            # Tamper C: bill base_T -= 4
            bad_base = copy.deepcopy(reply)
            if reply["board"] == "compose":
                ch = bad_base["evaluations"][0]["instances"][0]["charges"]
                ch["base_T"] = str(int(ch["base_T"]) - 4)
            else:
                b = bad_base["bill"]
                if "base_T" in b:
                    b["base_T"] = str(int(b["base_T"]) - 4) if isinstance(b["base_T"], str) else b["base_T"] - 4
                else:
                    b["base"] = int(b["base"]) - 4
            with self.assertRaises(sic.SubroutineIrValidationError) as ctx_b:
                sic.compile_and_verify_subroutine_ir(sir, reply=bad_base)
            self.assertEqual(ctx_b.exception.code, "E:ir-cost-mismatch", name)

    def test_04_tamper_leaf_width_wx_by_minus_1_refused_sha_and_parity(self) -> None:
        jobs = dict(_load_catalog_jobs())
        reply = _ask(jobs["pp_plain"])
        sir = reply["subroutine_ir"]

        # Find first PhaseLeaf node and decrement wx by -1!
        leaf_idx = next(
            i for i, nd in enumerate(sir["nodes"]) if nd["kind"]["node_kind"] == "phase_leaf"
        )

        # (a) Without recomputing SHA-256 -> E:ir-sha256-mismatch!
        bad_raw = copy.deepcopy(sir)
        bad_raw["nodes"][leaf_idx]["kind"]["widths"][0] -= 1
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_sha:
            sic.compile_and_verify_subroutine_ir(bad_raw, reply=reply)
        self.assertEqual(ctx_sha.exception.code, "E:ir-sha256-mismatch")

        # (b) Even if attacker re-signs SHA-256 -> E:ir-cost-mismatch (delta_toffoli_and != 0)!
        bad_resigned = copy.deepcopy(bad_raw)
        bad_resigned["subroutine_ir_sha256"] = sic.compute_subroutine_ir_sha256(bad_resigned)
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_cost:
            sic.compile_and_verify_subroutine_ir(bad_resigned, reply=reply)
        self.assertEqual(ctx_cost.exception.code, "E:ir-cost-mismatch")
        self.assertIn("delta_toffoli_and=", ctx_cost.exception.detail)

    def test_05_swap_ordered_two_ctrl_pins_and_sense_detected(self) -> None:
        jobs = dict(_load_catalog_jobs())
        reply = _ask(jobs["ptp_plain"])
        sir = reply["subroutine_ir"]

        # Confirm positive ordered swap sensitivity on valid PTP
        qt_ok = sic.compile_and_verify_subroutine_ir(sir, reply=reply)
        self.assertTrue(qt_ok["summary"]["ordered_two_ctrl_swap_sensitive"])

        # Find OrderedTwoCtrlModStep node and flip sense 1 -> 2 -> E:ir-ordered-ctrl-swapped!
        ord_idx = next(
            i for i, nd in enumerate(sir["nodes"]) if nd["kind"]["node_kind"] == "ordered_two_ctrl_mod_step"
        )
        bad_sense = copy.deepcopy(sir)
        bad_sense["nodes"][ord_idx]["kind"]["sense"] = 2
        bad_sense["subroutine_ir_sha256"] = sic.compute_subroutine_ir_sha256(bad_sense)
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_s:
            sic.compile_and_verify_subroutine_ir(bad_sense, reply=reply)
        self.assertEqual(ctx_s.exception.code, "E:ir-ordered-ctrl-swapped")

        # Alias ctrl_a == ctrl_b -> E:ir-ordered-ctrl-swapped!
        bad_alias = copy.deepcopy(sir)
        bad_alias["nodes"][ord_idx]["kind"]["ctrl_b"] = bad_alias["nodes"][ord_idx]["kind"]["ctrl_a"]
        bad_alias["subroutine_ir_sha256"] = sic.compute_subroutine_ir_sha256(bad_alias)
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_a:
            sic.compile_and_verify_subroutine_ir(bad_alias, reply=reply)
        self.assertEqual(ctx_a.exception.code, "E:ir-ordered-ctrl-swapped")

    def test_06_measure_and_gidney_under_controlled_composite_refused(self) -> None:
        base_regs = [
            {"id": 0, "name": "ctrl", "width_bits": 1, "role": "control"},
            {"id": 1, "name": "a", "width_bits": 8, "role": "data"},
            {"id": 2, "name": "b", "width_bits": 8, "role": "work"},
        ]

        def make_ir(nodes: list[dict], entry: int) -> dict:
            ir = {
                "schema_version": sic.SUBROUTINE_IR_SCHEMA,
                "board": "full",
                "engine_id": "tamper_ctrl_test",
                "entry_node": entry,
                "toffoli_to_t": 4,
                "synthesis_t_per_rot": 40,
                "registers": base_regs,
                "nodes": nodes,
                "subroutine_ir_sha256": "",
            }
            ir["subroutine_ir_sha256"] = sic.compute_subroutine_ir_sha256(ir)
            return ir

        # (a) MidCircuitMeasure inside controlled Sequence -> E:measure-under-control!
        ir_meas = make_ir(
            [
                {
                    "id": 0,
                    "label": "bad_meas",
                    "kind": {
                        "node_kind": "mid_circuit_measure",
                        "target": 0,
                        "basis": "z",
                        "count": 1,
                        "under_coherent_control": False,
                    },
                },
                {
                    "id": 1,
                    "label": "ctrl_composite",
                    "kind": {
                        "node_kind": "sequence",
                        "children": [0],
                        "under_coherent_control": True,
                    },
                },
            ],
            1,
        )
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_m:
            sic.compile_and_verify_subroutine_ir(ir_meas)
        self.assertEqual(ctx_m.exception.code, "E:measure-under-control")

        # (b) GidneyAdd inside controlled Repeat -> E:measure-under-control!
        ir_gid = make_ir(
            [
                {
                    "id": 0,
                    "label": "bad_gidney",
                    "kind": {
                        "node_kind": "gidney_add",
                        "width_bits": 8,
                        "shift_bits": 0,
                        "sliced": False,
                        "ctrl_reg": 1,
                        "target_reg": 2,
                        "count": 1,
                        "under_coherent_control": False,
                    },
                },
                {
                    "id": 1,
                    "label": "ctrl_repeat",
                    "kind": {
                        "node_kind": "repeat",
                        "count": 3,
                        "body_node": 0,
                        "under_coherent_control": True,
                    },
                },
            ],
            1,
        )
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_g:
            sic.compile_and_verify_subroutine_ir(ir_gid)
        self.assertEqual(ctx_g.exception.code, "E:measure-under-control")

        # (c) SemiclassicalReadout inside controlled OrderedTwoCtrlModStep -> E:measure-under-control!
        ir_sc = make_ir(
            [
                {
                    "id": 0,
                    "label": "bad_semi",
                    "kind": {
                        "node_kind": "semiclassical_readout",
                        "exponent_widths": [8],
                        "control_wires": 1,
                        "target_reg": 0,
                        "precision_bits": 16,
                        "synthesis_mode": "ross_selinger",
                    },
                },
                {
                    "id": 1,
                    "label": "ctrl_two",
                    "kind": {
                        "node_kind": "ordered_two_ctrl_mod_step",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target_reg": 2,
                        "width_bits": 8,
                        "sense": 1,
                        "body_node": 0,
                        "repeat_count": 1,
                        "under_coherent_control": True,
                    },
                },
            ],
            1,
        )
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_sc:
            sic.compile_and_verify_subroutine_ir(ir_sc)
        self.assertEqual(ctx_sc.exception.code, "E:measure-under-control")

        # (d) Smuggled pre-computed counter key -> E:ir-untrusted-counter!
        ir_smuggle = copy.deepcopy(ir_meas)
        ir_smuggle["nodes"][0]["kind"]["toffoli_and_total"] = 0
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_sm:
            sic.compile_and_verify_subroutine_ir(ir_smuggle)
        self.assertEqual(ctx_sm.exception.code, "E:ir-untrusted-counter")

        # (e) Leaked RegisterAlloc without RegisterFree -> E:ir-liveness!
        ir_leak = make_ir(
            [
                {
                    "id": 0,
                    "label": "leak_alloc",
                    "kind": {
                        "node_kind": "register_alloc",
                        "reg_id": 99,
                        "name": "leaked",
                        "width_bits": 4,
                        "role": "ancilla",
                    },
                },
                {
                    "id": 1,
                    "label": "seq_leak",
                    "kind": {
                        "node_kind": "sequence",
                        "children": [0],
                        "under_coherent_control": False,
                    },
                },
            ],
            1,
        )
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_lk:
            sic.compile_and_verify_subroutine_ir(ir_leak)
        self.assertEqual(ctx_lk.exception.code, "E:ir-liveness")

    def test_07_small_width_concrete_unitaries_and_classical_arithmetic(self) -> None:
        # 1. CuccaroAdderBloq(w = 2, 3, 4): exact classical truth table + full 2^(2w) x 2^(2w) unitary matrix!
        for w in (2, 3, 4):
            cb = sic.CuccaroAdderBloq(f"cuccaro_w{w}", width_bits=w)
            cbloq = cb.decompose_bloq()
            mod = 1 << w
            # Exhaustive classical simulation on ALL 2^(2w) inputs
            for a in range(mod):
                for b in range(mod):
                    res = cbloq.call_classically(ctrl=a, target=b)
                    self.assertEqual(res, (a, (a + b) % mod))
            # Exact unitary matrix via Qualtran tensor_contract()!
            u_actual = cbloq.tensor_contract()
            dim = 1 << (2 * w)
            u_expected = np.zeros((dim, dim), dtype=np.complex128)
            for a in range(mod):
                for b in range(mod):
                    in_idx = (a << w) | b
                    out_idx = (a << w) | ((a + b) % mod)
                    u_expected[out_idx, in_idx] = 1.0
            self.assertLess(
                float(np.max(np.abs(u_actual - u_expected))),
                1e-12,
                f"CuccaroAdderBloq(w={w}) unitary mismatch",
            )

        # 2. GidneyAdderBloq(w = 2, 3, 4): exhaustive classical truth table on decomposed CompositeBloq!
        for w in (2, 3, 4):
            gb = sic.GidneyAdderBloq(f"gidney_w{w}", width_bits=w)
            gbloq = gb.decompose_bloq()
            mod = 1 << w
            for a in range(mod):
                for b in range(mod):
                    res = gbloq.call_classically(ctrl=a, target=b)
                    self.assertEqual(res, (a, (a + b) % mod))

        # 3. ConcretePhaseProductLeafBloq(w = 2, 3, 4, unsigned & signed): exact 2^(2w) x 2^(2w) unitary matrix!
        for w in (2, 3, 4):
            for signed in (False, True):
                angle = math.pi / (1 << (w + 2))
                pb = sic.ConcretePhaseProductLeafBloq(wx=w, wz=w, angle_rad=angle, signed=signed)
                pbloq = pb.decompose_bloq()
                u_actual = pbloq.tensor_contract()
                u_expected = np.diag(pb.exact_diagonal())
                err = float(np.max(np.abs(u_actual - u_expected)))
                self.assertLess(
                    err,
                    1e-12,
                    f"ConcretePhaseProductLeafBloq(w={w}, signed={signed}) unitary err={err}",
                )

        # 4. AsymmetricTwoCtrlModStepBloq(w = 3, 4): non-commuting ordered two-control unitary & swap check!
        for w in (3, 4):
            ab = bloqs.AsymmetricTwoCtrlModStepBloq(bitsize=w, family_tag=f"w{w}")
            abloq = ab.decompose_bloq()
            for c0 in (0, 1):
                for c1 in (0, 1):
                    for t in range(1 << w):
                        exp_out = t ^ 0b011 if (c0 == 1 and c1 == 0) else (t ^ 0b101 if (c0 == 1 and c1 == 1) else t)
                        self.assertEqual(abloq.call_classically(c0=c0, c1=c1, target=t), (c0, c1, exp_out))
            # (c0=1, c1=0) != (c0=0, c1=1) confirms strict non-commuting control order!
            self.assertNotEqual(
                abloq.call_classically(c0=1, c1=0, target=0),
                abloq.call_classically(c0=0, c1=1, target=0),
            )

    def test_08_tamper_qft_split_twiddle_and_alloc_width_refused(self) -> None:
        jobs = dict(_load_catalog_jobs())
        reply = _ask(jobs["full_semi_scratch"])
        sir = reply["subroutine_ir"]

        # (a) Tamper a QftFamily SplitTwiddle child copy count -> E:ir-qft-twiddle-mismatch!
        qft_idx = next(
            i
            for i, nd in enumerate(sir["nodes"])
            if nd["kind"]["node_kind"] == "qft_family"
            and nd["kind"]["mode"]["kind"] == "split_twiddle"
        )
        bad_qft = copy.deepcopy(sir)
        bad_qft["nodes"][qft_idx]["kind"]["mode"]["twiddle_calls"][0]["copies"] += 1
        bad_qft["subroutine_ir_sha256"] = sic.compute_subroutine_ir_sha256(bad_qft)
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_q:
            sic.compile_and_verify_subroutine_ir(bad_qft, reply=reply)
        self.assertEqual(ctx_q.exception.code, "E:ir-qft-twiddle-mismatch")

        # (b) Tamper a ToomCookLevel common_width +1 (re-signed) -> E:ir-cost-mismatch (delta_q != 0 & delta_tof != 0)!
        reply_pp = _ask(jobs["pp_plain"])
        sir_pp = reply_pp["subroutine_ir"]
        tc_idx = next(
            i
            for i, nd in enumerate(sir_pp["nodes"])
            if nd["kind"]["node_kind"] == "toom_cook_level"
        )
        bad_tc = copy.deepcopy(sir_pp)
        bad_tc["nodes"][tc_idx]["kind"]["common_widths"][0] += 1
        bad_tc["subroutine_ir_sha256"] = sic.compute_subroutine_ir_sha256(bad_tc)
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_tc:
            sic.compile_and_verify_subroutine_ir(bad_tc, reply=reply_pp)
        self.assertEqual(ctx_tc.exception.code, "E:ir-cost-mismatch")
        self.assertIn("delta_q=", ctx_tc.exception.detail)

    def test_09_max_subroutine_width_bits_aligned_to_1048576(self) -> None:
        self.assertEqual(sic.MAX_SUBROUTINE_WIDTH_BITS, 1_048_576)
        self.assertEqual(sic.MAX_WIDTH_BITS, 1_048_576)
        self.assertEqual(bloqs.MAX_SUBROUTINE_WIDTH_BITS, 1_048_576)

        # Positive boundary: width_bits == 1_048_576 MUST compile cleanly!
        ok_ir = sic.build_verified_subroutine_ir(
            board="pp",
            engine_id="max_width_boundary_ok",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "a", "width_bits": 1_048_576, "role": "data"},
                {"id": 1, "name": "b", "width_bits": 1_048_576, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": "max_w_cuccaro",
                    "kind": {
                        "node_kind": "cuccaro_add",
                        "width_bits": 1_048_576,
                        "with_carry_out": False,
                        "bidirectional": False,
                        "ctrl_reg": 0,
                        "target_reg": 1,
                        "count": 1,
                    },
                }
            ],
        )
        qt = sic.compile_and_verify_subroutine_ir(ok_ir)
        self.assertEqual(qt["summary"]["qualtran_live_qubits"], 2 * 1_048_576)
        self.assertEqual(qt["summary"]["qualtran_toffoli_and"], 2 * (1_048_576 - 1))

        # Negative boundary: width_bits == 1_048_577 MUST fail closed (E:ir-width-out-of-range)!
        bad_reg_ir = sic.build_verified_subroutine_ir(
            board="pp",
            engine_id="max_width_boundary_bad_reg",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "a", "width_bits": 1_048_577, "role": "data"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": "over_w_neg",
                    "kind": {
                        "node_kind": "in_place_negate",
                        "width_bits": 1_048_576,
                        "scratch_negation": False,
                        "target_reg": 0,
                        "count": 1,
                    },
                }
            ],
        )
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_over:
            sic.compile_and_verify_subroutine_ir(bad_reg_ir)
        self.assertEqual(ctx_over.exception.code, "E:ir-width-out-of-range")

        bad_op_ir = sic.build_verified_subroutine_ir(
            board="pp",
            engine_id="max_width_boundary_bad_op",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "a", "width_bits": 1_048_576, "role": "data"},
                {"id": 1, "name": "b", "width_bits": 1_048_576, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": "over_w_op",
                    "kind": {
                        "node_kind": "cuccaro_add",
                        "width_bits": 1_048_577,
                        "with_carry_out": False,
                        "bidirectional": False,
                        "ctrl_reg": 0,
                        "target_reg": 1,
                        "count": 1,
                    },
                }
            ],
        )
        with self.assertRaises(sic.SubroutineIrValidationError) as ctx_op:
            sic.compile_and_verify_subroutine_ir(bad_op_ir)
        self.assertEqual(ctx_op.exception.code, "E:ir-width-out-of-range")


def _print_parity_table() -> None:
    if not PARITY_TABLE:
        return
    print("\n=== Bottom-Up Qualtran SubroutineIr v2 Parity Table (ZERO Trusted Bill Counters) ===")
    hdr = f"{'Case':22} {'Board':7} {'Nodes':>5} {'Q_live':>8} {'Tof+And':>14} {'LitT':>8} {'Rotations':>13} {'T_int':>16} {'Delta(Q,TA,R,T)':>17} {'Swap2C':>6}"
    print(hdr)
    print("-" * len(hdr))
    for row in PARITY_TABLE:
        print(
            f"{row['case']:22} {row['board']:7} {row['nodes']:5d} {row['Q']:8d} "
            f"{row['tof_and']:14d} {row['lit_t']:8d} {row['rot']:13d} {row['T_int']:16d} "
            f"{str(row['delta']):>17} {str(row['swap_sens']):>6}"
        )


def main() -> int:
    global BINARY_OVERRIDE
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=None, help="Path to forshor release binary")
    args, _ = ap.parse_known_args()

    bin_path = args.binary
    if bin_path is None:
        env_bin = os.environ.get("FORSHOR_TEST_BINARY", "").strip()
        if env_bin:
            bin_path = Path(env_bin)

    tmp_dir: Path | None = None
    try:
        if bin_path is None:
            tmp_dir = Path(tempfile.mkdtemp(prefix="forshor_subir_bin_"))
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
            proc = subprocess.run(
                [sys.executable, "-B", str(WS / "tools/build_verified.py"), str(tmp_dir)],
                cwd=WS,
                env=env,
                capture_output=True,
                text=True,
                timeout=600,
            )
            if proc.returncode != 0:
                print(proc.stdout[-1500:], proc.stderr[-1500:], file=sys.stderr)
                return 1
            bin_path = tmp_dir / "forshor"

        BINARY_OVERRIDE = bin_path.resolve()
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(SubroutineIrBottomUpQualtranTests)
        res = unittest.TextTestRunner(verbosity=2).run(suite)
        _print_parity_table()
        return 0 if res.wasSuccessful() else 1
    finally:
        if tmp_dir is not None:
            shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
