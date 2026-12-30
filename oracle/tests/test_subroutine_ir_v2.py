"""Oracle tests for `forshor.subroutine_ir/v2` (`oracle/sim/subroutine_ir_v2.py`)."""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import subprocess

import pytest

from sim import subroutine_ir_v2 as sir2

ROOT = Path(__file__).resolve().parent.parent.parent


def test_v2_counts_equal_receipt_on_design_tree(fsbin):
    cat = json.loads((ROOT / "data/catalog.json").read_text(encoding="utf-8"))
    for idx, board in ((2, "pp"), (4, "pp"), (2, "full")):
        req = {"board": board, "request": cat[idx]["request"], "submitted": {}}
        if board == "full":
            req["experiment"] = True
        p_tree = subprocess.run(
            [fsbin, "design-tree", "--json"],
            input=json.dumps(req).encode("utf-8"),
            capture_output=True,
            timeout=60,
        )
        assert p_tree.returncode == 0, p_tree.stderr.decode()
        dt_doc = json.loads(p_tree.stdout.decode().strip())
        assert dt_doc["ok"] is True
        exec_res = sir2.emit_and_execute_design_tree(dt_doc["tree"])
        assert len(exec_res["subroutine_ir_v2_sha256"]) == 64

        p_price = subprocess.run(
            [fsbin, "--clean"],
            input=json.dumps(req).encode("utf-8"),
            capture_output=True,
            timeout=60,
        )
        assert p_price.returncode == 0
        priced = json.loads(p_price.stdout.decode().strip())
        assert priced["ok"] is True
        bill = priced["bill"]
        assert exec_res["peak_qubits"] == int(bill["Q"])
        bill_tof_and = int(bill.get("toffoli", int(bill["base_T"]) // 4)) + int(bill.get("and", 0))
        assert exec_res["toffoli_and"] == bill_tof_and
        assert exec_res["rotations"] == int(bill["rotations"])


def test_v2_width_cap_and_tamper_refusals():
    ok_doc = {
        "schema": sir2.SUBROUTINE_IR_SCHEMA,
        "ops": [{"op": "toffoli", "width_bits": sir2.MAX_OP_WIDTH_BITS, "count": 2, "controls": 2}],
    }
    ok_doc["subroutine_ir_v2_sha256"] = sir2.compute_subroutine_ir_v2_sha256(ok_doc["ops"])
    res = sir2.execute_subroutine_ir_v2(ok_doc)
    assert res["toffoli_and"] == 2

    # Width 1_048_577 -> E:op-width
    over_doc = copy.deepcopy(ok_doc)
    over_doc["ops"][0]["width_bits"] = sir2.MAX_OP_WIDTH_BITS + 1
    over_doc["subroutine_ir_v2_sha256"] = sir2.compute_subroutine_ir_v2_sha256(over_doc["ops"])
    with pytest.raises(sir2.SubroutineIrV2Error) as exc_w:
        sir2.execute_subroutine_ir_v2(over_doc)
    assert exc_w.value.code == "E:op-width"

    # Mutated sha256 -> E:subroutine-ir-sha256-mismatch
    bad_sha = copy.deepcopy(ok_doc)
    bad_sha["subroutine_ir_v2_sha256"] = "0" * 64
    with pytest.raises(sir2.SubroutineIrV2Error) as exc_sha:
        sir2.execute_subroutine_ir_v2(bad_sha)
    assert exc_sha.value.code == "E:subroutine-ir-sha256-mismatch"

    # Unknown field -> E:parse-unknown-field
    bad_field = copy.deepcopy(ok_doc)
    bad_field["extra"] = 1
    with pytest.raises(sir2.SubroutineIrV2Error) as exc_uf:
        sir2.execute_subroutine_ir_v2(bad_field)
    assert exc_uf.value.code == "E:parse-unknown-field"

    # repeat_count = 0 -> E:subroutine-ir-invalid
    zero_rep = {
        "schema": sir2.SUBROUTINE_IR_SCHEMA,
        "ops": [{"op": "repeat", "repeat_count": 0, "ops": ok_doc["ops"]}],
    }
    zero_rep["subroutine_ir_v2_sha256"] = sir2.compute_subroutine_ir_v2_sha256(zero_rep["ops"])
    with pytest.raises(sir2.SubroutineIrV2Error) as exc_zr:
        sir2.execute_subroutine_ir_v2(zero_rep)
    assert exc_zr.value.code == "E:subroutine-ir-invalid"

    # gidney_add (and_pair) under coherent control -> E:measure-under-control
    gidney_ctrl = {
        "schema": sir2.SUBROUTINE_IR_SCHEMA,
        "ops": [{
            "op": "ctrl",
            "controls": 1,
            "ops": [{"op": "and_pair", "width_bits": 8, "count": 7, "under_coherent_control": False}],
        }],
    }
    gidney_ctrl["subroutine_ir_v2_sha256"] = sir2.compute_subroutine_ir_v2_sha256(gidney_ctrl["ops"])
    with pytest.raises(sir2.SubroutineIrV2Error) as exc_mc:
        sir2.execute_subroutine_ir_v2(gidney_ctrl)
    assert exc_mc.value.code == "E:measure-under-control"


def test_ordered_two_control_swap_sensitivity():
    op_01 = [{
        "op": "ordered_two_ctrl",
        "width_bits": 16,
        "ctrl0": 0,
        "ctrl1": 1,
        "sense": sir2.ORDERED_CTRL_SENSE_STANDARD_C0_C1,
        "ops": [{"op": "toffoli", "width_bits": 16, "count": 5, "controls": 2}],
    }]
    op_10 = [{
        "op": "ordered_two_ctrl",
        "width_bits": 16,
        "ctrl0": 1,
        "ctrl1": 0,
        "sense": sir2.ORDERED_CTRL_SENSE_STANDARD_C0_C1,
        "ops": [{"op": "toffoli", "width_bits": 16, "count": 5, "controls": 2}],
    }]
    assert sir2.compute_subroutine_ir_v2_sha256(op_01) != sir2.compute_subroutine_ir_v2_sha256(op_10)

    swapped = copy.deepcopy(op_01)
    swapped[0]["sense"] = sir2.ORDERED_CTRL_SENSE_SWAPPED_C1_C0
    doc = {
        "schema": sir2.SUBROUTINE_IR_SCHEMA,
        "ops": swapped,
        "subroutine_ir_v2_sha256": sir2.compute_subroutine_ir_v2_sha256(swapped),
    }
    with pytest.raises(sir2.SubroutineIrV2Error) as exc_sw:
        sir2.execute_subroutine_ir_v2(doc)
    assert exc_sw.value.code == "E:circuit-ir-ordered-ctrl-swapped"
