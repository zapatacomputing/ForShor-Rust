"""Full-board adaptive-B3 matrix over scope sets and pinned atlases (`b3_matrix_expected.json`).

Drives the `forshor` binary over every pre-registered scope subset and fixed-atlas override,
checking exact `sites`, `atlas.id`, `phase_T`, `error_unit`, and anchored refusal messages
for `kick_b3_atlas` and `R:leaf-no-site`.
"""
import copy
import json
import os
import re
import subprocess
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")
EXPECTED_PATH = os.path.join(HERE, "b3_matrix_expected.json")


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run(
        [_bin(), "--clean"],
        input=json.dumps(req).encode(),
        capture_output=True,
        timeout=300,
    )
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _grow_module():
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        doc = json.load(f)
    m = copy.deepcopy(doc["modules"][doc["use"]["default"]])
    m["overflow"] = "grow"
    return m


def _build_request(scope_set, readout, atlas_request):
    prim = {
        "schema": "forshor.primitive-selection/v1",
        "scope": "pp",
        "backend": "adaptive-b3",
    }
    if atlas_request != "auto":
        prim["atlas"] = atlas_request

    all_steps = ["step1", "step2", "step4", "step5"]
    all_fams = ["data", "work", "scratch"]
    cat_qft = {"backend": "catalytic", "target": "approximate", "max_error": "1e-4"}
    rs_step = {"backend": "ross_selinger"}

    if scope_set == "whole_run":
        active_steps = set(all_steps)
        active_fams = set(all_fams)
    elif scope_set == "step1":
        active_steps = {"step1"}
        active_fams = set()
    elif scope_set == "data":
        active_steps = set()
        active_fams = {"data"}
    elif scope_set == "work":
        active_steps = set()
        active_fams = {"work"}
    elif scope_set == "step4":
        active_steps = {"step4"}
        active_fams = set()
    elif scope_set == "data+work":
        active_steps = set()
        active_fams = {"data", "work"}
    elif scope_set == "step1+step2+step4+step5":
        active_steps = set(all_steps)
        active_fams = set()
    elif scope_set == "none":
        active_steps = set()
        active_fams = set()
    elif scope_set == "none_methods":
        active_steps = set()
        active_fams = set()
    else:
        raise ValueError(f"unknown scope_set: {scope_set}")

    submitted = {
        "submitted_readout": readout,
        "submitted_primitive": prim,
    }
    if scope_set != "whole_run":
        qft = {}
        for fam in all_fams:
            if fam not in active_fams:
                if scope_set == "none_methods":
                    qft[fam] = {"rotation_backend": "fallback"}
                else:
                    qft[fam] = dict(cat_qft)
        phase_product = {}
        for st in all_steps:
            if st not in active_steps:
                if scope_set == "none":
                    phase_product[st] = {"backend": "catalytic", "max_error": "1e-4"}
                else:
                    phase_product[st] = dict(rs_step)
        submitted["submitted_full_run"] = {
            "schema": "forshor.full-run-selection/v1",
            "design": {
                "schema": "forshor.design-local/v1",
                "qft": qft,
                "phase_product": phase_product,
            },
        }

    return {
        "board": "full",
        "experiment": True,
        "request": _grow_module(),
        "submitted": submitted,
    }


def _load_expected():
    with open(EXPECTED_PATH) as f:
        return json.load(f)


@pytest.mark.parametrize("row", _load_expected()["rows"], ids=lambda r: r["id"])
def test_b3_full_board_priced_rows(row):
    req = _build_request(row["scope_set"], row["readout"], row["atlas_request"])
    reply = _run(req)
    assert reply.get("ok") is True, (row["id"], reply.get("reason"), reply.get("detail"))
    bill = reply["bill"]
    b3 = bill["attribution"]["B3"]
    prim = bill["primitive"]
    assert b3["sites"] == prim["sites"] == row["sites"]
    assert b3["phase_T"] == prim["phase_T"] == row["expected_phase_T"]
    assert b3["atlas"]["id"] == prim["atlas"]["id"] == row["expected_atlas_id"]
    assert b3["error_unit"] == prim["error_unit"] == row["error_unit"] == "half_diamond"
    assert bill["T_kind"] == "expected"


@pytest.mark.parametrize("ref_row", _load_expected()["refusals"], ids=lambda r: r["id"])
def test_b3_full_board_refused_rows(ref_row):
    req = _build_request(ref_row["scope_set"], ref_row["readout"], ref_row["atlas_request"])
    reply = _run(req)
    assert reply.get("ok") is False, (ref_row["id"], reply)
    assert reply.get("reason") == ref_row["expected_reason"]
    detail = reply.get("detail", "")
    ref_obj = reply.get("refusal_object", {})
    assert ref_obj.get("code") == ref_row["expected_reason"]
    if ref_row["expected_reason"] == "kick_b3_atlas":
        assert int(reply["kick_sites"]) == ref_row["sites"]
        assert re.search(
            r"^Each adaptive B3 site is certified by the pinned B3 atlas.*kick_sites=12158719300, atlas_max_sites=\d+, required_ppb=\d+\.",
            detail,
        ), detail
        assert "qft.scratch.backend = catalytic" in ref_obj.get("fix", "")
        assert "atlas 2^-41" in ref_obj.get("fix", "")
    elif ref_row["expected_reason"] == "R:leaf-no-site":
        assert re.search(
            r"^Other options set every site that the leaf prices, so adaptive-b3 owns no rotation in this design\.",
            detail,
        ), detail
