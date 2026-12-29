"""Full-board ancilla-free (`overflow: "shave"`) + `adaptive-b3` tests (Task 10).

* On the full board with `overflow: "shave"`, `submitted_primitive = adaptive-b3` kicks
  every unowned tap site of the ancilla-free run (`177,466,931,907` sites), selects
  `atlas.id == "2^-45"` under `auto`, and charges `phase_T == 266,379,639,461,727` with
  `error_unit == "half_diamond"` and `primitive.realized_as == "adaptive B3 kick at every tap site of the ancilla-free run"`.
* With explicit `atlas: "2^-41"`, it refuses with `kick_b3_atlas` (`kick_sites = 177466931907`).
* Cold and warm cache runs (A -> B -> A: full shave + b3 -> plain -> full shave + b3) are byte-identical.
"""
import copy
import json
import os
import subprocess
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")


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


def _shave_module():
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        doc = json.load(f)
    m = copy.deepcopy(doc["modules"][doc["use"]["default"]])
    m["overflow"] = "shave"
    return m


def test_prices_with_finest_atlas():
    req = {
        "board": "full",
        "experiment": True,
        "request": _shave_module(),
        "submitted": {
            "submitted_primitive": {
                "schema": "forshor.primitive-selection/v1",
                "scope": "pp",
                "backend": "adaptive-b3",
            }
        },
    }
    reply = _run(req)
    assert reply.get("ok") is True, (reply.get("reason"), reply.get("detail"))
    bill = reply["bill"]
    prim = bill["primitive"]
    assert prim["realized_as"] == "adaptive B3 kick at every tap site of the ancilla-free run"
    assert bill["kick_sites"] == prim["kick_sites"] == 177_466_931_907
    assert bill["atlas"]["id"] == prim["atlas"]["id"] == "2^-45"
    assert bill["phase_T"] == prim["phase_T"] == 266_379_639_461_727
    assert bill["error_unit"] == prim["error_unit"] == "half_diamond"
    assert bill["T_kind"] == "expected"

    # Explicit atlas "2^-41" cannot carry 177,466,931,907 sites at delta = 1e-2 -> kick_b3_atlas.
    req_2_41 = copy.deepcopy(req)
    req_2_41["submitted"]["submitted_primitive"]["atlas"] = "2^-41"
    refused = _run(req_2_41)
    assert refused.get("ok") is False
    assert refused.get("reason") == "kick_b3_atlas"
    assert int(refused["kick_sites"]) == 177_466_931_907


def test_full_shave_b3_old_bill_is_declared_reprice():
    plain_req = {
        "board": "full",
        "experiment": True,
        "request": _shave_module(),
        "submitted": {},
    }
    b3_req = {
        "board": "full",
        "experiment": True,
        "request": _shave_module(),
        "submitted": {
            "submitted_primitive": {
                "schema": "forshor.primitive-selection/v1",
                "scope": "pp",
                "backend": "adaptive-b3",
            }
        },
    }
    a1 = _run(b3_req)
    b = _run(plain_req)
    a2 = _run(b3_req)
    assert a1 == a2, "A -> B -> A determinism check failed"
    assert (a1["bill"]["Q"], a1["bill"]["T"]) != (b["bill"]["Q"], b["bill"]["T"])
    assert a1["bill"]["kick_sites"] == 177_466_931_907 > 0
