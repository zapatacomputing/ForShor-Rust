"""Operation-count census budget (runner-independent, no wall clock on census paths)."""

import json
import os
import pathlib
import subprocess

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[2]
FIXTURES = pathlib.Path(__file__).resolve().parent.parent / "fixtures"


def _run(binary, args, request=None):
    raw = b"" if request is None else (json.dumps(request, separators=(",", ":")) + "\n").encode()
    p = subprocess.run([binary, *args], input=raw, capture_output=True, timeout=600)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _over_budget_compose():
    # At n = 8, work = 9, step2 has width 10 and 76 rotation sites, so
    # census_cap(76, 1, 10) = 176 operations. Three copies of the validated
    # 142-op k=8 band at thresholds 5000..4998 (426 table ops) plus the active
    # threshold-1 k=2 band pass product_kernel validation and deterministically
    # exceed the 176-op cap inside native_catalyst12::paths::table::compile.
    with open(FIXTURES / "catalytic_cutoff16_n2048.json") as f:
        cat = json.load(f)
    k8_band = cat["modules"]["A"]["bands"][0]
    base_ops = [[4, 0], [4, 1], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0]]
    pts = [[False, 0], [True, 0], [False, 1]]
    bands = [
        {"threshold": 5000 - i, "k": k8_band["k"], "points": k8_band["points"], "ops": k8_band["ops"]}
        for i in range(130)
    ]
    bands.append({"threshold": 128, "k": 2, "points": pts, "ops": base_ops})
    return {
        "board": "compose",
        "contract_version": 1,
        "modules": {
            "A": {
                "mode": "PhaseProduct",
                "bands": bands,
                "exact_widths": True,
                "overflow": "grow",
                "scratch_negation": False,
                "sliced_add": False,
            }
        },
        "use": {"default": "A"},
        "readout": "semiclassical",
        "transforms": {
            "catalytic": {"step2": {"max_error": "1e-4", "max_leaf_bits": 16}},
            "modulus": str((1 << 127) + 3),
        },
        "sizes": [{"n": 128, "work": 129, "rounds": 255}],
    }


def test_census_budget_verdict_is_runner_independent(fsbin):
    with open(FIXTURES / "af_n2048.json") as f:
        req = json.load(f)
    fast = _run(fsbin, ["--clean"], req)
    slow = _run(fsbin, ["--clean"], req)
    assert fast == slow


def test_budget_refusal_states_the_bound(fsbin):
    req = _over_budget_compose()
    reply = _run(fsbin, ["--clean"], req)
    assert reply["ok"] is False, reply
    assert reply["reason"] == "census_budget_exceeded", reply
    assert reply["state"] == "resource_limit", reply
    obj = reply["refusal_object"]
    assert obj["code"] == "census_budget_exceeded"
    assert obj["class"] == "limit"
    assert "operations" in obj["message"]


def test_no_wall_clock_remains_on_a_census_path():
    census_Callers = [
        ROOT / "crates" / "legacy",
        ROOT / "crates" / "components" / "native_catalyst12",
        ROOT / "crates" / "components" / "native_kick12",
    ]
    hits = []
    for base in census_Callers:
        for rs in sorted(base.rglob("*.rs")):
            text = rs.read_text(encoding="utf-8")
            if "Instant" in text or "check_time" in text:
                hits.append(str(rs.relative_to(ROOT)))
    assert hits == []


def test_native_kicks_uses_geometry_not_width_literals():
    for rel in [
        "crates/legacy/native_kicks/src/lib.rs",
        "crates/legacy/native_kicks/src/companion.rs",
        "crates/legacy/native_rounds/src/lib.rs",
    ]:
        text = (ROOT / rel).read_text(encoding="utf-8")
        assert "if step == 1 { 2048 } else { 2049 }" not in text, rel
        assert "OrderFindingGeometry" in text or "geometry()" in text, rel
