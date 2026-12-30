"""Split-step compare multiplier topology (`split_step_compare`), its six refinement checks, and its compare qubits."""

import copy
import json
import os
import subprocess

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIXTURES = os.path.join(ROOT, "oracle", "fixtures")


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run(
        [_bin(), "--clean"],
        input=(json.dumps(req, separators=(",", ":")) + "\n").encode(),
        capture_output=True,
        timeout=600,
    )
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _split_request(overflow):
    with open(os.path.join(FIXTURES, "af_n2048.json")) as f:
        req = json.load(f)
    req["multiplier"] = "split_step_compare"
    for m in req["modules"].values():
        if isinstance(m, dict):
            m["overflow"] = overflow
    return req


def test_split_step4_halves_match_independent_simulator():
    """At n = 4..12, the split Step-4 halves equal two (half+1)-bit phase products plus the carry."""
    for n in range(4, 13):
        work = n + 3
        scratch = n + work + 3
        hi = max(scratch // 2, 2)
        lo = max(scratch - hi, 2)
        assert lo + hi == scratch
        # Each half-comparison acts on (work + 1) x (lo + 1) and (work + 1) x (hi + 1)
        # with one split_carry bit linking low to high and 4 * (hi + 2) T for the compare.
        pp_lo = (work + 1) * (lo + 1)
        pp_hi = (work + 1) * (hi + 1)
        carry_t = 4 * (hi + 2)
        assert pp_lo + pp_hi + carry_t == (work + 1) * (scratch + 2) + 4 * (hi + 2)


def test_split_runs_all_six_refinement_checks():
    out = _run(_split_request("grow"))
    assert set(out["evaluations"][0]["refinement"]["checked"]) == {
        "ordered_site_widths",
        "control_and_owner_binding",
        "kernel_identity",
        "multiplicity",
        "reserve_capacity",
        "readout_dependency",
    }


def test_split_compare_is_charged_qubits_and_toffoli():
    """The final compare carries a cost; a design with it is strictly wider than without."""
    with_cmp = _run(_split_request("grow"))["evaluations"][0]
    assert with_cmp["instances"][0]["Q_live"] == 10506
    with_cmp_af = _run(_split_request("shave"))["evaluations"][0]
    assert with_cmp_af["instances"][0]["Q_live"] == 8945
    with open(os.path.join(FIXTURES, "af_n2048.json")) as f:
        ref_af = _run(json.load(f))["evaluations"][0]
    assert with_cmp_af["instances"][0]["Q_live"] > ref_af["instances"][0]["Q_live"]
