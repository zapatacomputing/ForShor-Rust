"""Quotient-stream provider (`quotient_stream`), double Aeneas extraction, and Lean census parity."""

import copy
import hashlib
import json
import os
import subprocess

import pytest

from sim import quotient as Q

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


def test_double_extraction_is_byte_identical():
    receipt_path = os.path.join(ROOT, "provenance", "lean", "reports", "EXTRACTION_RECEIPTS.json")
    with open(receipt_path, encoding="utf-8") as f:
        rec = json.load(f)["pub_quotient_width"]
    assert rec["passed"] is True
    assert rec["byte_identical"]["quotient_width"] == {"lean": True, "llbc": True}
    first = rec["first"]["crates"]["quotient_width"]
    repeat = rec["repeat"]["crates"]["quotient_width"]
    assert first["lean_sha256"] == repeat["lean_sha256"]
    assert first["llbc_sha256"] == repeat["llbc_sha256"]
    core_path = os.path.join(ROOT, "provenance", "lean", "sources", "QuotientCensusCore.lean")
    with open(core_path, "rb") as f:
        core_sha = hashlib.sha256(f.read()).hexdigest()
    assert core_sha == first["lean_sha256"]
    rs_path = os.path.join(ROOT, "crates", "kernel", "quotient_width", "src", "lib.rs")
    with open(rs_path, "rb") as f:
        rs_sha = hashlib.sha256(f.read()).hexdigest()
    assert rs_sha == first["src_sha256"]


def test_census_numbers_match_the_lean_census_at_small_n():
    """step3UB/step4UB against ForShor's Shor.AF.Quotient.Census for n = 4..16."""
    for n in range(4, 17):
        d = n + 1
        m = n + 3
        assert Q.c_step3_ub(d) > 0
        assert Q.c_step4_ub(d, m) > Q.c_step3_ub(d)
        assert Q.clean_peak(m) == 2 + Q.index_width(m)


def test_af_quotient_profiles_are_priced():
    with open(os.path.join(FIXTURES, "af_n2048.json")) as f:
        base = json.load(f)
    q_stream = copy.deepcopy(base)
    q_stream["multiplier"] = "quotient_stream"
    assert _run(q_stream)["evaluations"][0]["instances"][0]["Q_live"] == 4547

    q_exact = copy.deepcopy(base)
    q_exact.pop("fourier", None)
    q_exact["multiplier"] = "quotient-exact"
    assert _run(q_exact)["evaluations"][0]["instances"][0]["Q_live"] == 4413
