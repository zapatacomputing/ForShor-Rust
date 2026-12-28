#!/usr/bin/env python3
"""Pinned adaptive-B3 atlas data files against `forshor b3-atlases --json`.

The binary is taken from `$FORSHOR_BIN` (for example the `forshor` written by
`tools/build_verified.py <out>`); the test fails when it is missing.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import pytest

WS = Path(__file__).resolve().parent.parent
DATA = WS / "data/b3_atlases"
SCHEMA = "forshor.b3-atlases/v1"
FILES = {
    "2^-40": "atlas-2^-40.json",
    "2^-41": "atlas-2^-41.json",
    "2^-45": "atlas-2^-45.json",
}
# Atlas files whose checker run is recorded under the same public id.
VERIFIED_IDS = tuple(FILES)


def _binary() -> Path:
    raw = os.environ.get("FORSHOR_BIN", "").strip()
    if not raw:
        pytest.fail("set FORSHOR_BIN to a built forshor binary")
    p = Path(raw).expanduser().resolve()
    if not p.is_file():
        pytest.fail(f"forshor binary not found at {p}")
    return p


def _run() -> bytes:
    proc = subprocess.run([str(_binary()), "b3-atlases", "--json"], stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=30)
    assert proc.returncode == 0, proc.stderr.decode(errors="replace")
    return proc.stdout


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_output_shape_and_determinism() -> None:
    first = _run()
    assert first == _run()
    assert first.endswith(b"}\n") and not first.endswith(b"\n\n")
    doc = json.loads(first)
    assert list(doc) == ["schema", "atlases"]
    assert doc["schema"] == SCHEMA
    assert [a["id"] for a in doc["atlases"]] == ["standalone", "2^-40", "2^-41", "2^-45"]
    for a in doc["atlases"]:
        assert list(a) == ["id", "rule", "sha256", "siteAllowance", "siteExpectedT"]
        num, den = a["siteAllowance"].split("/")
        assert num == "1" and int(den) > 0
        num, den = a["siteExpectedT"].split("/")
        assert int(num) > 0 and int(den) > 0
    # Compact, fixed-order serialisation: re-encoding reproduces the bytes.
    assert json.dumps(doc, separators=(",", ":")).encode() + b"\n" == first


def test_sha_matches_descriptor() -> None:
    doc = json.loads(_run())
    by_id = {a["id"]: a for a in doc["atlases"]}
    for aid, name in FILES.items():
        path = DATA / name
        assert _sha(path) == by_id[aid]["sha256"], name
        body = json.loads(path.read_bytes())
        assert body["rule"] == by_id[aid]["rule"]
        assert body["eps"] == by_id[aid]["siteAllowance"]
    verification = json.loads((DATA / "verification.json").read_bytes())
    for aid in VERIFIED_IDS:
        row = verification["atlases"][aid]
        assert row["rc"] == 0, aid
        assert row["match"] is True, aid
        assert row["file_sha256"] == by_id[aid]["sha256"], aid
        assert row["expected_t"] == by_id[aid]["siteExpectedT"], aid
        assert row["eps"] == by_id[aid]["siteAllowance"], aid
    assert sorted(verification["atlases"]) == sorted([*VERIFIED_IDS, "standalone"])
    for key, row in verification["atlases"].items():
        assert row["name"] == key, key
    standalone = verification["atlases"]["standalone"]
    assert standalone["rc"] == 0
    assert standalone["file_sha256"] == by_id["standalone"]["sha256"]
    assert standalone["expected_t"] == by_id["standalone"]["siteExpectedT"]
    assert standalone["eps"] == by_id["standalone"]["siteAllowance"]
    assert len(verification["verify_atlas_py_sha256"]) == 64


def test_verification_record_is_public_form() -> None:
    raw = (DATA / "verification.json").read_text(encoding="utf-8")
    # No absolute or Windows paths anywhere: every string value is a bare name.
    assert re.search(r'"(?:/|[A-Za-z]:\\\\)', raw) is None
    verification = json.loads(raw)
    for aid in VERIFIED_IDS:
        assert verification["atlases"][aid]["file"] == FILES[aid]
        assert (DATA / FILES[aid]).is_file()
    assert verification["atlases"]["standalone"]["file"] == "uniform-b3-digit-certificate.json"
    for row in verification["atlases"].values():
        assert "/" not in row["file"]
