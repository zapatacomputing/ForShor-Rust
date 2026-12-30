"""Verify public-source provenance pins in provenance/PROVENANCE.json."""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROVENANCE = ROOT / "provenance" / "PROVENANCE.json"
PATCH_13 = ROOT / "provenance" / "lean" / "PUBLIC_PROVENANCE_PATCH_13.json"
SOURCES = ROOT / "provenance" / "lean" / "sources"
SHIPPED = ROOT / "provenance" / "lean" / "extractions_shipped"
SFCHECK = ROOT / "provenance" / "lean" / "sfcheck"
RECEIPTS = ROOT / "provenance" / "lean" / "reports" / "EXTRACTION_RECEIPTS.json"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_public_provenance_patch_applied():
    patch = json.loads(PATCH_13.read_text(encoding="utf-8"))
    assert patch.get("applied") is True


def test_s5_kernels_source_sha256_matches_head():
    prov = json.loads(PROVENANCE.read_text(encoding="utf-8"))
    s5 = prov["s5_aeneas_lean_kernels"]
    for name, entry in s5["kernels"].items():
        src_path = ROOT / entry["source_path"]
        assert src_path.is_file(), f"missing source for {name}: {entry['source_path']}"
        assert sha256(src_path) == entry["source_sha256"], f"{name} source_sha256 mismatch"
    for name, entry in s5.get("staged_extractions", {}).items():
        src_path = ROOT / entry["source_path"]
        assert src_path.is_file(), f"missing staged source for {name}: {entry['source_path']}"
        assert sha256(src_path) == entry["source_sha256"], f"staged {name} source_sha256 mismatch"


def test_generated_lean_extractions_and_sfcheck_logs_match():
    prov = json.loads(PROVENANCE.read_text(encoding="utf-8"))
    receipts = json.loads(RECEIPTS.read_text(encoding="utf-8"))
    assert len(receipts) > 0
    s5 = prov["s5_aeneas_lean_kernels"]
    for name, entry in s5["kernels"].items():
        core = entry["lean_bridge"].split(" + ")[0]
        assert sha256(SOURCES / core) == entry["core_lean_sha256"], f"{name} core_lean_sha256 mismatch"
        for bname, bsha in entry.get("bridge_lean_sha256", {}).items():
            assert sha256(SOURCES / f"{bname}.lean") == bsha, f"{name}.{bname} bridge mismatch"
        if "sfcheck_module" in entry:
            sfm = entry["sfcheck_module"]
            assert sha256(SFCHECK / f"{sfm}.lean") == entry["sfcheck_lean_sha256"], f"{name} sfcheck lean mismatch"
            assert sha256(SFCHECK / f"{sfm}.log") == entry["sfcheck_log_sha256"], f"{name} sfcheck log mismatch"
    for name, entry in s5.get("staged_extractions", {}).items():
        if "core_lean" in entry and "core_lean_sha256" in entry:
            core_path = ROOT / entry["core_lean"]
            assert core_path.is_file(), f"missing staged core_lean for {name}: {entry['core_lean']}"
            assert sha256(core_path) == entry["core_lean_sha256"], f"staged {name} core_lean_sha256 mismatch"
