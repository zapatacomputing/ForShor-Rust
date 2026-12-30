"""Consistency checks between provenance/PROVENANCE.json, the committed Lean
extractions under provenance/lean/sources and the shipped kernel sources."""

import hashlib
import json
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
PROVENANCE = ROOT / "provenance" / "PROVENANCE.json"
SOURCES = ROOT / "provenance" / "lean" / "sources"
# Shipped-bytes extractions awaiting their bridge re-proof (outside the Lake srcDir).
SHIPPED = ROOT / "provenance" / "lean" / "extractions_shipped"
RECEIPTS = ROOT / "provenance" / "lean" / "reports" / "EXTRACTION_RECEIPTS.json"

# kernel -> committed Aeneas extraction of its shipped source (in SHIPPED)
EXTRACTED_FROM_SHIPPED = {
    "tariffs": "TariffsCore.lean",
    "borrow_primitive": "BorrowPrimCore.lean",
}

FIRST_EXTRACTED_FROM_SHIPPED = {
    "guard": "GuardCore.lean",
    "wide_check": "WideCheckCore.lean",
    "method_rules": "MethodRulesCore.lean",
}

ALL_SHIPPED = {**EXTRACTED_FROM_SHIPPED, **FIRST_EXTRACTED_FROM_SHIPPED}

HEADER_RE = re.compile(
    r"^-- Extracted from (?P<path>\S+) with SHA-256 (?P<sha>[0-9a-f]{64})$", re.M
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def kernels() -> dict:
    return json.loads(PROVENANCE.read_text())["s5_aeneas_lean_kernels"]["kernels"]


def staged_extractions() -> dict:
    return json.loads(PROVENANCE.read_text())["s5_aeneas_lean_kernels"].get(
        "staged_extractions", {}
    )


def entry_for(kernel: str) -> dict:
    ks = kernels()
    if kernel in ks:
        return ks[kernel]
    return staged_extractions()[kernel]


def core_header(name: str) -> re.Match:
    text = (SHIPPED / name).read_text(encoding="utf-8")
    m = HEADER_RE.search("\n".join(text.splitlines()[:5]))
    assert m, f"{name}: no source SHA-256 header in its first lines"
    return m


@pytest.mark.parametrize("kernel", sorted(EXTRACTED_FROM_SHIPPED))
def test_tariffs_and_borrow_pinned_to_shipped_bytes(kernel):
    entry = entry_for(kernel)
    shipped = sha256(ROOT / entry["source_path"])
    assert entry["source_sha256"] == shipped
    proved = entry.get("lean_proved_source_sha256", shipped)
    m = core_header(EXTRACTED_FROM_SHIPPED[kernel])
    assert m["path"] == entry["source_path"]
    assert m["sha"] == proved


@pytest.mark.parametrize("kernel", sorted(FIRST_EXTRACTED_FROM_SHIPPED))
def test_guard_wide_method_pinned(kernel):
    entry = entry_for(kernel)
    shipped = sha256(ROOT / entry["source_path"])
    assert entry["source_sha256"] == shipped
    proved = entry.get("lean_proved_source_sha256", shipped)
    m = core_header(FIRST_EXTRACTED_FROM_SHIPPED[kernel])
    assert m["path"] == entry["source_path"]
    assert m["sha"] == proved


@pytest.mark.parametrize("kernel", sorted(ALL_SHIPPED))
def test_receipt_matches_committed_core(kernel):
    """The latest receipt for the kernel names the proved source and the
    committed Core (minus its header line) byte for byte."""
    receipts = json.loads(RECEIPTS.read_text())
    rec = receipts["shipped_reextract"]
    assert "src_tree" not in rec
    assert rec["byte_identical"][kernel] == {"llbc": True, "lean": True}
    first = rec["first"]["crates"][kernel]
    repeat = rec["repeat"]["crates"][kernel]
    assert first == repeat
    entry = entry_for(kernel)
    shipped = sha256(ROOT / entry["source_path"])
    proved = entry.get("lean_proved_source_sha256", shipped)
    assert first["src_sha256"] == proved
    assert first["llbc_embedded_files_sha256"]["src/lib.rs"] == proved
    text = (SHIPPED / ALL_SHIPPED[kernel]).read_bytes()
    body = text.split(b"\n", 1)[1]
    assert hashlib.sha256(body).hexdigest() == first["lean_sha256"]


def test_sealed_sources_match_core_pins():
    """Every kernel's Core under sources/ is the file its proofs were checked
    against: core_lean_sha256 pins the file byte for byte."""
    for name, entry in kernels().items():
        core = entry["lean_bridge"].split(" + ")[0]
        assert sha256(SOURCES / core) == entry["core_lean_sha256"], name


@pytest.mark.parametrize("kernel", sorted(EXTRACTED_FROM_SHIPPED))
def test_tariffs_and_borrow_proved_on_shipped_bytes(kernel):
    entry = entry_for(kernel)
    shipped = sha256(ROOT / entry["source_path"])
    assert entry["source_sha256"] == shipped
    assert len(entry.get("lean_proved_source_sha256", "")) == 64


@pytest.mark.parametrize("kernel", sorted(FIRST_EXTRACTED_FROM_SHIPPED))
def test_guard_wide_method_proved_on_shipped_bytes(kernel):
    entry = entry_for(kernel)
    shipped = sha256(ROOT / entry["source_path"])
    assert entry["source_sha256"] == shipped
    assert len(entry.get("lean_proved_source_sha256", "")) == 64
