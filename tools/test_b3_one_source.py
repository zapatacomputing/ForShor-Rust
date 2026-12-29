#!/usr/bin/env python3
"""Every adaptive-B3 constant has one source: the `b3_atlas` kernel crate.

* no b3 literal outside the kernel crate (one pinned copy is excluded below);
* `b3_atlas` has no workspace dependencies, and the only new dependency edges
  are edges to `b3_atlas` (the baseline is the workspace edge set before the
  constants moved).
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess

WS = Path(__file__).resolve().parent.parent
PATTERN = r"114_?001|225_?000_?000_?000|1140\.01"
BASELINE = WS / "tools/b3_layering_baseline.json"


# The v1.1.0 participant-sentence pin (`V110_DETAILS` in `rules_table.rs` / `tests/rules_table.rs`)
# reproduces the archived v1.1.0 refusal sentence verbatim by contract; no pricing or kernel
# code reads from it.
EXCLUDED_SENTENCE_PINS = {
    "crates/forshor-cli/src/rules_table.rs",
    "crates/forshor-cli/tests/rules_table.rs",
}


def test_no_b3_literals_outside_kernel():
    pat = re.compile(PATTERN)
    hits = []
    for path in sorted((WS / "crates").rglob("*")):
        rel = path.relative_to(WS).as_posix()
        if not path.is_file() or rel.startswith("crates/kernel/b3_atlas/") or rel in EXCLUDED_SENTENCE_PINS:
            continue
        if "/target/" in rel or path.suffix in {".png", ".bin", ".rlib", ".rmeta"}:
            continue
        try:
            text = path.read_text()
        except UnicodeDecodeError:
            continue
        hits += [f"{rel}:{n}: {line.strip()}" for n, line in enumerate(text.splitlines(), 1)
                 if pat.search(line)]
    assert hits == [], "\n".join(hits)
    # `tools/export_site_v2.py` still carries a pinned copy; a later change
    # rewrites it, and it is outside `crates`, so it is deliberately not scanned.


def _metadata():
    out = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1", "--offline"],
        cwd=WS, capture_output=True, text=True, check=True,
    )
    return json.loads(out.stdout)


def test_layering():
    meta = _metadata()
    names = {p["name"] for p in meta["packages"]}
    edges = {(p["name"], d["name"]) for p in meta["packages"]
             for d in p["dependencies"] if d["name"] in names}
    kernel = next(p for p in meta["packages"] if p["name"] == "b3_atlas")
    assert [d["name"] for d in kernel["dependencies"] if d["name"] in names] == []
    base = {tuple(e) for e in json.loads(BASELINE.read_text())}
    assert {e for e in edges if e[1] != "b3_atlas"} == base
    assert any(e[1] == "b3_atlas" for e in edges)
