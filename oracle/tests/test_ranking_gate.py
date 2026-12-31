"""Ranking gate: a lifted option prices, but ranks only when its Lean validator and build digest are recorded."""

import json
import subprocess


def _rules(fsbin):
    p = subprocess.run([fsbin, "rules", "--json"], capture_output=True, timeout=60)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    doc = json.loads(p.stdout.decode().strip().splitlines()[-1])
    assert doc["schema"] == "forshor.rules/v1"
    return {r["id"]: r for r in doc["rules"]}


def test_option_without_lean_lemma_prices_but_does_not_rank(fsbin):
    rows = _rules(fsbin)
    for key in ("split_step_compare", "quotient_stream"):
        row = rows[key]
        has_both = row.get("lean") is not None and row.get("s4_build_sha256") is not None
        assert row["rankable"] is has_both
        assert row["rankable"] is False
    for key in ("tap_merge", "leaf.hwp.measured_uncompute"):
        row = rows[key]
        assert row["rankable"] is True
        assert row.get("lean")
        assert row.get("s4_build_sha256")


def test_no_rankable_option_without_lean_lemma(fsbin):
    rows = _rules(fsbin)
    assert [
        r["id"]
        for r in rows.values()
        if r["rankable"] and (not r.get("lean") or not r.get("s4_build_sha256"))
    ] == []
