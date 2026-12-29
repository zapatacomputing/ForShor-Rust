#!/usr/bin/env python3
"""Tests for `tools/check_pp_ptp_parity.py` and `tools/parity_cells.json`."""
from __future__ import annotations

import copy
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import check_pp_ptp_parity as parity  # noqa: E402
import export_site_v2 as exp  # noqa: E402


def _bin() -> Path:
    raw = os.environ.get("FORSHOR_BIN", "").strip()
    if not raw:
        raise unittest.SkipTest("set FORSHOR_BIN to the forshor binary")
    p = Path(raw).expanduser().resolve()
    if not p.is_file() or not os.access(p, os.X_OK):
        raise unittest.SkipTest(f"FORSHOR_BIN not executable: {p}")
    return p


def _cells() -> list[dict]:
    return json.loads(parity.DEFAULT_CELLS.read_text(encoding="utf-8"))


def test_cell_ids_are_public_clean():
    pat = re.compile(r"\b([BG" + r"L]\d+|T\d[a-z]?|P\d|wa" + r"ve)\b")
    for cell in _cells():
        cid = cell["id"]
        assert not pat.search(cid), f"internal token in cell id: {cid}"


def test_every_ok_cell_cites_oracle():
    for cell in _cells():
        exp_map = cell.get("expect") or {}
        any_ok = any(v.get("verdict") == "ok" for v in exp_map.values())
        if not any_ok:
            continue
        oracle = cell.get("oracle")
        assert isinstance(oracle, str) and "::" in oracle, f"{cell['id']} missing oracle node id"
        rel_file, func_name = oracle.split("::", 1)
        fpath = ROOT / rel_file
        assert fpath.is_file(), f"{cell['id']}: missing oracle file {rel_file}"
        text = fpath.read_text(encoding="utf-8")
        assert f"def {func_name}(" in text, f"{cell['id']}: missing {func_name} in {rel_file}"


def test_verdicts_equal_or_justified():
    b = _bin()
    ok, records, errors = parity.evaluate_cells(b, quiet=True)
    assert ok, "\n".join(errors)
    assert len(records) == 2 * len(_cells())


def test_existing_rows_unchanged():
    b = _bin()
    ok, records, errors = parity.evaluate_cells(b, quiet=True)
    assert ok, "\n".join(errors)
    by_pair = {(r["id"], r["board"]): r for r in records}
    pp_base = by_pair[("base", "pp")]
    ptp_base = by_pair[("base", "ptp")]
    assert pp_base["q"] == 4300
    assert abs(float(Fraction(pp_base["t_exact"])) - 14717009.822456302) < 1e-6
    assert ptp_base["q"] == 7578
    assert abs(float(Fraction(ptp_base["t_exact"])) - 98509215.03315397) < 1e-6


def test_ptp_tree_null_control():
    b = _bin()
    ptp_tmpl = json.loads((parity.DEFAULT_TEMPLATES / "ptp_submission.json").read_text(encoding="utf-8"))
    tree1 = copy.deepcopy(ptp_tmpl)
    tree1["request"]["tree"] = [1]
    r_plain, r_tree1 = parity.run_batch(b, [ptp_tmpl, tree1])
    assert r_plain.get("ok") is True and r_tree1.get("ok") is True
    assert r_tree1["product"]["calls"] == r_plain["product"]["calls"]
    assert r_tree1["bill"]["base_T"] == r_plain["bill"]["base_T"]
    assert r_tree1["bill"]["rotations"] == r_plain["bill"]["rotations"]


def test_parity_runs_at_bounds():
    b = _bin()
    pp_tmpl = json.loads((parity.DEFAULT_TEMPLATES / "pp_submission.json").read_text(encoding="utf-8"))
    ptp_tmpl = json.loads((parity.DEFAULT_TEMPLATES / "ptp_submission.json").read_text(encoding="utf-8"))
    base_cell = _cells()[0]
    docs = []
    for n in (128, 16384):
        docs.append(parity.build_submission(pp_tmpl, base_cell, "pp", n=n))
        docs.append(parity.build_submission(ptp_tmpl, base_cell, "ptp", n=n))
    replies = parity.run_batch(b, docs)
    for rep in replies:
        assert rep.get("ok") is True, rep.get("reason")
        assert int(rep["bill"]["Q"]) > 0


def test_unlanded_lemma_cell_is_unranked():
    b = _bin()
    rules = parity.load_rules(b)
    option_map = {
        "shave+gidney": "shave.adder.gidney",
        "controlled": "product.controlled",
        "leaf:uniform": "leaf.uniform",
    }
    cells_by_id = {c["id"]: c for c in _cells()}
    for cid, rid in option_map.items():
        row = rules[rid]
        assert row["rankable"] is False
        assert row.get("lean") is not None
        assert row.get("s4_build_sha256") is None
        assert cells_by_id[cid]["lean"] == row["lean"]


def test_export_reads_receipt_leaf_items():
    b = _bin()
    pp_tmpl = json.loads((parity.DEFAULT_TEMPLATES / "pp_submission.json").read_text(encoding="utf-8"))
    signed_doc = copy.deepcopy(pp_tmpl)
    signed_doc["submitted"] = {
        "submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "signed_product"}
    }
    r_base, r_signed = parity.run_batch(b, [pp_tmpl, signed_doc])
    assert r_base.get("ok") is True and r_signed.get("ok") is True
    bill = r_signed["bill"]
    assert "leaf_items" in bill and len(bill["leaf_items"]) == 1
    panel_leaf = exp._build_leaf_block(
        signed_doc["submitted"]["submitted_phase_leaf"],
        "pp",
        "1e-2",
        bill,
        base_t=float(r_base["bill"]["T"]),
        base_q=int(r_base["bill"]["Q"]),
    )
    assert panel_leaf["form"] == "signed_product"
    assert panel_leaf["params"]["shapes"] == [
        {"lx": 30, "lz": 30, "leaves": 625, "shellT": 14400, "boardT": 15104}
    ]


class ParityGateTests(unittest.TestCase):
    def test_all(self):
        test_cell_ids_are_public_clean()
        test_every_ok_cell_cites_oracle()
        test_verdicts_equal_or_justified()
        test_existing_rows_unchanged()
        test_ptp_tree_null_control()
        test_parity_runs_at_bounds()
        test_unlanded_lemma_cell_is_unranked()
        test_export_reads_receipt_leaf_items()


if __name__ == "__main__":
    unittest.main()
