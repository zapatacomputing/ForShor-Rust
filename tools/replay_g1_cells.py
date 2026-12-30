#!/usr/bin/env python3
"""Replay the 27 per-role AQFT residual-rotation synthesis cells from `after_compat_map.json`
against the `forshor` binary (`FORSHOR_BIN` or `FORSHOR_V110_BIN`).
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

TOOLS = Path(__file__).resolve().parent
DEFAULT_MAP = TOOLS / "fixtures" / "after_compat_map.json"
DEFAULT_PP_ENTRY = "ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3"


def resolve_binary(explicit: str | None = None) -> Path:
    if explicit:
        return Path(explicit).resolve()
    for env_key in ("FORSHOR_BIN", "FORSHOR_V110_BIN"):
        val = os.environ.get(env_key)
        if val and Path(val).is_file():
            return Path(val).resolve()
    fallback = TOOLS.parent / "target" / "release" / "forshor"
    if fallback.is_file():
        return fallback
    raise FileNotFoundError("set FORSHOR_BIN or FORSHOR_V110_BIN to the forshor binary")


def g1_cells(map_path: Path = DEFAULT_MAP) -> list[dict]:
    data = json.loads(map_path.read_text(encoding="utf-8"))
    opts = {o["id"]: o for o in data["options"]}
    cells = []
    for cell in list(data["cells"]) + list(data.get("triples", [])):
        if cell.get("verdict") == "incompatible" and cell.get("refusalClass") == "R:aqft-synthesis":
            driver_map: dict[str, dict] = {}
            qft_map: dict[str, dict] = {}
            for oid in cell["options"]:
                for k, v in opts[oid]["set"].items():
                    if k.startswith("aqft."):
                        role = k.split(".", 1)[1]
                        choice, param = v[0], v[1]
                        driver_map[role] = {"choice": choice, ("m" if choice == "classic" else "t"): param}
                    elif k.startswith("rot."):
                        fam = k.split(".", 1)[1]
                        qft_map[fam] = {
                            "backend": "ross_selinger",
                            "target": "exact",
                            "rotation_backend": v,
                        }
            req = {
                "board": "full",
                "phaseProductEntry": DEFAULT_PP_ENTRY,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_aqft_driver": dict({"schema": "forshor.aqft-driver/v1"}, **driver_map),
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": qft_map,
                        },
                    },
                },
            }
            cells.append({"id": cell["id"], "request": req})
    return cells


def replay_cells(binary: Path, map_path: Path = DEFAULT_MAP) -> list[dict]:
    cells = g1_cells(map_path)
    payload = "".join(json.dumps(c["request"], separators=(",", ":")) + "\n" for c in cells).encode("utf-8")
    proc = subprocess.run([str(binary), "--clean"], input=payload, capture_output=True, check=True, timeout=120)
    lines = proc.stdout.decode("utf-8").splitlines()
    assert len(lines) == len(cells), f"expected {len(cells)} replies, got {len(lines)}"
    results = []
    for cell, line in zip(cells, lines):
        reply = json.loads(line)
        results.append({
            "id": cell["id"],
            "ok": reply.get("ok") is True,
            "bill": reply.get("bill"),
            "reason": reply.get("reason"),
        })
    return results


class ReplayG1CellsTests(unittest.TestCase):
    def test_g1_cells_admitted_by_binary(self) -> None:
        binary = resolve_binary()
        results = replay_cells(binary)
        self.assertEqual(len(results), 27)
        for r in results:
            self.assertTrue(r["ok"], f"cell {r['id']} failed: {r}")
            self.assertIsNotNone(r["bill"], f"cell {r['id']} missing bill")


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", default=None)
    ap.add_argument("--map", type=Path, default=DEFAULT_MAP)
    args = ap.parse_args(argv)
    results = replay_cells(resolve_binary(args.binary), args.map)
    admitted = sum(1 for r in results if r["ok"])
    print(json.dumps({"total": len(results), "admitted": admitted, "cells": results}, indent=2))
    return 0 if admitted == len(results) else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
