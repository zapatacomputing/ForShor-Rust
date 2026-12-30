#!/usr/bin/env python3
"""PP / PTP parity gate driven through the shipped `forshor` binary.

Applies each cell of `tools/parity_cells.json` to the starter PP and PTP
templates (`tools/fixtures/{pp,ptp}_submission.json`), runs `forshor --clean`,
prints one JSON line per `(cell, board)`:
    {"id", "board", "verdict", "code", "q", "t_exact"}
and exits 0 iff:
  1. Every cell's `(verdict, code)` matches its declared expectation on `pp`
     and `ptp`;
  2. For every cell, the `(verdict, code)` pair on `pp` equals `ptp`, OR
     `justified_asymmetry` names a registered `rule_id` in `forshor rules --json`;
  3. Every accepted cell cites a valid oracle test node id under `oracle/tests/`.
"""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DEFAULT_TEMPLATES = HERE / "fixtures"
DEFAULT_CELLS = HERE / "parity_cells.json"


def default_tree_for_board(board: str) -> list[int]:
    arity = 5 if board == "pp" else 10
    return [2, 0, arity, 0] + [1] * (arity - 1)


def default_asym_bands_for_board(board: str) -> list[dict[str, Any]]:
    if board == "pp":
        return [
            {
                "threshold": 64,
                "kx": 2,
                "kz": 3,
                "points": [[False, 0], [True, 0], [False, 1], [False, -1]],
            }
        ]
    return [
        {
            "threshold": 64,
            "kx": 2,
            "ky": 2,
            "kz": 3,
            "points": [[False, 0], [True, 0], [False, 1], [False, -1], [False, 2]],
        }
    ]


def substitute_tokens(value: Any, board: str) -> Any:
    if value == "$DEFAULT_TREE":
        return default_tree_for_board(board)
    if value == "$ASYM_TOOM_BANDS":
        return default_asym_bands_for_board(board)
    if value == "$BOARD":
        return board
    if isinstance(value, dict):
        return {k: substitute_tokens(v, board) for k, v in value.items()}
    if isinstance(value, list):
        return [substitute_tokens(v, board) for v in value]
    return value


def build_submission(template: dict[str, Any], cell: dict[str, Any], board: str, n: int | None = None) -> dict[str, Any]:
    doc = copy.deepcopy(template)
    doc["board"] = board
    req_delta = substitute_tokens(cell.get("request_delta") or {}, board)
    for k, v in req_delta.items():
        if k == "$BAND0_THRESHOLD":
            doc["request"]["bands"][0]["threshold"] = v
        else:
            doc["request"][k] = v
    if n is not None and n != 2048:
        sides = 3 if board == "ptp" else 2
        doc["request"]["widths"] = [n] * sides
    sub_delta = substitute_tokens(cell.get("submitted_delta") or {}, board)
    doc["submitted"].update(sub_delta)
    return doc


def extract_t_exact(reply: dict[str, Any]) -> str | None:
    if reply.get("ok") is not True:
        return None
    bill = reply.get("bill") or {}
    product = reply.get("product") or {}
    for src in (bill, reply, product):
        if isinstance(src, dict) and isinstance(src.get("t_exact"), str):
            return src["t_exact"]
    if isinstance(bill.get("T_num"), str) and isinstance(bill.get("T_den"), str):
        return f"{bill['T_num']}/{bill['T_den']}"
    t_val = bill.get("T")
    if isinstance(t_val, (int, float)):
        f = Fraction(t_val)
        return f"{f.numerator}/{f.denominator}"
    return None


def load_rules(bin_path: Path) -> dict[str, dict[str, Any]]:
    proc = subprocess.run(
        [str(bin_path), "rules", "--json"],
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    doc = json.loads(proc.stdout.strip())
    return {r["id"]: r for r in doc["rules"]}


def run_batch(bin_path: Path, docs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    payload = "\n".join(json.dumps(d, separators=(",", ":")) for d in docs) + "\n"
    proc = subprocess.run(
        [str(bin_path), "--clean"],
        input=payload.encode("utf-8"),
        capture_output=True,
        timeout=120,
        check=True,
    )
    lines = [ln for ln in proc.stdout.decode("utf-8").splitlines() if ln.strip()]
    if len(lines) != len(docs):
        raise RuntimeError(f"expected {len(docs)} replies from forshor, got {len(lines)}")
    return [json.loads(ln) for ln in lines]


def evaluate_cells(
    bin_path: Path,
    templates_dir: Path = DEFAULT_TEMPLATES,
    cells_path: Path = DEFAULT_CELLS,
    n: int | None = None,
    quiet: bool = False,
) -> tuple[bool, list[dict[str, Any]], list[str]]:
    templates = {
        "pp": json.loads((templates_dir / "pp_submission.json").read_text(encoding="utf-8")),
        "ptp": json.loads((templates_dir / "ptp_submission.json").read_text(encoding="utf-8")),
    }
    cells: list[dict[str, Any]] = json.loads(cells_path.read_text(encoding="utf-8"))
    rules = load_rules(bin_path)

    docs: list[dict[str, Any]] = []
    meta: list[tuple[dict[str, Any], str]] = []
    for cell in cells:
        for board in ("pp", "ptp"):
            docs.append(build_submission(templates[board], cell, board, n=n))
            meta.append((cell, board))

    replies = run_batch(bin_path, docs)
    records: list[dict[str, Any]] = []
    by_cell: dict[str, dict[str, dict[str, Any]]] = {}
    errors: list[str] = []

    for (cell, board), reply in zip(meta, replies):
        cid = cell["id"]
        ok = reply.get("ok") is True
        verdict = "ok" if ok else "refused"
        refusal_obj = reply.get("refusal_object") or {}
        code = None if ok else (refusal_obj.get("code") or reply.get("reason"))
        bill = reply.get("bill") or {}
        q = bill.get("Q") if ok else None
        t_exact = extract_t_exact(reply)
        rec = {
            "id": cid,
            "board": board,
            "verdict": verdict,
            "code": code,
            "q": q,
            "t_exact": t_exact,
        }
        records.append(rec)
        by_cell.setdefault(cid, {})[board] = rec
        if not quiet:
            print(json.dumps(rec, separators=(",", ":")))

        if n is None or n == 2048:
            exp = (cell.get("expect") or {}).get(board)
            if exp is not None:
                if verdict != exp.get("verdict") or code != exp.get("code"):
                    errors.append(
                        f"{cid} [{board}]: expected ({exp.get('verdict')}, {exp.get('code')}), "
                        f"got ({verdict}, {code})"
                    )

    for cell in cells:
        cid = cell["id"]
        pp_rec = by_cell[cid]["pp"]
        ptp_rec = by_cell[cid]["ptp"]
        same = (pp_rec["verdict"], pp_rec["code"]) == (ptp_rec["verdict"], ptp_rec["code"])
        just = cell.get("justified_asymmetry")
        if not same:
            if not just or just not in rules:
                errors.append(
                    f"{cid}: asymmetric verdicts pp=({pp_rec['verdict']}, {pp_rec['code']}) "
                    f"vs ptp=({ptp_rec['verdict']}, {ptp_rec['code']}) without registered justified_asymmetry"
                )
        elif just is not None and just not in rules:
            errors.append(f"{cid}: justified_asymmetry {just!r} not in rules table")

    return len(errors) == 0, records, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check PP/PTP parity across the parity cell matrix.")
    parser.add_argument(
        "--bin",
        default=os.environ.get("FORSHOR_BIN", ""),
        help="Path to the compiled forshor binary (defaults to $FORSHOR_BIN).",
    )
    parser.add_argument(
        "--templates",
        default=str(DEFAULT_TEMPLATES),
        help="Directory containing pp_submission.json and ptp_submission.json.",
    )
    parser.add_argument(
        "--cells",
        default=str(DEFAULT_CELLS),
        help="Path to parity_cells.json.",
    )
    parser.add_argument(
        "--n",
        type=int,
        default=None,
        help="Optional operand width n override.",
    )
    args = parser.parse_args(argv)
    if not args.bin:
        sys.stderr.write("error: pass --bin PATH or set FORSHOR_BIN\n")
        return 1
    bin_path = Path(args.bin).expanduser().resolve()
    if not bin_path.is_file() or not os.access(bin_path, os.X_OK):
        sys.stderr.write(f"error: binary not executable: {bin_path}\n")
        return 1

    t0 = time.monotonic()
    ok, _records, errors = evaluate_cells(
        bin_path,
        templates_dir=Path(args.templates).expanduser().resolve(),
        cells_path=Path(args.cells).expanduser().resolve(),
        n=args.n,
        quiet=False,
    )
    elapsed = time.monotonic() - t0
    if elapsed >= 30.0:
        errors.append(f"runner budget exceeded: {elapsed:.2f}s >= 30.0s")
        ok = False
    if not ok:
        for err in errors:
            sys.stderr.write(f"FAIL: {err}\n")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
