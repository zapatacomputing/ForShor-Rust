#!/usr/bin/env python3
"""ForShor-Rust Standalone Python 3 Entrant SDK (`sdk/python/forshor_entrant.py`).

Pure stdlib only; generates canonical sorted-key RFC-8259 JSON requests
byte-identical to `sdk/c/forshor_entrant.c` and `sdk/rust/forshor_entrant.rs`
across all 15 retained ForShor-Rust boards.
"""
from __future__ import annotations

import json
import subprocess
import sys

sys.dont_write_bytecode = True


def canonical_json(obj: dict) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True)


def fixtures() -> list[tuple[str, dict]]:
    return [
        ("full", {
            "board": "full", "schema_version": "forshor/v1",
            "head": "ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3",
        }),
        ("pp", {
            "board": "pp", "schema_version": "forshor/v1",
            "head": "ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3",
        }),
        ("ptp", {
            "board": "ptp", "schema_version": "forshor/v1",
            "head": "da980ba765b9d0d680e49a10240df426cc31de4e",
        }),
        ("compose", {
            "board": "compose", "schema_version": "forshor/v1", "contract_version": 1,
            "modules": {"m": "leaf"}, "use": {"default": "m"}, "readout": "semiclassical",
            "sizes": [{"n": 128, "work": 427, "exponents": [10, 6]}],
        }),
        ("comp_plan_qft", {
            "board": "comp_plan", "schema_version": "forshor/v1",
            "action": "evaluate_qft_readout", "widths": [16], "measured": True, "claimed_assurance": "S5",
        }),
        ("comp_plan_f2", {
            "board": "comp_plan", "schema_version": "forshor/v1",
            "action": "verify_trace_cert",
            "trace": {
                "num_qubits": 3, "data_qubits": [0, 1], "ancilla_qubits": [2],
                "require_coherent_control": False, "claimed_assurance": "S5",
                "ops": [
                    {"op": "AND", "q0": 0, "q1": 1, "q2": 2},
                    {"op": "AND_DAGGER", "q0": 0, "q1": 1, "q2": 2},
                ],
            },
        }),
        ("substitute", {
            "board": "substitute", "schema_version": "forshor/v1", "contract_version": 1,
            "before": {
                "board": "compose", "contract_version": 1, "modules": {"m": "leaf"},
                "use": {"default": "m"}, "readout": "semiclassical",
                "sizes": [{"n": 128, "work": 427, "rounds": 16}],
            },
            "site": "step1", "name": "alt",
            "replacement": {"terminal": True, "leaf_method": "signed"},
        }),
        ("capabilities", {
            "board": "capabilities", "schema_version": "forshor/v1", "contract_version": 1,
        }),
        ("capabilities_v2", {
            "board": "capabilities_v2", "schema_version": "forshor/v1",
        }),
        ("qft", {
            "board": "qft", "schema_version": "forshor/v1", "width": 32,
            "driver": "classic", "m": 16, "readout": "coherent",
        }),
        ("iqft", {
            "board": "iqft", "schema_version": "forshor/v1", "rounds": 8,
            "iqft": {"cutoff": 2, "words": [{"d": 2, "negative": "t"}]},
        }),
        ("comparator", {
            "board": "comparator", "schema_version": "forshor/v1", "kind": "scratch",
            "n": 16, "work": 17, "rounds": 4,
        }),
        ("comparator_hrs", {
            "board": "comparator", "schema_version": "forshor/v1", "kind": "hrs",
            "n": 16, "work": 17, "rounds": 4, "claimed_assurance": "S5",
        }),
        ("reference", {
            "board": "reference", "schema_version": "forshor/v1",
            "modulus": 15, "base": 2, "h": 2,
        }),
        ("refine", {
            "board": "refine", "schema_version": "forshor/v1", "version": 1,
            "reference": {
                "modulus": 15, "h": 2,
                "bases": [{"base": 2, "width": 2, "invert": False}, {"base": 7, "width": 2, "invert": True}],
                "providers": {"step1": "literal", "step2": "literal", "step4": "literal", "step5": "literal"},
            },
        }),
        ("word", {
            "board": "word", "schema_version": "forshor/v1", "a": 1, "d": 3, "word": "T",
        }),
        ("cache_stats", {
            "board": "cache_stats", "schema_version": "forshor/v1",
        }),
    ]


def main(argv: list[str]) -> int:
    fxs = fixtures()
    if argv[:1] == ["--list"]:
        for name, _ in fxs:
            print(name)
        return 0
    if len(argv) >= 2 and argv[0] == "--fixture":
        for name, obj in fxs:
            if name == argv[1]:
                print(canonical_json(obj))
                return 0
        print(f"unknown fixture: {argv[1]}", file=sys.stderr)
        return 2
    payload = "".join(canonical_json(obj) + "\n" for _, obj in fxs)
    if len(argv) >= 2 and argv[0] == "--invoke":
        proc = subprocess.run([argv[1]], input=payload.encode("utf-8"))
        return proc.returncode
    sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
