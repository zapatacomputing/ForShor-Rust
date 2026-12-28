"""Canonical (A, B) board fixture pairs across ALL 15 ForShor-Rust boards for
`verify_boards.py` and `verify_sandbox_zero_lean.py`."""
from __future__ import annotations

import json
from pathlib import Path

STG = Path(__file__).resolve().parent.parent


def _load_catalog_direct_pairs() -> dict[str, tuple[dict, dict]]:
    cat = json.loads((STG / "data/catalog.json").read_text(encoding="utf-8"))
    out: dict[str, list[dict]] = {"pp": [], "ptp": [], "full": []}
    for row in cat:
        prices = row.get("prices") or {}
        for b in ("pp", "ptp", "full"):
            if b not in prices or len(out[b]) >= 2:
                continue
            req = dict(row["request"])
            if (row.get("methods") or {}).get("adder") == "sliced":
                req["sliced_add"] = True
            job: dict = {"board": b, "request": req, "submitted": dict(row.get("submitted") or {})}
            if b == "full":
                if row.get("parent"):
                    job["phaseProductEntry"] = row["parent"]
                else:
                    job["experiment"] = True
            else:
                job["submitted"] = {
                    k: v for k, v in job["submitted"].items()
                    if k in ("submitted_phase_leaf", "submitted_primitive")
                }
            if not out[b] or json.dumps(job, sort_keys=True) != json.dumps(out[b][0], sort_keys=True):
                out[b].append(job)
    return {b: (jobs[0], jobs[1]) for b, jobs in out.items()}


def all_15_board_pairs() -> list[tuple[str, str, dict, dict]]:
    """Return `(board_name, family, req_a, req_b)` for ALL 15 retained ForShor-Rust boards."""
    direct = _load_catalog_direct_pairs()
    return [
        # 1..3. Core ForShor.ai Challenges: full, pp, ptp
        ("full", "v1", direct["full"][0], direct["full"][1]),
        ("pp", "v1", direct["pp"][0], direct["pp"][1]),
        ("ptp", "v1", direct["ptp"][0], direct["ptp"][1]),
        # 4..8. Modular Composition & Capability Boards
        (
            "compose",
            "v1",
            {
                "board": "compose", "contract_version": 1, "modules": {"m": "leaf"},
                "use": {"default": "m"}, "readout": "semiclassical",
                "sizes": [{"n": 128, "work": 427, "exponents": [10, 6]}],
            },
            {
                "board": "compose", "contract_version": 1, "modules": {"m": "leaf"},
                "use": {"default": "m"}, "readout": "semiclassical",
                "sizes": [{"n": 128, "work": 427, "exponents": [8, 4]}],
            },
        ),
        (
            "comp_plan",
            "v1",
            {
                "board": "comp_plan", "action": "evaluate_qft_readout",
                "widths": [16], "measured": True, "claimed_assurance": "S5",
            },
            {
                "board": "comp_plan", "action": "evaluate_qft_readout",
                "widths": [32], "measured": True, "claimed_assurance": "S5",
            },
        ),
        (
            "substitute",
            "v1",
            {
                "board": "substitute", "contract_version": 1,
                "before": {
                    "board": "compose", "contract_version": 1, "modules": {"m": "leaf"},
                    "use": {"default": "m"}, "readout": "semiclassical",
                    "sizes": [{"n": 128, "work": 427, "rounds": 16}],
                },
                "site": "step1", "name": "alt",
                "replacement": {"terminal": True, "leaf_method": "signed"},
            },
            {
                "board": "substitute", "contract_version": 1,
                "before": {
                    "board": "compose", "contract_version": 1, "modules": {"m": "leaf"},
                    "use": {"default": "m"}, "readout": "semiclassical",
                    "sizes": [{"n": 128, "work": 427, "rounds": 20}],
                },
                "site": "step1", "name": "alt",
                "replacement": {"terminal": True, "leaf_method": "signed"},
            },
        ),
        (
            "capabilities",
            "v1",
            {"board": "capabilities", "contract_version": 1},
            {"board": "capabilities", "contract_version": 1, "site": "step1"},
        ),
        (
            "capabilities_v2",
            "v1",
            {"board": "capabilities_v2"},
            {"board": "capabilities_v2", "unknown_probe": 1},
        ),
        # 9..14. Standalone Fourier, Comparator, Reference, Refinement & Word Boards
        (
            "qft",
            "v1",
            {"board": "qft", "width": 32, "driver": "classic", "m": 16, "readout": "coherent"},
            {"board": "qft", "width": 32, "driver": "classic", "m": 20, "readout": "coherent"},
        ),
        (
            "iqft",
            "v1",
            {"board": "iqft", "rounds": 8, "iqft": {"cutoff": 2, "words": [{"d": 2, "negative": "t"}]}},
            {"board": "iqft", "rounds": 16, "iqft": {"cutoff": 2, "words": [{"d": 2, "negative": "t"}]}},
        ),
        (
            "comparator",
            "v1",
            {"board": "comparator", "kind": "scratch", "n": 16, "work": 17, "rounds": 4},
            {"board": "comparator", "kind": "scratch", "n": 20, "work": 21, "rounds": 4},
        ),
        (
            "reference",
            "v1",
            {"board": "reference", "modulus": 15, "base": 2, "h": 2},
            {"board": "reference", "modulus": 15, "base": 2, "h": 3},
        ),
        (
            "refine",
            "v1",
            {
                "board": "refine", "version": 1,
                "reference": {
                    "modulus": 15, "h": 2,
                    "bases": [{"base": 2, "width": 2, "invert": False}, {"base": 7, "width": 2, "invert": True}],
                    "providers": {"step1": "literal", "step2": "literal", "step4": "literal", "step5": "literal"},
                },
            },
            {
                "board": "refine", "version": 1,
                "reference": {
                    "modulus": 15, "h": 2,
                    "bases": [{"base": 2, "width": 2, "invert": False}, {"base": 11, "width": 2, "invert": True}],
                    "providers": {"step1": "literal", "step2": "literal", "step4": "literal", "step5": "literal"},
                },
            },
        ),
        (
            "word",
            "v1",
            {"board": "word", "a": 1, "d": 3, "word": "T"},
            {"board": "word", "a": 7, "d": 3, "word": "t"},
        ),
        # 15. Telemetry Board
        (
            "cache_stats",
            "telemetry",
            {"board": "cache_stats"},
            {"board": "cache_stats"},
        ),
    ]


# Backwards-compatible alias
all_19_board_pairs = all_15_board_pairs
