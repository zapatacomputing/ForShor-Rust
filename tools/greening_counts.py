#!/usr/bin/env python3
"""Count the refused option pairs that can be lifted, from a compatibility map.

Every number comes from the map: no total is written into this file. A refused cell belongs to
one of the rules below. It is then sorted into exactly one bucket:

* second owner: it is also refused by `exclusive_primitive_leaf`, so the leaf rules own it;
* stays refused: it involves the squarer-circuit option, which is banned;
* liftable: everything else.

Usage: greening_counts.py [MAP.json] [--json]  (default: the map under tools/fixtures)
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

DEFAULT_MAP = str(Path(__file__).resolve().parent / "fixtures" / "after_compat_map.json")

# Input key (the map's `refusalClass`) -> descriptive category name.
CATEGORIES = {
    "R:aqft-synthesis": "aqft_role_synthesis",
    "R:leaf-full-only": "leaf_full_only",
    "R:leaf-ptp": "ptp_cma_leaf",
    "R:signed-product-ptp": "ptp_signed_product",
    "sliced_options": "sliced_scratch",
    "shave_tree_scope": "shave_tree_scope",
}
SQUARER_OPTION_KEY = "ptp_squarer_a2z"
SECOND_OWNER_CLASS = "exclusive_primitive_leaf"


def load(path) -> dict:
    return json.loads(Path(path).read_text(encoding="utf-8"))


def _refusal_classes(cell: dict) -> set[str]:
    found = {r["cls"] for layer in cell.get("layers", {}).values() for r in layer.get("refusals", [])}
    if cell.get("refusalClass"):
        found.add(cell["refusalClass"])
    return found


def derive(m: dict) -> dict:
    squarer = {o["id"] for o in m["options"] if o.get("set", {}).get(SQUARER_OPTION_KEY) is True}
    by_cat = {name: 0 for name in CATEGORIES.values()}
    liftable, squarer_cells, second_owner = [], [], []
    for cell in list(m["cells"]) + list(m.get("triples", [])):
        if cell.get("verdict") != "incompatible" or cell.get("refusalClass") not in CATEGORIES:
            continue
        if SECOND_OWNER_CLASS in _refusal_classes(cell):
            second_owner.append(cell["id"])
        elif squarer & set(cell["options"]):
            squarer_cells.append(cell["id"])
        else:
            liftable.append(cell["id"])
            by_cat[CATEGORIES[cell["refusalClass"]]] += 1
    assert sum(by_cat.values()) == len(liftable)
    return {
        "map_schema": m.get("schema"),
        "map_built_at": m.get("builtAt"),
        "refused_by_these_rules": len(liftable) + len(squarer_cells) + len(second_owner),
        "liftable": {"total": len(liftable), "by_category": by_cat, "cells": sorted(liftable)},
        "a2z_stay_refused": {"cells": sorted(squarer_cells)},
        "exclusive_primitive_leaf_to_second_owner": {"cells": sorted(second_owner)},
    }


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("Usage:")[0])
    ap.add_argument("map", nargs="?", default=DEFAULT_MAP)
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    r = derive(load(args.map))
    if args.json:
        print(json.dumps(r, indent=2, sort_keys=True))
        return 0
    print(f"refused by these rules: {r['refused_by_these_rules']}")
    print(f"liftable: {r['liftable']['total']}")
    for k, v in r["liftable"]["by_category"].items():
        print(f"  {k}: {v}")
    print(f"stay refused (squarer circuit): {len(r['a2z_stay_refused']['cells'])}")
    print(f"second owner (exclusive_primitive_leaf): {len(r['exclusive_primitive_leaf_to_second_owner']['cells'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
