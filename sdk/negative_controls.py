"""Requests that must stay refused, with the refusal code the shipped binary gives for each.

Each request is built on a surface the binary has today. The expected code is the one the
binary emits; `verify_sdk.py` fails if the binary ever answers differently.
"""
from __future__ import annotations

import copy
import json

PP_REQUEST = '''{"bands":[{"k":3,"ops":[[3,1,2,0,0],[3,1,0,0,0],[4,0],[4,1],[4,2],[2,1],[3,1,0,0,0],[3,1,2,0,1],[3,0,1,0,0],[3,1,0,0,0],[3,1,2,0,1],[4,0],[4,1],[2,1],[3,1,2,0,1],[0,0,1],[3,0,1,0,0],[3,1,0,0,0],[3,1,2,0,1],[1,1,1]],"points":[[false,0],[false,1],[true,0],[false,-1],[false,-2]],"threshold":81}],"exact_widths":true,"mode":"PhaseProduct","overflow":"grow","scratch_negation":false}'''
PTP_REQUEST = '''{"bands":[{"k":4,"ops":[[3,2,0,0,0],[3,1,3,0,0],[3,1,2,0,0],[2,2],[0,2,1],[3,2,1,0,0],[2,2],[4,0],[4,1],[4,2],[4,3],[2,2],[3,2,1,0,0],[3,2,3,1,2],[3,2,3,0,0],[3,1,0,0,1],[3,1,0,0,0],[0,1,1],[3,1,2,0,0],[0,2,1],[3,2,3,0,1],[3,2,3,0,0],[0,2,1],[3,2,1,1,0],[4,1],[4,2],[2,2],[3,2,1,0,0],[1,2,2],[3,1,2,0,2],[3,1,2,0,1],[0,2,2],[3,2,0,1,4],[3,2,0,0,0],[3,1,3,0,4],[3,1,3,1,0],[1,1,1],[3,1,0,1,4],[3,1,0,0,0],[0,2,1],[3,2,1,1,0],[4,1],[4,2],[0,2,1],[3,2,1,0,2],[3,2,1,0,1],[1,2,3],[0,1,1],[3,1,2,1,2],[3,1,2,0,0],[0,1,2],[3,1,0,0,1],[3,1,0,0,0],[3,2,3,0,3],[3,2,3,0,2],[0,2,2],[3,2,0,1,2],[3,2,0,0,0],[3,1,3,0,5],[3,1,3,0,4],[2,1],[4,1],[4,2],[2,1],[3,1,2,0,0],[1,1,3],[3,2,1,1,2],[3,2,0,1,0],[1,2,4],[3,1,3,1,4]],"points":[[false,0],[false,1],[false,-1],[true,0],[true,2],[true,-2],[false,2],[false,-2],[false,-4],[false,4]],"threshold":520}],"exact_widths":true,"mode":"PhaseTripleProduct","overflow":"grow","scratch_negation":false}'''


def _canon(obj: dict) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True).encode("utf-8")


def _leaf(form: str, **kw) -> dict:
    return dict({"schema": "forshor.phase-leaf/v1", "form": form}, **kw)


def _product(board: str, tweak: dict | None = None, leaf: dict | None = None, threshold: int | None = None) -> dict:
    req = json.loads(PP_REQUEST if board == "pp" else PTP_REQUEST)
    if threshold is not None:
        req["bands"][0]["threshold"] = threshold
    req.update(tweak or {})
    return {"board": board, "request": req, "submitted": {"submitted_phase_leaf": leaf} if leaf else {}}


def _compose(leaf: dict, **kw) -> dict:
    return dict({
        "board": "compose", "contract_version": 1, "leaf": leaf, "modules": {"m": "leaf"},
        "use": {"default": "m"}, "readout": "semiclassical", "sizes": [{"n": 128, "work": 427, "rounds": 8}],
    }, **kw)


def _tree(arity: int) -> list:
    return [2, 0, arity] + [1] * arity


def controls() -> list[tuple[str, bytes, str]]:
    """(id, canonical request bytes, expected refusal code)."""
    stale = _leaf("load_free_leaf_p", catalyst_bits=32, mixed_rounding=True, fresh_rng=False)
    over_share = _leaf("load_free_leaf_p", catalyst_bits=4, mixed_rounding=False, fresh_rng=True)
    hwp_measured = _leaf("hwp", r_cap=8, measured_uncompute=True)
    pp_k = json.loads(PP_REQUEST)["bands"][0]["k"]
    rows = [
        ("NEG-qft-semiclassical-exponent-params", {"board": "qft", "width": 32, "driver": "classic", "m": 16,
                                                    "readout": "semiclassical"}, "semiclassical_disallows_aqft_params"),
        ("NEG-compose-stale-rng-mixed-rounding", _compose(stale), "seed_not_fresh"),
        ("NEG-pp-stale-rng-mixed-rounding", _product("pp", leaf=stale), "seed_not_fresh"),
        ("NEG-ptp-stale-rng-mixed-rounding", _product("ptp", leaf=stale), "seed_not_fresh"),
        ("NEG-pp-rounding-loss-exceeds-share", _product("pp", leaf=over_share), "error_pool_exhausted"),
        ("NEG-compose-measured-uncompute-under-control", _compose(hwp_measured), "measure_under_control"),
        ("NEG-compose-measured-uncompute-hrs-comparator",
         _compose(hwp_measured, comparator={"kind": "hrs"}), "measure_under_control"),
        ("NEG-pp-shave-exact-widths-false", _product("pp", {"overflow": "shave", "exact_widths": False}), "shave_options"),
        ("NEG-pp-shave-uncovered", _product("pp", {"overflow": "shave"}, threshold=5000), "uncovered_shave"),
        ("NEG-ptp-shave-uncovered", _product("ptp", {"overflow": "shave"}, threshold=5000), "uncovered_shave"),
        ("NEG-pp-tree-wrong-arity", _product("pp", {"tree": _tree(3 * pp_k - 2)}), "tree"),
        ("NEG-ptp-squarer-circuit", _product("ptp", {"ptp_squarer_a2z": True}), "a2z_not_phase_triple_product"),
        ("NEG-ptp-squarer-circuit-with-sliced-add",
         _product("ptp", {"ptp_squarer_a2z": True, "sliced_add": True}), "a2z_not_phase_triple_product"),
        ("NEG-pp-ctrl-hwp-measured",
         _product("pp", {"controlled": True}, leaf=hwp_measured), "measure_under_control"),
        ("NEG-ptp-ctrl-hwp-measured",
         _product("ptp", {"controlled": True}, leaf=hwp_measured), "measure_under_control"),
        ("NEG-pp-ctrl-load-free-stale-rng",
         _product("pp", {"controlled": True}, leaf=stale), "seed_not_fresh"),
        ("NEG-ptp-ctrl-load-free-stale-rng",
         _product("ptp", {"controlled": True}, leaf=stale), "seed_not_fresh"),
        ("NEG-pp-takahashi-dirty-missing-variant",
         _product("pp", {"adder": "takahashi_dirty"}), "toffoli_variant_required"),
        ("NEG-full-windowed-anf-exhaustive-truth-table",
         {"board": "full", "submitted": {"submitted_modexp": {
             "schema": "forshor.windowed/v1", "n": 2048,
             "runs": [{"count": 14, "width": 27}, {"count": 143, "width": 26}],
             "lookup": {"anf": {"family": {"exhaustive_truth_table": {"target_table_sha256": "a" * 64}}}},
             "sites": {"u1": {"pinned": {"id": "native-u1u5-2049x2048x2106"}},
                       "u2": {"pinned": {"id": "native-u2-2106x2049"}},
                       "u5": {"pinned": {"id": "native-u1u5-2049x2048x2106"}}},
             "shifted_add": False, "readout": "semiclassical", "synthesis": "ross_selinger"
         }}}, "anf_n_dependent"),
        ("NEG-full-windowed-anf-selective-skip",
         {"board": "full", "submitted": {"submitted_modexp": {
             "schema": "forshor.windowed/v1", "n": 2048,
             "runs": [{"count": 14, "width": 27}, {"count": 143, "width": 26}],
             "lookup": {"anf": {"family": "selective_skip"}},
             "sites": {"u1": {"pinned": {"id": "native-u1u5-2049x2048x2106"}},
                       "u2": {"pinned": {"id": "native-u2-2106x2049"}},
                       "u5": {"pinned": {"id": "native-u1u5-2049x2048x2106"}}},
             "shifted_add": False, "readout": "semiclassical", "synthesis": "ross_selinger"
         }}}, "anf_n_dependent"),
    ]
    return [(cid, _canon(copy.deepcopy(obj)), code) for cid, obj, code in rows]
