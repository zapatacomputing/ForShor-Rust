"""The load-free leaf, built gate by gate (``sim.loadfree``), and its site law.

Exhaustive at small catalyst widths: every constant, every control value, every
catalyst basis value for the site kick; every operand value and every catalyst
basis value for whole PP and PTP leaves.  The counts are measured from the op
lists.  The worst case over the constants is the candidate law of the built
circuit: these tests document it as evidence, pending a Lean theorem of the built
circuit's exact counts, and do not assert that the binary charges it.  The binary
charges the ruled law (``ruled_site_law``), which bounds the measurement.
"""

import json
import os

import pytest

from sim.loadfree import check_load_free_leaf, check_site, ruled_site_law, site_law


@pytest.mark.parametrize("b", [4, 5, 6, 7])
def test_load_free_leaf_circuit_measures_the_candidate_law(b):
    """Documents the candidate law (measured, not yet proved in Lean)."""
    worst = {"and": 0, "T": 0, "ancilla_peak": 0}
    for K in range(1 << b):
        m = check_site(K, b)
        assert m["and"] <= b - 3 and m["t_gates"] <= 2
        for key in worst:
            worst[key] = max(worst[key], m[key])
    law = site_law(b)
    assert worst["and"] == law["and"] == b - 3
    assert worst["T"] == law["T"] == 4 * (b - 3) + 2
    assert worst["ancilla_peak"] == law["transient"] == b - 3
    # the catalyst the circuit kicks against is the gradient's low b-3 wires
    assert law["resident"] == b - 3


@pytest.mark.parametrize("b", [4, 5, 6, 7, 32, 48, 64])
@pytest.mark.parametrize("mixed", [False, True])
def test_ruled_site_law_bounds_the_built_circuit(b, mixed):
    """The charged law never under-counts the measured circuit."""
    ruled, measured = ruled_site_law(b, mixed), site_law(b)
    for key in ("and", "T", "resident", "transient"):
        assert ruled[key] >= measured[key], (key, ruled, measured)


def test_load_free_site_worst_case_needs_an_odd_top_and_an_odd_low_constant():
    b = 6
    L = b - 3
    assert check_site((1 << L) + 1, b)["T"] == 4 * L + 2          # Klo odd, Ktop odd
    assert check_site(1 << L, b)["T"] == 4 * (L - 1) + 2           # Klo even: no AND at position 0
    assert check_site(1, b)["T"] == 4 * L + 1                      # Ktop = 0: only the carry-out T


@pytest.mark.parametrize("widths,b,turn", [((2, 2), 4, 5), ((2, 3), 5, 11), ((3, 2), 6, 37),
                                           ((3, 3), 5, 19), ((2, 2, 2), 5, 7), ((2, 3, 2), 6, 45)])
def test_load_free_leaf_is_the_product_leaf_with_site_kicks(widths, b, turn):
    m = check_load_free_leaf(widths, b, turn)
    law = site_law(b)
    sites = sum(widths) - (2 if len(widths) == 3 else 0)
    assert m["sites"] == sites
    assert m["kick"]["and"] <= sites * law["and"]
    assert m["kick"]["T"] <= sites * law["T"]
    # the kicks hold their b-3 carries one site at a time
    assert m["kick"]["ancilla_peak"] == law["transient"]
    assert m["resident"] == law["resident"]
    # on top of the product register(s) held while the sites run
    held = sum(widths) + (widths[0] + widths[1] if len(widths) == 3 else 0)
    assert m["ancilla_peak"] >= held + law["transient"]


# ------------------------------------------------------------------ the binary

FIX = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "fixtures")


def _starter(board):
    with open(os.path.join(FIX, f"{board}_n2048.json")) as f:
        return json.load(f)


@pytest.mark.parametrize("board", ["pp", "ptp"])
@pytest.mark.parametrize("b,mixed", [(32, False), (48, False), (32, True), (48, True)])
def test_load_free_board_prices_the_ruled_site_law(price, board, b, mixed):
    """Every leaf rotation becomes one site: T and Q move by the ruled law, and only by it."""
    leaf = {"schema": "forshor.phase-leaf/v1", "form": "load_free_leaf_p", "catalyst_bits": b,
            "mixed_rounding": mixed, "fresh_rng": True}
    reply = price({"board": board, "request": _starter(board), "submitted": {"submitted_phase_leaf": leaf}})
    assert reply.get("ok") is not False, reply
    bill = reply["bill"]
    product, ev = bill["attribution"]["product"], bill["attribution"]["leaf"]
    law = ruled_site_law(b, mixed)
    sites = int(product["rotations"])
    assert int(ev["sites"]) == sites
    assert (ev["kick_ands_per_site"], ev["t_per_site"]) == (law["and"], law["T"])
    assert int(ev["phase_T"]) == sites * law["T"]
    # the product's arithmetic, the kicks, and the catalyst preparation's one T
    assert int(bill["base_T"]) == int(product["base_T"]) + sites * law["T"] + 1
    # the catalyst's b-3 rotations are the only rotations left
    assert int(bill["rotations"]) == b - 3
    # the catalyst wires stay resident; the carries are live while a site runs
    assert bill["Q"] == product["Q"] + law["resident"] + law["transient"]
