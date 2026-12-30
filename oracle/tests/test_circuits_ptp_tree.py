"""PhaseTripleProduct band walk and explicit-root tree, built and measured.

The circuit (``sim.ptp_tree``) is checked on random and edge inputs (phase equals
x*y*z, operands restored, ancillas clean), then its T, rotations and peak live
qubits are compared with what the binary charges for the same request.  An explicit
node hands each child only its point's exact width; a child below the threshold is
then a leaf at that width, where the band walk would recurse at the common width.
"""

import copy
import json
import os
import subprocess

import pytest

from sim.ptp_tree import band_widths, check_tree

HERE = os.path.dirname(os.path.abspath(__file__))

K2 = {"k": 2, "points": [[False, 0], [True, 0], [False, 1], [False, -1]],
      "ops": [[4, 0], [4, 1], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0], [3, 0, 1, 1, 0],
              [4, 0], [3, 0, 1, 0, 0]]}

TREES = {"bands": None, "unit": [1], "root_bands": [2, 0, 4, 1, 1, 1, 1],
         "root_leaves": [2, 0, 4, 0, 0, 0, 0]}


def _band(threshold):
    return dict(copy.deepcopy(K2), threshold=threshold)


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _bill(request):
    doc = {"board": "ptp", "request": request, "submitted": {}}
    p = subprocess.run([_bin(), "--clean"], input=json.dumps(doc).encode(),
                       capture_output=True, timeout=600)
    reply = json.loads(p.stdout.decode().strip().splitlines()[-1])
    assert reply["ok"] is True, reply.get("reason")
    return reply["bill"]


@pytest.mark.parametrize(
    "w,threshold",
    [(8, 8), (12, 7), (16, 8), (16, 10), (20, 11), (128, 66)],
)
@pytest.mark.parametrize("name", list(TREES))
def test_tree_circuit_is_what_the_binary_charges(w, threshold, name):
    band = _band(threshold)
    tree = TREES[name]
    measured = check_tree(band, w, tree if tree != [1] else None, cases=2 if w >= 128 else 12)
    if w < 128:
        assert measured["T"] > 0 and measured["rotations"] > 0 and measured["peak"] > 0
        return
    req = {"mode": "PhaseTripleProduct", "bands": [band], "widths": [w, w, w]}
    if tree is not None:
        req["tree"] = tree
    bill = _bill(req)
    assert int(bill["base_T"]) == measured["T"]
    assert int(bill["rotations"]) == measured["rotations"]
    assert bill["Q"] == measured["peak"]


def test_explicit_children_below_threshold_are_leaves():
    """w = 16, threshold 10: the common width is 10 (the band walk recurses), the
    explicit node's points 0 and infinity are 9 and 8 bits wide (leaves).  Those
    leaves hold more than the deeper recursion does: Q rises, T and rotations fall."""
    band = _band(10)
    limb, top, common, points, _ = band_widths(band, 16)
    assert (common, points) == (10, [9, 8, 10, 10])
    walk = check_tree(band, 16, None, cases=4)
    root = check_tree(band, 16, [2, 0, 4, 1, 1, 1, 1], cases=4)
    assert root["peak"] > walk["peak"]
    assert root["T"] < walk["T"] and root["rotations"] < walk["rotations"]


def test_board_explicit_root_accounting():
    """The starter PTP band at 2048: every point is 512..519 bits wide, below the
    520 threshold, so the explicit root's ten children are leaves; the band walk's
    children sit at the common width 520 and recurse to 138-bit leaves.  Q is the
    operands, the root's growth and the widest leaf's workspace (the measured
    triple-leaf law), and every leaf charges 3n - 2 rotations."""
    with open(os.path.join(os.path.dirname(HERE), "fixtures", "ptp_n2048.json")) as f:
        band = json.load(f)["bands"][0]
    limb, top, common, points, _ = band_widths(band, 2048)
    assert all(p < band["threshold"] <= common for p in points)
    def need(n):  # (x+y) + (x+y+z) + 2 max(x+y, z), the measured triple-leaf law
        return 2 * n + 3 * n + 2 * max(2 * n, n)
    k = band["k"]
    req = {"mode": "PhaseTripleProduct", "exact_widths": True, "overflow": "grow",
           "scratch_negation": False, "bands": [band],
           "tree": [2, 0, 3 * k - 2] + [1] * (3 * k - 2)}
    bill = _bill(req)
    assert bill["Q"] == 3 * 2048 + 3 * (k * common - 2048) + max(need(p) for p in points)
    assert int(bill["rotations"]) == sum(3 * p - 2 for p in points)
    assert int(bill["leaves"]) == len(points)
