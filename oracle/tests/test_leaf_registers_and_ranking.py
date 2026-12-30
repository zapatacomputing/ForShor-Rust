"""What a product leaf's qubits are, and which leaves a board ranks.

* A catalytic-B2 leaf holds the product's own operand registers, the
  gradient slots it kicks on and the leaf circuit's peak. The registers are
  the request's operands (two of them on PhaseProduct, three on
  PhaseTripleProduct), not the 2048-bit board's.
* Adaptive B3 is priced as an ordinary ranked option wherever a circuit
  exists: its T is the exact expected count, rounded up once, and a board
  ranks it beside every other leaf. Where the pinned atlas cannot carry the
  design's sites the refusal stays, because that is a statement about the
  atlas's certified loss and not about ranking.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_leaf_registers_and_ranking.py -q
"""
import copy
import json
import os
import subprocess

import pytest

B3_T_NUM, B3_T_DEN = 114001, 100

BAND = {
    "k": 3,
    "ops": [[3, 1, 2, 0, 0], [3, 1, 0, 0, 0], [4, 0], [4, 1], [4, 2], [2, 1],
            [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [3, 0, 1, 0, 0], [3, 1, 0, 0, 0],
            [3, 1, 2, 0, 1], [4, 0], [4, 1], [2, 1], [3, 1, 2, 0, 1], [0, 0, 1],
            [3, 0, 1, 0, 0], [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [1, 1, 1]],
    "points": [[False, 0], [False, 1], [True, 0], [False, -1], [False, -2]],
    "threshold": 41,
}
PTP_BAND = {"threshold": 14, "k": 2,
            "points": [[False, 0], [True, 0], [False, 1], [False, -1]],
            "ops": [[4, 0], [4, 1], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0],
                    [3, 0, 1, 1, 0], [4, 0], [3, 0, 1, 0, 0]]}


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run([_bin(), "--clean"], input=json.dumps(req).encode(),
                       capture_output=True, timeout=900)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _request(board="pp", width=None, backend=None, overflow="grow"):
    band = copy.deepcopy(BAND if board == "pp" else PTP_BAND)
    mode = "PhaseProduct" if board == "pp" else "PhaseTripleProduct"
    req = {"board": board,
           "request": {"bands": [band], "exact_widths": True, "mode": mode,
                       "overflow": overflow, "scratch_negation": False}}
    if width:
        req["request"]["widths"] = [width] * (2 if board == "pp" else 3)
    if backend:
        req["submitted"] = {"submitted_primitive": {
            "schema": "forshor.primitive-selection/v1", "scope": board,
            "backend": backend}}
    return req


def _priced(reply):
    assert reply.get("ok"), f"refused: {reply.get('reason')} {str(reply)[:300]}"
    return reply["bill"]


# --------------------------------------------------- the leaf's own registers

@pytest.mark.parametrize("width", [128, 512, 2048])
def test_catalytic_b2_holds_the_requests_own_operands(width):
    """Q is the operands this request declares, never a fixed 2048-bit pair."""
    plain = _priced(_run(_request(width=width if width != 2048 else None)))
    b2 = _priced(_run(_request(width=width if width != 2048 else None,
                               backend="catalytic-b2")))
    slots = b2["attribution"]["bits"] - 3
    assert b2["Q"] >= 2 * width
    # The catalyst is the only register the kick adds beside the leaf's peak.
    assert plain["Q"] <= b2["Q"] <= plain["Q"] + slots + b2["attribution"]["bits"]
    assert b2["Q"] < 2 * 2048 or width == 2048


def test_catalytic_b2_qubits_grow_with_the_operands():
    small = _priced(_run(_request(width=128, backend="catalytic-b2")))["Q"]
    large = _priced(_run(_request(width=512, backend="catalytic-b2")))["Q"]
    board = _priced(_run(_request(backend="catalytic-b2")))["Q"]
    assert small < large < board


# ------------------------------------------------- adaptive B3 is a ranked option

@pytest.mark.parametrize("board", ["pp", "ptp"])
def test_adaptive_b3_is_ranked_on_the_product_boards(board):
    """No admission limit, and the board's own operands: a ranked result."""
    reply = _run(_request(board=board, backend="adaptive-b3"))
    bill = _priced(reply)
    assert reply["board_operands"] is True
    assert not [x for x in reply["resolved"]["admission_limits"] if "b3" in x.lower()]
    assert bill["T_kind"] == "expected"
    attr = bill["attribution"]
    assert attr["method"] == "adaptive-b3"
    sites = int(attr["sites"])
    assert int(attr["phase_T"]) == -(-sites * B3_T_NUM // B3_T_DEN)


def test_adaptive_b3_ranks_on_the_full_board_too():
    """Priced with no experiment flag wherever its atlas carries the sites."""
    with open(os.path.join(os.path.dirname(os.path.dirname(
            os.path.abspath(__file__))), "fixtures", "af_n2048.json")) as f:
        fixture = json.load(f)
    module = copy.deepcopy(fixture["modules"][fixture["use"]["default"]])
    module["overflow"] = "grow"
    prim = {"submitted_primitive": {"schema": "forshor.primitive-selection/v1",
                                    "scope": "pp", "backend": "adaptive-b3"}}
    ranked = _run({"board": "full", "request": module, "submitted": prim,
                   "delta": "2e-1"})
    bill = _priced(ranked)
    assert ranked["experiment"] is False
    assert ranked["resolved"]["admission_limits"] == []
    assert bill["T_kind"] == "expected"
    # Where the requested atlas cannot carry the sites the refusal is about the atlas.
    prim_sa = {"submitted_primitive": {"schema": "forshor.primitive-selection/v1",
                                       "scope": "pp", "backend": "adaptive-b3",
                                       "atlas": "standalone"}}
    tight = _run({"board": "full", "request": module, "submitted": prim_sa})
    assert tight["ok"] is False and tight["reason"] == "kick_b3_atlas"
    assert int(tight["kick_sites"]) > int(tight["atlas_max_sites"])
