"""The ancilla-free (shave) term under each adder, checked on every input and
both values of the borrowed carry bit, then counted; and the binary's shave
route charged by the same law."""

import copy
import itertools
import json
import os
import subprocess

import pytest

from sim.rsim import Circ, bits, twos, value
from sim.shave import TERMS, signed_leaf_node, signed_leaf_node_cost, term_cost


@pytest.mark.parametrize("a,adder", [(a, ad) for a in range(1, 6) for ad in TERMS])
def test_shave_term(a, adder):
    depart, ret = TERMS[adder]
    C = Circ()
    A = C.alloc(a)
    B = C.alloc(a)
    cin = C.alloc(1)[0]
    C.inputs_done()
    depart(C, A, B, cin, 1)
    middle = C.mark()
    ret(C, A, B, cin)
    full = C.ops
    for X, Y, c in itertools.product(range(1 << a), range(1 << a), (0, 1)):
        init = dict(zip(A, bits(X, a)))
        init.update(zip(B, bits(Y, a)))
        init[cin] = c
        st, phase = C.run(init)
        assert (value(st, A), value(st, B), st[cin]) == (X, Y, c), "not restored"
        assert phase == int(X + Y + c >= 1 << a), "carry-out tap"
        assert len(st) == 2 * a + 1, "ancilla leaked"
        # The departure alone leaves the sum for the child.
        C.ops = full[:middle]
        st, _ = C.run(init)
        assert value(st, B) == (X + Y + c) % (1 << a)
        assert (value(st, A), st[cin]) == (X, c)
        C.ops = full
    c = C.counts()
    assert (c["toffoli"], c["and"], c["ancilla_peak"]) == term_cost(a, adder)
    assert c["rotations"] == 1


@pytest.mark.parametrize("a,c,cz,adder",
                         [(a, c, c, ad) for a in range(2, 5) for c in range(1, a + 1)
                          for ad in TERMS]
                         + [(4, 3, 2, ad) for ad in TERMS] + [(4, 1, 3, ad) for ad in TERMS])
def test_shave_signed_leaf_circuit(a, c, cz, adder):
    """The shave node whose child leaf is the signed_product shell, built gate by
    gate, checked on every input and both borrowed-bit values, then counted.

    The phase is the node's own carry tap plus the shell's product of the two
    residues (square, and rectangular with ``cz != c``), the operands come back,
    and the measured T, rotations and ancilla peak are the one-walk law
    (`signed_leaf_node_cost`): the shell's 16*c*cz T and c+cz rotations beside
    the node's adders, with ONE peak (max, never a sum)."""
    C, A, B, cin = signed_leaf_node(a, c, adder, cz=cz)
    for X, Y, borrowed in itertools.product(range(1 << a), range(1 << a), (0, 1)):
        init = dict(zip(A, bits(X, a)))
        init.update(zip(B, bits(Y, a)))
        init[cin] = borrowed
        st, phase = C.run(init)
        assert (value(st, A), value(st, B), st[cin]) == (X, Y, borrowed), "not restored"
        assert len(st) == 2 * a + 1, "ancilla leaked"
        carry = int(X + Y + borrowed >= 1 << a)
        departed = (X + Y + borrowed) % (1 << a)
        want = carry + twos(X & ((1 << c) - 1), c) * twos(departed & ((1 << cz) - 1), cz)
        assert phase == want, (a, c, cz, adder, X, Y, borrowed, phase, want)
    counted = C.counts()
    assert (counted["T"], counted["rotations"], counted["ancilla_peak"]) == \
        signed_leaf_node_cost(a, c, adder, cz=cz)


HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run([_bin(), "--clean"], input=json.dumps(req).encode(),
                       capture_output=True, timeout=600)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _af_module():
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        req = json.load(f)
    return req, req["modules"][req["use"]["default"]]


@pytest.mark.parametrize("options", [{}, {"tap_merge": True}, {"external_borrow": True},
                                     {"kick_form": "b2u"}])
def test_pp_shave_follows_the_adder_law(options):
    _, module = _af_module()
    bills = {}
    for adder in TERMS:
        request = dict(copy.deepcopy(module), adder=adder, **options)
        reply = _run({"board": "pp", "request": request})
        assert reply["ok"] is True, reply.get("reason")
        bills[adder] = reply["bill"]
    cu, gi = bills["cuccaro"], bills["gidney"]
    # Per term: Cuccaro 4a-2 Toffoli, Gidney 2a-1 ANDs; everything else equal.
    adder_and = int(gi["counts"]["and"]) - int(cu["counts"]["and"])
    assert adder_and > 0
    assert int(cu["counts"]["toffoli"]) - int(gi["counts"]["toffoli"]) == 2 * adder_and
    assert int(cu["counts"]["rotation"]) == int(gi["counts"]["rotation"])
    # The widest Gidney term holds its carries while it runs; Cuccaro holds none.
    widest = max(b["threshold"] for b in module["bands"])
    assert cu["Q"] < gi["Q"] <= cu["Q"] + 2 * 2348
    assert gi["Q"] - cu["Q"] > widest


def test_full_shave_follows_the_adder_law():
    _, module = _af_module()
    bills = {}
    for adder in TERMS:
        reply = _run({"board": "full", "experiment": True,
                      "request": dict(copy.deepcopy(module), adder=adder)})
        assert reply["ok"] is True, reply.get("reason")
        bills[adder] = reply["bill"]
    cu, gi = bills["cuccaro"], bills["gidney"]
    assert gi["T"] < cu["T"]
    # The template's widest Gidney add (4398 bits) holds 4397 carries.
    assert gi["Q"] - cu["Q"] >= 4397 - 3


def test_compose_ancilla_free_step_follows_the_adder_law():
    req, _ = _af_module()
    parts = {}
    q = {}
    for adder in TERMS:
        r = copy.deepcopy(req)
        r["modules"][r["use"]["default"]]["adder"] = adder
        reply = _run(r)
        inst = reply["evaluations"][0]["instances"][0]
        parts[adder] = {p["role"]: p for p in inst["ledger"]["parts"]}
        q[adder] = inst["Q_live"]
    cu, gi = parts["cuccaro"]["step4"], parts["gidney"]["step4"]
    assert int(gi["base_T"]) < int(cu["base_T"])
    assert int(cu["phase_extra"]) == 0 < int(gi["phase_extra"])
    assert q["gidney"] > q["cuccaro"]


def test_shave_with_sliced_add_is_priced_and_matches_rsim():
    _, module = _af_module()
    plain = _run({"board": "pp", "request": copy.deepcopy(module)})
    sliced = _run({"board": "pp", "request": dict(copy.deepcopy(module), sliced_add=True)})
    assert plain["ok"] is True and sliced["ok"] is True
    assert sliced["bill"] == plain["bill"]


def test_contradictory_combination_keeps_its_own_code():
    _, module = _af_module()
    bad = dict(copy.deepcopy(module), tap_merge=True, u4_merge=False)
    reply = _run({"board": "pp", "request": bad})
    assert reply["ok"] is False
    assert reply["reason"] != "shave_options"
