"""Leaves, primitives and their refusals are sized at the run's delta, and two
kick circuits that differ only in their rounding share differ only by its width.

* A uniform (catalytic B2) leaf at a delta with no pinned preparation words is
  charged its Ross-Selinger preparation allowance rounded up once, so the bill
  is a whole T count with a circuit record.
* The sliced adder beside a full-board primitive (on the reference run or the
  HRS-PP-hybrid) prices the primitive at the run's delta: B2's width follows the pool, and B3 is priced wherever its atlas
  fits (and refused, with the run's figures, where it does not).
* A full-board B3 refusal names the whole run's probe sites, not the product's.
* The ancilla-free cma leaf is the B2r kick walk at the leaf's claim: at the
  kick form's own share (1/400) the two are the same circuit; each finer
  gradient bit adds one catalyst qubit and one live carry.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_run_delta_sizing.py -q
"""
import copy
import json
import math
import os
import subprocess
from fractions import Fraction

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")
B3_ALLOWANCE = 225_000_000_000
PI_UP = Fraction(314159265358979323846264338328, 10 ** 29)


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run([_bin(), "--clean"], input=json.dumps(req).encode(), capture_output=True, timeout=900)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _module(overflow, **extra):
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        req = json.load(f)
    return dict(copy.deepcopy(req["modules"][req["use"]["default"]]), overflow=overflow, **extra)


def _prim(backend, scope="pp"):
    return {"submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": scope, "backend": backend}}


UNIFORM = {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "uniform"}}


def _cma(claim):
    return {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "cma", "max_error": claim}}


def _req(board, request, submitted=None, delta=None):
    req = {"board": board, "request": request}
    if board == "full":
        req["experiment"] = True
    if submitted:
        req["submitted"] = submitted
    if delta:
        req["delta"] = delta
    return req


def _bill(reply):
    assert reply.get("ok") is True, (reply.get("reason"), reply.get("detail"))
    return reply["bill"]


def _max_sites(delta):
    return math.ceil(B3_ALLOWANCE * Fraction(delta)) - 1


# ----------------------------------------------------------------- the uniform leaf off the pinned deltas

@pytest.mark.parametrize("delta", ["5e-2", "2e-1"])
def test_uniform_leaf_without_pinned_words_is_a_whole_count(delta):
    """On a grow tree the leaf's preparation has no pinned words at these deltas: its allowance is
    charged as a whole count. (On an ancilla-free walk the leaf is the B2u kick form, whose
    preparation is the walk's own; see `test_uniform_leaf_on_a_shave_walk_is_its_b2u_kick`.)"""
    reply = _run(_req("pp", _module("grow"), UNIFORM, delta))
    bill = _bill(reply)
    attr = bill["attribution"]
    assert isinstance(attr["prep_T"], int) and "rounded up" in attr["preparation"]
    assert bill["T"] == attr["arithmetic_T"] + attr["phase_T"] + attr["prep_T"]
    assert reply["circuit_ir_check"]["ok"] is True
    # a larger budget never costs more
    assert bill["T"] <= _bill(_run(_req("pp", _module("grow"), UNIFORM, "1e-2")))["T"]


@pytest.mark.parametrize("delta", ["5e-2", "2e-1", "1e-6"])
def test_uniform_leaf_on_a_shave_walk_is_its_b2u_kick(delta):
    """The leaf spelling of catalytic B2 selects the same B2u kick walk, at any delta."""
    leafed = _bill(_run(_req("pp", _module("shave"), UNIFORM, delta)))
    kicked = _bill(_run(_req("pp", _module("shave", kick_form="b2u"), None, delta)))
    assert (leafed["Q"], leafed["T"]) == (kicked["Q"], kicked["T"])
    assert leafed["kick"]["form"] == "b2u"
    at_default = _bill(_run(_req("pp", _module("shave"), UNIFORM, "1e-2")))["T"]
    # A looser budget never costs more; a tighter one never costs less.
    assert (leafed["T"] <= at_default) == (Fraction(delta) >= Fraction("1e-2"))


# ----------------------------------------------------------------- the sliced adder beside a full-board primitive

HYBRID = {"submitted_readout": "semiclassical", "submitted_comparator": "HRS-PP-hybrid"}


@pytest.mark.parametrize("delta", ["1e-2", "1e-6"])
@pytest.mark.parametrize("leaf", ["uniform", "cma"])
def test_sliced_adder_beside_a_pool_dividing_leaf(delta, leaf):
    """The uniform and cma leaves price rotations the sliced adder does not touch: the slicing saves its adds once and
    the leaf's sites, width and qubits are unchanged; the uniform leaf is catalytic B2's circuit, sliced or not."""
    sub = UNIFORM if leaf == "uniform" else _cma("1e-7")
    plain = _bill(_run(_req("full", _module("grow"), sub, delta)))
    sliced = _bill(_run(_req("full", _module("grow", sliced_add=True), sub, delta)))
    saved = [_bill(_run(_req("full", _module("grow", sliced_add=s), _prim("catalytic-b2"), delta)))["T"] for s in (False, True)]
    assert sliced["Q"] == plain["Q"]
    assert plain["T"] - sliced["T"] == pytest.approx(saved[0] - saved[1], abs=1)
    if leaf == "uniform":
        assert sliced["T"] == pytest.approx(saved[1], abs=1)


@pytest.mark.parametrize("delta", ["3e-4", "1e-6", "2e-1"])
@pytest.mark.parametrize("comparator", ["reference", "hybrid"])
def test_sliced_b2_is_sized_at_the_runs_delta(delta, comparator):
    extra = HYBRID if comparator == "hybrid" else {}
    b2 = lambda: {**extra, **_prim("catalytic-b2")}  # noqa: E731
    plain = _bill(_run(_req("full", _module("grow"), b2(), delta)))
    sliced = _bill(_run(_req("full", _module("grow", sliced_add=True), b2(), delta)))
    if comparator == "reference":
        assert sliced["attribution"]["B2"]["b"] == plain["attribution"]["B2"]["b"]
        assert sliced["attribution"]["B2"]["sites"] == plain["attribution"]["B2"]["sites"]
    else:
        keep = lambda a: [(r.get("role"), r.get("b2_sites"), r.get("b2_phase_T"), r.get("rotations")) for r in a]  # noqa: E731
        assert keep(sliced["attribution"]) == keep(plain["attribution"])
    assert sliced["Q"] == plain["Q"]
    # the slicing saves the same adds at every delta
    at_1e2 = [_bill(_run(_req("full", _module("grow", sliced_add=s), b2())))["T"] for s in (False, True)]
    assert plain["T"] - sliced["T"] == pytest.approx(at_1e2[0] - at_1e2[1], abs=1)


def test_sliced_b3_is_priced_where_its_atlas_fits():
    plain = _bill(_run(_req("full", _module("grow"), _prim("adaptive-b3"), "2e-1")))
    sliced = _bill(_run(_req("full", _module("grow", sliced_add=True), _prim("adaptive-b3"), "2e-1")))
    assert sliced["T_kind"] == "expected"
    assert sliced["attribution"]["B3"]["sites"] == plain["attribution"]["B3"]["sites"]
    assert sliced["attribution"]["B3"]["phase_T"] == plain["attribution"]["B3"]["phase_T"]
    assert sliced["Q"] == plain["Q"] and sliced["T"] < plain["T"]
    refused = _run(_req("full", _module("grow", sliced_add=True),
                        {"submitted_primitive": {"schema": "forshor.primitive-selection/v1",
                                                 "scope": "pp", "backend": "adaptive-b3",
                                                 "atlas": "standalone"}}, "1e-2"))
    assert refused["ok"] is False and refused["reason"] == "kick_b3_atlas"
    assert int(refused["kick_sites"]) == plain["attribution"]["B3"]["sites"]
    assert int(refused["atlas_max_sites"]) == _max_sites("1e-2")


# ----------------------------------------------------------------- the full shave B3 refusal

@pytest.mark.parametrize("delta", ["1e-2", "1e-6"])
def test_full_shave_b3_refusal_names_the_runs_sites(delta):
    full = _run(_req("full", _module("shave", kick_form="b3"), delta=delta))
    product = _run(_req("pp", _module("shave", kick_form="b3"), delta="1e-2"))
    pp_sites = _bill(product)["kick"]["sites"]
    assert full["ok"] is False and full["reason"] == "kick_b3_atlas"
    sites = int(full["kick_sites"])
    assert sites > pp_sites                       # the run holds many products
    assert int(full["atlas_max_sites"]) == _max_sites(delta)
    assert int(full["required_ppb"]) == -(-sites // 225)
    # With auto atlas at 1e-2, the primitive kicks the full run's sites on 2^-45.
    if delta == "1e-2":
        prim = _bill(_run(_req("full", _module("shave"), _prim("adaptive-b3"), delta)))
        assert prim["primitive"]["kick_sites"] == sites
    # the same run's sites at every delta
    other = _run(_req("full", _module("shave", kick_form="b3"), delta="7e-1"))
    assert int(other["kick_sites"]) == int(full["kick_sites"])


# ----------------------------------------------------------------- the ancilla-free cma leaf and the B2r kick

@pytest.mark.parametrize("board", ["pp", "full"])
def test_shave_cma_is_the_b2r_walk_at_its_claim(board):
    kick = _bill(_run(_req(board, _module("shave", kick_form="b2r"))))
    same = _bill(_run(_req(board, _module("shave"), _cma("25e-4"))))
    assert same["Q"] == kick["Q"]
    finer = _bill(_run(_req(board, _module("shave"), _cma("1e-3"))))
    def w(b):
        return b["kick"]["W"] if "kick" in b else b["attribution"]["gradient"]
    assert w(same) == w(kick)
    # every gradient bit finer: one more catalyst qubit and one more live carry
    assert w(finer) > w(same)
    assert finer["Q"] - same["Q"] == 2 * (w(finer) - w(same))
