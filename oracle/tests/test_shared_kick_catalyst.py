"""One shared kick catalyst per design, charged in full.

A kick form replaces a design's rotations with kicks off one catalyst
gradient. That catalyst costs two things, and both are charged here:

* its **preparation**: the gradient's ``W - 3`` rotations are synthesised
  once per run, at the preparation share of the run's failure budget, and
  their T is part of the design's T (the ``kick_prep`` component);
* its **rounding**: every kick rounds to the gradient, and the union of
  those losses must fit the rounding share.

Both shares come out of the one rotation pool (delta / 2), so every part of
a design that kicks -- the ancilla-free walk itself, an arithmeticCT driver
component, the hybrid's rectangles -- picks **one** gradient together, sized
from the whole design's census. Sizing each part on its own would let each
of them claim the same delta / 4, and the design would then be priced
against a budget it does not have.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_shared_kick_catalyst.py -q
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
LEAF_SCHEMA = "forshor.phase-leaf/v1"
PI_UP = Fraction(314159265358979323846264338328, 10 ** 29)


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


def _priced(reply):
    assert reply.get("ok"), f"refused: {reply.get('reason')} {str(reply)[:300]}"
    return reply["bill"]


def _module(overflow="shave", **extra):
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        req = json.load(f)
    module = copy.deepcopy(req["modules"][req["use"]["default"]])
    module["overflow"] = overflow
    module.update(extra)
    return module


def _full(request, submitted=None, delta=None):
    req = {"board": "full", "experiment": True, "request": request,
           "submitted": submitted or {}}
    if delta:
        req["delta"] = delta
    return _run(req)


def _fraction(text):
    n, d = text.split("/")
    return Fraction(int(n), int(d))


def _driver(t=40, role="work"):
    return {"submitted_aqft_driver": {"schema": "forshor.aqft-driver/v1",
                                      role: {"choice": "arithmeticCT", "t": t}}}


def _prep_t(slots, share):
    rate = max(3.075 * math.log2(slots / float(share)) + 0.86, 1.0)
    return math.ceil(slots * rate + 1.0)


# ------------------------------------------------- the catalyst's preparation

@pytest.mark.parametrize("delta", [None, "1e-6"])
@pytest.mark.parametrize("form", ["b2u", "b2r"])
def test_full_walk_charges_its_catalyst_preparation(delta, form):
    """The gradient is prepared once per run, and that T is in the bill."""
    bill = _priced(_full(_module(kick_form=form), delta=delta))
    kick = bill["kick"]
    slots = kick["W"] - 3
    assert kick["catalyst"] >= slots > 0
    assert kick["prep_T"] == _prep_t(slots, _fraction(kick["prep_share"]))
    # It is one component of the design, beside the walk's own parts.
    prep = [p for p in bill["parts"] if p["site"] == "kick_prep"]
    assert len(prep) == 1 and prep[0]["base"] == kick["prep_T"]
    assert int(bill["base_T"]) == sum(int(p["base"]) for p in bill["parts"])
    assert bill["T"] == float(bill["base_T"])


@pytest.mark.parametrize("delta", [None, "1e-6"])
def test_full_walk_reserves_both_shares_from_the_rotation_pool(delta):
    """Rounding and preparation together fit delta / 2, the rotation pool."""
    bill = _priced(_full(_module(kick_form="b2u"), delta=delta))
    kick = bill["kick"]
    pool = _fraction(bill.get("rotation_pool", "1/200"))
    rounding, prep = _fraction(kick["rounding_share"]), _fraction(kick["prep_share"])
    assert rounding + prep <= pool
    # The gradient is the narrowest one whose rounding fits that share.
    sites = int(kick["sites"]) + int(kick["external_sites"])
    assert PI_UP * sites / 2 ** kick["W"] <= rounding
    assert PI_UP * sites / 2 ** (kick["W"] - 1) > rounding


def test_preparation_is_cheaper_at_a_looser_budget():
    """A larger delta gives the preparation a larger share, so less T."""
    tight = _priced(_full(_module(kick_form="b2u"), delta="1e-6"))["kick"]
    loose = _priced(_full(_module(kick_form="b2u"), delta="1e-2"))["kick"]
    assert _fraction(loose["prep_share"]) > _fraction(tight["prep_share"])
    assert loose["prep_T"] < tight["prep_T"]


# --------------------------------------------- one catalyst for a whole design

def test_arithmetic_ct_driver_shares_the_walks_catalyst():
    """The driver component kicks too: its sites are in the same budget."""
    plain = _priced(_full(_module(kick_form="b2u")))["kick"]
    assert plain["external_sites"] == 0
    with_ct = _priced(_full(_module(kick_form="b2u"), _driver()))["kick"]
    assert with_ct["external_sites"] > 0
    # One gradient, chosen for the walk's sites and the driver's together.
    sites = int(with_ct["sites"]) + int(with_ct["external_sites"])
    rounding = _fraction(with_ct["rounding_share"])
    assert PI_UP * sites / 2 ** with_ct["W"] <= rounding
    # The driver's own truncation tail is declared too, so the catalyst gets
    # less than the delta / 4 it has when a design declares nothing else.
    assert rounding < _fraction(plain["rounding_share"]) == Fraction(1, 400)


def test_a_driver_that_leaves_no_share_is_refused_with_its_budget():
    """At 1e-6 the same driver's tail exceeds the whole pool: no circuit."""
    reply = _full(_module(kick_form="b2u"), _driver(), delta="1e-6")
    assert reply["ok"] is False and reply["reason"] == "transform_pool_exhausted"


@pytest.mark.parametrize("form", ["b2u", "b2r"])
def test_the_driver_is_charged_on_that_shared_catalyst(form):
    """Replacing a family with its CT keeps the design on one gradient."""
    bill = _priced(_full(_module(kick_form=form), _driver()))
    assert bill["kick"]["form"] == form
    change = bill["changes"]["work"]
    assert change["kind"] == "arithmeticCT" and change["per_call_rotations"] == 0
    # No rotations survive a kicked walk, so none are synthesised.
    assert int(bill["rotations"]) == 0 and bill["rate"] == 0.0


# ------------------------------------------- the rotations a kick does not remove

def _semiclassical(request, submitted=None, delta=None):
    sub = {"submitted_readout": "semiclassical"}
    sub.update(submitted or {})
    return _full(request, sub, delta)


@pytest.mark.parametrize("form", ["b2u", "b2r"])
def test_feedback_rotations_are_synthesised_in_what_the_catalyst_leaves(form):
    """A semiclassical run keeps one rotation a round, and they are not free."""
    plain = _priced(_semiclassical(_module()))
    bill = _priced(_semiclassical(_module(kick_form=form)))
    assert int(bill["rotations"]) == int(bill["readout_ledger"]["feedback"]) > 0
    kick = bill["kick"]
    pool = _fraction(bill.get("rotation_pool", "1/200"))
    claim = _fraction(kick["rounding_share"]) + _fraction(kick["prep_share"])
    # The catalyst takes half the pool at most, so the rotations keep a real budget,
    # and they are priced against that remainder rather than against the whole pool.
    assert claim <= pool / 2 and bill["rate"] > 0
    # the kick removed every other rotation, so far fewer remain than on the plain run
    assert int(bill["rotations"]) < int(plain["rotations"])
    tight = _priced(_semiclassical(_module(kick_form=form), delta="1e-6"))
    assert tight["rate"] > bill["rate"]


def test_a_coherent_run_gives_the_catalyst_the_whole_pool():
    """With no rotation left to synthesise, nothing competes with the catalyst."""
    bill = _priced(_full(_module(kick_form="b2u")))
    assert int(bill["rotations"]) == 0
    kick = bill["kick"]
    assert _fraction(kick["rounding_share"]) + _fraction(kick["prep_share"]) == _fraction(
        bill.get("rotation_pool", "1/200"))


# ----------------------------------------------------- the HRS-PP-hybrid board

def _hybrid(request, submitted=None, delta=None):
    sub = {"submitted_comparator": "HRS-PP-hybrid"}
    sub.update(submitted or {})
    return _full(request, sub, delta)


@pytest.mark.parametrize("option", [
    {"adder": "gidney"},
    {"tap_merge": True},
    {"cnot_taps": True},
    {"external_borrow": True},
])
def test_hybrid_prices_the_walks_node_options(option):
    """The hybrid rebuilds the walk's rectangles, so it takes its options."""
    plain = _priced(_hybrid(_module()))
    bill = _priced(_hybrid(_module(**option)))
    assert bill["T"] > 0 and bill["Q"] >= plain["Q"]
    assert (bill["T"], bill["Q"]) != (plain["T"], plain["Q"])


def test_hybrid_prices_a_signed_product_leaf():
    """A signed-product leaf shell is priced, not refused."""
    plain = _priced(_hybrid(_module()))
    signed = _priced(_hybrid(_module(), {
        "submitted_phase_leaf": {"schema": LEAF_SCHEMA, "form": "signed_product"}}))
    # The shell removes T and holds its own clean ancillas while it runs.
    assert signed["T"] < plain["T"] and signed["Q"] > plain["Q"]


def test_hybrid_sizes_its_rectangles_at_the_runs_delta():
    """A tighter budget costs more T on the same circuit."""
    loose = _priced(_hybrid(_module(**{"adder": "gidney"}), delta="1e-2"))
    tight = _priced(_hybrid(_module(**{"adder": "gidney"}), delta="1e-6"))
    assert tight["T"] > loose["T"] and tight["Q"] == loose["Q"]


@pytest.mark.parametrize("selection", [
    ({"kick_form": "b2u"}, None),
    ({}, {"submitted_phase_leaf": {"schema": LEAF_SCHEMA, "form": "uniform"}}),
    ({}, {"submitted_phase_leaf": {"schema": LEAF_SCHEMA, "form": "cma",
                                   "max_error": "1e-9", "max_leaf_bits": 16}}),
])
def test_hybrid_with_a_kick_form_says_what_is_not_derived(selection):
    """Refused for one stated cause, never priced against a budget it lacks."""
    request, submitted = selection
    reply = _hybrid(_module(**request), submitted)
    assert reply["ok"] is False
    assert reply["reason"] in ("j5_hybrid_kick_form", "unpriced_leaf")
    detail = reply.get("detail", "")
    if reply["reason"] == "j5_hybrid_kick_form":
        assert "three-way settlement is not derived" in detail
