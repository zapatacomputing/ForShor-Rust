"""Kick forms on the full board's ancilla-free run, scope by scope.

ForShor's `AF.KickLower.KScopes.ofDecl` gives each scope of an ancilla-free
full run (Steps 1, 2, 4, 5, the QFT families, the hybrid's sites) a kick form
or none:

* a primitive or leaf sets the default form: catalytic B2 and the uniform
  leaf are B2u, a cma leaf is B2r; adaptive B3 is a PhaseProduct-board
  primitive and kicks no full-board scope, so the full run is the plain
  ancilla-free lowering;
* a catalytic phase step sets its own step's products to AF-B2r at its
  ``max_leaf_bits`` (the automatic threshold when absent), on the run's one
  gradient; every other scope keeps the default.

So:

* full shave + adaptive B3 is priced as the plain run (with the design's own
  forms), on J5 and on the hybrid, at every delta;
* full shave + a catalytic step removes exactly that step's rotations from
  the plain run, kicks them on one B2r gradient whose rounding claim is the
  step's ceiling (or the share left, if smaller), and the whole ledger
  closes at delta / 2;
* the hybrid's catalytic B2 is its B2u kick form, the circuit a uniform
  leaf selects there, with or without the approximate-QFT driver.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_shave_kick_scopes.py -q
"""
import copy
import json
import os
import subprocess
from fractions import Fraction

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")
LEAF_SCHEMA = "forshor.phase-leaf/v1"


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run([_bin(), "--clean"], input=json.dumps(req).encode(),
                       capture_output=True, timeout=1800)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _module(**extra):
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        req = json.load(f)
    module = dict(copy.deepcopy(req["modules"][req["use"]["default"]]), overflow="shave")
    module.update(extra)
    return module


def _full(request, submitted=None, delta=None, board="full"):
    req = {"board": board, "request": request, "submitted": submitted or {}}
    if board == "full":
        req["experiment"] = True
    if delta:
        req["delta"] = delta
    return _run(req)


def _bill(reply):
    assert reply.get("ok") is True, (reply.get("reason"), reply.get("detail"))
    return reply["bill"]


def _prim(backend):
    return {"submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "pp",
                                    "backend": backend}}


def _design(steps=None, readout="semiclassical"):
    return {"submitted_readout": readout, "submitted_full_run": {
        "schema": "forshor.full-run-selection/v1",
        "design": {"schema": "forshor.design-local/v1", "qft": {}, "phase_product": steps or {}}}}


DRIVER = {"submitted_aqft_driver": {"schema": "forshor.aqft-driver/v1",
                                    "work": {"choice": "arithmeticCT", "t": 40}}}
HYBRID = {"submitted_comparator": "HRS-PP-hybrid"}
UNIFORM = {"submitted_phase_leaf": {"schema": LEAF_SCHEMA, "form": "uniform"}}
STEP1 = {"step1": {"backend": "catalytic", "max_error": "1e-4"}}


def _frac(text):
    return Fraction(text)


def _rotations(bill):
    """The synthesised rotations a bill prices (a synthesis bill keeps them in its attribution)."""
    return bill["rotations"] if "rotations" in bill else bill["attribution"]["rotations"]


# --------------------------------------------------------- adaptive B3 on the full board

@pytest.mark.parametrize("submitted,delta", [
    ({}, None),
    (DRIVER, None),
    (HYBRID, None),
    (_design(STEP1), None),
])
def test_full_shave_b3_kicks_unowned_scopes(submitted, delta):
    """adaptive B3 kicks every unowned scope of the full ancilla-free run (ForShor
    `KScopes.ofDecl_b3_full`), selecting atlas 2^-45 under auto."""
    plain = _bill(_full(_module(), submitted, delta))
    b3 = _bill(_full(_module(), dict(submitted, **_prim("adaptive-b3")), delta))
    assert (b3["Q"], b3["T"]) != (plain["Q"], plain["T"])
    assert b3["primitive"]["backend"] == "adaptive-b3" and b3["primitive"]["kick_sites"] > 0
    assert b3["primitive"]["atlas"]["id"] == "2^-45"


def test_product_board_shave_b3_still_kicks_every_tap_site():
    """On the PhaseProduct board adaptive B3 is the walk's B3 kick."""
    prim = _bill(_full(_module(), _prim("adaptive-b3"), board="pp"))
    kick = _bill(_full(_module(kick_form="b3"), board="pp"))
    assert (prim["Q"], prim["T"]) == (kick["Q"], kick["T"]) and prim["T_kind"] == "EXPECTED"


# --------------------------------------------------------- a catalytic step on the walk

def _plain_step_rotations(step_index):
    """The plain walk's rotations in one step's part (coherent ledger)."""
    parts = _bill(_full(_module()))["parts"]
    return parts[step_index]["rotations"]


@pytest.mark.parametrize("delta", [None, "1e-6"])
def test_catalytic_step_kicks_exactly_its_own_step(delta):
    plain = _bill(_full(_module(), _design(), delta))
    step = _bill(_full(_module(), _design(STEP1), delta))
    # Step 1 is the walk's first part; its rotations, and only those, become kicks.
    assert _rotations(plain) - step["rotations"] == _plain_step_rotations(0)
    kick = step["kick"]
    assert kick["form"] == "b2r" and kick["phase_steps"] == {"step1": "auto"}
    assert kick["sites"] > 0 and kick["unkicked_parts_keep_rotations"] is True
    assert step["changes"]["step1"]["kind"] == "af_b2r_kick"
    # One gradient: W resident catalyst qubits and W - 2 carries.
    assert (kick["catalyst"], kick["carries"]) == (kick["W"], kick["W"] - 2)
    assert plain["Q"] < step["Q"] <= plain["Q"] + kick["catalyst"] + kick["carries"]


@pytest.mark.parametrize("max_error,delta,want", [
    ("1e-4", None, Fraction(1, 10000)),          # the step's ceiling is the tighter bound
    ("4e-3", None, Fraction(1, 800)),            # else the quarter of the pool the feedback leaves
    ("1e-4", "1e-6", Fraction(1, 8000000)),
])
def test_catalytic_step_ledger_closes_at_half_delta(max_error, delta, want):
    step = _bill(_full(_module(), _design({"step1": {"backend": "catalytic", "max_error": max_error}}), delta))
    kick, budget = step["kick"], step["budget"]
    assert _frac(kick["rounding_share"]) == want
    den = int(budget["denominator"])
    pool = Fraction(int(budget["pool"]), den)
    assert pool == Fraction(delta or "1e-2") / 2
    reserved = Fraction(int(budget["reserved"]), den)
    assert reserved >= _frac(kick["rounding_share"]) + _frac(kick["prep_share"])
    assert reserved + Fraction(int(budget["preparation"]), den) + Fraction(int(budget["synthesis"]), den) == pool
    assert step["T"] == pytest.approx(step["base_T"] + step["rotations"] * step["rate"], rel=1e-12)


def test_catalytic_step_cutoff_and_two_steps():
    one = _bill(_full(_module(), _design({"step2": {"backend": "catalytic", "max_error": "25e-5",
                                                    "max_leaf_bits": 13}})))
    assert one["kick"]["phase_steps"] == {"step2": 13}
    both = _bill(_full(_module(), _design(dict(STEP1, step2={"backend": "catalytic", "max_error": "25e-5",
                                                             "max_leaf_bits": 13}))))
    assert both["kick"]["phase_steps"] == {"step1": "auto", "step2": 13}
    assert both["kick"]["sites"] > one["kick"]["sites"]
    plain = _bill(_full(_module(), _design()))
    assert _rotations(plain) - both["rotations"] == _plain_step_rotations(0) + _plain_step_rotations(2)


def test_catalytic_step_beside_a_uniform_leaf_kicks_every_part():
    """The leaf's B2u reaches every other scope, on the step's B2r gradient."""
    bill = _bill(_full(_module(), dict(_design(STEP1), **UNIFORM)))
    assert bill["kick"]["unkicked_parts_keep_rotations"] is False
    feedback = 4095
    assert bill["rotations"] == feedback


def test_catalytic_step_beside_the_driver():
    alone = _bill(_full(_module(), _design(STEP1)))
    driven = _bill(_full(_module(), dict(_design(STEP1), **DRIVER)))
    assert driven["changes"]["work"]["kind"] == "arithmeticCT"
    assert driven["kick"]["W"] == alone["kick"]["W"]


# --------------------------------------------------------- catalytic B2 on the hybrid

@pytest.mark.parametrize("delta", [None, "1e-6"])
def test_j5_catalytic_b2_is_the_uniform_leafs_b2u_walk(delta):
    """`formOf .catalyticB2 = formOf .rossSelinger .uniform = .b2u`: on the J5
    ancilla-free run catalytic B2 is the B2u kick at every tap site, the
    walk a uniform leaf selects, with its carries live inside each kick."""
    b2 = _bill(_full(_module(), _prim("catalytic-b2"), delta))
    uniform = _bill(_full(_module(), UNIFORM, delta))
    kick = _bill(_full(_module(kick_form="b2u"), {}, delta))
    assert (b2["Q"], b2["T"]) == (uniform["Q"], uniform["T"]) == (kick["Q"], kick["T"])
    assert b2["primitive"]["backend"] == "catalytic-b2" and b2["kick"]["form"] == "b2u"
    k = b2["kick"]
    assert k["catalyst"] == k["carries"] == k["W"] - 3
    # Every scope is kicked: each phase holds the carries, the Fourier phases
    # their transient too, and the catalyst is resident.
    assert b2["Q"] == b2["registers"] + max(b2["phasePeaks"]) + k["catalyst"]
    assert max(b2["phasePeaks"]) == 2 + k["carries"]


def test_kick_carries_are_live_only_in_kicked_phases():
    """A catalytic step alone kicks its step's products: the Fourier phases
    stay plain (2 split extensions + 1 Cuccaro Toffoli helper = 3), so the run
    peaks at max(3, carries) above the registers and the catalyst
    (`SF17p.j5_semiclassical_partial`), not at 2 + carries."""
    step = _bill(_full(_module(), _design(STEP1)))
    kick = step["kick"]
    peaks = step["pre_overlay_phase_peaks"]
    assert [peaks[i] for i in (1, 2, 5)] == [3, 3, 3]
    assert [peaks[i] for i in (0, 3, 6, 7)] == [kick["carries"]] * 4
    assert step["Q"] == step["registers"] + kick["catalyst"] + max(3, kick["carries"])


@pytest.mark.parametrize("extra", [{}, DRIVER])
def test_hybrid_catalytic_b2_is_its_b2u_kick(extra):
    sub = dict(HYBRID, **extra)
    b2 = _bill(_full(_module(), dict(sub, **_prim("catalytic-b2"))))
    uniform = _bill(_full(_module(), dict(sub, **UNIFORM)))
    kick = _bill(_full(_module(kick_form="b2u"), sub))
    assert (b2["Q"], b2["T"]) == (uniform["Q"], uniform["T"]) == (kick["Q"], kick["T"])
    assert b2["primitive"]["backend"] == "catalytic-b2" and b2["kick"]["form"] == "b2u"
