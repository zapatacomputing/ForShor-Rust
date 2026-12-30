"""Adaptive B3 on every board, and kick forms sized at the run's delta.

* Adaptive B3 replaces each phase site with one repeat-until-success probe
  against the pinned word atlas: expected T 114001/100 per site (rounded up
  once), one probe qubit that is measured and reset, and a certified loss of
  1/225000000000 per site. On a grow tree the sites are the signed-product
  leaf rotations (the same sites catalytic B2 kicks); on an ancilla-free walk
  they are the walk's kick sites (``kick_form: b3``).
* The sites' union bound must fit delta/2, so a run may have at most
  floor(225000000000 * delta / 2) sites. Above that no circuit built from the
  atlas meets the error budget; the refusal states, in its own sentence, this
  design's sites, that bound and the budget the design would need.
* Kick forms size the catalyst at the run's delta: B2 rounding
  pi * sites / 2^W <= delta/4, its preparation's rotations sharing delta/4.
* Catalytic B2 on an ancilla-free PP or PTP walk IS that walk's
  ``kick_form: b2u`` (ForShor ``KickForm.formOf .catalyticB2 = .b2u``): the
  plain walk spends three rotations on every controlled phase, the kick form
  the same phases with one kick per pair parity and one per qubit's merged
  phase. On the PTP walk the slices' controlled blocks hold one fresh
  transient, under every kick form.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_b3_sites_and_kick_budget.py -q
"""
import copy
import json
import math
import os
import re
import subprocess
from fractions import Fraction

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")
PI_UP = Fraction(314159265358979323846264338328, 10 ** 29)
B3_T = Fraction(114001, 100)
B3_ALLOWANCE = 225_000_000_000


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


def _module(overflow):
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        req = json.load(f)
    return dict(copy.deepcopy(req["modules"][req["use"]["default"]]), overflow=overflow)


def _ptp(overflow):
    band = {"threshold": 14, "k": 2, "points": [[False, 0], [True, 0], [False, 1], [False, -1]],
            "ops": [[4, 0], [4, 1], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0], [3, 0, 1, 1, 0],
                    [4, 0], [3, 0, 1, 0, 0]]}
    return {"mode": "PhaseTripleProduct", "bands": [band], "exact_widths": True,
            "overflow": overflow, "scratch_negation": False, "sliced_add": False}


def _prim(backend, scope, atlas=None):
    prim = {"schema": "forshor.primitive-selection/v1", "scope": scope, "backend": backend}
    if atlas is not None:
        prim["atlas"] = atlas
    return {"submitted_primitive": prim}


def _req(board, request, submitted=None, delta=None):
    req = {"board": board, "request": request}
    if board == "full":
        req["experiment"] = True
    if submitted:
        req["submitted"] = submitted
    if delta:
        req["delta"] = delta
    return req


def _envelope(req):
    p = subprocess.run([_bin(), "--clean", "--envelope-v2"], input=json.dumps(req).encode(),
                       capture_output=True, timeout=900)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _bill(reply):
    assert reply.get("ok") is True, (reply.get("reason"), reply.get("detail"))
    return reply["bill"]


def _b3_t(sites):
    return math.ceil(B3_T * sites)


def _max_sites(delta):
    # Each site's loss is a half-diamond distance, counted at half weight against
    # delta/2: the sites must stay strictly below delta / (1 / B3_ALLOWANCE).
    return math.ceil(B3_ALLOWANCE * Fraction(delta)) - 1


def _b2_width(sites, delta):
    return next(w for w in range(4, 257) if PI_UP * sites / 2 ** w <= Fraction(delta) / 4)


# ----------------------------------------------------------------- grow trees

@pytest.mark.parametrize("board,request_fn,scope", [
    ("pp", lambda: _module("grow"), "pp"),
    ("ptp", lambda: _ptp("grow"), "ptp"),
])
@pytest.mark.parametrize("delta", [None, "3e-4", "1e-6"])
def test_grow_b3_probes_every_leaf_rotation(board, request_fn, scope, delta):
    request = request_fn()
    plain = _bill(_run(_req(board, request, delta=delta)))
    b2 = _bill(_run(_req(board, request, _prim("catalytic-b2", scope), delta)))["attribution"]
    reply = _run(_req(board, request, _prim("adaptive-b3", scope, atlas="standalone"), delta))
    if b2["sites"] > _max_sites(delta or "1e-2"):
        assert reply["ok"] is False and reply["reason"] == "kick_b3_atlas"
        assert int(reply["kick_sites"]) == b2["sites"]
        assert int(reply["atlas_max_sites"]) == _max_sites(delta)
        return
    b3 = _bill(reply)
    attr = b3["attribution"]
    # The same leaf sites catalytic B2 kicks; the same arithmetic beside them.
    assert attr["sites"] == b2["sites"] > 0
    assert attr["arithmetic_T"] == b2["arithmetic_T"]
    assert attr["phase_T"] == _b3_t(attr["sites"])
    assert b3["T"] == attr["arithmetic_T"] + attr["phase_T"]
    assert b3["T_kind"] == "expected"
    # The probe is measured and reset: no resident catalyst, no extra peak
    # beside the product leaf.
    assert b3["Q"] == plain["Q"]
    assert _fraction(b3["error_budget"]["reserved_before_rotations"]) >= Fraction(attr["sites"], 2 * B3_ALLOWANCE)


def _fraction(text):
    if "/" in text:
        n, d = text.split("/")
        return Fraction(int(n), int(d))
    digits, exp = text.split("e-")
    return Fraction(int(digits), 10 ** int(exp))


def test_grow_b3_reserves_its_certified_loss():
    b3 = _bill(_run(_req("pp", _module("grow"), _prim("adaptive-b3", "pp"))))
    sites = b3["attribution"]["sites"]
    reserved = _fraction(b3["error_budget"]["reserved_before_rotations"])
    # Half-diamond items count half in the pool.
    exact = Fraction(sites, 2 * B3_ALLOWANCE)
    assert exact <= reserved < exact + Fraction(1, 10 ** 61)


def test_full_grow_b3_is_bounded_by_its_certified_sites():
    request = _module("grow")
    b2 = _bill(_run(_req("full", request, _prim("catalytic-b2", "pp"))))["attribution"]["B2"]
    sites = b2["sites"]
    assert sites > _max_sites("1e-2")
    reply = _run(_req("full", request, _prim("adaptive-b3", "pp", atlas="standalone")))
    assert reply["ok"] is False and reply["reason"] == "kick_b3_atlas", reply.get("reason")
    assert int(reply["kick_sites"]) == sites
    assert int(reply["required_ppb"]) == -(-sites // 225)
    assert "no circuit built from this atlas" in reply["detail"]
    # A budget that holds the sites' union bound prices the same circuit.
    plain = _bill(_run(_req("full", request, delta="2e-1")))
    b3 = _bill(_run(_req("full", request, _prim("adaptive-b3", "pp"), "2e-1")))
    assert b3["attribution"]["B3"]["sites"] == sites
    assert b3["attribution"]["B3"]["phase_T"] == _b3_t(sites)
    assert b3["Q"] == plain["Q"] + 1          # the probe beside the leaf
    assert b3["T_kind"] == "expected"


# ----------------------------------------------------------------- ancilla-free walks

def test_ptp_shave_b3_primitive_is_the_b3_kick_walk():
    request = _ptp("shave")
    prim = _bill(_run(_req("ptp", request, _prim("adaptive-b3", "ptp"))))
    kick = _bill(_run(_req("ptp", dict(request, kick_form="b3"))))
    assert (prim["Q"], prim["T"]) == (kick["Q"], kick["T"])


def test_shave_b3_expected_t_is_exact():
    kick = _bill(_run(_req("pp", dict(_module("shave"), kick_form="b3"))))
    sites = kick["kick"]["sites"]
    assert kick["T"] == int(kick["base"]) + _b3_t(sites)
    assert kick["kick"]["atlas_max_sites"] == _max_sites("1e-2") == 2_249_999_999


@pytest.mark.parametrize("delta", ["3e-4", "1e-6"])
def test_shave_b3_sites_are_bounded_at_the_runs_delta(delta):
    request = dict(_module("shave"), kick_form="b3")
    sites = _bill(_run(_req("pp", request)))["kick"]["sites"]
    reply = _run(_req("pp", request, delta=delta))
    if sites <= _max_sites(delta):
        assert _bill(reply)["kick"]["atlas_max_sites"] == _max_sites(delta)
    else:
        assert reply["ok"] is False and reply["reason"] == "kick_b3_atlas"
        assert int(reply["kick_sites"]) == sites
        assert int(reply["atlas_max_sites"]) == _max_sites(delta)


@pytest.mark.parametrize("board,request_fn", [
    ("pp", lambda: _module("shave")),
    ("ptp", lambda: _ptp("shave")),
])
@pytest.mark.parametrize("delta", ["1e-2", "3e-4", "1e-6", "2e-1"])
def test_b2u_catalyst_is_sized_at_the_runs_delta(board, request_fn, delta):
    request = dict(request_fn(), kick_form="b2u")
    bill = _bill(_run(_req(board, request, delta=delta)))
    kick = bill["kick"]
    sites, w = kick["sites"], kick["W"]
    assert w == _b2_width(sites, delta)
    slots = w - 3
    assert kick["phase_T"] == sites * (4 * slots + 1)
    share = float(Fraction(delta) / 4)
    prep = slots * max(1.0, 3.075 * math.log2(slots / share) + 0.86) + 1
    assert kick["prep_T"] == pytest.approx(prep, rel=1e-12)
    default = _bill(_run(_req(board, request)))
    assert bill["Q"] - default["Q"] == 2 * (w - default["kick"]["W"])


def test_b2r_claim_tightens_with_delta():
    request = dict(_module("shave"), kick_form="b2r")
    loose = _bill(_run(_req("pp", request)))["kick"]
    tight = _bill(_run(_req("pp", request, delta="1e-6")))["kick"]
    assert tight["W"] > loose["W"] and int(tight["phase_T"]) > int(loose["phase_T"])


def test_full_shave_kick_catalyst_is_sized_at_the_runs_delta():
    module = _module("shave")
    sites = int(_run(_req("full", dict(module, kick_form="b3")))["kick_sites"])
    loose = _bill(_run(_req("full", dict(module, kick_form="b2u"))))
    tight = _bill(_run(_req("full", dict(module, kick_form="b2u"), delta="1e-6")))
    widen = _b2_width(sites, "1e-6") - _b2_width(sites, "1e-2")
    assert widen > 0
    # b - 3 resident slots plus b - 3 live carries.
    assert tight["Q"] - loose["Q"] == 2 * widen
    assert tight["T"] > loose["T"]


def test_full_shave_b3_exceeds_its_certified_sites_at_every_delta():
    reply = _run(_req("full", dict(_module("shave"), kick_form="b3"), delta="7e-1"))
    assert reply["ok"] is False and reply["reason"] == "kick_b3_atlas"
    assert int(reply["kick_sites"]) > _max_sites("7e-1") == int(reply["atlas_max_sites"])


def test_the_atlas_refusal_states_its_figures_in_its_own_sentence():
    """The envelope keeps only the refusal's sentence, so the sentence states this design's
    sites, the atlas's bound and the budget the design would need, machine-readably and
    agreeing with the bare reply's fields."""
    req = _req("full", dict(_module("shave"), kick_form="b3"), delta="7e-1")
    reply = _run(req)
    env = _envelope(req)
    detail = reply["detail"]
    assert env["refusal"]["reason"] == "kick_b3_atlas" and env["refusal"]["detail"] == detail
    stated = re.findall(r"kick_sites=(\d+), atlas_max_sites=(\d+), required_ppb=(\d+)", detail)
    assert len(stated) == 1
    sites, bound, required = (int(x) for x in stated[0])
    assert (sites, bound) == (int(reply["kick_sites"]), int(reply["atlas_max_sites"]))
    assert bound == _max_sites("7e-1") < sites
    # The budget it would need: the certified loss over those sites, in parts per billion.
    assert required == int(reply["required_ppb"]) == math.ceil(Fraction(sites, B3_ALLOWANCE) * 10 ** 9)


# ----------------------------------------------------------------- two B2 circuits on a PP walk

def test_catalytic_b2_on_an_ancilla_free_walk_is_its_b2u_kick():
    """The primitive, its leaf spelling and the declared kick form are one circuit, and that
    circuit is the plain walk's phases merged: one kick per pair parity (CP) and one per
    qubit's merged phase (LIN), against the plain walk's three rotations per controlled phase."""
    module = _module("shave")
    plain = _bill(_run(_req("pp", module)))
    census = plain["primitive_census"]
    prim = _bill(_run(_req("pp", module, _prim("catalytic-b2", "pp"))))
    leafed = _bill(_run(_req("pp", module, {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1",
                                                                     "form": "uniform"}})))
    kicked = _bill(_run(_req("pp", dict(module, kick_form="b2u"))))
    assert (prim["Q"], prim["T"]) == (leafed["Q"], leafed["T"]) == (kicked["Q"], kicked["T"])
    assert prim["primitive"]["backend"] == "catalytic-b2" and prim["kick"]["form"] == "b2u"
    assert "primitive" not in leafed
    k = prim["kick"]
    assert census["CCP"] == 0
    assert plain["counts"]["rotation"] == 3 * census["CP"]
    assert k["sites"] == census["CP"] + census["LIN"] < plain["counts"]["rotation"]
    assert k["phase_T"] == k["sites"] * (4 * (k["W"] - 3) + 1)
    assert prim["Q"] == 2 * 2048 + 2 * k["catalyst"] and k["catalyst"] == k["carries"] == k["W"] - 3


UNIFORM_LEAF = {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "uniform"}}


@pytest.mark.parametrize("delta", [None, "3e-4", "1e-6"])
def test_catalytic_b2_on_the_triple_product_walk_is_its_b2u_kick(delta):
    """The same ruling on the PhaseTripleProduct walk (ForShor `PTPKick.ptpKick`, `formOf .catalyticB2 = .b2u`): the
    primitive, its leaf spelling and the declared kick form are one circuit. Its sites are the kick form's census
    (`tests/test_circuits_kick_form_triple.py`: the leaf's parity pairs and the slices' `and` blocks), fewer than the
    plain walk's rotations; its qubits are the three operands, the slices' one fresh transient, and the catalyst with
    its carries (`3n + 1 + |cat| + |car|`, ForShor `ptpKick_peak`)."""
    request = _ptp("shave")
    plain = _bill(_run(_req("ptp", request, delta=delta)))
    prim = _bill(_run(_req("ptp", request, _prim("catalytic-b2", "ptp"), delta)))
    leafed = _bill(_run(_req("ptp", request, UNIFORM_LEAF, delta)))
    kicked = _bill(_run(_req("ptp", dict(request, kick_form="b2u"), delta=delta)))
    assert (prim["Q"], prim["T"]) == (leafed["Q"], leafed["T"]) == (kicked["Q"], kicked["T"])
    assert prim["primitive"]["backend"] == "catalytic-b2" and prim["kick"]["form"] == "b2u"
    assert "primitive" not in leafed
    k = prim["kick"]
    census = plain["primitive_census"]
    assert census["CCP"] > 0 and k["kick_ands"] > 0 and k["transient"] == 1
    assert k["sites"] < plain["counts"]["rotation"] == 3 * census["CP"] + 5 * census["CCP"]
    assert k["W"] == _b2_width(k["sites"], delta or "1e-2")
    assert k["phase_T"] == k["sites"] * (4 * (k["W"] - 3) + 1)
    assert k["catalyst"] == k["carries"] == k["W"] - 3
    assert prim["Q"] == 3 * 2048 + 1 + 2 * k["catalyst"]
    # The kicked walk's arithmetic: the plain walk's Toffolis outside its controlled phases, its adders, and two
    # Toffolis per `and` block in place of two per controlled phase.
    assert int(prim["base"]) == 4 * (census["TOF"] + census["AND"] + 2 * k["kick_ands"])
    assert int(plain["base"]) == 4 * (census["TOF"] + census["AND"] + 2 * census["CCP"])
    assert prim["T"] == pytest.approx(int(prim["base"]) + k["phase_T"] + k["prep_T"], rel=0, abs=1e-3)
    assert prim["T"] < plain["T"]


def test_the_triple_product_kick_census_at_the_board_is_forshors():
    """ForShor's width-only census of the kick-form PTP (`PTPKick.ptpCensus`, evaluated at 2048 on this k = 2 band with
    the AfPp2048 slices) and its board choice (`ptpKick`: W 39, Q 6217) for catalytic B2 and the uniform leaf."""
    kick = _bill(_run(_req("ptp", _ptp("shave"), _prim("catalytic-b2", "ptp"))))
    k = kick["kick"]
    assert (k["sites"], k["kick_ands"], k["W"], kick["Q"]) == (224613504, 7820916, 39, 6217)
    assert int(kick["counts"]["cnot"]) == 404508132
    assert int(kick["base"]) == 4 * (33063000 + 2 * 7820916)


@pytest.mark.parametrize("form", ["b2u", "b2r", "b3"])
def test_every_kick_form_on_the_triple_product_holds_its_transient(form):
    """The slices' `and` form needs one clean transient whatever the kick, a fresh qubit on the PTP board."""
    bill = _bill(_run(_req("ptp", dict(_ptp("shave"), kick_form=form))))
    k = bill["kick"]
    assert k["transient"] == 1 and k["kick_ands"] > 0
    own = {"b2u": 2 * (k.get("W", 0) - 3), "b2r": k.get("W", 0) + k.get("carries", 0), "b3": 1}[form]
    assert bill["Q"] == 3 * 2048 + 1 + own


# ----------------------------------------------------------------- the grow HRS-PP-hybrid

def _hybrid_grow(primitive=None, delta=None, atlas=None):
    sub = {"submitted_comparator": "HRS-PP-hybrid"}
    if primitive:
        sub.update(_prim(primitive, "pp", atlas=atlas))
    return _run(_req("full", _module("grow"), sub, delta))


def test_hybrid_grow_b3_probes_the_sites_b2_kicks():
    """On the grow hybrid the probe replaces each rotation catalytic B2 kicks;
    at the board's delta those sites exceed what the standalone atlas certifies,
    and a budget that holds their union bound prices the same circuit."""
    b2 = _bill(_hybrid_grow("catalytic-b2"))
    sites = b2["leaf_overlay"]["sites"]
    refused = _hybrid_grow("adaptive-b3", atlas="standalone")
    assert refused["ok"] is False and refused["reason"] == "kick_b3_atlas"
    assert int(refused["kick_sites"]) == sites
    assert int(refused["atlas_max_sites"]) == _max_sites("1e-2")
    plain = _bill(_hybrid_grow(delta="2e-1"))
    b3 = _bill(_hybrid_grow("adaptive-b3", "2e-1"))
    over = b3["leaf_overlay"]
    assert over["sites"] == sites and over["phase_T"] == _b3_t(sites)
    assert b3["T_kind"] == "expected"
    # The arithmetic beside the sites is B2's: only the phase charge differs.
    assert int(b3["base_T"]) - over["phase_T"] == int(b2["base_T"]) - b2["leaf_overlay"]["phase_T"]
    # One probe qubit, live only at a site; no resident gradient of its own.
    assert plain["Q"] <= b3["Q"] <= plain["Q"] + 1
    budget = b3["budget"]
    den = int(budget["denominator"])
    total = sum(Fraction(int(budget[k]), den) for k in ("cut_units", "family_units", "phase_units", "prep_units",
                                                        "synthesis_units"))
    assert total == Fraction(1, 10)
    allowance = Fraction(*map(int, budget["b3_allowance"].split("/")))
    assert Fraction(sites, 2 * B3_ALLOWANCE) <= allowance < Fraction(sites, 2 * B3_ALLOWANCE) + Fraction(1, 10 ** 60)
    assert Fraction(int(budget["phase_units"]), den) == allowance


# ----------------------------------------------------------------- b3 beside its partners

def _design_of(steps=None, synthesis=None):
    design = {"schema": "forshor.design-local/v1", "qft": {}, "phase_product": steps or {}}
    if synthesis:
        design["synthesis"] = {"global": synthesis}
    return {"submitted_readout": "semiclassical",
            "submitted_full_run": {"schema": "forshor.full-run-selection/v1", "design": design}}


PARTNERS = {
    "catalytic_step1": _design_of({"step1": {"backend": "catalytic", "max_error": "1e-4"}}),
    "aqft_driver": {"submitted_aqft_driver": {"schema": "forshor.aqft-driver/v1",
                                              "work": {"choice": "arithmeticCT", "t": 40}}},
    "hrs_pp_hybrid": {"submitted_comparator": "HRS-PP-hybrid"},
    "global_fallback": _design_of(synthesis="fallback"),
}

# Pinned values (checked against each partner's own catalytic-B2 bill in the test below; every
# partner accepts catalytic B2 beside it, so none relies on the pin alone).
# Predicted from the current rule: on a grow tree adaptive B3 probes the sites catalytic B2
# kicks; those sites exceed ceil(225e9 * (1e-2)) - 1 = 2_249_999_999, so the atlas check
# refuses at the board's delta with the design's exact site count.  The sites are the grow
# run's own (the plain walk's) leaf rotations, so each partner's count is the one its own
# catalytic-B2 bill reports; the figures below are those counts.
GROW_SITES_AT_BOARD_DELTA = {
    "catalytic_step1": 11_654_496_256,
    "aqft_driver": 11_309_884_234,
    "hrs_pp_hybrid": 13_105_210_186,
    "global_fallback": 12_161_376_256,
}


_B2_CACHE = {}


def _b2_sites(partner):
    """The sites catalytic B2 kicks in the same grow design (they do not depend on delta)."""
    if partner not in _B2_CACHE:
        bill = _bill(_run(_req("full", _module("grow"), dict(PARTNERS[partner], **_prim("catalytic-b2", "pp")))))
        _B2_CACHE[partner] = (bill["leaf_overlay"]["sites"] if "leaf_overlay" in bill
                              else bill["attribution"]["B2"]["sites"])
    return _B2_CACHE[partner]


def _limits(reply):
    found = []

    def walk(node):
        if isinstance(node, dict):
            for key, value in node.items():
                if key == "admission_limits":
                    found.extend(value)
                else:
                    walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)
    walk(reply)
    return found


@pytest.mark.parametrize("partner", list(PARTNERS))
@pytest.mark.parametrize("overflow", ["grow", "shave"])
@pytest.mark.parametrize("delta", [None, "2e-1"])
def test_b3_beside_partners_priced(partner, overflow, delta):
    submitted = dict(PARTNERS[partner])
    request = _module(overflow)
    reply_auto = _run(_req("full", request, dict(submitted, **_prim("adaptive-b3", "pp")), delta))
    # Never the standalone-board refusal, never the legacy driver/primitive limits.
    assert "R:exclusive" not in json.dumps(reply_auto)
    assert not [l for l in _limits(reply_auto) if l.startswith("legacy:driver_primitive")]
    assert reply_auto["ok"] is True, (partner, overflow, delta, reply_auto.get("reason"), reply_auto.get("detail"))
    if overflow == "shave":
        assert reply_auto["bill"]["primitive"]["backend"] == "adaptive-b3"
        return
    if delta is None:
        reply_sa = _run(_req("full", request, dict(submitted, **_prim("adaptive-b3", "pp", atlas="standalone")), delta))
        assert reply_sa["ok"] is False and reply_sa["reason"] == "kick_b3_atlas", reply_sa.get("reason")
        assert int(reply_sa["atlas_max_sites"]) <= _max_sites("1e-2")
        assert int(reply_sa["kick_sites"]) == _b2_sites(partner) == GROW_SITES_AT_BOARD_DELTA[partner]
        assert int(reply_sa["kick_sites"]) > _max_sites("1e-2")
    else:
        bill = _bill(reply_auto)
        assert bill["T_kind"] == "expected"
        sites = _b2_sites(partner)
        over = bill["leaf_overlay"] if "leaf_overlay" in bill else bill["attribution"]["B3"]
        assert over["sites"] == sites and over["phase_T"] == _b3_t(sites)


def test_b3_negative_controls_stay_refused():
    # On the triple-product board a primitive and a declared kick form still name two circuits.
    ptp = _run(_req("ptp", dict(_ptp("shave"), kick_form="b3"), _prim("adaptive-b3", "ptp")))
    assert ptp["ok"] is False and ptp["reason"] == "phase_leaf_beside_kick_form"
    assert ptp["detail"] == ("The selected phase leaf and the request's kick_form each choose how the "
                             "ancilla-free walk's tap rotations are made, so together they name two "
                             "different circuits; keep one of them.")
    # Full-run partners are not offered on the product boards.
    ptp = _run(_req("ptp", _ptp("shave"), dict(_prim("adaptive-b3", "ptp"), **PARTNERS["hrs_pp_hybrid"])))
    assert ptp["ok"] is False and ptp["reason"] == "full_only_fields"


def test_all_catalytic_design_is_not_expressible_beside_b3():
    """Four catalytic steps beside four catalytic QFT families is refused before pricing (the
    scratch and comparator families exist only on the hybrid, whose steps cannot be catalytic),
    so `R:leaf-no-site` is not reachable by that shape; with the families that do exist the
    scratch, comparator and arithmetic sites stay leaf-owned and the design is priced."""
    steps = {s: {"backend": "catalytic", "max_error": "1e-4"} for s in ("step1", "step2", "step4", "step5")}
    fams = {f: {"backend": "catalytic", "max_error": "2e-7", "target": "approximate"}
            for f in ("data", "work", "scratch", "comparator")}
    design = _design_of(steps)
    design["submitted_full_run"]["design"]["qft"] = fams
    reply = _run(_req("full", _module("grow"), dict(design, **_prim("adaptive-b3", "pp")), "2e-1"))
    assert reply["ok"] is False and reply["reason"] == "inactive_or_conflicting_family"


# ----------------------------------------------------------------- half-diamond items at half weight

def test_b3_bill_states_its_error_unit():
    b3 = _bill(_run(_req("pp", _module("grow"), _prim("adaptive-b3", "pp"))))
    assert b3["attribution"]["error_unit"] == "half_diamond"


def test_b3_sites_at_the_exact_pool_boundary_refuse_and_one_less_prices():
    """The weighted union bound must be strictly below delta/2: sites / 225e9 at half weight is
    below delta/2 exactly when sites < 225e9 * delta.  Choose delta so the walk's own site count is
    on the boundary, then one over it."""
    request = dict(_module("shave"), kick_form="b3")
    sites = _bill(_run(_req("pp", request)))["kick"]["sites"]
    at = _run(_req("pp", request, delta=[sites, B3_ALLOWANCE]))
    assert at["ok"] is False and at["reason"] == "kick_b3_atlas", at.get("reason")
    assert int(at["atlas_max_sites"]) == sites - 1
    assert "1/100" in at["detail"]
    over = _run(_req("pp", request, delta=[sites + 1, B3_ALLOWANCE]))
    assert _bill(over)["kick"]["atlas_max_sites"] == sites


def test_pp_b3_row_is_not_dearer_than_before():
    """At half weight a b3 row takes less of the pool, so its rotation pool is no smaller and its
    T no larger than the same row priced with full weight (its sites' own T is unchanged)."""
    b3 = _bill(_run(_req("pp", _module("grow"), _prim("adaptive-b3", "pp"))))
    sites = b3["attribution"]["sites"]
    assert b3["attribution"]["phase_T"] == _b3_t(sites)
    reserved = _fraction(b3["error_budget"]["reserved_before_rotations"])
    assert reserved < Fraction(sites, B3_ALLOWANCE)
