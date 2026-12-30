"""Every valid phase-leaf, kick and adder choice is priced as the circuit it
names, or refused with the figures that make it invalid.

* A composed design takes each module's own leaf; a design-wide leaf fills
  only the modules that chose none.
* A design-wide loss outside the rotation pool (load-free rounding) is
  checked against delta/2 with the derived pool, and a real overflow is
  refused with ``required_ppb``.
* On the full board, the ancilla-free walk takes ``uniform``, ``cma`` and
  ``signed_product`` leaves inside the walk: ``uniform`` is the B2 kick at
  every tap, ``cma`` the catalytic register kick, so each equals the
  explicit ``kick_form`` request; a leaf beside a ``kick_form`` is refused.
* Adaptive B3 on the full ancilla-free walk is refused with its site count
  against the atlas limit, not left unpriced.
* The hybrid comparator's scaled member follows the declared adder: its
  in-register multiplier adds are Gidney ``L-1`` ANDs or Cuccaro ``2L-3``
  Toffolis; its additions into the gradient are kicks under both.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_board_leaf_choices.py -q
"""
import copy
import json
import os
import subprocess

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")
SCHEMA = "forshor.phase-leaf/v1"
WORK = 2347
ROUNDS_CALLS = 8192          # cmpLowM: two calls per exponent bit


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


def _af():
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        return json.load(f)


def _module(overflow="shave"):
    req = _af()
    return dict(copy.deepcopy(req["modules"][req["use"]["default"]]), overflow=overflow)


def _inst(reply):
    ev = reply.get("evaluations") or []
    assert ev and ev[0].get("instances"), f"refused: {reply.get('reason')}"
    return ev[0]["instances"][0]


def _parts(reply):
    return {p["role"]: p for p in _inst(reply)["ledger"]["parts"]}


def _full(request, submitted=None):
    req = {"board": "full", "experiment": True, "request": request}
    if submitted:
        req["submitted"] = submitted
    return _run(req)


def _priced(reply):
    assert reply.get("ok") is True, (reply.get("reason"), reply.get("detail"))
    assert reply["circuit_ir_check"]["ok"] is True, reply["circuit_ir_check"]
    return reply["bill"]


# ----------------------------------------------------------------- composed designs

@pytest.mark.parametrize("leaf", [
    {"form": "hwp", "measured_uncompute": False, "r_cap": 8},
    {"form": "rotations", "method": "ross_selinger"},
    {"form": "cma", "max_error": "1e-6"},
])
def test_module_leaf_wins_over_the_design_wide_leaf(leaf):
    req = _af()
    req["modules"][req["use"]["default"]]["overflow"] = "grow"
    req["modules"]["m2"] = dict(_module("grow"), leaf_method="cma", max_error="1e-4")
    req["use"]["step2"] = "m2"
    req["leaf"] = dict(leaf, schema=SCHEMA)
    step2 = _parts(_run(req))["step2"]
    cma = step2["reference"].get("cma") or {}
    assert cma.get("max_error") == "1e-4", step2["reference"].keys()
    assert int(step2["rotations"]) == 0


def test_design_wide_load_free_leaf_uses_the_derived_pool():
    req = _af()
    req["leaf"] = {"form": "load_free_leaf_p", "catalyst_bits": 48, "mixed_rounding": False,
                   "fresh_rng": True, "schema": SCHEMA}
    inst = _inst(_run(req))
    assert inst["Q_live"] > 0


def test_design_wide_load_free_overflow_states_the_required_budget():
    req = _af()
    req["leaf"] = {"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": False,
                   "fresh_rng": True, "schema": SCHEMA}
    reply = _run(req)
    assert reply["ok"] is False and reply["reason"] == "error_limit"
    assert int(reply["required_ppb"]) > 5_000_000


# ----------------------------------------------------------------- full board, ancilla-free walk

def test_full_shave_uniform_leaf_is_the_b2_kick_walk():
    leaf = _priced(_full(_module(), {"submitted_phase_leaf": {"form": "uniform", "schema": SCHEMA}}))
    kick = _priced(_full(dict(_module(), kick_form="b2u")))
    assert (leaf["Q"], leaf["T"]) == (kick["Q"], kick["T"])


def test_full_shave_cma_leaf_is_the_catalytic_register_walk():
    sel = {"form": "cma", "max_error": "1e-9", "max_leaf_bits": 16, "schema": SCHEMA}
    leaf = _full(_module(), {"submitted_phase_leaf": sel})
    bill = _priced(leaf)
    assert bill["phase_leaf"]["walk"]["b2r_claim"] == "1/1000000000"
    # The walk's own B2r form claims 1/400; the leaf's tighter claim needs a
    # catalyst at least as wide, never a cheaper circuit.
    kick = _priced(_full(dict(_module(), kick_form={"form": "b2r", "mstar": 16})))
    assert bill["T"] >= kick["T"] and bill["Q"] >= kick["Q"]
    tight = _priced(_full(_module(), {"submitted_phase_leaf": dict(sel, max_error="1e-12")}))
    assert tight["T"] >= bill["T"] and tight["Q"] >= bill["Q"]


def test_full_shave_signed_leaf_replaces_the_taps():
    plain = _priced(_full(_module()))
    signed = _priced(_full(_module(), {"submitted_phase_leaf": {"form": "signed_product",
                                                                "schema": SCHEMA}}))
    assert signed["phase_leaf"]["walk"]["signed_leaf"] is True
    assert int(signed["rotations"]) < int(plain["rotations"])   # x+z per leaf, not the taps
    assert int(signed["base_T"]) > int(plain["base_T"])         # its 4xz Toffolis
    assert signed["Q"] > plain["Q"]                             # its clean ancillas


def test_full_shave_leaf_beside_a_kick_form_is_refused():
    reply = _full(dict(_module(), kick_form="b2u"),
                  {"submitted_phase_leaf": {"form": "uniform", "schema": SCHEMA}})
    assert reply["ok"] is False and reply["reason"] == "phase_leaf_beside_kick_form"


def test_full_shave_b3_states_its_sites_against_the_atlas():
    reply = _full(dict(_module(), kick_form="b3"))
    assert reply["ok"] is False and reply["reason"] == "kick_b3_atlas", reply.get("reason")
    sites = int(reply["kick_sites"])
    assert sites > reply["atlas_max_sites"] == 2_249_999_999
    assert int(reply["required_ppb"]) == -(-sites // 225)


def test_adaptive_b3_primitive_is_the_b3_kick_walk():
    prim = {"submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "pp",
                                    "backend": "adaptive-b3"}}
    leaf = _priced(_run({"board": "pp", "request": _module(), "submitted": prim}))
    kick = _priced(_run({"board": "pp", "request": dict(_module(), kick_form="b3")}))
    assert (leaf["Q"], leaf["T"]) == (kick["Q"], kick["T"])
    # On the full board the primitive kicks the ancilla-free run under the finest fitting atlas.
    full = _priced(_full(_module(), prim))
    plain = _priced(_full(_module()))
    assert full["Q"] == plain["Q"]
    assert full["atlas"]["id"] == "2^-45"
    assert full["kick_sites"] == 177_510_263_246


def test_full_shave_b2_primitive_kicks_every_walk_rotation():
    prim = {"submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "pp",
                                    "backend": "catalytic-b2"}}
    plain = _priced(_full(_module()))
    b2 = _priced(_full(_module(), prim))
    # Every tap site of the walk is one B2u kick (ForShor `formOf .catalyticB2 = .b2u`), on W - 3 resident
    # catalyst qubits plus as many carries live inside each kick: no rotation is left to synthesise.
    k = b2["kick"]
    assert k["form"] == "b2u" and b2["primitive"]["backend"] == "catalytic-b2"
    assert k["catalyst"] == k["carries"] == k["W"] - 3 and k.get("external_sites", 0) == 0
    assert b2["T"] < plain["T"] and b2["Q"] > plain["Q"]
    assert b2["Q"] == b2["registers"] + max(b2["phasePeaks"]) + k["catalyst"]


def test_pp_shave_cma_leaf_has_a_circuit_record():
    sel = {"form": "cma", "max_error": "1e-9", "max_leaf_bits": 16, "schema": SCHEMA}
    _priced(_run({"board": "pp", "request": _module(), "submitted": {"submitted_phase_leaf": sel}}))


# ----------------------------------------------------------------- hybrid scaled member

def _hybrid(route, adder):
    request = _module("grow")
    if adder:
        request["adder"] = adder
    qft = {"data": {"backend": "catalytic", "max_error": "2e-7", "target": "approximate"},
           "work": {"backend": "catalytic", "max_error": "2e-7", "target": "approximate"},
           "comparator": {"backend": "catalytic", "target": "exact"}}
    sub = {"submitted_comparator": "HRS-PP-hybrid",
           "submitted_full_run": {"design": {"qft": qft, "schema": "forshor.design-local/v1"},
                                  "schema": "forshor.full-run-selection/v1"},
           "submitted_hybrid_approx_ct": {c: {"cut": "truncated", "t": 33}
                                          for c in ("accum", "carry", "low", "wide")}
           | {"schema": "forshor.hybrid-approx-ct/v2"},
           "submitted_hybrid_step3": "flag_carry", "submitted_readout": "semiclassical"}
    if route != "A":
        sub["submitted_scaled_catalytic_route"] = route
    reply = _full(request, sub)
    _priced(reply)
    rows = [a for a in reply["bill"]["attribution"] if a.get("slot") == "cmpLowM"]
    assert len(rows) == 1 and rows[0]["calls"] == ROUNDS_CALLS
    return reply["bill"], rows[0]


def _node_sizes(n):
    out, todo = {}, {n: 1}
    while todo:
        m = max(todo)
        k = todo.pop(m)
        if m < 2:
            continue
        out[m] = out.get(m, 0) + k
        for h in (m // 2, m - m // 2):
            todo[h] = todo.get(h, 0) + k
    return out


def _add(L, gidney):
    return 0 if L < 2 else (L - 1 if gidney else 2 * L - 3)


def _member(route, gidney):
    n = WORK
    if route == "A":
        return sum(_add(L, gidney) for L in range(1, n)) + n * (n - 1)
    total = 0
    for m, k in _node_sizes(n).items():
        l, r = m // 2, m - m // 2
        mul = 2 * sum(_add(m - 1 - i, gidney) for i in range(r))
        rows = sum(2 * (m - i) - 1 for i in range(l))
        total += k * (mul + rows)
    return total


@pytest.mark.parametrize("route", ["A", "B-ext"])
def test_scaled_member_follows_the_declared_adder(route):
    assert _member("A", True) == 8_256_747 and _member("B-ext", True) == 16_478_094
    cu_bill, cu = _hybrid(route, None)
    gi_bill, gi = _hybrid(route, "gidney")
    assert cu["source"]["adder"] == "cuccaro" and gi["source"]["adder"] == "gidney"
    assert int(gi["per_call_base"]) == 4 * _member(route, True)
    assert int(cu["per_call_base"]) == 4 * _member(route, False)
    assert cu["workspace"] == gi["workspace"] + 2


@pytest.mark.parametrize("route", ["B-Y", "B-pp"])
def test_gradient_only_members_are_the_same_under_both_adders(route):
    _, cu = _hybrid(route, None)
    _, gi = _hybrid(route, "gidney")
    assert (cu["per_call_base"], cu["workspace"]) == (gi["per_call_base"], gi["workspace"])


# ----------------------------------------------------------------- PTP signed_product leaf

STARTER_PTP_BAND = {
    "k": 4, "threshold": 520,
    "points": [[False, 0], [False, 1], [False, -1], [True, 0], [True, 2],
               [True, -2], [False, 2], [False, -2], [False, -4], [False, 4]],
    "ops": [[3, 2, 0, 0, 0], [3, 1, 3, 0, 0], [3, 1, 2, 0, 0], [2, 2], [0, 2, 1],
            [3, 2, 1, 0, 0], [2, 2], [4, 0], [4, 1], [4, 2], [4, 3], [2, 2],
            [3, 2, 1, 0, 0], [3, 2, 3, 1, 2], [3, 2, 3, 0, 0], [3, 1, 0, 0, 1],
            [3, 1, 0, 0, 0], [0, 1, 1], [3, 1, 2, 0, 0], [0, 2, 1], [3, 2, 3, 0, 1],
            [3, 2, 3, 0, 0], [0, 2, 1], [3, 2, 1, 1, 0], [4, 1], [4, 2], [2, 2],
            [3, 2, 1, 0, 0], [1, 2, 2], [3, 1, 2, 0, 2], [3, 1, 2, 0, 1], [0, 2, 2],
            [3, 2, 0, 1, 4], [3, 2, 0, 0, 0], [3, 1, 3, 0, 4], [3, 1, 3, 1, 0],
            [1, 1, 1], [3, 1, 0, 1, 4], [3, 1, 0, 0, 0], [0, 2, 1], [3, 2, 1, 1, 0],
            [4, 1], [4, 2], [0, 2, 1], [3, 2, 1, 0, 2], [3, 2, 1, 0, 1], [1, 2, 3],
            [0, 1, 1], [3, 1, 2, 1, 2], [3, 1, 2, 0, 0], [0, 1, 2], [3, 1, 0, 0, 1],
            [3, 1, 0, 0, 0], [3, 2, 3, 0, 3], [3, 2, 3, 0, 2], [0, 2, 2],
            [3, 2, 0, 1, 2], [3, 2, 0, 0, 0], [3, 1, 3, 0, 5], [3, 1, 3, 0, 4],
            [2, 1], [4, 1], [4, 2], [2, 1], [3, 1, 2, 0, 0], [1, 1, 3],
            [3, 2, 1, 1, 2], [3, 2, 0, 1, 0], [1, 2, 4], [3, 1, 3, 1, 4]],
}


def _starter_ptp():
    return {
        "mode": "PhaseTripleProduct",
        "exact_widths": True,
        "scratch_negation": False,
        "overflow": "grow",
        "bands": [copy.deepcopy(STARTER_PTP_BAND)],
    }


def test_ptp_signed_product_leaf_prices():
    plain = _priced(_run({"board": "ptp", "request": _starter_ptp()}))
    signed = _priced(_run({
        "board": "ptp",
        "request": _starter_ptp(),
        "submitted": {"submitted_phase_leaf": {"form": "signed_product", "schema": SCHEMA}},
    }))
    a = signed["attribution"]
    # 100 leaves of width 138: each signed shell saves 56*w - 32 = 7696 T and 2*w - 1 = 275 Q.
    assert a["shapes"] == {"138": 100}
    assert a["shell_saving_T"] == 100 * (56 * 138 - 32)
    assert signed["Q"] == plain["Q"] - (9 * 138 - (7 * 138 + 1))
    assert abs((plain["T"] - signed["T"]) - a["shell_saving_T"]) < 1e-6


def test_ptp_signed_with_aqft_driver_refused():
    reply = _run({
        "board": "ptp",
        "request": _starter_ptp(),
        "submitted": {
            "submitted_phase_leaf": {"form": "signed_product", "schema": SCHEMA},
            "submitted_aqft_driver": {
                "schema": "forshor.aqft-driver/v1",
                "exponent": {"driver": "arithmetic_ct", "t": 16},
            },
        },
    })
    assert reply["ok"] is False


def test_ptp_signed_with_catalytic_step_refused():
    reply = _run({
        "board": "ptp",
        "request": _starter_ptp(),
        "submitted": {
            "submitted_phase_leaf": {"form": "signed_product", "schema": SCHEMA},
            "submitted_full_run": {
                "schema": "forshor.full-run-selection/v1",
                "design": {
                    "schema": "forshor.design-local/v1",
                    "qft": {},
                    "phase_product": {"step2": {"backend": "catalytic", "max_error": "1e-6"}},
                },
            },
        },
    })
    assert reply["ok"] is False
