"""Composed (full) board checks at the board's sizes.

Fixtures:
``af_n2048.json`` (an ancilla-free design at the board's sizes) and
``catalytic_cutoff16_n2048.json`` (a catalytic step 2 with ``max_leaf_bits: 16``).

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_board_options.py -q
"""
import copy
import json
import os
import subprocess

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")
SIGNED = {"form": "signed_product", "schema": "forshor.phase-leaf/v1"}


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


def _inst(reply):
    ev = reply.get("evaluations") or []
    assert ev and ev[0].get("instances"), f"refused: {reply.get('reason')}"
    return ev[0]["instances"][0]


def _fixture(name):
    with open(os.path.join(FIX, name)) as f:
        return json.load(f)


def _parts(inst):
    return {p["role"]: p for p in inst["ledger"]["parts"]}


def test_catalytic_cutoff_is_priced():
    inst = _inst(_run(_fixture("catalytic_cutoff16_n2048.json")))
    assert int(inst["charges"]["base_T"]) > 0


def test_signed_leaf_on_ancilla_free_design_is_a_real_circuit():
    plain = _inst(_run(_fixture("af_n2048.json")))
    req = _fixture("af_n2048.json")
    req["leaf"] = SIGNED
    signed = _inst(_run(req))
    p0, p1 = _parts(plain), _parts(signed)
    for role in ("step1", "step2", "step4", "step5", "scratch"):
        b0, r0 = int(p0[role]["base_T"]), int(p0[role]["rotations"])
        b1, r1 = int(p1[role]["base_T"]), int(p1[role]["rotations"])
        assert b1 > b0 > 0, role          # the shell's Toffolis are charged
        assert r1 < r0, role              # its x+z rotations replace x*z taps
        assert p1[role]["phase_extra"] > p0[role]["phase_extra"], role  # its workspace is held
    assert signed["Q_live"] >= plain["Q_live"]


@pytest.mark.parametrize("profile,changed", [
    ("quotient-exact", False), ("quotient-catalytic", True),
    ("quotient-banded-data-catalytic-work", True),
    ("quotient-fallback-data-catalytic-work", True), ("quotient-step2-fallback", True)])
def test_quotient_profiles_are_priced(profile, changed):
    def price(mult):
        req = _fixture("af_n2048.json")
        req.pop("fourier")
        req["multiplier"] = mult
        return _inst(_run(req))
    base = price("quotient_stream")
    got = price(profile)
    assert (got["charges"] != base["charges"]) == changed


def test_profile_conflicting_with_explicit_fourier_is_refused():
    req = _fixture("af_n2048.json")
    req["multiplier"] = "quotient-exact"     # fixture's own Fourier differs from the profile's
    assert _run(req)["reason"] == "multiplier_profile_conflict"


def test_step4_transform_beside_quotient_stream_is_refused_up_front():
    req = _fixture("af_n2048.json")
    req["multiplier"] = "quotient_stream"
    req.pop("sizes")                         # no evaluation: the refusal is at parse time
    req["transforms"] = {"modulus": "3", "catalytic": {"step4": {"max_error": "1e-4"}}}
    assert _run(req)["reason"] == "quotient_has_no_step4"


def test_error_ledger_stays_below_half_delta():
    req = _fixture("af_n2048.json")
    reply = _run(req)                        # default pool: derived so the ledger fits
    ev = reply["evaluations"][0]
    assert ev["additional_loss_ceiling_ppb"] < 5_000_000
    assert reply["derived_pool_ppb"] == ev["instances"][0]["error"]["conditional_residual_ppb"]
    req["pool_ppb"] = 5_000_000              # a declared pool is never shrunk
    assert _run(req)["reason"] == "error_limit"
    req.pop("pool_ppb")
    req["fourier"]["data"]["max_error"] = "9e-1"
    assert _run(req)["reason"] == "error_limit"


def test_order_finding_board_flag():
    reply = _run(_fixture("af_n2048.json"))
    assert reply["evaluations"][0]["order_finding_board"] is True
    req = _fixture("af_n2048.json")
    req["sizes"] = [{"n": 1024, "work": 1200, "rounds": 2047}]
    reply = _run(req)
    assert reply["evaluations"][0]["order_finding_board"] is False


def _negate(s):
    from sim.negation import priced_negation
    return priced_negation(s, "oneQubit")[0]


@pytest.mark.parametrize("adder", [None, "gidney"])
def test_template_adders_follow_the_adder_law(adder):
    """The template's own (n+1)-bit and four scratch-width adds are priced by
    the same adder circuit as every product add: Cuccaro (2e-3 Toffoli, 1
    ancilla) by default, Gidney (e-1 ANDs, e-1 ancillas) when the modules ask."""
    req = _fixture("af_n2048.json")
    if adder:
        for m in req["modules"].values():
            m["adder"] = adder
    own = _parts(_inst(_run(req)))["own"]
    n, s = 2048, int(own["reference"]["scratch_width"])
    if adder == "gidney":
        units, peak = n + 4 * (s - 1), s - 1
    else:
        units, peak = (2 * (n + 1) - 3) + 4 * (2 * s - 3), 3
    assert own["reference"]["adder"] == (adder or "cuccaro")
    assert int(own["per_call"]["base_T"]) == 4 * (units + 6 * _negate(s))
    assert own["phase_extra"] == peak


HWP = {"form": "hwp", "measured_uncompute": False, "r_cap": 8, "schema": "forshor.phase-leaf/v1"}


def test_hwp_leaf_on_ancilla_free_design_is_priced():
    # The shave step's rotations are carry taps, not product leaves: the
    # overlay replaces only what that step charged for them.
    plain = _inst(_run(_fixture("af_n2048.json")))
    req = _fixture("af_n2048.json")
    req["leaf"] = HWP
    hwp = _inst(_run(req))
    assert int(hwp["charges"]["rotations"]) < int(plain["charges"]["rotations"])
    assert int(hwp["charges"]["base_T"]) >= int(plain["charges"]["base_T"])


def test_top_level_leaf_on_a_signed_module_saves_once():
    # A design-wide leaf replaces each product leaf; a module's signed shell
    # must not be subtracted a second time on top of that replacement.
    req = _fixture("af_n2048.json")
    module = req["modules"][req["use"]["default"]]
    module["overflow"] = "grow"
    req["leaf"] = HWP
    plain = _inst(_run(copy.deepcopy(req)))
    module["leaf_method"] = "signed"
    signed = _inst(_run(req))
    assert int(signed["charges"]["base_T"]) >= int(plain["charges"]["base_T"])
    assert signed["charges"]["rotations"] == plain["charges"]["rotations"]


@pytest.mark.parametrize("max_error", ["1e-6", "1e-9", "1e-12"])
def test_all_catalytic_cma_full_board_is_one_circuit(max_error):
    # Every leaf catalytic: no synthesised rotation is left to absorb a
    # difference, so the circuit record must carry the net (shell-saved) count.
    req = _fixture("af_n2048.json")
    module = req["modules"][req["use"]["default"]]
    request = dict(copy.deepcopy(module), overflow="grow")
    request["bands"][1]["threshold"] = 14
    reply = _run({"board": "full", "experiment": True, "request": request,
                  "submitted": {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1",
                                                         "form": "cma", "max_error": max_error}}})
    assert reply["ok"] is True, reply.get("reason")
    check = reply["circuit_ir_check"]
    assert check["ok"] is True
    rotations = int(reply["bill"].get("rotations", 0))
    assert check["bill_T"] <= check["ir_T"] <= check["bill_T"] + max(rotations, 4)
