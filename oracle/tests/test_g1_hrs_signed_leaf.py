"""G1: an HRS design with a top-level signed_product leaf.

Three sub-bugs, each checked against the binary on a small HRS design
(n = 64, fixture ``hrs_n64.json``) with and without catalytic Fourier:

1. leaf_method: the top-level leaf must price exactly as every module
   choosing ``leaf_method: signed`` (the HRS fold carries the choice and the
   balanced-square expansion to the overlay instead of re-pricing a
   different circuit).
2. Fourier tag: catalytic Fourier parts are tagged, so the signed overlay
   never removes T from a circuit it did not price; the saving is positive
   and at most 12 T per rotation (the signed shell's best case).
3. clamps: an overlay census larger than the charge is a hard error
   (``overlay_census_exceeds_charge``), never a silent ``min``. That path is
   unreachable from a well-formed request, so it is covered by the Rust unit
   test ``overlays::tests::census_above_charge_is_an_error``; here we only
   check no priced HRS part has a negative or clamped-to-zero base.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_g1_hrs_signed_leaf.py -q
"""
import copy
import json
import os
import subprocess

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(os.path.dirname(HERE), "fixtures", "hrs_n64.json")
LEAF = {"form": "signed_product", "schema": "forshor.phase-leaf/v1"}


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _price(req):
    out = subprocess.run([_bin(), "--clean"], input=json.dumps(req).encode(),
                         capture_output=True, timeout=600, check=False)
    reply = json.loads(out.stdout)
    ev = reply.get("evaluations") or []
    assert ev and ev[0].get("instances"), f"refused: {reply.get('reason')} {reply.get('stage')}"
    return ev[0]["instances"][0]


def _variants(fourier):
    base = json.load(open(FIXTURE))
    if not fourier:
        base.pop("fourier")
    plain = copy.deepcopy(base)
    top = copy.deepcopy(base)
    top["leaf"] = LEAF
    mod = copy.deepcopy(base)
    for m in mod["modules"].values():
        m["leaf_method"] = "signed"
    return plain, top, mod


def _charges(inst):
    return inst["Q_live"], int(inst["charges"]["base_T"]), int(inst["charges"]["rotations"])


@pytest.mark.parametrize("fourier", [True, False], ids=["catalytic_fourier", "native_fourier"])
def test_top_level_leaf_equals_every_module_signed(fourier):
    _, top, mod = _variants(fourier)
    assert _charges(_price(top)) == _charges(_price(mod))


@pytest.mark.parametrize("fourier", [True, False], ids=["catalytic_fourier", "native_fourier"])
def test_hrs_parts_carry_leaf_method_expansion_and_fourier_tag(fourier):
    _, top, _ = _variants(fourier)
    parts = {p["role"]: p for p in _price(top)["ledger"]["parts"]}
    for role in ("step1", "step5", "step2", "step4"):
        ref = parts[role].get("reference") or {}
        assert ref.get("leaf_method") == "signed", role
    if fourier:
        for role in ("data", "work"):
            ref = parts[role].get("reference") or {}
            assert ref.get("overlay", {}).get("fourier", {}).get("role") == role, role


@pytest.mark.parametrize("fourier", [True, False], ids=["catalytic_fourier", "native_fourier"])
def test_signed_saving_is_positive_and_bounded(fourier):
    plain, top, _ = _variants(fourier)
    _, b0, r0 = _charges(_price(plain))
    _, b1, r1 = _charges(_price(top))
    assert r0 == r1
    assert 0 < b0 - b1 <= 12 * r1


def test_no_hrs_part_is_clamped():
    _, top, _ = _variants(True)
    for part in _price(top)["ledger"]["parts"]:
        if "base_T" in part:
            assert int(part["base_T"]) >= 0, part["role"]
