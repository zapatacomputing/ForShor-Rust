"""Typed ancilla-free census site kinds (`composeSpec.ancillaFree`) and `ancilla_free_census_mismatch`."""

import copy
import json
import os
import subprocess

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIXTURES = os.path.join(ROOT, "oracle", "fixtures")

CENSUS_KINDS = {
    "internal_borrow",
    "quotient_stream_w1",
    "quotient_stream_eliminated",
    "quotient_profile",
    "kick_b2u",
    "kick_b2r",
    "signed_shell",
    "hrs_pp",
    "catalytic_part",
}


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run(
        [_bin(), "--clean"],
        input=(json.dumps(req, separators=(",", ":")) + "\n").encode(),
        capture_output=True,
        timeout=600,
    )
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _case_request(case):
    with open(os.path.join(FIXTURES, "af_n2048.json")) as f:
        req = json.load(f)
    with open(os.path.join(FIXTURES, "catalytic_cutoff16_n2048.json")) as f:
        mod_n = json.load(f)["transforms"]["modulus"]
    if case == "compose_af_signed_leaf":
        req["leaf"] = {"form": "signed_product", "schema": "forshor.phase-leaf/v1"}
    elif case == "compose_af_hrs":
        req["comparator"] = {"kind": "hrs", "step3": "flag_carry"}
    elif case == "compose_af_catalytic_step1":
        req["transforms"] = {
            "modulus": mod_n,
            "base": "2",
            "catalytic": {"step1": {"max_error": "1e-9"}},
        }
    elif case == "compose_af_kick_step2":
        req["transforms"] = {
            "modulus": mod_n,
            "selective_kick": {"step2": {"max_gradient_bits": 16}},
        }
    elif case == "compose_af_quotient":
        req["multiplier"] = "quotient_stream"
    else:
        raise ValueError(case)
    return req


CASES = [
    ("compose_af_signed_leaf", 8944),
    ("compose_af_hrs", 4547),
    ("compose_af_catalytic_step1", 9011),
    ("compose_af_kick_step2", 8960),
    ("compose_af_quotient", 4547),
]


@pytest.mark.parametrize("case,q_live", CASES)
def test_af_option_is_priced_with_a_typed_census_kind(case, q_live):
    out = _run(_case_request(case))["evaluations"][0]
    assert out["instances"][0]["Q_live"] == q_live
    assert all(s["kind"] in CENSUS_KINDS for s in out["composeSpec"]["ancillaFree"])


def test_site_priced_off_its_kernel_is_refused():
    req = _case_request("compose_af_quotient")
    req["composeSpec"] = {
        "ancillaFree": [{"role": "step1", "kind": "grow", "count": 4095, "base_T": "0", "rotations": "0"}]
    }
    reply = _run(req)
    assert reply["ok"] is False
    assert reply["reason"] == "ancilla_free_census_mismatch"
    assert reply["refusal_object"]["code"] == "ancilla_free_census_mismatch"
