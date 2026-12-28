"""The rule table rows for the option refusals, and `--hosted-rules` on a raw local run."""

import json
import subprocess

import pytest

# Codes that the hosted intake refuses (or a later check emits) and the layers that apply each today.
HOSTED_ONLY = {
    "split_step_compare_not_offered": {"starter", "check_build", "intake", "exporter"},
    "compose_ancilla_free_not_offered": {"starter", "check_build", "intake"},
    "tap_merge_not_offered": {"starter", "check_build", "intake"},
    "delta_not_preset": {"starter", "intake"},
}
NEW_CODES = {"module_node_option_ignored": "fault", "census_budget_exceeded": "limit",
             "ancilla_free_census_mismatch": "fault"}


def _run(binary, args, request=None):
    raw = b"" if request is None else (json.dumps(request, separators=(",", ":")) + "\n").encode()
    p = subprocess.run([binary, *args], input=raw, capture_output=True, timeout=600)
    return p.stdout.decode().strip().splitlines()[-1]


@pytest.fixture(scope="module")
def rows(fsbin):
    doc = json.loads(_run(fsbin, ["rules", "--json"]))
    assert doc["schema"] == "forshor.rules/v1"
    return {r["id"]: r for r in doc["rules"]}


def _compose(multiplier):
    return {"board": "compose", "contract_version": 1, "modules": {"A": "leaf"},
            "use": {"default": "A"}, "readout": "semiclassical",
            "leaf": {"form": "signed_product", "schema": "forshor.phase-leaf/v1"},
            "multiplier": multiplier,
            "sizes": [{"n": 8, "work": 9, "rounds": 15}]}


def test_rankable_iff_lean_and_build_digest(rows):
    for r in rows.values():
        assert r["rankable"] == bool(r.get("lean") and r.get("s4_build_sha256")), r["id"]


@pytest.mark.parametrize("code,layers", sorted(HOSTED_ONLY.items()))
def test_hosted_only_rows(rows, code, layers):
    r = rows[code]
    assert r["class"] == "rule"
    assert set(r["applies_to"]) == layers and "binary" not in r["applies_to"]
    assert r["rankable"] is False and "lean" not in r and "s4_build_sha256" not in r
    assert r["message"].strip() and r["fix"].strip()


def test_shave_options_row_names_the_adder_refusal(rows):
    r = rows["shave_options"]
    assert {"binary", "starter", "intake"} <= set(r["applies_to"])
    assert "gidney" in r["fix"]


@pytest.mark.parametrize("code,cls", sorted(NEW_CODES.items()))
def test_new_codes_registered(rows, code, cls):
    assert rows[code]["class"] == cls and rows[code]["rankable"] is False
    assert rows[code]["message"].strip() and rows[code]["fix"].strip()


def test_census_budget_message_mentions_operations(rows):
    assert "operations" in rows["census_budget_exceeded"]["message"]


def test_plain_run_prices_split_step_compare(fsbin):
    reply = json.loads(_run(fsbin, ["--clean"], _compose("split_step_compare")))
    assert reply.get("ok") is True, str(reply)[:300]


def test_hosted_rules_refuses_split_step_compare(fsbin, rows):
    reply = json.loads(_run(fsbin, ["--clean", "--hosted-rules"], _compose("split_step_compare")))
    assert reply["ok"] is False and reply["reason"] == "split_step_compare_not_offered", reply
    obj = reply["refusal_object"]
    row = rows["split_step_compare_not_offered"]
    assert (obj["code"], obj["class"], obj["rule_id"]) == (row["id"], "rule", row["id"])
    assert (obj["message"], obj["fix"]) == (row["message"], row["fix"])


@pytest.mark.parametrize("mult", [{"topology": "splitCompare"}, {"profile": "split-step4-kicks"}, "splitStep4Kicks"])
def test_hosted_rules_refuses_every_split_spelling(fsbin, mult):
    reply = json.loads(_run(fsbin, ["--clean", "--hosted-rules"], _compose(mult)))
    assert reply["reason"] == "split_step_compare_not_offered", reply


def test_hosted_rules_leaves_reference_multiplier_alone(fsbin):
    plain = _run(fsbin, ["--clean"], _compose("reference"))
    hosted = _run(fsbin, ["--clean", "--hosted-rules"], _compose("reference"))
    assert plain == hosted


def test_hosted_rules_refuses_tap_merge_and_gidney_shave(fsbin):
    req = {"board": "pp", "tap_merge": True}
    assert json.loads(_run(fsbin, ["--clean", "--hosted-rules"], req))["reason"] == "tap_merge_not_offered"
    req = {"board": "pp", "mode": "PhaseProduct", "overflow": "shave", "adder": "gidney"}
    assert json.loads(_run(fsbin, ["--clean", "--hosted-rules"], req))["reason"] == "shave_options"


def test_hosted_rules_refuses_delta_outside_the_presets(fsbin):
    req = _compose("reference")
    req["delta"] = "5e-3"
    assert json.loads(_run(fsbin, ["--clean", "--hosted-rules"], req))["reason"] == "delta_not_preset"
    req["delta"] = "10e-3"  # an exact spelling of a preset is that preset
    assert json.loads(_run(fsbin, ["--clean", "--hosted-rules"], req)).get("reason") != "delta_not_preset"
