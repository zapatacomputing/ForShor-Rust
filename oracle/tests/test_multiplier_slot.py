"""The multiplier-topology slot: the reference topology moved behind it prices the same.

* Each request below was priced by the binary built before the move; the
  replies are pinned next to them. Moving the reference pricer behind the slot
  changes no byte of any priced row.
* The reference topology is its own provider crate, registered with the
  workspace, and no provider depends on a sibling provider.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_multiplier_slot.py -q
"""
import json
import os
import subprocess
import tomllib

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIXTURES = os.path.join(ROOT, "oracle", "fixtures")
PROVIDER = "providers/forshor-provider-multiplier-reference"

PAIRS = [
    ("compose_reference.json", "compose_reference_v110.json"),
    ("compose_reference_coherent.json", "compose_reference_coherent_v110.json"),
]


def _fixture(name):
    with open(os.path.join(FIXTURES, name), encoding="utf-8") as f:
        return json.load(f)


def run_binary(name):
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    with open(os.path.join(FIXTURES, name), "rb") as f:
        raw = json.dumps(json.load(f), separators=(",", ":")).encode() + b"\n"
    p = subprocess.run([path, "--clean"], input=raw, capture_output=True, timeout=900)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _is_provider(name, rel):
    return "-provider-" in name or rel.split("/")[0] == "providers"


def acyclic_report():
    """Edges between workspace members, read from their manifests."""
    with open(os.path.join(ROOT, "Cargo.toml"), "rb") as f:
        members = tomllib.load(f)["workspace"]["members"]
    names, deps = {}, {}
    for rel in members:
        with open(os.path.join(ROOT, rel, "Cargo.toml"), "rb") as f:
            manifest = tomllib.load(f)
        names[manifest["package"]["name"]] = rel
        deps[manifest["package"]["name"]] = set(manifest.get("dependencies", {}))
    edges = {p: {d for d in ds if d in names} for p, ds in deps.items()}
    sibling = [(p, d) for p, ds in edges.items() for d in ds
               if _is_provider(p, names[p]) and _is_provider(d, names[d])]
    state, cycles = {}, []

    def visit(node, path):
        state[node] = 1
        for nxt in sorted(edges[node]):
            if state.get(nxt) == 1:
                cycles.append(path + [nxt])
            elif nxt not in state:
                visit(nxt, path + [nxt])
        state[node] = 2

    for node in sorted(edges):
        if node not in state:
            visit(node, [node])
    return {"sibling_provider_edges": len(sibling), "sibling": sibling,
            "cycles": len(cycles), "cycle_paths": cycles,
            "provider_users": sorted(p for p, ds in edges.items()
                                     if "forshor-provider-multiplier-reference" in ds)}


@pytest.mark.parametrize("request_name,pinned_name", PAIRS)
def test_reference_topology_through_slot_is_byte_identical(request_name, pinned_name):
    """Moving the reference pricer behind the slot changes no byte of any priced row."""
    before = _fixture(pinned_name)
    after = run_binary(request_name)
    assert before.get("ok", True) and before["evaluations"], "the pinned reply must be a priced reply"
    assert after["evaluations"] == before["evaluations"]
    assert after["plan_sha256"] == before["plan_sha256"]
    # `edition` names the build; every other field of the reply is unchanged
    strip = lambda r: {k: v for k, v in r.items() if k != "edition"}
    assert strip(after) == strip(before)


def test_pinned_requests_cover_both_overflows_both_readouts_and_the_slot_widths():
    seen = {"overflow": set(), "readout": set(), "n": set(), "multi": False}
    for request_name, _ in PAIRS:
        req = _fixture(request_name)
        seen["overflow"] |= {m["overflow"] for m in req["modules"].values()}
        seen["readout"].add(req["readout"])
        seen["n"] |= {s["n"] for s in req["sizes"]}
        seen["multi"] |= any("exponents" in s for s in req["sizes"])
    assert seen["overflow"] == {"grow", "shave"}
    assert seen["readout"] == {"coherent", "semiclassical"}
    # widths inside the order-finding geometry go through the slot, the rest stay in-crate
    assert {128, 2048} <= seen["n"] and min(seen["n"]) >= 128
    assert seen["multi"]


def test_reference_provider_is_a_registered_crate():
    with open(os.path.join(ROOT, "Cargo.toml"), "rb") as f:
        members = tomllib.load(f)["workspace"]["members"]
    assert PROVIDER in members
    with open(os.path.join(ROOT, PROVIDER, "Cargo.toml"), "rb") as f:
        deps = set(tomllib.load(f)["dependencies"])
    assert "forshor-cli" not in deps
    assert not any("-provider-" in d for d in deps), deps


def test_slot_registry_has_no_sibling_edges():
    report = acyclic_report()
    assert report["sibling_provider_edges"] == 0, report["sibling"]
    assert report["cycles"] == 0, report["cycle_paths"]
    # only the consumer holds the provider; no generic crate depends on it
    assert report["provider_users"] == ["forshor-cli"]
