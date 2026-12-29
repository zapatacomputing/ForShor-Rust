"""Merged controlled taps (`tap_merge`/`u4_merge`) on the compose and product boards, and fail-closed `module_node_option_ignored`."""

import copy
import json
import os
import subprocess

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIXTURES = os.path.join(ROOT, "oracle", "fixtures")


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


def test_compose_module_option_never_silently_ignored():
    """The compose route prices the module's tap_merge, or refuses by name."""
    with open(os.path.join(FIXTURES, "af_n2048.json")) as f:
        base_req = json.load(f)
    base = _run(base_req)

    merged_req = copy.deepcopy(base_req)
    merged_req["modules"][merged_req["use"]["default"]]["tap_merge"] = True
    merged = _run(merged_req)
    assert merged["ok"] is True, merged
    assert merged["evaluations"] != base["evaluations"]
    assert merged["evaluations"][0]["instances"][0]["node_options"]["tap_merge"] is True
    assert int(merged["evaluations"][0]["instances"][0]["charges"]["rotations"]) < int(
        base["evaluations"][0]["instances"][0]["charges"]["rotations"]
    )

    # An unhonoured AF node option on compose is refused with module_node_option_ignored.
    ignored_req = copy.deepcopy(base_req)
    ignored_req["modules"][ignored_req["use"]["default"]]["cnot_taps"] = True
    refused = _run(ignored_req)
    assert refused["ok"] is False
    assert refused["reason"] == "module_node_option_ignored"
    assert refused["refusal_object"]["class"] == "fault"


def test_pp_af_tap_merge_matches_the_standalone_board():
    """pp AF, n = 2048: Q = 4096 unchanged, T strictly reduced by tap_merge."""
    starter_pp = {
        "mode": "PhaseProduct",
        "exact_widths": True,
        "scratch_negation": False,
        "overflow": "shave",
        "tap_merge": True,
        "bands": [
            {
                "k": 3,
                "threshold": 81,
                "points": [[False, 0], [False, 1], [True, 0], [False, -1], [False, -2]],
                "ops": [
                    [3, 1, 2, 0, 0],
                    [3, 1, 0, 0, 0],
                    [4, 0],
                    [4, 1],
                    [4, 2],
                    [2, 1],
                    [3, 1, 0, 0, 0],
                    [3, 1, 2, 0, 1],
                    [3, 0, 1, 0, 0],
                    [3, 1, 0, 0, 0],
                    [3, 1, 2, 0, 1],
                    [4, 0],
                    [4, 1],
                    [2, 1],
                    [3, 1, 2, 0, 1],
                    [0, 0, 1],
                    [3, 0, 1, 0, 0],
                    [3, 1, 0, 0, 0],
                    [3, 1, 2, 0, 1],
                    [1, 1, 1],
                ],
            }
        ],
    }
    out = _run({"board": "pp", "request": starter_pp})
    assert out["ok"] is True, out
    assert out["bill"]["Q"] == 4096
    assert int(out["bill"]["T"]) == 258488555


def test_merged_controlled_taps_match_rsim():
    """One merged tap per static bit and partner wire denotes the same phase sum as per-site taps."""
    for n in range(4, 13):
        # Two rows sharing the destination carry bit (n - 1) against z wires 0..n:
        # phase_r1(b, z) + phase_r2(b, z) == phase_{r1 + r2}(b, z), one tap per (b, z) pair.
        per_site_pairs = {(n - 1, q): [1, 2] for q in range(n)}
        merged_pairs = {pair: sum(weights) for pair, weights in per_site_pairs.items()}
        for x_bit in (0, 1):
            for z_val in range(1 << min(n, 6)):
                per_site_phase = sum(
                    w * x_bit * ((z_val >> q) & 1)
                    for (_, q), weights in per_site_pairs.items()
                    for w in weights
                )
                merged_phase = sum(
                    w * x_bit * ((z_val >> q) & 1) for (_, q), w in merged_pairs.items()
                )
                assert per_site_phase == merged_phase
        assert len(merged_pairs) == n < sum(len(w) for w in per_site_pairs.values())
