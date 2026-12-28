"""The full board's windowed modular exponentiation, through the binary.

The pinned numbers below are the published windowed construction's own: the native
schedule's T and its live peak, the T of the schedule that reads a short window first,
and the T the three native sites spend in one window. They are what a faithful
composition has to reproduce; none of them is a target this binary may be tuned to.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_binary_windowed.py -q
"""
import json
import os
import subprocess

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

NATIVE_T = 7949344108
NATIVE_PEAK = 887083
NATIVE_STRICT = 887084
SHORT_FIRST_T = 7950409068
NATIVE_SITE_SUM = 39399260

NATIVE_PP = "native-u2-2106x2049"
NATIVE_PTP = "native-u1u5-2049x2048x2106"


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


def design(runs, *, n=2048, pp=NATIVE_PP, ptp=NATIVE_PTP, readout="semiclassical",
           synthesis="ross_selinger", shifted_add=False, lookup=None, sites=None):
    return {
        "schema": "forshor.windowed/v1",
        "n": n,
        "runs": [{"count": c, "width": w} for c, w in runs],
        "lookup": lookup or {"select_swap": {"swap_bits": 7}},
        "sites": sites or {
            "u1": {"pinned": {"id": ptp}},
            "u2": {"pinned": {"id": pp}},
            "u5": {"pinned": {"id": ptp}},
        },
        "shifted_add": shifted_add,
        "readout": readout,
        "synthesis": synthesis,
    }


def request(runs, **kw):
    # the design is an option on the full board: it is the board's submitted modular
    # exponentiation, and no board named "windowed" exists
    return {"board": "full", "submitted": {"submitted_modexp": design(runs, **kw)}}


NATIVE_RUNS = [(14, 27), (143, 26)]
SHORT_FIRST_RUNS = [(1, 25), (15, 27), (141, 26)]


def _priced(runs, **kw):
    reply = _run(request(runs, **kw))
    assert reply.get("ok") is True, reply.get("reason")
    return reply


def test_native_schedule_parity():
    reply = _priced(NATIVE_RUNS)
    block = reply["receipt"]["windowed"]
    assert block["t_exact"] == f"{NATIVE_T}/1"
    assert block["peak_qubits"] == NATIVE_PEAK
    assert block["strict_qubits"] == NATIVE_STRICT
    assert reply["bill"]["Q"] == NATIVE_PEAK
    assert reply["bill"]["T_ceil"] == str(NATIVE_T)
    assert block["readout"]["t_kind"] == "exact"


def test_short_first_schedule_parity():
    block = _priced(SHORT_FIRST_RUNS)["receipt"]["windowed"]
    assert block["t_exact"] == f"{SHORT_FIRST_T}/1"
    assert block["peak_qubits"] == NATIVE_PEAK


def test_native_site_sum():
    block = _priced(NATIVE_RUNS)["receipt"]["windowed"]
    total = sum(int(s["t_exact"].split("/")[0]) for s in block["sites"])
    assert total == NATIVE_SITE_SUM
    assert [s["source"] for s in block["sites"]] == ["pinned"] * 3


def _closed(c):
    """The published closed form for one window of width c, sites apart."""
    return 8_803_668 + 4 * ((1 << (c - 7)) - 2) + 4 * ((1 << (c // 2)) + (1 << ((c + 1) // 2)) - 4)


def _equal_count_runs(c):
    """157 windows summing to the exponent, one of them c bits wide."""
    return [(1, c), (40 - c, 27), (116 + c, 26)]


def test_window_closed_form():
    """Every certified width costs the published closed form.

    Each schedule holds the same 157 windows, so the three sites, the readout and the
    catalyst cancel in the difference: what is left is the closed form alone.
    """
    base = 9
    base_t = int(_priced(_equal_count_runs(base))["receipt"]["windowed"]["t_exact"].split("/")[0])
    base_c = _closed(base) + (40 - base) * _closed(27) + (116 + base) * _closed(26)
    for c in range(9, 28):
        t = int(_priced(_equal_count_runs(c))["receipt"]["windowed"]["t_exact"].split("/")[0])
        want = _closed(c) + (40 - c) * _closed(27) + (116 + c) * _closed(26)
        assert t - base_t == want - base_c, c


def test_published_schedules_differ_by_the_closed_form():
    native = int(_priced(NATIVE_RUNS)["receipt"]["windowed"]["t_exact"].split("/")[0])
    short = int(_priced(SHORT_FIRST_RUNS)["receipt"]["windowed"]["t_exact"].split("/")[0])
    delta = (_closed(25) + 15 * _closed(27) + 141 * _closed(26)) - (
        14 * _closed(27) + 143 * _closed(26)
    )
    assert short - native == delta


def test_width_and_count_refusals():
    for runs, code in [
        ([(121, 26), (38, 25)], "window_count_uncertified"),
        ([(1, 28), (156, 26), (1, 12)], "window_width_out_of_range"),
        ([(256, 16)], "window_count_uncertified"),
    ]:
        reply = _run(request(runs))
        assert reply.get("ok") is False, runs
        assert reply["reason"] == code, (runs, reply["reason"])


def test_catalog_only_at_the_pinned_widths():
    reply = _run(request([(313, 26), (2, 27)], n=4096))
    assert reply.get("ok") is False
    assert reply["reason"] == "windowed_catalog_width"
    assert "pp/ptp policy site" in json.dumps(reply["refusal"])


def test_the_option_is_never_ranked_here():
    reply = _priced(NATIVE_RUNS)
    assert reply["rankable"] is False
    assert reply["receipt"]["windowed"]["rankable"] is False
    assert reply["option"] == "full.modexp.windowed.catalog"


def test_no_board_named_windowed():
    """The design is an option on the full board, not a new board."""
    out = subprocess.run(
        ["git", "diff", "17af88c", "--", "crates/forshor-cli/src/main.rs"],
        cwd=ROOT, capture_output=True, text=True,
    )
    if out.returncode != 0:
        pytest.skip("not a git checkout")
    added = [l for l in out.stdout.splitlines() if l.startswith("+")]
    assert not [l for l in added if '"windowed" =>' in l], added
    reply = _run({"board": "windowed", "submitted": {}})
    assert reply.get("ok") is not True
