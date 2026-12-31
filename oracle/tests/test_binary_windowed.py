"""The full board's windowed modular exponentiation, through the binary.

The pinned numbers below are the published windowed construction's own: the native
schedule's T and its live peak, the T of the schedule that reads a short window first,
and the T the three native sites spend in one window. They are what a faithful
composition has to reproduce; none of them is a target this binary may be tuned to.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_binary_windowed.py -q
"""
import gzip
import hashlib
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
           synthesis="ross_selinger", shifted_add=False, lookup=None, sites=None,
           site_eps=None, readout_eps=None):
    body = {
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
    if site_eps is not None:
        body["site_eps"] = site_eps
    if readout_eps is not None:
        body["readout_eps"] = readout_eps
    return body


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
    sites = block["sites"]
    assert sorted(sites) == ["U1", "U2", "U5"]
    total = sum(int(sites[r]["t_exact"].split("/")[0]) for r in sites)
    assert total == NATIVE_SITE_SUM
    assert [sites[r]["source"] for r in ("U1", "U2", "U5")] == ["pinned"] * 3
    assert sites["U2"]["id"] == NATIVE_PP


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
    # 1024 bits is inside the certified precisions, but the catalog was pinned at 2048
    reply = _run(request([(78, 26), (1, 20)], n=1024))
    assert reply.get("ok") is False
    assert reply["reason"] == "windowed_catalog_width"
    assert "pp/ptp policy site" in json.dumps(reply["refusal"])


def _pp_template():
    p = os.path.join(ROOT, "crates/forshor-cli/tests/data/design_pp_parity/requests/template_pp.json")
    with open(p, "r", encoding="utf-8") as f:
        return json.load(f)["request"]


def _ptp_template():
    p = os.path.join(ROOT, "crates/forshor-cli/tests/data/design_pp_parity/requests/template_ptp.json")
    with open(p, "r", encoding="utf-8") as f:
        return json.load(f)["request"]


def test_a_modulus_above_the_certified_precisions_waits():
    # With pinned catalog sites at n=4096 (k=3, work_pad=67), the catalog refuses on width:
    reply = _run(request([(313, 26), (2, 27)], n=4096))
    assert reply.get("ok") is False
    assert reply["reason"] == "windowed_catalog_width"
    # With policy sites and site_eps, the binary prices at kMin(4096)=3 with class="wait":
    policy_sites = {
        "u1": {"policy": {"board": "ptp", "policy": _ptp_template()}},
        "u2": {"policy": {"board": "pp", "policy": _pp_template()}},
        "u5": {"policy": {"board": "ptp", "policy": _ptp_template()}},
    }
    eps = [{"num": "1", "den": "1000000"}] * 3
    reply_pol = _run(request([(313, 26), (2, 27)], n=4096, sites=policy_sites, site_eps=eps))
    assert reply_pol.get("ok") is True, reply_pol
    assert reply_pol["reason"] == "windowed_precision_schedule_pending"
    assert reply_pol["class"] == "wait"
    assert reply_pol["receipt"]["windowed"]["precision_schedule"]["k"] == 3


def test_user_policy_sites_and_lookups_through_binary():
    policy_sites = {
        "u1": {"policy": {"board": "ptp", "policy": _ptp_template()}},
        "u2": {"policy": {"board": "pp", "policy": _pp_template()}},
        "u5": {"policy": {"board": "ptp", "policy": _ptp_template()}},
    }
    # Missing site_eps -> window_site_eps_required with suggested triple:
    missing = _run(request(NATIVE_RUNS, sites=policy_sites))
    assert missing.get("ok") is False
    assert missing["reason"] == "window_site_eps_required"

    eps = [{"num": "1", "den": "1000000"}] * 3
    priced = _priced(NATIVE_RUNS, sites=policy_sites, site_eps=eps)
    sites_block = priced["receipt"]["windowed"]["sites"]
    assert sites_block["U2"]["peak"] == 5066
    assert sites_block["U2"]["rotations"] == 265625
    assert sites_block["U1"]["peak"] == 8042
    assert sites_block["U5"]["peak"] == 8053

    # Merged-window lookup and N-independent ANF lookups:
    m_reply = _priced(NATIVE_RUNS, lookup={"merged": {}})
    assert m_reply["receipt"]["windowed"]["lookup"]["27"]["kind"] == "merged_window"
    for fam in ("rolling_anf", "bilinear_anf", "packed_zero_tail"):
        a_reply = _priced(NATIVE_RUNS, lookup={"anf": {"family": fam}})
        assert a_reply["receipt"]["windowed"]["lookup"]["27"]["kind"] == "anf_monomial"
        assert a_reply["receipt"]["windowed"]["lookup"]["27"]["family"] == fam
    bad_anf = _run(request(NATIVE_RUNS, lookup={"anf": {"family": "selective_skip"}}))
    assert bad_anf.get("ok") is False
    assert bad_anf["reason"] == "anf_n_dependent"


def test_a_historical_head_is_refused_not_replayed():
    req = request(NATIVE_RUNS)
    req["head"] = "0" * 40
    reply = _run(req)
    assert reply.get("ok") is False
    assert reply["reason"] == "windowed_historical_unsupported"


def test_the_run_states_its_error_charges_and_names_the_pending_one():
    block = _priced(NATIVE_RUNS)["receipt"]["windowed"]
    names = {item["name"] for item in block["error_items"]}
    assert {"windowed.readout.words", "windowed.prep.words"} <= names
    assert "windowed.recovery" not in names
    assert block["recovery"]["basis"] == "certificate_pending"


def test_the_option_is_never_ranked_here():
    reply = _priced(NATIVE_RUNS)
    assert reply["rankable"] is False
    assert reply["receipt"]["windowed"]["rankable"] is False
    assert reply["option"] == "full.modexp.windowed.catalog"
    assert reply["bill"]["T_kind"] == "exact"


GOLDEN = os.path.join(os.path.dirname(HERE), "fixtures", "windowed_catalog_golden.json.gz")
GOLDEN_SHA256 = "2603ead5f516c2764c04623cf211e703d3556e719e2a96a3821d15cf7afa2692"
DELTA = 1, 100


def _golden_rows():
    with open(GOLDEN, "rb") as f:
        raw = f.read()
    assert hashlib.sha256(raw).hexdigest() == GOLDEN_SHA256
    return json.loads(gzip.decompress(raw))


def _golden_request(row):
    d = row["design"]
    rotations = 102075 * (2 if d["readout"] == "coherent" else 1)
    eps = None
    if d["synthesis"] != "ross_selinger":
        # the catalog held each readout rotation to delta / rotations
        eps = {"num": str(DELTA[0]), "den": str(DELTA[1] * rotations)}
    return request([tuple(r) for r in row["schedule"]["runs"]], pp=d["ppProvider"], ptp=d["ptpProvider"],
                   readout=d["readout"], synthesis=d["synthesis"], shifted_add=d["shiftedAdd"],
                   readout_eps=eps)


def _golden_diff(row):
    reply = _run(_golden_request(row))
    if reply.get("ok") is not True:
        return f"refused {reply.get('reason')}"
    got = (int(reply["bill"]["T_ceil"]), reply["bill"]["Q"], reply["bill"]["Q_strict"], reply["bill"]["T_kind"])
    want = (row["totalT"], row["livePeakQubits"], row["strictQubits"], row["tKind"])
    return None if got == want else f"got {got} want {want}"


def test_every_ross_selinger_catalog_row_matches_the_golden():
    """Both readouts: the frozen-word rows are exact, so every one must match."""
    rows = [r for r in _golden_rows() if r["design"]["synthesis"] == "ross_selinger"]
    assert len(rows) == 144
    diffs = [(r["design"], r["schedule"]["name"], d) for r in rows if (d := _golden_diff(r))]
    assert not diffs, diffs[:5]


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
