"""Direct rotations below the live table: priced at the computed 4k + 10 bound down to the 1e-60 floor.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_direct_ext.py -q
"""
import json
import os
import subprocess

QFT = {"board": "qft", "width": 32, "driver": "classic", "m": 16, "synthesis": "direct"}
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def _qft(price, delta):
    return price(dict(QFT, delta=delta))


def test_binary_prices_direct_at_2pow_minus_150(price):
    # 299 rotations: eps = delta / 2 / 299 = 8.4e-46, which lies in [2^-150, 2^-149).
    r = _qft(price, "5e-43")
    assert r["ok"] is True, r
    assert "direct_precision_unavailable" not in json.dumps(r)
    rp = r["rotation_price"]
    assert rp["basis"] == "BOUND"
    assert rp["k"] == 149
    assert rp["t_per_rotation"] == "606/1"
    assert (r["rate_num"], r["rate_den"]) == ("606", "1")
    assert r["rankable"] is False


def test_receipt_table_sha_is_the_pin(price):
    pin = json.load(open(os.path.join(ROOT, "data", "synthesis", "pin.json")))
    # In the (56, 72] live table band, rotation_table_sha256 is the direct table digest;
    # on a BOUND price (> 72 bits), no table digest is emitted (basis says BOUND).
    rp_live = _qft(price, "6e-17")["rotation_price"]
    assert rp_live["basis"] == "LIVE_TABLE"
    assert rp_live["rotation_table_sha256"] == pin["fileSha256"]
    rp_bound = _qft(price, "5e-43")["rotation_price"]
    assert rp_bound["basis"] == "BOUND"
    assert "rotation_table_sha256" not in rp_bound


def test_floor_is_exact_at_1e_60(price):
    # delta = 1e-60 sizes eps far below the floor: refused as a limit, with the floor named.
    r = _qft(price, "1e-60")
    assert r["ok"] is False
    assert r["reason"] == "direct_below_floor"
    assert r["detail"] == (
        "The per-rotation precision this design needs is finer than 1e-60, "
        "the floor of the direct rotation bound. Raise delta, or use `fallback` "
        "or `mixed_fallback` instead of `direct`."
    )
    assert r["refusal_object"]["class"] == "limit"
    assert "direct_precision_unavailable" not in json.dumps(r)


def test_live_rows_carry_no_rotation_price(price):
    r = _qft(price, "1e-2")
    assert r["ok"] is True
    assert "rotation_price" not in r and "rankable" not in r


COMPARATOR = {"board": "comparator", "kind": "hrs", "n": 16, "work": 18, "synthesis": "direct"}


def _envelope(fsbin, request):
    raw = (json.dumps(request, separators=(",", ":")) + "\n").encode()
    out = subprocess.run([fsbin, "--clean", "--envelope-v2"], input=raw, capture_output=True, timeout=600)
    return json.loads(out.stdout.decode().strip().splitlines()[-1])


def test_floor_refusal_is_class_limit_on_every_board(fsbin):
    """One mapping gives the class: the qft and comparator boards both refuse the floor as a limit."""
    for req in (dict(QFT, delta="1e-60"), dict(COMPARATOR, delta="1e-60")):
        env = _envelope(fsbin, req)
        assert env["refusal"]["class"] == "LIMIT", env
        assert env["refusal"]["code"] == "E:direct_below_floor", env
        assert "1e-60" in env["refusal"]["detail"]
    # a refusal that is not a limit keeps its class
    assert _envelope(fsbin, dict(QFT, delta="1e-2", synthesis="nope"))["refusal"]["class"] == "REJECTION"


def test_comparator_prices_just_above_the_floor_region(price):
    r = price(dict(COMPARATOR, delta="1e-30"))
    assert r["ok"] is True
    assert "direct_precision_unavailable" not in json.dumps(r)


def _mixed(price, delta, synthesis="mixed_fallback"):
    return price(dict(QFT, synthesis=synthesis, delta=delta))


def test_below_panel_sites_are_priced_unranked_class_wait(price):
    """A k = 20 mixed (and fallback, direct) site keeps its billed price, names basis BOUND, and waits for the extended table."""
    # direct is live down to 2^-73, so its site sits at 2^-150; the others at eps = 5e-18 / 299 = 1.7e-20 (k = 65)
    for syn, delta, k in (("mixed_fallback", "1e-17", 65), ("fallback", "1e-17", 65), ("direct", "5e-43", 149)):
        r = _mixed(price, delta, syn)
        assert r["ok"] is True, r
        assert r["rate_den"] and int(r["T_num"]) > 0           # still priced
        rp = r["rotation_price"]
        assert rp["basis"] == "BOUND" and rp["k"] == k
        assert rp["t_per_rotation"] == f"{4 * k + 10}/1"
        assert r["rankable"] is False
        assert r["ranking"]["class"] == "wait" and "Fix:" in r["ranking"]["message"]


def test_in_panel_mixed_site_ranks(price):
    r = _mixed(price, "1e-6")                 # eps = 1.7e-9, inside the panel
    assert r["ok"] is True
    assert "rotation_price" not in r and "rankable" not in r and "ranking" not in r


def test_mixed_at_1e_20_is_priced_unranked_wait(price):
    r = _mixed(price, "6e-18")                # eps = 3e-18 / 299 = 1.0e-20
    assert r["ok"] is True and int(r["T_num"]) > 0
    assert r["rotation_price"]["basis"] == "BOUND"
    assert r["rotation_price"]["t_per_rotation"] == "274/1"
    assert r["rankable"] is False and r["ranking"]["class"] == "wait"


def test_past_the_floor_fallback_and_mixed_are_unranked_not_silent(price):
    for syn in ("mixed_fallback", "fallback"):
        r = _mixed(price, "1e-60", syn)
        assert r["ok"] is True and int(r["T_num"]) > 0     # billed as before
        assert r["rotation_price"]["basis"] == "BOUND"
        assert r["rotation_price"]["t_per_rotation"] is None
        assert r["rankable"] is False and r["ranking"]["class"] == "wait"


def test_direct_56_to_72_live_table_emits_rotation_price_and_ranks(price):
    r = _qft(price, "6e-17")
    assert r["ok"] is True
    rp = r["rotation_price"]
    assert rp["basis"] == "LIVE_TABLE"
    assert rp["k"] == 63
    assert rp["t_per_rotation"] == "262/1"
    assert rp["eps"] == "3/29900000000000000000"
    assert "rankable" not in r and "ranking" not in r


def test_comparator_and_pp_emit_rotation_price_beyond_56_bits(price):
    rc = price(dict(COMPARATOR, delta="1e-30"))
    assert rc["ok"] is True
    assert rc["rotation_price"]["basis"] == "BOUND"
    assert rc["rotation_price"]["k"] == 111
    assert rc["rotation_price"]["t_per_rotation"] == "454/1"
    assert rc["rankable"] is False

    cat = json.load(open(os.path.join(ROOT, "data", "catalog.json")))
    pp_req = cat[2]["request"]
    r_pp = price({
        "board": "pp",
        "request": pp_req,
        "submitted": {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "rotations", "method": "direct"}},
        "delta": "1e-20",
    })
    assert r_pp["ok"] is True
    assert r_pp["rotation_price"]["basis"] == "BOUND"
    assert r_pp["rotation_price"]["k"] > 72
    assert r_pp["rankable"] is False
