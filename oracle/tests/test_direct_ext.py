"""Direct rotations below the live table: priced at the computed 4k + 10 bound down to the 1e-60 floor.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_direct_ext.py -q
"""
import json
import os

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
    rp = _qft(price, "5e-43")["rotation_price"]
    assert rp["rotation_table_sha256"] == pin["sampledMean"]["fileSha256"]


def test_floor_is_exact_at_1e_60(price):
    # delta = 1e-60 sizes eps far below the floor: refused as a limit, with the floor named.
    r = _qft(price, "1e-60")
    assert r["ok"] is False
    assert r["reason"] == "direct_below_floor"
    assert r["detail"] == ("per-rotation precision is finer than 1e-60. "
                           "Fix: raise delta or use fallback or mixed_fallback.")
    assert "direct_precision_unavailable" not in json.dumps(r)


def test_live_rows_carry_no_rotation_price(price):
    r = _qft(price, "1e-2")
    assert r["ok"] is True
    assert "rotation_price" not in r and "rankable" not in r
