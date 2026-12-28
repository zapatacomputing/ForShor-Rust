"""AQFT omitted-tail error against an independent exact-rational formula.

The standalone ``qft`` board must report, at every width, the exact tail
``44 * calls * ((dropped - 1) * 2**dropped + 1) / (7 * 2**w)`` (reduced), where
``dropped = w - m``.  Nothing here uses the Rust helpers.
"""

import sys
from fractions import Fraction

import pytest

# A 16384-bit denominator has ~4900 digits; the default parse limit is 4300.
sys.set_int_max_str_digits(0)


def tail(calls, dropped, w):
    return Fraction(44 * calls * ((dropped - 1) * 2**dropped + 1), 7 * 2**w)


def _reported(r):
    return Fraction(r["tail_error_bound"])


def test_aqft_tail_oracle_formula_sanity():
    # dropped = 1: (0 * 2 + 1) = 1 -> 44 / (7 * 2^w)
    assert tail(1, 1, 10) == Fraction(44, 7 * 1024)
    # dropped = 2: (1 * 4 + 1) = 5
    assert tail(3, 2, 8) == Fraction(44 * 3 * 5, 7 * 256)


@pytest.mark.parametrize("w", [2048, 4095, 4096, 4097, 5000, 8192, 16384])
@pytest.mark.parametrize("driver", ["classic", "catalytic"])
def test_aqft_tail_oracle(price, w, driver):
    r = price({"board": "qft", "width": w, "driver": driver, "m": 64})
    assert r.get("ok"), r
    assert _reported(r) == tail(1, w - 64, w)


@pytest.mark.parametrize("w", [4097, 8192, 16384])
def test_aqft_tail_oracle_calls(price, w):
    r = price({"board": "qft", "width": w, "driver": "classic", "m": 200, "calls": 5})
    assert r.get("ok"), r
    assert _reported(r) == tail(5, w - 200, w)


@pytest.mark.parametrize("w", [4097, 16384])
def test_aqft_tail_is_exact_not_a_bound(price, w):
    r = price({"board": "qft", "width": w, "driver": "classic", "m": 64})
    assert "<=" not in str(r["tail_error_bound"])
    assert "pi" not in str(r["tail_error_bound"])
