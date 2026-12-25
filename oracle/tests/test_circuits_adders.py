"""The adders, checked on every input at small widths, then counted."""

import itertools

import pytest

from sim.adders import (adder_cost, cuccaro_add, gidney_add, sliced_add)
from sim.rsim import Circ, bits, value


def _build(fn, n, **kw):
    C = Circ()
    a = C.alloc(n)
    b = C.alloc(n)
    C.inputs_done()
    fn(C, a, b, **kw)
    return C, a, b


def _exhaustive(C, a, b, n, expect):
    for A, B in itertools.product(range(1 << n), repeat=2):
        init = {}
        init.update(dict(zip(a, bits(A, n))))
        init.update(dict(zip(b, bits(B, n))))
        st, phase = C.run(init)
        assert value(st, a) == A, "src not restored"
        assert value(st, b) == expect(A, B), (A, B, value(st, b))
        assert phase == 0
        assert len(st) == 2 * n, "ancilla leaked"


@pytest.mark.parametrize("n", range(1, 8))
def test_gidney_add(n):
    C, a, b = _build(gidney_add, n)
    _exhaustive(C, a, b, n, lambda A, B: (A + B) % (1 << n))
    c = C.counts()
    assert (c["toffoli"], c["and"], c["ancilla_peak"]) == adder_cost(n, "gidney")
    assert c["rotations"] == 0


@pytest.mark.parametrize("n", range(1, 8))
def test_cuccaro_add(n):
    C, a, b = _build(cuccaro_add, n)
    _exhaustive(C, a, b, n, lambda A, B: (A + B) % (1 << n))
    c = C.counts()
    assert (c["toffoli"], c["and"], c["ancilla_peak"]) == adder_cost(n, "cuccaro")


@pytest.mark.parametrize("n,shift,subtract,adder",
                         [(W, s, sub, ad)
                          for W in (3, 4, 5, 6) for s in range(W)
                          for sub in (False, True) for ad in ("gidney", "cuccaro")])
def test_sliced_add(n, shift, subtract, adder):
    C = Circ()
    d = C.alloc(n)
    s = C.alloc(n)
    C.inputs_done()
    sliced_add(C, s, d, shift=shift, adder=adder, subtract=subtract)
    sign = -1 if subtract else 1
    for D, S in itertools.product(range(1 << n), repeat=2):
        init = {}
        init.update(dict(zip(d, bits(D, n))))
        init.update(dict(zip(s, bits(S, n))))
        st, _ = C.run(init)
        assert value(st, s) == S
        assert value(st, d) == (D + sign * (S << shift)) % (1 << n), (D, S)
    c = C.counts()
    exp = adder_cost(n, adder, shift=shift, sliced=True)
    assert (c["toffoli"], c["and"], c["ancilla_peak"]) == exp


def test_priced_tariff_is_gidney_t_with_cuccaro_q():
    """The v1.0.2 tariff: ANDs = W-1 (Gidney), ancilla charged 1 (Cuccaro).

    No single adder has both numbers -- this is ledger item A2/G2/G27, restated as
    a property of the two circuits built here.
    """
    for W in range(3, 9):
        gid = adder_cost(W, "gidney")
        cuc = adder_cost(W, "cuccaro")
        priced_ands = W - 1
        priced_q = 1
        assert gid[1] == priced_ands and gid[2] == W - 1
        assert cuc[2] == priced_q and cuc[0] == 2 * W - 3
        assert not (gid[1] == priced_ands and gid[2] == priced_q)
