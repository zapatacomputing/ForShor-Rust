"""Negations: scratch (attained exactly) and oneQubit (priced below any circuit built here)."""

import pytest

from sim import dirty as D
from sim.negation import negate_onequbit, negate_scratch, priced_negation
from sim.rsim import Circ, bits, value


def _check(fn, w):
    C = Circ()
    x = C.alloc(w)
    C.inputs_done()
    fn(C, x)
    for X in range(1 << w):
        st, phase = C.run(dict(zip(x, bits(X, w))))
        assert value(st, x) == (-X) % (1 << w), (w, X)
        assert phase == 0 and len(st) == w
    return C.counts()


@pytest.mark.parametrize("w", range(3, 9))
def test_scratch_negation_attains_its_price(w):
    c = _check(negate_scratch, w)
    tof, q = priced_negation(w, "scratch")
    assert c["toffoli"] == tof, (w, c["toffoli"], tof)
    assert c["ancilla_peak"] == q
    assert c["and"] == 0


@pytest.mark.parametrize("w", range(3, 13))
def test_onequbit_negation_uses_one_ancilla(w):
    c = _check(negate_onequbit, w)
    assert c["ancilla_peak"] == 1
    tof, q = priced_negation(w, "oneQubit")
    assert q == 1
    # The charge must at least cover the cheapest negation at ANY ancilla count.
    assert tof >= 2 * w - 3, (w, tof)


@pytest.mark.parametrize("w", [4, 6, 8, 10, 12])
def test_onequbit_price_is_below_the_best_circuit_built_here(w):
    """Record the gap: Lean's 12w-28 / 10w-18 is a stated convention, not a built circuit.

    The cheapest single-ancilla negation in this package is the HRS divide-and-conquer
    increment; it costs more than the charge.  The test pins the direction of the gap
    so a future change that closes it is noticed.
    """
    c = _check(negate_onequbit, w)
    tof, _ = priced_negation(w, "oneQubit")
    assert c["toffoli"] > tof, (w, c["toffoli"], tof)
    assert c["toffoli"] <= 2 * tof, (w, c["toffoli"], tof)   # same order, ~10-30% apart


@pytest.mark.parametrize("w", range(3, 11))
def test_increment_one_ancilla_is_correct(w):
    x = list(range(w))
    g = 1000
    ops = D.increment_1anc(x, g)
    for v in range(1 << w):
        for gv in (False, True):
            s = D.run(ops, D.write(x, v, {g: gv}))
            assert D.to_nat(x, s) == (v + 1) % (1 << w)
            assert s[g] == gv, "the borrowed bit must come back unchanged"
