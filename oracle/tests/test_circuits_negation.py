"""Negations: both methods are built, checked on every input, and attain their price."""

import random

import pytest

from sim import dirty as D
from sim import increment as I
from sim.negation import negate_onequbit, negate_scratch, onequbit_counts, priced_negation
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


@pytest.mark.parametrize("w", range(1, 13))
def test_onequbit_negation_attains_its_price(w):
    c = _check(negate_onequbit, w)
    tof, q = priced_negation(w, "oneQubit")
    assert c["toffoli"] == tof, (w, c["toffoli"], tof)
    assert c["ancilla_peak"] == q
    assert c["and"] == 0


@pytest.mark.parametrize("w", list(range(1, 64)) + [64, 127, 128, 255, 256, 1024, 2047, 2048, 2049])
def test_onequbit_gate_counts_match_the_closed_form(w):
    got = I.gate_counts(I.negation_ops(w))
    x, cnot, tof, anc = onequbit_counts(w)
    assert (got["x"], got["cnot"], got["toffoli"]) == (x, cnot, tof), w
    assert I.uses_ancilla(w) == (anc == 1)


@pytest.mark.parametrize("w", range(1, 13))
def test_increment_restores_any_borrowed_bit(w):
    """Exhaustive over the register AND both values of the borrowed bit."""
    xs = [v for v in range(1 << w) for _ in (0, 1)]
    an = [a for _ in range(1 << w) for a in (0, 1)]
    regs, anc = I.simulate(I.increment_ops(w), w, xs, an)
    assert regs == [(v + 1) % (1 << w) for v in xs]
    assert anc == an


@pytest.mark.parametrize("w", [64, 65, 512, 2048, 2049])
def test_negation_at_board_widths(w):
    """Edge values (long carry chains) and random values, under a random borrowed bit."""
    r = random.Random(w)
    edge = [0, 1, (1 << w) - 1, (1 << w) - 2, 1 << (w - 1), (1 << (w - 1)) - 1]
    xs = edge + [r.getrandbits(w) for _ in range(48)] + [(1 << r.randrange(1, w + 1)) - 1 for _ in range(16)]
    an = [r.getrandbits(1) for _ in xs]
    regs, anc = I.simulate(I.negation_ops(w), w, xs, an)
    assert regs == [(-v) % (1 << w) for v in xs]
    assert anc == an


def test_onequbit_is_the_cheaper_single_qubit_construction():
    """Gidney's increment beats the divide-and-conquer 1-ancilla increment at every width >= 4."""
    for w in range(4, 15):
        gidney = I.gate_counts(I.increment_ops(w))["toffoli"]
        dnc = sum(1 for op in D.increment_1anc(list(range(w)), 1000) if op[0] == D.TOF)
        assert gidney <= dnc, (w, gidney, dnc)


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
