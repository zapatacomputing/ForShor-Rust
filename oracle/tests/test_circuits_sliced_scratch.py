"""One sliced add and one scratch negation in one execution: the measured peak is the law."""

import itertools

import pytest

from sim.adders import adder_cost, sliced_add
from sim.negation import negate_scratch
from sim.rsim import Circ, bits, value

SHIFT = 1


def law(width, carry_peak, live_together):
    """Mirror of the kernel's `sliced_scratch_peak`."""
    if live_together:
        return carry_peak + width + 1
    return max(carry_peak, width + 1)


def _carry_peak(w):
    return adder_cost(w, "gidney", SHIFT, True)[2]


def _forward(C, src, dst):
    """Gidney 2018 compute half: returns the live carry register."""
    n = len(dst)
    c = C.alloc(n - 1)
    C.and_(src[0], dst[0], c[0])
    for i in range(1, n - 1):
        C.cx(c[i - 1], src[i])
        C.cx(c[i - 1], dst[i])
        C.and_(src[i], dst[i], c[i])
        C.cx(c[i - 1], c[i])
    C.cx(c[n - 2], dst[n - 1])
    C.cx(src[n - 1], dst[n - 1])
    return c


def _backward(C, src, dst, c):
    n = len(dst)
    for i in range(n - 2, 0, -1):
        C.cx(c[i - 1], c[i])
        C.andi(src[i], dst[i], c[i])
        C.cx(c[i - 1], src[i])
        C.cx(src[i], dst[i])
    C.andi(src[0], dst[0], c[0])
    C.cx(src[0], dst[0])
    C.free(c)


def _sequential(w):
    """dst += src << 1 (sliced Gidney), then dst <- -dst (scratch), one circuit."""
    C = Circ()
    dst, src = C.alloc(w), C.alloc(w)
    C.inputs_done()
    sliced_add(C, src, dst, SHIFT, "gidney")
    negate_scratch(C, dst)
    return C, dst, src


def _together(w):
    """The sliced add's carries stay live while y <- -y runs in scratch mode."""
    C = Circ()
    dst, src, y = C.alloc(w), C.alloc(w), C.alloc(w)
    C.inputs_done()
    win, s = dst[SHIFT:], src[: w - SHIFT]
    c = _forward(C, s, win)
    negate_scratch(C, y)
    _backward(C, s, win, c)
    return C, dst, src, y


@pytest.mark.parametrize("w", range(2, 7))
def test_sliced_add_then_scratch_negation_peak(w):
    C, dst, src = _sequential(w)
    mod = 1 << w
    for d, s in itertools.product(range(mod), repeat=2):
        st, phase = C.run(dict(zip(dst + src, bits(d, w) + bits(s, w))))
        want = (-(d + ((s % (1 << (w - SHIFT))) << SHIFT))) % mod
        assert value(st, dst) == want and value(st, src) == s and phase == 0, (w, d, s)
    assert C.counts()["ancilla_peak"] == law(w, _carry_peak(w), False)


@pytest.mark.parametrize("w", range(3, 7))
def test_sliced_carries_live_across_scratch_negation_peak(w):
    C, dst, src, y = _together(w)
    mod = 1 << w
    cases = itertools.product(range(mod), repeat=3)
    for d, s, v in cases:
        st, phase = C.run(dict(zip(dst + src + y, bits(d, w) + bits(s, w) + bits(v, w))))
        add = (s % (1 << (w - SHIFT))) << SHIFT
        assert value(st, dst) == (d + add) % mod, (w, d, s, v)
        assert value(st, y) == (-v) % mod and value(st, src) == s and phase == 0
    assert C.counts()["ancilla_peak"] == law(w, _carry_peak(w), True)


def test_table_pinned_for_the_unit_test():
    seq = {w: C for w in range(2, 7) for C in [_sequential(w)[0].counts()["ancilla_peak"]]}
    tog = {w: _together(w)[0].counts()["ancilla_peak"] for w in range(3, 7)}
    print(seq, tog)
    assert seq == {2: 3, 3: 4, 4: 5, 5: 6, 6: 7}
    assert tog == {3: 5, 4: 7, 5: 9, 6: 11}
