"""Adders, built gate by gate from the published constructions.

All of them are in-place ``dst += src mod 2^W`` on two little-endian registers of
equal length, leaving ``src`` unchanged.

* :func:`gidney_add`  -- Gidney 2018 ("Halving the cost of quantum addition",
  Quantum 2, 74), W-1 temporary ANDs (4 T each), W-1 measured uncomputes (0 T),
  W-1 clean ancillas held across the adder.
* :func:`cuccaro_add` -- Cuccaro, Draper, Kutin, Moulton 2004 (quant-ph/0410184)
  ripple-carry MAJ/UMA, modulo 2^W, 2W-3 Toffoli, ONE clean ancilla.
* :func:`sliced_add`  -- ``dst += +/- (src << s)``: the same adder on bits [s, W).
* :func:`sub`/``negate=True`` -- two's-complement subtraction by complementing the
  destination window around the addition.

The Toffoli/AND counts are measured by walking the emitted op list, never asserted.
"""

from __future__ import annotations

from .rsim import Circ


# --------------------------------------------------------------------------
def gidney_add(C: Circ, src, dst):
    """dst += src mod 2^W.  W-1 ANDs, W-1 clean ancillas (Gidney 2018 Fig. 2).

    ``src`` may be one bit shorter than ``dst``; the missing top bit is treated as a
    known |0> (no padding register, same AND count as the padded form).
    """
    assert len(dst) - len(src) in (0, 1)
    short = len(src) < len(dst)
    n = len(dst)
    if n == 0:
        return
    if n == 1:
        if not short:
            C.cx(src[0], dst[0])
        return
    c = C.alloc(n - 1)           # c[i] carries into bit i+1
    C.and_(src[0], dst[0], c[0])
    for i in range(1, n - 1):
        C.cx(c[i - 1], src[i])
        C.cx(c[i - 1], dst[i])
        C.and_(src[i], dst[i], c[i])
        C.cx(c[i - 1], c[i])
    C.cx(c[n - 2], dst[n - 1])
    if not short:
        C.cx(src[n - 1], dst[n - 1])
    for i in range(n - 2, 0, -1):
        C.cx(c[i - 1], c[i])
        C.andi(src[i], dst[i], c[i])
        C.cx(c[i - 1], src[i])
        C.cx(src[i], dst[i])
    C.andi(src[0], dst[0], c[0])
    C.cx(src[0], dst[0])
    C.free(c)


def cuccaro_add(C: Circ, src, dst):
    """dst += src mod 2^W.  2W-3 Toffoli, 1 clean ancilla (Cuccaro et al. 2004, mod-2^n form).

    The MAJ/UMA ripple keeps the carries in ``src`` itself.  The modulo form drops the
    carry-out MAJ/UMA pair, and the top carry is folded straight into the top sum bit
    instead of being materialised and uncomputed, which saves the last Toffoli.
    """
    assert len(dst) - len(src) in (0, 1)
    n = len(dst)
    if n == 0:
        return
    if len(src) < n:                  # top addend bit known |0>: lend it a fresh zero
        pad = C.alloc(1)
        cuccaro_add(C, list(src) + pad, dst)
        C.free(pad)
        return
    if n == 1:
        C.cx(src[0], dst[0])
        return
    anc = C.alloc(1)[0]
    cin = [anc] + list(src[:-1])      # cin[i] holds c_i when step i starts

    def MAJ(c, b, a):
        C.cx(a, b)
        C.cx(a, c)
        C.ccx(c, b, a)

    def UMA(c, b, a):
        C.ccx(c, b, a)
        C.cx(a, c)
        C.cx(c, b)

    for i in range(n - 2):
        MAJ(cin[i], dst[i], src[i])
    i = n - 2
    c = cin[i]
    C.cx(src[i], dst[i])              # dst[i] = B_i ^ A_i
    C.cx(src[i], c)                   # c = c_i ^ A_i
    C.cx(src[i], dst[n - 1])          # top sum ^= A_{n-2}
    C.ccx(c, dst[i], dst[n - 1])      # top sum ^= (c_i^A)(B^A)  -> ^= c_{n-1}
    C.cx(src[n - 1], dst[n - 1])      # top sum ^= A_{n-1}
    C.cx(src[i], c)                   # restore c = c_{n-2}
    C.cx(c, dst[i])                   # sum bit n-2 = B ^ A ^ c_{n-2}
    for i in range(n - 3, -1, -1):
        UMA(cin[i], dst[i], src[i])
    C.free([anc])


ADDERS = {"gidney": gidney_add, "cuccaro": cuccaro_add}


def add(C: Circ, src, dst, adder="gidney"):
    ADDERS[adder](C, src, dst)


def sub(C: Circ, src, dst, adder="gidney"):
    """dst -= src mod 2^W, via ~(~dst + src).  Same Toffoli/AND count as the add."""
    for q in dst:
        C.x(q)
    add(C, src, dst, adder)
    for q in dst:
        C.x(q)


def sliced_add(C: Circ, src, dst, shift=0, adder="gidney", subtract=False):
    """dst += +/- (src << shift) mod 2^W.  Effective width W - shift."""
    W = len(dst)
    win = dst[shift:]
    s = src[: W - shift]
    if not win:
        return
    (sub if subtract else add)(C, s, win, adder)


def add_into(C: Circ, src, win, adder="gidney", subtract=False):
    """win +=/-= src with len(src) <= len(win): src is zero-extended with fresh |0>s."""
    n = len(win)
    if len(src) < n - 1:
        pad = C.alloc(n - 1 - len(src))
        (sub if subtract else add)(C, list(src) + pad, win, adder)
        C.free(pad)
    elif len(src) < n:
        (sub if subtract else add)(C, list(src), win, adder)
    else:
        (sub if subtract else add)(C, src[:n], win, adder)


# ---- closed forms (the oracle's prediction, checked against the built circuit) ----

def adder_cost(width, adder="gidney", shift=0, sliced=False):
    """(toffoli, and, ancilla_peak) of one adder of the given effective width."""
    w = width - shift if sliced else width
    if w <= 0:
        return (0, 0, 0)
    if w == 1:
        return (0, 0, 0)
    if adder == "gidney":
        return (0, w - 1, w - 1)
    return (2 * w - 3, 0, 1)
