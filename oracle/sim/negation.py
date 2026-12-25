"""Two's-complement negation x -> -x mod 2^w, by method.

``scratch``  (Lean ``NegationMethod.scratch``): complement, then add the constant 1
held in a clean w-bit register with a Cuccaro modulo adder.  2w-3 Toffoli, w+1 clean
qubits.

``oneQubit`` (Lean ``NegationMethod.oneQubit``, the default): complement, then
Gidney's 2015 increment on one borrowed bit (:mod:`oracle.sim.increment`).  From
w = 7 it costs 12w-28 Toffoli (w even) / 10w-18 (w odd), 17w-22 / 17w-5 CNOT and
5w-3 / 5w+1 X; below w = 7 the generated circuit is smaller still.  It uses one
extra qubit from w = 4 and none below.
"""

from __future__ import annotations

from .rsim import Circ, CCX, CX, X
from .adders import cuccaro_add
from . import increment as I


def negate_scratch(C: Circ, x):
    """x <- -x mod 2^w with a clean constant-one register + Cuccaro: 2w-3 Toffoli, w+1 qubits."""
    w = len(x)
    one = C.alloc(w)
    C.x(one[0])
    for q in x:
        C.x(q)
    cuccaro_add(C, one, x)
    C.x(one[0])
    C.free(one)


def negate_onequbit(C: Circ, x):
    """x <- -x mod 2^w with Gidney's one-borrowed-bit increment (one clean qubit here)."""
    w = len(x)
    if w == 0:
        return
    anc = C.alloc(1) if I.uses_ancilla(w) else []
    wire = list(x) + anc
    for op in I.negation_ops(w):
        if op[0] == I.X:
            C.x(wire[op[1]])
        elif op[0] == I.CX:
            C.cx(wire[op[1]], wire[op[2]])
        else:
            C.ccx(wire[op[1]], wire[op[2]], wire[op[3]])
    if anc:
        C.free(anc)


METHODS = {"scratch": negate_scratch, "oneQubit": negate_onequbit}

# Gidney's circuit below w = 7, read off the generated list: (x, cnot, toffoli, ancilla).
SMALL_ONEQUBIT = {0: (0, 0, 0, 0), 1: (2, 0, 0, 0), 2: (3, 1, 0, 0), 3: (4, 1, 1, 0),
                  4: (11, 7, 9, 1), 5: (14, 11, 11, 1), 6: (15, 11, 23, 1)}


def onequbit_counts(w):
    """(x, cnot, toffoli, ancilla) of the oneQubit negation, by width."""
    if w in SMALL_ONEQUBIT:
        return SMALL_ONEQUBIT[w]
    if w % 2 == 0:
        return 5 * w - 3, 17 * w - 22, 12 * w - 28, 1
    return 5 * w + 1, 17 * w - 5, 10 * w - 18, 1


def priced_negation(width, method):
    """(Toffoli, clean qubits) the binary charges for one negation (kernel ``tariffs``)."""
    w = width
    if method == "scratch":
        return max(2 * w - 3, 0), w + 1
    _, _, tof, anc = onequbit_counts(w)
    return tof, anc
