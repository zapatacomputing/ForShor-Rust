"""Two's-complement negation x -> -x mod 2^w, by method.

``scratch``  (Lean ``NegationMethod.scratch``): complement, then add the constant 1
held in a clean w-bit register with a Cuccaro modulo adder.  2w-3 Toffoli, w+1 clean
qubits.  Attained exactly.

``oneQubit`` (Lean ``NegationMethod.oneQubit``, the default): complement, then
Gidney's single-ancilla increment.  Lean charges 12w-28 (w even) / 10w-18 (w odd)
Toffoli with one clean qubit, and says in the file itself that the circuit is not
built there ("the counts are a stated convention, not a proved decomposition").
The cheapest 1-ancilla increment built here is the HRS Fig.-5 divide-and-conquer
one (:func:`oracle.sim.dirty.increment_1anc`); it costs more than the charge.
"""

from __future__ import annotations

from .rsim import Circ
from .adders import cuccaro_add
from . import dirty as D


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
    """x <- -x mod 2^w with ONE extra qubit (HRS divide-and-conquer increment)."""
    g = C.alloc(1)[0]
    for q in x:
        C.x(q)
    D.emit(C, D.increment_1anc(list(x), g))
    C.free([g])


METHODS = {"scratch": negate_scratch, "oneQubit": negate_onequbit}


def priced_negation(width, method):
    """What ForShor-Rust v1.0.2 charges (kernel/tariffs ``negation``)."""
    w = width
    if method == "scratch":
        return max(2 * w - 3, 0), w + 1
    return max((12 * w - 28) if w % 2 == 0 else (10 * w - 18), 0), 1
