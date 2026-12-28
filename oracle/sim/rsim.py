"""Independent gate-level reversible-circuit simulator.

Written from published circuit constructions and the ForShor Lean op semantics.
It shares no code with ForShor-Rust: the binary is only ever *asked for a price*,
never consulted for a circuit.

Gate set
--------
``X(q)``                 Pauli X
``CX(c, t)``             CNOT
``CCX(a, b, t)``         Toffoli, in place, charged 4 T
``AND(a, b, t)``         Gidney 2018 temporary AND; ``t`` must be a fresh |0>; charged 4 T
``ANDinv(a, b, t)``      measured uncompute of an AND; charged 0 T
``PHASE(q, coef)``       exp(i * phi * coef) if qubit q is 1 -- one single-qubit rotation
``CZ(a, b)``             controlled-Z: a sign when both qubits are 1 -- Clifford, 0 T
``ALLOC(regs)`` / ``FREE(regs)``  ancilla lifetime; allocation must be |0>, a free must be |0>

Cost convention (the board's own, and Qualtran ``QECGatesCost``):
    T = 4 * (toffoli + and),  AND-dagger = 0 T,  rotations counted separately.

Peak live qubits are measured *by execution*: the simulator walks the op list on a
basis state, maintains the live set, and records its maximum.  ``ancilla_peak`` is the
peak minus the operand registers that were live when ``inputs_done()`` was called.
"""

from __future__ import annotations

# op tags
ALLOC, FREE, X, CX, CCX, AND, ANDI, PH = "alloc", "free", "x", "cx", "ccx", "and", "andi", "ph"
CZ = "cz"


class DirtyFree(AssertionError):
    pass


class Circ:
    """An op list over integer qubit ids with a free pool."""

    def __init__(self):
        self.ops: list[tuple] = []
        self._next = 0
        self._pool: list[int] = []
        self._live: set[int] = set()
        self.base = 0

    # ---- construction -------------------------------------------------
    def alloc(self, n=1):
        regs = []
        for _ in range(n):
            if self._pool:
                q = self._pool.pop()
            else:
                q = self._next
                self._next += 1
            regs.append(q)
            self._live.add(q)
        self.ops.append((ALLOC, tuple(regs)))
        return regs

    def free(self, regs):
        regs = list(regs)
        for q in regs:
            self._live.discard(q)
            self._pool.append(q)
        self.ops.append((FREE, tuple(regs)))

    def inputs_done(self):
        """Mark the operand registers; everything allocated later is ancilla."""
        self.base = len(self._live)
        self.input_mark = len(self.ops)

    def x(self, q):
        self.ops.append((X, q))

    def cx(self, c, t):
        assert c != t
        self.ops.append((CX, c, t))

    def ccx(self, a, b, t):
        assert len({a, b, t}) == 3
        self.ops.append((CCX, a, b, t))

    def and_(self, a, b, t):
        assert len({a, b, t}) == 3
        self.ops.append((AND, a, b, t))

    def andi(self, a, b, t):
        assert len({a, b, t}) == 3
        self.ops.append((ANDI, a, b, t))

    def ph(self, q, coef):
        self.ops.append((PH, q, coef))

    def cz(self, a, b):
        """Controlled-Z.  Clifford: no T, counted as a two-qubit Clifford."""
        assert a != b
        self.ops.append((CZ, a, b))

    def extend(self, ops):
        """Splice a raw op list (e.g. an inverse block) in, keeping live-set bookkeeping."""
        for o in ops:
            if o[0] == ALLOC:
                self._live.update(o[1])
                for q in o[1]:
                    if q in self._pool:
                        self._pool.remove(q)
            elif o[0] == FREE:
                for q in o[1]:
                    self._live.discard(q)
                    self._pool.append(q)
            self.ops.append(o)

    def mark(self):
        return len(self.ops)

    def block(self, start, end=None):
        return list(self.ops[start:end if end is not None else len(self.ops)])

    # ---- analysis -----------------------------------------------------
    def counts(self):
        return counts(self.ops, self.base)

    def run(self, init):
        return run(self.ops, init, start=getattr(self, "input_mark", 0))


def inverse(ops):
    """Inverse of a block.  AND <-> AND-dagger, alloc <-> free, phases negated."""
    out = []
    for o in reversed(ops):
        k = o[0]
        if k == ALLOC:
            out.append((FREE,) + o[1:])
        elif k == FREE:
            out.append((ALLOC,) + o[1:])
        elif k == AND:
            out.append((ANDI,) + o[1:])
        elif k == ANDI:
            out.append((AND,) + o[1:])
        elif k == PH:
            out.append((PH, o[1], -o[2]))
        else:
            out.append(o)  # X, CX, CCX are self-inverse
    return out


def counts(ops, base=0):
    """Gate counts and peak live qubits, obtained by walking the op list."""
    tof = ands = rot = cz = 0
    live = 0
    peak = 0
    for o in ops:
        k = o[0]
        if k == ALLOC:
            live += len(o[1])
            peak = max(peak, live)
        elif k == FREE:
            live -= len(o[1])
        elif k == CCX:
            tof += 1
        elif k == AND:
            ands += 1
        elif k == PH:
            rot += 1
        elif k == CZ:
            cz += 1
    return {
        "toffoli": tof,
        "and": ands,
        "rotations": rot,
        "clifford_cz": cz,
        "T": 4 * (tof + ands),
        "peak": peak,
        "ancilla_peak": peak - base,
    }


def run(ops, init, start=0):
    """Execute on a basis state.  Returns (state dict, integer phase coefficient)."""
    st = dict(init)
    phase = 0
    for o in ops[start:]:
        k = o[0]
        if k == ALLOC:
            for q in o[1]:
                if st.get(q, 0) != 0:
                    raise DirtyFree(f"allocated a non-zero qubit {q}")
                st[q] = 0
        elif k == FREE:
            for q in o[1]:
                if st[q] != 0:
                    raise DirtyFree(f"freed a dirty qubit {q}")
                del st[q]
        elif k == X:
            st[o[1]] ^= 1
        elif k == CX:
            st[o[2]] ^= st[o[1]]
        elif k == CCX:
            st[o[3]] ^= st[o[1]] & st[o[2]]
        elif k == AND:
            if st[o[3]] != 0:
                raise DirtyFree("AND target not |0>")
            st[o[3]] = st[o[1]] & st[o[2]]
        elif k == ANDI:
            if st[o[3]] != st[o[1]] & st[o[2]]:
                raise DirtyFree("AND-dagger on a target that is not the AND")
            st[o[3]] = 0
        elif k == PH:
            if st[o[1]]:
                phase += o[2]
        elif k == CZ:
            if st[o[1]] and st[o[2]]:
                phase += 1
    return st, phase


# ---- small helpers -------------------------------------------------------

def bits(v, w):
    return [(v >> i) & 1 for i in range(w)]


def value(st, reg, signed=False):
    v = sum(st[q] << i for i, q in enumerate(reg))
    if signed and reg and st[reg[-1]]:
        v -= 1 << len(reg)
    return v


def load(reg, v, st=None):
    st = dict(st or {})
    st.update(dict(zip(reg, bits(v, len(reg)))))
    return st


def twos(v, w):
    """interpret the w-bit pattern v as a two's-complement integer"""
    return v - (1 << w) if (v >> (w - 1)) & 1 else v
