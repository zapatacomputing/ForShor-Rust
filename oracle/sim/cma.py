"""The catalytic multiply-accumulate (``cma``) phase leaf, built gate by gate.

A product leaf owes ``exp(2 pi i tau P)`` on the two's-complement product ``P``
of its operands (``x z`` on the PhaseProduct board, ``x y z`` on the
PhaseTripleProduct board).  The ``cma`` leaf pays it without a single rotation:
it adds multiples of ``P`` into a shared ``W``-qubit phase-gradient register

    |gamma_W> = 2^(-W/2) sum_k exp(-2 pi i k / 2^W) |k>,

and adding ``V`` into that register multiplies the state by
``exp(2 pi i V / 2^W)`` and gives the register back unchanged
(``fourier.kick_check`` verifies the identity itself).

Rows.  With ``K = round(frac(tau) 2^(W+G))`` and ``NAF(K) = sum_j d_j 2^j``,
row ``(j, d)`` has ``s = j - G`` and adds ``d floor(P 2^s)``, sign-extended,
into the gradient slice ``cat[max(s, 0) .. W)`` with a Gidney ripple adder.
The slice's top wire is the gradient's ``|->``: an ``X`` on it is a phase, so
its flip is emitted as Clifford phase gates and the adder's last carry needs
no AND.  A row costs ``max(L - 2, 0)`` ANDs at ``L = W - max(s, 0)``, and the
non-adjacent form bounds the worst case over ``tau`` by ``tariffs::cma_rows``.

Everything here is built from the published construction and *measured*; the
binary is only ever asked for a price.
"""

from __future__ import annotations

from fractions import Fraction

from .rsim import ALLOC, AND, ANDI, CX, FREE, PH, X, Circ, bits, inverse, twos
from .adders import add_into

# Clifford phase gates: no T, so `rsim.counts` ignores them; `run` below
# tracks the sign they contribute.
Z, CZ = "z", "cz"


def z(C: Circ, q) -> None:
    C.ops.append((Z, q))


def cz(C: Circ, a, b) -> None:
    C.ops.append((CZ, a, b))


def run(ops, init, start=0):
    """Execute on a basis state: returns (state, rotation coefficient, sign).

    ``sign`` is the parity of the Clifford ``Z``/``CZ`` phases, i.e. the phase
    the gradient's ``|->`` wire contributes.
    """
    st = dict(init)
    coef = 0
    sign = 0
    for o in ops[start:]:
        k = o[0]
        if k == ALLOC:
            for q in o[1]:
                assert st.get(q, 0) == 0, f"allocated a non-zero qubit {q}"
                st[q] = 0
        elif k == FREE:
            for q in o[1]:
                assert st[q] == 0, f"freed a dirty qubit {q}"
                del st[q]
        elif k == X:
            st[o[1]] ^= 1
        elif k == CX:
            st[o[2]] ^= st[o[1]]
        elif k == "ccx":
            st[o[3]] ^= st[o[1]] & st[o[2]]
        elif k == AND:
            assert st[o[3]] == 0, "AND target not |0>"
            st[o[3]] = st[o[1]] & st[o[2]]
        elif k == ANDI:
            assert st[o[3]] == st[o[1]] & st[o[2]], "AND-dagger on a wrong target"
            st[o[3]] = 0
        elif k == PH:
            if st[o[1]]:
                coef += o[2]
        elif k == Z:
            sign ^= st[o[1]]
        elif k == CZ:
            sign ^= st[o[1]] & st[o[2]]
        else:
            raise AssertionError(f"unknown op {k}")
    return st, coef, sign


def _invert(ops):
    """`rsim.inverse`, extended over the self-inverse Clifford phase gates."""
    return [o for o in inverse(ops)]


# ---------------------------------------------------------------- the rows

def naf(k: int) -> list:
    """Non-adjacent form of ``k >= 0`` as ``[(j, d)]``, ``d`` in {-1, +1}."""
    out, j = [], 0
    while k:
        if k & 1:
            d = 2 - (k & 3)
            out.append((j, d))
            k -= d
        k >>= 1
        j += 1
    return out


def plan_rows(turn: Fraction, W: int, G: int) -> list:
    """The live rows of a leaf whose turn is ``turn``: NAF digits with s < W."""
    F = W + G
    K = int((Fraction(turn) % 1) * (1 << F) + Fraction(1, 2)) % (1 << F)
    return [(j, d) for j, d in naf(K) if j - G < W]


def build_row(C: Circ, p, sl, t: int, d: int) -> None:
    """``sl += d * floor(p / 2^t)`` (sign-extended), ``sl[-1]`` the ``|->`` wire.

    ``p`` is a two's-complement register; ``sl`` is the gradient slice, whose
    top wire is never touched -- its flip is the Clifford phase emitted here.
    """
    n, L = len(p), len(sl)
    a = [p[min(i + t, n - 1)] for i in range(L)]
    x = sl
    flip = [x[i] for i in range(L - 1)] if d < 0 else []
    for q in flip:
        C.x(q)
    if L == 1:
        z(C, a[0])
    else:
        m = L - 2
        carries = C.alloc(m) if m >= 1 else []
        c = [None] + list(carries)
        bwd = []
        if m >= 1:
            C.and_(a[0], x[0], c[1])
            bwd.append([(ANDI, a[0], x[0], c[1]), (CX, a[0], x[0])])
        for i in range(1, m):
            C.cx(c[i], a[i])
            C.cx(c[i], x[i])
            C.and_(a[i], x[i], c[i + 1])
            C.cx(c[i], c[i + 1])
            C.cx(c[i], a[i])
            bwd.append([(CX, c[i], a[i]), (CX, c[i], c[i + 1]),
                        (ANDI, a[i], x[i], c[i + 1]), (CX, c[i], a[i]), (CX, a[i], x[i])])
        q = L - 2
        if q == 0:
            cz(C, a[0], x[0])
            C.cx(a[0], x[0])
        else:
            C.cx(c[q], a[q])
            C.cx(c[q], x[q])
            cz(C, a[q], x[q])
            z(C, c[q])
            C.cx(c[q], a[q])
            C.cx(a[q], x[q])
        z(C, a[L - 1])
        for blk in reversed(bwd):
            C.ops.extend(blk)
        if carries:
            C.free(carries)
    for q in flip:
        C.x(q)


def build_rows(C: Circ, p, cat, G: int, rows) -> None:
    """Every live row of one leaf, on the shared ``W``-wire gradient."""
    W = len(cat)
    for j, d in rows:
        s = j - G
        lo = max(s, 0)
        build_row(C, p, cat[lo:], max(-s, 0), d)


def row_value(P: int, W: int, G: int, rows) -> int:
    """What the rows add into the gradient, mod 2^W (the exact kick value)."""
    total = 0
    for j, d in rows:
        s = j - G
        lo = max(s, 0)
        L = W - lo
        shifted = P >> max(-s, 0) if s <= 0 else P
        total += d * (shifted % (1 << L)) * (1 << lo)
    return total % (1 << W)


def row_ands(W: int, G: int, rows) -> int:
    """The ANDs of those rows: ``max(L - 2, 0)`` each."""
    return sum(max(W - max(j - G, 0) - 2, 0) for j, d in rows)


def worst_row_ands(W: int, G: int) -> int:
    """The worst case over every turn: what `tariffs::cma_rows(W, G)` charges."""
    return max(row_ands(W, G, [(j, d) for j, d in naf(K) if j - G < W])
               for K in range(1 << (W + G)))


# ------------------------------------------------------- the signed shells

def signed_product(C: Circ, xs, zs, p, adder="gidney") -> None:
    """``p = signed(xs) * signed(zs)``: the ``signed_product`` shell's rows."""
    wx, wz = len(xs), len(zs)
    for i in range(wx):
        t = C.alloc(wz + 1)
        for j in range(wz):
            C.and_(xs[i], zs[j], t[j])
        C.cx(t[wz - 1], t[wz])
        if i > 0:
            C.cx(p[i + wz - 1], p[i + wz])
        add_into(C, t, p[i:i + wz + 1], adder, subtract=(i == wx - 1))
        C.cx(t[wz - 1], t[wz])
        for j in range(wz):
            C.andi(xs[i], zs[j], t[j])
        C.free(t)


def build_cma_leaf(widths, W: int, G: int, rows, adder="gidney"):
    """The cma leaf on two or three operands: signed shell(s), rows, uncompute.

    Returns ``(C, regs, cat, p)``: the circuit, the operand registers, the
    gradient register and the product register the rows read.
    """
    C = Circ()
    regs = [C.alloc(w) for w in widths]
    cat = C.alloc(W)
    C.inputs_done()
    if len(widths) == 2:
        wx, wz = widths
        p = C.alloc(wx + wz)
        start = C.mark()
        signed_product(C, regs[0], regs[1], p, adder)
        held = [p]
    else:
        wx, wy, wz = widths
        p1 = C.alloc(wx + wy)
        start = C.mark()
        signed_product(C, regs[0], regs[1], p1, adder)
        p = C.alloc(wx + wy + wz)
        signed_product(C, p1, regs[2], p, adder)
        held = [p1]
    compute = C.block(start)
    build_rows(C, p, cat, G, rows)
    C.extend(_invert(compute))
    for reg in held:
        C.free(reg)
    return C, regs, cat, p
