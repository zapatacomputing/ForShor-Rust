"""PhaseTripleProduct recursion, built gate by gate: ``exp(i * phi * x * y * z)``.

One band node splits each of the three w-bit operands into k limbs (k-1 unsigned
low limbs of ``limb = w // k`` bits, one signed top limb), widens every limb into a
working register of the node's common width ``c`` (low limbs zero-extended, the top
limb sign-extended by CNOT copies of its sign bit), and runs the band's operation
program on all three operands in lockstep.  At each checkpoint the working register
named by the checkpoint holds the operand evaluated at that point; a child phase
product of the three evaluations is applied there, weighted by the point's
interpolation weight (so the weighted children sum to ``x*y*z``).  The program
restores the limbs, the widening is undone, and every ancilla returns to |0>.

Two child widths:

* the band walk (no tree, or a ``1`` token): every child sees the full common
  width ``c`` of the working register;
* an explicit node (a ``2`` token): child ``j`` sees only the low ``n_j`` bits of
  the working register, where ``n_j`` is the exact two's-complement width of that
  point's evaluation (the bits above are sign copies and are never touched).

A child whose width is below every threshold (or a ``0`` token) is a triple leaf
(:func:`sim.leaves.build_triple_leaf`'s circuit); otherwise it recurses.

Widths are recomputed here from the band's linear rows (exact interval of every
intermediate value), independent of ForShor-Rust, for every op code.  The circuit
builds the adder ops (code 3, shift 0) and checkpoints (code 4); other codes raise.
"""

from __future__ import annotations

import random
from fractions import Fraction

from .adders import add, sub
from .leaves import _csub_shifted, _rotations, _rows_product
from .rsim import Circ, PH, bits, inverse, twos


# ---------------------------------------------------------------- band algebra

def _point_row(point, k, degree):
    """Evaluation row of one point over coefficients 0..degree (homogeneous for reciprocals)."""
    reciprocal, z = point
    if reciprocal:
        return [Fraction(z) ** (degree - m) if degree - m else Fraction(1) for m in range(degree + 1)]
    return [Fraction(z) ** m if m else Fraction(1) for m in range(degree + 1)]


def weights(points, k, limb):
    """w_j with sum_j w_j * P(p_j) = P(2^limb) for every degree-3(k-1) polynomial P."""
    d = 3 * (k - 1)
    rows = [_point_row(p, k, d) for p in points]
    assert len(rows) == d + 1
    # Solve rows^T w = b, b_m = 2^(limb m), by Gauss-Jordan over the rationals.
    n = d + 1
    a = [[rows[j][m] for j in range(n)] + [Fraction(1 << (limb * m))] for m in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if a[r][col] != 0)
        a[col], a[piv] = a[piv], a[col]
        inv = 1 / a[col][col]
        a[col] = [v * inv for v in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                f = a[r][col]
                a[r] = [x - f * y for x, y in zip(a[r], a[col])]
    return [a[j][n] for j in range(n)]


def _signed_width(lo, hi):
    n = 1
    while lo < -(1 << (n - 1)) or hi > (1 << (n - 1)) - 1:
        n += 1
    return n


def _range(row, limb, top):
    k = len(row)
    lo = hi = 0
    for i, a in enumerate(row):
        if i < k - 1:
            l_lo, l_hi = 0, (1 << limb) - 1
        else:
            l_lo, l_hi = -(1 << (top - 1)), (1 << (top - 1)) - 1
        lo += min(a * l_lo, a * l_hi)
        hi += max(a * l_lo, a * l_hi)
    return lo, hi


def band_widths(band, w):
    """(limb, top, common, [point widths], [checkpoint registers]) for one w-bit node."""
    k = band["k"]
    limb = w // k
    top = w - limb * (k - 1)
    rows = [[int(i == j) for j in range(k)] for i in range(k)]
    states = [r[:] for r in rows]
    point_w, regs = [], []
    for op in band["ops"]:
        if op[0] == 4:
            r = rows[op[1]]
            point_w.append(_signed_width(*_range(r, limb, top)))
            regs.append(op[1])
            continue
        r = rows[op[1]]
        if op[0] == 0:
            rows[op[1]] = [a << op[2] for a in r]
        elif op[0] == 1:
            assert all(a % (1 << op[2]) == 0 for a in r), "inexact shift"
            rows[op[1]] = [a >> op[2] for a in r]
        elif op[0] == 2:
            rows[op[1]] = [-a for a in r]
        else:
            sign = -1 if op[3] == 1 else 1
            rows[op[1]] = [a + sign * (b << op[4]) for a, b in zip(r, rows[op[2]])]
        states.append(rows[op[1]][:])
    common = max(_signed_width(*_range(r, limb, top)) for r in states)
    return limb, top, common, [min(p, common) for p in point_w], regs


# ---------------------------------------------------------------- circuit

def _leaf(C, x, y, z, weight):
    """The triple leaf (product form, Gidney rows), rotations scaled by ``weight``."""
    wx, wy, wz = len(x), len(y), len(z)
    wxy = wx + wy
    p1 = C.alloc(wxy)
    start = C.mark()
    if wx >= wy:
        _rows_product(C, x, y, p1, "gidney")
    else:
        _rows_product(C, y, x, p1, "gidney")
    _csub_shifted(C, x[-1], y, p1, wx, "gidney")
    _csub_shifted(C, y[-1], x, p1, wy, "gidney")
    p2 = C.alloc(wxy + wz)
    if wxy >= wz:
        _rows_product(C, p1, z, p2, "gidney")
    else:
        _rows_product(C, z, p1, p2, "gidney")
    _csub_shifted(C, p1[-1], z, p2, wxy, "gidney")
    _csub_shifted(C, z[-1], p1, p2, wz, "gidney")
    compute = C.block(start)
    rot = C.mark()
    _rotations(C, p2, None, width=max(wxy + wz - 2, 1))
    C.ops[rot:] = [(PH, o[1], o[2] * weight) for o in C.ops[rot:]]
    C.extend(inverse(compute))
    C.free(p1)


def _node(C, ops_x, ops_y, ops_z, band, limb, common, point_w, regs, explicit, child, adder):
    """Widen, run the program in lockstep, call ``child(j, x, y, z)`` at checkpoint j."""
    k = band["k"]
    work = []
    for reg in (ops_x, ops_y, ops_z):
        limbs = [reg[i * limb:(i + 1) * limb] for i in range(k - 1)] + [reg[(k - 1) * limb:]]
        ext = []
        for i, l in enumerate(limbs):
            pad = C.alloc(common - len(l))
            if i == k - 1:
                for q in pad:
                    C.cx(l[-1], q)
            ext.append((list(l) + pad, pad))
        work.append(ext)
    j = 0
    for op in band["ops"]:
        if op[0] == 4:
            n = point_w[j] if explicit else common
            child(j, *[work[s][op[1]][0][:n] for s in range(3)])
            j += 1
            continue
        if op[0] != 3 or op[4] != 0:
            raise NotImplementedError(f"circuit for op {op}")
        for s in range(3):
            (sub if op[3] == 1 else add)(C, work[s][op[2]][0], work[s][op[1]][0], adder)
    for s, reg in enumerate((ops_x, ops_y, ops_z)):
        for i in range(k - 1, -1, -1):
            full, pad = work[s][i]
            if i == k - 1:
                for q in reversed(pad):
                    C.cx(reg[-1], q)
            C.free(pad)


def build_tree(band, w, tree=None, adder="cuccaro"):
    """exp(i phi x y z) on three w-bit operands by ``band``'s recursion.

    ``tree`` is ForShor's preorder token list (``None``: the band walk).  Returns
    (Circ, x, y, z).  ``threshold`` of the band decides band-or-leaf on the band walk.
    """
    th = band["threshold"]
    C = Circ()
    x, y, z = C.alloc(w), C.alloc(w), C.alloc(w)
    C.inputs_done()
    toks = list(tree or [])

    def children_of(pos):
        """Preorder positions of the children of the node at ``pos``."""
        out, i = [], pos + 3
        for _ in range(toks[pos + 2]):
            out.append(i)
            i = skip(i)
        return out

    def skip(i):
        if toks[i] in (0, 1):
            return i + 1
        j = i + 3
        for _ in range(toks[i + 2]):
            j = skip(j)
        return j

    def call(rx, ry, rz, weight, pos):
        width = max(len(rx), len(ry), len(rz))
        if pos is None:
            explicit = False
            use_band = width >= th and min(len(rx), len(ry), len(rz)) // band["k"] > 0
        else:
            explicit = toks[pos] == 2
            use_band = explicit
        if use_band and min(len(rx), len(ry), len(rz)) // band["k"] > 0:
            limb, top, common, point_w, regs = band_widths(band, len(rx))
            use_band = 0 < common < len(rx)
        else:
            use_band = False
        if not use_band:
            _leaf(C, rx, ry, rz, weight)
            return
        wts = weights(band["points"], band["k"], limb)
        kids = children_of(pos) if explicit else None

        def child(j, cx, cy, cz):
            nxt = None
            if explicit:
                nxt = kids[j] if toks[kids[j]] != 1 else None
                if toks[kids[j]] == 0:
                    _leaf(C, cx, cy, cz, weight * wts[j])
                    return
            call(cx, cy, cz, weight * wts[j], nxt)

        _node(C, rx, ry, rz, band, limb, common, point_w, regs, explicit, child, adder)

    call(x, y, z, Fraction(1), 0 if toks and toks[0] != 1 else None)
    return C, x, y, z


def check_tree(band, w, tree=None, cases=60, seed=11):
    """Run on random and edge inputs; assert phase == x*y*z and clean restoration."""
    C, x, y, z = build_tree(band, w, tree)
    rng = random.Random(seed)
    top = (1 << w) - 1
    vals = [[rng.randrange(1 << w) for _ in range(3)] for _ in range(cases)]
    vals += [[0, 0, 0], [top, top, top], [1 << (w - 1)] * 3, [top >> 1] * 3]
    for v in vals:
        init = {}
        for reg, val in zip((x, y, z), v):
            init.update(dict(zip(reg, bits(val, w))))
        st, phase = C.run(init)
        want = twos(v[0], w) * twos(v[1], w) * twos(v[2], w)
        assert phase == want, (w, tree, v, phase, want)
        for reg, val in zip((x, y, z), v):
            assert sum(st[q] << i for i, q in enumerate(reg)) == val, "operand not restored"
        assert len(st) == 3 * w, "ancilla leaked"
    out = C.counts()
    out["inputs_checked"] = len(vals)
    return out
