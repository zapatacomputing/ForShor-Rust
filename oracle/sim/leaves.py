"""PhaseProduct / PhaseTripleProduct leaf circuits.

A leaf applies ``exp(i * phi * x * z)`` (or ``x*y*z``) where x, z are two's-complement
registers.  Every circuit here is built gate by gate and its phase is checked on every
basis state at small widths; its Toffoli/AND/rotation counts and its ancilla peak are
then *measured* from the op list, never asserted.

Forms
-----
``product``  the board / default leaf ForShor-Rust prices with ``tariffs::leaf`` and
             ``extended::leaf_tariff_rect``: an unsigned schoolbook product into a
             (wx+wz)-bit register, two controlled sign folds, one rotation per product
             bit, then the whole compute inverted.
``signed``   the ``signed_product`` shell: rows ``AND(x_i, z)`` added into a (wz+1)-bit
             sliding window with sign extension, the top (sign) row subtracted.
``triple``   PTP: ``p1 = x*y`` (product form), then ``p2 = p1*z``, rotations on p2.
``cphase``   the Lean naive leaf: one two-qubit controlled phase per bit pair, 0 ancilla.

Options: ``adder`` in {"gidney", "cuccaro"}, ``controlled`` (one control qubit gating
the whole phase), ``rows`` orientation.
"""

from __future__ import annotations

import random

from .rsim import Circ, bits, value, inverse, twos
from .adders import add_into, add, sub


# ---------------------------------------------------------------- building blocks

def _rows_product(C, row_reg, idx_reg, p, adder):
    """p += unsigned(row_reg) * unsigned(idx_reg): one row per bit of idx_reg.

    Row j is ``t = row_reg AND idx_reg[j]`` (len(row_reg) ANDs), added into
    ``p[j : j+len(row_reg)+1]``.  The first row is a copy, so it needs no adder.
    """
    wr, wi = len(row_reg), len(idx_reg)
    for j in range(wi):
        t = C.alloc(wr)
        for i in range(wr):
            C.and_(row_reg[i], idx_reg[j], t[i])
        if j == 0:
            for i in range(wr):
                C.cx(t[i], p[i])
        else:
            add_into(C, t, p[j:j + wr + 1], adder)
        for i in range(wr):
            C.andi(row_reg[i], idx_reg[j], t[i])
        C.free(t)


def _csub_shifted(C, ctrl, src, p, shift, adder):
    """p -= ctrl * unsigned(src) * 2^shift  (a controlled sign fold)."""
    win = p[shift:]
    m = min(len(src), len(win))
    if m == 0:
        return
    t = C.alloc(m)
    for i in range(m):
        C.and_(src[i], ctrl, t[i])
    add_into(C, t, win, adder, subtract=True)
    for i in range(m):
        C.andi(src[i], ctrl, t[i])
    C.free(t)


def _rotations(C, p, ctrl=None, width=None):
    """One rotation per bit of p, the top bit negative (p read as two's complement).

    With a control, each rotation is gated by one AND (the binary's +4 T per rotation).
    """
    n = width if width is not None else len(p)
    for i in range(n):
        coef = (1 << i) if i < n - 1 else -(1 << i)
        if ctrl is None:
            C.ph(p[i], coef)
        else:
            a = C.alloc(1)[0]
            C.and_(ctrl, p[i], a)
            C.ph(a, coef)
            C.andi(ctrl, p[i], a)
            C.free([a])


# ---------------------------------------------------------------- leaf forms

def build_product_leaf(wx, wz, adder="gidney", controlled=False, rows="min"):
    """The board/default product leaf.  Returns (Circ, x, z, ctrl).

    ``rows="min"``: rows run along the shorter operand and the row register is the
    longer one -- the orientation whose Toffoli-class count is ``2*wx*wz - max(wx,wz)``,
    i.e. the one ForShor-Rust prices.  ``rows="max"`` is the other orientation
    (``2*wx*wz - min``: more T, less Q).
    """
    C = Circ()
    x = C.alloc(wx)
    z = C.alloc(wz)
    ctrl = C.alloc(1)[0] if controlled else None
    C.inputs_done()
    p = C.alloc(wx + wz)
    start = C.mark()
    long_, short_ = (x, z) if wx >= wz else (z, x)
    if rows == "min":
        row_reg, idx_reg = long_, short_
    else:
        row_reg, idx_reg = short_, long_
    # the unsigned product sits at the low end either way: rows are shifted by the
    # index bit's weight, so the orientation only swaps which register is copied.
    if rows == "min" and wx < wz:
        _rows_product(C, z, x, p, adder)
    elif rows == "min":
        _rows_product(C, x, z, p, adder)
    else:
        _rows_product(C, row_reg, idx_reg, p, adder)
    _csub_shifted(C, x[-1], z, p, wx, adder)      # - x_sign * 2^wx * unsigned(z)
    _csub_shifted(C, z[-1], x, p, wz, adder)      # - z_sign * 2^wz * unsigned(x)
    compute = C.block(start)
    _rotations(C, p, ctrl)
    C.extend(inverse(compute))
    C.free(p)
    return C, x, z, ctrl


def build_signed_leaf(wx, wz, adder="gidney", controlled=False):
    """The ``signed_product`` shell: 4*wx*wz Toffoli-class ops, wx+wz rotations."""
    C = Circ()
    x = C.alloc(wx)
    z = C.alloc(wz)
    ctrl = C.alloc(1)[0] if controlled else None
    C.inputs_done()
    signed_shell(C, x, z, adder=adder, ctrl=ctrl)
    return C, x, z, ctrl


def signed_shell(C, x, z, adder="gidney", ctrl=None):
    """Apply the ``signed_product`` shell to two registers that are already live.

    The same circuit `build_signed_leaf` wraps: rows ``AND(x_i, z)`` added into a
    sliding ``(wz+1)``-bit window with sign extension, the top (sign) row subtracted,
    one rotation per product bit, then the whole compute inverted.  Used both as a
    standalone leaf and as the child of an ancilla-free (shave) node
    (`sim.shave.signed_leaf_node`), so one construction serves both.
    """
    wx, wz = len(x), len(z)
    p = C.alloc(wx + wz)
    start = C.mark()
    for i in range(wx):
        t = C.alloc(wz + 1)
        for j in range(wz):
            C.and_(x[i], z[j], t[j])
        C.cx(t[wz - 1], t[wz])                     # sign-extend the row (x_i * z is signed)
        if i > 0:
            C.cx(p[i + wz - 1], p[i + wz])         # sign-extend the running window
        win = p[i:i + wz + 1]
        add_into(C, t, win, adder, subtract=(i == wx - 1))
        C.cx(t[wz - 1], t[wz])
        for j in range(wz):
            C.andi(x[i], z[j], t[j])
        C.free(t)
    compute = C.block(start)
    _rotations(C, p, ctrl)
    C.extend(inverse(compute))
    C.free(p)


def build_signed_triple_leaf(wx, wy, wz, adder="gidney", controlled=False):
    """PTP ``signed_product`` shell exp(i phi x y z): p1 = x*y (signed shell),
    held while p2 = p1*z (signed shell) runs, rotations on p2."""
    C = Circ()
    x = C.alloc(wx)
    y = C.alloc(wy)
    z = C.alloc(wz)
    ctrl = C.alloc(1)[0] if controlled else None
    C.inputs_done()
    wxy = wx + wy
    p1 = C.alloc(wxy)
    start = C.mark()
    if wy <= wx:
        _signed_mul_into(C, x, y, p1, adder=adder)
    else:
        _signed_mul_into(C, y, x, p1, adder=adder)
    p2 = C.alloc(wxy + wz)
    if wz <= wxy:
        _signed_mul_into(C, p1, z, p2, adder=adder)
    else:
        _signed_mul_into(C, z, p1, p2, adder=adder)
    compute = C.block(start)
    _rotations(C, p2, ctrl, width=max(wxy + wz - 2, 1))
    C.extend(inverse(compute))
    C.free(p1)
    return C, x, y, z, ctrl


def _signed_mul_into(C, x, z, p, adder="gidney"):
    """Add two's-complement ``x * z`` into freshly allocated ``(len(x)+len(z))``-bit ``p``."""
    wx, wz = len(x), len(z)
    for i in range(wx):
        t = C.alloc(wz + 1)
        for j in range(wz):
            C.and_(x[i], z[j], t[j])
        C.cx(t[wz - 1], t[wz])
        if i > 0:
            C.cx(p[i + wz - 1], p[i + wz])
        win = p[i:i + wz + 1]
        add_into(C, t, win, adder, subtract=(i == wx - 1))
        C.cx(t[wz - 1], t[wz])
        for j in range(wz):
            C.andi(x[i], z[j], t[j])
        C.free(t)


def build_triple_leaf(wx, wy, wz, adder="gidney", controlled=False):
    """PTP leaf exp(i phi x y z): p1 = x*y (product form), p2 = p1*z, rotations on p2."""
    C = Circ()
    x = C.alloc(wx)
    y = C.alloc(wy)
    z = C.alloc(wz)
    ctrl = C.alloc(1)[0] if controlled else None
    C.inputs_done()
    wxy = wx + wy
    p1 = C.alloc(wxy)
    start = C.mark()
    if wx >= wy:
        _rows_product(C, x, y, p1, adder)
    else:
        _rows_product(C, y, x, p1, adder)
    _csub_shifted(C, x[-1], y, p1, wx, adder)
    _csub_shifted(C, y[-1], x, p1, wy, adder)
    p2 = C.alloc(wxy + wz)
    if wxy >= wz:
        _rows_product(C, p1, z, p2, adder)
    else:
        _rows_product(C, z, p1, p2, adder)
    _csub_shifted(C, p1[-1], z, p2, wxy, adder)
    _csub_shifted(C, z[-1], p1, p2, wz, adder)
    compute = C.block(start)
    _rotations(C, p2, ctrl, width=wxy + wz - 2)     # |x y z| < 2^(W-3): W-2 bits suffice
    C.extend(inverse(compute))   # frees p2 where it was allocated
    C.free(p1)
    return C, x, y, z, ctrl


def build_cphase_leaf(wx, wz, controlled=False):
    """Lean's naive leaf: one two-qubit controlled phase per bit pair, 0 ancilla.

    Counted as wx*wz rotations (Lean charges 3 Rz each) and no Toffoli.  With a
    control the pair phase becomes a three-qubit phase; one AND per pair is charged.
    """
    C = Circ()
    x = C.alloc(wx)
    z = C.alloc(wz)
    ctrl = C.alloc(1)[0] if controlled else None
    C.inputs_done()
    # a*b = (a + b - (a XOR b)) / 2, so one pair costs three Rz and no ancilla
    # (Lean's "3 Rz per CPhase").  Phases are tracked in units of phi/2, so the
    # circuit's recorded coefficient is twice the mathematical one.  Rotations on
    # the same wire merge, giving wx*wz + wx + wz rotations in all.
    C.phase_scale = 2
    coef = lambda i, j: ((-1 if i == wx - 1 else 1) * (-1 if j == wz - 1 else 1)
                         * (1 << (i + j)))
    for i in range(wx):
        if ctrl is None:
            a = x[i]
        else:
            a = C.alloc(1)[0]
            C.and_(ctrl, x[i], a)
        for j in range(wz):
            C.cx(a, z[j])
            C.ph(z[j], -coef(i, j))
            C.cx(a, z[j])
        C.ph(a, sum(coef(i, j) for j in range(wz)))
        if ctrl is not None:
            C.andi(ctrl, x[i], a)
            C.free([a])
    for j in range(wz):
        C.ph(z[j], sum(coef(i, j) for i in range(wx)))
    return C, x, z, ctrl


# ---------------------------------------------------------------- checking

def check_leaf(build, widths, controlled=False, exhaustive_limit=4096, seed=7, **kw):
    """Run the leaf on basis states and assert the accumulated phase is phi*prod.

    Returns the measured counts plus the number of inputs checked.
    """
    if len(widths) == 2:
        C, x, z, ctrl = build(widths[0], widths[1], controlled=controlled, **kw)
        regs = [x, z]
    else:
        C, x, y, z, ctrl = build(widths[0], widths[1], widths[2], controlled=controlled, **kw)
        regs = [x, y, z]
    space = 1
    for w in widths:
        space *= 1 << w
    cases = []
    if space <= exhaustive_limit:
        def gen(i):
            out = []
            for w in widths:
                out.append(i & ((1 << w) - 1))
                i >>= w
            return out
        cases = [gen(i) for i in range(space)]
    else:
        rng = random.Random(seed)
        cases = [[rng.randrange(1 << w) for w in widths] for _ in range(400)]
        cases += [[0] * len(widths), [(1 << w) - 1 for w in widths],
                  [1 << (w - 1) for w in widths]]
    n_checked = 0
    for vals in cases:
        for cv in ((0, 1) if controlled else (1,)):
            init = {}
            for reg, v in zip(regs, vals):
                init.update(dict(zip(reg, bits(v, len(reg)))))
            if ctrl is not None:
                init[ctrl] = cv
            st, phase = C.run(init)
            want = cv * getattr(C, "phase_scale", 1)
            for v, w in zip(vals, widths):
                want *= twos(v, w)
            assert phase == want, (widths, vals, cv, phase, want)
            for reg, v in zip(regs, vals):
                assert value(st, reg) == v, "operand not restored"
            assert len(st) == sum(widths) + (1 if controlled else 0), "ancilla leaked"
            n_checked += 1
    out = C.counts()
    out["inputs_checked"] = n_checked
    return out


# ---------------------------------------------------------------- priced values

def priced_product_leaf(wx, wz, controlled=False):
    """ForShor-Rust ``tariffs::leaf`` / ``leaf_tariff_rect`` (PP) -- what the binary charges."""
    tof = 2 * (2 * wx * wz - max(wx, wz))
    ands = 2 * ((2 * wx - 1) + (2 * wz - 1))
    rot = wx + wz
    t = 4 * (tof + ands) + (4 * rot if controlled else 0)
    return {"toffoli": tof, "and": ands, "rotations": rot, "T": t}


def priced_triple_leaf(wx, wy, wz):
    prod = lambda a, b: 2 * a * b - max(a, b)
    fold = lambda w: 2 * w - 1
    wxy = wx + wy
    tof = 2 * (prod(wx, wy) + prod(wxy, wz))
    ands = 2 * (fold(wx) + fold(wy) + fold(wxy) + fold(wz))
    rot = max(wx + wy + wz - 2, 1)
    return {"toffoli": tof, "and": ands, "rotations": rot, "T": 4 * (tof + ands)}


def signed_shell_need(wx, wz):
    """Clean qubits the ``signed_product`` shell holds while it runs, measured
    from its circuit (:func:`build_signed_leaf`): ``wx + 3*wz + 1`` with the rows
    over ``x``.  The product is symmetric, so a walk runs the rows over whichever
    register gives the smaller peak."""
    return min(build_signed_leaf(a, b)[0].counts()["ancilla_peak"]
               for a, b in ((wx, wz), (wz, wx)))


def priced_signed_leaf(wx, wz):
    """The signed_product shell price: 16*wx*wz T, wx+wz rotations."""
    return {"toffoli": 4 * wx * wz, "and": 0, "rotations": wx + wz, "T": 16 * wx * wz}


def signed_triple_shell_need(wx, wy, wz):
    """Clean qubits the 3-operand ``signed_product`` shell holds while it runs,
    measured from its circuit (:func:`build_signed_triple_leaf`):
    ``(wx + wy) + signed_shell_need(wx + wy, wz)``."""
    return build_signed_triple_leaf(wx, wy, wz)[0].counts()["ancilla_peak"]


def priced_signed_triple_leaf(wx, wy, wz):
    """The 3-operand signed_product shell price: 16*(wx*wy + (wx+wy)*wz) T,
    max(wx+wy+wz-2, 1) rotations."""
    wxy = wx + wy
    tof = 4 * (wx * wy + wxy * wz)
    rot = max(wxy + wz - 2, 1)
    return {"toffoli": tof, "and": 0, "rotations": rot, "T": 4 * tof}
