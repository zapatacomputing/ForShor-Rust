"""The load-free (``load_free_leaf_p``) phase leaf, built gate by gate.

The leaf owes ``exp(2 pi i tau P)`` on the two's-complement product ``P`` of its
operands.  The product leaf computes ``P`` into a register and rotates each of its
bits; the load-free leaf keeps that product and replaces every rotation by a
*site kick*: add the classical constant ``K`` (the bit's turn, rounded to ``b``
bits), controlled on that one product bit, into a phase-gradient catalyst.

The site kick is ForShor ``Shor.AF.Kick.siteKickOps`` transcribed op for op
(``ForShor/ShorVerification/Implementation/AF/Kick.lean``):

* ``L = b - 3``; ``K = Klo + 2^L Ktop`` with ``Klo < 2^L`` and ``Ktop < 8``;
* the low ``L`` positions are a Gidney ripple of ``Klo`` (controlled on ``q``) into
  the catalyst's ``L`` wires, one AND onto a clean carry per position (none at
  position 0 when ``Klo`` is even), every AND uncomputed by measurement;
* the carry-out ``c_L`` gets ``1/8`` turn (a T gate) and ``q`` gets ``Ktop/8``
  turns (``T^Ktop``: one T when ``Ktop`` is odd, Clifford otherwise).

The catalyst is the low ``b - 3`` wires of the ``b``-bit gradient
``2^(-b/2) sum_k exp(-2 pi i k / 2^b) |k>`` (Lean ``gradientLow``,
``SiteKickLowStmt``): the gradient is a product state and the top three wires are
never touched, so the circuit holds ``b - 3`` catalyst wires and ``b - 3`` carries.

Phases are integers in units of ``1/2^b`` turn.  Correctness is checked by the lane
method: on every catalyst basis value ``k`` the circuit maps ``k -> k'`` with phase
``ph``; the catalyst is an eigenstate with the right eigenvalue iff
``ph + (k' - k) = K q (mod 2^b)`` for every ``k``.  Everything is measured; nothing
here reads ForShor-Rust.
"""

from __future__ import annotations

from .leaves import _csub_shifted, _rows_product
from .rsim import ALLOC, AND, ANDI, CX, FREE, PH, Circ, bits, inverse, twos, value


def site_kick(C: Circ, q: int, K: int, b: int, g) -> None:
    """``siteKickOps q K b g c`` on the low ``b - 3`` catalyst wires ``g``.

    Allocates the ``b - 3`` clean carries, emits the kick, frees them clean.
    """
    assert b >= 4 and len(g) == b - 3
    L = b - 3
    D = 1 << b
    K %= D
    klo, ktop = K % (1 << L), K >> L
    car = C.alloc(L)
    c = [None] + car                       # c[i]: carry into position i; c[L] the carry-out
    fwd, bwd = [], []
    for i in range(L):
        if i == 0:
            if klo & 1:
                fwd.append((AND, q, g[0], c[1]))
                bwd.append([(ANDI, q, g[0], c[1]), (CX, q, g[0])])
            else:
                bwd.append([])
        elif (klo >> i) & 1:
            fwd += [(CX, c[i], q), (CX, c[i], g[i]), (AND, q, g[i], c[i + 1]),
                    (CX, c[i], c[i + 1]), (CX, c[i], q)]
            bwd.append([(CX, c[i], c[i + 1]), (CX, c[i], q), (ANDI, q, g[i], c[i + 1]),
                        (CX, c[i], q), (CX, q, g[i])])
        else:
            fwd.append((AND, g[i], c[i], c[i + 1]))
            bwd.append([(ANDI, g[i], c[i], c[i + 1]), (CX, c[i], g[i])])
    C.ops.extend(fwd)
    C.ph(c[L], D // 8)
    for blk in reversed(bwd):
        C.ops.extend(blk)
    if ktop:
        C.ph(q, ktop * (D // 8))
    C.free(car)


def t_gates(ops, b: int) -> int:
    """Bare T gates: phases that are an odd number of eighth turns.

    Every phase the kick emits is a multiple of an eighth turn (asserted): an even
    multiple is Clifford (S, Z), an odd one is one T.
    """
    eighth = (1 << b) // 8
    n = 0
    for o in ops:
        if o[0] == PH:
            assert o[2] % eighth == 0, f"phase {o[2]}/2^{b} is not Clifford+T"
            n += (o[2] // eighth) % 2
    return n


def measure(ops, b: int, base: int) -> dict:
    """ANDs, T (4 per AND plus the bare T gates) and ancilla peak, walked from ``ops``."""
    ands = sum(1 for o in ops if o[0] == AND)
    live = peak = 0
    for o in ops:
        if o[0] == ALLOC:
            live += len(o[1])
            peak = max(peak, live)
        elif o[0] == FREE:
            live -= len(o[1])
    tg = t_gates(ops, b)
    return {"and": ands, "t_gates": tg, "T": 4 * ands + tg, "peak": peak, "ancilla_peak": peak - base}


def build_site(K: int, b: int):
    """One site on its own: control ``q`` and the ``b - 3`` catalyst wires are the inputs."""
    C = Circ()
    q = C.alloc(1)[0]
    g = C.alloc(b - 3)
    C.inputs_done()
    site_kick(C, q, K, b, g)
    return C, q, g


def kick_turn(st_in: dict, st_out: dict, g, phase: int, b: int) -> int:
    """``ph + (k' - k) mod 2^b``: the eigenphase the catalyst sees on this lane."""
    return (phase + value(st_out, g) - value(st_in, g)) % (1 << b)


def check_site(K: int, b: int) -> dict:
    """Every control value and every catalyst basis value; returns the measured counts."""
    C, q, g = build_site(K, b)
    L = b - 3
    for qv in (0, 1):
        want = (K * qv) % (1 << b)
        for k in range(1 << L):
            init = {q: qv, **dict(zip(g, bits(k, L)))}
            st, ph = C.run(init)                      # raises on a dirty free / bad AND-dagger
            assert st[q] == qv, "control changed"
            assert kick_turn(init, st, g, ph, b) == want, (K, b, qv, k)
            assert len(st) == 1 + L, "ancilla leaked"
    return measure(C.ops, b, C.base)


# ------------------------------------------------------------------ the whole leaf

def site_constants(turn_num: int, width: int, b: int) -> list:
    """``K_i = turn * w_i * 2^b mod 2^b`` for the product bits, top bit negative.

    ``turn = turn_num / 2^b`` exactly, so the kicked phase is exactly
    ``turn * P`` and every input can be checked without rounding.
    """
    D = 1 << b
    return [(turn_num * ((1 << i) if i < width - 1 else -(1 << i))) % D for i in range(width)]


def build_load_free_leaf(widths, b: int, turn_num: int):
    """The product leaf (PP ``x z`` or PTP ``x y z``) with every rotation a site kick.

    Returns ``(C, regs, g)``; ``g`` (the ``b - 3`` catalyst wires) is an input, so
    ``ancilla_peak`` is the leaf's own workspace and the resident catalyst is ``len(g)``.
    """
    C = Circ()
    regs = [C.alloc(w) for w in widths]
    g = C.alloc(b - 3)
    C.inputs_done()
    if len(widths) == 2:
        x, z = regs
        p = C.alloc(len(x) + len(z))
        start = C.mark()
        if len(x) < len(z):
            _rows_product(C, z, x, p, "gidney")
        else:
            _rows_product(C, x, z, p, "gidney")
        _csub_shifted(C, x[-1], z, p, len(x), "gidney")
        _csub_shifted(C, z[-1], x, p, len(z), "gidney")
        held, sites = [p], p
    else:
        x, y, z = regs
        wxy = len(x) + len(y)
        p1 = C.alloc(wxy)
        start = C.mark()
        if len(x) >= len(y):
            _rows_product(C, x, y, p1, "gidney")
        else:
            _rows_product(C, y, x, p1, "gidney")
        _csub_shifted(C, x[-1], y, p1, len(x), "gidney")
        _csub_shifted(C, y[-1], x, p1, len(y), "gidney")
        p2 = C.alloc(wxy + len(z))
        if wxy >= len(z):
            _rows_product(C, p1, z, p2, "gidney")
        else:
            _rows_product(C, z, p1, p2, "gidney")
        _csub_shifted(C, p1[-1], z, p2, wxy, "gidney")
        _csub_shifted(C, z[-1], p1, p2, len(z), "gidney")
        held, sites = [p1], p2[:wxy + len(z) - 2]      # |x y z| < 2^(W-3): W-2 bits suffice
    compute = C.block(start)
    kick_start = C.mark()
    for qbit, K in zip(sites, site_constants(turn_num, len(sites), b)):
        site_kick(C, qbit, K, b, g)
    C.kick_block = (kick_start, C.mark())
    C.extend(inverse(compute))
    for reg in held:
        C.free(reg)
    return C, regs, g


def check_load_free_leaf(widths, b: int, turn_num: int) -> dict:
    """Every operand value and every catalyst basis value: the phase is exactly
    ``turn * P`` (mod 1), operands and catalyst restored, every ancilla freed clean."""
    C, regs, g = build_load_free_leaf(widths, b, turn_num)
    D = 1 << b
    L = b - 3
    space = 1
    for w in widths:
        space <<= w
    n = 0
    for i in range(space):
        vals, j = [], i
        for w in widths:
            vals.append(j & ((1 << w) - 1))
            j >>= w
        prod = 1
        for v, w in zip(vals, widths):
            prod *= twos(v, w)
        want = (turn_num * prod) % D
        for k in range(1 << L):
            init = dict(zip(g, bits(k, L)))
            for reg, v in zip(regs, vals):
                init.update(zip(reg, bits(v, len(reg))))
            st, ph = C.run(init)
            for reg, v in zip(regs, vals):
                assert value(st, reg) == v, "operand not restored"
            assert kick_turn(init, st, g, ph, b) == want, (widths, b, turn_num, vals, k)
            assert len(st) == sum(widths) + L, "ancilla leaked"
            n += 1
    out = measure(C.ops, b, C.base)
    lo, hi = C.kick_block
    out["kick"] = measure(C.ops[lo:hi], b, 0)
    out["sites"] = sum(1 for o in C.ops[lo:hi] if o[0] == ALLOC)
    out["resident"] = len(g)
    out["inputs_checked"] = n
    return out


def site_law(b: int) -> dict:
    """The worst case over every constant, as measured above.

    This is the candidate law of the built circuit.  It is evidence only: the binary
    does not charge it until a Lean theorem proves the built circuit's exact counts.
    """
    return {"and": b - 3, "T": 4 * (b - 3) + 2, "resident": b - 3, "transient": b - 3}


def ruled_site_law(b: int, mixed: bool) -> dict:
    """The law the binary charges per site (the package statement for the leaf form):
    ``b`` ANDs and ``4b`` T with mixed rounding, ``b - 2`` ANDs and ``4(b - 2)`` T with
    deterministic rounding; ``b`` catalyst wires resident and ``b - 2`` carries transient.
    """
    ands = b if mixed else b - 2
    return {"and": ands, "T": 4 * ands, "resident": b, "transient": b - 2}
