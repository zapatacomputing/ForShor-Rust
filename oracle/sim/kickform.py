"""The ancilla-free walk's tap emission, plain and in kick form (AF-B2u).

An ancilla-free (shave) node phases a bit ``b`` against partner registers: every tap block is

    theta * b * sum_R coef_R * val(R)

over two's-complement or unsigned registers ``R``.  Two emissions of exactly that phase are
built here, gate by gate, from the identity ``b * p = (b + p - (b XOR p)) / 2``:

``plain``  each (b, p) bit pair separately: ``CNOT(b -> p)``, a rotation of ``-theta/2`` on
           ``p``, the CNOT undone, then ``theta/2`` on ``b`` and ``theta/2`` on ``p``.  Three
           rotations per pair, which is why the plain walk's rotation census is ``3 * CP``.
``b2u``    the same identity with the rotations *merged* (ForShor `AF.KickForm`): the register
           is fanned out once (``CNOT(b -> R)``), kicked bit by bit with ``-coef/2`` while it
           holds ``R XOR b``, the fan-out undone; the ``theta/2`` share of every partner of the
           block is summed into ONE site kick on ``b``; and the ``theta/2`` share of each
           register is deferred to an accumulator keyed by the register and kicked once at the
           flush.  One kick per pair plus one merged kick per wire: ``CP + LIN``.

Merging rotations on one wire is exact, so the two emissions are the same diagonal unitary.
This file asserts nothing: :func:`phase_of` runs an emission on a basis state and returns its
exact rational phase, and the tests compare the two on every basis state.

Angles are rationals in units of pi, as ForShor's `AF.Op` taps are.  Nothing here reads
ForShor-Rust: the kick form is transcribed from `AF/KickForm.lean` (`ublock`, `flush`,
`block`, `realise`) and the plain form from `AF.Op.tap`.
"""

from __future__ import annotations

from fractions import Fraction

# op tags: ("cx", c, t), ("tof", a, b, t), ("kick", q, theta)
CX, TOF, KICK = "cx", "tof", "kick"


def wts(m: int, signed: bool) -> list[Fraction]:
    """Bit weights of an ``m``-bit register, two's complement when ``signed``."""
    return [Fraction(-(1 << i) if (signed and i == m - 1) else (1 << i)) for i in range(m)]


def sumw(m: int, signed: bool) -> Fraction:
    """``sum of the weights``: ``-1`` signed, ``2^m - 1`` unsigned (Lean `KickForm.sumw`)."""
    return Fraction(-1) if signed else Fraction((1 << m) - 1)


def val(bits: dict[int, int], reg: list[int], signed: bool) -> Fraction:
    w = wts(len(reg), signed)
    return sum((w[i] for i, q in enumerate(reg) if bits[q]), Fraction(0))


# ----------------------------------------------------------------- the two emissions

def plain_block(b: int, parts, ctrl: int | None = None, t: int | None = None) -> list[tuple]:
    """Every pair phased on its own: three rotations per (b, p) pair (`AF.Op.tap` / `.ctap`)."""
    ops: list[tuple] = []
    src = b
    if ctrl is not None:
        assert t is not None
        ops.append((TOF, ctrl, b, t))
        src = t
    for reg, signed, coef in parts:
        for i, q in enumerate(reg):
            theta = coef * wts(len(reg), signed)[i]
            ops += [(CX, src, q), (KICK, q, -theta / 2), (CX, src, q),
                    (KICK, src, theta / 2), (KICK, q, theta / 2)]
    if ctrl is not None:
        ops.append((TOF, ctrl, b, t))
    return ops


class B2u:
    """The AF-B2u emission of a tap program (Lean `KickForm.ublock` / `block` / `flush`)."""

    def __init__(self, ctrl: int | None = None, t: int | None = None):
        self.ops: list[tuple] = []
        self.acc: list[tuple[tuple[int, ...], bool, Fraction]] = []
        self.ctrl, self.t = ctrl, t

    def _add_acc(self, reg, signed, coef) -> None:
        key = tuple(reg)
        for i, (r, s, c) in enumerate(self.acc):
            if r == key:
                self.acc[i] = (r, s, c + coef)
                return
        self.acc.append((key, signed, coef))

    def _ublock(self, b: int, parts) -> None:
        site = Fraction(0)
        for reg, signed, coef in parts:
            fan = [(CX, b, q) for q in reg]
            self.ops += fan
            w = wts(len(reg), signed)
            self.ops += [(KICK, q, -coef / 2 * w[i]) for i, q in enumerate(reg)]
            self.ops += fan
            site += coef / 2 * sumw(len(reg), signed)
            self._add_acc(reg, signed, coef / 2)
        self.ops.append((KICK, b, site))

    def block(self, b: int, parts) -> None:
        parts = [p for p in parts if p[0]]
        if not parts:
            return
        if self.ctrl is None:
            self._ublock(b, parts)
        else:
            # The controlled `and` form: one clean transient t = ctrl AND b carries the block.
            self.ops.append((TOF, self.ctrl, b, self.t))
            self._ublock(self.t, parts)
            self.ops.append((TOF, self.ctrl, b, self.t))

    def flush(self) -> None:
        for reg, signed, coef in self.acc:
            w = wts(len(reg), signed)
            self.ops += [(KICK, q, coef * w[i]) for i, q in enumerate(reg)]
        self.acc = []


def b2u_program(blocks, ctrl: int | None = None, t: int | None = None) -> list[tuple]:
    """`blocks` is a list of (b, parts) or the marker ``"flush"``."""
    e = B2u(ctrl, t)
    for item in blocks:
        if item == "flush":
            e.flush()
        else:
            e.block(item[0], item[1])
    e.flush()
    return e.ops


def plain_program(blocks, ctrl: int | None = None, t: int | None = None) -> list[tuple]:
    ops: list[tuple] = []
    for item in blocks:
        if item == "flush":
            continue
        ops += plain_block(item[0], [p for p in item[1] if p[0]], ctrl, t)
    return ops


# ----------------------------------------------------------------- running and counting

def phase_of(ops, bits: dict[int, int]) -> Fraction:
    """Run an emission on a basis state: its exact phase (units of pi), after checking that
    every wire is restored."""
    st = dict(bits)
    ph = Fraction(0)
    for o in ops:
        if o[0] == CX:
            st[o[2]] ^= st[o[1]]
        elif o[0] == TOF:
            st[o[3]] ^= st[o[1]] & st[o[2]]
        else:
            if st[o[1]]:
                ph += o[2]
    assert st == bits, "a wire was not restored"
    return ph


def exact_phase(blocks, bits: dict[int, int], ctrl: int | None = None) -> Fraction:
    """The phase the tap program means: ``sum over blocks of theta * b * sum_R coef * val(R)``."""
    total = Fraction(0)
    for item in blocks:
        if item == "flush":
            continue
        b, parts = item
        if not bits[b] or (ctrl is not None and not bits[ctrl]):
            continue
        for reg, signed, coef in parts:
            if reg:
                total += coef * val(bits, list(reg), signed)
    return total


def sites(ops) -> int:
    """Kick sites: one phase gate each (what the binary's `SITE` census counts)."""
    return sum(1 for o in ops if o[0] == KICK)


def pairs(blocks) -> int:
    """``CP``: one (b, p) bit pair per partner bit of every block."""
    return sum(len(reg) for item in blocks if item != "flush" for reg, _, _ in item[1])


# ----------------------------------------------------------------- triple products (PhaseTripleProduct)
#
# The PhaseTripleProduct's phase is ``a * val(X) * val(Y) * val(Z)``: a product of three registers, so a tap is no
# longer one bit against one register.  The ancilla-free PTP walk (ForShor `PTP.AF`, kick form `PTP/AF/Kick.lean`)
# meets it in two places, and both reduce it to the pairwise identity above by a different parity:
#
# * the **leaf** (`leafK3`): for every bit pair ``x_i, y_j``, ``x_i * y_j = (x_i + y_j - (x_i XOR y_j)) / 2``, so
#   ``CNOT(x_i -> y_j)`` turns ``y_j`` into the parity, a one-bit block against ``Z`` at ``-t/2`` kicks it, and the
#   CNOT is undone; the ``x_i / 2`` and ``y_j / 2`` shares are two whole grids, ``X x Z`` at ``a * sum(wy) / 2`` and
#   ``Y x Z`` at ``a * sum(wx) / 2``.  Uncontrolled: no transient.
# * the **slices**: every overflow bit ``c`` of one operand multiplies a pairwise product of the other two, so its taps
#   are controlled, ``theta * c * b * val(R)``.  The `and` form puts ``t = c AND b`` on ONE clean transient (a fresh
#   qubit on the PTP board), kicks ``t`` against ``R`` as an uncontrolled block, and uncomputes it: two Toffolis per
#   block (8 T, the census's ``kick_ands``), and the transient is the one qubit the kick form adds besides the
#   catalyst and its carries.
#
# The plain walk (`PTP.AF.leaf`, the CCP slices) is the same phase with every pair's three rotations spelled out.

def leaf3_plain(a: Fraction, X, Y, Z, fx: bool, fy: bool, fz: bool) -> list[tuple]:
    """The plain PTP leaf: the CNOT-conjugated CPhase grids, three rotations per (bit, partner bit) pair.  Its pairs
    are ``wx*wy*wz + wx*wz + wy*wz``, the binary's plain leaf census (`triple_grid`)."""
    wx, wy = wts(len(X), fx), wts(len(Y), fy)
    ops: list[tuple] = []
    for i, xi in enumerate(X):
        for j, yj in enumerate(Y):
            t = a * wx[i] * wy[j]
            ops.append((CX, xi, yj))
            ops += plain_block(yj, [(list(Z), fz, -t / 2)])
            ops.append((CX, xi, yj))
    sx, sy = sum(wx, Fraction(0)), sum(wy, Fraction(0))
    for i, xi in enumerate(X):
        ops += plain_block(xi, [(list(Z), fz, a * sy / 2 * wx[i])])
    for j, yj in enumerate(Y):
        ops += plain_block(yj, [(list(Z), fz, a * sx / 2 * wy[j])])
    return ops


def leaf3_b2u(a: Fraction, X, Y, Z, fx: bool, fy: bool, fz: bool) -> list[tuple]:
    """The PTP leaf in kick form (Lean `PTPKick.leafK3`): per pair a one-bit block on the parity, flushed; then the
    ``X x Z`` and ``Y x Z`` grids, one block per bit and one flush each."""
    wx, wy = wts(len(X), fx), wts(len(Y), fy)
    ops: list[tuple] = []
    for i, xi in enumerate(X):
        for j, yj in enumerate(Y):
            t = a * wx[i] * wy[j]
            ops.append((CX, xi, yj))
            ops += b2u_program([(yj, [(list(Z), fz, -t / 2)])])
            ops.append((CX, xi, yj))
    sx, sy = sum(wx, Fraction(0)), sum(wy, Fraction(0))
    ops += b2u_program([(xi, [(list(Z), fz, a * sy / 2 * wx[i])]) for i, xi in enumerate(X)])
    ops += b2u_program([(yj, [(list(Z), fz, a * sx / 2 * wy[j])]) for j, yj in enumerate(Y)])
    return ops


def slice_blocks(a: Fraction, B, R, fb: bool, fr: bool) -> list[tuple]:
    """One controlled slice's taps, ``a * c * val(B) * val(R)``: a block per bit of ``B`` against ``R`` (the control
    ``c`` is the program's)."""
    wb = wts(len(B), fb)
    return [(b, [(list(R), fr, a * wb[i])]) for i, b in enumerate(B)]


def triple_by_slices(a: Fraction, X, Y, Z, fx, fy, fz, t: int, form: str) -> list[tuple]:
    """``a * X * Y * Z`` as one controlled slice per bit of ``Z``: under control ``z_k`` the pairwise product
    ``(a * wz_k) * X * Y``.  ``form`` is ``plain`` (every pair three rotations under the transient) or ``b2u``."""
    wz = wts(len(Z), fz)
    ops: list[tuple] = []
    for k, zk in enumerate(Z):
        blocks = slice_blocks(a * wz[k], X, Y, fx, fy)
        ops += (b2u_program if form == "b2u" else plain_program)(blocks, zk, t)
    return ops


def triple_walk_step(a: Fraction, X, Y, Z, fx, fy, fz, t: int, form: str) -> list[tuple]:
    """One node of the walk's shape: ``Z``'s top bit is an overflow bit consumed by a controlled slice (the pairwise
    product of the other two under it), and the rest is a child triple product, priced as the leaf."""
    assert len(Z) >= 2
    top, low = Z[-1], list(Z[:-1])
    w_top = wts(len(Z), fz)[-1]
    child = (leaf3_b2u if form == "b2u" else leaf3_plain)(a, X, Y, low, fx, fy, False)
    blocks = slice_blocks(a * w_top, X, Y, fx, fy)
    sl = (b2u_program if form == "b2u" else plain_program)(blocks, top, t)
    return sl + child


def exact_phase3(a: Fraction, X, Y, Z, fx, fy, fz, bits: dict[int, int]) -> Fraction:
    """``a * val(X) * val(Y) * val(Z)`` on a basis state (units of pi)."""
    return a * val(bits, list(X), fx) * val(bits, list(Y), fy) * val(bits, list(Z), fz)


def toffolis(ops) -> int:
    return sum(1 for o in ops if o[0] == TOF)


def cnots(ops) -> int:
    return sum(1 for o in ops if o[0] == CX)


def wires(ops) -> set[int]:
    """Every wire an emission names (its live qubits, catalyst aside)."""
    out: set[int] = set()
    for o in ops:
        out.update(o[1:-1] if o[0] == KICK else o[1:])
    return out


def kick_inst_law(blocks: list[tuple[int, list[int]]], union: list[int], ctrl: bool) -> tuple[int, int, int]:
    """The binary's census of one kick instance (`kick_inst`, AF-B2u): ``blocks`` is ``[(n, [m, ...]), ...]`` (``n``
    blocks against registers of those widths), ``union`` the registers flushed once.  Returns (sites, CNOTs,
    kick_ands): a site kick per block, a kick per partner bit per block and per flushed bit, two CNOTs per partner bit
    per block, and one `and` (two Toffolis) per controlled block."""
    sites = cn = ands = 0
    for n, regs in blocks:
        regs = [m for m in regs if m > 0]
        if n == 0 or not regs:
            continue
        sites += n + sum(m * n for m in regs)
        cn += sum(2 * m * n for m in regs)
        ands += n if ctrl else 0
    return sites + sum(union), cn, ands


def leaf3_law(wx: int, wy: int, wz: int) -> tuple[int, int]:
    """The binary's kick-form PTP leaf census (`build_shave_extended`, ``leaf3``): (sites, CNOTs)."""
    one = kick_inst_law([(1, [wz])], [wz], False)
    gx = kick_inst_law([(wx, [wz])], [wz], False)
    gy = kick_inst_law([(wy, [wz])], [wz], False)
    return (wx * wy * one[0] + gx[0] + gy[0], 2 * wx * wy + wx * wy * one[1] + gx[1] + gy[1])
