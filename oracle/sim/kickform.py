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
