"""Leaf bloqs for the design tree, each costed from the circuit its builder wires.

Every bloq here answers one question: *what does this leaf actually cost if you build
it?* Each one wires its circuit in `build_composite_bloq` and tallies the very same
sub-bloqs, in the same loops, in `build_call_graph`; `test_bloq_library.py` decomposes
each leaf and checks the two agree on every field of `QECGatesCost`. A leaf therefore
cannot claim a cost its circuit does not pay.

Uncompute is part of the construction, never a discount applied afterwards. A leaf that
builds a value into scratch runs the builder backwards before it returns, and the
backward pass is in the call graph with everything else: measurement-based `And` undo
costs no T, a coherent Toffoli undo costs another Toffoli, and which one a leaf uses is
the leaf's own choice, visible in its counts.

A controlled leaf is a different circuit, not a discount or a surcharge on the plain one:
it carries a `ctrl` register and wires the controlled construction (a controlled adder, a
controlled phase, a Toffoli where the plain leaf has a CNOT). A leaf with no controlled
construction refuses to be built under one rather than quoting the body's price.

The leaves:

  * `PhaseCellGridLeafBloq` -- one controlled-phase per tap site (`rotations` form).
  * `ProductAccumulatorLeafBloq` -- schoolbook product into an accumulator, one phase per
    accumulator bit, then the multiplier run backwards (`uniform`, `signed_product`).
  * `CatalyticProductLeafBloq` -- the same product, added once into a resident phase
    gradient instead of turning any rotation at all (`cma`).
  * `ExactQftLeafBloq`, `RippleAdderLeafBloq` -- the textbook QFT and adder leaves.
  * `HrsSignedLeafBloq` -- the comparator's carry ladder and sign read-out.
  * `SlicedAdderSplitBloq` -- one adder replaced by its shifted slices.
  * `UnaryLookupLeafBloq` -- unary iteration over the address space, coherent or measured.
  * `NegationLeafBloq`, `BandOwnBloq` -- the template's negation and a band's own round.

Widths travel with the bloq as `NodeBuild(bloq, peak, live)`: `live` is what the leaf
holds on entry and exit, `peak` its maximum. The design fold needs both, because the
parallel law is `max(peak_a + live_b, peak_b + live_a)` and not a sum.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import cached_property
import math
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import attrs
import numpy as np
import sympy

from qualtran import (
    Bloq,
    BloqBuilder,
    DecomposeTypeError,
    QAny,
    QBit,
    QUInt,
    Register,
    Signature,
    SoquetT,
)
from qualtran.bloqs.arithmetic import Add, CAdd, LessThanEqual, Negate
from qualtran.bloqs.basic_gates import (
    CHadamard,
    CNOT,
    Hadamard,
    Toffoli,
    TwoBitCSwap,
    XGate,
    ZPowGate,
)
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

#: Largest leaf the explicit cell-by-cell constructions will walk.
MAX_LEAF_CELLS = 1 << 22

#: Widest leaf `build_composite_bloq` will wire out in full; above it the costs come from
#: the call graph, which walks the same loops.
MAX_WIRED_QUBITS = 10

#: Below this exponent a phase written as a float is indistinguishable from no phase at
#: all, and would be counted as a Clifford. A tap that fine is still a tap, so its angle
#: is carried exactly instead, and it is counted as the rotation it is.
MIN_FLOAT_EXPONENT = Fraction(1, 1 << 20)


class LeafFormError(ValueError):
    """A leaf cannot be built as asked."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


def _dtype(bits: int) -> Any:
    return QBit() if bits == 1 else QUInt(bits)


def check_width(name: str, value: Any, *, low: int = 1, high: int = 1 << 20) -> int:
    if type(value) is bool or type(value) is not int or not (low <= value <= high):
        raise LeafFormError("leaf_width", f"{name}={value!r} outside {low}..{high}")
    return value


def generic_exponent(bits: int) -> Fraction:
    """A tap angle, in half turns, fine enough that no weighted multiple of it is free.

    A leaf's phases are the angle times a power of two. Pick the angle too coarse and the
    high weights wrap onto Clifford angles, which cost nothing and would flatter the
    leaf; `1 / 2^(bits + 2)` of a half turn keeps every weight a genuine rotation. The
    angle a design actually turns is its own business and travels as `angle_rad`.
    """
    return Fraction(1, 1 << (bits + 2))


@attrs.frozen
class NodeBuild:
    """A leaf's bloq together with the widths the design fold composes.

    `live` is held on entry and on exit; `peak` is the maximum while it runs. A leaf
    that draws no distinction sets them equal.
    """

    bloq: Bloq
    peak: int
    live: int
    #: Which synthesis model prices this node's rotations (an overlay may change it).
    family: str = "ross_selinger"

    def __attrs_post_init__(self) -> None:
        if self.live > self.peak:
            raise LeafFormError(
                "leaf_live_exceeds_peak",
                f"{self.bloq} holds {self.live} resident above its peak {self.peak}",
            )


# =============================================================================
# Shared pieces: the controlled-phase cell and register plumbing
# =============================================================================


def phase_gate(exponent: Fraction) -> ZPowGate:
    """A `Z` phase of exactly this exponent (in half turns).

    Written as a float where that is faithful, and as the exact rational where the float
    would be too small to tell from no rotation at all. A tap too fine to write down is
    still a tap the circuit has to turn, and this keeps it counted as one.
    """
    if abs(exponent) < MIN_FLOAT_EXPONENT:
        return ZPowGate(exponent=sympy.Rational(exponent.numerator, exponent.denominator))
    return ZPowGate(exponent=float(exponent))


def _cp_cell(bb: BloqBuilder, c: SoquetT, t: SoquetT,
             exponent: Fraction) -> Tuple[SoquetT, SoquetT]:
    """Exact `CP` of this exponent as two CNOTs and three phases, global phase 1."""
    half = exponent / 2
    c = bb.add(phase_gate(half), q=c)
    t = bb.add(phase_gate(half), q=t)
    c, t = bb.add(CNOT(), ctrl=c, target=t)
    t = bb.add(phase_gate(-half), q=t)
    c, t = bb.add(CNOT(), ctrl=c, target=t)
    return c, t


def _cp_cell_counts(counts: Counter, exponent: Fraction) -> None:
    """The same five gates, tallied instead of wired."""
    half = exponent / 2
    counts[phase_gate(half)] += 2
    counts[phase_gate(-half)] += 1
    counts[CNOT()] += 2


def _bit_weight(idx: int, width: int, signed: bool) -> int:
    return -(1 << idx) if (signed and idx == width - 1) else 1 << idx


def _lsb_split(bb: BloqBuilder, reg: SoquetT, width: int) -> List[SoquetT]:
    """The register's wires, least significant first."""
    if width == 1:
        return [reg]
    return list(reversed(list(bb.split(reg))))


def _lsb_join(bb: BloqBuilder, bits: Sequence[SoquetT], width: int) -> SoquetT:
    if width == 1:
        return bits[0]
    return bb.join(np.array(list(reversed(list(bits))), dtype=object), dtype=QUInt(width))


def _alloc_bits(bb: BloqBuilder, width: int) -> List[SoquetT]:
    """`width` fresh zeroed wires, least significant first."""
    if width == 1:
        return [bb.allocate(1)]
    return list(reversed(list(bb.split(bb.allocate(width)))))


def _free_bits(bb: BloqBuilder, bits: Sequence[SoquetT]) -> None:
    if len(bits) == 1:
        bb.free(bits[0])
        return
    bb.free(bb.join(np.array(list(reversed(list(bits))), dtype=object), dtype=QAny(len(bits))))


# =============================================================================
# 1. One rotation per tap site
# =============================================================================


@attrs.frozen
class PhaseCellGridLeafBloq(Bloq):
    """`|x>|z> -> exp(i * angle * val(x) * val(z)) |x>|z>` as one `CP` per tap site.

    This is the leaf that turns a rotation at every site: `wx * wz` cells, each an exact
    `CP`. Controlled, each cell is a doubly controlled phase, which is one `And` pair
    around the same cell -- the controlled circuit's own cost, not the body's.
    """

    wx: int
    wz: int
    angle_rad: float = 0.0
    signed: bool = False
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wz", self.wz)
        if self.wx * self.wz > MAX_LEAF_CELLS:
            raise LeafFormError(
                "leaf_too_large", f"{self.wx}x{self.wz} exceeds {MAX_LEAF_CELLS} tap sites"
            )

    @property
    def _base_exponent(self) -> Fraction:
        """The leaf's own angle, in half turns, exactly."""
        if self.angle_rad:
            return Fraction(self.angle_rad / math.pi)
        return generic_exponent(self.wx + self.wz)

    @property
    def angle(self) -> float:
        """The same angle in radians, for the small-width reference unitary."""
        return float(self._base_exponent) * math.pi

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("x", _dtype(self.wx)), Register("z", _dtype(self.wz))]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    def _cell_angles(self):
        """`(x bit, z bit, exponent)` of every tap site, the exponent in half turns."""
        base = self._base_exponent
        for i in range(self.wx):
            wi = _bit_weight(i, self.wx, self.signed)
            for j in range(self.wz):
                yield i, j, base * wi * _bit_weight(j, self.wz, self.signed)

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.wx + self.wz + int(self.controlled) > MAX_WIRED_QUBITS:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        xs = _lsb_split(bb, soqs["x"], self.wx)
        zs = _lsb_split(bb, soqs["z"], self.wz)
        ctrl = soqs.get("ctrl")
        for i, j, exponent in self._cell_angles():
            if ctrl is None:
                xs[i], zs[j] = _cp_cell(bb, xs[i], zs[j], exponent)
            else:
                # A doubly controlled phase: conjoin, phase the conjunction, undo it.
                (ctrl, xs[i]), anc = bb.add(And(), ctrl=[ctrl, xs[i]])
                anc, zs[j] = _cp_cell(bb, anc, zs[j], exponent)
                ctrl, xs[i] = bb.add(And().adjoint(), ctrl=[ctrl, xs[i]], target=anc)
        out = {"x": _lsb_join(bb, xs, self.wx), "z": _lsb_join(bb, zs, self.wz)}
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for _, _, exponent in self._cell_angles():
            _cp_cell_counts(counts, exponent)
            if self.controlled:
                counts[And()] += 1
                counts[And().adjoint()] += 1
        return counts

    def reference_unitary(self) -> np.ndarray:
        """The diagonal this leaf applies, controlled or not, in register order."""
        diag = np.zeros(1 << (self.wx + self.wz), dtype=np.complex128)
        for xv in range(1 << self.wx):
            sx = xv - (1 << self.wx) if (self.signed and (xv >> (self.wx - 1)) & 1) else xv
            for zv in range(1 << self.wz):
                sz = zv - (1 << self.wz) if (self.signed and (zv >> (self.wz - 1)) & 1) else zv
                diag[(xv << self.wz) | zv] = np.exp(1j * self.angle * sx * sz)
        if not self.controlled:
            return np.diag(diag)
        return np.diag(np.concatenate([np.ones_like(diag), diag]))

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.wx + self.wz + (1 if self.controlled else 0)
        return live + (1 if self.controlled else 0), live

    def __str__(self) -> str:
        return f"PhaseCellGridLeaf({self.wx}x{self.wz},ctrl={self.controlled})"


# =============================================================================
# 2. Schoolbook product into an accumulator, one phase per accumulator bit
# =============================================================================


def _product_rows(wx: int, wz: int) -> Tuple[int, int]:
    """Rows and row width of the schoolbook product.

    One row per bit of the *narrower* operand, each row as wide as the wider one. Row
    zero costs no addition, so the fewer rows the better, and the arrangement spends
    `wx * wz + (rows - 1) * width = 2 * wx * wz - max(wx, wz)` conjunctions per pass.
    """
    return min(wx, wz), max(wx, wz)


@attrs.frozen
class ProductAccumulatorLeafBloq(Bloq):
    """`exp(i * angle * val(x) * val(z))` by building the product, phasing it, undoing it.

    The circuit writes `val(x) * val(z)` into a `wx + wz` bit accumulator with a
    schoolbook array multiplier -- one row per bit of the narrower operand, each row as
    wide as the wider one, added at its own offset -- phases every accumulator bit by its
    weight, and then runs the multiplier backwards so the accumulator comes back to zero.

    Both passes are in the call graph. The compute-side `And`s are
    `wx * wz + (rows - 1) * width = 2 * wx * wz - max(wx, wz)` per pass, and the leaf
    turns `wx + wz` phases (three times that when controlled, since each phase becomes a
    controlled-phase cell).
    """

    wx: int
    wz: int
    angle_rad: float = 0.0
    signed: bool = False
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wz", self.wz)

    @property
    def _base_exponent(self) -> Fraction:
        """The leaf's own angle, in half turns, exactly."""
        if self.angle_rad:
            return Fraction(self.angle_rad / math.pi)
        return generic_exponent(self.wx + self.wz)

    @property
    def angle(self) -> float:
        """The same angle in radians, for the small-width reference unitary."""
        return float(self._base_exponent) * math.pi

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("x", _dtype(self.wx)), Register("z", _dtype(self.wz))]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    @property
    def accumulator_bits(self) -> int:
        return self.wx + self.wz

    @property
    def rows(self) -> int:
        return _product_rows(self.wx, self.wz)[0]

    @property
    def row_width(self) -> int:
        return _product_rows(self.wx, self.wz)[1]

    @property
    def and_pairs_per_pass(self) -> int:
        """Compute-side `And`s of one pass: partial products plus the row additions."""
        rows, width = _product_rows(self.wx, self.wz)
        return self.wx * self.wz + (rows - 1) * width

    def _phase_exponent(self, k: int) -> Fraction:
        """The phase on accumulator bit `k`, in half turns, exactly.

        Signed, the accumulator holds the two's-complement product, whose top bit weighs
        `-2^(W-1)`.
        """
        return self._base_exponent * _bit_weight(k, self.accumulator_bits, self.signed)

    def _sign_corrections(self, bb: BloqBuilder, xs: List[SoquetT], zs: List[SoquetT],
                          acc: List[SoquetT], *, forward: bool) -> None:
        """Turn the unsigned product in `acc` into the two's-complement one, or back.

        `val(x) * val(z) = xu * zu - 2^wx * x_top * zu - 2^wz * z_top * xu (mod 2^W)`: the
        other terms vanish mod `2^W`. Each correction is a subtraction of one operand from
        the accumulator's top window, gated by the other operand's sign bit, which is a
        controlled adder run backwards (forward) or as it stands (the undo). The window
        `acc[wx:]` is exactly `wz` wide and `acc[wz:]` exactly `wx` wide.
        """
        if not self.signed:
            return
        steps = [(xs, zs, self.wx), (zs, xs, self.wz)]  # (sign operand, addend operand, offset)
        for sign_ops, addend_ops, offset in (steps if forward else reversed(steps)):
            width = len(addend_ops)
            sign = sign_ops[-1]
            if width == 1:
                [sign, addend_ops[0]], acc[offset] = bb.add(
                    Toffoli(), ctrl=[sign, addend_ops[0]], target=acc[offset])
            else:
                adder: Bloq = CAdd(QUInt(width))
                a_reg = _lsb_join(bb, addend_ops, width)
                window = _lsb_join(bb, acc[offset : offset + width], width)
                sign, a_reg, window = bb.add(adder.adjoint() if forward else adder,
                                             ctrl=sign, a=a_reg, b=window)
                addend_ops[:] = _lsb_split(bb, a_reg, width)
                acc[offset : offset + width] = _lsb_split(bb, window, width)
            sign_ops[-1] = sign

    def _correction_counts(self, counts: Counter, *, forward: bool) -> None:
        if not self.signed:
            return
        for width in (self.wz, self.wx):
            if width == 1:
                counts[Toffoli()] += 1
            else:
                adder: Bloq = CAdd(QUInt(width))
                counts[adder.adjoint() if forward else adder] += 1

    def _multiplier(self, bb: BloqBuilder, rows_ops: List[SoquetT], cols: List[SoquetT],
                    acc: List[SoquetT], *, forward: bool) -> None:
        """Wire the array multiplier into `acc`, or (forward=False) back out of it.

        Row zero is written straight into the low accumulator bits; every later row is
        added at its own offset through a window one bit wider than the row, which is
        where its carry goes.
        """
        width = len(cols)
        order = range(len(rows_ops)) if forward else reversed(range(len(rows_ops)))
        for i in order:
            partial: List[SoquetT] = []
            for j in range(width):
                (rows_ops[i], cols[j]), t = bb.add(And(), ctrl=[rows_ops[i], cols[j]])
                partial.append(t)
            if i == 0:
                for j in range(width):
                    partial[j], acc[j] = bb.add(CNOT(), ctrl=partial[j], target=acc[j])
            else:
                adder: Bloq = Add(QUInt(width + 1))
                carry_room = bb.allocate(1)
                row = _lsb_join(bb, partial + [carry_room], width + 1)
                window = _lsb_join(bb, acc[i : i + width + 1], width + 1)
                row, window = bb.add(adder if forward else adder.adjoint(), a=row, b=window)
                wires = _lsb_split(bb, row, width + 1)
                partial, carry_room = wires[:width], wires[width]
                acc[i : i + width + 1] = _lsb_split(bb, window, width + 1)
                bb.free(carry_room)
            for j in reversed(range(width)):
                rows_ops[i], cols[j] = bb.add(
                    And().adjoint(), ctrl=[rows_ops[i], cols[j]], target=partial[j]
                )

    def _multiplier_counts(self, counts: Counter, *, forward: bool) -> None:
        rows, width = _product_rows(self.wx, self.wz)
        counts[And()] += rows * width
        counts[And().adjoint()] += rows * width
        counts[CNOT()] += width
        if rows > 1:
            adder: Bloq = Add(QUInt(width + 1))
            counts[adder if forward else adder.adjoint()] += rows - 1

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.wx + self.wz > 6:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        xs = _lsb_split(bb, soqs["x"], self.wx)
        zs = _lsb_split(bb, soqs["z"], self.wz)
        ctrl = soqs.get("ctrl")
        rows_ops, cols = (zs, xs) if self.wx >= self.wz else (xs, zs)
        acc = _alloc_bits(bb, self.accumulator_bits)

        self._multiplier(bb, rows_ops, cols, acc, forward=True)
        self._sign_corrections(bb, xs, zs, acc, forward=True)
        for k in range(self.accumulator_bits):
            exponent = self._phase_exponent(k)
            if ctrl is None:
                acc[k] = bb.add(phase_gate(exponent), q=acc[k])
            else:
                ctrl, acc[k] = _cp_cell(bb, ctrl, acc[k], exponent)
        self._sign_corrections(bb, xs, zs, acc, forward=False)
        self._multiplier(bb, rows_ops, cols, acc, forward=False)

        _free_bits(bb, acc)
        out = {"x": _lsb_join(bb, xs, self.wx), "z": _lsb_join(bb, zs, self.wz)}
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        self._multiplier_counts(counts, forward=True)
        self._correction_counts(counts, forward=True)
        for k in range(self.accumulator_bits):
            exponent = self._phase_exponent(k)
            if self.controlled:
                _cp_cell_counts(counts, exponent)
            else:
                counts[phase_gate(exponent)] += 1
        # The multiplier is run backwards, and the backward pass costs what it costs.
        self._correction_counts(counts, forward=False)
        self._multiplier_counts(counts, forward=False)
        return counts

    def reference_unitary(self) -> np.ndarray:
        """`exp(i * angle * x * z)` on the computational basis, in register order.

        The accumulator holds the product modulo `2^(wx + wz)`, which is exact for
        unsigned operands; signed, the product is the two's-complement one and the top
        accumulator bit weighs negatively. The phases are the accumulator's bit weights.
        """
        mod = 1 << self.accumulator_bits
        diag = np.zeros(1 << (self.wx + self.wz), dtype=np.complex128)
        for xv in range(1 << self.wx):
            for zv in range(1 << self.wz):
                sx, sz = xv, zv
                if self.signed:
                    sx = xv - (1 << self.wx) if (xv >> (self.wx - 1)) & 1 else xv
                    sz = zv - (1 << self.wz) if (zv >> (self.wz - 1)) & 1 else zv
                    value = sx * sz  # fits the W-bit two's complement range exactly
                else:
                    value = (sx * sz) % mod
                diag[(xv << self.wz) | zv] = np.exp(1j * self.angle * value)
        if not self.controlled:
            return np.diag(diag)
        return np.diag(np.concatenate([np.ones_like(diag), diag]))

    @property
    def widths(self) -> Tuple[int, int]:
        """`(peak, live)`: operands stay resident, accumulator and carries are scratch."""
        live = self.wx + self.wz + (1 if self.controlled else 0)
        scratch = self.accumulator_bits + (self.row_width + 1) + self.row_width
        return live + scratch, live

    def __str__(self) -> str:
        kind = "signed" if self.signed else "uniform"
        return f"ProductAccumulatorLeaf({self.wx}x{self.wz},{kind},ctrl={self.controlled})"


@attrs.frozen
class CatalyticProductLeafBloq(Bloq):
    """The product accumulator, added once into a resident gradient instead of phased.

    A phase gradient of `catalyst_bits` turns a phase into an addition: the accumulator is
    added into it, and no rotation is turned anywhere in the leaf.
    """

    wx: int
    wz: int
    catalyst_bits: int = 16
    signed: bool = False
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wz", self.wz)
        check_width("catalyst_bits", self.catalyst_bits, low=2, high=512)

    @cached_property
    def _product(self) -> ProductAccumulatorLeafBloq:
        return ProductAccumulatorLeafBloq(self.wx, self.wz, signed=self.signed,
                                          controlled=self.controlled)

    @cached_property
    def signature(self) -> Signature:
        regs = [
            Register("x", _dtype(self.wx)),
            Register("z", _dtype(self.wz)),
            Register("gradient", _dtype(self.catalyst_bits)),
        ]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    @property
    def _extra_bits(self) -> int:
        return max(0, self.catalyst_bits - self._product.accumulator_bits)

    @property
    def _kick(self) -> Bloq:
        w = self.catalyst_bits
        return CAdd(QUInt(w)) if self.controlled else Add(QUInt(w))

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.wx + self.wz + self.catalyst_bits > MAX_WIRED_QUBITS:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        xs = _lsb_split(bb, soqs["x"], self.wx)
        zs = _lsb_split(bb, soqs["z"], self.wz)
        grad = _lsb_split(bb, soqs["gradient"], self.catalyst_bits)
        ctrl = soqs.get("ctrl")
        rows_ops, cols = (zs, xs) if self.wx >= self.wz else (xs, zs)
        acc = _alloc_bits(bb, self._product.accumulator_bits)

        self._product._multiplier(bb, rows_ops, cols, acc, forward=True)
        self._product._sign_corrections(bb, xs, zs, acc, forward=True)
        w = self.catalyst_bits
        extra = self._extra_bits
        if extra:
            pad = _alloc_bits(bb, extra)
            if self.signed:
                for k in range(extra):
                    acc[-1], pad[k] = bb.add(CNOT(), ctrl=acc[-1], target=pad[k])
            a_bits = acc + pad
        else:
            pad = []
            a_bits = acc[:w]
        a_reg = _lsb_join(bb, a_bits, w)
        g_reg = _lsb_join(bb, grad[:w], w)
        if ctrl is None:
            a_reg, g_reg = bb.add(self._kick, a=a_reg, b=g_reg)
        else:
            ctrl, a_reg, g_reg = bb.add(self._kick, ctrl=ctrl, a=a_reg, b=g_reg)
        a_bits = _lsb_split(bb, a_reg, w)
        grad[:w] = _lsb_split(bb, g_reg, w)
        if extra:
            acc[:] = a_bits[: len(acc)]
            pad = a_bits[len(acc) :]
            if self.signed:
                for k in reversed(range(extra)):
                    acc[-1], pad[k] = bb.add(CNOT(), ctrl=acc[-1], target=pad[k])
            _free_bits(bb, pad)
        else:
            acc[:w] = a_bits
        self._product._sign_corrections(bb, xs, zs, acc, forward=False)
        self._product._multiplier(bb, rows_ops, cols, acc, forward=False)

        _free_bits(bb, acc)
        out = {
            "x": _lsb_join(bb, xs, self.wx),
            "z": _lsb_join(bb, zs, self.wz),
            "gradient": _lsb_join(bb, grad, self.catalyst_bits),
        }
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        self._product._multiplier_counts(counts, forward=True)
        self._product._correction_counts(counts, forward=True)
        if self.signed and self._extra_bits:
            counts[CNOT()] += 2 * self._extra_bits
        counts[self._kick] += 1
        self._product._correction_counts(counts, forward=False)
        self._product._multiplier_counts(counts, forward=False)
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        peak, live = self._product.widths
        return peak + self._extra_bits + self.catalyst_bits, live + self.catalyst_bits

    def __str__(self) -> str:
        return f"CatalyticProductLeaf({self.wx}x{self.wz},b={self.catalyst_bits})"


# =============================================================================
# 3. Adder, QFT, comparator, sliced split, lookup and negation leaves
# =============================================================================


@attrs.frozen
class RippleAdderLeafBloq(Bloq):
    """`|a>|b> -> |a>|(a + b) mod 2^w>`, controlled by its own controlled adder."""

    width: int
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width)

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("a", QUInt(self.width)), Register("b", QUInt(self.width))]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    @property
    def _adder(self) -> Bloq:
        return CAdd(QUInt(self.width)) if self.controlled else Add(QUInt(self.width))

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.controlled:
            ctrl, a, b = bb.add(self._adder, ctrl=soqs["ctrl"], a=soqs["a"], b=soqs["b"])
            return {"ctrl": ctrl, "a": a, "b": b}
        a, b = bb.add(self._adder, a=soqs["a"], b=soqs["b"])
        return {"a": a, "b": b}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {self._adder: 1}

    def reference_unitary(self) -> np.ndarray:
        mod = 1 << self.width
        block = mod * mod
        dim = block * (2 if self.controlled else 1)
        u = np.zeros((dim, dim), dtype=np.complex128)
        for av in range(mod):
            for bv in range(mod):
                col = (av << self.width) | bv
                row = (av << self.width) | ((av + bv) % mod)
                if self.controlled:
                    u[col, col] = 1.0
                    u[block + row, block + col] = 1.0
                else:
                    u[row, col] = 1.0
        return u

    @property
    def widths(self) -> Tuple[int, int]:
        live = 2 * self.width + (1 if self.controlled else 0)
        return live + max(0, self.width - 1), live

    def __str__(self) -> str:
        return f"RippleAdderLeaf(w={self.width},ctrl={self.controlled})"


@attrs.frozen
class ExactQftLeafBloq(Bloq):
    """The textbook QFT: a Hadamard per wire, the `CP` ladder, then the bit reversal.

    Controlled, every Hadamard becomes a controlled Hadamard and every `CP` cell gains an
    `And` pair that conjoins the control -- the controlled transform's own circuit.
    """

    width: int
    inverse: bool = False
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width, high=1 << 16)

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("q", _dtype(self.width))]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    def _ladder(self):
        """`(control, target, exponent)` of every `CP`, the exponent in half turns."""
        sign = -1 if self.inverse else 1
        for i in range(self.width):
            for j in range(i + 1, self.width):
                yield j, i, sign * Fraction(1, 1 << (j - i))

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.width + int(self.controlled) > 6:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        qs = list(bb.split(soqs["q"])) if self.width > 1 else [soqs["q"]]
        ctrl = soqs.get("ctrl")
        ladder = list(self._ladder())
        pos = 0
        for i in range(self.width):
            if ctrl is None:
                qs[i] = bb.add(Hadamard(), q=qs[i])
            else:
                ctrl, qs[i] = bb.add(CHadamard(), ctrl=ctrl, target=qs[i])
            while pos < len(ladder) and ladder[pos][1] == i:
                c, t, exponent = ladder[pos]
                pos += 1
                if ctrl is None:
                    qs[c], qs[t] = _cp_cell(bb, qs[c], qs[t], exponent)
                else:
                    (ctrl, qs[c]), anc = bb.add(And(), ctrl=[ctrl, qs[c]])
                    anc, qs[t] = _cp_cell(bb, anc, qs[t], exponent)
                    ctrl, qs[c] = bb.add(And().adjoint(), ctrl=[ctrl, qs[c]], target=anc)
        if ctrl is None:
            # Uncontrolled, the bit reversal is a relabelling and costs nothing.
            qs = list(reversed(qs))
        else:
            # Controlled, it has to be swaps: the identity branch must stay the identity.
            for i in range(self.width // 2):
                ctrl, qs[i], qs[self.width - 1 - i] = bb.add(
                    TwoBitCSwap(), ctrl=ctrl, x=qs[i], y=qs[self.width - 1 - i]
                )
        out = {"q": qs[0] if self.width == 1
               else bb.join(np.array(qs, dtype=object), dtype=QUInt(self.width))}
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        counts[CHadamard() if self.controlled else Hadamard()] += self.width
        for _, _, exponent in self._ladder():
            _cp_cell_counts(counts, exponent)
            if self.controlled:
                counts[And()] += 1
                counts[And().adjoint()] += 1
        if self.controlled and self.width > 1:
            counts[TwoBitCSwap()] += self.width // 2
        return counts

    def reference_unitary(self) -> np.ndarray:
        n = 1 << self.width
        sign = -1.0 if self.inverse else 1.0
        idx = np.arange(n)
        f = np.exp(sign * 2j * math.pi * np.outer(idx, idx) / n) / math.sqrt(n)
        if not self.controlled:
            return f
        out = np.eye(2 * n, dtype=np.complex128)
        out[n:, n:] = f
        return out

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.width + (1 if self.controlled else 0)
        return live + (1 if self.controlled else 0), live

    def __str__(self) -> str:
        return f"ExactQftLeaf(w={self.width},inv={self.inverse},ctrl={self.controlled})"


@attrs.frozen
class HrsSignedLeafBloq(Bloq):
    """Signed (two's-complement) comparator: `flag ^= [val(x) < val(y)]`.

    Both operands are `width`-bit two's-complement numbers. Flipping each top bit maps a
    signed value to its offset-binary form, where signed order is unsigned order, so the
    leaf flips the two top bits, runs Qualtran's own comparator (`[y <= x]` written into
    the flag, `2w - 1` conjunctions with measured undo), flips the flag to turn
    `y <= x` into `x < y`, and puts the top bits back. Controlled, the comparison is
    written to a scratch wire, folded into the flag through a Toffoli with the control,
    and the comparison run again to clear the scratch.
    """

    width: int
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width, low=2)

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("x", QUInt(self.width)), Register("y", QUInt(self.width)),
                Register("flag", QBit())]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    @property
    def _compare(self) -> Bloq:
        return LessThanEqual(self.width, self.width)

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if 2 * self.width + 2 + int(self.controlled) > MAX_WIRED_QUBITS:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        xs = _lsb_split(bb, soqs["x"], self.width)
        ys = _lsb_split(bb, soqs["y"], self.width)
        flag = soqs["flag"]
        ctrl = soqs.get("ctrl")
        xs[-1] = bb.add(XGate(), q=xs[-1])
        ys[-1] = bb.add(XGate(), q=ys[-1])
        x = _lsb_join(bb, xs, self.width)
        y = _lsb_join(bb, ys, self.width)
        if ctrl is None:
            y, x, flag = bb.add(self._compare, x=y, y=x, target=flag)
            flag = bb.add(XGate(), q=flag)
        else:
            scratch = bb.allocate(1)
            y, x, scratch = bb.add(self._compare, x=y, y=x, target=scratch)
            scratch = bb.add(XGate(), q=scratch)
            [ctrl, scratch], flag = bb.add(Toffoli(), ctrl=[ctrl, scratch], target=flag)
            scratch = bb.add(XGate(), q=scratch)
            y, x, scratch = bb.add(self._compare, x=y, y=x, target=scratch)
            bb.free(scratch)
        xs = _lsb_split(bb, x, self.width)
        ys = _lsb_split(bb, y, self.width)
        xs[-1] = bb.add(XGate(), q=xs[-1])
        ys[-1] = bb.add(XGate(), q=ys[-1])
        out = {"x": _lsb_join(bb, xs, self.width), "y": _lsb_join(bb, ys, self.width),
               "flag": flag}
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        counts[XGate()] += 4
        if self.controlled:
            counts[self._compare] += 2
            counts[XGate()] += 2
            counts[Toffoli()] += 1
        else:
            counts[self._compare] += 1
            counts[XGate()] += 1
        return counts

    def reference_unitary(self) -> np.ndarray:
        """`|x>|y>|f> -> |x>|y>|f xor [x < y]>` with `x`, `y` signed, control in front."""
        mod = 1 << self.width
        block = mod * mod * 2
        dim = block * (2 if self.controlled else 1)
        u = np.zeros((dim, dim), dtype=np.complex128)

        def signed(v: int) -> int:
            return v - mod if v >> (self.width - 1) else v

        for xv in range(mod):
            for yv in range(mod):
                for f in range(2):
                    col = (xv << (self.width + 1)) | (yv << 1) | f
                    row = (xv << (self.width + 1)) | (yv << 1) | (f ^ int(signed(xv) < signed(yv)))
                    if self.controlled:
                        u[col, col] = 1.0
                        u[block + row, block + col] = 1.0
                    else:
                        u[row, col] = 1.0
        return u

    @property
    def widths(self) -> Tuple[int, int]:
        live = 2 * self.width + 1 + (1 if self.controlled else 0)
        return live + (self.width - 1) + (1 if self.controlled else 0), live

    def __str__(self) -> str:
        return f"HrsSignedLeaf(w={self.width},ctrl={self.controlled})"


@attrs.frozen
class SlicedAdderSplitBloq(Bloq):
    """One addition replaced by its shifted slices.

    A shift of `s` adds the low `width - s` bits of `a` into `b` from position `s` up, so
    the slice costs what an adder of that width costs and an empty slice costs nothing.
    Controlled, every slice is its own controlled adder (a Toffoli for a one-bit slice),
    so the identity branch leaves `b` untouched.
    """

    width: int
    shifts: Tuple[int, ...]
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width)
        if not self.shifts:
            raise LeafFormError("sliced_shifts", "a sliced adder needs at least one shift")
        for s in self.shifts:
            if type(s) is bool or type(s) is not int or s < 0:
                raise LeafFormError("sliced_shifts", f"shift {s!r} is not a non-negative integer")

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("a", QUInt(self.width)), Register("b", QUInt(self.width))]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    def _slice_widths(self) -> List[int]:
        return [max(0, self.width - s) for s in self.shifts]

    def _slice_adder(self, w: int) -> Bloq:
        return CAdd(QUInt(w)) if self.controlled else Add(QUInt(w))

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if 2 * self.width + int(self.controlled) > MAX_WIRED_QUBITS:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        abits = _lsb_split(bb, soqs["a"], self.width)
        bbits = _lsb_split(bb, soqs["b"], self.width)
        ctrl = soqs.get("ctrl")
        for s, w in zip(self.shifts, self._slice_widths()):
            if w <= 0:
                continue
            if w == 1:
                if ctrl is None:
                    abits[0], bbits[s] = bb.add(CNOT(), ctrl=abits[0], target=bbits[s])
                else:
                    [ctrl, abits[0]], bbits[s] = bb.add(
                        Toffoli(), ctrl=[ctrl, abits[0]], target=bbits[s])
                continue
            a_reg = _lsb_join(bb, abits[:w], w)
            b_reg = _lsb_join(bb, bbits[s : s + w], w)
            if ctrl is None:
                a_reg, b_reg = bb.add(self._slice_adder(w), a=a_reg, b=b_reg)
            else:
                ctrl, a_reg, b_reg = bb.add(self._slice_adder(w), ctrl=ctrl, a=a_reg, b=b_reg)
            abits[:w] = _lsb_split(bb, a_reg, w)
            bbits[s : s + w] = _lsb_split(bb, b_reg, w)
        out = {"a": _lsb_join(bb, abits, self.width), "b": _lsb_join(bb, bbits, self.width)}
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for w in self._slice_widths():
            if w >= 2:
                counts[self._slice_adder(w)] += 1
            elif w == 1:
                counts[Toffoli() if self.controlled else CNOT()] += 1
        return counts

    def reference_unitary(self) -> np.ndarray:
        mod = 1 << self.width
        block = mod * mod
        dim = block * (2 if self.controlled else 1)
        u = np.zeros((dim, dim), dtype=np.complex128)
        for av in range(mod):
            for bv in range(mod):
                out = bv
                for s, w in zip(self.shifts, self._slice_widths()):
                    if w <= 0:
                        continue
                    low = av & ((1 << w) - 1)
                    high = (out >> s) + low
                    out = (out & ((1 << s) - 1)) | ((high % (1 << w)) << s)
                col = (av << self.width) | bv
                row = (av << self.width) | out
                if self.controlled:
                    u[col, col] = 1.0
                    u[block + row, block + col] = 1.0
                else:
                    u[row, col] = 1.0
        return u

    @property
    def widths(self) -> Tuple[int, int]:
        live = 2 * self.width + (1 if self.controlled else 0)
        carries = max([w - 1 for w in self._slice_widths()] + [0])
        return live + carries, live

    def __str__(self) -> str:
        return f"SlicedAdderSplit(w={self.width},slices={len(self.shifts)},ctrl={self.controlled})"


def unary_iteration(bb: BloqBuilder, bits: List[SoquetT], k: int, sel: Optional[SoquetT],
                    leaf: Callable[[BloqBuilder, SoquetT, int], SoquetT], *,
                    measured: bool, prefix: int = 0) -> Optional[SoquetT]:
    """Walk the address space depth first, one conjunction per pair of nodes.

    At the first level the address bit is its own selector, so no conjunction is needed.
    Below it a node is its parent conjoined with the next address bit, and its sibling is
    that same wire flipped by the parent: one conjunction per pair, `len(bits) - 1` wires
    alive at once. The pairs that need one are those at the second level and below, which
    is `2^a - 2` of them.
    """
    if k == len(bits):
        if sel is not None:
            return leaf(bb, sel, prefix)
        return sel
    high = len(bits) - 1 - k
    if sel is None:
        bits[k] = bb.add(XGate(), q=bits[k])
        bits[k] = unary_iteration(bb, bits, k + 1, bits[k], leaf, measured=measured,
                                  prefix=prefix)
        bits[k] = bb.add(XGate(), q=bits[k])
        bits[k] = unary_iteration(bb, bits, k + 1, bits[k], leaf, measured=measured,
                                  prefix=prefix | (1 << high))
        return None
    parent, b = sel, bits[k]
    if measured:
        (parent, b), node = bb.add(And(), ctrl=[parent, b])
    else:
        [parent, b], node = bb.add(Toffoli(), ctrl=[parent, b], target=bb.allocate(1))
    node = unary_iteration(bb, bits, k + 1, node, leaf, measured=measured,
                           prefix=prefix | (1 << high))
    parent, node = bb.add(CNOT(), ctrl=parent, target=node)
    node = unary_iteration(bb, bits, k + 1, node, leaf, measured=measured, prefix=prefix)
    parent, node = bb.add(CNOT(), ctrl=parent, target=node)
    if measured:
        parent, b = bb.add(And().adjoint(), ctrl=[parent, b], target=node)
    else:
        [parent, b], node = bb.add(Toffoli(), ctrl=[parent, b], target=node)
        bb.free(node)
    bits[k] = b
    return parent


@attrs.frozen
class UnaryLookupLeafBloq(Bloq):
    """Unary iteration over `2^a` addresses, coherent or measured.

    The address space is walked depth first. The first address bit selects its own half,
    so the pairs that need a conjunction are those at the second level and below:
    `2^a - 2` of them, on `a - 1` wires. Measured, each is one `And` undone by
    measurement. Coherent, each is a Toffoli undone by a second Toffoli, which is
    `2^(a+1) - 4` Toffolis in all.
    """

    address_bits: int
    data_bits: int = 1
    measured: bool = True
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("address_bits", self.address_bits, low=1, high=24)
        check_width("data_bits", self.data_bits)
        if self.measured and self.controlled:
            raise LeafFormError(
                "design_tree_ctrl_incoherent",
                "a lookup whose undo is a measurement cannot be built under a coherent control",
            )

    @cached_property
    def signature(self) -> Signature:
        regs = [
            Register("addr", _dtype(self.address_bits)),
            Register("out", _dtype(self.data_bits)),
        ]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    @property
    def tree_nodes(self) -> int:
        """Pairs of nodes that need a conjunction.

        Every level but the first, which is `2^a - 2`; under a control the first level
        hangs off the control too, which is one pair more.
        """
        if self.controlled:
            return (1 << self.address_bits) - 1
        return max(0, (1 << self.address_bits) - 2)

    @property
    def ancillas(self) -> int:
        return max(0, self.address_bits - 1)

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.address_bits + self.data_bits + int(self.controlled) > MAX_WIRED_QUBITS:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        addr = _lsb_split(bb, soqs["addr"], self.address_bits)
        addr.reverse()  # walk the address most significant bit first
        out = _lsb_split(bb, soqs["out"], self.data_bits)
        state: Dict[str, Any] = {"out": out}

        def leaf(builder: BloqBuilder, sel: SoquetT, address: int) -> SoquetT:
            bits = state["out"]
            for j in range(len(bits)):
                sel, bits[j] = builder.add(CNOT(), ctrl=sel, target=bits[j])
            state["out"] = bits
            return sel

        if self.controlled:
            # The control is the selector the first address bit hangs off, so the walk
            # still reaches every address and the whole lookup rests on the control.
            ctrl = unary_iteration(bb, addr, 0, soqs["ctrl"], leaf, measured=self.measured)
        else:
            unary_iteration(bb, addr, 0, None, leaf, measured=self.measured)

        addr.reverse()
        res = {"addr": _lsb_join(bb, addr, self.address_bits),
               "out": _lsb_join(bb, state["out"], self.data_bits)}
        if self.controlled:
            res["ctrl"] = ctrl
        return res

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        nodes = self.tree_nodes
        if nodes:
            if self.measured:
                counts[And()] += nodes
                counts[And().adjoint()] += nodes
            else:
                counts[Toffoli()] += 2 * nodes
            counts[CNOT()] += 2 * nodes
        if not self.controlled:
            counts[XGate()] += 2
        counts[CNOT()] += (1 << self.address_bits) * self.data_bits
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.address_bits + self.data_bits + (1 if self.controlled else 0)
        return live + self.ancillas + (1 if self.controlled else 0), live

    def __str__(self) -> str:
        return f"UnaryLookupLeaf(a={self.address_bits},measured={self.measured})"


@attrs.frozen
class NegationLeafBloq(Bloq):
    """Two's-complement negation, `x -> -x mod 2^w`, through Qualtran's own `Negate`."""

    width: int
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width, low=2)

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("x", QUInt(self.width))]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    @property
    def _negate(self) -> Bloq:
        return Negate(QUInt(self.width))

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if not self.controlled:
            return {"x": bb.add(self._negate, x=soqs["x"])}
        # `-x = ~x + 1`, each half gated by the control: flip every bit under the control,
        # then add the control itself (loaded into a fresh low bit) -- 0 is the identity.
        ctrl = soqs["ctrl"]
        bits = _lsb_split(bb, soqs["x"], self.width)
        for k in range(self.width):
            ctrl, bits[k] = bb.add(CNOT(), ctrl=ctrl, target=bits[k])
        one = _alloc_bits(bb, self.width)
        ctrl, one[0] = bb.add(CNOT(), ctrl=ctrl, target=one[0])
        one_reg = _lsb_join(bb, one, self.width)
        one_reg, x = bb.add(Add(QUInt(self.width)), a=one_reg, b=_lsb_join(bb, bits, self.width))
        one = _lsb_split(bb, one_reg, self.width)
        ctrl, one[0] = bb.add(CNOT(), ctrl=ctrl, target=one[0])
        _free_bits(bb, one)
        return {"ctrl": ctrl, "x": x}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        if not self.controlled:
            return {self._negate: 1}
        return {CNOT(): self.width + 2, Add(QUInt(self.width)): 1}

    def reference_unitary(self) -> np.ndarray:
        mod = 1 << self.width
        dim = mod * (2 if self.controlled else 1)
        u = np.zeros((dim, dim), dtype=np.complex128)
        for xv in range(mod):
            if self.controlled:
                u[xv, xv] = 1.0
                u[mod + ((-xv) % mod), mod + xv] = 1.0
            else:
                u[(-xv) % mod, xv] = 1.0
        return u

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.width + (1 if self.controlled else 0)
        # Controlled, the control's own addend register is alive beside the adder's carries.
        return live + max(0, self.width - 1) + (self.width if self.controlled else 0), live

    def __str__(self) -> str:
        return f"NegationLeaf(w={self.width},ctrl={self.controlled})"


@attrs.frozen
class BandOwnBloq(Bloq):
    """What a band node owns: its own additions and the negations of the round.

    The operands a band combines belong to its children; what the node itself runs is the
    pair of additions that join them and the negations the round needs, so the circuit
    here works on an addend of its own.
    """

    width: int
    scratch: int
    negations: int = 6
    adders: int = 2
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width, low=2)
        check_width("scratch", self.scratch, low=2)
        if type(self.negations) is not int or self.negations < 0:
            raise LeafFormError("band_negations", f"negations={self.negations!r} is not a count")
        if type(self.adders) is not int or self.adders < 0:
            raise LeafFormError("band_adders", f"adders={self.adders!r} is not a count")
        if self.scratch > self.width:
            raise LeafFormError(
                "band_scratch", f"scratch {self.scratch} is wider than the band {self.width}"
            )

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("band", QUInt(self.width))]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    @property
    def _adder(self) -> RippleAdderLeafBloq:
        return RippleAdderLeafBloq(self.width, self.controlled)

    @property
    def _negation(self) -> NegationLeafBloq:
        return NegationLeafBloq(self.scratch, self.controlled)

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.width * 2 > MAX_WIRED_QUBITS:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        band = soqs["band"]
        ctrl = soqs.get("ctrl")
        addend = bb.allocate(self.width, dtype=QUInt(self.width))
        for _ in range(self.adders):
            if ctrl is None:
                addend, band = bb.add(self._adder, a=addend, b=band)
            else:
                ctrl, addend, band = bb.add(self._adder, ctrl=ctrl, a=addend, b=band)
        if self.negations:
            bits = _lsb_split(bb, addend, self.width)
            target = _lsb_join(bb, bits[: self.scratch], self.scratch)
            for _ in range(self.negations):
                if ctrl is None:
                    target = bb.add(self._negation, x=target)
                else:
                    ctrl, target = bb.add(self._negation, ctrl=ctrl, x=target)
            bits[: self.scratch] = _lsb_split(bb, target, self.scratch)
            addend = _lsb_join(bb, bits, self.width)
        bb.free(addend, dirty=True)
        out = {"band": band}
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        if self.adders:
            counts[self._adder] += self.adders
        if self.negations:
            counts[self._negation] += self.negations
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.width + (1 if self.controlled else 0)
        adder_peak, adder_live = self._adder.widths
        negate_peak, negate_live = self._negation.widths
        scratch = max(adder_peak - adder_live, negate_peak - negate_live)
        return live + self.width + scratch, live

    def __str__(self) -> str:
        return f"BandOwn(n={self.width},scratch={self.scratch})"


# =============================================================================
# 4. The leaf-form registry
# =============================================================================


@attrs.frozen
class _SeriesLeafBloq(Bloq):
    """Two stages of one leaf, run one after the other."""

    stages: Tuple[Bloq, ...]
    label: str = "series"

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("stage", QBit())])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for stage in self.stages:
            counts[stage] += 1
        return counts

    def __str__(self) -> str:
        return f"Series({self.label},{len(self.stages)})"


def _series(stages: Sequence[Any], label: str) -> NodeBuild:
    bloq = _SeriesLeafBloq(tuple(stages), label=label)
    peaks = [s.widths[0] for s in stages]
    lives = [s.widths[1] for s in stages]
    return NodeBuild(bloq, max(peaks), max(lives))


def _uniform_leaf(shape: Sequence[int], *, controlled: bool, angle_rad: float,
                  signed: bool = False, **_: Any) -> NodeBuild:
    if len(shape) == 3:
        wx, wy, wz = shape
        inner = ProductAccumulatorLeafBloq(wx, wy, angle_rad=angle_rad, signed=signed,
                                           controlled=controlled)
        outer = ProductAccumulatorLeafBloq(wx + wy, wz, angle_rad=angle_rad, signed=signed,
                                           controlled=controlled)
        return _series((inner, outer), "triple_product")
    wx, wz = shape
    bloq = ProductAccumulatorLeafBloq(wx, wz, angle_rad=angle_rad, signed=signed,
                                      controlled=controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def _signed_product_leaf(shape: Sequence[int], *, controlled: bool, angle_rad: float,
                         **_: Any) -> NodeBuild:
    return _uniform_leaf(shape, controlled=controlled, angle_rad=angle_rad, signed=True)


def _rotations_leaf(shape: Sequence[int], *, controlled: bool, angle_rad: float,
                    signed: bool = False, **_: Any) -> NodeBuild:
    if len(shape) == 3:
        wx, wy, wz = shape
        inner = PhaseCellGridLeafBloq(wx, wy, angle_rad=angle_rad, signed=signed,
                                      controlled=controlled)
        outer = PhaseCellGridLeafBloq(wx + wy, wz, angle_rad=angle_rad, signed=signed,
                                      controlled=controlled)
        return _series((inner, outer), "triple_rotations")
    wx, wz = shape
    bloq = PhaseCellGridLeafBloq(wx, wz, angle_rad=angle_rad, signed=signed,
                                 controlled=controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def _cma_leaf(shape: Sequence[int], *, controlled: bool, catalyst_bits: int = 16,
              signed: bool = False, **_: Any) -> NodeBuild:
    if len(shape) == 3:
        wx, wy, wz = shape
        inner = CatalyticProductLeafBloq(wx, wy, catalyst_bits, signed=signed,
                                         controlled=controlled)
        outer = CatalyticProductLeafBloq(wx + wy, wz, catalyst_bits, signed=signed,
                                         controlled=controlled)
        return _series((inner, outer), "triple_catalytic")
    wx, wz = shape
    bloq = CatalyticProductLeafBloq(wx, wz, catalyst_bits, signed=signed, controlled=controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


#: The form a node is built in when its params name none.
DEFAULT_LEAF_FORM = "uniform"
#: The form the signed providers ask for by name.
SIGNED_PRODUCT_FORM = "signed_product"

#: Leaf form -> builder. The keys are checked against the board contract's closed set.
LEAF_FORM_BLOQS: Dict[str, Callable[..., NodeBuild]] = {
    "uniform": _uniform_leaf,
    "signed_product": _signed_product_leaf,
    "rotations": _rotations_leaf,
    "cma": _cma_leaf,
}


def leaf_form_bloq(form: str, shape: Sequence[int], *, controlled: bool = False,
                   angle_rad: float = 0.0, **params: Any) -> NodeBuild:
    """Build the leaf of the named form at this shape, in its own controlled construction."""
    if form not in LEAF_FORM_BLOQS:
        raise LeafFormError("leaf_form", f"unknown leaf form {form!r}")
    if not 2 <= len(shape) <= 3:
        raise LeafFormError("leaf_shape", f"a leaf shape has two or three widths, got {shape!r}")
    for w in shape:
        check_width("leaf width", w)
    return LEAF_FORM_BLOQS[form](shape, controlled=controlled, angle_rad=angle_rad, **params)


# =============================================================================
# 5. Helpers the tests and the reader share
# =============================================================================


def adder_leaf_bloq(width: int, *, controlled: bool = False) -> RippleAdderLeafBloq:
    return RippleAdderLeafBloq(width, controlled)


def adder_reference_unitary(width: int, *, controlled: bool = False) -> np.ndarray:
    return RippleAdderLeafBloq(width, controlled).reference_unitary()


def qft_leaf_bloq(width: int, *, inverse: bool = False,
                  controlled: bool = False) -> ExactQftLeafBloq:
    return ExactQftLeafBloq(width, inverse, controlled)


def qft_reference_unitary(width: int, *, inverse: bool = False,
                          controlled: bool = False) -> np.ndarray:
    return ExactQftLeafBloq(width, inverse, controlled).reference_unitary()


def phase_leaf_bloq(wx: int, wz: int, *, angle_rad: float = 0.0, signed: bool = False,
                    controlled: bool = False) -> PhaseCellGridLeafBloq:
    return PhaseCellGridLeafBloq(wx, wz, angle_rad=angle_rad, signed=signed,
                                 controlled=controlled)


def phase_leaf_reference_unitary(wx: int, wz: int, *, angle_rad: float = 0.0,
                                 signed: bool = False, controlled: bool = False) -> np.ndarray:
    return phase_leaf_bloq(wx, wz, angle_rad=angle_rad, signed=signed,
                           controlled=controlled).reference_unitary()


def product_leaf_bloq(wx: int, wz: int, *, angle_rad: float = 0.0, signed: bool = False,
                      controlled: bool = False) -> ProductAccumulatorLeafBloq:
    return ProductAccumulatorLeafBloq(wx, wz, angle_rad=angle_rad, signed=signed,
                                      controlled=controlled)


def unary_lookup_leaf(address_bits: int, *, data_bits: int = 1, measured: bool = True,
                      controlled: bool = False) -> NodeBuild:
    bloq = UnaryLookupLeafBloq(address_bits, data_bits, measured, controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def hrs_signed_leaf(width: int, *, controlled: bool = False) -> NodeBuild:
    bloq = HrsSignedLeafBloq(width, controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def sliced_adder_split(width: int, shifts: Sequence[int], *,
                       controlled: bool = False) -> NodeBuild:
    bloq = SlicedAdderSplitBloq(width, tuple(int(s) for s in shifts), controlled=controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def template_adder(width: int, *, controlled: bool = False) -> NodeBuild:
    bloq = RippleAdderLeafBloq(width, controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def template_negation(width: int, *, controlled: bool = False) -> NodeBuild:
    bloq = NegationLeafBloq(width, controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def band_own(width: int, scratch: int, *, controlled: bool = False) -> NodeBuild:
    bloq = BandOwnBloq(width, scratch, controlled=controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def wired_leaves(*, controlled: bool) -> Tuple[Bloq, ...]:
    """One small instance of every leaf that wires a circuit, for the covering tests."""
    leaves: List[Bloq] = [
        PhaseCellGridLeafBloq(2, 2, controlled=controlled),
        ProductAccumulatorLeafBloq(3, 2, controlled=controlled),
        CatalyticProductLeafBloq(2, 2, 4, controlled=controlled),
        ProductAccumulatorLeafBloq(3, 2, signed=True, controlled=controlled),
        CatalyticProductLeafBloq(2, 2, 4, signed=True, controlled=controlled),
        CatalyticProductLeafBloq(2, 1, 4, signed=True, controlled=controlled),
        RippleAdderLeafBloq(3, controlled=controlled),
        ExactQftLeafBloq(3, controlled=controlled),
        HrsSignedLeafBloq(3, controlled=controlled),
        NegationLeafBloq(3, controlled=controlled),
        BandOwnBloq(4, 3, negations=2, controlled=controlled),
        UnaryLookupLeafBloq(3, 1, measured=not controlled, controlled=controlled),
    ]
    leaves.append(SlicedAdderSplitBloq(4, (0, 2), controlled=controlled))
    return tuple(leaves)


__all__ = [
    "BandOwnBloq",
    "CatalyticProductLeafBloq",
    "DEFAULT_LEAF_FORM",
    "ExactQftLeafBloq",
    "HrsSignedLeafBloq",
    "LEAF_FORM_BLOQS",
    "LeafFormError",
    "MAX_LEAF_CELLS",
    "MAX_WIRED_QUBITS",
    "NegationLeafBloq",
    "NodeBuild",
    "PhaseCellGridLeafBloq",
    "ProductAccumulatorLeafBloq",
    "RippleAdderLeafBloq",
    "SIGNED_PRODUCT_FORM",
    "SlicedAdderSplitBloq",
    "UnaryLookupLeafBloq",
    "adder_leaf_bloq",
    "adder_reference_unitary",
    "band_own",
    "check_width",
    "generic_exponent",
    "phase_gate",
    "hrs_signed_leaf",
    "leaf_form_bloq",
    "phase_leaf_bloq",
    "phase_leaf_reference_unitary",
    "product_leaf_bloq",
    "qft_leaf_bloq",
    "qft_reference_unitary",
    "sliced_adder_split",
    "template_adder",
    "template_negation",
    "unary_iteration",
    "unary_lookup_leaf",
    "wired_leaves",
]
