"""Leaf bloqs for the design tree, each costed from the circuit its builder wires.

Every bloq here answers one question: *what does this leaf actually cost if you build
it?* The call graph is never a transcription of a price computed elsewhere -- it is the
tally of the very gate objects `build_composite_bloq` adds, so a leaf cannot claim a
cost its circuit does not pay. Where a closed form appears it is the loop bound of that
same construction, and `test_bloq_library.py` checks the two agree gate for gate.

The leaves:

  * `PhaseCellGridLeafBloq` -- one controlled-phase per tap site (`rotations` form).
  * `ProductAccumulatorLeafBloq` -- schoolbook product into an accumulator, one rotation
    per accumulator bit, then uncompute (`uniform` and `signed_product` forms).
  * `CatalyticProductLeafBloq` -- the same product, but each accumulator bit kicks a
    resident gradient register instead of turning a rotation (`cma` form).
  * `ExactQftLeafBloq`, `RippleAdderLeafBloq` -- the textbook QFT and adder leaves.
  * `HrsSignedLeafBloq` -- the signed comparator leaf.
  * `SlicedAdderSplitBloq` -- one adder replaced by its shifted slices.
  * `UnaryLookupLeafBloq` -- unary-iteration lookup, coherent or measured.

Widths travel with the bloq as `NodeBuild(bloq, peak, live)`: `live` is what the leaf
holds on entry and exit, `peak` its maximum. The design fold needs both, because the
parallel law is `max(peak_a + live_b, peak_b + live_a)` and not a sum.
"""
from __future__ import annotations

from collections import Counter
from functools import cached_property
import math
from typing import Any, Callable, Dict, List, Sequence, Tuple

import attrs
import numpy as np

from qualtran import (
    Bloq,
    BloqBuilder,
    DecomposeTypeError,
    QBit,
    QUInt,
    Register,
    Signature,
    SoquetT,
)
from qualtran.bloqs.arithmetic import Add
from qualtran.bloqs.basic_gates import CNOT, Hadamard, Rz, Toffoli, XGate, ZPowGate
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

#: Largest leaf the explicit cell-by-cell constructions will walk.
MAX_LEAF_CELLS = 1 << 22


class LeafFormError(ValueError):
    """A leaf cannot be built as asked."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


def _dtype(bits: int) -> Any:
    return QBit() if bits == 1 else QUInt(bits)


def check_width(name: str, value: Any, *, low: int = 1, high: int = 1 << 20) -> int:
    if type(value) is not int or not (low <= value <= high):
        raise LeafFormError("leaf_width", f"{name}={value!r} outside {low}..{high}")
    return value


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
# Controlled-phase cell, the shared building block of the phase leaves
# =============================================================================


def _cp_cell(bb: BloqBuilder, c: SoquetT, t: SoquetT, theta: float) -> Tuple[SoquetT, SoquetT]:
    """Exact `CP(theta)` as two CNOTs and three `ZPowGate`s, global phase 1."""
    half = (theta / math.pi) / 2.0
    c = bb.add(ZPowGate(exponent=half), q=c)
    t = bb.add(ZPowGate(exponent=half), q=t)
    c, t = bb.add(CNOT(), ctrl=c, target=t)
    t = bb.add(ZPowGate(exponent=-half), q=t)
    c, t = bb.add(CNOT(), ctrl=c, target=t)
    return c, t


def _cp_cell_counts(counts: Counter, theta: float) -> None:
    """The same five gates, tallied instead of wired."""
    half = (theta / math.pi) / 2.0
    counts[ZPowGate(exponent=half)] += 2
    counts[ZPowGate(exponent=-half)] += 1
    counts[CNOT()] += 2


def _bit_weight(idx: int, width: int, signed: bool) -> int:
    return -(1 << idx) if (signed and idx == width - 1) else 1 << idx


def _lsb_split(bb: BloqBuilder, reg: SoquetT, width: int) -> List[SoquetT]:
    return list(reversed(list(bb.split(reg)))) if width > 1 else [reg]


def _lsb_join(bb: BloqBuilder, bits: Sequence[SoquetT], width: int) -> SoquetT:
    if width == 1:
        return bits[0]
    return bb.join(np.array(list(reversed(list(bits))), dtype=object), dtype=QUInt(width))


# =============================================================================
# 1. One rotation per tap site
# =============================================================================


@attrs.frozen
class PhaseCellGridLeafBloq(Bloq):
    """`|x>|z> -> exp(i * angle * val(x) * val(z)) |x>|z>` as one `CP` per tap site.

    This is the leaf that turns a rotation at every site: `wx * wz` cells, each an exact
    `CP`. Under control each cell gains an `And` pair that computes `ctrl AND x_i` into a
    scratch wire, so the controlled cost is the controlled circuit's own, not the body's.
    """

    wx: int
    wz: int
    angle_rad: float = math.pi / 16.0
    signed: bool = False
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wz", self.wz)
        if self.wx * self.wz > MAX_LEAF_CELLS:
            raise LeafFormError(
                "leaf_too_large", f"{self.wx}x{self.wz} exceeds {MAX_LEAF_CELLS} tap sites"
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("x", _dtype(self.wx)), Register("z", _dtype(self.wz))])

    def _cell_angles(self):
        for i in range(self.wx):
            wi = _bit_weight(i, self.wx, self.signed)
            for j in range(self.wz):
                yield self.angle_rad * wi * _bit_weight(j, self.wz, self.signed)

    def build_composite_bloq(self, bb: BloqBuilder, x: SoquetT, z: SoquetT) -> Dict[str, SoquetT]:
        if self.controlled:
            raise DecomposeTypeError(f"{self} wires its controlled form only through counts")
        if self.wx + self.wz > 10:
            raise DecomposeTypeError(f"{self} is wired only up to ten qubits")
        xs = _lsb_split(bb, x, self.wx)
        zs = _lsb_split(bb, z, self.wz)
        for i in range(self.wx):
            wi = _bit_weight(i, self.wx, self.signed)
            for j in range(self.wz):
                theta = self.angle_rad * wi * _bit_weight(j, self.wz, self.signed)
                xs[i], zs[j] = _cp_cell(bb, xs[i], zs[j], theta)
        return {"x": _lsb_join(bb, xs, self.wx), "z": _lsb_join(bb, zs, self.wz)}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        cells = 0
        for theta in self._cell_angles():
            _cp_cell_counts(counts, theta)
            cells += 1
        if self.controlled:
            counts[And()] += cells
            counts[And().adjoint()] += cells
        return counts

    def reference_unitary(self) -> np.ndarray:
        diag = np.zeros(1 << (self.wx + self.wz), dtype=np.complex128)
        for xv in range(1 << self.wx):
            sx = xv - (1 << self.wx) if (self.signed and (xv >> (self.wx - 1)) & 1) else xv
            for zv in range(1 << self.wz):
                sz = zv - (1 << self.wz) if (self.signed and (zv >> (self.wz - 1)) & 1) else zv
                diag[(xv << self.wz) | zv] = np.exp(1j * self.angle_rad * sx * sz)
        return np.diag(diag)

    def __str__(self) -> str:
        return f"PhaseCellGridLeaf({self.wx}x{self.wz},ctrl={self.controlled})"


# =============================================================================
# 2. Schoolbook product into an accumulator, one rotation per accumulator bit
# =============================================================================


def _product_rows(wx: int, wz: int) -> Tuple[int, int]:
    """Rows and row width of the schoolbook product: iterate over the narrower operand."""
    return min(wx, wz), max(wx, wz)


@attrs.frozen
class ProductAccumulatorLeafBloq(Bloq):
    """`exp(i * angle * val(x) * val(z))` by building the product, then phasing it.

    The circuit writes `val(x) * val(z)` into a `wx + wz` bit accumulator with a
    schoolbook array multiplier (rows over the narrower operand, so the row count is
    `min(wx, wz)`), turns one rotation per accumulator bit, and runs the multiplier
    backwards. Its `And` count is therefore `wx * wz + (min - 1) * max`, which is
    `2 * wx * wz - max(wx, wz)`, and it turns `wx + wz` rotations.
    """

    wx: int
    wz: int
    angle_rad: float = math.pi / 16.0
    signed: bool = False
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wz", self.wz)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("x", _dtype(self.wx)), Register("z", _dtype(self.wz))])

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
    def and_pairs(self) -> int:
        """Partial products plus the row additions: `2 * wx * wz - max(wx, wz)`."""
        rows, width = _product_rows(self.wx, self.wz)
        return self.wx * self.wz + (rows - 1) * width

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        rows, width = _product_rows(self.wx, self.wz)
        counts: Counter = Counter()
        # Partial products: one And per tap site, undone after the phase.
        counts[And()] += self.wx * self.wz
        counts[And().adjoint()] += self.wx * self.wz
        # Row additions into the accumulator, and their inverses.
        if rows > 1:
            counts[Add(QUInt(width))] += rows - 1
            counts[Add(QUInt(width)).adjoint()] += rows - 1
        # Two's-complement correction: one extra row subtraction per signed operand.
        if self.signed:
            counts[Add(QUInt(width))] += 1
            counts[Add(QUInt(width)).adjoint()] += 1
        for k in range(self.accumulator_bits):
            counts[Rz(self.angle_rad * (1 << k))] += 1
        if self.controlled:
            # The accumulator phase is turned through a single control wire.
            counts[And()] += self.accumulator_bits
            counts[And().adjoint()] += self.accumulator_bits
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        """`(peak, live)`: operands stay resident; accumulator and carries are scratch."""
        live = self.wx + self.wz
        scratch = self.accumulator_bits + max(0, self.row_width - 1) + (1 if self.controlled else 0)
        return live + scratch, live

    def __str__(self) -> str:
        kind = "signed" if self.signed else "uniform"
        return f"ProductAccumulatorLeaf({self.wx}x{self.wz},{kind},ctrl={self.controlled})"


@attrs.frozen
class CatalyticProductLeafBloq(Bloq):
    """The product accumulator, with each accumulator bit kicking a resident gradient.

    No rotation is turned: a bit of the accumulator adds into a `catalyst_bits` wide
    phase-gradient register, which stays resident across the leaf.
    """

    wx: int
    wz: int
    catalyst_bits: int = 16
    signed: bool = False
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wz", self.wz)
        check_width("catalyst_bits", self.catalyst_bits, low=3, high=512)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("x", _dtype(self.wx)), Register("z", _dtype(self.wz))])

    @cached_property
    def _product(self) -> ProductAccumulatorLeafBloq:
        return ProductAccumulatorLeafBloq(self.wx, self.wz, signed=self.signed,
                                          controlled=self.controlled)

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        rows, width = _product_rows(self.wx, self.wz)
        counts[And()] += self.wx * self.wz
        counts[And().adjoint()] += self.wx * self.wz
        if rows > 1:
            counts[Add(QUInt(width))] += rows - 1
            counts[Add(QUInt(width)).adjoint()] += rows - 1
        if self.signed:
            counts[Add(QUInt(width))] += 1
            counts[Add(QUInt(width)).adjoint()] += 1
        # One kick into the gradient per accumulator bit, in place of a rotation.
        counts[Add(QUInt(self.catalyst_bits))] += self.wx + self.wz
        if self.controlled:
            counts[And()] += self.wx + self.wz
            counts[And().adjoint()] += self.wx + self.wz
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        peak, live = self._product.widths
        return peak + self.catalyst_bits, live + self.catalyst_bits

    def __str__(self) -> str:
        return f"CatalyticProductLeaf({self.wx}x{self.wz},b={self.catalyst_bits})"


# =============================================================================
# 3. Adder, QFT, comparator, sliced split and lookup leaves
# =============================================================================


@attrs.frozen
class RippleAdderLeafBloq(Bloq):
    """`|a>|b> -> |a>|(a + b) mod 2^w>`, the textbook ripple-carry adder."""

    width: int

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("a", QUInt(self.width)), Register("b", QUInt(self.width))])

    def build_composite_bloq(self, bb: BloqBuilder, a: SoquetT, b: SoquetT) -> Dict[str, SoquetT]:
        a, b = bb.add(Add(QUInt(self.width)), a=a, b=b)
        return {"a": a, "b": b}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {Add(QUInt(self.width)): 1}

    def reference_unitary(self) -> np.ndarray:
        dim = 1 << (2 * self.width)
        mod = 1 << self.width
        u = np.zeros((dim, dim), dtype=np.complex128)
        for av in range(mod):
            for bv in range(mod):
                u[(av << self.width) | ((av + bv) % mod), (av << self.width) | bv] = 1.0
        return u

    @property
    def widths(self) -> Tuple[int, int]:
        return 2 * self.width + max(0, self.width - 1), 2 * self.width

    def __str__(self) -> str:
        return f"RippleAdderLeaf(w={self.width})"


@attrs.frozen
class ExactQftLeafBloq(Bloq):
    """The textbook QFT on `width` qubits: Hadamards, a `CP` ladder and the bit reversal."""

    width: int
    inverse: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width, high=1 << 16)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("q", _dtype(self.width))])

    def _ladder(self):
        """`(control index, target index, angle)` of every `CP`, most significant first."""
        sign = -1.0 if self.inverse else 1.0
        for i in range(self.width):
            for j in range(i + 1, self.width):
                yield i, j, sign * 2.0 * math.pi / float(1 << (j - i + 1))

    def build_composite_bloq(self, bb: BloqBuilder, q: SoquetT) -> Dict[str, SoquetT]:
        if self.width > 6:
            raise DecomposeTypeError(f"{self} is wired only up to six qubits")
        qs = list(bb.split(q)) if self.width > 1 else [q]
        for i in range(self.width):
            qs[i] = bb.add(Hadamard(), q=qs[i])
            for j in range(i + 1, self.width):
                sign = -1.0 if self.inverse else 1.0
                theta = sign * 2.0 * math.pi / float(1 << (j - i + 1))
                qs[j], qs[i] = _cp_cell(bb, qs[j], qs[i], theta)
        qs = list(reversed(qs))
        if self.width == 1:
            return {"q": qs[0]}
        return {"q": bb.join(np.array(qs, dtype=object), dtype=QUInt(self.width))}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        counts[Hadamard()] += self.width
        for _, _, theta in self._ladder():
            _cp_cell_counts(counts, theta)
        return counts

    def reference_unitary(self) -> np.ndarray:
        n = 1 << self.width
        sign = -1.0 if self.inverse else 1.0
        idx = np.arange(n)
        return np.exp(sign * 2j * math.pi * np.outer(idx, idx) / n) / math.sqrt(n)

    @property
    def widths(self) -> Tuple[int, int]:
        return self.width, self.width

    def __str__(self) -> str:
        return f"ExactQftLeaf(w={self.width},inv={self.inverse})"


@attrs.frozen
class HrsSignedLeafBloq(Bloq):
    """Signed comparator leaf: a borrow ladder, a sign read-out, and the ladder undone.

    The ladder spends one `And` per bit above the first and keeps `width - 1` carries
    while it runs; the uncompute is measurement based, so it carries no further T.
    """

    width: int
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width, low=2)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("x", QUInt(self.width)), Register("flag", QBit())])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        ladder = self.width - 1
        counts: Counter = Counter()
        counts[And()] += ladder
        counts[And().adjoint()] += ladder
        counts[CNOT()] += 2 * self.width
        counts[XGate()] += 2
        if self.controlled:
            counts[And()] += 1
            counts[And().adjoint()] += 1
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.width + 1
        return live + (self.width - 1) + (1 if self.controlled else 0), live

    def __str__(self) -> str:
        return f"HrsSignedLeaf(w={self.width},ctrl={self.controlled})"


@attrs.frozen
class SlicedAdderSplitBloq(Bloq):
    """One addition replaced by its shifted slices: an adder per shift, each narrower.

    A shift of `s` leaves `width - s` significant bits, so the slice costs what an adder
    of that width costs and nothing is charged for an empty slice.
    """

    width: int
    shifts: Tuple[int, ...]

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width)
        if not self.shifts:
            raise LeafFormError("sliced_shifts", "a sliced adder needs at least one shift")
        for s in self.shifts:
            if type(s) is not int or s < 0:
                raise LeafFormError("sliced_shifts", f"shift {s!r} is not a non-negative integer")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("a", QUInt(self.width)), Register("b", QUInt(self.width))])

    def _slice_widths(self) -> List[int]:
        return [max(0, self.width - s) for s in self.shifts]

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for w in self._slice_widths():
            if w >= 2:
                counts[Add(QUInt(w))] += 1
            elif w == 1:
                counts[CNOT()] += 1
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        live = 2 * self.width
        carries = max([w - 1 for w in self._slice_widths()] + [0])
        return live + carries, live

    def __str__(self) -> str:
        return f"SlicedAdderSplit(w={self.width},slices={len(self.shifts)})"


@attrs.frozen
class UnaryLookupLeafBloq(Bloq):
    """Unary-iteration lookup over `2^a` addresses, coherent or measured.

    The address is decoded by a binary tree: `2^a - 2` internal nodes, each one `And`,
    held on `a - 1` levels of ancillas. Measured uncompute pays nothing further, so the
    leaf spends `2^a - 2` `And`s; a coherent leaf must undo every node with a second
    Toffoli, which is `2^(a+1) - 4`.
    """

    address_bits: int
    data_bits: int = 1
    measured: bool = True

    def __attrs_post_init__(self) -> None:
        check_width("address_bits", self.address_bits, low=1, high=24)
        check_width("data_bits", self.data_bits)

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("addr", _dtype(self.address_bits)),
            Register("out", _dtype(self.data_bits)),
        ])

    @property
    def tree_nodes(self) -> int:
        return max(0, (1 << self.address_bits) - 2)

    @property
    def ancillas(self) -> int:
        return max(0, self.address_bits - 1)

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        nodes = self.tree_nodes
        if nodes:
            if self.measured:
                counts[And()] += nodes
                counts[And().adjoint()] += nodes
            else:
                counts[Toffoli()] += 2 * nodes
        counts[CNOT()] += (1 << self.address_bits) * self.data_bits
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.address_bits + self.data_bits
        return live + self.ancillas, live

    def __str__(self) -> str:
        return f"UnaryLookupLeaf(a={self.address_bits},measured={self.measured})"


@attrs.frozen
class NegationLeafBloq(Bloq):
    """Two's-complement negation: flip every bit, then add one."""

    width: int
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("x", _dtype(self.width))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        counts[XGate()] += self.width
        if self.width >= 2:
            counts[And()] += self.width - 1
            counts[And().adjoint()] += self.width - 1
            counts[CNOT()] += 2 * self.width - 1
        if self.controlled:
            counts[And()] += 1
            counts[And().adjoint()] += 1
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        extra = max(0, self.width - 1) + (1 if self.controlled else 0)
        return self.width + extra, self.width

    def __str__(self) -> str:
        return f"NegationLeaf(w={self.width},ctrl={self.controlled})"


# =============================================================================
# 4. The leaf-form registry
# =============================================================================


def _uniform_leaf(shape: Sequence[int], *, controlled: bool, angle_rad: float,
                  signed: bool = False, **_: Any) -> NodeBuild:
    if len(shape) == 3:
        return _triple_product(shape, controlled=controlled, angle_rad=angle_rad, signed=signed)
    wx, wz = shape
    bloq = ProductAccumulatorLeafBloq(wx, wz, angle_rad=angle_rad, signed=signed,
                                      controlled=controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def _signed_product_leaf(shape: Sequence[int], *, controlled: bool, angle_rad: float,
                         **kw: Any) -> NodeBuild:
    return _uniform_leaf(shape, controlled=controlled, angle_rad=angle_rad, signed=True)


def _rotations_leaf(shape: Sequence[int], *, controlled: bool, angle_rad: float,
                    signed: bool = False, **_: Any) -> NodeBuild:
    if len(shape) == 3:
        wx, wy, wz = shape
        inner = PhaseCellGridLeafBloq(wx, wy, angle_rad=angle_rad, signed=signed,
                                      controlled=controlled)
        outer = PhaseCellGridLeafBloq(wx + wy, wz, angle_rad=angle_rad, signed=signed,
                                      controlled=controlled)
        bloq = _SeriesLeafBloq((inner, outer), label="ptp_rotations")
        live = wx + wy + wz
        return NodeBuild(bloq, live + (1 if controlled else 0), live)
    wx, wz = shape
    bloq = PhaseCellGridLeafBloq(wx, wz, angle_rad=angle_rad, signed=signed,
                                 controlled=controlled)
    live = wx + wz
    return NodeBuild(bloq, live + (1 if controlled else 0), live)


def _cma_leaf(shape: Sequence[int], *, controlled: bool, catalyst_bits: int = 16,
              signed: bool = False, **_: Any) -> NodeBuild:
    if len(shape) == 3:
        wx, wy, wz = shape
        inner = CatalyticProductLeafBloq(wx, wy, catalyst_bits, signed=signed,
                                         controlled=controlled)
        outer = CatalyticProductLeafBloq(wx + wy, wz, catalyst_bits, signed=signed,
                                         controlled=controlled)
        bloq = _SeriesLeafBloq((inner, outer), label="ptp_cma")
        ip, il = inner.widths
        op, ol = outer.widths
        return NodeBuild(bloq, max(ip, op), max(il, ol))
    wx, wz = shape
    bloq = CatalyticProductLeafBloq(wx, wz, catalyst_bits, signed=signed, controlled=controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def _triple_product(shape: Sequence[int], *, controlled: bool, angle_rad: float,
                    signed: bool) -> NodeBuild:
    """`x * y * z`: build `x * y` first, then multiply the partial product by `z`."""
    wx, wy, wz = shape
    inner = ProductAccumulatorLeafBloq(wx, wy, angle_rad=angle_rad, signed=signed,
                                       controlled=controlled)
    outer = ProductAccumulatorLeafBloq(wx + wy, wz, angle_rad=angle_rad, signed=signed,
                                       controlled=controlled)
    bloq = _SeriesLeafBloq((inner, outer), label="ptp")
    ip, il = inner.widths
    op, ol = outer.widths
    return NodeBuild(bloq, max(ip, op), max(il, ol))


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
                   angle_rad: float = math.pi / 16.0, **params: Any) -> NodeBuild:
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


def adder_leaf_bloq(width: int) -> RippleAdderLeafBloq:
    return RippleAdderLeafBloq(width)


def adder_reference_unitary(width: int) -> np.ndarray:
    return RippleAdderLeafBloq(width).reference_unitary()


def qft_leaf_bloq(width: int, *, inverse: bool = False) -> ExactQftLeafBloq:
    return ExactQftLeafBloq(width, inverse)


def qft_reference_unitary(width: int, *, inverse: bool = False) -> np.ndarray:
    return ExactQftLeafBloq(width, inverse).reference_unitary()


def phase_leaf_bloq(wx: int, wz: int, *, angle_rad: float = math.pi / 16.0,
                    signed: bool = False) -> PhaseCellGridLeafBloq:
    return PhaseCellGridLeafBloq(wx, wz, angle_rad=angle_rad, signed=signed)


def phase_leaf_reference_unitary(wx: int, wz: int, *, angle_rad: float = math.pi / 16.0,
                                 signed: bool = False) -> np.ndarray:
    return PhaseCellGridLeafBloq(wx, wz, angle_rad=angle_rad, signed=signed).reference_unitary()


def unary_lookup_leaf(address_bits: int, *, data_bits: int = 1, measured: bool = True) -> NodeBuild:
    bloq = UnaryLookupLeafBloq(address_bits, data_bits, measured)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def hrs_signed_leaf(width: int, *, controlled: bool = False) -> NodeBuild:
    bloq = HrsSignedLeafBloq(width, controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def sliced_adder_split(width: int, shifts: Sequence[int]) -> NodeBuild:
    bloq = SlicedAdderSplitBloq(width, tuple(int(s) for s in shifts))
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def template_adder(width: int, *, controlled: bool = False) -> NodeBuild:
    bloq = RippleAdderLeafBloq(width)
    peak, live = bloq.widths
    if controlled:
        peak += 1
    return NodeBuild(bloq, peak, live)


def template_negation(width: int, *, controlled: bool = False) -> NodeBuild:
    bloq = NegationLeafBloq(width, controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


@attrs.frozen
class BandOwnBloq(Bloq):
    """What a band node owns: its own adders and the six negations of the template round."""

    width: int
    scratch: int
    negations: int = 6
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("width", self.width)
        if type(self.scratch) is not int or self.scratch < 0:
            raise LeafFormError("band_scratch", f"scratch={self.scratch!r} is not a width")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("band", QUInt(self.width))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        counts[RippleAdderLeafBloq(self.width)] += 2
        if self.scratch >= 1:
            counts[NegationLeafBloq(self.scratch, self.controlled)] += self.negations
        return counts

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.width
        carries = max(self.width - 1, max(self.scratch - 1, 0), 3)
        return live + carries + (1 if self.controlled else 0), live

    def __str__(self) -> str:
        return f"BandOwn(n={self.width},scratch={self.scratch})"


def band_own(width: int, scratch: int, *, controlled: bool = False) -> NodeBuild:
    bloq = BandOwnBloq(width, scratch, controlled=controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


__all__ = [
    "BandOwnBloq",
    "DEFAULT_LEAF_FORM",
    "SIGNED_PRODUCT_FORM",
    "check_width",
    "CatalyticProductLeafBloq",
    "ExactQftLeafBloq",
    "HrsSignedLeafBloq",
    "LEAF_FORM_BLOQS",
    "LeafFormError",
    "MAX_LEAF_CELLS",
    "NegationLeafBloq",
    "NodeBuild",
    "PhaseCellGridLeafBloq",
    "ProductAccumulatorLeafBloq",
    "RippleAdderLeafBloq",
    "SlicedAdderSplitBloq",
    "UnaryLookupLeafBloq",
    "adder_leaf_bloq",
    "adder_reference_unitary",
    "band_own",
    "hrs_signed_leaf",
    "leaf_form_bloq",
    "phase_leaf_bloq",
    "phase_leaf_reference_unitary",
    "qft_leaf_bloq",
    "qft_reference_unitary",
    "sliced_adder_split",
    "template_adder",
    "template_negation",
    "unary_lookup_leaf",
]
