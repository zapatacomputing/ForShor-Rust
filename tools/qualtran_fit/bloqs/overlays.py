"""Overlay bloqs: what an `Overlay{scope, form}` does to the nodes beneath it.

An overlay does not wrap a body and hope for the best. It changes how the nodes in its
scope turn their phase, and each form here says exactly which circuit replaces the tap
site, what that circuit costs, and what it keeps resident:

  * `catalytic` -- every tap adds into a resident phase-gradient register; no rotation
    is turned at all.
  * `b2u` -- the ancilla-free kick: a tap adds into the borrowed register in place, and
    carries are held only where the scope is actually kicked.
  * `b2r` -- the same kick with the borrowed register resident across the scope.
  * `b3` -- a measured, classically corrected fixup per tap; the rotations stay, but
    they are priced in the fallback family instead of Ross-Selinger.
  * `kick` -- a selective measured kick, priced in the mixed-fallback family.

`b3` and `kick` measure, so the schema refuses them under `Ctrl` or `Adj`; this module
refuses them too, at the same code, rather than silently pricing an impossible circuit.
"""
from __future__ import annotations

from collections import Counter
from functools import cached_property
from typing import Any, Callable, Dict, List, Mapping, Sequence

import attrs
import numpy as np

from qualtran import Bloq, QBit, QUInt, Register, Signature
from qualtran.bloqs.arithmetic import Add
from qualtran.bloqs.basic_gates import CNOT, MeasureZ, SGate
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, QECGatesCost, SympySymbolAllocator, get_cost_value

from .leaf_forms import NodeBuild, check_width

#: Refusal code shared with the schema: a measured overlay cannot sit under Ctrl or Adj.
OVERLAY_MEASURED_CTRL = "design_tree_overlay_measured_ctrl"

#: Rotation families the design fold prices with; see `design_tree_reader`.
FAMILY_ROSS_SELINGER = "ross_selinger"
FAMILY_FALLBACK = "fallback"
FAMILY_MIXED_FALLBACK = "mixed_fallback"

DEFAULT_CATALYST_BITS = 16
DEFAULT_KICK_BITS = 12


class OverlayError(ValueError):
    """An overlay cannot be applied as asked."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


def _int_param(params: Mapping[str, Any], name: str, default: int, *, low: int, high: int) -> int:
    value = params.get(name, default)
    if type(value) is bool or type(value) is not int or not (low <= value <= high):
        raise OverlayError("overlay_param", f"{name}={value!r} outside {low}..{high}")
    return value


def _bool_param(params: Mapping[str, Any], name: str, default: bool) -> bool:
    value = params.get(name, default)
    if type(value) is not bool:
        raise OverlayError("overlay_param", f"{name}={value!r} is not a boolean")
    return value


def rotation_sites(bloq: Bloq) -> int:
    """How many rotations the node turns, counted by Qualtran over its call graph."""
    return int(get_cost_value(bloq, QECGatesCost()).rotation)


# =============================================================================
# The overlay bloqs
# =============================================================================


@attrs.frozen
class CatalyticKickBloq(Bloq):
    """One tap, kicked into a `bits` wide phase gradient instead of turning a rotation."""

    bits: int
    taps: int

    def __attrs_post_init__(self) -> None:
        check_width("bits", self.bits, low=3, high=512)
        if type(self.taps) is not int or self.taps < 0:
            raise OverlayError("overlay_param", f"taps={self.taps!r} is not a count")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("gradient", QUInt(self.bits))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        if self.taps == 0:
            return {}
        return {Add(QUInt(self.bits)): self.taps}

    def __str__(self) -> str:
        return f"CatalyticKick(b={self.bits},taps={self.taps})"


@attrs.frozen
class AncillaFreeKickBloq(Bloq):
    """A tap kicked into a borrowed register, with carries only where the scope is kicked.

    Unkicked, the tap is an in-place parity update and holds nothing: no carry wire is
    allocated at all. Kicked, each tap runs the carry ladder of a `bits` wide addition.
    """

    bits: int
    taps: int
    kicked: bool = True
    resident: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("bits", self.bits, low=2, high=512)
        if type(self.taps) is not int or self.taps < 0:
            raise OverlayError("overlay_param", f"taps={self.taps!r} is not a count")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("borrowed", QUInt(self.bits))])

    @property
    def carry_qubits(self) -> int:
        """Zero unless the scope is kicked: the ancilla-free walk borrows no carries."""
        return (self.bits - 1) if (self.kicked and self.taps) else 0

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        if self.taps == 0:
            return {}
        counts: Counter = Counter()
        if self.kicked:
            counts[And()] += self.taps * (self.bits - 1)
            counts[And().adjoint()] += self.taps * (self.bits - 1)
        counts[CNOT()] += self.taps * self.bits
        return counts

    def __str__(self) -> str:
        kind = "b2r" if self.resident else "b2u"
        return f"AncillaFreeKick({kind},b={self.bits},taps={self.taps},kicked={self.kicked})"


@attrs.frozen
class MeasuredFixupBloq(Bloq):
    """A measured, classically corrected fixup at every tap site.

    One wire is measured and, on the `1` outcome, the correction is applied. The
    correction is `S` (not its adjoint) -- the convention the rest of the platform
    uses for the `-i` fixup.
    """

    taps: int
    form: str
    width: int = 1

    def __attrs_post_init__(self) -> None:
        if type(self.taps) is not int or self.taps < 0:
            raise OverlayError("overlay_param", f"taps={self.taps!r} is not a count")
        check_width("width", self.width, low=1, high=64)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("site", QBit())])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        if self.taps == 0:
            return {}
        counts: Counter = Counter()
        counts[MeasureZ()] += self.taps
        counts[SGate()] += self.taps
        return counts

    def kraus_operators(self, width: int) -> List[np.ndarray]:
        """The channel of one fixup site on `width` qubits: measure wire 0, correct on 1."""
        dim = 1 << width
        rest = 1 << (width - 1)
        eye = np.eye(rest, dtype=np.complex128)
        p0 = np.zeros((dim, dim), dtype=np.complex128)
        p1 = np.zeros((dim, dim), dtype=np.complex128)
        p0[:rest, :rest] = eye
        p1[rest:, rest:] = eye
        correction = np.zeros((dim, dim), dtype=np.complex128)
        correction[:rest, :rest] = eye
        if self.form == "kick":
            # The kick's correction swaps the measured wire's branch.
            correction = np.zeros((dim, dim), dtype=np.complex128)
            correction[:rest, rest:] = eye
            correction[rest:, :rest] = eye
        else:
            correction[rest:, rest:] = 1j * eye  # S = diag(1, i)
        return [p0, correction @ p1]

    def __str__(self) -> str:
        return f"MeasuredFixup({self.form},taps={self.taps})"


# =============================================================================
# Applying an overlay to a node
# =============================================================================


def _catalytic(build: NodeBuild, taps: int, params: Mapping[str, Any]) -> NodeBuild:
    # The gradient is resident on every node in the scope, so a sequence shares one copy
    # (the fold takes the maximum) while a parallel block is charged for one per branch.
    # That is the conservative reading: two branches running at once cannot share a
    # register they both write.
    bits = _int_param(params, "catalyst_bits", DEFAULT_CATALYST_BITS, low=3, high=512)
    kick = CatalyticKickBloq(bits, taps)
    bloq = _OverlaidNodeBloq(build.bloq, kick, drop_rotations=True)
    return NodeBuild(bloq, build.peak + bits, build.live + bits, FAMILY_ROSS_SELINGER)


def _b2u(build: NodeBuild, taps: int, params: Mapping[str, Any]) -> NodeBuild:
    bits = _int_param(params, "kick_bits", DEFAULT_KICK_BITS, low=2, high=512)
    kicked = _bool_param(params, "kicked", True)
    kick = AncillaFreeKickBloq(bits, taps, kicked=kicked, resident=False)
    bloq = _OverlaidNodeBloq(build.bloq, kick, drop_rotations=True)
    return NodeBuild(bloq, build.peak + kick.carry_qubits, build.live, FAMILY_ROSS_SELINGER)


def _b2r(build: NodeBuild, taps: int, params: Mapping[str, Any]) -> NodeBuild:
    bits = _int_param(params, "kick_bits", DEFAULT_KICK_BITS, low=2, high=512)
    kicked = _bool_param(params, "kicked", True)
    kick = AncillaFreeKickBloq(bits, taps, kicked=kicked, resident=True)
    bloq = _OverlaidNodeBloq(build.bloq, kick, drop_rotations=True)
    return NodeBuild(bloq, build.peak + bits + kick.carry_qubits, build.live + bits,
                     FAMILY_ROSS_SELINGER)


def _b3(build: NodeBuild, taps: int, params: Mapping[str, Any]) -> NodeBuild:
    fixup = MeasuredFixupBloq(taps, "b3")
    bloq = _OverlaidNodeBloq(build.bloq, fixup, drop_rotations=False)
    return NodeBuild(bloq, build.peak + (1 if taps else 0), build.live, FAMILY_FALLBACK)


def _kick(build: NodeBuild, taps: int, params: Mapping[str, Any]) -> NodeBuild:
    fixup = MeasuredFixupBloq(taps, "kick")
    bloq = _OverlaidNodeBloq(build.bloq, fixup, drop_rotations=False)
    return NodeBuild(bloq, build.peak + (1 if taps else 0), build.live, FAMILY_MIXED_FALLBACK)


@attrs.frozen
class _OverlaidNodeBloq(Bloq):
    """A node under an overlay: the node's circuit beside the overlay's own.

    When the overlay form replaces the tap sites (`drop_rotations`), the node is costed
    without them: its rotations are the very gates the overlay has taken over, and
    paying for both would double-charge every tap.
    """

    node: Bloq
    overlay: Bloq
    drop_rotations: bool = False

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("node", QBit())])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        if self.drop_rotations:
            counts[_RotationFreeBloq(self.node)] += 1
        else:
            counts[self.node] += 1
        counts[self.overlay] += 1
        return counts

    def __str__(self) -> str:
        return f"Overlaid({self.node},{self.overlay})"


@attrs.frozen
class _RotationFreeBloq(Bloq):
    """The node's own cost with the tap rotations removed, nothing else touched."""

    node: Bloq

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("node", QBit())])

    def my_static_costs(self, cost_key):
        from qualtran.resource_counting import QECGatesCost as _QGC

        if isinstance(cost_key, _QGC):
            return attrs.evolve(get_cost_value(self.node, _QGC()), rotation=0)
        return NotImplemented

    def __str__(self) -> str:
        return f"RotationFree({self.node})"


#: Overlay form -> how it rebuilds a node in its scope.
OVERLAY_BLOQS: Dict[str, Callable[[NodeBuild, int, Mapping[str, Any]], NodeBuild]] = {
    "catalytic": _catalytic,
    "b2u": _b2u,
    "b2r": _b2r,
    "b3": _b3,
    "kick": _kick,
}

#: Forms that measure. Kept in step with the schema by `test_enums_from_schema`.
MEASURED_OVERLAY_FORMS = ("b3", "kick")


def apply_overlay(form: str, build: NodeBuild, *, params: Mapping[str, Any] | None = None,
                  controlled: bool = False, adjoint: bool = False,
                  measured_forms: Sequence[str] = MEASURED_OVERLAY_FORMS) -> NodeBuild:
    """Rebuild a node under an overlay form, refusing a measured form under control."""
    if form not in OVERLAY_BLOQS:
        raise OverlayError("design_tree_overlay_unknown", f"unknown overlay form {form!r}")
    if form in measured_forms and (controlled or adjoint):
        raise OverlayError(
            OVERLAY_MEASURED_CTRL, f"measured overlay form {form!r} under Ctrl or Adj"
        )
    taps = rotation_sites(build.bloq)
    return OVERLAY_BLOQS[form](build, taps, params or {})


def measured_kraus_operators(form: str, width: int = 2) -> List[np.ndarray]:
    """Kraus operators of one measured fixup site, for the channel completeness check."""
    if form not in MEASURED_OVERLAY_FORMS:
        raise OverlayError("overlay_not_measured", f"overlay form {form!r} does not measure")
    check_width("width", width, low=1, high=10)
    return MeasuredFixupBloq(1, form).kraus_operators(width)


__all__ = [
    "AncillaFreeKickBloq",
    "CatalyticKickBloq",
    "DEFAULT_CATALYST_BITS",
    "DEFAULT_KICK_BITS",
    "FAMILY_FALLBACK",
    "FAMILY_MIXED_FALLBACK",
    "FAMILY_ROSS_SELINGER",
    "MEASURED_OVERLAY_FORMS",
    "MeasuredFixupBloq",
    "OVERLAY_BLOQS",
    "OVERLAY_MEASURED_CTRL",
    "OverlayError",
    "apply_overlay",
    "measured_kraus_operators",
    "rotation_sites",
]
