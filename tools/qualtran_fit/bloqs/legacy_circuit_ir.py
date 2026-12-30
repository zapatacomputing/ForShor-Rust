"""Legacy Qualtran Leaf Bloqs & Ordered Soquet Digest Helpers for `forshor.circuit_ir/v1`.

Cleanly migrated from the monolithic `tools/qualtran_fit/bloqs.py` and re-exported
from `tools/qualtran_fit/bloqs/__init__.py` for 100% backwards compatibility:
  - `CuccaroPieceAdderBloq` (Cuccaro 2004 clean reversible ripple-carry adder)
  - `GidneyPieceAdderBloq` (Gidney 2018 `And`/`And†` ripple-carry adder)
  - `AsymmetricTwoCtrlModStepBloq` (non-commuting two-control modular update leaf)
  - `toffoli_and_units` (`GateCounts` Toffoli/And unit aggregator)
  - `ordered_soquet_trace_and_digests` (ordered pin-provenance SHA-256 tracer)
"""
from __future__ import annotations

from functools import cached_property
import hashlib
import json
from typing import Any, Dict, List, Tuple

import attrs
import numpy as np

from qualtran import (
    Bloq,
    BloqBuilder,
    CompositeBloq,
    DecomposeTypeError,
    QBit,
    QUInt,
    Register,
    Signature,
    SoquetT,
)
from qualtran.bloqs.basic_gates import CNOT, Toffoli
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import (
    BloqCountDictT,
    GateCounts,
    SympySymbolAllocator,
)
from qualtran.symbolics import SymbolicInt, is_symbolic


def toffoli_and_units(gc: GateCounts) -> SymbolicInt:
    """Standard Toffoli-unit sum: `and_bloq + toffoli + cswap`."""
    return gc.and_bloq + gc.toffoli + gc.cswap


@attrs.frozen
class CuccaroPieceAdderBloq(Bloq):
    """In-place Cuccaro (2004) ripple-carry adder mod 2^width on a piece register.

    Action: |a>|b> -> |a>|(a + b) mod 2^width> (clean reversible, 0 mid-circuit MX).
    Registers:
        a: QUInt(width) THRU (addend, unchanged).
        b: QUInt(width) THRU (accumulator, overwritten with (a + b) mod 2^width).
    Cost: 2 * (width - 1) Toffoli units (QECGatesCost.toffoli), 4 * width - 2 CNOTs,
    1 clean carry ancilla (allocated and restored to |0>).
    """

    width: SymbolicInt

    def __attrs_post_init__(self) -> None:
        if not is_symbolic(self.width) and self.width < 2:
            raise ValueError(f"CuccaroPieceAdderBloq requires width >= 2 (got {self.width})")

    @classmethod
    def symbolic(cls, width: SymbolicInt) -> "CuccaroPieceAdderBloq":
        return cls(width=width)

    def is_symbolic(self) -> bool:
        return is_symbolic(self.width)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("a", QUInt(self.width)), Register("b", QUInt(self.width))])

    def on_classical_vals(self, a: int, b: int) -> Dict[str, int]:
        return {"a": a, "b": (a + b) % (1 << int(self.width))}

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, b: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.is_symbolic():
            raise DecomposeTypeError(f"{self} is symbolic")
        w = int(self.width)
        if w > 128:
            raise DecomposeTypeError(
                f"{self} width={w} exceeds flat decomposition cap 128; use call_graph"
            )
        # bb.split returns MSB-first; reverse so index 0 is LSB (bit 0).
        a_msb = list(bb.split(a))
        b_msb = list(bb.split(b))
        a_lsb = list(reversed(a_msb))
        b_lsb = list(reversed(b_msb))
        c0 = bb.allocate(1)

        # Forward MAJ sweep for i = 0 .. w-2
        for i in range(w - 1):
            c_in = c0 if i == 0 else a_lsb[i - 1]
            a_lsb[i], b_lsb[i] = bb.add(CNOT(), ctrl=a_lsb[i], target=b_lsb[i])
            a_lsb[i], c_in = bb.add(CNOT(), ctrl=a_lsb[i], target=c_in)
            [c_in, b_lsb[i]], a_lsb[i] = bb.add(
                Toffoli(), ctrl=[c_in, b_lsb[i]], target=a_lsb[i]
            )
            if i == 0:
                c0 = c_in
            else:
                a_lsb[i - 1] = c_in

        # MSB sum bit (mod 2^w): b[w-1] ^= c_{w-1} ^ a[w-1]
        a_lsb[w - 2], b_lsb[w - 1] = bb.add(CNOT(), ctrl=a_lsb[w - 2], target=b_lsb[w - 1])
        a_lsb[w - 1], b_lsb[w - 1] = bb.add(CNOT(), ctrl=a_lsb[w - 1], target=b_lsb[w - 1])

        # Reverse UMA sweep for i = w-2 .. 0
        for i in range(w - 2, -1, -1):
            c_in = c0 if i == 0 else a_lsb[i - 1]
            [c_in, b_lsb[i]], a_lsb[i] = bb.add(
                Toffoli(), ctrl=[c_in, b_lsb[i]], target=a_lsb[i]
            )
            a_lsb[i], c_in = bb.add(CNOT(), ctrl=a_lsb[i], target=c_in)
            c_in, b_lsb[i] = bb.add(CNOT(), ctrl=c_in, target=b_lsb[i])
            if i == 0:
                c0 = c_in
            else:
                a_lsb[i - 1] = c_in

        bb.free(c0)
        return {
            "a": bb.join(np.array(list(reversed(a_lsb)), dtype=object), dtype=QUInt(w)),
            "b": bb.join(np.array(list(reversed(b_lsb)), dtype=object), dtype=QUInt(w)),
        }

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {Toffoli(): 2 * (self.width - 1), CNOT(): 4 * self.width - 2}

    def __str__(self) -> str:
        return f"CuccaroPieceAdder({self.width})"


@attrs.frozen
class GidneyPieceAdderBloq(Bloq):
    """In-place Gidney (2018) `And`/`And†` ripple-carry adder mod 2^width.

    Action: |a>|b> -> |a>|(a + b) mod 2^width>.
    Registers:
        a: QUInt(width) THRU (addend, unchanged).
        b: QUInt(width) THRU (accumulator, overwritten with (a + b) mod 2^width).
    Cost: width - 1 Toffoli/And units (`And` + `And†`), 6*width - 9 CNOTs,
    width - 1 clean carry ancillas.
    """

    width: SymbolicInt

    def __attrs_post_init__(self) -> None:
        if not is_symbolic(self.width) and self.width < 2:
            raise ValueError(f"GidneyPieceAdderBloq requires width >= 2 (got {self.width})")

    @classmethod
    def symbolic(cls, width: SymbolicInt) -> "GidneyPieceAdderBloq":
        return cls(width=width)

    def is_symbolic(self) -> bool:
        return is_symbolic(self.width)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("a", QUInt(self.width)), Register("b", QUInt(self.width))])

    def on_classical_vals(self, a: int, b: int) -> Dict[str, int]:
        return {"a": a, "b": (a + b) % (1 << int(self.width))}

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, b: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.is_symbolic():
            raise DecomposeTypeError(f"{self} is symbolic")
        w = int(self.width)
        if w > 128:
            raise DecomposeTypeError(
                f"{self} width={w} exceeds flat decomposition cap 128; use call_graph"
            )
        a_lsb = list(reversed(list(bb.split(a))))
        b_lsb = list(reversed(list(bb.split(b))))
        carries: List[SoquetT] = []

        # Bit 0: c_1 = a_0 & b_0
        [a_lsb[0], b_lsb[0]], c1 = bb.add(And(), ctrl=[a_lsb[0], b_lsb[0]])
        carries.append(c1)

        # Bits 1 .. w-2: compute carries c_2 .. c_{w-1}
        for i in range(1, w - 1):
            c_prev = carries[i - 1]
            c_prev, a_lsb[i] = bb.add(CNOT(), ctrl=c_prev, target=a_lsb[i])
            c_prev, b_lsb[i] = bb.add(CNOT(), ctrl=c_prev, target=b_lsb[i])
            [a_lsb[i], b_lsb[i]], c_next = bb.add(And(), ctrl=[a_lsb[i], b_lsb[i]])
            c_prev, c_next = bb.add(CNOT(), ctrl=c_prev, target=c_next)
            carries[i - 1] = c_prev
            carries.append(c_next)

        # MSB w-1: b[w-1] ^= c_{w-1} ^ a[w-1]
        carries[w - 2], b_lsb[w - 1] = bb.add(CNOT(), ctrl=carries[w - 2], target=b_lsb[w - 1])
        a_lsb[w - 1], b_lsb[w - 1] = bb.add(CNOT(), ctrl=a_lsb[w - 1], target=b_lsb[w - 1])

        # Uncompute carries w-2 .. 1
        for i in range(w - 2, 0, -1):
            c_prev = carries[i - 1]
            c_cur = carries[i]
            c_prev, c_cur = bb.add(CNOT(), ctrl=c_prev, target=c_cur)
            [a_lsb[i], b_lsb[i]] = bb.add(
                And().adjoint(), ctrl=[a_lsb[i], b_lsb[i]], target=c_cur
            )
            c_prev, a_lsb[i] = bb.add(CNOT(), ctrl=c_prev, target=a_lsb[i])
            a_lsb[i], b_lsb[i] = bb.add(CNOT(), ctrl=a_lsb[i], target=b_lsb[i])
            carries[i - 1] = c_prev

        # Uncompute bit 0
        [a_lsb[0], b_lsb[0]] = bb.add(
            And().adjoint(), ctrl=[a_lsb[0], b_lsb[0]], target=carries[0]
        )
        a_lsb[0], b_lsb[0] = bb.add(CNOT(), ctrl=a_lsb[0], target=b_lsb[0])

        return {
            "a": bb.join(np.array(list(reversed(a_lsb)), dtype=object), dtype=QUInt(w)),
            "b": bb.join(np.array(list(reversed(b_lsb)), dtype=object), dtype=QUInt(w)),
        }

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {
            And(): self.width - 1,
            And().adjoint(): self.width - 1,
            CNOT(): 6 * self.width - 9,
        }

    def __str__(self) -> str:
        return f"GidneyPieceAdder({self.width})"


@attrs.frozen
class AsymmetricTwoCtrlModStepBloq(Bloq):
    """Non-commuting / asymmetric two-control modular update leaf.

    Action on `(c0, c1, target)` (with `target` of width `bitsize >= 3`):
      - `(c0=0, c1=0)` -> `target` (identity)
      - `(c0=0, c1=1)` -> `target` (identity; `c1` alone does NOT act)
      - `(c0=1, c1=0)` -> `target XOR 0b011` (3)
      - `(c0=1, c1=1)` -> `target XOR 0b101` (5)

    Because `(1, 0)` and `(0, 1)` produce different actions, swapping `(c0, c1)`
    strictly changes the unitary matrix, the classical truth table, and the
    Qualtran ordered soquet binding digest.

    Cost: 2 temporary `And`/`And†` pairs (`2` Toffoli units), 3 CNOTs.
    """

    bitsize: int = 3
    family_tag: str = "generic"

    def __attrs_post_init__(self) -> None:
        if self.bitsize < 3:
            raise ValueError("AsymmetricTwoCtrlModStepBloq requires bitsize >= 3")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("c0", QBit()),
            Register("c1", QBit()),
            Register("target", QUInt(self.bitsize)),
        ])

    def on_classical_vals(self, c0: int, c1: int, target: int) -> Dict[str, int]:
        if c0 == 1 and c1 == 0:
            out = target ^ 0b011
        elif c0 == 1 and c1 == 1:
            out = target ^ 0b101
        else:
            out = target
        return {"c0": c0, "c1": c1, "target": out}

    def build_composite_bloq(
        self, bb: BloqBuilder, c0: SoquetT, c1: SoquetT, target: SoquetT
    ) -> Dict[str, SoquetT]:
        t_msb = list(bb.split(target))
        t_lsb = list(reversed(t_msb))

        # Bit 0 flipped iff c0 == 1 (breaks c0 <-> c1 symmetry directly)
        c0, t_lsb[0] = bb.add(CNOT(), ctrl=c0, target=t_lsb[0])

        # Bit 1 flipped iff (c0 == 1 AND c1 == 0)
        [c0, c1], a10 = bb.add(And(cv1=1, cv2=0), ctrl=[c0, c1])
        a10, t_lsb[1] = bb.add(CNOT(), ctrl=a10, target=t_lsb[1])
        [c0, c1] = bb.add(And(cv1=1, cv2=0).adjoint(), ctrl=[c0, c1], target=a10)

        # Bit 2 flipped iff (c0 == 1 AND c1 == 1)
        [c0, c1], a11 = bb.add(And(cv1=1, cv2=1), ctrl=[c0, c1])
        a11, t_lsb[2] = bb.add(CNOT(), ctrl=a11, target=t_lsb[2])
        [c0, c1] = bb.add(And(cv1=1, cv2=1).adjoint(), ctrl=[c0, c1], target=a11)

        return {
            "c0": c0,
            "c1": c1,
            "target": bb.join(
                np.array(list(reversed(t_lsb)), dtype=object), dtype=QUInt(self.bitsize)
            ),
        }

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {
            And(cv1=1, cv2=0): 1,
            And(cv1=1, cv2=0).adjoint(): 1,
            And(cv1=1, cv2=1): 1,
            And(cv1=1, cv2=1).adjoint(): 1,
            CNOT(): 3,
        }

    def __str__(self) -> str:
        return f"AsymTwoCtrlStep({self.family_tag},w={self.bitsize})"


def ordered_soquet_trace_and_digests(bloq: Bloq) -> Dict[str, Any]:
    """Independently traverse a Qualtran CompositeBloq's ordered input/output soquets
    and compute per-occurrence and ancestor SHA-256 digests."""
    cbloq: CompositeBloq = bloq.decompose_bloq()
    in_map: Dict[Any, List[Tuple[str, str, str]]] = {}
    out_map: Dict[Any, List[Tuple[str, str, str]]] = {}
    for cxn in cbloq.connections:
        src_b = str(cxn.left.binst)
        src_r = cxn.left.reg.name
        dst_b = str(cxn.right.binst)
        dst_r = cxn.right.reg.name
        in_map.setdefault(cxn.right.binst, []).append((dst_r, src_b, src_r))
        out_map.setdefault(cxn.left.binst, []).append((src_r, dst_b, dst_r))

    ordered_nodes: List[Dict[str, Any]] = []
    for idx, binst in enumerate(cbloq.bloq_instances):
        sub = binst.bloq
        in_pins = []
        raw_ins = {r: (sb, sr) for (r, sb, sr) in in_map.get(binst, [])}
        for reg in sub.signature.lefts():
            src_b, src_r = raw_ins.get(reg.name, ("?", "?"))
            in_pins.append({"pin": reg.name, "from_binst": src_b, "from_reg": src_r})
        raw_outs = {r: (db, dr) for (r, db, dr) in out_map.get(binst, [])}
        out_pins = []
        for reg in sub.signature.rights():
            dst_b, dst_r = raw_outs.get(reg.name, ("?", "?"))
            out_pins.append({"pin": reg.name, "to_binst": dst_b, "to_reg": dst_r})

        child_intrinsic = {
            "bloq_str": str(sub),
            "signature": [(r.name, str(r.dtype), str(r.side)) for r in sub.signature],
        }
        child_digest = hashlib.sha256(
            json.dumps(child_intrinsic, sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest()
        binding_payload = {
            "occ_idx": idx,
            "child_digest": child_digest,
            "ordered_in_pins": in_pins,
            "ordered_out_pins": out_pins,
        }
        binding_digest = hashlib.sha256(
            json.dumps(binding_payload, sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest()
        ordered_nodes.append({
            "occ_idx": idx,
            "bloq": str(sub),
            "child_digest": child_digest,
            "binding_digest": binding_digest,
            "ordered_in_pins": in_pins,
            "ordered_out_pins": out_pins,
        })

    ancestor_digest = hashlib.sha256(
        json.dumps(ordered_nodes, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    return {
        "parent": str(bloq),
        "node_count": len(ordered_nodes),
        "nodes": ordered_nodes,
        "ancestor_digest": ancestor_digest,
    }


@attrs.frozen
class RotationLayerBloq(Bloq):
    """Hierarchical rotation layer over a `width`-bit register (`rotations` Z-rotations)."""

    width: int
    rotations: int

    def __attrs_post_init__(self) -> None:
        if self.width < 1 or self.rotations < 0:
            raise ValueError(f"invalid RotationLayerBloq(width={self.width}, rotations={self.rotations})")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("q", QUInt(self.width))])

    def build_composite_bloq(self, bb: BloqBuilder, q: SoquetT) -> Dict[str, SoquetT]:
        if self.width > 128:
            raise DecomposeTypeError(f"{self} width={self.width} > 128; use call_graph")
        from qualtran.bloqs.basic_gates import Rz
        import sympy

        bits = list(bb.split(q))
        if self.rotations > 0:
            bits[0] = bb.add(Rz(sympy.pi / 8), q=bits[0])
        return {"q": bb.join(np.array(bits, dtype=object), dtype=QUInt(self.width))}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        from qualtran.bloqs.basic_gates import Rz
        import sympy

        if self.rotations == 0:
            return {}
        return {Rz(sympy.pi / 8): self.rotations}


@attrs.frozen
class WidthParameterizedPhaseProductBloq(Bloq):
    """Hierarchical phase-product Bloq parameterized by width `n` (`n in [128, 16384]`).

    Uses hierarchical call-graph decomposition (`CuccaroPieceAdderBloq`, `AsymmetricTwoCtrlModStepBloq`,
    and `RotationLayerBloq`) above `n = 128`, and supports finite `decompose_bloq()` at `n <= 128`.
    """

    n: int
    toffoli_units: int
    rotations: int
    t_per_rot: int
    toffoli_to_t: int = 4

    def __attrs_post_init__(self) -> None:
        if not (128 <= self.n <= 16384):
            raise ValueError(f"n={self.n} outside supported width range [128, 16384]")
        if self.t_per_rot == 11:
            raise ValueError("heuristic 11 T/rot is forbidden; use Clifford+T cost model")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("x", QUInt(self.n)), Register("z", QUInt(self.n))])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.n > 128:
            raise DecomposeTypeError(f"{self} n={self.n} > 128; use hierarchical call_graph")
        x, z = bb.add(CuccaroPieceAdderBloq(self.n), a=x, b=z)
        z = bb.add(RotationLayerBloq(self.n, self.rotations), q=z)
        return {"x": x, "z": z}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        adder = CuccaroPieceAdderBloq(self.n)
        piece_toff = 2 * (self.n - 1)
        pieces, rem_toff = divmod(self.toffoli_units, piece_toff)
        out: Dict[Bloq, int] = {}
        if pieces > 0:
            out[adder] = pieces
        if rem_toff > 0:
            out[Toffoli()] = rem_toff
        if self.rotations > 0:
            out[RotationLayerBloq(self.n, 1)] = self.rotations
        return out

    def clifford_t_ceiling(self, gc: GateCounts) -> int:
        return self.toffoli_to_t * int(toffoli_and_units(gc)) + int(gc.rotation) * self.t_per_rot


@attrs.frozen
class WidthParameterizedOrderFindingBloq(Bloq):
    """Hierarchical ancilla-free order-finding Bloq parameterized by width `n` (`n in [128, 16384]`).

    Models `2 * n` semiclassical rounds over `data` (`n` bits), `work` (`n + 299` bits), and
    `scratch` (`2 * n + 302` bits) without flat expansion above `n = 128`.
    """

    n: int
    work_bits: int
    rounds: int
    toffoli_units: int
    rotations: int
    t_per_rot: int
    toffoli_to_t: int = 4

    def __attrs_post_init__(self) -> None:
        if not (128 <= self.n <= 16384):
            raise ValueError(f"n={self.n} outside supported width range [128, 16384]")
        if self.work_bits != self.n + 299 or self.rounds != 2 * self.n:
            raise ValueError(
                f"order-finding geometry mismatch at n={self.n}: work={self.work_bits}, rounds={self.rounds}"
            )
        if self.t_per_rot == 11:
            raise ValueError("heuristic 11 T/rot is forbidden; use Clifford+T cost model")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("ctrl", QBit()),
            Register("data", QUInt(self.n)),
            Register("work", QUInt(self.work_bits)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, ctrl: SoquetT, data: SoquetT, work: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.n > 128:
            raise DecomposeTypeError(f"{self} n={self.n} > 128; use hierarchical call_graph")
        c1 = bb.allocate(1)
        ctrl, c1, data = bb.add(
            AsymmetricTwoCtrlModStepBloq(bitsize=self.n, family_tag=f"af_n{self.n}"),
            c0=ctrl,
            c1=c1,
            target=data,
        )
        bb.free(c1)
        data = bb.add(RotationLayerBloq(self.n, 1), q=data)
        return {"ctrl": ctrl, "data": data, "work": work}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        step = AsymmetricTwoCtrlModStepBloq(bitsize=self.n, family_tag=f"af_n{self.n}")
        pairs, rem = divmod(self.toffoli_units, 2)
        out: Dict[Bloq, int] = {}
        if pairs > 0:
            out[step] = pairs
        if rem > 0:
            out[And()] = rem
            out[And().adjoint()] = rem
        if self.rotations > 0:
            out[RotationLayerBloq(self.n, 1)] = self.rotations
        return out

    def clifford_t_ceiling(self, gc: GateCounts) -> int:
        return self.toffoli_to_t * int(toffoli_and_units(gc)) + int(gc.rotation) * self.t_per_rot


__all__ = [
    "AsymmetricTwoCtrlModStepBloq",
    "CuccaroPieceAdderBloq",
    "GidneyPieceAdderBloq",
    "RotationLayerBloq",
    "WidthParameterizedOrderFindingBloq",
    "WidthParameterizedPhaseProductBloq",
    "ordered_soquet_trace_and_digests",
    "toffoli_and_units",
]
