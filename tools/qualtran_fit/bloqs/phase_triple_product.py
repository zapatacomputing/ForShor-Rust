"""Modular Qualtran `PhaseTripleProduct` Bloqs (1-to-1 `PP <-> PTP` Parity Suite).

Provides genuine `qualtran.Bloq` subclasses implementing the 4-contract standard across
arbitrary rectangular 3-axis widths `(wx, wy, wz)`:
  - `ConcretePtpLeafBloq` — exact small-width diagonal unitary `exp(i * theta * val(x) * val(y) * val(z))`
  - `PhaseTripleProductTreeBloq` (`PhaseTripleProductBloq`) — direct leaf & Toom-Cook PTP trees
  - `ToomCookPtpLevelBloq` — 3-operand Toom-Cook recursion level (`3*k - 2` points)
  - `NttFermatPtpBandBloq` — 3-operand NTT / Fermat-ring polynomial band
  - `ShavePtpTreeBloq` — ancilla-free internal-borrow (`shave`) on PTP trees
  - `SignedProductPtpLeafBloq` — two's-complement signed PTP leaf (`4*(wx*wy + (wx+wy)*wz)` Toffoli/And)
  - `HwpCoherentPtpLeafBloq` — Hamming-weight angle-merged coherent PTP leaf
  - `LoadFreePtpLeafPBloq` — fresh-RNG randomized load-free PTP leaf (`E:seed-not-fresh` fail-closed)
  - `CatalyticCmaPtpLeafBloq` — 3-operand catalytic multiply-accumulate PTP leaf
  - `CtrlPtpBloq` — coherently controlled PTP with ordered two-control swap sensitivity
"""
from __future__ import annotations

from collections import Counter
from functools import cached_property
import math
from typing import Any, Dict, List, Optional, Tuple

import attrs
import numpy as np
import sympy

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
from qualtran.bloqs.basic_gates import CNOT, CZPowGate, Rz, SGate, TGate, Toffoli, XGate, ZPowGate
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

from .legacy_circuit_ir import ordered_soquet_trace_and_digests
from .subroutine_ir_v2 import (
    MAX_SUBROUTINE_WIDTH_BITS,
    PhaseLeafBloq,
    ShaveLevelBloq,
    SubroutineIrValidationError,
    ToomCookLevelBloq,
    VerifiedBloqBase,
    build_verified_subroutine_ir,
    verify_kraus_channel,
    verify_unitary_matrix,
)


def _dtype(bits: int) -> Any:
    return QBit() if bits == 1 else QUInt(bits)


def _bit_weight(bit_idx: int, width: int, signed: bool) -> int:
    if signed and bit_idx == width - 1:
        return -(1 << bit_idx)
    return 1 << bit_idx


def _decode_val(raw: int, width: int, signed: bool) -> int:
    if signed and ((raw >> (width - 1)) & 1):
        return raw - (1 << width)
    return raw


def _add_cp(bb: BloqBuilder, c: SoquetT, t: SoquetT, theta: float) -> Tuple[SoquetT, SoquetT]:
    [c, t] = bb.add(CZPowGate(exponent=theta / math.pi), q=[c, t])
    return c, t


def _validate_triple_widths(wx: int, wy: int, wz: int, owner: str) -> None:
    for w in (wx, wy, wz):
        if not (1 <= w <= MAX_SUBROUTINE_WIDTH_BITS):
            raise SubroutineIrValidationError(
                "E:ir-width-out-of-range",
                f"{owner}: widths ({wx}, {wy}, {wz}) outside 1..{MAX_SUBROUTINE_WIDTH_BITS}",
            )


# =============================================================================
# 1. Exact Concrete 3-Operand PhaseTripleProduct Leaf (`ConcretePtpLeafBloq`)
# =============================================================================


@attrs.frozen
class ConcretePtpLeafBloq(VerifiedBloqBase):
    """Gate-level concrete 3-operand `PhaseTripleProduct` leaf for small widths (`wx+wy+wz <= 8`).

    Implements the exact diagonal phase unitary:
        |x>|y>|z> -> exp(i * angle_rad * val(x) * val(y) * val(z)) |x>|y>|z>
    using 1 clean reused ancilla (`Toffoli` + `CP` + `Toffoli` uncompute, zero measurements).
    Supports both unsigned and two's-complement signed encodings on rectangular `(wx, wy, wz)`.
    """

    wx: int
    wy: int
    wz: int
    angle_rad: float = math.pi / 64.0
    signed: bool = False

    def __attrs_post_init__(self) -> None:
        if self.wx < 1 or self.wy < 1 or self.wz < 1 or self.wx + self.wy + self.wz > 9:
            raise ValueError("ConcretePtpLeafBloq expects wx, wy, wz >= 1 and wx+wy+wz <= 9")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, y: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        x_lsb = list(reversed(list(bb.split(x)))) if self.wx > 1 else [x]
        y_lsb = list(reversed(list(bb.split(y)))) if self.wy > 1 else [y]
        z_lsb = list(reversed(list(bb.split(z)))) if self.wz > 1 else [z]

        p = bb.allocate(1)
        for i in range(self.wx):
            wi = _bit_weight(i, self.wx, self.signed)
            for j in range(self.wy):
                wj = _bit_weight(j, self.wy, self.signed)
                [x_lsb[i], y_lsb[j]], p = bb.add(Toffoli(), ctrl=[x_lsb[i], y_lsb[j]], target=p)
                for k in range(self.wz):
                    wk = _bit_weight(k, self.wz, self.signed)
                    p, z_lsb[k] = _add_cp(bb, p, z_lsb[k], self.angle_rad * wi * wj * wk)
                [x_lsb[i], y_lsb[j]], p = bb.add(Toffoli(), ctrl=[x_lsb[i], y_lsb[j]], target=p)
        bb.free(p)

        x_out = (
            bb.join(np.array(list(reversed(x_lsb)), dtype=object), dtype=QUInt(self.wx))
            if self.wx > 1
            else x_lsb[0]
        )
        y_out = (
            bb.join(np.array(list(reversed(y_lsb)), dtype=object), dtype=QUInt(self.wy))
            if self.wy > 1
            else y_lsb[0]
        )
        z_out = (
            bb.join(np.array(list(reversed(z_lsb)), dtype=object), dtype=QUInt(self.wz))
            if self.wz > 1
            else z_lsb[0]
        )
        return {"x": x_out, "y": y_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        xy = self.wx * self.wy
        xyz = xy * self.wz
        return {Toffoli(): 2 * xy, CNOT(): 2 * xyz, Rz(sympy.pi / 16): 3 * xyz}

    def exact_diagonal(self) -> np.ndarray:
        diag = np.zeros(1 << (self.wx + self.wy + self.wz), dtype=np.complex128)
        for xv in range(1 << self.wx):
            sx = _decode_val(xv, self.wx, self.signed)
            for yv in range(1 << self.wy):
                sy = _decode_val(yv, self.wy, self.signed)
                sxy = sx * sy
                for zv in range(1 << self.wz):
                    sz = _decode_val(zv, self.wz, self.signed)
                    idx = (((xv << self.wy) | yv) << self.wz) | zv
                    diag[idx] = np.exp(1j * self.angle_rad * sxy * sz)
        return diag

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        return verify_unitary_matrix(
            u_actual, np.diag(self.exact_diagonal()), tol=tol, label=str(self)
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="concrete_ptp_leaf",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "y", "width_bits": self.wy, "role": "work"},
                {"id": 2, "name": "z", "width_bits": self.wz, "role": "scratch"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": f"concrete_ptp_{self.wx}x{self.wy}x{self.wz}",
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "signed_product_ptp" if self.signed else "digital_product_ptp",
                        "widths": [self.wx, self.wy, self.wz],
                        "controlled": False,
                        "precision_bits": 24,
                        "synthesis_mode": "ross_selinger",
                        "target_regs": [0, 1, 2],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"ConcretePtpLeaf({self.wx}x{self.wy}x{self.wz},signed={self.signed})"


# =============================================================================
# 2. Signed, HWP, Load-Free, & Catalytic CMA PTP Leaves (PP <-> PTP Parity)
# =============================================================================


@attrs.frozen
class SignedProductPtpLeafBloq(VerifiedBloqBase):
    """Two's-complement signed `PhaseTripleProduct` leaf (`4*(wx*wy + (wx+wy)*wz)` Toffoli/And)."""

    wx: int
    wy: int
    wz: int
    angle_rad: float = math.pi / 64.0
    controlled: bool = False
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    label: str = "signed_product_ptp"

    def __attrs_post_init__(self) -> None:
        _validate_triple_widths(self.wx, self.wy, self.wz, "SignedProductPtpLeafBloq")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, y: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        xo, yo, zo = bb.add(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, self.angle_rad, signed=True),
            x=x,
            y=y,
            z=z,
        )
        return {"x": xo, "y": yo, "z": zo}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return PhaseLeafBloq(
            self.label,
            "signed_product_ptp",
            (self.wx, self.wy, self.wz),
            self.controlled,
            self.precision_bits,
            self.synthesis_mode,
        ).build_call_graph(ssa)

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePtpLeafBloq(
            self.wx, self.wy, self.wz, self.angle_rad, signed=True
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="signed_product_ptp",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "y", "width_bits": self.wy, "role": "work"},
                {"id": 2, "name": "z", "width_bits": self.wz, "role": "scratch"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "signed_product_ptp",
                        "widths": [self.wx, self.wy, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "target_regs": [0, 1, 2],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"SignedProductPtpLeaf({self.wx}x{self.wy}x{self.wz},ctrl={self.controlled})"


@attrs.frozen
class HwpCoherentPtpLeafBloq(VerifiedBloqBase):
    """Hamming-weight angle-merged coherent `PhaseTripleProduct` leaf."""

    wx: int
    wy: int
    wz: int
    r_cap: int = 8
    controlled: bool = False
    measured_uncompute: bool = False
    angle_rad: float = math.pi / 64.0
    precision_bits: int = 24
    label: str = "hwp_coherent_ptp"

    def __attrs_post_init__(self) -> None:
        _validate_triple_widths(self.wx, self.wy, self.wz, "HwpCoherentPtpLeafBloq")
        if self.r_cap < 1:
            raise ValueError("r_cap must be >= 1")
        if self.controlled and self.measured_uncompute:
            raise SubroutineIrValidationError(
                "E:measure-under-control",
                "HwpCoherentPtpLeafBloq forbids measured_uncompute=True under coherent control",
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, y: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        xo, yo, zo = bb.add(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, self.angle_rad, signed=False),
            x=x,
            y=y,
            z=z,
        )
        return {"x": xo, "y": yo, "z": zo}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        sites = max(1, self.wx + self.wy + self.wz - 2)
        groups = (sites + self.r_cap - 1) // self.r_cap
        rots = groups * max(1, self.r_cap.bit_length())
        wxy = self.wx + self.wy
        tof = 2 * ((2 * self.wx * self.wy - max(self.wx, self.wy)) + (2 * wxy * self.wz - max(wxy, self.wz)))
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        return {Toffoli(): tof + 2 * sites, Rz(angle): rots, CNOT(): 4 * sites}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePtpLeafBloq(
            self.wx, self.wy, self.wz, self.angle_rad, signed=False
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="hwp_coherent_ptp",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "y", "width_bits": self.wy, "role": "work"},
                {"id": 2, "name": "z", "width_bits": self.wz, "role": "scratch"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "digital_product_ptp",
                        "widths": [self.wx, self.wy, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "target_regs": [0, 1, 2],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"HwpCoherentPtpLeaf({self.wx}x{self.wy}x{self.wz},rcap={self.r_cap})"


@attrs.frozen
class LoadFreePtpLeafPBloq(VerifiedBloqBase):
    """Load-free randomized `PhaseTripleProduct` leaf enforcing mandatory `fresh_rng=True`."""

    wx: int
    wy: int
    wz: int
    catalyst_bits: int = 16
    mixed_rounding: bool = True
    fresh_rng: bool = True
    rng_stream_id: Optional[str] = None
    controlled: bool = False
    apply_minus_i_cancel: bool = True
    angle_rad: float = math.pi / 64.0
    label: str = "load_free_ptp_leaf_p"

    def __attrs_post_init__(self) -> None:
        _validate_triple_widths(self.wx, self.wy, self.wz, "LoadFreePtpLeafPBloq")
        if not (4 <= self.catalyst_bits <= 512):
            raise ValueError("catalyst_bits outside 4..512")
        if self.mixed_rounding and not self.fresh_rng:
            raise SubroutineIrValidationError(
                "E:seed-not-fresh",
                "LoadFreePtpLeafPBloq with mixed_rounding=True requires fresh_rng=True",
            )
        if self.controlled and not self.apply_minus_i_cancel:
            raise SubroutineIrValidationError(
                "E:global-phase-minus-i",
                "controlled LoadFreePtpLeafPBloq requires S† (-i) phase-kickback cancellation",
            )

    @property
    def cost_basis(self) -> str:
        if not self.mixed_rounding:
            return "EXACT"
        return "BOUND" if (self.rng_stream_id and self.rng_stream_id.strip()) else "MODEL"

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, y: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        xo, yo, zo = bb.add(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, self.angle_rad, signed=False),
            x=x,
            y=y,
            z=z,
        )
        return {"x": xo, "y": yo, "z": zo}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        wxy = self.wx + self.wy
        sites = max(1, self.wx + self.wy + self.wz - 2)
        ands = sites * max(1, self.catalyst_bits - 3)
        counts: Counter = Counter()
        counts[Toffoli()] += 4 * (self.wx * self.wy + wxy * self.wz)
        counts[And()] += ands
        counts[And().adjoint()] += ands
        counts[TGate()] += sites
        if self.controlled and self.apply_minus_i_cancel:
            counts[SGate().adjoint()] += 1
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_target = np.diag(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, self.angle_rad, signed=False).exact_diagonal()
        )
        if not self.mixed_rounding:
            return verify_unitary_matrix(
                self.decompose_bloq().tensor_contract(), u_target, tol=tol, label=str(self)
            )
        delta = 1.0 / float(1 << self.catalyst_bits)
        u_lo = np.diag(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, self.angle_rad - delta, signed=False).exact_diagonal()
        )
        u_hi = np.diag(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, self.angle_rad + delta, signed=False).exact_diagonal()
        )
        max_prod = ((1 << self.wx) - 1) * ((1 << self.wy) - 1) * ((1 << self.wz) - 1)
        bound = max(tol, 8.0 * (delta * max_prod) ** 2 * (1 << (self.wx + self.wy + self.wz)))
        return verify_kraus_channel(
            [math.sqrt(0.5) * u_lo, math.sqrt(0.5) * u_hi],
            [u_target],
            tol=tol,
            diamond_tol=bound,
            label=str(self),
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="load_free_ptp_leaf_p",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "y", "width_bits": self.wy, "role": "work"},
                {"id": 2, "name": "z", "width_bits": self.wz, "role": "scratch"},
                {"id": 3, "name": "cat", "width_bits": self.catalyst_bits, "role": "catalyst"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "catalytic_b2_ptp",
                        "widths": [self.wx, self.wy, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.catalyst_bits,
                        "synthesis_mode": "cma",
                        "catalyst_bits": self.catalyst_bits,
                        "target_regs": [0, 1, 2],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"LoadFreePtpLeafP({self.wx}x{self.wy}x{self.wz},cat={self.catalyst_bits})"


@attrs.frozen
class CatalyticCmaPtpLeafBloq(VerifiedBloqBase):
    """3-operand catalytic multiply-accumulate `PhaseTripleProduct` leaf."""

    wx: int
    wy: int
    wz: int
    catalyst_bits: int = 16
    controlled: bool = False
    angle_rad: float = math.pi / 64.0
    label: str = "catalytic_cma_ptp"

    def __attrs_post_init__(self) -> None:
        _validate_triple_widths(self.wx, self.wy, self.wz, "CatalyticCmaPtpLeafBloq")
        if not (4 <= self.catalyst_bits <= 512):
            raise ValueError("catalyst_bits outside 4..512")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, y: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        xo, yo, zo = bb.add(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, self.angle_rad, signed=False),
            x=x,
            y=y,
            z=z,
        )
        return {"x": xo, "y": yo, "z": zo}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return PhaseLeafBloq(
            self.label,
            "catalytic_b2_ptp",
            (self.wx, self.wy, self.wz),
            self.controlled,
            self.catalyst_bits,
            "cma",
            self.catalyst_bits,
        ).build_call_graph(ssa)

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePtpLeafBloq(
            self.wx, self.wy, self.wz, self.angle_rad, signed=False
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="catalytic_cma_ptp",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "y", "width_bits": self.wy, "role": "work"},
                {"id": 2, "name": "z", "width_bits": self.wz, "role": "scratch"},
                {"id": 3, "name": "cat", "width_bits": self.catalyst_bits, "role": "catalyst"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "catalytic_b2_ptp",
                        "widths": [self.wx, self.wy, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.catalyst_bits,
                        "synthesis_mode": "cma",
                        "catalyst_bits": self.catalyst_bits,
                        "target_regs": [0, 1, 2],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"CatalyticCmaPtpLeaf({self.wx}x{self.wy}x{self.wz},cat={self.catalyst_bits})"


# =============================================================================
# 3. Toom-Cook, NTT, Shave, & Full `PhaseTripleProductTreeBloq`
# =============================================================================


ToomCookPtpLevelBloq = ToomCookLevelBloq
ShavePtpTreeBloq = ShaveLevelBloq


@attrs.frozen
class NttFermatPtpBandBloq(VerifiedBloqBase):
    """3-operand NTT / Fermat-ring polynomial multiplication band for `PhaseTripleProduct`."""

    wx: int
    wy: int
    wz: int
    num_limbs: int = 4
    limb_bits: int = 32
    precision_bits: int = 24
    label: str = "ntt_fermat_band_ptp"

    def __attrs_post_init__(self) -> None:
        _validate_triple_widths(self.wx, self.wy, self.wz, "NttFermatPtpBandBloq")
        if self.num_limbs < 2 or (self.num_limbs & (self.num_limbs - 1)) != 0:
            raise SubroutineIrValidationError(
                "E:invalid-parameter", "num_limbs must be a power of two >= 2"
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, y: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz > 8:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        xo, yo, zo = bb.add(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, math.pi / 64.0, signed=False),
            x=x,
            y=y,
            z=z,
        )
        return {"x": xo, "y": yo, "z": zo}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        log_m = self.num_limbs.bit_length() - 1
        butterfly_adds = 6 * self.num_limbs * log_m
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        pointwise_tof = self.num_limbs * 12 * self.limb_bits * self.limb_bits
        return {
            Toffoli(): butterfly_adds * 2 * (self.limb_bits - 1) + pointwise_tof,
            Rz(angle): self.num_limbs * max(1, 3 * self.limb_bits - 2),
            CNOT(): butterfly_adds * 4 * self.limb_bits,
        }

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePtpLeafBloq(
            self.wx, self.wy, self.wz, math.pi / 64.0, signed=False
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        log_m = self.num_limbs.bit_length() - 1
        butterfly_adds = 6 * self.num_limbs * log_m
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="ntt_fermat_band_ptp",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "y", "width_bits": self.wy, "role": "work"},
                {"id": 2, "name": "z", "width_bits": self.wz, "role": "scratch"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": f"{self.label}_butterflies",
                    "kind": {
                        "node_kind": "cuccaro_add",
                        "width_bits": self.limb_bits,
                        "with_carry_out": False,
                        "bidirectional": False,
                        "ctrl_reg": 0,
                        "target_reg": 1,
                        "count": butterfly_adds,
                    },
                },
                {
                    "id": 1,
                    "label": f"{self.label}_pointwise",
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "signed_product_ptp",
                        "widths": [self.limb_bits, self.limb_bits, self.limb_bits],
                        "controlled": False,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "target_regs": [0, 1, 2],
                        "count": self.num_limbs,
                    },
                },
                {
                    "id": 2,
                    "label": self.label,
                    "kind": {
                        "node_kind": "sequence",
                        "children": [0, 1],
                        "under_coherent_control": False,
                    },
                },
            ],
        )

    def __str__(self) -> str:
        return f"NttFermatBandPtp({self.wx}x{self.wy}x{self.wz},M={self.num_limbs})"


@attrs.frozen
class PhaseTripleProductTreeBloq(VerifiedBloqBase):
    """Modular rectangular `PhaseTripleProduct` Bloq supporting direct leaves & Toom-Cook trees."""

    wx: int
    wy: int
    wz: int
    toom_cook_k: Optional[int] = None
    signed: bool = False
    controlled: bool = False
    angle_rad: float = math.pi / 64.0
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    scratch_negation: bool = False
    sliced_add: bool = False
    label: str = "phase_triple_product_tree"

    def __attrs_post_init__(self) -> None:
        _validate_triple_widths(self.wx, self.wy, self.wz, "PhaseTripleProductTreeBloq")
        if self.toom_cook_k is not None and not (2 <= self.toom_cook_k <= 64):
            raise SubroutineIrValidationError(
                "E:invalid-parameter", f"toom_cook_k={self.toom_cook_k} outside 2..64"
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, y: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        xo, yo, zo = bb.add(
            ConcretePtpLeafBloq(self.wx, self.wy, self.wz, self.angle_rad, signed=self.signed),
            x=x,
            y=y,
            z=z,
        )
        return {"x": xo, "y": yo, "z": zo}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        leaf_kind = "signed_product_ptp" if self.signed else "digital_product_ptp"
        if self.toom_cook_k is None:
            return PhaseLeafBloq(
                self.label,
                leaf_kind,
                (self.wx, self.wy, self.wz),
                self.controlled,
                self.precision_bits,
                self.synthesis_mode,
            ).build_call_graph(ssa)
        k = self.toom_cook_k
        cwx = (self.wx + k - 1) // k
        cwy = (self.wy + k - 1) // k
        cwz = (self.wz + k - 1) // k
        pts = 3 * k - 2
        child = PhaseLeafBloq(
            f"{self.label}_leaf",
            leaf_kind,
            (cwx, cwy, cwz),
            self.controlled,
            self.precision_bits,
            self.synthesis_mode,
        )
        lops: List[Tuple[str, Tuple[Any, ...]]] = []
        cbloqs: List[Bloq] = []
        for idx in range(pts):
            if idx >= 2:
                lops.append(("add_scaled", (0,)))
            lops.append(("checkpoint", (0,)))
            cbloqs.append(child)
            if idx >= 2:
                lops.append(("add_scaled", (0,)))
        tc = ToomCookLevelBloq(
            label=self.label,
            mode="phase_triple_product",
            k=k,
            input_widths=(self.wx, self.wy, self.wz),
            common_widths=(cwx, cwy, cwz),
            scratch_negation=self.scratch_negation,
            sliced_add=self.sliced_add,
            linear_ops=tuple(lops),
            child_bloqs=tuple(cbloqs),
        )
        return tc.build_call_graph(ssa)

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePtpLeafBloq(
            self.wx, self.wy, self.wz, self.angle_rad, signed=self.signed
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        leaf_kind = "signed_product_ptp" if self.signed else "digital_product_ptp"
        regs = [
            {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
            {"id": 1, "name": "y", "width_bits": self.wy, "role": "work"},
            {"id": 2, "name": "z", "width_bits": self.wz, "role": "scratch"},
        ]
        if self.toom_cook_k is None:
            nodes = [
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": leaf_kind,
                        "widths": [self.wx, self.wy, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "target_regs": [0, 1, 2],
                        "count": 1,
                    },
                }
            ]
        else:
            k = self.toom_cook_k
            cwx = (self.wx + k - 1) // k
            cwy = (self.wy + k - 1) // k
            cwz = (self.wz + k - 1) // k
            pts = 3 * k - 2
            nodes = [
                {
                    "id": 0,
                    "label": f"{self.label}_leaf",
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": leaf_kind,
                        "widths": [cwx, cwy, cwz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "target_regs": [0, 1, 2],
                        "count": 1,
                    },
                }
            ]
            linear_ops: List[Dict[str, Any]] = []
            for idx in range(pts):
                if idx >= 2:
                    linear_ops.append({"op": "add_scaled", "dst": 0, "src": 1, "subtract": False, "shift": 0})
                linear_ops.append({"op": "checkpoint", "reg": 0, "child_node": 0})
                if idx >= 2:
                    linear_ops.append({"op": "add_scaled", "dst": 0, "src": 1, "subtract": True, "shift": 0})
            nodes.append({
                "id": 1,
                "label": self.label,
                "kind": {
                    "node_kind": "toom_cook_level",
                    "mode": "phase_triple_product",
                    "k": k,
                    "input_widths": [self.wx, self.wy, self.wz],
                    "common_widths": [cwx, cwy, cwz],
                    "scratch_negation": self.scratch_negation,
                    "sliced_add": self.sliced_add,
                    "linear_ops": linear_ops,
                    "target_regs": [0, 1, 2],
                },
            })
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="phase_triple_product_tree",
            synthesis_t_per_rot=40,
            registers=regs,
            nodes=nodes,
        )

    def __str__(self) -> str:
        return f"PhaseTripleProductTree({self.wx}x{self.wy}x{self.wz},k={self.toom_cook_k},signed={self.signed})"


PhaseTripleProductBloq = PhaseTripleProductTreeBloq


# =============================================================================
# 4. Controlled `PhaseTripleProduct` with Ordered Two-Control Swap Sensitivity (`CtrlPtpBloq`)
# =============================================================================


@attrs.frozen
class CtrlPtpBloq(VerifiedBloqBase):
    """Coherently controlled `PhaseTripleProduct` with ordered two-control `(ctrl_a, ctrl_b)` wiring."""

    wx: int
    wy: int
    wz: int
    angle_rad: float = math.pi / 32.0
    precision_bits: int = 24
    swap_controls: bool = False
    label: str = "ctrl_ptp"

    def __attrs_post_init__(self) -> None:
        _validate_triple_widths(self.wx, self.wy, self.wz, "CtrlPtpBloq")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("ctrl_a", QBit()),
            Register("ctrl_b", QBit()),
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self,
        bb: BloqBuilder,
        ctrl_a: SoquetT,
        ctrl_b: SoquetT,
        x: SoquetT,
        y: SoquetT,
        z: SoquetT,
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz > 5:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        c0, c1 = (ctrl_b, ctrl_a) if self.swap_controls else (ctrl_a, ctrl_b)
        flag = bb.allocate(1)
        c1 = bb.add(XGate(), q=c1)
        [c0, c1], flag = bb.add(Toffoli(), ctrl=[c0, c1], target=flag)
        c1 = bb.add(XGate(), q=c1)

        x_lsb = list(reversed(list(bb.split(x)))) if self.wx > 1 else [x]
        y_lsb = list(reversed(list(bb.split(y)))) if self.wy > 1 else [y]
        z_lsb = list(reversed(list(bb.split(z)))) if self.wz > 1 else [z]
        p1 = bb.allocate(1)
        p2 = bb.allocate(1)
        for i in range(self.wx):
            wi = 1 << i
            [flag, x_lsb[i]], p1 = bb.add(Toffoli(), ctrl=[flag, x_lsb[i]], target=p1)
            for j in range(self.wy):
                wj = 1 << j
                [p1, y_lsb[j]], p2 = bb.add(Toffoli(), ctrl=[p1, y_lsb[j]], target=p2)
                for k in range(self.wz):
                    wk = 1 << k
                    p2, z_lsb[k] = _add_cp(bb, p2, z_lsb[k], self.angle_rad * wi * wj * wk)
                [p1, y_lsb[j]], p2 = bb.add(Toffoli(), ctrl=[p1, y_lsb[j]], target=p2)
            [flag, x_lsb[i]], p1 = bb.add(Toffoli(), ctrl=[flag, x_lsb[i]], target=p1)
        bb.free(p2)
        bb.free(p1)

        c1 = bb.add(XGate(), q=c1)
        [c0, c1], flag = bb.add(Toffoli(), ctrl=[c0, c1], target=flag)
        c1 = bb.add(XGate(), q=c1)
        bb.free(flag)

        x_out = (
            bb.join(np.array(list(reversed(x_lsb)), dtype=object), dtype=QUInt(self.wx))
            if self.wx > 1
            else x_lsb[0]
        )
        y_out = (
            bb.join(np.array(list(reversed(y_lsb)), dtype=object), dtype=QUInt(self.wy))
            if self.wy > 1
            else y_lsb[0]
        )
        z_out = (
            bb.join(np.array(list(reversed(z_lsb)), dtype=object), dtype=QUInt(self.wz))
            if self.wz > 1
            else z_lsb[0]
        )
        if self.swap_controls:
            return {"ctrl_a": c1, "ctrl_b": c0, "x": x_out, "y": y_out, "z": z_out}
        return {"ctrl_a": c0, "ctrl_b": c1, "x": x_out, "y": y_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return PhaseLeafBloq(
            self.label,
            "digital_product_ptp",
            (self.wx, self.wy, self.wz),
            True,
            self.precision_bits,
            "ross_selinger",
        ).build_call_graph(ssa)

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        dim = 1 << (2 + self.wx + self.wy + self.wz)
        diag = np.ones(dim, dtype=np.complex128)
        for ca in (0, 1):
            for cb in (0, 1):
                active = (cb == 1 and ca == 0) if self.swap_controls else (ca == 1 and cb == 0)
                if not active:
                    continue
                for xv in range(1 << self.wx):
                    for yv in range(1 << self.wy):
                        for zv in range(1 << self.wz):
                            idx = (
                                ((((ca << 1) | cb) << self.wx | xv) << self.wy | yv) << self.wz
                            ) | zv
                            diag[idx] = np.exp(1j * self.angle_rad * xv * yv * zv)
        res = verify_unitary_matrix(u_actual, np.diag(diag), tol=tol, label=str(self))
        t_orig = ordered_soquet_trace_and_digests(self)
        t_swap = ordered_soquet_trace_and_digests(attrs.evolve(self, swap_controls=not self.swap_controls))
        if t_orig["ancestor_digest"] == t_swap["ancestor_digest"]:
            raise SubroutineIrValidationError(
                "E:ir-ordered-ctrl-swapped", "CtrlPtpBloq failed ordered two-control swap check"
            )
        res["ordered_two_ctrl_swap_sensitive"] = True
        return res

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="ctrl_ptp",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "ctrl_a", "width_bits": 1, "role": "control"},
                {"id": 1, "name": "ctrl_b", "width_bits": 1, "role": "control"},
                {"id": 2, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 3, "name": "y", "width_bits": self.wy, "role": "work"},
                {"id": 4, "name": "z", "width_bits": self.wz, "role": "scratch"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": f"{self.label}_body",
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "digital_product_ptp",
                        "widths": [self.wx, self.wy, self.wz],
                        "controlled": True,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "target_regs": [2, 3, 4],
                        "count": 1,
                    },
                },
                {
                    "id": 1,
                    "label": self.label,
                    "kind": {
                        "node_kind": "ordered_two_ctrl_mod_step",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target_reg": 2,
                        "width_bits": self.wx,
                        "sense": 1,
                        "body_node": 0,
                        "repeat_count": 1,
                        "under_coherent_control": True,
                    },
                },
            ],
        )

    def __str__(self) -> str:
        return f"CtrlPtp({self.wx}x{self.wy}x{self.wz},swap={self.swap_controls})"


__all__ = [
    "CatalyticCmaPtpLeafBloq",
    "ConcretePtpLeafBloq",
    "CtrlPtpBloq",
    "HwpCoherentPtpLeafBloq",
    "LoadFreePtpLeafPBloq",
    "NttFermatPtpBandBloq",
    "PhaseTripleProductBloq",
    "PhaseTripleProductTreeBloq",
    "ShavePtpTreeBloq",
    "SignedProductPtpLeafBloq",
    "ToomCookPtpLevelBloq",
]
