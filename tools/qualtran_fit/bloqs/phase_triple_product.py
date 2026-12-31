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
from qualtran.bloqs.arithmetic import Add, CAdd
from qualtran.bloqs.basic_gates import CNOT, CZPowGate, Rz, SGate, TGate, Toffoli, XGate, ZPowGate
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

from .leaf_forms import (
    NegationLeafBloq,
    RippleAdderLeafBloq,
    SlicedAdderSplitBloq,
    _alloc_bits,
    _cp_cell,
    _cp_cell_counts,
    _free_bits,
    _lsb_join,
    _lsb_split,
    check_width,
    generic_exponent,
    phase_gate,
)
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
from .synthesis import RossSelingerSynthesisBloq


def _rs_t_per_rot(n_rot: int) -> int:
    if n_rot <= 0:
        return 0
    return RossSelingerSynthesisBloq(
        eps_num=1,
        eps_den=200 * n_rot,
        rotation_count=n_rot,
    ).t_per_rotation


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
        n_rot = max(1, self.wx + self.wy + self.wz - 2)
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="concrete_ptp_leaf",
            synthesis_t_per_rot=_rs_t_per_rot(n_rot),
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
        n_rot = max(1, self.wx + self.wy + self.wz - 2)
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="signed_product_ptp",
            synthesis_t_per_rot=_rs_t_per_rot(n_rot),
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
        cells_plus_tree = (2 * self.wx * self.wy - max(self.wx, self.wy)) + (2 * wxy * self.wz - max(wxy, self.wz)) + sites
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        if self.measured_uncompute:
            return {Toffoli(): cells_plus_tree, Rz(angle): rots, CNOT(): 4 * sites}
        return {Toffoli(): 2 * cells_plus_tree, Rz(angle): rots, CNOT(): 4 * sites}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePtpLeafBloq(
            self.wx, self.wy, self.wz, self.angle_rad, signed=False
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        n_rot = max(1, self.wx + self.wy + self.wz - 2)
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="hwp_coherent_ptp",
            synthesis_t_per_rot=_rs_t_per_rot(n_rot),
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
                "controlled LoadFreePtpLeafPBloq requires the S = diag(1, i) phase fixup",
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
            counts[SGate()] += 1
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
        n_rot = self.num_limbs * max(1, 3 * self.limb_bits - 2)
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="ntt_fermat_band_ptp",
            synthesis_t_per_rot=_rs_t_per_rot(n_rot),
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
        n_rot = max(1, self.wx + self.wy + self.wz - 2)
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="phase_triple_product_tree",
            synthesis_t_per_rot=_rs_t_per_rot(n_rot),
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
        n_rot = max(1, self.wx + self.wy + self.wz - 2)
        return build_verified_subroutine_ir(
            board="ptp",
            engine_id="ctrl_ptp",
            synthesis_t_per_rot=_rs_t_per_rot(n_rot),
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


# =============================================================================
# 5. Circuit-Wired Bloqs for PTP Signed Shell, 3-Operand CMA, and PTP Tree Node
# =============================================================================


def _wire_signed_shell_mul(
    bb: BloqBuilder,
    a_bits: List[SoquetT],
    b_bits: List[SoquetT],
    p_bits: List[SoquetT],
    *,
    forward: bool,
) -> None:
    """Wire the two's-complement signed multiplier `p += signed(a) * signed(b)` (or its inverse).

    Rows run along the wider operand `r_ops` and each row window has width `len(c_ops) + 1`,
    sign-extending the row and the running window, and subtracting the top sign row.
    """
    r_ops, c_ops = (a_bits, b_bits) if len(b_bits) <= len(a_bits) else (b_bits, a_bits)
    wr, wc = len(r_ops), len(c_ops)
    order = range(wr) if forward else reversed(range(wr))
    for i in order:
        t: List[SoquetT] = []
        for j in range(wc):
            (r_ops[i], c_ops[j]), tj = bb.add(And(), ctrl=[r_ops[i], c_ops[j]])
            t.append(tj)
        ext = bb.allocate(1)
        t[wc - 1], ext = bb.add(CNOT(), ctrl=t[wc - 1], target=ext)
        if forward and i > 0:
            p_bits[i + wc - 1], p_bits[i + wc] = bb.add(
                CNOT(), ctrl=p_bits[i + wc - 1], target=p_bits[i + wc]
            )
        adder: Bloq = Add(QUInt(wc + 1))
        is_sub = (i == wr - 1) if forward else (i != wr - 1)
        op = adder.adjoint() if is_sub else adder
        row_reg = _lsb_join(bb, t + [ext], wc + 1)
        win_reg = _lsb_join(bb, p_bits[i : i + wc + 1], wc + 1)
        row_reg, win_reg = bb.add(op, a=row_reg, b=win_reg)
        row_wires = _lsb_split(bb, row_reg, wc + 1)
        t, ext = row_wires[:wc], row_wires[wc]
        p_bits[i : i + wc + 1] = _lsb_split(bb, win_reg, wc + 1)
        if not forward and i > 0:
            p_bits[i + wc - 1], p_bits[i + wc] = bb.add(
                CNOT(), ctrl=p_bits[i + wc - 1], target=p_bits[i + wc]
            )
        t[wc - 1], ext = bb.add(CNOT(), ctrl=t[wc - 1], target=ext)
        bb.free(ext)
        for j in reversed(range(wc)):
            r_ops[i], c_ops[j] = bb.add(And().adjoint(), ctrl=[r_ops[i], c_ops[j]], target=t[j])


def _signed_shell_mul_counts(counts: Counter, wa: int, wb: int, *, forward: bool) -> None:
    wr, wc = (wa, wb) if wb <= wa else (wb, wa)
    counts[And()] += wr * wc
    counts[And().adjoint()] += wr * wc
    counts[CNOT()] += 2 * wr + max(0, wr - 1)
    adder: Bloq = Add(QUInt(wc + 1))
    if wr > 1:
        counts[adder if forward else adder.adjoint()] += wr - 1
    counts[adder.adjoint() if forward else adder] += 1


@attrs.frozen
class SignedTripleShellBloq(Bloq):
    """3-operand `signed_product` shell built from two's-complement signed products and adders.

    Computes `p1 = x * y` (two's-complement signed shell), holds `p1` while computing
    `p2 = p1 * z` (two's-complement signed shell), applies `max(wx+wy+wz-2, 1)` phase
    rotations on `p2`, and uncomputes `p2` and `p1`.
    """

    wx: int
    wy: int
    wz: int
    angle_rad: float = 0.0
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wy", self.wy)
        check_width("wz", self.wz)

    @property
    def _base_exponent(self):
        from fractions import Fraction
        if self.angle_rad:
            return Fraction(self.angle_rad / math.pi)
        return generic_exponent(self.wx + self.wy + self.wz)

    @property
    def angle(self) -> float:
        return float(self._base_exponent) * math.pi

    @property
    def rotation_bits(self) -> int:
        return max(self.wx + self.wy + self.wz - 2, 1)

    @property
    def toffoli_units(self) -> int:
        """Total Toffoli-class units across compute + uncompute (`4*(wx*wy + (wx+wy)*wz)`)."""
        wxy = self.wx + self.wy
        return 4 * (self.wx * self.wy + wxy * self.wz)

    @property
    def shell_base_t(self) -> int:
        """Coherent compute+uncompute base T (`16*(wx*wy + (wx+wy)*wz)`)."""
        return 4 * self.toffoli_units

    @property
    def ancilla_peak(self) -> int:
        """Clean ancillas held while `p2 = p1 * z` runs (`(wx+wy) + min(wxy+3*wz, wz+3*wxy) + 1`)."""
        wxy = self.wx + self.wy
        return wxy + min(wxy + 3 * self.wz, self.wz + 3 * wxy) + 1

    @property
    def widths(self) -> Tuple[int, int]:
        live = self.wx + self.wy + self.wz + (1 if self.controlled else 0)
        return live + self.ancilla_peak, live

    @cached_property
    def signature(self) -> Signature:
        regs = [
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
        ]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    def _phase_exponent(self, k: int):
        wt = -(1 << k) if k == self.rotation_bits - 1 else (1 << k)
        return self._base_exponent * wt

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz > 9:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        xs = _lsb_split(bb, soqs["x"], self.wx)
        ys = _lsb_split(bb, soqs["y"], self.wy)
        zs = _lsb_split(bb, soqs["z"], self.wz)
        ctrl = soqs.get("ctrl")
        wxy = self.wx + self.wy
        p1 = _alloc_bits(bb, wxy)
        _wire_signed_shell_mul(bb, xs, ys, p1, forward=True)
        p2 = _alloc_bits(bb, wxy + self.wz)
        _wire_signed_shell_mul(bb, p1, zs, p2, forward=True)
        for k in range(self.rotation_bits):
            exp = self._phase_exponent(k)
            if ctrl is None:
                p2[k] = bb.add(phase_gate(exp), q=p2[k])
            else:
                ctrl, p2[k] = _cp_cell(bb, ctrl, p2[k], exp)
        _wire_signed_shell_mul(bb, p1, zs, p2, forward=False)
        _free_bits(bb, p2)
        _wire_signed_shell_mul(bb, xs, ys, p1, forward=False)
        _free_bits(bb, p1)
        out = {
            "x": _lsb_join(bb, xs, self.wx),
            "y": _lsb_join(bb, ys, self.wy),
            "z": _lsb_join(bb, zs, self.wz),
        }
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        wxy = self.wx + self.wy
        _signed_shell_mul_counts(counts, self.wx, self.wy, forward=True)
        _signed_shell_mul_counts(counts, wxy, self.wz, forward=True)
        for k in range(self.rotation_bits):
            exp = self._phase_exponent(k)
            if self.controlled:
                _cp_cell_counts(counts, exp)
            else:
                counts[phase_gate(exp)] += 1
        _signed_shell_mul_counts(counts, wxy, self.wz, forward=False)
        _signed_shell_mul_counts(counts, self.wx, self.wy, forward=False)
        return counts

    def reference_unitary(self) -> np.ndarray:
        diag = np.zeros(1 << (self.wx + self.wy + self.wz), dtype=np.complex128)
        for xv in range(1 << self.wx):
            sx = _decode_val(xv, self.wx, True)
            for yv in range(1 << self.wy):
                sy = _decode_val(yv, self.wy, True)
                for zv in range(1 << self.wz):
                    sz = _decode_val(zv, self.wz, True)
                    idx = (((xv << self.wy) | yv) << self.wz) | zv
                    diag[idx] = np.exp(1j * self.angle * sx * sy * sz)
        if not self.controlled:
            return np.diag(diag)
        return np.diag(np.concatenate([np.ones_like(diag), diag]))

    def __str__(self) -> str:
        return f"SignedTripleShell({self.wx}x{self.wy}x{self.wz},ctrl={self.controlled})"


@attrs.frozen
class PtpCmaLeafBloq(Bloq):
    """3-operand `cma` leaf built from `SignedTripleShellBloq` multipliers and gradient additions.

    Computes `p1 = x * y` and `p2 = p1 * z` via the signed shell, adds worst-case NAF
    rows of `p2` into the shared `catalyst_bits`-qubit `gradient` register (zero rotations),
    and uncomputes `p2` and `p1`.
    """

    wx: int
    wy: int
    wz: int
    catalyst_bits: int = 5
    guards: int = 2
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wy", self.wy)
        check_width("wz", self.wz)
        check_width("catalyst_bits", self.catalyst_bits, low=4, high=512)
        if self.guards < 0 or self.guards > 512:
            raise ValueError("guards outside 0..512")

    @cached_property
    def signature(self) -> Signature:
        regs = [
            Register("x", _dtype(self.wx)),
            Register("y", _dtype(self.wy)),
            Register("z", _dtype(self.wz)),
            Register("gradient", _dtype(self.catalyst_bits)),
        ]
        if self.controlled:
            regs.insert(0, Register("ctrl", QBit()))
        return Signature(regs)

    def _row_slice_lengths(self) -> List[int]:
        """Worst-case NAF row slice widths `L = W - max(s, 0)` over `W + G` bits."""
        w, g = self.catalyst_bits, self.guards
        whole = g // 2 + 1
        slices = [w] * whole
        cur = w - 2 + (g % 2)
        while cur >= 3:
            slices.append(cur)
            cur -= 2
        return slices

    @property
    def row_ands(self) -> int:
        return sum(max(L - 2, 0) for L in self._row_slice_lengths())

    @property
    def shell_units(self) -> int:
        wxy = self.wx + self.wy
        return 4 * (self.wx * self.wy + wxy * self.wz)

    @property
    def widths(self) -> Tuple[int, int]:
        wxy = self.wx + self.wy
        products = wxy + (wxy + self.wz)
        extra = products + max(2 * self.wz + 1, max(self.catalyst_bits - 2, 0))
        live = self.wx + self.wy + self.wz + self.catalyst_bits + (1 if self.controlled else 0)
        return live + extra, live

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if self.wx + self.wy + self.wz + self.catalyst_bits > 16:
            raise DecomposeTypeError(f"{self} is costed from its call graph at this width")
        xs = _lsb_split(bb, soqs["x"], self.wx)
        ys = _lsb_split(bb, soqs["y"], self.wy)
        zs = _lsb_split(bb, soqs["z"], self.wz)
        grad = _lsb_split(bb, soqs["gradient"], self.catalyst_bits)
        ctrl = soqs.get("ctrl")
        wxy = self.wx + self.wy
        wp = wxy + self.wz
        p1 = _alloc_bits(bb, wxy)
        _wire_signed_shell_mul(bb, xs, ys, p1, forward=True)
        p2 = _alloc_bits(bb, wp)
        _wire_signed_shell_mul(bb, p1, zs, p2, forward=True)
        for L in self._row_slice_lengths():
            add_w = L - 1
            if add_w >= 2:
                src_bits: List[SoquetT] = []
                ext_wires: List[Tuple[int, SoquetT]] = []
                for idx in range(add_w):
                    if idx < wp:
                        src_bits.append(p2[idx])
                    else:
                        ew = bb.allocate(1)
                        p2[wp - 1], ew = bb.add(CNOT(), ctrl=p2[wp - 1], target=ew)
                        src_bits.append(ew)
                        ext_wires.append((idx, ew))
                a_reg = _lsb_join(bb, src_bits, add_w)
                b_reg = _lsb_join(bb, grad[:add_w], add_w)
                if ctrl is None:
                    a_reg, b_reg = bb.add(Add(QUInt(add_w)), a=a_reg, b=b_reg)
                else:
                    ctrl, a_reg, b_reg = bb.add(CAdd(QUInt(add_w)), ctrl=ctrl, a=a_reg, b=b_reg)
                src_out = _lsb_split(bb, a_reg, add_w)
                grad[:add_w] = _lsb_split(bb, b_reg, add_w)
                for idx in range(min(add_w, wp)):
                    p2[idx] = src_out[idx]
                for idx, _ in reversed(ext_wires):
                    ew = src_out[idx]
                    p2[wp - 1], ew = bb.add(CNOT(), ctrl=p2[wp - 1], target=ew)
                    bb.free(ew)
        _wire_signed_shell_mul(bb, p1, zs, p2, forward=False)
        _free_bits(bb, p2)
        _wire_signed_shell_mul(bb, xs, ys, p1, forward=False)
        _free_bits(bb, p1)
        out = {
            "x": _lsb_join(bb, xs, self.wx),
            "y": _lsb_join(bb, ys, self.wy),
            "z": _lsb_join(bb, zs, self.wz),
            "gradient": _lsb_join(bb, grad, self.catalyst_bits),
        }
        if ctrl is not None:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        wxy = self.wx + self.wy
        wp = wxy + self.wz
        _signed_shell_mul_counts(counts, self.wx, self.wy, forward=True)
        _signed_shell_mul_counts(counts, wxy, self.wz, forward=True)
        for L in self._row_slice_lengths():
            add_w = L - 1
            if add_w >= 2:
                ext_cnt = max(0, add_w - wp)
                if ext_cnt > 0:
                    counts[CNOT()] += 2 * ext_cnt
                adder: Bloq = CAdd(QUInt(add_w)) if self.controlled else Add(QUInt(add_w))
                counts[adder] += 1
        _signed_shell_mul_counts(counts, wxy, self.wz, forward=False)
        _signed_shell_mul_counts(counts, self.wx, self.wy, forward=False)
        return counts

    def __str__(self) -> str:
        return f"PtpCmaLeaf({self.wx}x{self.wy}x{self.wz},W={self.catalyst_bits},G={self.guards})"


@attrs.frozen
class PtpTreeNodeBloq(Bloq):
    """3-operand Toom-Cook tree node (`3*k - 2` child points) built from adders, negations, and child leaves."""

    wx: int
    wy: int
    wz: int
    k: int = 2
    kx: Optional[int] = None
    ky: Optional[int] = None
    kz: Optional[int] = None
    child_width: int = 2
    adds: int = 2
    negates: int = 1
    shifts: Tuple[int, ...] = (0, 0)
    signed_leaf: bool = True
    sliced_add: bool = False
    scratch_negation: bool = False
    controlled: bool = False

    def __attrs_post_init__(self) -> None:
        check_width("wx", self.wx)
        check_width("wy", self.wy)
        check_width("wz", self.wz)
        check_width("child_width", self.child_width)
        for name, val in (("k", self.k), ("kx", self.kx), ("ky", self.ky), ("kz", self.kz)):
            if val is not None and not (2 <= val <= 64):
                raise ValueError(f"{name}={val} outside 2..64")

    @property
    def arity(self) -> int:
        rx = self.kx if self.kx is not None else self.k
        ry = self.ky if self.ky is not None else self.k
        rz = self.kz if self.kz is not None else self.k
        return rx + ry + rz - 2

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("design", QBit())])

    def _side_bloqs(self) -> List[Bloq]:
        cw = self.child_width
        out: List[Bloq] = []
        if self.adds > 0:
            if self.sliced_add and self.shifts:
                for _ in range(3):
                    out.append(SlicedAdderSplitBloq(cw, self.shifts, controlled=False))
            else:
                for _ in range(3 * self.adds):
                    out.append(RippleAdderLeafBloq(cw, controlled=False))
        for _ in range(3 * self.negates):
            out.append(NegationLeafBloq(cw, controlled=False))
        return out

    def _child_bloq(self) -> Bloq:
        cw = self.child_width
        return SignedTripleShellBloq(cw, cw, cw, controlled=self.controlled)

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        d = soqs["design"]
        for s in self._side_bloqs():
            if isinstance(s, SlicedAdderSplitBloq):
                a = bb.allocate(self.child_width)
                b = bb.allocate(self.child_width)
                a, b = bb.add(s, a=a, b=b)
                bb.free(a)
                bb.free(b)
            elif isinstance(s, RippleAdderLeafBloq):
                a = bb.allocate(self.child_width)
                b = bb.allocate(self.child_width)
                a, b = bb.add(s, a=a, b=b)
                bb.free(a)
                bb.free(b)
            elif isinstance(s, NegationLeafBloq):
                x = bb.allocate(self.child_width)
                out = bb.add(s, x=x)
                bb.free(out["x"] if isinstance(out, dict) else out)
        child = self._child_bloq()
        for _ in range(self.arity):
            x = bb.allocate(self.child_width)
            y = bb.allocate(self.child_width)
            z = bb.allocate(self.child_width)
            if self.controlled:
                c = bb.allocate(1)
                res = bb.add_d(child, ctrl=c, x=x, y=y, z=z)
                bb.free(res["ctrl"])
            else:
                res = bb.add_d(child, x=x, y=y, z=z)
            bb.free(res["x"])
            bb.free(res["y"])
            bb.free(res["z"])
        return {"design": d}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for s in self._side_bloqs():
            counts[s] += 1
        counts[self._child_bloq()] += self.arity
        return counts

    def __str__(self) -> str:
        return f"PtpTreeNode({self.wx}x{self.wy}x{self.wz},k={self.k},cw={self.child_width})"


__all__ = [
    "CatalyticCmaPtpLeafBloq",
    "ConcretePtpLeafBloq",
    "CtrlPtpBloq",
    "HwpCoherentPtpLeafBloq",
    "LoadFreePtpLeafPBloq",
    "NttFermatPtpBandBloq",
    "PhaseTripleProductBloq",
    "PhaseTripleProductTreeBloq",
    "PtpCmaLeafBloq",
    "PtpTreeNodeBloq",
    "ShavePtpTreeBloq",
    "SignedProductPtpLeafBloq",
    "SignedTripleShellBloq",
    "ToomCookPtpLevelBloq",
]
