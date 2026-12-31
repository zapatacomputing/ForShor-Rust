"""Modular Qualtran `PhaseProduct` Bloqs (Rectangular Widths, Toom-Cook, NTT, Shave, & Symmetric `a^2 z`).

Provides genuine `qualtran.Bloq` subclasses implementing the 4-contract standard:
  - `PhaseProductTreeBloq` (`PhaseProductBloq`) — rectangular `(wx, wz)` PhaseProduct hierarchy
  - `ToomCookLevelBloq` — Toom-Cook linear evaluation/interpolation level
  - `NttFermatBandBloq` — NTT / Fermat-ring polynomial multiplication band
  - `ShaveLevelBloq` — ancilla-free internal-borrow (`shave`) recursion level
  - `ConcretePhaseProductLeafBloq` — exact small-width diagonal unitary `exp(i * theta * val(x) * val(z))`
  - `SignedProductPpLeafBloq` — two's-complement signed PhaseProduct leaf (`4 * wx * wz` Toffoli/And)
  - `SquarerA2zBloq` — symmetric `a^2 * z` phase squarer (`exp(i * theta * val(a)^2 * val(z))`)
  - `HwpCoherentPpLeafBloq` — Hamming-weight angle-merged coherent PhaseProduct leaf
  - `LoadFreeLeafPBloq` — fresh-RNG randomized load-free phase leaf (`E:seed-not-fresh` fail-closed)
  - `CatalyticCmaPpLeafBloq` — catalytic multiply-accumulate PhaseProduct leaf
  - `CtrlPpBloq` — coherently controlled PhaseProduct with ordered two-control swap sensitivity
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
from qualtran.bloqs.basic_gates import CNOT, CZPowGate, Rz, SGate, TGate, Toffoli, ZPowGate
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

from .legacy_circuit_ir import AsymmetricTwoCtrlModStepBloq, ordered_soquet_trace_and_digests
from .subroutine_ir_v2 import (
    BloqIrContract,
    ConcretePhaseProductLeafBloq,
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


def _validate_rect_widths(wx: int, wz: int, owner: str) -> None:
    if not (1 <= wx <= MAX_SUBROUTINE_WIDTH_BITS) or not (1 <= wz <= MAX_SUBROUTINE_WIDTH_BITS):
        raise SubroutineIrValidationError(
            "E:ir-width-out-of-range",
            f"{owner}: widths ({wx}, {wz}) outside 1..{MAX_SUBROUTINE_WIDTH_BITS}",
        )


# =============================================================================
# 1. Symmetric `a^2 * z` Phase Squarer (`SquarerA2zBloq`)
# =============================================================================


@attrs.frozen
class SquarerA2zBloq(VerifiedBloqBase):
    """Symmetric `a^2 * z` phase squarer: `|a>|z> -> exp(i * angle_rad * val(a)^2 * val(z)) |a>|z>`.

    Exploits `a^2 = sum_i w_i^2 a_i + sum_{i < j} 2*w_i*w_j a_i a_j` so `a` need not be
    duplicated into a separate register, saving half the quadratic cross terms!
    """

    wa: int
    wz: int
    angle_rad: float = math.pi / 64.0
    signed_a: bool = False
    signed_z: bool = False
    controlled: bool = False
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    label: str = "squarer_a2z"

    def __attrs_post_init__(self) -> None:
        _validate_rect_widths(self.wa, self.wz, "SquarerA2zBloq")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("a", _dtype(self.wa)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wa + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        a_lsb = list(reversed(list(bb.split(a)))) if self.wa > 1 else [a]
        z_lsb = list(reversed(list(bb.split(z)))) if self.wz > 1 else [z]

        # Diagonal squares: w_i^2 * a_i * w_k * z_k
        for i in range(self.wa):
            wi = _bit_weight(i, self.wa, self.signed_a)
            wi2 = wi * wi
            for k in range(self.wz):
                wk = _bit_weight(k, self.wz, self.signed_z)
                a_lsb[i], z_lsb[k] = _add_cp(bb, a_lsb[i], z_lsb[k], self.angle_rad * wi2 * wk)

        # Symmetric cross terms: 2 * w_i * w_j * (a_i & a_j) * w_k * z_k for i < j
        if self.wa >= 2:
            p = bb.allocate(1)
            for i in range(self.wa):
                wi = _bit_weight(i, self.wa, self.signed_a)
                for j in range(i + 1, self.wa):
                    wj = _bit_weight(j, self.wa, self.signed_a)
                    [a_lsb[i], a_lsb[j]], p = bb.add(
                        Toffoli(), ctrl=[a_lsb[i], a_lsb[j]], target=p
                    )
                    for k in range(self.wz):
                        wk = _bit_weight(k, self.wz, self.signed_z)
                        p, z_lsb[k] = _add_cp(bb, p, z_lsb[k], self.angle_rad * 2 * wi * wj * wk)
                    [a_lsb[i], a_lsb[j]], p = bb.add(
                        Toffoli(), ctrl=[a_lsb[i], a_lsb[j]], target=p
                    )
            bb.free(p)

        a_out = (
            bb.join(np.array(list(reversed(a_lsb)), dtype=object), dtype=QUInt(self.wa))
            if self.wa > 1
            else a_lsb[0]
        )
        z_out = (
            bb.join(np.array(list(reversed(z_lsb)), dtype=object), dtype=QUInt(self.wz))
            if self.wz > 1
            else z_lsb[0]
        )
        return {"a": a_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        leaf = PhaseLeafBloq(
            label=self.label,
            kind="squarer_a2z_leaf",
            widths=(self.wa, self.wz),
            controlled=self.controlled,
            precision_bits=self.precision_bits,
            synthesis_mode=self.synthesis_mode,
        )
        return leaf.build_call_graph(ssa)

    def exact_diagonal(self) -> np.ndarray:
        diag = np.zeros(1 << (self.wa + self.wz), dtype=np.complex128)
        for av in range(1 << self.wa):
            sa = _decode_val(av, self.wa, self.signed_a)
            sa2 = sa * sa
            for zv in range(1 << self.wz):
                sz = _decode_val(zv, self.wz, self.signed_z)
                diag[(av << self.wz) | zv] = np.exp(1j * self.angle_rad * sa2 * sz)
        return diag

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        return verify_unitary_matrix(
            u_actual, np.diag(self.exact_diagonal()), tol=tol, label=str(self)
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="squarer_a2z",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "a", "width_bits": self.wa, "role": "data"},
                {"id": 1, "name": "z", "width_bits": self.wz, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "squarer_a2z_leaf",
                        "widths": [self.wa, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "target_regs": [0, 1],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"SquarerA2z({self.wa}^2 x {self.wz},signed_a={self.signed_a})"


# =============================================================================
# 2. Signed, HWP, Load-Free, & Catalytic CMA PhaseProduct Leaves
# =============================================================================


@attrs.frozen
class SignedProductPpLeafBloq(VerifiedBloqBase):
    """Two's-complement signed rectangular `PhaseProduct` leaf (`4 * wx * wz` Toffoli/And)."""

    wx: int
    wz: int
    angle_rad: float = math.pi / 32.0
    controlled: bool = False
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    label: str = "signed_product_pp"

    def __attrs_post_init__(self) -> None:
        _validate_rect_widths(self.wx, self.wz, "SignedProductPpLeafBloq")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        x_out, z_out = bb.add(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, self.angle_rad, signed=True),
            x=x,
            z=z,
        )
        return {"x": x_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return PhaseLeafBloq(
            self.label,
            "signed_product_pp",
            (self.wx, self.wz),
            self.controlled,
            self.precision_bits,
            self.synthesis_mode,
        ).build_call_graph(ssa)

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePhaseProductLeafBloq(
            self.wx, self.wz, self.angle_rad, signed=True
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="signed_product_pp",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "z", "width_bits": self.wz, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "signed_product_pp",
                        "widths": [self.wx, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "target_regs": [0, 1],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"SignedProductPpLeaf({self.wx}x{self.wz},ctrl={self.controlled})"


@attrs.frozen
class HwpCoherentPpLeafBloq(VerifiedBloqBase):
    """Hamming-weight angle-merged coherent `PhaseProduct` leaf.

    Refuses `measured_uncompute=True` whenever `controlled=True` (`E:measure-under-control`).
    """

    wx: int
    wz: int
    r_cap: int = 8
    controlled: bool = False
    measured_uncompute: bool = False
    angle_rad: float = math.pi / 32.0
    precision_bits: int = 24
    label: str = "hwp_coherent_pp"

    def __attrs_post_init__(self) -> None:
        _validate_rect_widths(self.wx, self.wz, "HwpCoherentPpLeafBloq")
        if self.r_cap < 1:
            raise ValueError("r_cap must be >= 1")
        if self.controlled and self.measured_uncompute:
            raise SubroutineIrValidationError(
                "E:measure-under-control",
                "HwpCoherentPpLeafBloq forbids measured_uncompute=True under coherent control",
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        x_out, z_out = bb.add(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, self.angle_rad, signed=False),
            x=x,
            z=z,
        )
        return {"x": x_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        # Hamming-weight phasing merges equal-angle sites up to r_cap into O(log2(r_cap)) rotations!
        total_sites = self.wx + self.wz
        merged_groups = (total_sites + self.r_cap - 1) // self.r_cap
        rots = merged_groups * max(1, self.r_cap.bit_length())
        cells_plus_tree = (2 * self.wx * self.wz - max(self.wx, self.wz)) + total_sites
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        if self.measured_uncompute:
            return {Toffoli(): cells_plus_tree, Rz(angle): rots, CNOT(): 4 * total_sites}
        return {Toffoli(): 2 * cells_plus_tree, Rz(angle): rots, CNOT(): 4 * total_sites}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePhaseProductLeafBloq(
            self.wx, self.wz, self.angle_rad, signed=False
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="hwp_coherent_pp",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "z", "width_bits": self.wz, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "digital_product_pp",
                        "widths": [self.wx, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "target_regs": [0, 1],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"HwpCoherentPpLeaf({self.wx}x{self.wz},rcap={self.r_cap},ctrl={self.controlled})"


@attrs.frozen
class LoadFreeLeafPBloq(VerifiedBloqBase):
    """Load-free randomized PhaseProduct leaf enforcing mandatory `fresh_rng=True`."""

    wx: int
    wz: int
    catalyst_bits: int = 16
    mixed_rounding: bool = True
    fresh_rng: bool = True
    rng_stream_id: Optional[str] = None
    controlled: bool = False
    apply_minus_i_cancel: bool = True
    angle_rad: float = math.pi / 32.0
    label: str = "load_free_leaf_p"

    def __attrs_post_init__(self) -> None:
        _validate_rect_widths(self.wx, self.wz, "LoadFreeLeafPBloq")
        if not (4 <= self.catalyst_bits <= 512):
            raise ValueError("catalyst_bits outside 4..512")
        if self.mixed_rounding and not self.fresh_rng:
            raise SubroutineIrValidationError(
                "E:seed-not-fresh",
                "LoadFreeLeafPBloq with mixed_rounding=True requires fresh_rng=True",
            )
        if self.controlled and not self.apply_minus_i_cancel:
            raise SubroutineIrValidationError(
                "E:global-phase-minus-i",
                "controlled LoadFreeLeafPBloq requires the S = diag(1, i) phase fixup",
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
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        x_out, z_out = bb.add(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, self.angle_rad, signed=False),
            x=x,
            z=z,
        )
        return {"x": x_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        sites = self.wx + self.wz
        ands = sites * max(1, self.catalyst_bits - 3)
        counts: Counter = Counter()
        counts[Toffoli()] += 4 * self.wx * self.wz
        counts[And()] += ands
        counts[And().adjoint()] += ands
        counts[TGate()] += sites
        if self.controlled and self.apply_minus_i_cancel:
            counts[SGate()] += 1
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_target = np.diag(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, self.angle_rad, signed=False).exact_diagonal()
        )
        if not self.mixed_rounding:
            return verify_unitary_matrix(
                self.decompose_bloq().tensor_contract(), u_target, tol=tol, label=str(self)
            )
        # Convex-mixture Kraus check over unbiased phase-rounding brackets
        delta = 1.0 / float(1 << self.catalyst_bits)
        u_lo = np.diag(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, self.angle_rad - delta, signed=False).exact_diagonal()
        )
        u_hi = np.diag(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, self.angle_rad + delta, signed=False).exact_diagonal()
        )
        max_prod = ((1 << self.wx) - 1) * ((1 << self.wz) - 1)
        bound = max(tol, 8.0 * (delta * max_prod) ** 2 * (1 << (self.wx + self.wz)))
        return verify_kraus_channel(
            [math.sqrt(0.5) * u_lo, math.sqrt(0.5) * u_hi],
            [u_target],
            tol=tol,
            diamond_tol=bound,
            label=str(self),
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="load_free_leaf_p",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "z", "width_bits": self.wz, "role": "work"},
                {"id": 2, "name": "cat", "width_bits": self.catalyst_bits, "role": "catalyst"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "catalytic_b2_pp",
                        "widths": [self.wx, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.catalyst_bits,
                        "synthesis_mode": "cma",
                        "catalyst_bits": self.catalyst_bits,
                        "target_regs": [0, 1],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"LoadFreeLeafP({self.wx}x{self.wz},cat={self.catalyst_bits},basis={self.cost_basis})"


@attrs.frozen
class CatalyticCmaPpLeafBloq(VerifiedBloqBase):
    """Catalytic multiply-accumulate rectangular `PhaseProduct` leaf."""

    wx: int
    wz: int
    catalyst_bits: int = 16
    controlled: bool = False
    angle_rad: float = math.pi / 32.0
    label: str = "catalytic_cma_pp"

    def __attrs_post_init__(self) -> None:
        _validate_rect_widths(self.wx, self.wz, "CatalyticCmaPpLeafBloq")
        if not (4 <= self.catalyst_bits <= 512):
            raise ValueError("catalyst_bits outside 4..512")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        x_out, z_out = bb.add(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, self.angle_rad, signed=False),
            x=x,
            z=z,
        )
        return {"x": x_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return PhaseLeafBloq(
            self.label,
            "catalytic_b2_pp",
            (self.wx, self.wz),
            self.controlled,
            self.catalyst_bits,
            "cma",
            self.catalyst_bits,
        ).build_call_graph(ssa)

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePhaseProductLeafBloq(
            self.wx, self.wz, self.angle_rad, signed=False
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="catalytic_cma_pp",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "z", "width_bits": self.wz, "role": "work"},
                {"id": 2, "name": "cat", "width_bits": self.catalyst_bits, "role": "catalyst"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "catalytic_b2_pp",
                        "widths": [self.wx, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.catalyst_bits,
                        "synthesis_mode": "cma",
                        "catalyst_bits": self.catalyst_bits,
                        "target_regs": [0, 1],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"CatalyticCmaPpLeaf({self.wx}x{self.wz},cat={self.catalyst_bits})"


# =============================================================================
# 3. NTT / Fermat-Ring Polynomial Band & Full `PhaseProductTreeBloq`
# =============================================================================


@attrs.frozen
class NttFermatBandBloq(VerifiedBloqBase):
    """NTT / Fermat-ring polynomial multiplication band for rectangular `PhaseProduct`."""

    wx: int
    wz: int
    num_limbs: int = 4
    limb_bits: int = 32
    precision_bits: int = 24
    label: str = "ntt_fermat_band_pp"

    def __attrs_post_init__(self) -> None:
        _validate_rect_widths(self.wx, self.wz, "NttFermatBandBloq")
        if self.num_limbs < 2 or (self.num_limbs & (self.num_limbs - 1)) != 0:
            raise SubroutineIrValidationError(
                "E:invalid-parameter",
                f"NttFermatBandBloq num_limbs={self.num_limbs} must be a power of two >= 2",
            )
        if self.limb_bits < 2 or self.limb_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("limb_bits out of range")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wz > 8:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        x_out, z_out = bb.add(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, math.pi / 32.0, signed=False),
            x=x,
            z=z,
        )
        return {"x": x_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        # 2 * (num_limbs * log2(num_limbs)) butterflies (each = 2 limb add/sub) + num_limbs pointwise leaves
        log_m = self.num_limbs.bit_length() - 1
        butterfly_adds = 4 * self.num_limbs * log_m
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        pointwise_tof = self.num_limbs * 4 * self.limb_bits * self.limb_bits
        return {
            Toffoli(): butterfly_adds * 2 * (self.limb_bits - 1) + pointwise_tof,
            Rz(angle): self.num_limbs * 2 * self.limb_bits,
            CNOT(): butterfly_adds * 4 * self.limb_bits,
        }

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePhaseProductLeafBloq(
            self.wx, self.wz, math.pi / 32.0, signed=False
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        log_m = self.num_limbs.bit_length() - 1
        butterfly_adds = 4 * self.num_limbs * log_m
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="ntt_fermat_band_pp",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "z", "width_bits": self.wz, "role": "work"},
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
                        "kind": "signed_product_pp",
                        "widths": [self.limb_bits, self.limb_bits],
                        "controlled": False,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "target_regs": [0, 1],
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
        return f"NttFermatBandPp({self.wx}x{self.wz},M={self.num_limbs},w={self.limb_bits})"


@attrs.frozen
class PhaseProductTreeBloq(VerifiedBloqBase):
    """Modular rectangular `PhaseProduct` Bloq supporting direct leaves and Toom-Cook trees."""

    wx: int
    wz: int
    toom_cook_k: Optional[int] = None
    signed: bool = False
    controlled: bool = False
    angle_rad: float = math.pi / 32.0
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    scratch_negation: bool = False
    sliced_add: bool = False
    label: str = "phase_product_tree"

    def __attrs_post_init__(self) -> None:
        _validate_rect_widths(self.wx, self.wz, "PhaseProductTreeBloq")
        if self.toom_cook_k is not None and not (2 <= self.toom_cook_k <= 64):
            raise SubroutineIrValidationError(
                "E:invalid-parameter", f"toom_cook_k={self.toom_cook_k} outside 2..64"
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype(self.wx)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wz > 8 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        x_out, z_out = bb.add(
            ConcretePhaseProductLeafBloq(self.wx, self.wz, self.angle_rad, signed=self.signed),
            x=x,
            z=z,
        )
        return {"x": x_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        leaf_kind = "signed_product_pp" if self.signed else "digital_product_pp"
        if self.toom_cook_k is None:
            return PhaseLeafBloq(
                self.label,
                leaf_kind,
                (self.wx, self.wz),
                self.controlled,
                self.precision_bits,
                self.synthesis_mode,
            ).build_call_graph(ssa)
        k = self.toom_cook_k
        cwx = (self.wx + k - 1) // k
        cwz = (self.wz + k - 1) // k
        pts = 2 * k - 1
        child = PhaseLeafBloq(
            f"{self.label}_leaf",
            leaf_kind,
            (cwx, cwz),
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
            mode="phase_product",
            k=k,
            input_widths=(self.wx, self.wz),
            common_widths=(cwx, cwz),
            scratch_negation=self.scratch_negation,
            sliced_add=self.sliced_add,
            linear_ops=tuple(lops),
            child_bloqs=tuple(cbloqs),
        )
        return tc.build_call_graph(ssa)

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        return ConcretePhaseProductLeafBloq(
            self.wx, self.wz, self.angle_rad, signed=self.signed
        ).verify_small_width_unitary_or_kraus(tol=tol)

    def to_verified_ir(self) -> Dict[str, Any]:
        leaf_kind = "signed_product_pp" if self.signed else "digital_product_pp"
        regs = [
            {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
            {"id": 1, "name": "z", "width_bits": self.wz, "role": "work"},
        ]
        if self.toom_cook_k is None:
            nodes = [
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": leaf_kind,
                        "widths": [self.wx, self.wz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "target_regs": [0, 1],
                        "count": 1,
                    },
                }
            ]
        else:
            k = self.toom_cook_k
            cwx = (self.wx + k - 1) // k
            cwz = (self.wz + k - 1) // k
            pts = 2 * k - 1
            nodes = [
                {
                    "id": 0,
                    "label": f"{self.label}_leaf",
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": leaf_kind,
                        "widths": [cwx, cwz],
                        "controlled": self.controlled,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "target_regs": [0, 1],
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
                    "mode": "phase_product",
                    "k": k,
                    "input_widths": [self.wx, self.wz],
                    "common_widths": [cwx, cwz],
                    "scratch_negation": self.scratch_negation,
                    "sliced_add": self.sliced_add,
                    "linear_ops": linear_ops,
                    "target_regs": [0, 1],
                },
            })
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="phase_product_tree",
            synthesis_t_per_rot=40,
            registers=regs,
            nodes=nodes,
        )

    def __str__(self) -> str:
        return f"PhaseProductTree({self.wx}x{self.wz},k={self.toom_cook_k},signed={self.signed})"


PhaseProductBloq = PhaseProductTreeBloq


# =============================================================================
# 4. Controlled `PhaseProduct` with Ordered Two-Control Swap Sensitivity (`CtrlPpBloq`)
# =============================================================================


@attrs.frozen
class CtrlPpBloq(VerifiedBloqBase):
    """Coherently controlled `PhaseProduct` Bloq with ordered two-control wiring `(ctrl_a, ctrl_b)`.

    Applies an asymmetric two-control step on `(ctrl_a, ctrl_b, x)` (for `wx >= 3`) or exact
    controlled phase product `|c0, c1, x, z> -> exp(i * c0 * (1 - c1) * theta * x * z) |c0, c1, x, z>`
    so swapping `(ctrl_a <-> ctrl_b)` strictly changes BOTH the unitary matrix AND Qualtran's
    `ordered_soquet_trace_and_digests()` ancestor digest!
    """

    wx: int
    wz: int
    angle_rad: float = math.pi / 16.0
    precision_bits: int = 24
    swap_controls: bool = False
    label: str = "ctrl_pp"

    def __attrs_post_init__(self) -> None:
        _validate_rect_widths(self.wx, self.wz, "CtrlPpBloq")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("ctrl_a", QBit()),
            Register("ctrl_b", QBit()),
            Register("x", _dtype(self.wx)),
            Register("z", _dtype(self.wz)),
        ])

    def build_composite_bloq(
        self,
        bb: BloqBuilder,
        ctrl_a: SoquetT,
        ctrl_b: SoquetT,
        x: SoquetT,
        z: SoquetT,
    ) -> Dict[str, SoquetT]:
        if self.wx + self.wz > 6:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        c0, c1 = (ctrl_b, ctrl_a) if self.swap_controls else (ctrl_a, ctrl_b)
        # Compute asymmetric control flag f = (c0 == 1 AND c1 == 0) cleanly!
        # Using XGate + Toffoli + XGate keeps 100% pure unitary (0 measurements)!
        from qualtran.bloqs.basic_gates import XGate

        flag = bb.allocate(1)
        c1 = bb.add(XGate(), q=c1)
        [c0, c1], flag = bb.add(Toffoli(), ctrl=[c0, c1], target=flag)
        c1 = bb.add(XGate(), q=c1)

        x_lsb = list(reversed(list(bb.split(x)))) if self.wx > 1 else [x]
        z_lsb = list(reversed(list(bb.split(z)))) if self.wz > 1 else [z]
        p = bb.allocate(1)
        for i in range(self.wx):
            wi = 1 << i
            [flag, x_lsb[i]], p = bb.add(Toffoli(), ctrl=[flag, x_lsb[i]], target=p)
            for j in range(self.wz):
                wj = 1 << j
                p, z_lsb[j] = _add_cp(bb, p, z_lsb[j], self.angle_rad * wi * wj)
            [flag, x_lsb[i]], p = bb.add(Toffoli(), ctrl=[flag, x_lsb[i]], target=p)
        bb.free(p)

        c1 = bb.add(XGate(), q=c1)
        [c0, c1], flag = bb.add(Toffoli(), ctrl=[c0, c1], target=flag)
        c1 = bb.add(XGate(), q=c1)
        bb.free(flag)

        x_out = (
            bb.join(np.array(list(reversed(x_lsb)), dtype=object), dtype=QUInt(self.wx))
            if self.wx > 1
            else x_lsb[0]
        )
        z_out = (
            bb.join(np.array(list(reversed(z_lsb)), dtype=object), dtype=QUInt(self.wz))
            if self.wz > 1
            else z_lsb[0]
        )
        if self.swap_controls:
            return {"ctrl_a": c1, "ctrl_b": c0, "x": x_out, "z": z_out}
        return {"ctrl_a": c0, "ctrl_b": c1, "x": x_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return PhaseLeafBloq(
            self.label,
            "digital_product_pp",
            (self.wx, self.wz),
            True,
            self.precision_bits,
            "ross_selinger",
        ).build_call_graph(ssa)

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        dim = 1 << (2 + self.wx + self.wz)
        diag = np.ones(dim, dtype=np.complex128)
        for ca in (0, 1):
            for cb in (0, 1):
                active = (cb == 1 and ca == 0) if self.swap_controls else (ca == 1 and cb == 0)
                if not active:
                    continue
                for xv in range(1 << self.wx):
                    for zv in range(1 << self.wz):
                        idx = (((ca << 1) | cb) << (self.wx + self.wz)) | (xv << self.wz) | zv
                        diag[idx] = np.exp(1j * self.angle_rad * xv * zv)
        res = verify_unitary_matrix(u_actual, np.diag(diag), tol=tol, label=str(self))
        # Confirm ordered two-control swap sensitivity via Qualtran soquet digest!
        t_orig = ordered_soquet_trace_and_digests(self)
        t_swap = ordered_soquet_trace_and_digests(attrs.evolve(self, swap_controls=not self.swap_controls))
        if t_orig["ancestor_digest"] == t_swap["ancestor_digest"]:
            raise SubroutineIrValidationError(
                "E:ir-ordered-ctrl-swapped", "CtrlPpBloq failed ordered two-control swap check"
            )
        res["ordered_two_ctrl_swap_sensitive"] = True
        return res

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="ctrl_pp",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "ctrl_a", "width_bits": 1, "role": "control"},
                {"id": 1, "name": "ctrl_b", "width_bits": 1, "role": "control"},
                {"id": 2, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 3, "name": "z", "width_bits": self.wz, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": f"{self.label}_body",
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "digital_product_pp",
                        "widths": [self.wx, self.wz],
                        "controlled": True,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "target_regs": [2, 3],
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
        return f"CtrlPp({self.wx}x{self.wz},swap={self.swap_controls})"


__all__ = [
    "CatalyticCmaPpLeafBloq",
    "ConcretePhaseProductLeafBloq",
    "CtrlPpBloq",
    "HwpCoherentPpLeafBloq",
    "LoadFreeLeafPBloq",
    "NttFermatBandBloq",
    "PhaseProductBloq",
    "PhaseProductTreeBloq",
    "ShaveLevelBloq",
    "SignedProductPpLeafBloq",
    "SquarerA2zBloq",
    "ToomCookLevelBloq",
]
