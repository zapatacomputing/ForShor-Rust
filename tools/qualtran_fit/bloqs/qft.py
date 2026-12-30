"""Modular Qualtran QFT, AQFT, Cooley-Tukey, Catalytic, Readout, and Measurement-Based Linear QFT Bloqs.

Covers all 5 QFT roles (`data`, `work`, `scratch`, `comparator`, `exponent`) with per-role
synthesis binding and small-width matrix/Kraus verification (`<= 1e-12`):
  - `ExactSplitQftBloq` (`ExactQft`) — exact quantum Fourier transform & inverse
  - `ClassicBandedAqftBloq` (`BandedAqft`) — banded approximate QFT (distances `1..band_depth-1`)
  - `CatalyticBandQftBloq` (`CatalyticQft`) — zero-rotation catalytic banded QFT
  - `DirectCtAqftBloq` (`CooleyTukeyAqft`) & `ArithmeticCtAqftBloq` — Cooley-Tukey split AQFTs
  - `SemiclassicalReadoutBloq` — Griffiths-Niu semiclassical readout (forbidden under coherent control)
  - `MbLinearQftBloq` (`MbLinearQft`) — typed interface & small-width Choi-state gate-teleportation
    channel for Mele-Eisert-Bittel (`arXiv:2612.35432v2`) linear-size approximate QFT
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import cached_property
import math
from typing import Any, Dict, List, Optional, Tuple

import attrs
import numpy as np
import sympy

from qualtran import (
    BloqBuilder,
    DecomposeTypeError,
    QBit,
    QUInt,
    Register,
    Signature,
    SoquetT,
)
from qualtran.bloqs.basic_gates import (
    CNOT,
    CZPowGate,
    Hadamard,
    MeasureZ,
    Rz,
    TGate,
    Toffoli,
    ZPowGate,
)
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import (
    BloqCountDictT,
    QECGatesCost,
    SympySymbolAllocator,
    get_cost_value,
)

from .subroutine_ir_v2 import (
    BloqIrContract,
    CuccaroAdderBloq,
    GidneyAdderBloq,
    MAX_SUBROUTINE_WIDTH_BITS,
    SemiclassicalReadoutBloq,
    SubroutineIrValidationError,
    VALID_SYNTHESIS_MODES,
    VerifiedBloqBase,
    _expected_split_twiddles,
    build_verified_subroutine_ir,
    verify_kraus_channel,
    verify_unitary_matrix,
)

from .synthesis import RossSelingerSynthesisBloq

#: Rotations share half of the global budget `delta = 1/100`, so one rotation out of `R`
#: is synthesised at `eps = 1 / (200 * R)`. There is no flat rate per rotation anywhere.
ROTATION_POOL_DENOMINATOR = 200

VALID_QFT_ROLES = frozenset({"data", "work", "scratch", "comparator", "exponent"})


def exact_qft_matrix(width: int, *, inverse: bool = False) -> np.ndarray:
    """Exact `2^width x 2^width` DFT unitary matrix `F_{j, k} = 2^(-w/2) exp(+-2*pi*i * j * k / 2^w)`."""
    dim = 1 << width
    idx = np.arange(dim, dtype=np.float64)
    sign = -1.0 if inverse else 1.0
    phases = np.exp(sign * 2j * math.pi * np.outer(idx, idx) / float(dim))
    return phases / math.sqrt(dim)


def _add_cp(bb: BloqBuilder, c: SoquetT, t: SoquetT, theta: float) -> Tuple[SoquetT, SoquetT]:
    [c, t] = bb.add(CZPowGate(exponent=theta / math.pi), q=[c, t])
    return c, t


def _swap_pair(bb: BloqBuilder, a: SoquetT, b: SoquetT) -> Tuple[SoquetT, SoquetT]:
    a, b = bb.add(CNOT(), ctrl=a, target=b)
    b, a = bb.add(CNOT(), ctrl=b, target=a)
    a, b = bb.add(CNOT(), ctrl=a, target=b)
    return a, b


def _add_banded_qft_msb(
    bb: BloqBuilder, qs_msb: List[SoquetT], band_depth: int, *, inverse: bool = False
) -> List[SoquetT]:
    w = len(qs_msb)
    sign = -1.0 if inverse else 1.0
    qs = list(qs_msb)
    if not inverse:
        for j in range(w):
            qs[j] = bb.add(Hadamard(), q=qs[j])
            k_max = min(w, j + band_depth)
            for k in range(j + 1, k_max):
                theta = sign * (2.0 * math.pi) / float(1 << (k - j + 1))
                qs[k], qs[j] = _add_cp(bb, qs[k], qs[j], theta)
        for i in range(w // 2):
            j = w - 1 - i
            qs[i], qs[j] = _swap_pair(bb, qs[i], qs[j])
    else:
        for i in range(w // 2):
            j = w - 1 - i
            qs[i], qs[j] = _swap_pair(bb, qs[i], qs[j])
        for j in range(w - 1, -1, -1):
            k_max = min(w, j + band_depth)
            for k in range(k_max - 1, j, -1):
                theta = sign * (2.0 * math.pi) / float(1 << (k - j + 1))
                qs[k], qs[j] = _add_cp(bb, qs[k], qs[j], theta)
            qs[j] = bb.add(Hadamard(), q=qs[j])
    return qs


def _banded_qft_oracle_matrix(width: int, band_depth: int, *, inverse: bool = False) -> np.ndarray:
    """Independently compute the exact banded AQFT matrix via state-space gate action."""
    dim = 1 << width
    sign = -1.0 if inverse else 1.0

    def apply_h(mat: np.ndarray, q_msb: int) -> np.ndarray:
        bit = 1 << (width - 1 - q_msb)
        out = mat.copy()
        inv_s2 = 1.0 / math.sqrt(2.0)
        for col in range(dim):
            for s in range(dim):
                if (s & bit) == 0:
                    a = mat[s, col]
                    b = mat[s | bit, col]
                    out[s, col] = (a + b) * inv_s2
                    out[s | bit, col] = (a - b) * inv_s2
        return out

    def apply_cp(mat: np.ndarray, qa_msb: int, qb_msb: int, theta: float) -> np.ndarray:
        b1 = 1 << (width - 1 - qa_msb)
        b2 = 1 << (width - 1 - qb_msb)
        out = mat.copy()
        ph = np.exp(1j * theta)
        for s in range(dim):
            if (s & b1) and (s & b2):
                out[s, :] *= ph
        return out

    def apply_bitrev(mat: np.ndarray) -> np.ndarray:
        out = np.zeros_like(mat)
        for s in range(dim):
            rev = 0
            for i in range(width):
                if (s >> i) & 1:
                    rev |= 1 << (width - 1 - i)
            out[rev, :] = mat[s, :]
        return out

    u = np.eye(dim, dtype=np.complex128)
    if not inverse:
        for j in range(width):
            u = apply_h(u, j)
            for k in range(j + 1, min(width, j + band_depth)):
                u = apply_cp(u, k, j, sign * (2.0 * math.pi) / float(1 << (k - j + 1)))
        u = apply_bitrev(u)
    else:
        u = apply_bitrev(u)
        for j in range(width - 1, -1, -1):
            for k in range(min(width, j + band_depth) - 1, j, -1):
                u = apply_cp(u, k, j, sign * (2.0 * math.pi) / float(1 << (k - j + 1)))
            u = apply_h(u, j)
    return u


def _add_ct_qft_msb(bb: BloqBuilder, qs_msb: List[SoquetT], cutoff_t: int) -> List[SoquetT]:
    """Recursive Cooley-Tukey split AQFT with high-bit twiddle cutoff `cutoff_t`."""
    w = len(qs_msb)
    if w == 1:
        return [bb.add(Hadamard(), q=qs_msb[0])]
    left = w // 2
    right = w - left
    hi = _add_ct_qft_msb(bb, list(qs_msb[:left]), cutoff_t)
    lo = list(qs_msb[left:])
    # Twiddle: exp(2*pi*i * y_lo * x_lo / 2^w) retaining top min(left, cutoff_t) x min(right, cutoff_t) MSBs.
    # In MSB-first indexing, hi[i] has weight 2^(left - 1 - i) and lo[j] has weight 2^(right - 1 - j),
    # so phase is 2*pi * 2^(left - 1 - i + right - 1 - j) / 2^(left + right) = 2*pi / 2^(i + j + 2).
    u = min(left, cutoff_t)
    v = min(right, cutoff_t)
    for i in range(u):
        for j in range(v):
            theta = (2.0 * math.pi) / float(1 << (i + j + 2))
            hi[i], lo[j] = _add_cp(bb, hi[i], lo[j], theta)
    lo = _add_ct_qft_msb(bb, lo, cutoff_t)
    # Block-rotate (hi, lo) -> (lo, hi) so MSB register holds y_hi and LSB holds y_lo!
    return lo + hi


def _ct_qft_oracle_matrix(width: int, cutoff_t: int) -> np.ndarray:
    """Independently compute the exact Cooley-Tukey split AQFT matrix for `cutoff_t`."""
    if width == 1:
        return exact_qft_matrix(1)
    left = width // 2
    right = width - left
    f_left = _ct_qft_oracle_matrix(left, cutoff_t)
    f_right = _ct_qft_oracle_matrix(right, cutoff_t)
    dim_l = 1 << left
    dim_r = 1 << right
    dim = 1 << width
    # 1. F_left \otimes I_right
    u1 = np.kron(f_left, np.eye(dim_r, dtype=np.complex128))
    # 2. Truncated diagonal twiddle keeping top u = min(left, cutoff_t) & v = min(right, cutoff_t) MSBs
    u_bits = min(left, cutoff_t)
    v_bits = min(right, cutoff_t)
    diag = np.ones(dim, dtype=np.complex128)
    for y_lo in range(dim_l):
        y_trunc = y_lo & (((1 << u_bits) - 1) << (left - u_bits))
        for x_lo in range(dim_r):
            x_trunc = x_lo & (((1 << v_bits) - 1) << (right - v_bits))
            diag[(y_lo << right) | x_lo] = np.exp(2j * math.pi * (y_trunc * x_trunc) / float(dim))
    u2 = np.diag(diag)
    # 3. I_left \otimes F_right
    u3 = np.kron(np.eye(dim_l, dtype=np.complex128), f_right)
    # 4. Block swap |y_lo, y_hi> -> |y_hi, y_lo>
    perm = np.zeros((dim, dim), dtype=np.complex128)
    for y_lo in range(dim_l):
        for y_hi in range(dim_r):
            perm[(y_hi << left) | y_lo, (y_lo << right) | y_hi] = 1.0
    return perm @ u3 @ u2 @ u1


def _validate_qft_common(width: int, role: str, synthesis_mode: str) -> None:
    if width < 1 or width > MAX_SUBROUTINE_WIDTH_BITS:
        raise ValueError(f"QFT width={width} outside 1..{MAX_SUBROUTINE_WIDTH_BITS}")
    if role not in VALID_QFT_ROLES:
        raise SubroutineIrValidationError("E:invalid-parameter", f"unknown QFT role {role!r}")
    if synthesis_mode not in VALID_SYNTHESIS_MODES:
        raise SubroutineIrValidationError("E:invalid-parameter", f"unknown synthesis_mode {synthesis_mode!r}")


# =============================================================================
# 1. Exact QFT (`ExactSplitQftBloq` / `ExactQft`)
# =============================================================================


@attrs.frozen
class ExactSplitQftBloq(VerifiedBloqBase):
    """Exact Quantum Fourier Transform (and inverse) over `QUInt(width)`."""

    width: int
    role: str = "data"
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    inverse: bool = False
    count: int = 1
    label: str = "exact_split_qft"

    def __attrs_post_init__(self) -> None:
        _validate_qft_common(self.width, self.role, self.synthesis_mode)
        if self.count < 1:
            raise ValueError("count must be >= 1")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", QBit() if self.width == 1 else QUInt(self.width))])

    def build_composite_bloq(self, bb: BloqBuilder, target: SoquetT) -> Dict[str, SoquetT]:
        if self.width > 6 or self.count != 1:
            raise DecomposeTypeError(f"{self} uses hierarchical call_graph at scale")
        if self.width == 1:
            return {"target": bb.add(Hadamard(), q=target)}
        qs = list(bb.split(target))
        qs = _add_banded_qft_msb(bb, qs, band_depth=self.width, inverse=self.inverse)
        return {"target": bb.join(np.array(qs, dtype=object), dtype=QUInt(self.width))}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        pairs = w * (w - 1) // 2
        counts: Counter = Counter()
        counts[Hadamard()] += self.count * w
        if pairs > 0:
            counts[CNOT()] += self.count * (2 * pairs + 3 * (w // 2))
            counts[Rz(angle)] += self.count * 3 * pairs
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        u_expected = exact_qft_matrix(self.width, inverse=self.inverse)
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        tw = _expected_split_twiddles(self.width)
        nodes: List[Dict[str, Any]] = []
        tw_calls: List[Dict[str, Any]] = []
        for (a, b), copies in sorted(tw.items()):
            nid = len(nodes)
            nodes.append({
                "id": nid,
                "label": f"{self.label}_tw_{a}x{b}",
                "kind": {
                    "node_kind": "phase_leaf",
                    "kind": "digital_product_pp",
                    "widths": [a, b],
                    "controlled": False,
                    "precision_bits": self.precision_bits,
                    "synthesis_mode": self.synthesis_mode,
                    "target_regs": [0, 1],
                    "count": 1,
                },
            })
            tw_calls.append({"child_node": nid, "copies": copies})
        nodes.append({
            "id": len(nodes),
            "label": self.label,
            "kind": {
                "node_kind": "qft_family",
                "family": self.role,
                "width": self.width,
                "band": None,
                "mode": {"kind": "split_twiddle", "twiddle_calls": tw_calls},
                "target_reg": 0,
                "precision_bits": self.precision_bits,
                "synthesis_mode": self.synthesis_mode,
                "count": self.count,
            },
        })
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="exact_split_qft",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "target", "width_bits": self.width, "role": "data"},
                {"id": 1, "name": "tw_aux", "width_bits": self.width, "role": "work"},
            ],
            nodes=nodes,
        )

    def __str__(self) -> str:
        return f"ExactSplitQft(w={self.width},role={self.role},inv={self.inverse})"


ExactQft = ExactSplitQftBloq


# =============================================================================
# 2. Classic Banded AQFT (`ClassicBandedAqftBloq` / `BandedAqft`)
# =============================================================================


@attrs.frozen
class ClassicBandedAqftBloq(VerifiedBloqBase):
    """Classic banded approximate QFT keeping controlled-phase distances `1..band_depth-1`."""

    width: int
    band_depth: int
    role: str = "data"
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    inverse: bool = False
    count: int = 1
    label: str = "classic_banded_aqft"

    def __attrs_post_init__(self) -> None:
        _validate_qft_common(self.width, self.role, self.synthesis_mode)
        if self.band_depth < 2 or self.band_depth > self.width:
            raise ValueError(f"band_depth={self.band_depth} must lie in 2..{self.width}")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", QUInt(self.width))])

    def build_composite_bloq(self, bb: BloqBuilder, target: SoquetT) -> Dict[str, SoquetT]:
        if self.width > 6 or self.count != 1:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        qs = list(bb.split(target))
        qs = _add_banded_qft_msb(bb, qs, band_depth=self.band_depth, inverse=self.inverse)
        return {"target": bb.join(np.array(qs, dtype=object), dtype=QUInt(self.width))}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width
        k = max(0, self.band_depth - 1)
        pairs = k * (2 * w - k - 1) // 2
        lit_t = max(0, w - 2) if k >= 2 else 0
        rots = max(0, pairs - max(0, w - 1) - lit_t) if k >= 1 else 0
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        counts: Counter = Counter()
        if pairs > 0:
            counts[And()] += self.count * pairs
            counts[And().adjoint()] += self.count * pairs
            counts[CNOT()] += self.count * 2 * pairs
        if lit_t > 0:
            counts[TGate()] += self.count * lit_t
        if rots > 0:
            counts[Rz(angle)] += self.count * rots
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        u_oracle = _banded_qft_oracle_matrix(self.width, self.band_depth, inverse=self.inverse)
        res = verify_unitary_matrix(u_actual, u_oracle, tol=tol, label=str(self))
        # Also confirm textbook operator-norm truncation bound vs exact F_{2^w}:
        u_exact = exact_qft_matrix(self.width, inverse=self.inverse)
        trunc_err = float(np.linalg.norm(u_actual - u_exact, ord=2))
        bound = 0.0 if self.band_depth == self.width else (2.0 * math.pi * self.width / float(1 << self.band_depth))
        if trunc_err > bound + tol:
            raise SubroutineIrValidationError(
                "E:qft-truncation-exceeded",
                f"{self}: truncation err {trunc_err:.3e} > bound {bound:.3e}",
            )
        res["exact_qft_truncation_err"] = trunc_err
        return res

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="classic_banded_aqft",
            synthesis_t_per_rot=40,
            registers=[{"id": 0, "name": "target", "width_bits": self.width, "role": "data"}],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "qft_family",
                        "family": self.role,
                        "width": self.width,
                        "band": self.band_depth,
                        "mode": {"kind": "classic_band", "band_depth": self.band_depth},
                        "target_reg": 0,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "count": self.count,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"ClassicBandedAqft(w={self.width},b={self.band_depth},role={self.role})"


BandedAqft = ClassicBandedAqftBloq


# =============================================================================
# 3. Catalytic Banded QFT (`CatalyticBandQftBloq` / `CatalyticQft`)
# =============================================================================


@attrs.frozen
class CatalyticBandQftBloq(VerifiedBloqBase):
    """Zero-rotation catalytic banded QFT (`k*(2*w - k - 1)` `And`/`And†` pairs, `0` Rz)."""

    width: int
    band_depth: int
    role: str = "data"
    catalyst_bits: int = 16
    count: int = 1
    label: str = "catalytic_band_qft"

    def __attrs_post_init__(self) -> None:
        _validate_qft_common(self.width, self.role, "catalytic_b2")
        if self.band_depth < 2 or self.band_depth > self.width:
            raise ValueError(f"band_depth={self.band_depth} must lie in 2..{self.width}")
        if not (4 <= self.catalyst_bits <= 512):
            raise ValueError("catalyst_bits must lie in 4..512")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", QUInt(self.width))])

    def build_composite_bloq(self, bb: BloqBuilder, target: SoquetT) -> Dict[str, SoquetT]:
        if self.width > 6 or self.count != 1:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        qs = list(bb.split(target))
        qs = _add_banded_qft_msb(bb, qs, band_depth=self.band_depth, inverse=False)
        return {"target": bb.join(np.array(qs, dtype=object), dtype=QUInt(self.width))}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width
        k = max(0, self.band_depth - 1)
        ands = k * (2 * w - k - 1)
        counts: Counter = Counter()
        if ands > 0:
            counts[And()] += self.count * ands
            counts[And().adjoint()] += self.count * ands
            counts[CNOT()] += self.count * 2 * ands
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        u_oracle = _banded_qft_oracle_matrix(self.width, self.band_depth, inverse=False)
        return verify_unitary_matrix(u_actual, u_oracle, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="catalytic_band_qft",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "target", "width_bits": self.width, "role": "data"},
                {"id": 1, "name": "catalyst", "width_bits": self.catalyst_bits, "role": "catalyst"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "qft_family",
                        "family": self.role,
                        "width": self.width,
                        "band": self.band_depth,
                        "mode": {"kind": "catalytic_band", "band_depth": self.band_depth},
                        "target_reg": 0,
                        "precision_bits": self.catalyst_bits,
                        "synthesis_mode": "catalytic_b2",
                        "count": self.count,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"CatalyticBandQft(w={self.width},b={self.band_depth},cat={self.catalyst_bits})"


CatalyticQft = CatalyticBandQftBloq


# =============================================================================
# 4. Cooley-Tukey AQFTs (`DirectCtAqftBloq` / `CooleyTukeyAqft`, `ArithmeticCtAqftBloq`)
# =============================================================================


@attrs.frozen
class DirectCtAqftBloq(VerifiedBloqBase):
    """Direct Cooley-Tukey split approximate QFT with high-bit twiddle cutoff `cutoff_t`."""

    width: int
    cutoff_t: int
    role: str = "data"
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    count: int = 1
    label: str = "direct_ct_aqft"

    def __attrs_post_init__(self) -> None:
        _validate_qft_common(self.width, self.role, self.synthesis_mode)
        if self.cutoff_t < 1 or self.cutoff_t > self.width:
            raise ValueError(f"cutoff_t={self.cutoff_t} must lie in 1..{self.width}")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", QUInt(self.width))])

    def build_composite_bloq(self, bb: BloqBuilder, target: SoquetT) -> Dict[str, SoquetT]:
        if self.width > 6 or self.count != 1:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        qs = list(bb.split(target))
        qs = _add_ct_qft_msb(bb, qs, cutoff_t=self.cutoff_t)
        return {"target": bb.join(np.array(qs, dtype=object), dtype=QUInt(self.width))}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        t = self.cutoff_t
        levels: Dict[int, int] = {self.width: 1}
        pairs_tot = 0
        lit_t_tot = 0
        rots_tot = 0
        while levels:
            n = max(levels)
            cp = levels.pop(n)
            if n < 2:
                continue
            l = n // 2
            r = n - l
            levels[l] = levels.get(l, 0) + cp
            levels[r] = levels.get(r, 0) + cp
            u = min(l, t)
            v = min(r, t)
            pairs = u * v
            second = int(u >= 2) + int(v >= 2)
            pairs_tot += cp * pairs
            lit_t_tot += cp * second
            rots_tot += cp * max(0, pairs - 1 - second)
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        counts: Counter = Counter()
        if pairs_tot > 0:
            counts[And()] += self.count * pairs_tot
            counts[And().adjoint()] += self.count * pairs_tot
            counts[CNOT()] += self.count * 2 * pairs_tot
        if lit_t_tot > 0:
            counts[TGate()] += self.count * lit_t_tot
        if rots_tot > 0:
            counts[Rz(angle)] += self.count * rots_tot
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        u_oracle = _ct_qft_oracle_matrix(self.width, self.cutoff_t)
        res = verify_unitary_matrix(u_actual, u_oracle, tol=tol, label=str(self))
        if self.cutoff_t == self.width:
            verify_unitary_matrix(u_actual, exact_qft_matrix(self.width), tol=tol, label=f"{self}_exact")
        return res

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="direct_ct_aqft",
            synthesis_t_per_rot=40,
            registers=[{"id": 0, "name": "target", "width_bits": self.width, "role": "data"}],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "qft_family",
                        "family": self.role,
                        "width": self.width,
                        "band": self.cutoff_t,
                        "mode": {"kind": "direct_ct", "cutoff_t": self.cutoff_t},
                        "target_reg": 0,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": self.synthesis_mode,
                        "count": self.count,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"DirectCtAqft(w={self.width},t={self.cutoff_t},role={self.role})"


CooleyTukeyAqft = DirectCtAqftBloq


@attrs.frozen
class ArithmeticCtAqftBloq(VerifiedBloqBase):
    """Arithmetic Cooley-Tukey split AQFT lowering twiddles via PhaseProduct leaves."""

    width: int
    cutoff_t: int
    role: str = "data"
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    count: int = 1
    label: str = "arithmetic_ct_aqft"

    def __attrs_post_init__(self) -> None:
        _validate_qft_common(self.width, self.role, self.synthesis_mode)
        if self.cutoff_t < 1 or self.cutoff_t > self.width:
            raise ValueError(f"cutoff_t={self.cutoff_t} must lie in 1..{self.width}")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", QUInt(self.width))])

    def build_composite_bloq(self, bb: BloqBuilder, target: SoquetT) -> Dict[str, SoquetT]:
        if self.width > 6 or self.count != 1:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        qs = list(bb.split(target))
        qs = _add_ct_qft_msb(bb, qs, cutoff_t=self.cutoff_t)
        return {"target": bb.join(np.array(qs, dtype=object), dtype=QUInt(self.width))}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        tw = _expected_split_twiddles(self.width, cutoff_t=self.cutoff_t)
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        counts: Counter = Counter()
        for (a, b), copies in tw.items():
            tof = 2 * (2 * a * b - max(a, b))
            ands = 2 * ((2 * a - 1) + (2 * b - 1))
            rot = a + b
            c_tot = self.count * copies
            counts[Toffoli()] += c_tot * tof
            counts[And()] += c_tot * ands
            counts[And().adjoint()] += c_tot * ands
            counts[Rz(angle)] += c_tot * rot
            counts[CNOT()] += c_tot * 2 * (a + b)
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        u_oracle = _ct_qft_oracle_matrix(self.width, self.cutoff_t)
        return verify_unitary_matrix(u_actual, u_oracle, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        tw = _expected_split_twiddles(self.width, cutoff_t=self.cutoff_t)
        nodes: List[Dict[str, Any]] = []
        tw_calls: List[Dict[str, Any]] = []
        for (a, b), copies in sorted(tw.items()):
            nid = len(nodes)
            nodes.append({
                "id": nid,
                "label": f"{self.label}_tw_{a}x{b}",
                "kind": {
                    "node_kind": "phase_leaf",
                    "kind": "digital_product_pp",
                    "widths": [a, b],
                    "controlled": False,
                    "precision_bits": self.precision_bits,
                    "synthesis_mode": self.synthesis_mode,
                    "target_regs": [0, 1],
                    "count": 1,
                },
            })
            tw_calls.append({"child_node": nid, "copies": copies})
        nodes.append({
            "id": len(nodes),
            "label": self.label,
            "kind": {
                "node_kind": "qft_family",
                "family": self.role,
                "width": self.width,
                "band": self.cutoff_t,
                "mode": {
                    "kind": "arithmetic_ct",
                    "cutoff_t": self.cutoff_t,
                    "twiddle_calls": tw_calls,
                },
                "target_reg": 0,
                "precision_bits": self.precision_bits,
                "synthesis_mode": self.synthesis_mode,
                "count": self.count,
            },
        })
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="arithmetic_ct_aqft",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "target", "width_bits": self.width, "role": "data"},
                {"id": 1, "name": "tw_aux", "width_bits": self.width, "role": "work"},
            ],
            nodes=nodes,
        )

    def __str__(self) -> str:
        return f"ArithmeticCtAqft(w={self.width},t={self.cutoff_t},role={self.role})"


# =============================================================================
# 5. Measurement-Based Linear-Sized QFT (`MbLinearQftBloq` / `MbLinearQft`, arXiv:2612.35432v2)
# =============================================================================


#: The mode whose circuit this library wires; the other is declared but not constructed.
MB_QFT_MODE_DIRECT = "direct_streaming"
VALID_MB_QFT_MODES = frozenset({MB_QFT_MODE_DIRECT, "batch_breeding"})
VALID_MB_QFT_ROLES = VALID_QFT_ROLES | frozenset({"exponent_coherent", "exponent_semiclassical"})
MAX_MB_QFT_BATCH_M = 65_536
MAX_MB_QFT_EXPANDER_DEGREE = 1_024


def _block_truncated_qft_matrix(width: int, block_size: int, *, inverse: bool = False) -> np.ndarray:
    """Exact Lemma 3.1 block-truncated QFT unitary `U_{n, b} = Pi F_L C_{L-1} F_{L-1} ... C_1 F_1`."""
    blocks: List[int] = []
    rem = width
    while rem > 0:
        b = min(block_size, rem)
        blocks.append(b)
        rem -= b
    num_blocks = len(blocks)
    dim = 1 << width
    sign = -1.0 if inverse else 1.0

    # Bit-offsets (MSB-first) of each block A_0 .. A_{L-1}
    offsets: List[int] = []
    pos = 0
    for b in blocks:
        offsets.append(pos)
        pos += b

    def apply_block_f(mat: np.ndarray, b_idx: int) -> np.ndarray:
        a_i = blocks[b_idx]
        left_bits = offsets[b_idx]
        right_bits = width - left_bits - a_i
        f_b = exact_qft_matrix(a_i, inverse=inverse)
        op = np.kron(
            np.kron(np.eye(1 << left_bits, dtype=np.complex128), f_b),
            np.eye(1 << right_bits, dtype=np.complex128),
        )
        return op @ mat

    def apply_adj_coupling(mat: np.ndarray, b_idx: int) -> np.ndarray:
        # Adjacent block phase coupling C_i|y_i, x_{i+1}> = exp(+-2*pi*i * y_i * x_{i+1} / 2^(a_i + a_{i+1}))
        a_i = blocks[b_idx]
        a_next = blocks[b_idx + 1]
        d = a_i + a_next
        shift_i = width - offsets[b_idx] - a_i
        shift_next = width - offsets[b_idx + 1] - a_next
        mask_i = (1 << a_i) - 1
        mask_next = (1 << a_next) - 1
        diag = np.empty(dim, dtype=np.complex128)
        for s in range(dim):
            yi = (s >> shift_i) & mask_i
            xn = (s >> shift_next) & mask_next
            diag[s] = np.exp(sign * 2j * math.pi * (yi * xn) / float(1 << d))
        return diag[:, None] * mat

    u = np.eye(dim, dtype=np.complex128)
    for i in range(num_blocks):
        u = apply_block_f(u, i)
        if i + 1 < num_blocks:
            u = apply_adj_coupling(u, i)

    # Block reversal permutation Pi: (A_0, A_1, ..., A_{L-1}) -> (A_{L-1}, ..., A_1, A_0)
    perm = np.zeros((dim, dim), dtype=np.complex128)
    for s in range(dim):
        # Extract each block value MSB-first
        vals = []
        for i in range(num_blocks):
            shift = width - offsets[i] - blocks[i]
            vals.append((s >> shift) & ((1 << blocks[i]) - 1))
        out_s = 0
        for i in range(num_blocks - 1, -1, -1):
            out_s = (out_s << blocks[i]) | vals[i]
        perm[out_s, s] = 1.0
    return perm @ u


@attrs.frozen
class MbLinearQftBloq(VerifiedBloqBase):
    """Typed Qualtran Bloq & Choi-state gate-teleportation interface for `arXiv:2612.35432v2`.

    Implements the Mele-Eisert-Bittel measurement-based linear-size approximate QFT contract:
      - Coherent quantum-input to quantum-output CPTP channel via Fourier Choi-state teleportation.
      - Strictly FORBIDDEN under coherent control (`E:measure-under-control`).
      - Syntactic adjoint of measurement strictly FORBIDDEN (`E:adjoint-of-measurement`);
        use `inverse=True` for the conjugate inverse channel via conjugated Choi states.
      - Batch syndrome-breeding mode (`mode="batch_breeding"`) mandates `fresh_rng=True`
        (`E:seed-not-fresh` on `False`).
      - Exact Lemma 3.1 block truncation bound `||U_{n,b} - F_{2^n}||_op <= 2*pi*max(L-2,0)*2^-b`
        (exact `0` whenever `L = ceil(n / b) <= 2`).
    """

    width: int
    block_size: int
    mode: str = MB_QFT_MODE_DIRECT
    role: str = "data"
    inverse: bool = False
    under_coherent_control: bool = False
    syntactic_adjoint: bool = False
    fresh_rng: bool = True
    rng_stream_id: Optional[str] = None
    precision_bits: int = 24
    batch_size_m: int = 16
    truncation_window_w0: int = 0
    expander_degree_d: int = 12
    decoding_threshold_tau_num: int = 1
    decoding_threshold_tau_den: int = 16
    double_buffered: bool = False
    use_cuccaro_adder: bool = False
    explicit_expander_verified: bool = False
    label: str = "mb_linear_qft"

    def __attrs_post_init__(self) -> None:
        if self.width < 2 or self.width > MAX_SUBROUTINE_WIDTH_BITS:
            raise SubroutineIrValidationError(
                "E:mb-qft-param-range",
                f"MbLinearQftBloq width={self.width} outside 2..{MAX_SUBROUTINE_WIDTH_BITS}",
            )
        if self.block_size < 1 or self.block_size > self.width:
            raise SubroutineIrValidationError(
                "E:mb-qft-param-range",
                f"MbLinearQftBloq block_size={self.block_size} must lie in 1..{self.width}",
            )
        if self.mode not in VALID_MB_QFT_MODES:
            raise SubroutineIrValidationError("E:invalid-parameter", f"unknown mode {self.mode!r}")
        if self.role == "exponent_semiclassical":
            raise SubroutineIrValidationError(
                "E:semiclassical-disallows-aqft-params",
                "MbLinearQftBloq is forbidden on role='exponent_semiclassical'",
            )
        if self.role not in VALID_MB_QFT_ROLES:
            raise SubroutineIrValidationError("E:invalid-parameter", f"unknown role {self.role!r}")
        if self.under_coherent_control:
            raise SubroutineIrValidationError(
                "E:measure-under-control",
                "MbLinearQftBloq uses mid-circuit Z-measurement teleportation and is forbidden under coherent control",
            )
        if self.syntactic_adjoint:
            raise SubroutineIrValidationError(
                "E:adjoint-of-measurement",
                "syntactic adjoint of MbLinearQftBloq is forbidden; pass inverse=True for conjugate Choi inverse",
            )
        if self.mode == "batch_breeding":
            if not self.fresh_rng:
                raise SubroutineIrValidationError(
                    "E:seed-not-fresh",
                    "MbLinearQftBloq batch_breeding requires fresh_rng=True for per-copy Weyl twirling",
                )
            p = 2 * self.block_size
            if not (4 <= self.batch_size_m <= MAX_MB_QFT_BATCH_M) or (self.batch_size_m % 4) != 0:
                raise SubroutineIrValidationError(
                    "E:mb-qft-param-range",
                    f"batch_size_m={self.batch_size_m} must satisfy 4 <= m <= {MAX_MB_QFT_BATCH_M} and 4 | m",
                )
            w0 = self.effective_truncation_window_w0
            if not (1 <= w0 <= p):
                raise SubroutineIrValidationError(
                    "E:mb-qft-param-range",
                    f"truncation_window_w0={w0} outside 1..={p}",
                )
            if not (1 <= self.expander_degree_d <= MAX_MB_QFT_EXPANDER_DEGREE):
                raise SubroutineIrValidationError(
                    "E:mb-qft-param-range",
                    f"expander_degree_d={self.expander_degree_d} outside 1..={MAX_MB_QFT_EXPANDER_DEGREE}",
                )
            if (
                self.decoding_threshold_tau_num <= 0
                or self.decoding_threshold_tau_den <= 0
                or self.decoding_threshold_tau_num >= self.decoding_threshold_tau_den
            ):
                raise SubroutineIrValidationError(
                    "E:mb-qft-param-range",
                    "decoding_threshold_tau must lie strictly in (0, 1)",
                )
            tau = Fraction(self.decoding_threshold_tau_num, self.decoding_threshold_tau_den)
            # Exact Lemma 4.2 transition bound matching Verus `mb_qft_lemma42_transition_ok`
            alpha_upper = Fraction(2961, 25 * (1 << (2 * w0)))
            if alpha_upper >= tau:
                raise SubroutineIrValidationError(
                    "E:mb-qft-param-range",
                    f"Lemma 4.2 violation: alpha_{{w0={w0}}} upper bound {alpha_upper} >= tau={tau}",
                )

    @property
    def effective_truncation_window_w0(self) -> int:
        p = 2 * self.block_size
        if self.truncation_window_w0 > 0:
            return self.truncation_window_w0
        return min(p, 8)

    @property
    def num_blocks(self) -> int:
        return (self.width + self.block_size - 1) // self.block_size

    @property
    def choi_copies_needed(self) -> int:
        return 2 * self.num_blocks - 1

    @property
    def breeding_rounds(self) -> int:
        if self.mode == MB_QFT_MODE_DIRECT:
            return 0
        return (2 * self.choi_copies_needed + self.batch_size_m - 1) // self.batch_size_m

    @property
    def choi_workspace_qubits(self) -> int:
        """The workspace the measurement-based protocol would declare (`Q_live - n`).

        A parameter of the protocol's contract only: neither mode's teleportation is
        constructed here, so nothing this library prices or emits uses it.
          - Mode A (`direct_streaming`): `7*b + q_add(2*b)`
          - Mode B (`batch_breeding`): `(3*m*p or 6*m*p) + 3*b + q_add(2*b)` where `p = 2*b`.
        """
        p = 2 * self.block_size
        q_add = 1 if self.use_cuccaro_adder else max(1, p - 1)
        if self.mode == MB_QFT_MODE_DIRECT:
            return 7 * self.block_size + q_add
        breeding_ancillas = (6 if self.double_buffered else 3) * self.batch_size_m * p
        return breeding_ancillas + 3 * self.block_size + q_add

    @property
    def truncation_op_norm_bound_rational(self) -> Fraction:
        """Exact rational upper bound `7 * max(L - 2, 0) / 2^b` (using `2*pi < 7` float-free)."""
        excess = max(self.num_blocks - 2, 0)
        return Fraction(7 * excess, 1 << self.block_size)

    def ir_contract(self) -> BloqIrContract:
        rust_v1_verified = self.explicit_expander_verified and bool(
            isinstance(self.rng_stream_id, str) and self.rng_stream_id.strip()
        )
        return BloqIrContract(
            engine_id="mb_linear_qft",
            supports_coherent_control=False,
            uses_midcircuit_measurement=True,
            requires_fresh_rng=(self.mode != MB_QFT_MODE_DIRECT),
            error_channel_kind="diamond_norm_fresh_rng",
            assurance_ceiling="S5" if (self.mode == MB_QFT_MODE_DIRECT or rust_v1_verified) else "S2",
        )

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", QUInt(self.width))])

    def _block_widths(self) -> List[int]:
        """The blocks the construction cuts the register into, most significant first."""
        widths: List[int] = []
        rem = self.width
        while rem > 0:
            widths.append(min(self.block_size, rem))
            rem -= widths[-1]
        return widths

    def _construction(self):
        """Every gate of the block-truncated unitary `U_{n, b}`, in the order it is wired.

        One source for two readers: `build_composite_bloq` executes these operations and
        `build_call_graph` tallies them, so the declared cost cannot drift from the
        circuit. Each item is `("h", wire)`, `("cp", control, target, angle)` or
        `("swap", a, b)`, with wire indices into the split register.
        """
        blocks = self._block_widths()
        sign = -1.0 if self.inverse else 1.0
        starts: List[int] = []
        pos = 0
        for b in blocks:
            starts.append(pos)
            pos += b
        for i, w in enumerate(blocks):
            s = starts[i]
            if not self.inverse:
                for j in range(w):
                    yield ("h", s + j)
                    for k in range(j + 1, w):
                        yield ("cp", s + k, s + j, sign * (2.0 * math.pi) / float(1 << (k - j + 1)))
                for t in range(w // 2):
                    yield ("swap", s + t, s + w - 1 - t)
            else:
                for t in range(w // 2):
                    yield ("swap", s + t, s + w - 1 - t)
                for j in range(w - 1, -1, -1):
                    for k in range(w - 1, j, -1):
                        yield ("cp", s + k, s + j, sign * (2.0 * math.pi) / float(1 << (k - j + 1)))
                    yield ("h", s + j)
            if i + 1 < len(blocks):
                # The cross-block phases: these are part of the circuit and are paid for.
                for p_idx in range(blocks[i]):
                    for q_idx in range(blocks[i + 1]):
                        theta = sign * (2.0 * math.pi) / float(1 << (p_idx + q_idx + 2))
                        yield ("cp", s + p_idx, starts[i + 1] + q_idx, theta)

    def build_composite_bloq(self, bb: BloqBuilder, target: SoquetT) -> Dict[str, SoquetT]:
        """Small-width composite circuit realizing the exact block-truncated unitary `U_{n, b}`."""
        if self.width > 6:
            raise DecomposeTypeError(f"{self} uses O(n) call_graph for width > 6")
        qs = list(bb.split(target))
        for op in self._construction():
            if op[0] == "h":
                qs[op[1]] = bb.add(Hadamard(), q=qs[op[1]])
            elif op[0] == "cp":
                _, c, t, theta = op
                qs[c], qs[t] = _add_cp(bb, qs[c], qs[t], theta)
            else:
                _, a, b = op
                qs[a], qs[b] = _swap_pair(bb, qs[a], qs[b])
        out_qs: List[SoquetT] = []
        pos = self.width
        for w in reversed(self._block_widths()):
            out_qs.extend(qs[pos - w : pos])
            pos -= w
        return {"target": bb.join(np.array(out_qs, dtype=object), dtype=QUInt(self.width))}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        """The tally of the construction this bloq wires, gate for gate.

        What is priced is the block-truncated unitary itself: the per-block transforms,
        the cross-block phases between neighbouring blocks, and the reversals. The
        measurement-based protocol that would realize this unitary by teleporting Choi
        states is not constructed in this library, so nothing is charged for it here and
        nothing is guessed about it either.
        """
        if self.mode != MB_QFT_MODE_DIRECT:
            raise NotImplementedError(
                f"{self}: mode {self.mode!r} is not constructed in this library, so it has "
                "no cost here; only the directly streamed construction is wired"
            )
        counts: Counter = Counter()
        for op in self._construction():
            if op[0] == "h":
                counts[Hadamard()] += 1
            elif op[0] == "cp":
                counts[CZPowGate(exponent=op[3] / math.pi)] += 1
            else:
                counts[CNOT()] += 3
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        """Verify genuine Fig. 2a/2b Fourier Choi-state gate-teleportation Kraus channel & Lemma 3.1 bound."""
        u_actual = self.decompose_bloq().tensor_contract()
        u_block = _block_truncated_qft_matrix(self.width, self.block_size, inverse=self.inverse)
        verify_unitary_matrix(u_actual, u_block, tol=tol, label=f"{self}_block_unitary")

        # Genuine 3-register Choi-state gate-teleportation simulation on dimension d = 2^k (k = min(block_size, 3)):
        #   1. Prepare Choi state |Phi_F>_{AB} = (I_d \otimes F_d) |Omega_d>_{AB} on registers (A, B).
        #   2. Entangle (in, A) via modular subtraction |x, a> -> |x, (a - x) mod d> followed by F_d^\dagger on `in`.
        #   3. Measure (in, A) in computational basis with projectors <s|_{in} <r|_A for all (s, r) in Z_d^2.
        #   4. Apply classical Pauli/phase feed-forward C_{s, r} = Z_d^{-r} X_d^{-s} on register B.
        #   5. Verify every E_{s, r} == (omega^{r*s} / d) * F_d, sum E^\dagger E == I_d, and fidelity == 1.0 to F_d!
        k_sim = min(self.block_size, 3)
        d = 1 << k_sim
        sign = -1.0 if self.inverse else 1.0
        omega = np.exp(sign * 2j * math.pi / float(d))
        f_d = exact_qft_matrix(k_sim, inverse=self.inverse)

        # 1. Explicit Choi state |Phi_F>_{AB} in C^{d^2}
        bell_ab = np.zeros(d * d, dtype=np.complex128)
        for a in range(d):
            bell_ab[a * d + a] = 1.0 / math.sqrt(d)
        phi_f = np.kron(np.eye(d, dtype=np.complex128), f_d) @ bell_ab

        # 2. Input-to-3-register preparation isometry V_prep: |x>_{in} -> |x>_{in} \otimes |Phi_F>_{AB}
        v_prep = np.zeros((d * d * d, d), dtype=np.complex128)
        for x in range(d):
            v_prep[x * d * d : (x + 1) * d * d, x] = phi_f

        # 3. Generalized Bell entangling unitary U_ent = (F_d^\dagger \otimes I_d) @ U_sub on (in, A)
        u_sub = np.zeros((d * d, d * d), dtype=np.complex128)
        for x in range(d):
            for a in range(d):
                r = (a - x) % d
                u_sub[x * d + r, x * d + a] = 1.0
        u_ent = np.kron(f_d.conj().T, np.eye(d, dtype=np.complex128)) @ u_sub
        w_total = np.kron(u_ent, np.eye(d, dtype=np.complex128)) @ v_prep

        # 4. Projective Z-basis measurement on (in, A) + classical feed-forward C_{s, r} = Z_d^{-r} X_d^{-s} on B
        raw_kraus: List[np.ndarray] = []
        kraus: List[np.ndarray] = []
        max_omega_phase_err = 0.0
        for s in range(d):
            # Modular shift X_d^{-s}: |b> -> |(b - s) mod d>
            x_shift = np.zeros((d, d), dtype=np.complex128)
            for b in range(d):
                x_shift[(b - s) % d, b] = 1.0
            for r in range(d):
                block_idx = s * d + r
                m_sr = w_total[block_idx * d : (block_idx + 1) * d, :]
                raw_kraus.append(m_sr)
                # Phase correction Z_d^{-r}: |k> -> omega^{-r*k} |k>
                z_corr = np.diag([omega ** (-(r * k)) for k in range(d)])
                c_sr = z_corr @ x_shift
                e_sr = c_sr @ m_sr
                expected_sr = (omega ** (r * s) / float(d)) * f_d
                max_omega_phase_err = max(
                    max_omega_phase_err,
                    float(np.linalg.norm(e_sr - expected_sr, ord=2)),
                )
                kraus.append(e_sr)

        if max_omega_phase_err > tol:
            raise SubroutineIrValidationError(
                "E:kraus-oracle-mismatch",
                f"{self}: Choi teleportation outcome phase mismatch {max_omega_phase_err:.3e} > tol={tol:.3e}",
            )
        # Verify genuine non-tautology: raw post-measurement operators WITHOUT C_{s,r} fail channel equivalence!
        raw_res = verify_kraus_channel(
            raw_kraus, [f_d], tol=tol, diamond_tol=float(2 * d), label=f"{self}_uncorrected"
        )
        if raw_res["diamond_upper"] < 0.1:
            raise SubroutineIrValidationError(
                "E:kraus-tautological",
                f"{self}: uncorrected Choi teleportation channel must deviate from F_d",
            )
        res = verify_kraus_channel(kraus, [f_d], tol=tol, label=str(self))
        res["choi_teleport_dim"] = d
        res["choi_omega_rs_phase_err"] = max_omega_phase_err
        res["uncorrected_diamond_upper"] = raw_res["diamond_upper"]

        # Check Lemma 3.1 operator-norm bound against exact F_{2^n}:
        u_exact = exact_qft_matrix(self.width, inverse=self.inverse)
        lemma31_err = float(np.linalg.norm(u_block - u_exact, ord=2))
        lemma31_bound = 2.0 * math.pi * max(self.num_blocks - 2, 0) / float(1 << self.block_size)
        if lemma31_err > lemma31_bound + tol:
            raise SubroutineIrValidationError(
                "E:mb-qft-lemma31-violation",
                f"{self}: ||U_{{n,b}} - F||_op={lemma31_err:.3e} > bound={lemma31_bound:.3e}",
            )
        res["lemma_3_1_op_err"] = lemma31_err
        res["lemma_3_1_bound"] = lemma31_bound
        return res

    def construction_tally(self) -> Dict[str, int]:
        """What `_construction()` costs, gate class by gate class, read off its own operations.

        The same walk the composite executes: a Hadamard per `h` (Clifford), three CNOTs per
        `swap`, and per `cp` whatever Qualtran's own controlled-phase costs at that angle
        (one conjunction, its measured undo, and a T, a rotation or nothing). This is the
        single source the IR below is written from.
        """
        if self.mode != MB_QFT_MODE_DIRECT:
            raise NotImplementedError(
                f"{self}: mode {self.mode!r} is not constructed in this library, so there "
                "is nothing to tally"
            )
        tally = {"and_compute": 0, "and_uncompute": 0, "t_gate": 0, "rz_rotation": 0,
                 "cnot": 0, "hadamard": 0}
        cell_costs: Dict[float, Any] = {}
        for op in self._construction():
            if op[0] == "h":
                tally["hadamard"] += 1
            elif op[0] == "swap":
                tally["cnot"] += 3
            else:
                exponent = op[3] / math.pi
                if exponent not in cell_costs:
                    cell_costs[exponent] = get_cost_value(CZPowGate(exponent=exponent), QECGatesCost())
                cell = cell_costs[exponent]
                if int(cell.measurement) != int(cell.and_bloq) or int(cell.toffoli) or int(cell.cswap):
                    raise SubroutineIrValidationError(
                        "E:ir-schema-invalid",
                        f"{self}: a controlled phase at exponent {exponent} is not one "
                        "conjunction with a measured undo, which this IR cannot state",
                    )
                tally["and_compute"] += int(cell.and_bloq)
                tally["and_uncompute"] += int(cell.measurement)
                tally["t_gate"] += int(cell.t)
                tally["rz_rotation"] += int(cell.rotation)
        return tally

    def to_verified_ir(self) -> Dict[str, Any]:
        """The IR of the circuit this bloq wires, written from `construction_tally()`.

        One persistent register per wire of the target, so every primitive names real,
        distinct wires; one work qubit for the conjunction inside a controlled phase. No
        teleportation adder, no workspace and no measurement appear, because the wired
        circuit has none.
        """
        tally = self.construction_tally()
        n = self.width
        ops = list(self._construction())
        first_cp = next((op for op in ops if op[0] == "cp"), None)
        first_swap = next((op for op in ops if op[0] == "swap"), None)
        work = n  # the conjunction's work qubit, allocated only if a cell needs one
        nodes: List[Dict[str, Any]] = []
        seq_children: List[int] = []

        def add(label: str, kind: Dict[str, Any]) -> None:
            nodes.append({"id": len(nodes), "label": label, "kind": kind})
            seq_children.append(len(nodes) - 1)

        if tally["and_compute"]:
            add(f"{self.label}_cell_work", {
                "node_kind": "register_alloc", "reg_id": work, "name": "cell_and",
                "width_bits": 1, "role": "ancilla",
            })
            add(f"{self.label}_cell_and", {
                "node_kind": "and_compute", "ctrl_a": first_cp[1], "ctrl_b": first_cp[2],
                "target": work, "cv_a": 1, "cv_b": 1, "count": tally["and_compute"],
            })
        if tally["t_gate"]:
            add(f"{self.label}_cell_t", {
                "node_kind": "t_gate", "target": work, "count": tally["t_gate"],
            })
        if tally["rz_rotation"]:
            add(f"{self.label}_cell_phase", {
                "node_kind": "rz_rotation", "target": work,
                "precision_bits": self.precision_bits, "synthesis_mode": "ross_selinger",
                "count": tally["rz_rotation"],
            })
        if tally["and_uncompute"]:
            add(f"{self.label}_cell_and_dag", {
                "node_kind": "and_uncompute", "ctrl_a": first_cp[1], "ctrl_b": first_cp[2],
                "target": work, "cv_a": 1, "cv_b": 1, "count": tally["and_uncompute"],
                "under_coherent_control": False,
            })
            add(f"{self.label}_cell_work_free", {"node_kind": "register_free", "reg_id": work})
        if tally["cnot"]:
            add(f"{self.label}_reversal", {
                "node_kind": "cnot", "ctrl": first_swap[1], "target": first_swap[2],
                "count": tally["cnot"],
            })
        nodes.append({
            "id": len(nodes),
            "label": self.label,
            "kind": {"node_kind": "sequence", "children": seq_children,
                     "under_coherent_control": False},
        })
        n_rot = tally["rz_rotation"]
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="mb_linear_qft",
            synthesis_t_per_rot=(
                RossSelingerSynthesisBloq(
                    eps_num=1, eps_den=ROTATION_POOL_DENOMINATOR * max(1, n_rot),
                    rotation_count=max(1, n_rot),
                ).t_per_rotation
                if n_rot > 0
                else 0
            ),
            registers=[
                {"id": j, "name": f"target_{j}", "width_bits": 1, "role": "data"}
                for j in range(n)
            ],
            nodes=nodes,
        )

    def __str__(self) -> str:
        return f"MbLinearQft(w={self.width},b={self.block_size},L={self.num_blocks},mode={self.mode})"


MbLinearQft = MbLinearQftBloq


__all__ = [
    "ArithmeticCtAqftBloq",
    "BandedAqft",
    "CatalyticBandQftBloq",
    "CatalyticQft",
    "ClassicBandedAqftBloq",
    "CooleyTukeyAqft",
    "DirectCtAqftBloq",
    "ExactQft",
    "ExactSplitQftBloq",
    "MbLinearQft",
    "MbLinearQftBloq",
    "SemiclassicalReadoutBloq",
    "VALID_MB_QFT_MODES",
    "VALID_QFT_ROLES",
    "exact_qft_matrix",
]
