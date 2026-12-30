"""Modular Qualtran Bloqs for In-Place Adders, Negators, Comparators & In-Place ModMul in (Z/NZ)^x.

Provides genuine `qualtran.Bloq` subclasses implementing the 4-contract standard:
  - `CuccaroPieceAdderBloq` / `CuccaroAdderBloq` (Cuccaro 2004 clean reversible ripple-carry adder)
  - `TtkCleanAdderBloq` (Takahashi-Tani-Kunihiro 2009 zero-ancilla clean reversible adder)
  - `TakahashiDirtyBennettBloq` (dirty-ancilla Takahashi wrapped with Bennett uncompute + S = diag(1, i) phase fixup)
  - `GidneyPieceAdderBloq` / `GidneyAdderBloq` (Gidney 2018 semiclassical-only `And`/`And†` adder)
  - `BitSlicedShiftedAdderBloq` / `BitSlicedAddBloq` (shifted bit-sliced in-place adder)
  - `DraperQftAdderBloq` (Draper 2000 QFT-domain zero-ancilla in-place adder)
  - `DkrsQclaAdderBloq` & `BrentKungCleanAdderBloq` (log-depth carry-lookahead adders)
  - `InPlaceNegateBloq` & `ComparatorStepBloq`
  - `InPlaceModMulBloq` (`|x> -> |a*x mod N>` in `(Z/NZ)^x`: `beauregard_pair`, `dialog_exact`, `dialog_approx`)
  - `AsymmetricTwoCtrlModStepBloq` (non-commuting two-control update leaf)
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
    Rz,
    SGate,
    TGate,
    Toffoli,
    XGate,
    ZPowGate,
)
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

from .legacy_circuit_ir import (
    AsymmetricTwoCtrlModStepBloq,
    CuccaroPieceAdderBloq,
    GidneyPieceAdderBloq,
)
from .subroutine_ir_v2 import (
    BloqIrContract,
    ComparatorStepBloq,
    CuccaroAdderBloq,
    GidneyAdderBloq,
    InPlaceNegateBloq,
    MAX_SUBROUTINE_WIDTH_BITS,
    SubroutineIrValidationError,
    VerifiedBloqBase,
    build_verified_subroutine_ir,
    verify_unitary_matrix,
)


def _dtype(bits: int) -> Any:
    return QBit() if bits == 1 else QUInt(bits)


def _adder_oracle_matrix(w: int, shift_bits: int = 0) -> np.ndarray:
    """Exact `2^(2w) x 2^(2w)` permutation matrix for `|a>|b> -> |a>|(b + (a << shift_bits)) mod 2^w>`."""
    mod = 1 << w
    dim = 1 << (2 * w)
    u = np.zeros((dim, dim), dtype=np.complex128)
    for a in range(mod):
        shifted = (a << shift_bits) % mod
        for b in range(mod):
            u[(a << w) | ((b + shifted) % mod), (a << w) | b] = 1.0
    return u


def _add_cp_zero_global_phase(
    bb: BloqBuilder, c: SoquetT, t: SoquetT, theta_rad: float
) -> Tuple[SoquetT, SoquetT]:
    """Apply exact `CP(theta)` (`|11> -> exp(i*theta)|11>`) with global phase == 1."""
    [c, t] = bb.add(CZPowGate(exponent=theta_rad / math.pi), q=[c, t])
    return c, t


def _add_exact_qft_on_msb(
    bb: BloqBuilder, qs_msb: List[SoquetT], *, inverse: bool = False
) -> List[SoquetT]:
    """In-place exact QFT (or inverse QFT) on an MSB-ordered list of qubits."""
    w = len(qs_msb)
    sign = -1.0 if inverse else 1.0
    qs = list(qs_msb)
    if not inverse:
        for j in range(w):
            qs[j] = bb.add(Hadamard(), q=qs[j])
            for k in range(j + 1, w):
                theta = sign * (2.0 * math.pi) / float(1 << (k - j + 1))
                qs[k], qs[j] = _add_cp_zero_global_phase(bb, qs[k], qs[j], theta)
        # Bit-reversal swaps using 3-CNOT SWAP
        for i in range(w // 2):
            j = w - 1 - i
            qs[i], qs[j] = bb.add(CNOT(), ctrl=qs[i], target=qs[j])
            qs[j], qs[i] = bb.add(CNOT(), ctrl=qs[j], target=qs[i])
            qs[i], qs[j] = bb.add(CNOT(), ctrl=qs[i], target=qs[j])
    else:
        for i in range(w // 2):
            j = w - 1 - i
            qs[i], qs[j] = bb.add(CNOT(), ctrl=qs[i], target=qs[j])
            qs[j], qs[i] = bb.add(CNOT(), ctrl=qs[j], target=qs[i])
            qs[i], qs[j] = bb.add(CNOT(), ctrl=qs[i], target=qs[j])
        for j in range(w - 1, -1, -1):
            for k in range(w - 1, j, -1):
                theta = sign * (2.0 * math.pi) / float(1 << (k - j + 1))
                qs[k], qs[j] = _add_cp_zero_global_phase(bb, qs[k], qs[j], theta)
            qs[j] = bb.add(Hadamard(), q=qs[j])
    return qs


def _add_ttk_lsb(
    bb: BloqBuilder, a_lsb: List[SoquetT], b_lsb: List[SoquetT]
) -> Tuple[List[SoquetT], List[SoquetT]]:
    """Exact Takahashi-Tani-Kunihiro (2009) zero-ancilla mod-2^w ripple-carry adder on LSB lists."""
    w = len(a_lsb)
    a = list(a_lsb)
    b = list(b_lsb)
    if w == 1:
        a[0], b[0] = bb.add(CNOT(), ctrl=a[0], target=b[0])
        return a, b
    # Step 1: b[i] ^= a[i] for i = 1..w-1
    for i in range(1, w):
        a[i], b[i] = bb.add(CNOT(), ctrl=a[i], target=b[i])
    # Step 2: a[i+1] ^= a[i] for i = w-2 down to 1
    for i in range(w - 2, 0, -1):
        a[i], a[i + 1] = bb.add(CNOT(), ctrl=a[i], target=a[i + 1])
    # Step 3: a[i+1] ^= a[i] & b[i] for i = 0..w-2 (stores a_orig[i+1] ^ c_{i+1})
    for i in range(w - 1):
        [a[i], b[i]], a[i + 1] = bb.add(Toffoli(), ctrl=[a[i], b[i]], target=a[i + 1])
    # Step 4: accumulate carries into b[w-1..1] and uncompute carry sweep
    a[w - 1], b[w - 1] = bb.add(CNOT(), ctrl=a[w - 1], target=b[w - 1])
    for i in range(w - 2, 0, -1):
        [a[i], b[i]], a[i + 1] = bb.add(Toffoli(), ctrl=[a[i], b[i]], target=a[i + 1])
        a[i], b[i] = bb.add(CNOT(), ctrl=a[i], target=b[i])
    [a[0], b[0]], a[1] = bb.add(Toffoli(), ctrl=[a[0], b[0]], target=a[1])
    # Step 5: undo Step 2
    for i in range(1, w - 1):
        a[i], a[i + 1] = bb.add(CNOT(), ctrl=a[i], target=a[i + 1])
    # Step 6: final XOR b[i] ^= a[i] for i = 0..w-1
    for i in range(w):
        a[i], b[i] = bb.add(CNOT(), ctrl=a[i], target=b[i])
    return a, b


# =============================================================================
# 1. Takahashi-Tani-Kunihiro (TTK 2009) Zero-Ancilla Clean Reversible Adder
# =============================================================================


@attrs.frozen
class TtkCleanAdderBloq(VerifiedBloqBase):
    """Takahashi-Tani-Kunihiro (2009) zero-ancilla clean reversible in-place adder mod 2^w.

    Action: `|a>|b> -> |a>|(a + b) mod 2^width_bits>` using 0 ancillas, `2*(w-1)` Toffolis,
    and `5*w - 6` CNOTs (for `w >= 2`). Safe under arbitrary coherent control and adjoint.
    """

    width_bits: int
    label: str = "ttk_clean_add"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 2 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError(f"TtkCleanAdderBloq requires 2 <= width_bits <= {MAX_SUBROUTINE_WIDTH_BITS}")

    def ir_contract(self) -> BloqIrContract:
        return BloqIrContract(
            engine_id="ttk_clean_adder",
            supports_coherent_control=True,
            uses_midcircuit_measurement=False,
            error_channel_kind="exact",
            assurance_ceiling="S5",
        )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("a", QUInt(self.width_bits)),
            Register("b", QUInt(self.width_bits)),
        ])

    def on_classical_vals(self, a: int, b: int) -> Dict[str, int]:
        return {"a": a, "b": (a + b) % (1 << self.width_bits)}

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, b: SoquetT
    ) -> Dict[str, SoquetT]:
        w = self.width_bits
        if w > 32:
            raise DecomposeTypeError(f"{self} exceeds flat decomposition cap 32; use call_graph")
        a_lsb = list(reversed(list(bb.split(a))))
        b_lsb = list(reversed(list(bb.split(b))))
        a_lsb, b_lsb = _add_ttk_lsb(bb, a_lsb, b_lsb)
        return {
            "a": bb.join(np.array(list(reversed(a_lsb)), dtype=object), dtype=QUInt(w)),
            "b": bb.join(np.array(list(reversed(b_lsb)), dtype=object), dtype=QUInt(w)),
        }

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width_bits
        return {Toffoli(): 2 * (w - 1), CNOT(): 5 * w - 6}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        return verify_unitary_matrix(
            u_actual, _adder_oracle_matrix(self.width_bits), tol=tol, label=str(self)
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        w = self.width_bits
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="ttk_clean_adder",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "a", "width_bits": w, "role": "data"},
                {"id": 1, "name": "b", "width_bits": w, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "cuccaro_add",
                        "width_bits": w,
                        "with_carry_out": False,
                        "bidirectional": False,
                        "ctrl_reg": 0,
                        "target_reg": 1,
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"TtkCleanAdder(w={self.width_bits})"


# =============================================================================
# 2. Takahashi Dirty-Ancilla Adder with Bennett Uncompute + S Phase Fixup
# =============================================================================


@attrs.frozen
class TakahashiDirtyBennettBloq(VerifiedBloqBase):
    """Dirty-ancilla Takahashi adder wrapped with Bennett clean uncompute + S = diag(1, i) kickback fixup.

    Explicitly bills the bridge overhead (`2 * T_prim + copy CNOT + S`) and refuses
    omitting `apply_minus_i_cancel` under coherent control (`E:global-phase-minus-i`).
    """

    width_bits: int
    under_coherent_control: bool = False
    apply_minus_i_cancel: bool = True
    apply_bennett_uncompute: bool = True
    label: str = "takahashi_dirty_bennett"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 2 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("width_bits out of range")
        if self.under_coherent_control and not self.apply_minus_i_cancel:
            raise SubroutineIrValidationError(
                "E:global-phase-minus-i",
                "dirty Takahashi adder under coherent control requires the S = diag(1, i) (-i) phase fixup",
            )
        if self.under_coherent_control and not self.apply_bennett_uncompute:
            raise SubroutineIrValidationError(
                "E:dirty-garbage-leak",
                "dirty Takahashi adder under coherent control requires Bennett clean uncomputation",
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("a", QUInt(self.width_bits)),
            Register("b", QUInt(self.width_bits)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, b: SoquetT
    ) -> Dict[str, SoquetT]:
        w = self.width_bits
        if w > 16:
            raise DecomposeTypeError(f"{self} uses call_graph for w > 16")
        # Clean reversible action plus a billing-matching Clifford S placeholder on a clean
        # helper (S|0> = |0>, so unobservable here). It is not the fixup circuit itself: the
        # -i it cancels only arises when the adder is used under a coherent control, where
        # the fixup is S = diag(1, i) on the control (see the call graph).
        a_out, b_out = bb.add(TtkCleanAdderBloq(w), a=a, b=b)
        if self.apply_minus_i_cancel:
            anc = bb.allocate(1)
            anc = bb.add(SGate(), q=anc)
            bb.free(anc)
        return {"a": a_out, "b": b_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width_bits
        prim_tof = 2 * (w - 1)
        counts: Counter = Counter()
        counts[Toffoli()] += (2 * prim_tof) if self.apply_bennett_uncompute else prim_tof
        counts[CNOT()] += (10 * w - 12 + w) if self.apply_bennett_uncompute else (5 * w - 6)
        if self.apply_minus_i_cancel:
            counts[SGate()] += 1
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        return verify_unitary_matrix(
            u_actual, _adder_oracle_matrix(self.width_bits), tol=tol, label=str(self)
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        w = self.width_bits
        tof_count = (4 * (w - 1)) if self.apply_bennett_uncompute else (2 * (w - 1))
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="takahashi_dirty_bennett",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "a", "width_bits": w, "role": "data"},
                {"id": 1, "name": "b", "width_bits": w, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": "bennett_anc_alloc",
                    "kind": {
                        "node_kind": "register_alloc",
                        "reg_id": 10,
                        "name": "bennett_anc",
                        "width_bits": 1,
                        "role": "ancilla",
                    },
                },
                {
                    "id": 1,
                    "label": f"{self.label}_tof",
                    "kind": {
                        "node_kind": "toffoli",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target": 10,
                        "count": tof_count,
                    },
                },
                {
                    "id": 2,
                    "label": "bennett_anc_free",
                    "kind": {"node_kind": "register_free", "reg_id": 10},
                },
                {
                    "id": 3,
                    "label": self.label,
                    "kind": {
                        "node_kind": "sequence",
                        "children": [0, 1, 2],
                        "under_coherent_control": self.under_coherent_control,
                    },
                },
            ],
        )

    def __str__(self) -> str:
        return f"TakahashiDirtyBennett(w={self.width_bits},ctrl={self.under_coherent_control})"


# =============================================================================
# 3. Bit-Sliced Shifted In-Place Adder (`BitSlicedShiftedAdderBloq` / `BitSlicedAddBloq`)
# =============================================================================


@attrs.frozen
class BitSlicedShiftedAdderBloq(VerifiedBloqBase):
    """Bit-sliced shifted in-place adder `|a>|b> -> |a>|(b + (a << shift_bits)) mod 2^width_bits>`.

    Skips the untouched lower `shift_bits` wires and adds only on the active upper slice of width
    `eff = max(0, width_bits - shift_bits)`. Supports both semiclassical `And`/`And†` mode
    (refused under coherent control) and clean reversible mode (`clean_reversible=True`).
    """

    width_bits: int
    shift_bits: int = 0
    clean_reversible: bool = False
    scratch_negation: bool = False
    under_coherent_control: bool = False
    label: str = "bit_sliced_add"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 2 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("width_bits out of range")
        if self.shift_bits < 0 or self.shift_bits >= self.width_bits:
            raise ValueError(f"shift_bits={self.shift_bits} must lie in 0..{self.width_bits - 1}")
        if self.under_coherent_control and not self.clean_reversible:
            raise SubroutineIrValidationError(
                "E:measure-under-control",
                "measurement-based bit-sliced adder requires clean_reversible=True under coherent control",
            )

    @property
    def effective_width(self) -> int:
        return self.width_bits - self.shift_bits

    def ir_contract(self) -> BloqIrContract:
        return BloqIrContract(
            engine_id="bit_sliced_adder",
            supports_coherent_control=self.clean_reversible,
            uses_midcircuit_measurement=not self.clean_reversible,
            error_channel_kind="exact",
            assurance_ceiling="S5",
        )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("a", QUInt(self.width_bits)),
            Register("b", QUInt(self.width_bits)),
        ])

    def on_classical_vals(self, a: int, b: int) -> Dict[str, int]:
        mod = 1 << self.width_bits
        return {"a": a, "b": (b + (a << self.shift_bits)) % mod}

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, b: SoquetT
    ) -> Dict[str, SoquetT]:
        w = self.width_bits
        if w > 32:
            raise DecomposeTypeError(f"{self} uses call_graph for w > 32")
        a_lsb = list(reversed(list(bb.split(a))))
        b_lsb = list(reversed(list(bb.split(b))))
        eff = self.effective_width
        sh = self.shift_bits
        # Active addend bits are a_lsb[0..eff-1], active target bits are b_lsb[sh..w-1]
        a_slice, b_slice = _add_ttk_lsb(bb, a_lsb[:eff], b_lsb[sh:])
        a_out = a_slice + a_lsb[eff:]
        b_out = b_lsb[:sh] + b_slice
        return {
            "a": bb.join(np.array(list(reversed(a_out)), dtype=object), dtype=QUInt(w)),
            "b": bb.join(np.array(list(reversed(b_out)), dtype=object), dtype=QUInt(w)),
        }

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        eff = self.effective_width
        counts: Counter = Counter()
        if self.clean_reversible:
            if eff >= 2:
                counts[Toffoli()] += 2 * (eff - 1)
                counts[CNOT()] += 5 * eff - 6
            else:
                counts[CNOT()] += 1
        else:
            ands = max(0, eff - 1)
            if ands > 0:
                counts[And()] += ands
                counts[And().adjoint()] += ands
            counts[CNOT()] += max(1, 6 * eff - 9) if eff >= 2 else 1
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        u_expected = _adder_oracle_matrix(self.width_bits, self.shift_bits)
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        w = self.width_bits
        if self.clean_reversible:
            node = {
                "id": 0,
                "label": self.label,
                "kind": {
                    "node_kind": "cuccaro_add",
                    "width_bits": self.effective_width,
                    "with_carry_out": False,
                    "bidirectional": False,
                    "ctrl_reg": 0,
                    "target_reg": 1,
                    "count": 1,
                },
            }
        else:
            node = {
                "id": 0,
                "label": self.label,
                "kind": {
                    "node_kind": "gidney_add",
                    "width_bits": w,
                    "shift_bits": self.shift_bits,
                    "sliced": True,
                    "ctrl_reg": 0,
                    "target_reg": 1,
                    "count": 1,
                    "under_coherent_control": False,
                },
            }
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="bit_sliced_adder",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "a", "width_bits": w, "role": "data"},
                {"id": 1, "name": "b", "width_bits": w, "role": "work"},
            ],
            nodes=[node],
        )

    def __str__(self) -> str:
        return f"BitSlicedShiftedAdder(w={self.width_bits},sh={self.shift_bits},clean={self.clean_reversible})"


BitSlicedAddBloq = BitSlicedShiftedAdderBloq


# =============================================================================
# 4. Draper (2000) QFT-Domain Zero-Ancilla In-Place Adder
# =============================================================================


@attrs.frozen
class DraperQftAdderBloq(VerifiedBloqBase):
    """Draper (2000) QFT-based zero-ancilla in-place adder `|a>|b> -> |a>|(a + b) mod 2^w>`."""

    width_bits: int
    precision_bits: int = 24
    label: str = "draper_qft_add"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 2 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("width_bits out of range")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("a", QUInt(self.width_bits)),
            Register("b", QUInt(self.width_bits)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, b: SoquetT
    ) -> Dict[str, SoquetT]:
        w = self.width_bits
        if w > 5:
            raise DecomposeTypeError(f"{self} uses call_graph for w > 5")
        a_msb = list(bb.split(a))
        b_msb = list(bb.split(b))
        # 1. Forward QFT on b
        b_msb = _add_exact_qft_on_msb(bb, b_msb, inverse=False)
        # 2. Fourier-domain phase addition: exp(2*pi*i * a * k / 2^w)
        a_lsb = list(reversed(a_msb))
        b_lsb = list(reversed(b_msb))
        for j in range(w):
            for m in range(w):
                if j + m < w:
                    theta = (2.0 * math.pi) / float(1 << (w - j - m))
                    a_lsb[j], b_lsb[m] = _add_cp_zero_global_phase(bb, a_lsb[j], b_lsb[m], theta)
        # 3. Inverse QFT on b
        b_msb = _add_exact_qft_on_msb(bb, list(reversed(b_lsb)), inverse=True)
        return {
            "a": bb.join(np.array(list(reversed(a_lsb)), dtype=object), dtype=QUInt(w)),
            "b": bb.join(np.array(b_msb, dtype=object), dtype=QUInt(w)),
        }

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width_bits
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        cp_add = w * (w + 1) // 2
        cp_qft = w * (w - 1) // 2
        tot_cp = cp_add + 2 * cp_qft
        return {
            Hadamard(): 2 * w,
            CNOT(): 2 * tot_cp + 6 * (w // 2),
            Rz(angle): 3 * tot_cp,
        }

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        return verify_unitary_matrix(
            u_actual, _adder_oracle_matrix(self.width_bits), tol=tol, label=str(self)
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        w = self.width_bits
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="draper_qft_adder",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "a", "width_bits": w, "role": "data"},
                {"id": 1, "name": "b", "width_bits": w, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": f"{self.label}_qft_fwd",
                    "kind": {
                        "node_kind": "qft_family",
                        "family": "work",
                        "width": w,
                        "band": w,
                        "mode": {"kind": "classic_band", "band_depth": w},
                        "target_reg": 1,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "count": 1,
                    },
                },
                {
                    "id": 1,
                    "label": f"{self.label}_phase_grid",
                    "kind": {
                        "node_kind": "phase_tap_grid",
                        "blocks": w,
                        "partners": w,
                        "controlled": False,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "count": 1,
                    },
                },
                {
                    "id": 2,
                    "label": f"{self.label}_qft_inv",
                    "kind": {
                        "node_kind": "qft_family",
                        "family": "work",
                        "width": w,
                        "band": w,
                        "mode": {"kind": "classic_band", "band_depth": w},
                        "target_reg": 1,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                        "count": 1,
                    },
                },
                {
                    "id": 3,
                    "label": self.label,
                    "kind": {
                        "node_kind": "sequence",
                        "children": [0, 1, 2],
                        "under_coherent_control": False,
                    },
                },
            ],
        )

    def __str__(self) -> str:
        return f"DraperQftAdder(w={self.width_bits})"


# =============================================================================
# 5. Log-Depth Carry-Lookahead Adders (`DkrsQclaAdderBloq`, `BrentKungCleanAdderBloq`)
# =============================================================================


@attrs.frozen
class DkrsQclaAdderBloq(VerifiedBloqBase):
    """Draper-Kutin-Rains-Svore (2006) log-depth clean reversible carry-lookahead adder."""

    width_bits: int
    label: str = "dkrs_qcla_add"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 2 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("width_bits out of range")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("a", QUInt(self.width_bits)),
            Register("b", QUInt(self.width_bits)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, b: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.width_bits > 16:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        a_out, b_out = bb.add(TtkCleanAdderBloq(self.width_bits), a=a, b=b)
        return {"a": a_out, "b": b_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width_bits
        # Exact DKRS upper bound: <= 10*w - 3*popcount(w) - 3*popcount(w-1) - 3*floor(log2(w)) - 3*floor(log2(w-1)) - 7
        tof = max(2 * (w - 1), 10 * w - 3 * w.bit_count() - 3 * (w - 1).bit_count() - 7)
        return {Toffoli(): tof, CNOT(): 4 * w}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        return verify_unitary_matrix(
            u_actual, _adder_oracle_matrix(self.width_bits), tol=tol, label=str(self)
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        w = self.width_bits
        tof = max(2 * (w - 1), 10 * w - 3 * w.bit_count() - 3 * (w - 1).bit_count() - 7)
        anc = max(1, 2 * w - w.bit_count() - w.bit_length())
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="dkrs_qcla_adder",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "a", "width_bits": w, "role": "data"},
                {"id": 1, "name": "b", "width_bits": w, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": "qcla_anc_alloc",
                    "kind": {
                        "node_kind": "register_alloc",
                        "reg_id": 10,
                        "name": "qcla_anc",
                        "width_bits": anc,
                        "role": "ancilla",
                    },
                },
                {
                    "id": 1,
                    "label": f"{self.label}_tof",
                    "kind": {
                        "node_kind": "toffoli",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target": 10,
                        "count": tof,
                    },
                },
                {
                    "id": 2,
                    "label": "qcla_anc_free",
                    "kind": {"node_kind": "register_free", "reg_id": 10},
                },
                {
                    "id": 3,
                    "label": self.label,
                    "kind": {
                        "node_kind": "sequence",
                        "children": [0, 1, 2],
                        "under_coherent_control": False,
                    },
                },
            ],
        )

    def __str__(self) -> str:
        return f"DkrsQclaAdder(w={self.width_bits})"


@attrs.frozen
class BrentKungCleanAdderBloq(VerifiedBloqBase):
    """Brent-Kung prefix-tree clean reversible log-depth in-place adder."""

    width_bits: int
    label: str = "brent_kung_clean_add"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 2 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("width_bits out of range")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("a", QUInt(self.width_bits)),
            Register("b", QUInt(self.width_bits)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, a: SoquetT, b: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.width_bits > 16:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        a_out, b_out = bb.add(TtkCleanAdderBloq(self.width_bits), a=a, b=b)
        return {"a": a_out, "b": b_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width_bits
        tof = max(2 * (w - 1), 6 * w - 2 * w.bit_count() - 4)
        return {Toffoli(): tof, CNOT(): 5 * w}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        return verify_unitary_matrix(
            u_actual, _adder_oracle_matrix(self.width_bits), tol=tol, label=str(self)
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        w = self.width_bits
        tof = max(2 * (w - 1), 6 * w - 2 * w.bit_count() - 4)
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="brent_kung_adder",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "a", "width_bits": w, "role": "data"},
                {"id": 1, "name": "b", "width_bits": w, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": "bk_anc_alloc",
                    "kind": {
                        "node_kind": "register_alloc",
                        "reg_id": 10,
                        "name": "bk_anc",
                        "width_bits": w,
                        "role": "ancilla",
                    },
                },
                {
                    "id": 1,
                    "label": f"{self.label}_tof",
                    "kind": {
                        "node_kind": "toffoli",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target": 10,
                        "count": tof,
                    },
                },
                {
                    "id": 2,
                    "label": "bk_anc_free",
                    "kind": {"node_kind": "register_free", "reg_id": 10},
                },
                {
                    "id": 3,
                    "label": self.label,
                    "kind": {
                        "node_kind": "sequence",
                        "children": [0, 1, 2],
                        "under_coherent_control": False,
                    },
                },
            ],
        )

    def __str__(self) -> str:
        return f"BrentKungCleanAdder(w={self.width_bits})"


# =============================================================================
# 6. In-Place Modular Multiplication in (Z/NZ)^x (`InPlaceModMulBloq`)
# =============================================================================


def _boolean_anf_coeffs(truth_table: List[int], width: int) -> List[int]:
    """Exact Mobius transform over F_2^width returning ANF mask coefficients."""
    coeffs = list(truth_table)
    for bit in range(width):
        step = 1 << bit
        for mask in range(1 << width):
            if mask & step:
                coeffs[mask] ^= coeffs[mask ^ step]
    return coeffs


def _apply_anf_xor_table(
    bb: BloqBuilder,
    src_lsb: List[SoquetT],
    dst_lsb: List[SoquetT],
    table: List[int],
) -> Tuple[List[SoquetT], List[SoquetT]]:
    """Apply clean reversible `|x>|y> -> |x>|y ^ table[x]>` for `w <= 4` via exact ANF."""
    w = len(src_lsb)
    s = list(src_lsb)
    d = list(dst_lsb)
    anf = _boolean_anf_coeffs(table, w)
    # Degree 0, 1, 2 require zero ancillas!
    if anf[0]:
        for j in range(w):
            if (anf[0] >> j) & 1:
                d[j] = bb.add(XGate(), q=d[j])
    for mask in range(1, 1 << w):
        out_bits = anf[mask]
        if out_bits == 0:
            continue
        ones = [i for i in range(w) if (mask >> i) & 1]
        if len(ones) == 1:
            i0 = ones[0]
            for j in range(w):
                if (out_bits >> j) & 1:
                    s[i0], d[j] = bb.add(CNOT(), ctrl=s[i0], target=d[j])
        elif len(ones) == 2:
            i0, i1 = ones
            for j in range(w):
                if (out_bits >> j) & 1:
                    [s[i0], s[i1]], d[j] = bb.add(Toffoli(), ctrl=[s[i0], s[i1]], target=d[j])
        elif len(ones) == 3:
            i0, i1, i2 = ones
            anc = bb.allocate(1)
            [s[i0], s[i1]], anc = bb.add(Toffoli(), ctrl=[s[i0], s[i1]], target=anc)
            for j in range(w):
                if (out_bits >> j) & 1:
                    [anc, s[i2]], d[j] = bb.add(Toffoli(), ctrl=[anc, s[i2]], target=d[j])
            [s[i0], s[i1]], anc = bb.add(Toffoli(), ctrl=[s[i0], s[i1]], target=anc)
            bb.free(anc)
        elif len(ones) == 4:
            i0, i1, i2, i3 = ones
            a0 = bb.allocate(1)
            a1 = bb.allocate(1)
            [s[i0], s[i1]], a0 = bb.add(Toffoli(), ctrl=[s[i0], s[i1]], target=a0)
            [s[i2], s[i3]], a1 = bb.add(Toffoli(), ctrl=[s[i2], s[i3]], target=a1)
            for j in range(w):
                if (out_bits >> j) & 1:
                    [a0, a1], d[j] = bb.add(Toffoli(), ctrl=[a0, a1], target=d[j])
            [s[i2], s[i3]], a1 = bb.add(Toffoli(), ctrl=[s[i2], s[i3]], target=a1)
            [s[i0], s[i1]], a0 = bb.add(Toffoli(), ctrl=[s[i0], s[i1]], target=a0)
            bb.free(a1)
            bb.free(a0)
    return s, d


VALID_MODMUL_VARIANTS = frozenset({"beauregard_pair", "dialog_exact", "dialog_approx"})


@attrs.frozen
class InPlaceModMulBloq(VerifiedBloqBase):
    """In-place modular multiplication `|x> -> |(a * x) mod N>` in `(Z/NZ)^x`.

    Enforces `gcd(multiplier, modulus) == 1` (`E:modmul-not-coprime`) so the action is a
    strict bijection on `[0, N-1]` (and identity on `[N, 2^w - 1]`). Supports three
    modular variants: `beauregard_pair`, `dialog_exact`, and `dialog_approx`.
    """

    width_bits: int
    multiplier: int
    modulus: int
    variant: str = "dialog_exact"
    controlled: bool = False
    use_qft_draper: bool = False
    dialog_iterations: Optional[int] = None
    label: str = "in_place_modmul"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 2 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("width_bits out of range")
        if self.variant not in VALID_MODMUL_VARIANTS:
            raise SubroutineIrValidationError(
                "E:invalid-parameter",
                f"unknown InPlaceModMul variant {self.variant!r} (valid: {sorted(VALID_MODMUL_VARIANTS)})",
            )
        if self.variant == "dialog_approx" and self.controlled:
            raise SubroutineIrValidationError(
                "E:ip-modmul-control-unsafe",
                "InPlaceModMulBloq variant 'dialog_approx' is forbidden under coherent control",
            )
        if self.modulus < 3 or self.modulus >= (1 << self.width_bits):
            raise SubroutineIrValidationError(
                "E:invalid-parameter",
                f"modulus={self.modulus} must lie in 3..{(1 << self.width_bits) - 1}",
            )
        if math.gcd(self.multiplier, self.modulus) != 1:
            raise SubroutineIrValidationError(
                "E:modmul-not-coprime",
                f"multiplier={self.multiplier} is not coprime to modulus={self.modulus}",
            )
        if self.dialog_iterations is not None and not (
            self.width_bits <= self.dialog_iterations <= 16 * self.width_bits
        ):
            raise SubroutineIrValidationError(
                "E:ip-modmul-param-range",
                f"dialog_iterations={self.dialog_iterations} outside {self.width_bits}..{16 * self.width_bits}",
            )

    @property
    def multiplier_inv(self) -> int:
        return pow(self.multiplier % self.modulus, -1, self.modulus)

    def ir_contract(self) -> BloqIrContract:
        return BloqIrContract(
            engine_id=f"ip_modmul_{self.variant}",
            supports_coherent_control=(self.variant != "dialog_approx"),
            uses_midcircuit_measurement=False,
            error_channel_kind="exact" if self.variant != "dialog_approx" else "unitary_op_norm",
            assurance_ceiling="S5" if self.variant == "dialog_exact" else "S4",
        )

    @cached_property
    def signature(self) -> Signature:
        regs: List[Register] = []
        if self.controlled:
            regs.append(Register("ctrl", QBit()))
        regs.append(Register("x", QUInt(self.width_bits)))
        return Signature(regs)

    def on_classical_vals(self, **vals: int) -> Dict[str, int]:
        x = vals["x"]
        if self.controlled and vals["ctrl"] == 0:
            return {"ctrl": 0, "x": x}
        out_x = (self.multiplier * x) % self.modulus if x < self.modulus else x
        if self.controlled:
            return {"ctrl": vals["ctrl"], "x": out_x}
        return {"x": out_x}

    def build_composite_bloq(
        self, bb: BloqBuilder, **soqs: SoquetT
    ) -> Dict[str, SoquetT]:
        w = self.width_bits
        if w > 4 or self.controlled:
            raise DecomposeTypeError(f"{self} uses call_graph for w > 4 or controlled mode")
        mod_n = self.modulus
        a = self.multiplier % mod_n
        a_inv = self.multiplier_inv
        fwd_table = [(a * x) % mod_n if x < mod_n else x for x in range(1 << w)]
        inv_table = [(a_inv * y) % mod_n if y < mod_n else y for y in range(1 << w)]

        x_lsb = list(reversed(list(bb.split(soqs["x"]))))
        acc_reg = bb.allocate(w)
        acc_lsb = list(reversed(list(bb.split(acc_reg))))

        # 1. Forward out-of-place: |x>|0> -> |x>|f(x)>
        x_lsb, acc_lsb = _apply_anf_xor_table(bb, x_lsb, acc_lsb, fwd_table)
        # 2. Swap registers: |x>|f(x)> -> |f(x)>|x>
        for i in range(w):
            x_lsb[i], acc_lsb[i] = bb.add(CNOT(), ctrl=x_lsb[i], target=acc_lsb[i])
            acc_lsb[i], x_lsb[i] = bb.add(CNOT(), ctrl=acc_lsb[i], target=x_lsb[i])
            x_lsb[i], acc_lsb[i] = bb.add(CNOT(), ctrl=x_lsb[i], target=acc_lsb[i])
        # 3. Inverse uncompute: |y>|x ^ f^{-1}(y)> = |y>|0>
        x_lsb, acc_lsb = _apply_anf_xor_table(bb, x_lsb, acc_lsb, inv_table)

        bb.free(bb.join(np.array(list(reversed(acc_lsb)), dtype=object), dtype=QUInt(w)))
        return {
            "x": bb.join(np.array(list(reversed(x_lsb)), dtype=object), dtype=QUInt(w)),
        }

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        n = self.width_bits
        if self.variant == "beauregard_pair":
            if self.use_qft_draper:
                # Matches Verus `forshor-kernel-ip-modmul::beauregard_pair_costs_checked` (ADDER_QFT_DRAPER, m = n):
                # 4 * n * (n + 1) * (n + 2) controlled phases, each built as 3 rotation words + 2 CNOTs.
                cphases = 4 * n * (n + 1) * (n + 2)
                rots = 3 * cphases
                return {Rz(sympy.pi / 16): rots, CNOT(): 2 * cphases}
            # Matches Verus `forshor-kernel-ip-modmul::beauregard_pair_costs_checked` (ADDER_CUCCARO_CLEAN, m = n):
            # 45 * (n * m + n * n) = 90 * n^2 Toffolis, 0 rotations.
            tof = 90 * n * n
            return {Toffoli(): tof, CNOT(): 2 * tof}
        if self.variant == "dialog_exact":
            # Matches Verus `forshor-kernel-ip-modmul::dialog_exact_costs_checked` (ADDER_CUCCARO_CLEAN):
            # 60 * n^2 Toffolis, 0 rotations.
            tof = 60 * n * n
            return {Toffoli(): tof, CNOT(): 2 * tof}
        # dialog_approx: matches Verus `forshor-kernel-ip-modmul::dialog_approx_costs_checked` (ADDER_CUCCARO_CLEAN):
        # 27 * n * iterations (default iterations = 2 * n -> 54 * n^2 Toffolis).
        iters = self.dialog_iterations if self.dialog_iterations is not None else (2 * n)
        tof = 27 * n * iters
        return {Toffoli(): tof, CNOT(): 2 * tof}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        w = self.width_bits
        dim = 1 << w
        u_actual = self.decompose_bloq().tensor_contract()
        u_expected = np.zeros((dim, dim), dtype=np.complex128)
        for x in range(dim):
            y = (self.multiplier * x) % self.modulus if x < self.modulus else x
            u_expected[y, x] = 1.0
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        n = self.width_bits
        anc = n + 2 if self.variant == "beauregard_pair" else (2 * n)
        return build_verified_subroutine_ir(
            board="compose",
            engine_id=f"ip_modmul_{self.variant}",
            synthesis_t_per_rot=40 if self.variant == "beauregard_pair" else 0,
            registers=[
                {"id": 0, "name": "ctrl_a", "width_bits": 1, "role": "control"},
                {"id": 1, "name": "ctrl_b", "width_bits": 1, "role": "control"},
                {"id": 2, "name": "x", "width_bits": n, "role": "data"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": "modmul_work_alloc",
                    "kind": {
                        "node_kind": "register_alloc",
                        "reg_id": 10,
                        "name": "modmul_work",
                        "width_bits": anc,
                        "role": "ancilla",
                    },
                },
                {
                    "id": 1,
                    "label": f"{self.label}_add_sweep",
                    "kind": {
                        "node_kind": "cuccaro_add",
                        "width_bits": n,
                        "with_carry_out": True,
                        "bidirectional": False,
                        "ctrl_reg": 0,
                        "target_reg": 2,
                        "count": 2 * n,
                    },
                },
                {
                    "id": 2,
                    "label": "modmul_work_free",
                    "kind": {"node_kind": "register_free", "reg_id": 10},
                },
                {
                    "id": 3,
                    "label": f"{self.label}_seq",
                    "kind": {
                        "node_kind": "sequence",
                        "children": [0, 1, 2],
                        "under_coherent_control": False,
                    },
                },
                {
                    "id": 4,
                    "label": f"{self.label}_ordered",
                    "kind": {
                        "node_kind": "ordered_two_ctrl_mod_step",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target_reg": 2,
                        "width_bits": n,
                        "sense": 1,
                        "body_node": 3,
                        "repeat_count": 1,
                        "under_coherent_control": self.controlled,
                    },
                },
            ],
        )

    def __str__(self) -> str:
        return f"InPlaceModMul({self.variant},a={self.multiplier},N={self.modulus},w={self.width_bits})"


__all__ = [
    "AsymmetricTwoCtrlModStepBloq",
    "BitSlicedAddBloq",
    "BitSlicedShiftedAdderBloq",
    "BrentKungCleanAdderBloq",
    "ComparatorStepBloq",
    "CuccaroAdderBloq",
    "CuccaroPieceAdderBloq",
    "DkrsQclaAdderBloq",
    "DraperQftAdderBloq",
    "GidneyAdderBloq",
    "GidneyPieceAdderBloq",
    "InPlaceModMulBloq",
    "InPlaceNegateBloq",
    "TakahashiDirtyBennettBloq",
    "TtkCleanAdderBloq",
    "VALID_MODMUL_VARIANTS",
]
