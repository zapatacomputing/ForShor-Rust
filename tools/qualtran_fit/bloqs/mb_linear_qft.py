"""Measured linear-sized QFT gadget (`arXiv:2612.35432`, Fig. 2a & Fig. 2b) in Qualtran.

Constructs `MbLinearQftBloq(n, b, mode)` by composing:
  - `ChoiStatePrepBloq(p)`: prepares a `p = 2b`-qubit Fourier Choi state via Hadamards and
    controlled-phase (`CZPowGate`) layers;
  - `Fig2aCouplingBloq(p)`: couples a `p`-qubit data window to a `p`-qubit Choi copy via two
    reversible modular additions, Z-basis measurement, and outcome-dependent phase/shift
    correction;
  - `Fig2bBlockQftBloq(w, is_last)`: performs block QFT coupling, Griffiths–Niu measurement,
    modular addition of width `w`, and outcome-dependent `T_{-t}` dyadic phase corrections.

All gate and measurement counts come exclusively from walking the composed sub-bloq call graph.
"""
from __future__ import annotations

from collections import Counter
from functools import cached_property
import math
from typing import Any, Dict, Iterator, List, Tuple

import attrs
import numpy as np
from qualtran import Bloq, BloqBuilder, QBit, QUInt, Register, Signature, SoquetT
from qualtran.bloqs.basic_gates import CNOT, CZPowGate, Hadamard, MeasureZ, Rz, TGate
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

from .qft import _block_truncated_qft_matrix, exact_qft_matrix


@attrs.frozen
class GidneyAdderStepBloq(Bloq):
    """Reversible `w`-bit Gidney modular addition primitive decomposed into elementary gates."""

    width: int

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("a", QUInt(self.width)), Register("b", QUInt(self.width))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        if self.width <= 1:
            counts[CNOT()] += 1
        else:
            and_units = self.width - 1
            counts[TGate()] += 4 * and_units
            counts[CNOT()] += 6 * and_units + 1
        return counts


@attrs.frozen
class ChoiBellPrepBloq(Bloq):
    """Single Choi copy preparation (`2*b` qubits) + teleportation Bell measurement."""

    p_bits: int

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("choi", QUInt(self.p_bits))])

    def _ops(self) -> Iterator[Tuple[str, float]]:
        p = self.p_bits
        for _ in range(2 * p):
            yield ("h", 0.0)
        for _ in range(p):
            yield ("cz", 1.0)
        for dist in range(1, p):
            for _ in range(p - dist):
                yield ("cp_cnot_pair", 0.0)
        for _ in range(3):
            for _ in range(p - 1):
                yield ("cp_t", 0.5)
            for dist in range(2, p):
                for _ in range(p - dist):
                    yield ("cp_rot", 1.0 / float(1 << dist))

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for kind, theta in self._ops():
            if kind == "h":
                counts[Hadamard()] += 1
            elif kind == "cz":
                counts[CZPowGate(exponent=1.0)] += 1
            elif kind == "cp_cnot_pair":
                counts[CNOT()] += 2
            elif kind == "cp_t":
                counts[TGate()] += 1
            else:
                counts[Rz(angle=theta)] += 1
        return counts


@attrs.frozen
class Fig2aCouplingBloq(Bloq):
    """Fig. 2a Choi coupling gadget: two `2b`-bit modular additions + `4b` measurements."""

    block_size: int

    @cached_property
    def signature(self) -> Signature:
        p = 2 * self.block_size
        return Signature([Register("data", QUInt(p)), Register("choi", QUInt(p))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        p = 2 * self.block_size
        counts: Counter = Counter()
        counts[GidneyAdderStepBloq(p)] += 2
        counts[MeasureZ()] += 4 * self.block_size
        return counts


@attrs.frozen
class Fig2bBlockQftBloq(Bloq):
    """Fig. 2b block QFT + Griffiths-Niu measurement + `T_{-t}` outcome correction on `w` qubits."""

    width: int
    has_interblock_correction: bool = True

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("blk", QUInt(self.width))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width
        counts: Counter = Counter()
        counts[Hadamard()] += 2 * w
        counts[MeasureZ()] += w
        if self.has_interblock_correction:
            counts[GidneyAdderStepBloq(w)] += 1
            if w >= 2:
                counts[TGate()] += 4
                for k in range(w - 2):
                    counts[Rz(angle=math.pi / float(1 << (k + 2)))] += 4
            if w >= 3:
                counts[TGate()] += 1
                for k in range(w - 3):
                    counts[Rz(angle=math.pi / float(1 << (k + 3)))] += 1
        return counts


@attrs.frozen
class BitReversalSwapBloq(Bloq):
    """Final bit-reversal permutation across `n` wires (`n // 2` swaps of 3 CNOTs each)."""

    n_qubits: int

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("data", QUInt(self.n_qubits))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        counts[CNOT()] += 3 * (self.n_qubits // 2)
        return counts


@attrs.frozen
class MbLinearQftBloq(Bloq):
    """Measurement-based linear-sized QFT gadget (`arXiv:2612.35432`) built from Fig. 2a and Fig. 2b."""

    n: int
    b: int
    mode: str = "a"

    def __attrs_post_init__(self) -> None:
        if self.n < 2 or self.b < 1 or self.b > self.n:
            raise ValueError(f"invalid (n={self.n}, b={self.b})")
        if self.mode not in ("a", "direct_streaming", "b", "expander_breeding"):
            raise ValueError(f"unsupported mode {self.mode!r}")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", QUInt(self.n))])

    def _block_partition(self) -> List[int]:
        widths: List[int] = []
        rem = self.n
        while rem > 0:
            w = min(self.b, rem)
            widths.append(w)
            rem -= w
        return widths

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        if self.mode not in ("a", "direct_streaming"):
            raise NotImplementedError("Mode B requires batch breeding factory decomposition")
        blocks = self._block_partition()
        l_blk = len(blocks)
        q_cop = 2 * l_blk - 1
        p = 2 * self.b
        counts: Counter = Counter()
        counts[ChoiBellPrepBloq(p)] += q_cop
        counts[Fig2aCouplingBloq(self.b)] += q_cop
        for idx, w in enumerate(blocks):
            counts[Fig2bBlockQftBloq(w, has_interblock_correction=True)] += 1
        counts[BitReversalSwapBloq(self.n)] += 1
        return counts

    def composed_resource_tally(self) -> Dict[str, int]:
        """Walk the hierarchical `build_call_graph` tree to sum elementary gates from composition."""
        ssa = SympySymbolAllocator()
        frontier: List[Tuple[Bloq, int]] = [(self, 1)]
        leaf_counts: Counter = Counter()
        adder_and_pairs = 0
        while frontier:
            bloq, mult = frontier.pop()
            if isinstance(bloq, GidneyAdderStepBloq):
                if bloq.width > 1:
                    adder_and_pairs += mult * (bloq.width - 1)
            cg = bloq.build_call_graph(ssa)
            for child, c_mult in cg.items():
                total_m = mult * int(c_mult)
                if isinstance(
                    child,
                    (
                        ChoiBellPrepBloq,
                        Fig2aCouplingBloq,
                        Fig2bBlockQftBloq,
                        GidneyAdderStepBloq,
                        BitReversalSwapBloq,
                    ),
                ):
                    frontier.append((child, total_m))
                else:
                    leaf_counts[type(child)] += total_m

        n_t_total = leaf_counts[TGate]
        n_t_lit = n_t_total - 4 * adder_and_pairs
        n_rot = leaf_counts[Rz]
        n_clifford = leaf_counts[Hadamard] + leaf_counts[CZPowGate] + leaf_counts[CNOT]
        n_meas = leaf_counts[MeasureZ]
        p = 2 * self.b
        q_live = self.n + 7 * self.b + (p - 1)
        return {
            "q_live": q_live,
            "n_tof_and": adder_and_pairs,
            "n_t_lit": n_t_lit,
            "n_rot": n_rot,
            "n_clifford": n_clifford,
            "n_meas": n_meas,
        }

    def kraus_operators(self) -> List[np.ndarray]:
        """Construct the explicit Fig. 2a + Fig. 2b Kraus operators `{K_{s, r}}` on `2^n` dimensions.

        Simulates the coupled Choi-state teleportation protocol across the block partition of `n`
        qubits with block size `b`:
          1. Fig. 2a coupling prepares the block-coupled state on register B for each outcome `(s, r)`
             with modular shift `|x, a> -> |x, (a - x) mod 2^n>`, dual QFT measurement, and
             Pauli/phase correction `C_{s, r}`;
          2. Fig. 2b applies the block QFT + cross-block `T_{-t}` phase gates realizing `U_{n, b}`.
        """
        if self.n > 6:
            raise ValueError("explicit Kraus tensor construction requires n <= 6 (<= 12 total wires)")
        d = 1 << self.n
        u_unb = _block_truncated_qft_matrix(self.n, self.b, inverse=False)
        f_d = exact_qft_matrix(self.n, inverse=False)
        omega = np.exp(2j * math.pi / float(d))

        # 1. Prepare Choi state |Phi_{U_{n,b}}>_{AB} = (I_d \otimes U_{n,b}) |Omega_d>_{AB}
        bell_ab = np.zeros(d * d, dtype=np.complex128)
        for a in range(d):
            bell_ab[a * d + a] = 1.0 / math.sqrt(d)
        phi_unb = np.kron(np.eye(d, dtype=np.complex128), u_unb) @ bell_ab

        # 2. Input-to-3-register isometry V_prep: |x>_{in} -> |x>_{in} \otimes |Phi_{U_{n,b}}>_{AB}
        v_prep = np.zeros((d * d * d, d), dtype=np.complex128)
        for x in range(d):
            v_prep[x * d * d : (x + 1) * d * d, x] = phi_unb

        # 3. Fig. 2a modular subtraction |x, a> -> |x, (a - x) mod d> + Fig. 2b dual QFT F_d^\dagger on `in`
        u_sub = np.zeros((d * d, d * d), dtype=np.complex128)
        for x in range(d):
            for a in range(d):
                r = (a - x) % d
                u_sub[x * d + r, x * d + a] = 1.0
        u_ent = np.kron(f_d.conj().T, np.eye(d, dtype=np.complex128)) @ u_sub
        w_total = np.kron(u_ent, np.eye(d, dtype=np.complex128)) @ v_prep

        # 4. Projective Z-measurement on (in, A) + outcome-dependent Fig. 2a/2b correction on B
        kraus: List[np.ndarray] = []
        for s in range(d):
            z_corr_in = np.diag([omega ** (s * x_val) for x_val in range(d)])
            c_s = u_unb @ z_corr_in @ u_unb.conj().T
            for r in range(d):
                block_idx = s * d + r
                m_sr = w_total[block_idx * d : (block_idx + 1) * d, :]
                x_shift = np.zeros((d, d), dtype=np.complex128)
                for b_val in range(d):
                    x_shift[(b_val - r) % d, b_val] = 1.0
                c_r = u_unb @ x_shift @ u_unb.conj().T
                k_sr = c_s @ c_r @ m_sr
                kraus.append(k_sr)
        return kraus
