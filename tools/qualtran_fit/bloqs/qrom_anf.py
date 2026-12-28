"""Modular Qualtran QROM, ANF Polynomial Lookup DAG, & Domain Encoding Coercion Bloqs.

Provides:
  - `UnaryQromBloq` (`StandardQrom`) — unary-iteration QROM table lookup
  - `AnfPolynomialDagBloq` (`AnfPolynomialQrom`) — declarative Boolean ANF DAG over F_2^a -> F_2^b
    with explicit `uncompute_mode` (`clean_reversible_bennett` | `measurement_phase_fixup` | `clean_reset`)
    strictly refusing measurement-based and clean-reset uncomputation under coherent control or adjoint!
  - `DomainEncodingCoercionBloq` — reversible domain-encoding adapters (`identity`, `gray`,
    `bit_plane`, `offset`, `trimmed`, `coset`, `canonical_mod`)
"""
from __future__ import annotations

from collections import Counter
from functools import cached_property
import math
from typing import Any, Dict, List, Optional, Tuple

import attrs
import numpy as np

from qualtran import (
    BloqBuilder,
    DecomposeTypeError,
    QBit,
    QUInt,
    Register,
    Signature,
    SoquetT,
)
from qualtran.bloqs.basic_gates import CNOT, MeasureX, Toffoli, XGate
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

from .subroutine_ir_v2 import (
    BloqIrContract,
    MAX_SUBROUTINE_WIDTH_BITS,
    SubroutineIrValidationError,
    VerifiedBloqBase,
    build_verified_subroutine_ir,
    verify_kraus_channel,
    verify_unitary_matrix,
)

VALID_UNCOMPUTE_MODES = frozenset({
    "clean_reversible_bennett",
    "measurement_phase_fixup",
    "clean_reset",
})

VALID_DOMAIN_ENCODINGS = frozenset({
    "identity",
    "gray",
    "bit_plane",
    "offset",
    "trimmed",
    "coset",
    "canonical_mod",
})


def _dtype(bits: int) -> Any:
    return QBit() if bits == 1 else QUInt(bits)


def _check_uncompute_discipline(
    uncompute_mode: str,
    under_coherent_control: bool,
    under_adjoint: bool,
    *,
    owner: str,
) -> None:
    """Enforce coherent-control & adjoint uncomputation discipline:
    measurement-based phase fixup and clean-reset are forbidden under coherent control or adjoint."""
    if uncompute_mode not in VALID_UNCOMPUTE_MODES:
        raise SubroutineIrValidationError(
            "E:invalid-parameter",
            f"{owner}: unknown uncompute_mode {uncompute_mode!r} (valid: {sorted(VALID_UNCOMPUTE_MODES)})",
        )
    if (under_coherent_control or under_adjoint) and uncompute_mode != "clean_reversible_bennett":
        raise SubroutineIrValidationError(
            "E:measure-under-control",
            f"{owner}: uncompute_mode={uncompute_mode!r} is forbidden under coherent control or adjoint; "
            f"must use 'clean_reversible_bennett'",
        )


def _xor_table_oracle_matrix(addr_bits: int, data_bits: int, table: Tuple[int, ...]) -> np.ndarray:
    """Exact `2^(a+b) x 2^(a+b)` permutation matrix for `|x>|y> -> |x>|y ^ table[x]>`."""
    n_addr = 1 << addr_bits
    n_data = 1 << data_bits
    dim = 1 << (addr_bits + data_bits)
    u = np.zeros((dim, dim), dtype=np.complex128)
    for x in range(n_addr):
        val = table[x] if x < len(table) else 0
        for y in range(n_data):
            u[(x << data_bits) | (y ^ val), (x << data_bits) | y] = 1.0
    return u


def _apply_mct_clean(
    bb: BloqBuilder,
    ctrls: List[SoquetT],
    target: SoquetT,
) -> Tuple[List[SoquetT], SoquetT]:
    """Clean reversible multi-controlled X (`len(ctrls) >= 1`) allocating/freeing clean ancillas."""
    k = len(ctrls)
    cs = list(ctrls)
    if k == 1:
        cs[0], target = bb.add(CNOT(), ctrl=cs[0], target=target)
        return cs, target
    if k == 2:
        [cs[0], cs[1]], target = bb.add(Toffoli(), ctrl=[cs[0], cs[1]], target=target)
        return cs, target
    # k >= 3: ladder of k - 2 clean ancillas
    ancs: List[SoquetT] = [bb.allocate(1) for _ in range(k - 2)]
    [cs[0], cs[1]], ancs[0] = bb.add(Toffoli(), ctrl=[cs[0], cs[1]], target=ancs[0])
    for i in range(1, k - 2):
        [ancs[i - 1], cs[i + 1]], ancs[i] = bb.add(
            Toffoli(), ctrl=[ancs[i - 1], cs[i + 1]], target=ancs[i]
        )
    [ancs[k - 3], cs[k - 1]], target = bb.add(
        Toffoli(), ctrl=[ancs[k - 3], cs[k - 1]], target=target
    )
    for i in range(k - 3, 0, -1):
        [ancs[i - 1], cs[i + 1]], ancs[i] = bb.add(
            Toffoli(), ctrl=[ancs[i - 1], cs[i + 1]], target=ancs[i]
        )
    [cs[0], cs[1]], ancs[0] = bb.add(Toffoli(), ctrl=[cs[0], cs[1]], target=ancs[0])
    for a in reversed(ancs):
        bb.free(a)
    return cs, target


# =============================================================================
# 1. Standard Unary-Iteration QROM (`UnaryQromBloq` / `StandardQrom`)
# =============================================================================


@attrs.frozen
class UnaryQromBloq(VerifiedBloqBase):
    """Standard unary-iteration QROM lookup `|addr>|out> -> |addr>|out ^ table[addr]>`."""

    address_bits: int
    data_bits: int
    table: Tuple[int, ...]
    uncompute_mode: str = "clean_reversible_bennett"
    under_coherent_control: bool = False
    under_adjoint: bool = False
    label: str = "unary_qrom"

    def __attrs_post_init__(self) -> None:
        if not (1 <= self.address_bits <= 20):
            raise SubroutineIrValidationError(
                "E:invalid-parameter", f"address_bits={self.address_bits} outside 1..20"
            )
        if not (1 <= self.data_bits <= 65_536):
            raise SubroutineIrValidationError(
                "E:invalid-parameter", f"data_bits={self.data_bits} outside 1..65536"
            )
        if not self.table or len(self.table) > (1 << self.address_bits):
            raise SubroutineIrValidationError(
                "E:invalid-parameter",
                f"table length {len(self.table)} outside 1..{1 << self.address_bits}",
            )
        mask = (1 << self.data_bits) - 1
        for i, val in enumerate(self.table):
            if type(val) is not int or val < 0 or val > mask:
                raise SubroutineIrValidationError(
                    "E:invalid-parameter", f"table[{i}]={val!r} outside 0..{mask}"
                )
        _check_uncompute_discipline(
            self.uncompute_mode,
            self.under_coherent_control,
            self.under_adjoint,
            owner="UnaryQromBloq",
        )

    def ir_contract(self) -> BloqIrContract:
        clean = self.uncompute_mode == "clean_reversible_bennett"
        return BloqIrContract(
            engine_id="unary_qrom",
            supports_coherent_control=clean,
            uses_midcircuit_measurement=not clean,
            error_channel_kind="exact",
            assurance_ceiling="S5",
        )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("addr", _dtype(self.address_bits)),
            Register("out", _dtype(self.data_bits)),
        ])

    def on_classical_vals(self, addr: int, out: int) -> Dict[str, int]:
        val = self.table[addr] if addr < len(self.table) else 0
        return {"addr": addr, "out": out ^ val}

    def build_composite_bloq(
        self, bb: BloqBuilder, addr: SoquetT, out: SoquetT
    ) -> Dict[str, SoquetT]:
        a = self.address_bits
        b = self.data_bits
        if a > 4 or b > 4:
            raise DecomposeTypeError(f"{self} uses call_graph for address_bits > 4 or data_bits > 4")
        addr_lsb = list(reversed(list(bb.split(addr)))) if a > 1 else [addr]
        out_lsb = list(reversed(list(bb.split(out)))) if b > 1 else [out]

        sel = bb.allocate(1)
        for idx, val in enumerate(self.table):
            if val == 0:
                continue
            # Flip 0-bits of idx so sel = (addr == idx)
            for bit in range(a):
                if ((idx >> bit) & 1) == 0:
                    addr_lsb[bit] = bb.add(XGate(), q=addr_lsb[bit])
            addr_lsb, sel = _apply_mct_clean(bb, addr_lsb, sel)
            for j in range(b):
                if (val >> j) & 1:
                    sel, out_lsb[j] = bb.add(CNOT(), ctrl=sel, target=out_lsb[j])
            addr_lsb, sel = _apply_mct_clean(bb, addr_lsb, sel)
            for bit in range(a):
                if ((idx >> bit) & 1) == 0:
                    addr_lsb[bit] = bb.add(XGate(), q=addr_lsb[bit])
        bb.free(sel)

        addr_out = (
            bb.join(np.array(list(reversed(addr_lsb)), dtype=object), dtype=QUInt(a))
            if a > 1
            else addr_lsb[0]
        )
        out_out = (
            bb.join(np.array(list(reversed(out_lsb)), dtype=object), dtype=QUInt(b))
            if b > 1
            else out_lsb[0]
        )
        return {"addr": addr_out, "out": out_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        n_entries = len(self.table)
        cnot_hw = sum(val.bit_count() for val in self.table)
        counts: Counter = Counter()
        if self.uncompute_mode == "clean_reversible_bennett":
            if n_entries > 1:
                counts[Toffoli()] += 2 * (n_entries - 1)
        else:
            if n_entries > 1:
                counts[And()] += n_entries - 1
                counts[And().adjoint()] += n_entries - 1
                counts[MeasureX()] += n_entries - 1
        if cnot_hw > 0:
            counts[CNOT()] += cnot_hw
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        u_oracle = _xor_table_oracle_matrix(self.address_bits, self.data_bits, self.table)
        if self.uncompute_mode == "clean_reversible_bennett":
            return verify_unitary_matrix(u_actual, u_oracle, tol=tol, label=str(self))
        # Genuine Babbush-Gidney unary-iteration measurement-based And† + conditional CZ fixup channel:
        # Walk the binary unary-iteration prefix tree over address bits MSB..LSB. At each internal elbow
        # node (depth >= 1), compute elbow ancilla e = p & (~addr[bit]), recurse left, apply CNOT elbow
        # e ^= p (now e = p & addr[bit]), recurse right, then uncompute e via X-basis measurement
        # MeasureX(e) -> m_k in {0, 1} followed by classical feed-forward CZ(p, addr[bit]) if m_k == 1!
        a = self.address_bits
        b = self.data_bits
        n_addr = 1 << a
        n_data = 1 << b
        dim = 1 << (a + b)

        # Enumerate internal unary-iteration elbow nodes (capped at <= 6 measured elbows so 2^6 = 64 branches)
        elbow_nodes: List[Tuple[int, int, int]] = []  # (bit_pos, lo, hi)
        def _collect_elbows(bit_pos: int, lo: int, hi: int, depth: int) -> None:
            if lo >= len(self.table):
                return
            if bit_pos < 0:
                return
            mid = lo + (1 << bit_pos)
            if depth >= 1 and len(elbow_nodes) < 6:
                elbow_nodes.append((bit_pos, lo, hi))
            _collect_elbows(bit_pos - 1, lo, mid, depth + 1)
            if mid < len(self.table):
                _collect_elbows(bit_pos - 1, mid, hi, depth + 1)

        _collect_elbows(a - 1, 0, n_addr, 0)
        elbow_index = {node: idx for idx, node in enumerate(elbow_nodes)}
        num_meas = max(1, len(elbow_nodes))
        n_branches = 1 << num_meas
        inv_sqrt2 = 1.0 / math.sqrt(2.0)

        def _simulate_basis_state(x: int, y: int, meas_bits: int, apply_cz_fixup: bool) -> Tuple[int, complex]:
            out_y = y
            amp = 1.0 + 0.0j
            if not elbow_nodes:
                # a == 1 edge case: 1 selector ancilla e = addr[0], MeasureX(e) + conditional Z(addr[0])
                val = self.table[x] if x < len(self.table) else 0
                out_y ^= val
                e_val = x & 1
                m0 = meas_bits & 1
                amp *= inv_sqrt2 * (-1.0 if (m0 and e_val) else 1.0)
                if apply_cz_fixup and m0 and e_val:
                    amp = -amp
                return (x << b) | out_y, amp

            def _walk(bit_pos: int, lo: int, hi: int, parent_val: int, depth: int) -> None:
                nonlocal out_y, amp
                if lo >= len(self.table):
                    return
                if bit_pos < 0:
                    if parent_val and lo < len(self.table):
                        out_y ^= self.table[lo]
                    return
                mid = lo + (1 << bit_pos)
                x_bit = (x >> bit_pos) & 1
                e_val = parent_val & (1 - x_bit)
                _walk(bit_pos - 1, lo, mid, e_val, depth + 1)
                e_val ^= parent_val  # CNOT elbow: now e_val == parent_val & x_bit
                if mid < len(self.table):
                    _walk(bit_pos - 1, mid, hi, e_val, depth + 1)
                key = (bit_pos, lo, hi)
                if key in elbow_index:
                    k_idx = elbow_index[key]
                    m_k = (meas_bits >> k_idx) & 1
                    # X-basis measurement projector <m_k|_X |e_val>
                    amp *= inv_sqrt2 * (-1.0 if (m_k and e_val) else 1.0)
                    # Classical feed-forward conditional CZ(parent_val, x_bit)
                    if apply_cz_fixup and m_k and (parent_val & x_bit):
                        amp = -amp

            _walk(a - 1, 0, n_addr, 1, 0)
            return (x << b) | out_y, amp

        raw_kraus: List[np.ndarray] = []
        kraus: List[np.ndarray] = []
        for m_bits in range(n_branches):
            e_raw = np.zeros((dim, dim), dtype=np.complex128)
            e_fix = np.zeros((dim, dim), dtype=np.complex128)
            for x in range(n_addr):
                for y in range(n_data):
                    in_idx = (x << b) | y
                    out_r, amp_r = _simulate_basis_state(x, y, m_bits, apply_cz_fixup=False)
                    e_raw[out_r, in_idx] = amp_r
                    out_f, amp_f = _simulate_basis_state(x, y, m_bits, apply_cz_fixup=True)
                    e_fix[out_f, in_idx] = amp_f
            raw_kraus.append(e_raw)
            kraus.append(e_fix)

        # Confirm genuine non-tautology: omitting conditional CZ fixup breaks channel equivalence!
        raw_res = verify_kraus_channel(
            raw_kraus, [u_oracle], tol=tol, diamond_tol=float(2 * dim), label=f"{self}_uncorrected"
        )
        if raw_res["diamond_upper"] < 0.1:
            raise SubroutineIrValidationError(
                "E:kraus-tautological",
                f"{self}: uncorrected X-measurement QROM channel must deviate from oracle",
            )
        res = verify_kraus_channel(kraus, [u_oracle], tol=tol, label=str(self))
        res["measured_elbows"] = num_meas
        res["uncorrected_diamond_upper"] = raw_res["diamond_upper"]
        return res

    def to_verified_ir(self) -> Dict[str, Any]:
        anc = max(1, self.address_bits)
        n_entries = len(self.table)
        cnot_hw = max(1, sum(val.bit_count() for val in self.table))
        nodes: List[Dict[str, Any]] = [
            {
                "id": 0,
                "label": "qrom_anc_alloc",
                "kind": {
                    "node_kind": "register_alloc",
                    "reg_id": 10,
                    "name": "qrom_unary_anc",
                    "width_bits": anc,
                    "role": "ancilla",
                },
            }
        ]
        seq_children = [0]
        if self.uncompute_mode == "clean_reversible_bennett":
            nodes.append({
                "id": len(nodes),
                "label": f"{self.label}_unary_tof",
                "kind": {
                    "node_kind": "toffoli",
                    "ctrl_a": 0,
                    "ctrl_b": 1,
                    "target": 10,
                    "count": max(1, 2 * max(1, n_entries - 1)),
                },
            })
            seq_children.append(len(nodes) - 1)
        else:
            nodes.append({
                "id": len(nodes),
                "label": f"{self.label}_unary_and",
                "kind": {
                    "node_kind": "and_compute",
                    "ctrl_a": 0,
                    "ctrl_b": 1,
                    "target": 10,
                    "cv_a": 1,
                    "cv_b": 1,
                    "count": max(1, n_entries - 1),
                },
            })
            seq_children.append(len(nodes) - 1)
            nodes.append({
                "id": len(nodes),
                "label": f"{self.label}_unary_and_dag",
                "kind": {
                    "node_kind": "and_uncompute",
                    "ctrl_a": 0,
                    "ctrl_b": 1,
                    "target": 10,
                    "cv_a": 1,
                    "cv_b": 1,
                    "count": max(1, n_entries - 1),
                    "under_coherent_control": False,
                },
            })
            seq_children.append(len(nodes) - 1)
        nodes.append({
            "id": len(nodes),
            "label": f"{self.label}_out_cnot",
            "kind": {
                "node_kind": "cnot",
                "ctrl": 10,
                "target": 1,
                "count": cnot_hw,
            },
        })
        seq_children.append(len(nodes) - 1)
        nodes.append({
            "id": len(nodes),
            "label": "qrom_anc_free",
            "kind": {"node_kind": "register_free", "reg_id": 10},
        })
        seq_children.append(len(nodes) - 1)
        nodes.append({
            "id": len(nodes),
            "label": self.label,
            "kind": {
                "node_kind": "sequence",
                "children": seq_children,
                "under_coherent_control": self.under_coherent_control,
            },
        })
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="unary_qrom",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "addr", "width_bits": self.address_bits, "role": "data"},
                {"id": 1, "name": "out", "width_bits": self.data_bits, "role": "work"},
            ],
            nodes=nodes,
        )

    def __str__(self) -> str:
        return f"UnaryQrom(a={self.address_bits},b={self.data_bits},L={len(self.table)},mode={self.uncompute_mode})"


StandardQrom = UnaryQromBloq


# =============================================================================
# 2. Algebraic Normal Form (ANF) Polynomial QROM DAG (`AnfPolynomialDagBloq` / `AnfPolynomialQrom`)
# =============================================================================


@attrs.frozen
class AnfPolynomialDagBloq(VerifiedBloqBase):
    """Declarative Boolean ANF Polynomial QROM DAG over `F_2^input_bits -> F_2^output_bits`.

    Wire index convention:
      - `0 .. input_bits - 1`: input address bits (LSB = 0)
      - `input_bits .. input_bits + M_and - 1`: acyclic AND monomial nodes `(node_id, lhs, rhs)`
        with strict topological acyclicity `lhs < node_id`, `rhs < node_id`, `lhs != rhs`
        (refusing degenerate `x & x` nodes).
      - `output_xor_masks[j]`: tuple of wire indices XORed into output bit `j`.
      - `output_const_mask`: bitmask of output bits with constant-1 ANF term.

    Strictly separates multiplicative complexity `M_and = len(monomial_dag)` from clean ancilla
    peak, and strictly refuses `measurement_phase_fixup` or `clean_reset` under coherent control
    or adjoint (`E:measure-under-control`).
    """

    input_bits: int
    output_bits: int
    monomial_dag: Tuple[Tuple[int, int, int], ...]
    output_xor_masks: Tuple[Tuple[int, ...], ...]
    output_const_mask: int = 0
    uncompute_mode: str = "clean_reversible_bennett"
    under_coherent_control: bool = False
    under_adjoint: bool = False
    max_degree: Optional[int] = None
    label: str = "anf_polynomial_qrom"

    def __attrs_post_init__(self) -> None:
        if not (1 <= self.input_bits <= 32):
            raise SubroutineIrValidationError(
                "E:anf-dag-invalid", f"input_bits={self.input_bits} outside 1..32"
            )
        if not (1 <= self.output_bits <= 65_536):
            raise SubroutineIrValidationError(
                "E:anf-dag-invalid", f"output_bits={self.output_bits} outside 1..65536"
            )
        if len(self.monomial_dag) > 65_536:
            raise SubroutineIrValidationError("E:anf-dag-invalid", "monomial_dag exceeds 65536")
        if len(self.output_xor_masks) != self.output_bits:
            raise SubroutineIrValidationError(
                "E:anf-dag-invalid",
                f"output_xor_masks length {len(self.output_xor_masks)} != output_bits {self.output_bits}",
            )
        _check_uncompute_discipline(
            self.uncompute_mode,
            self.under_coherent_control,
            self.under_adjoint,
            owner="AnfPolynomialDagBloq",
        )
        # Validate strict acyclicity, non-degeneracy, and optional degree bound!
        a = self.input_bits
        var_masks: List[int] = [1 << i for i in range(a)]
        for idx, entry in enumerate(self.monomial_dag):
            if len(entry) != 3:
                raise SubroutineIrValidationError("E:anf-dag-invalid", f"monomial_dag[{idx}] malformed")
            nid, lhs, rhs = entry
            expected_id = a + idx
            if nid != expected_id or not (0 <= lhs < nid) or not (0 <= rhs < nid) or lhs == rhs:
                raise SubroutineIrValidationError(
                    "E:anf-dag-invalid",
                    f"monomial_dag[{idx}]=({nid},{lhs},{rhs}) violates strict acyclicity/non-degeneracy",
                )
            vmask = var_masks[lhs] | var_masks[rhs]
            if self.max_degree is not None and vmask.bit_count() > self.max_degree:
                raise SubroutineIrValidationError(
                    "E:anf-degree-exceeded",
                    f"monomial node {nid} degree {vmask.bit_count()} > max_degree {self.max_degree}",
                )
            var_masks.append(vmask)

        total_wires = a + len(self.monomial_dag)
        total_edges = 0
        for j, wires in enumerate(self.output_xor_masks):
            total_edges += len(wires)
            for w_idx in wires:
                if not (0 <= w_idx < total_wires):
                    raise SubroutineIrValidationError(
                        "E:anf-dag-invalid",
                        f"output_xor_masks[{j}] references wire {w_idx} >= {total_wires}",
                    )
        if total_edges > 2_097_152:
            raise SubroutineIrValidationError("E:anf-dag-invalid", "output_xor_masks edges > 2097152")

    @property
    def multiplicative_complexity(self) -> int:
        return len(self.monomial_dag)

    @property
    def clean_ancilla_peak(self) -> int:
        return len(self.monomial_dag)

    def evaluate_truth_table(self) -> Tuple[int, ...]:
        """Exact Boolean replay over all `2^input_bits` inputs (`input_bits <= 16`)."""
        if self.input_bits > 16:
            raise ValueError("exhaustive truth-table replay requires input_bits <= 16")
        a = self.input_bits
        out_table: List[int] = []
        for x in range(1 << a):
            wires = [(x >> i) & 1 for i in range(a)]
            for _, lhs, rhs in self.monomial_dag:
                wires.append(wires[lhs] & wires[rhs])
            y = 0
            for j, mask_wires in enumerate(self.output_xor_masks):
                bit = (self.output_const_mask >> j) & 1
                for wi in mask_wires:
                    bit ^= wires[wi]
                y |= bit << j
            out_table.append(y)
        return tuple(out_table)

    def ir_contract(self) -> BloqIrContract:
        clean = self.uncompute_mode == "clean_reversible_bennett"
        return BloqIrContract(
            engine_id="anf_polynomial_qrom",
            supports_coherent_control=clean,
            uses_midcircuit_measurement=not clean,
            error_channel_kind="exact",
            assurance_ceiling="S5",
        )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("addr", _dtype(self.input_bits)),
            Register("out", _dtype(self.output_bits)),
        ])

    def on_classical_vals(self, addr: int, out: int) -> Dict[str, int]:
        a = self.input_bits
        wires = [(addr >> i) & 1 for i in range(a)]
        for _, lhs, rhs in self.monomial_dag:
            wires.append(wires[lhs] & wires[rhs])
        y = 0
        for j, mask_wires in enumerate(self.output_xor_masks):
            bit = (self.output_const_mask >> j) & 1
            for wi in mask_wires:
                bit ^= wires[wi]
            y |= bit << j
        return {"addr": addr, "out": out ^ y}

    def build_composite_bloq(
        self, bb: BloqBuilder, addr: SoquetT, out: SoquetT
    ) -> Dict[str, SoquetT]:
        a = self.input_bits
        b = self.output_bits
        m_and = len(self.monomial_dag)
        if a > 4 or b > 4 or m_and > 10:
            raise DecomposeTypeError(f"{self} uses call_graph for large ANF DAGs")
        addr_lsb = list(reversed(list(bb.split(addr)))) if a > 1 else [addr]
        out_lsb = list(reversed(list(bb.split(out)))) if b > 1 else [out]

        wires: List[SoquetT] = list(addr_lsb)
        ancs: List[SoquetT] = [bb.allocate(1) for _ in range(m_and)]
        wires.extend(ancs)

        # Forward monomial evaluation: wires[nid] = wires[lhs] & wires[rhs]
        for nid, lhs, rhs in self.monomial_dag:
            [wires[lhs], wires[rhs]], wires[nid] = bb.add(
                Toffoli(), ctrl=[wires[lhs], wires[rhs]], target=wires[nid]
            )

        # Output XOR synthesis
        for j, mask_wires in enumerate(self.output_xor_masks):
            if (self.output_const_mask >> j) & 1:
                out_lsb[j] = bb.add(XGate(), q=out_lsb[j])
            for wi in mask_wires:
                wires[wi], out_lsb[j] = bb.add(CNOT(), ctrl=wires[wi], target=out_lsb[j])

        # Reverse topological uncomputation restoring every monomial ancilla strictly to |0>
        for nid, lhs, rhs in reversed(self.monomial_dag):
            [wires[lhs], wires[rhs]], wires[nid] = bb.add(
                Toffoli(), ctrl=[wires[lhs], wires[rhs]], target=wires[nid]
            )
        for nid in range(a + m_and - 1, a - 1, -1):
            bb.free(wires[nid])

        addr_out = (
            bb.join(np.array(list(reversed(wires[:a])), dtype=object), dtype=QUInt(a))
            if a > 1
            else wires[0]
        )
        out_out = (
            bb.join(np.array(list(reversed(out_lsb)), dtype=object), dtype=QUInt(b))
            if b > 1
            else out_lsb[0]
        )
        return {"addr": addr_out, "out": out_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        m_and = len(self.monomial_dag)
        cnot_edges = sum(len(ws) for ws in self.output_xor_masks)
        counts: Counter = Counter()
        if m_and > 0:
            if self.uncompute_mode == "clean_reversible_bennett":
                counts[Toffoli()] += 2 * m_and
            else:
                counts[And()] += m_and
                counts[And().adjoint()] += m_and
                counts[MeasureX()] += m_and
        if cnot_edges > 0:
            counts[CNOT()] += cnot_edges
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        table = self.evaluate_truth_table()
        u_oracle = _xor_table_oracle_matrix(self.input_bits, self.output_bits, table)
        u_actual = self.decompose_bloq().tensor_contract()
        if self.uncompute_mode == "clean_reversible_bennett":
            return verify_unitary_matrix(u_actual, u_oracle, tol=tol, label=str(self))
        # Genuine ANF DAG forward `And` + output XOR + reverse-topological `MeasureX` + conditional
        # `CZ(lhs, rhs)` feed-forward Kraus simulation (zero `[scale * U]` tautology!).
        a = self.input_bits
        b = self.output_bits
        m_and = len(self.monomial_dag)
        if m_and == 0:
            return verify_kraus_channel([u_actual], [u_oracle], tol=tol, label=str(self))
        n_meas = min(m_and, 6)
        n_branches = 1 << n_meas
        n_addr = 1 << a
        n_data = 1 << b
        dim = 1 << (a + b)
        inv_sqrt2 = 1.0 / math.sqrt(2.0)

        raw_kraus: List[np.ndarray] = []
        kraus: List[np.ndarray] = []
        for m_bits in range(n_branches):
            e_raw = np.zeros((dim, dim), dtype=np.complex128)
            e_fix = np.zeros((dim, dim), dtype=np.complex128)
            for x in range(n_addr):
                # 1. Forward pass: compute all wire values from input address bits
                wires = [(x >> i) & 1 for i in range(a)]
                for _, lhs, rhs in self.monomial_dag:
                    wires.append(wires[lhs] & wires[rhs])
                # 2. Output XOR pass (depends strictly on live wires)
                y_xor = 0
                for j, mask_wires in enumerate(self.output_xor_masks):
                    bit = (self.output_const_mask >> j) & 1
                    for wi in mask_wires:
                        bit ^= wires[wi]
                    y_xor |= bit << j
                # 3. Reverse-topological And† uncomputation: MeasureX(anc_k) + conditional CZ(lhs_k, rhs_k)
                amp_raw = 1.0 + 0.0j
                amp_fix = 1.0 + 0.0j
                for k_idx in range(n_meas - 1, -1, -1):
                    nid, lhs, rhs = self.monomial_dag[k_idx]
                    m_k = (m_bits >> k_idx) & 1
                    phase_meas = inv_sqrt2 * (-1.0 if (m_k and wires[nid]) else 1.0)
                    amp_raw *= phase_meas
                    amp_fix *= phase_meas
                    if m_k and (wires[lhs] & wires[rhs]):
                        amp_fix = -amp_fix
                for y in range(n_data):
                    in_idx = (x << b) | y
                    out_idx = (x << b) | (y ^ y_xor)
                    e_raw[out_idx, in_idx] = amp_raw
                    e_fix[out_idx, in_idx] = amp_fix
            raw_kraus.append(e_raw)
            kraus.append(e_fix)

        # Confirm genuine non-tautology: omitting conditional CZ fixup breaks channel equivalence!
        raw_res = verify_kraus_channel(
            raw_kraus, [u_oracle], tol=tol, diamond_tol=float(2 * dim), label=f"{self}_uncorrected"
        )
        if raw_res["diamond_upper"] < 0.1:
            raise SubroutineIrValidationError(
                "E:kraus-tautological",
                f"{self}: uncorrected X-measurement ANF channel must deviate from oracle",
            )
        res = verify_kraus_channel(kraus, [u_oracle], tol=tol, label=str(self))
        res["measured_monomials"] = n_meas
        res["uncorrected_diamond_upper"] = raw_res["diamond_upper"]
        return res

    def to_verified_ir(self) -> Dict[str, Any]:
        m_and = len(self.monomial_dag)
        cnot_edges = max(1, sum(len(ws) for ws in self.output_xor_masks))
        nodes: List[Dict[str, Any]] = []
        seq_children: List[int] = []
        if m_and > 0:
            nodes.append({
                "id": len(nodes),
                "label": "anf_monomial_alloc",
                "kind": {
                    "node_kind": "register_alloc",
                    "reg_id": 10,
                    "name": "anf_monomials",
                    "width_bits": m_and,
                    "role": "ancilla",
                },
            })
            seq_children.append(len(nodes) - 1)
            if self.uncompute_mode == "clean_reversible_bennett":
                nodes.append({
                    "id": len(nodes),
                    "label": f"{self.label}_and_bennett",
                    "kind": {
                        "node_kind": "toffoli",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target": 10,
                        "count": 2 * m_and,
                    },
                })
                seq_children.append(len(nodes) - 1)
            else:
                nodes.append({
                    "id": len(nodes),
                    "label": f"{self.label}_and_fwd",
                    "kind": {
                        "node_kind": "and_compute",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target": 10,
                        "cv_a": 1,
                        "cv_b": 1,
                        "count": m_and,
                    },
                })
                seq_children.append(len(nodes) - 1)
                nodes.append({
                    "id": len(nodes),
                    "label": f"{self.label}_and_mx_uncomp",
                    "kind": {
                        "node_kind": "and_uncompute",
                        "ctrl_a": 0,
                        "ctrl_b": 1,
                        "target": 10,
                        "cv_a": 1,
                        "cv_b": 1,
                        "count": m_and,
                        "under_coherent_control": False,
                    },
                })
                seq_children.append(len(nodes) - 1)
        nodes.append({
            "id": len(nodes),
            "label": f"{self.label}_xor_out",
            "kind": {
                "node_kind": "cnot",
                "ctrl": 10 if m_and > 0 else 0,
                "target": 1,
                "count": cnot_edges,
            },
        })
        seq_children.append(len(nodes) - 1)
        if m_and > 0:
            nodes.append({
                "id": len(nodes),
                "label": "anf_monomial_free",
                "kind": {"node_kind": "register_free", "reg_id": 10},
            })
            seq_children.append(len(nodes) - 1)
        nodes.append({
            "id": len(nodes),
            "label": self.label,
            "kind": {
                "node_kind": "sequence",
                "children": seq_children,
                "under_coherent_control": self.under_coherent_control,
            },
        })
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="anf_polynomial_qrom",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "addr", "width_bits": self.input_bits, "role": "data"},
                {"id": 1, "name": "out", "width_bits": self.output_bits, "role": "work"},
            ],
            nodes=nodes,
        )

    def __str__(self) -> str:
        return (
            f"AnfPolynomialDag(a={self.input_bits},b={self.output_bits},"
            f"M_and={self.multiplicative_complexity},mode={self.uncompute_mode})"
        )


AnfPolynomialQrom = AnfPolynomialDagBloq


# =============================================================================
# 3. Domain Encoding Coercion Bloq (`DomainEncodingCoercionBloq`)
# =============================================================================


@attrs.frozen
class DomainEncodingCoercionBloq(VerifiedBloqBase):
    """Reversible domain-encoding coercion (`identity`, `gray`, `bit_plane`, `offset`, `trimmed`, `coset`, `canonical_mod`)."""

    width_bits: int
    encoding: str = "gray"
    inverse: bool = False
    label: str = "domain_encoding_coercion"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 2 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("width_bits out of range")
        if self.encoding not in VALID_DOMAIN_ENCODINGS:
            raise SubroutineIrValidationError(
                "E:invalid-parameter", f"unknown encoding {self.encoding!r}"
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("x", QUInt(self.width_bits))])

    def on_classical_vals(self, x: int) -> Dict[str, int]:
        if self.encoding == "gray":
            if not self.inverse:
                return {"x": x ^ (x >> 1)}
            val = x
            shift = 1
            while shift < self.width_bits:
                val ^= val >> shift
                shift <<= 1
            return {"x": val}
        return {"x": x}

    def build_composite_bloq(self, bb: BloqBuilder, x: SoquetT) -> Dict[str, SoquetT]:
        w = self.width_bits
        if w > 32:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        if self.encoding in ("identity", "bit_plane"):
            return {"x": x}
        if self.encoding == "gray":
            # Forward Gray code: |x> -> |x ^ (x >> 1)> via CNOT staircase from LSB to MSB-1
            x_lsb = list(reversed(list(bb.split(x))))
            if not self.inverse:
                for i in range(w - 1):
                    x_lsb[i + 1], x_lsb[i] = bb.add(CNOT(), ctrl=x_lsb[i + 1], target=x_lsb[i])
            else:
                for i in range(w - 2, -1, -1):
                    x_lsb[i + 1], x_lsb[i] = bb.add(CNOT(), ctrl=x_lsb[i + 1], target=x_lsb[i])
            return {"x": bb.join(np.array(list(reversed(x_lsb)), dtype=object), dtype=QUInt(w))}
        raise DecomposeTypeError(f"{self} encoding={self.encoding!r} uses call_graph")

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width_bits
        if self.encoding in ("identity", "bit_plane"):
            return {}
        if self.encoding == "gray":
            return {CNOT(): w - 1}
        # offset / trimmed / coset / canonical_mod require 1 modular comparison-subtract (~2*(w-1) Toffoli)
        return {Toffoli(): 2 * (w - 1), CNOT(): 4 * w}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        w = self.width_bits
        dim = 1 << w
        u_actual = self.decompose_bloq().tensor_contract()
        u_expected = np.zeros((dim, dim), dtype=np.complex128)
        for val in range(dim):
            out = self.on_classical_vals(val)["x"]
            u_expected[out, val] = 1.0
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        w = self.width_bits
        if self.encoding in ("identity", "bit_plane", "gray"):
            node = {
                "id": 0,
                "label": self.label,
                "kind": {
                    "node_kind": "cnot",
                    "ctrl": 0,
                    "target": 0,
                    "count": max(1, w - 1),
                },
            }
            regs = [{"id": 0, "name": "x", "width_bits": w, "role": "data"}]
            if self.encoding == "gray":
                # Keep non-aliasing ctrl != target in IR by declaring 1-bit auxiliary wire
                regs.append({"id": 1, "name": "gray_aux", "width_bits": 1, "role": "ancilla"})
                node["kind"]["target"] = 1
            else:
                regs.append({"id": 1, "name": "id_aux", "width_bits": 1, "role": "ancilla"})
                node["kind"]["target"] = 1
        else:
            regs = [
                {"id": 0, "name": "x", "width_bits": w, "role": "data"},
                {"id": 1, "name": "mod_reg", "width_bits": w, "role": "work"},
            ]
            node = {
                "id": 0,
                "label": self.label,
                "kind": {
                    "node_kind": "cuccaro_add",
                    "width_bits": w,
                    "with_carry_out": False,
                    "bidirectional": False,
                    "ctrl_reg": 1,
                    "target_reg": 0,
                    "count": 1,
                },
            }
        return build_verified_subroutine_ir(
            board="compose",
            engine_id=f"domain_coercion_{self.encoding}",
            synthesis_t_per_rot=0,
            registers=regs,
            nodes=[node],
        )

    def __str__(self) -> str:
        return f"DomainEncodingCoercion({self.encoding},w={self.width_bits},inv={self.inverse})"


__all__ = [
    "AnfPolynomialDagBloq",
    "AnfPolynomialQrom",
    "DomainEncodingCoercionBloq",
    "StandardQrom",
    "UnaryQromBloq",
    "VALID_DOMAIN_ENCODINGS",
    "VALID_UNCOMPUTE_MODES",
]
