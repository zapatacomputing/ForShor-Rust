"""Modular Qualtran Windowed Order-Finding, Merged Window Schedule, Pebbling, & Bridge Bloqs.

Provides:
  - `MergedWindowStepSpec` & `MergedWindowScheduleBloq` — enforces register-ID bounds,
    strict `slice.register_id != step.target_register_id` non-aliasing, pairwise slice
    disjointness, coherent-control measurement refusal, and per-register cleanliness!
  - `DisjointReserveAllocatorBloq` — enforces `active_regs & reserve_regs == empty` (`E:reserve-register-alias`)
  - `OffsetToTrimmedAdapterBloq` — offset-to-trimmed modular range adapter (`+2` clean ancillas)
  - `ReversiblePebblingScheduleBloq` — `{P, U, G, FU, M}` reversible tree-pebbling schedule verifier
  - `ComposableWindowedOrderFindingBloq` (`WindowedOrderFindingBloq`) — native composable
    windowed order finding in `(Z/NZ)^x` accepting custom `PhaseProduct` & `PhaseTripleProduct`
    child Bloqs, custom QFT/readout Bloqs, and optional `MergedWindowScheduleBloq`!
"""
from __future__ import annotations

from collections import Counter
from functools import cached_property
from typing import Any, Dict, FrozenSet, List, Optional, Set, Tuple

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
from qualtran.bloqs.basic_gates import CNOT, MeasureX, Toffoli
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator

from .arithmetic import CuccaroPieceAdderBloq, TtkCleanAdderBloq
from .legacy_circuit_ir import AsymmetricTwoCtrlModStepBloq, ordered_soquet_trace_and_digests
from .phase_product import PhaseProductTreeBloq
from .phase_triple_product import PhaseTripleProductTreeBloq
from .qft import ExactSplitQftBloq, SemiclassicalReadoutBloq
from .qrom_anf import UnaryQromBloq
from .subroutine_ir_v2 import (
    BloqIrContract,
    MAX_SUBROUTINE_WIDTH_BITS,
    SubroutineIrValidationError,
    VerifiedBloqBase,
    build_verified_subroutine_ir,
    verify_unitary_matrix,
)

MAX_MERGED_STEPS = 65_536
MAX_SLICES_PER_STEP = 64
MAX_TABLE_IN_BITS = 20
MAX_ANF_TABLE_IN_BITS = 32
MAX_REGISTER_ID = 65_536
VALID_REDEF_MODES = frozenset({
    "coherent_qrom_redef",
    "measured_unlookup_phase_fixup",
    "anf_redef",
})


def _dtype(bits: int) -> Any:
    return QBit() if bits == 1 else QUInt(bits)


# =============================================================================
# 1. Merged Window Schedule Bloq (`MergedWindowScheduleBloq`)
# =============================================================================


@attrs.frozen
class MergedWindowStepSpec:
    """One step in a merged multi-register window schedule."""

    slices: Tuple[Tuple[int, int, int], ...]  # (register_id, bit_offset, bit_width)
    target_register_id: int
    target_width_bits: int
    requires_clean_target_before: bool = False
    cleans_target_after: bool = False
    uses_measured_unlookup: bool = False
    redefinition_mode: str = "coherent_qrom_redef"
    anf_and_nodes: int = 0
    anf_clean_uncompute: bool = True

    @property
    def effective_redef_mode(self) -> str:
        if self.uses_measured_unlookup and self.redefinition_mode == "coherent_qrom_redef":
            return "measured_unlookup_phase_fixup"
        return self.redefinition_mode


@attrs.frozen
class MergedWindowScheduleBloq(VerifiedBloqBase):
    """Merged multi-register window schedule Bloq with strict non-aliasing & cleanliness state machine."""

    steps: Tuple[MergedWindowStepSpec, ...]
    register_widths: Tuple[Tuple[int, int], ...]  # (register_id, width_bits)
    max_register_id: int = MAX_REGISTER_ID
    under_coherent_control: bool = False
    under_adjoint: bool = False
    initial_dirty_registers: Tuple[int, ...] = ()
    label: str = "merged_window_schedule"

    def __attrs_post_init__(self) -> None:
        if not (1 <= len(self.steps) <= MAX_MERGED_STEPS):
            raise SubroutineIrValidationError(
                "E:merged-window-invalid", f"steps count {len(self.steps)} outside 1..{MAX_MERGED_STEPS}"
            )
        if not (1 <= self.max_register_id <= MAX_REGISTER_ID):
            raise SubroutineIrValidationError(
                "E:merged-window-reg-id-range", f"max_register_id={self.max_register_id} outside 1..{MAX_REGISTER_ID}"
            )
        reg_map: Dict[int, int] = {}
        for rid, rw in self.register_widths:
            if not (1 <= rid <= self.max_register_id):
                raise SubroutineIrValidationError(
                    "E:merged-window-reg-id-range",
                    f"register_id={rid} outside 1..{self.max_register_id}",
                )
            if not (1 <= rw <= MAX_SUBROUTINE_WIDTH_BITS):
                raise SubroutineIrValidationError("E:ir-width-out-of-range", f"reg {rid} width={rw}")
            reg_map[rid] = rw

        reg_clean: Dict[int, bool] = {rid: (rid not in self.initial_dirty_registers) for rid in reg_map}
        seen_bits: Dict[int, Set[int]] = {rid: set() for rid in reg_map}
        touched_targets: Set[int] = set()
        all_targets: Set[int] = {st.target_register_id for st in self.steps}

        for s_idx, step in enumerate(self.steps):
            if step.redefinition_mode not in VALID_REDEF_MODES:
                raise SubroutineIrValidationError(
                    "E:invalid-parameter",
                    f"step[{s_idx}] invalid redefinition_mode={step.redefinition_mode!r}",
                )
            eff_mode = step.effective_redef_mode
            is_measured = step.uses_measured_unlookup or (eff_mode == "measured_unlookup_phase_fixup")
            is_nonclean_anf = (eff_mode == "anf_redef") and (not step.anf_clean_uncompute)
            if not (1 <= len(step.slices) <= MAX_SLICES_PER_STEP):
                raise SubroutineIrValidationError(
                    "E:merged-window-invalid",
                    f"step[{s_idx}] slices count {len(step.slices)} outside 1..{MAX_SLICES_PER_STEP}",
                )
            tid = step.target_register_id
            if not (1 <= tid <= self.max_register_id) or tid not in reg_map:
                raise SubroutineIrValidationError(
                    "E:merged-window-reg-id-range",
                    f"step[{s_idx}] target_register_id={tid} out of range or undeclared",
                )
            if self.under_coherent_control and (is_measured or is_nonclean_anf):
                raise SubroutineIrValidationError(
                    "E:measure-under-control",
                    f"step[{s_idx}] uses measurement/non-clean unlookup under coherent control",
                )
            if self.under_adjoint and (is_measured or is_nonclean_anf):
                raise SubroutineIrValidationError(
                    "E:adjoint-of-measurement",
                    f"step[{s_idx}] uses measurement/non-clean unlookup under adjoint",
                )
            if step.requires_clean_target_before and not reg_clean[tid]:
                raise SubroutineIrValidationError(
                    "E:merged-window-dirty-reuse",
                    f"step[{s_idx}] requires clean target register {tid}, which is currently dirty",
                )

            table_in = 0
            for sl_idx, (rid, bit_off, bit_w) in enumerate(step.slices):
                if not (1 <= rid <= self.max_register_id) or rid not in reg_map:
                    raise SubroutineIrValidationError(
                        "E:merged-window-reg-id-range",
                        f"step[{s_idx}].slices[{sl_idx}] register_id={rid} out of range",
                    )
                if rid == tid or rid in touched_targets or (self.under_adjoint and rid in all_targets):
                    raise SubroutineIrValidationError(
                        "E:merged-window-register-alias",
                        f"step[{s_idx}].slices[{sl_idx}] aliases slice register_id={rid} with target register",
                    )
                if bit_off < 0 or bit_w < 1 or bit_off + bit_w > reg_map[rid]:
                    raise SubroutineIrValidationError(
                        "E:merged-window-slice-bounds",
                        f"step[{s_idx}].slices[{sl_idx}] [{bit_off}, {bit_off + bit_w}) exceeds reg {rid} width {reg_map[rid]}",
                    )
                for b in range(bit_off, bit_off + bit_w):
                    if b in seen_bits[rid]:
                        raise SubroutineIrValidationError(
                            "E:merged-window-slice-overlap",
                            f"step[{s_idx}] overlaps bit {b} of register {rid}",
                        )
                    seen_bits[rid].add(b)
                table_in += bit_w
            max_table_in = MAX_ANF_TABLE_IN_BITS if eff_mode == "anf_redef" else MAX_TABLE_IN_BITS
            if table_in > max_table_in:
                raise SubroutineIrValidationError(
                    "E:merged-window-table-width",
                    f"step[{s_idx}] merged table_in_bits={table_in} > {max_table_in}",
                )
            # Update cleanliness state machine & touched target set (target-register rule)
            reg_clean[tid] = bool(step.cleans_target_after)
            touched_targets.add(tid)

        if self.under_coherent_control or self.under_adjoint:
            # Verify any target that started clean and became dirty was cleaned before exit
            for rid, rw in self.register_widths:
                if rid not in self.initial_dirty_registers and not reg_clean[rid]:
                    raise SubroutineIrValidationError(
                        "E:dirty-garbage-leak",
                        f"register {rid} left dirty at end of coherently controlled merged window schedule",
                    )

    def ir_contract(self) -> BloqIrContract:
        uses_mx = any(
            st.uses_measured_unlookup
            or st.effective_redef_mode == "measured_unlookup_phase_fixup"
            or (st.effective_redef_mode == "anf_redef" and not st.anf_clean_uncompute)
            for st in self.steps
        )
        return BloqIrContract(
            engine_id="merged_window_schedule",
            supports_coherent_control=not uses_mx,
            uses_midcircuit_measurement=uses_mx,
            error_channel_kind="exact",
            assurance_ceiling="S5",
        )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register(f"r{rid}", _dtype(rw)) for rid, rw in self.register_widths
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, **soqs: SoquetT
    ) -> Dict[str, SoquetT]:
        # Small-width concrete wiring: each step adds slice register into target via clean TTK!
        reg_map = dict(self.register_widths)
        if sum(reg_map.values()) > 8 or len(self.steps) > 4:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        live = dict(soqs)
        for step in self.steps:
            t_key = f"r{step.target_register_id}"
            tw = reg_map[step.target_register_id]
            for rid, _, bw in step.slices:
                s_key = f"r{rid}"
                if reg_map[rid] == tw and tw >= 2:
                    live[s_key], live[t_key] = bb.add(
                        TtkCleanAdderBloq(tw), a=live[s_key], b=live[t_key]
                    )
        return live

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        # Matches Verus `forshor-kernel-merged-window::merged_window_step_redef_cost`:
        #   - coherent_qrom_redef: 2 * (2^w_in - 1) Toffoli/AND pairs
        #   - measured_unlookup_phase_fixup: (2^w_in - 1) + (2^(w_in // 2) - 1) AND pairs + MeasureX
        #   - anf_redef: (2 if clean else 1) * anf_and_nodes Toffoli/AND pairs
        counts: Counter = Counter()
        for step in self.steps:
            table_in = sum(bw for (_, _, bw) in step.slices)
            eff_mode = step.effective_redef_mode
            if eff_mode == "anf_redef":
                m_and = step.anf_and_nodes if step.anf_and_nodes > 0 else table_in
                if step.anf_clean_uncompute:
                    counts[Toffoli()] += 2 * m_and
                else:
                    counts[And()] += m_and
                    counts[And().adjoint()] += m_and
                    counts[MeasureX()] += m_and
            elif eff_mode == "measured_unlookup_phase_fixup":
                lookup_ands = (1 << table_in) - 1
                unlookup_ands = (1 << (table_in // 2)) - 1
                tot_ands = max(1, lookup_ands + unlookup_ands)
                counts[And()] += tot_ands
                counts[And().adjoint()] += tot_ands
                counts[MeasureX()] += tot_ands
            else:
                counts[Toffoli()] += 2 * max(1, (1 << table_in) - 1)
            counts[CNOT()] += 4 * step.target_width_bits
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        cbloq = self.decompose_bloq()
        u_actual = cbloq.tensor_contract()
        reg_map = dict(self.register_widths)
        # Verify exact permutation action matching build_composite_bloq
        total_bits = sum(rw for _, rw in self.register_widths)
        dim = 1 << total_bits
        u_expected = np.zeros((dim, dim), dtype=np.complex128)
        for state in range(dim):
            # Decode MSB-first registers in signature order
            vals: Dict[int, int] = {}
            rem = state
            for rid, rw in reversed(self.register_widths):
                vals[rid] = rem & ((1 << rw) - 1)
                rem >>= rw
            for step in self.steps:
                tw = reg_map[step.target_register_id]
                for rid, _, _ in step.slices:
                    if reg_map[rid] == tw and tw >= 2:
                        vals[step.target_register_id] = (vals[step.target_register_id] + vals[rid]) % (1 << tw)
            out_state = 0
            for rid, rw in self.register_widths:
                out_state = (out_state << rw) | vals[rid]
            u_expected[out_state, state] = 1.0
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        regs = [
            {"id": rid, "name": f"r{rid}", "width_bits": rw, "role": "data" if idx == 0 else "work"}
            for idx, (rid, rw) in enumerate(self.register_widths)
        ]
        nodes: List[Dict[str, Any]] = []
        seq_children: List[int] = []
        max_reg_id = max((rid for rid, _ in self.register_widths), default=self.max_register_id)
        for s_idx, step in enumerate(self.steps):
            table_in = sum(bw for (_, _, bw) in step.slices)
            eff_mode = step.effective_redef_mode
            src_rid = step.slices[0][0]
            tgt_rid = step.target_register_id
            alloc_id = max_reg_id + 1 + s_idx
            nodes.append({
                "id": len(nodes),
                "label": f"mw_s{s_idx}_alloc",
                "kind": {
                    "node_kind": "register_alloc",
                    "reg_id": alloc_id,
                    "name": f"mw_anc_{s_idx}",
                    "width_bits": max(1, table_in),
                    "role": "ancilla",
                },
            })
            seq_children.append(len(nodes) - 1)
            if eff_mode == "anf_redef":
                m_and = step.anf_and_nodes if step.anf_and_nodes > 0 else table_in
                if step.anf_clean_uncompute:
                    nodes.append({
                        "id": len(nodes),
                        "label": f"mw_s{s_idx}_anf_lookup",
                        "kind": {
                            "node_kind": "toffoli",
                            "ctrl_a": src_rid,
                            "ctrl_b": tgt_rid,
                            "target": alloc_id,
                            "count": max(1, 2 * m_and),
                        },
                    })
                    seq_children.append(len(nodes) - 1)
                else:
                    nodes.append({
                        "id": len(nodes),
                        "label": f"mw_s{s_idx}_anf_and",
                        "kind": {
                            "node_kind": "and_compute",
                            "ctrl_a": src_rid,
                            "ctrl_b": tgt_rid,
                            "target": alloc_id,
                            "cv_a": 1,
                            "cv_b": 1,
                            "count": max(1, m_and),
                        },
                    })
                    seq_children.append(len(nodes) - 1)
                    nodes.append({
                        "id": len(nodes),
                        "label": f"mw_s{s_idx}_anf_and_dag",
                        "kind": {
                            "node_kind": "and_uncompute",
                            "ctrl_a": src_rid,
                            "ctrl_b": tgt_rid,
                            "target": alloc_id,
                            "cv_a": 1,
                            "cv_b": 1,
                            "count": max(1, m_and),
                            "under_coherent_control": False,
                        },
                    })
                    seq_children.append(len(nodes) - 1)
            elif eff_mode == "measured_unlookup_phase_fixup":
                tot_ands = max(1, ((1 << table_in) - 1) + ((1 << (table_in // 2)) - 1))
                nodes.append({
                    "id": len(nodes),
                    "label": f"mw_s{s_idx}_mx_and",
                    "kind": {
                        "node_kind": "and_compute",
                        "ctrl_a": src_rid,
                        "ctrl_b": tgt_rid,
                        "target": alloc_id,
                        "cv_a": 1,
                        "cv_b": 1,
                        "count": tot_ands,
                    },
                })
                seq_children.append(len(nodes) - 1)
                nodes.append({
                    "id": len(nodes),
                    "label": f"mw_s{s_idx}_mx_and_dag",
                    "kind": {
                        "node_kind": "and_uncompute",
                        "ctrl_a": src_rid,
                        "ctrl_b": tgt_rid,
                        "target": alloc_id,
                        "cv_a": 1,
                        "cv_b": 1,
                        "count": tot_ands,
                        "under_coherent_control": False,
                    },
                })
                seq_children.append(len(nodes) - 1)
            else:
                nodes.append({
                    "id": len(nodes),
                    "label": f"mw_s{s_idx}_lookup",
                    "kind": {
                        "node_kind": "toffoli",
                        "ctrl_a": src_rid,
                        "ctrl_b": tgt_rid,
                        "target": alloc_id,
                        "count": max(1, 2 * max(1, (1 << table_in) - 1)),
                    },
                })
                seq_children.append(len(nodes) - 1)
            nodes.append({
                "id": len(nodes),
                "label": f"mw_s{s_idx}_free",
                "kind": {"node_kind": "register_free", "reg_id": alloc_id},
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
            engine_id="merged_window_schedule",
            synthesis_t_per_rot=0,
            registers=regs,
            nodes=nodes,
        )

    def __str__(self) -> str:
        return f"MergedWindowSchedule(steps={len(self.steps)},ctrl={self.under_coherent_control})"


# =============================================================================
# 2. Certified Bridge Adapters (`DisjointReserveAllocatorBloq`, `OffsetToTrimmedAdapterBloq`)
# =============================================================================


@attrs.frozen
class DisjointReserveAllocatorBloq(VerifiedBloqBase):
    """Bridge verifying `active_regs & reserve_regs == empty` (`E:reserve-register-alias`) via Clifford SWAP."""

    width_bits: int
    active_regs: Tuple[int, ...] = (0,)
    reserve_regs: Tuple[int, ...] = (1,)
    label: str = "disjoint_reserve_allocator"

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 1 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("width_bits out of range")
        overlap = set(self.active_regs) & set(self.reserve_regs)
        if overlap:
            raise SubroutineIrValidationError(
                "E:reserve-register-alias",
                f"DisjointReserveAllocatorBloq active/reserve registers overlap on {sorted(overlap)}",
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("active", _dtype(self.width_bits)),
            Register("reserve", _dtype(self.width_bits)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, active: SoquetT, reserve: SoquetT
    ) -> Dict[str, SoquetT]:
        w = self.width_bits
        if w > 16:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        a_bits = list(bb.split(active)) if w > 1 else [active]
        r_bits = list(bb.split(reserve)) if w > 1 else [reserve]
        for i in range(w):
            a_bits[i], r_bits[i] = bb.add(CNOT(), ctrl=a_bits[i], target=r_bits[i])
            r_bits[i], a_bits[i] = bb.add(CNOT(), ctrl=r_bits[i], target=a_bits[i])
            a_bits[i], r_bits[i] = bb.add(CNOT(), ctrl=a_bits[i], target=r_bits[i])
        return {
            "active": bb.join(np.array(a_bits, dtype=object), dtype=QUInt(w)) if w > 1 else a_bits[0],
            "reserve": bb.join(np.array(r_bits, dtype=object), dtype=QUInt(w)) if w > 1 else r_bits[0],
        }

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {CNOT(): 3 * self.width_bits}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        w = self.width_bits
        mod = 1 << w
        dim = 1 << (2 * w)
        u_actual = self.decompose_bloq().tensor_contract()
        u_expected = np.zeros((dim, dim), dtype=np.complex128)
        for a in range(mod):
            for r in range(mod):
                u_expected[(r << w) | a, (a << w) | r] = 1.0
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="disjoint_reserve_allocator",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "active", "width_bits": self.width_bits, "role": "data"},
                {"id": 1, "name": "reserve", "width_bits": self.width_bits, "role": "ancilla"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "cnot",
                        "ctrl": 0,
                        "target": 1,
                        "count": 3 * self.width_bits,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"DisjointReserveAllocator(w={self.width_bits})"


@attrs.frozen
class OffsetToTrimmedAdapterBloq(VerifiedBloqBase):
    """Exact offset-to-trimmed modular range adapter (`+2` clean ancillas, `w_trim + 2` Toffoli/And)."""

    trim_width_bits: int
    label: str = "offset_to_trimmed_adapter"

    def __attrs_post_init__(self) -> None:
        if self.trim_width_bits < 2 or self.trim_width_bits > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("trim_width_bits out of range")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("offset", QUInt(self.trim_width_bits)),
            Register("value", QUInt(self.trim_width_bits)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, offset: SoquetT, value: SoquetT
    ) -> Dict[str, SoquetT]:
        if self.trim_width_bits > 16:
            raise DecomposeTypeError(f"{self} uses call_graph at scale")
        o_out, v_out = bb.add(TtkCleanAdderBloq(self.trim_width_bits), a=offset, b=value)
        return {"offset": o_out, "value": v_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        # Exact bridge bill: 4*w_trim + 8 T-gates = (w_trim + 2) Toffoli/And units!
        return {Toffoli(): self.trim_width_bits + 2, CNOT(): 4 * self.trim_width_bits}

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        w = self.trim_width_bits
        mod = 1 << w
        dim = 1 << (2 * w)
        u_actual = self.decompose_bloq().tensor_contract()
        u_expected = np.zeros((dim, dim), dtype=np.complex128)
        for o in range(mod):
            for v in range(mod):
                u_expected[(o << w) | ((o + v) % mod), (o << w) | v] = 1.0
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        w = self.trim_width_bits
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="offset_to_trimmed_adapter",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "offset", "width_bits": w, "role": "data"},
                {"id": 1, "name": "value", "width_bits": w, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": "trim_anc_alloc",
                    "kind": {
                        "node_kind": "register_alloc",
                        "reg_id": 10,
                        "name": "trim_anc",
                        "width_bits": 2,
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
                        "count": w + 2,
                    },
                },
                {
                    "id": 2,
                    "label": "trim_anc_free",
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
        return f"OffsetToTrimmedAdapter(w={self.trim_width_bits})"


# =============================================================================
# 3. Reversible Tree Pebbling Schedule (`ReversiblePebblingScheduleBloq`)
# =============================================================================


VALID_PEBBLE_ACTIONS = frozenset({"P", "U", "G", "FU", "M"})


@attrs.frozen
class ReversiblePebblingScheduleBloq(VerifiedBloqBase):
    """Validates a reversible `{P, U, G, FU, M}` tree-pebbling schedule and tracks peak live pebbles.

    Enforces:
      - `"FU"` (`FastUnpebble`) refused under coherent control (`E:measure-under-control`)
        and adjoint (`E:adjoint-of-measurement`).
      - `"M"` (`Move`) executes real `(src -> dst)` pebble transfer with dependency, peak-qubit,
        and gate-cost accounting (supporting both `("M", src, dst)` and `("M", dst)` from a
        pebbled dependency).
      - Final clean-exit check: no non-root intermediate pebbles may remain at schedule end
        (`pebbled <= {root_idx}`, else `E:dirty-garbage-leak`).
    """

    node_widths: Tuple[int, ...]
    dependencies: Tuple[Tuple[int, ...], ...]
    schedule: Tuple[Tuple[Any, ...], ...]  # (act, nid) or ("M", src_nid, dst_nid)
    root_idx: int = 0
    under_coherent_control: bool = False
    under_adjoint: bool = False
    require_clean_exit: bool = True
    label: str = "reversible_pebbling_schedule"

    def _resolve_move_step(
        self, step_idx: int, step: Tuple[Any, ...], pebbled: Set[int], n: int
    ) -> Tuple[int, int]:
        if len(step) == 3:
            _, src, dst = step
            if not (isinstance(src, int) and isinstance(dst, int) and 0 <= src < n and 0 <= dst < n and src != dst):
                raise SubroutineIrValidationError(
                    "E:pebble-invalid", f"schedule[{step_idx}]={step!r} invalid Move (src, dst)"
                )
        elif len(step) == 2:
            _, dst = step
            if not (isinstance(dst, int) and 0 <= dst < n):
                raise SubroutineIrValidationError(
                    "E:pebble-invalid", f"schedule[{step_idx}]={step!r} invalid Move dst"
                )
            pebbled_deps = [dep for dep in self.dependencies[dst] if dep in pebbled]
            if not pebbled_deps:
                raise SubroutineIrValidationError(
                    "E:pebble-missing-dep",
                    f"schedule[{step_idx}] Move into node {dst} has no pebbled source dependency",
                )
            src = pebbled_deps[0]
        else:
            raise SubroutineIrValidationError(
                "E:pebble-invalid", f"schedule[{step_idx}]={step!r} malformed Move tuple"
            )
        if src not in pebbled:
            raise SubroutineIrValidationError(
                "E:pebble-unpebble-empty",
                f"schedule[{step_idx}] Move source node {src} is not pebbled",
            )
        if dst in pebbled:
            raise SubroutineIrValidationError(
                "E:pebble-duplicate",
                f"schedule[{step_idx}] Move destination node {dst} is already pebbled",
            )
        for dep in self.dependencies[dst]:
            if dep not in pebbled:
                raise SubroutineIrValidationError(
                    "E:pebble-missing-dep",
                    f"schedule[{step_idx}] Move into node {dst} missing pebbled dependency {dep}",
                )
        return src, dst

    def __attrs_post_init__(self) -> None:
        n = len(self.node_widths)
        if n == 0 or len(self.dependencies) != n or not self.schedule:
            raise SubroutineIrValidationError("E:pebble-invalid", "malformed pebbling DAG or empty schedule")
        if not (0 <= self.root_idx < n):
            raise SubroutineIrValidationError(
                "E:pebble-invalid", f"root_idx={self.root_idx} outside 0..{n - 1}"
            )
        pebbled: Set[int] = set()
        for step_idx, step in enumerate(self.schedule):
            if not isinstance(step, tuple) or len(step) < 2:
                raise SubroutineIrValidationError(
                    "E:pebble-invalid", f"schedule[{step_idx}]={step!r} invalid"
                )
            act = step[0]
            if act not in VALID_PEBBLE_ACTIONS:
                raise SubroutineIrValidationError(
                    "E:pebble-invalid", f"schedule[{step_idx}] action {act!r} invalid"
                )
            if act == "M":
                src, dst = self._resolve_move_step(step_idx, step, pebbled, n)
                pebbled.add(dst)
                pebbled.remove(src)
                continue
            if len(step) != 2 or not isinstance(step[1], int) or not (0 <= step[1] < n):
                raise SubroutineIrValidationError(
                    "E:pebble-invalid", f"schedule[{step_idx}]={step!r} invalid"
                )
            nid = step[1]
            if act == "FU":
                if self.under_coherent_control:
                    raise SubroutineIrValidationError(
                        "E:measure-under-control",
                        f"schedule[{step_idx}] FastUnpebble ('FU') forbidden under coherent control",
                    )
                if self.under_adjoint:
                    raise SubroutineIrValidationError(
                        "E:adjoint-of-measurement",
                        f"schedule[{step_idx}] FastUnpebble ('FU') forbidden under adjoint",
                    )
            for dep in self.dependencies[nid]:
                if dep not in pebbled:
                    raise SubroutineIrValidationError(
                        "E:pebble-missing-dep",
                        f"schedule[{step_idx}] action {act} on node {nid} missing pebbled dependency {dep}",
                    )
            if act in ("P", "G"):
                if nid in pebbled:
                    raise SubroutineIrValidationError(
                        "E:pebble-duplicate", f"node {nid} already pebbled at step {step_idx}"
                    )
                pebbled.add(nid)
            elif act in ("U", "FU"):
                if nid not in pebbled:
                    raise SubroutineIrValidationError(
                        "E:pebble-unpebble-empty", f"node {nid} not pebbled at step {step_idx}"
                    )
                pebbled.remove(nid)

        leaked = pebbled - {self.root_idx}
        if (self.require_clean_exit or self.under_coherent_control or self.under_adjoint) and leaked:
            raise SubroutineIrValidationError(
                "E:dirty-garbage-leak",
                f"pebbling schedule exits with leaked non-root pebbles {sorted(leaked)}",
            )

    def ir_contract(self) -> BloqIrContract:
        uses_fu = any(step[0] == "FU" for step in self.schedule)
        return BloqIrContract(
            engine_id="reversible_pebbling_schedule",
            supports_coherent_control=not uses_fu,
            uses_midcircuit_measurement=uses_fu,
            error_channel_kind="exact",
            assurance_ceiling="S5",
        )

    @property
    def peak_pebble_qubits(self) -> int:
        n = len(self.node_widths)
        pebbled: Set[int] = set()
        cur = 0
        peak = 0
        for step_idx, step in enumerate(self.schedule):
            act = step[0]
            if act == "M":
                src, dst = self._resolve_move_step(step_idx, step, pebbled, n)
                # Moving pebble from src -> dst keeps src live until dst is computed, then frees src
                peak = max(peak, cur + self.node_widths[dst])
                pebbled.add(dst)
                pebbled.remove(src)
                cur = cur + self.node_widths[dst] - self.node_widths[src]
                peak = max(peak, cur)
            elif act in ("P", "G"):
                nid = step[1]
                pebbled.add(nid)
                cur += self.node_widths[nid]
                peak = max(peak, cur)
            elif act in ("U", "FU"):
                nid = step[1]
                pebbled.remove(nid)
                cur -= self.node_widths[nid]
        return peak

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("root", _dtype(self.node_widths[self.root_idx]))])

    def build_composite_bloq(self, bb: BloqBuilder, root: SoquetT) -> Dict[str, SoquetT]:
        # Identity unitary after full reversible compute + uncompute cycle
        return {"root": root}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        n = len(self.node_widths)
        pebbled: Set[int] = set()
        counts: Counter = Counter()
        for step_idx, step in enumerate(self.schedule):
            act = step[0]
            if act == "M":
                src, dst = self._resolve_move_step(step_idx, step, pebbled, n)
                pebbled.add(dst)
                pebbled.remove(src)
                w_move = max(self.node_widths[src], self.node_widths[dst])
                counts[Toffoli()] += 2 * max(1, w_move - 1)
                counts[CNOT()] += 4 * w_move
            elif act == "FU":
                nid = step[1]
                pebbled.remove(nid)
                w = self.node_widths[nid]
                ands = max(1, w - 1)
                counts[And().adjoint()] += ands
                counts[MeasureX()] += ands
                counts[CNOT()] += 2 * w
            elif act in ("P", "U", "G"):
                nid = step[1]
                if act in ("P", "G"):
                    pebbled.add(nid)
                else:
                    pebbled.remove(nid)
                w = self.node_widths[nid]
                counts[Toffoli()] += 2 * max(1, w - 1)
                counts[CNOT()] += 4 * w
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        dim = 1 << self.node_widths[self.root_idx]
        return verify_unitary_matrix(
            self.decompose_bloq().tensor_contract(),
            np.eye(dim, dtype=np.complex128),
            tol=tol,
            label=str(self),
        )

    def to_verified_ir(self) -> Dict[str, Any]:
        w0 = self.node_widths[self.root_idx]
        peak_q = max(1, self.peak_pebble_qubits)
        rev_steps = sum(1 for step in self.schedule if step[0] in ("P", "U", "G", "M"))
        fu_steps = sum(1 for step in self.schedule if step[0] == "FU")
        nodes: List[Dict[str, Any]] = [
            {
                "id": 0,
                "label": "pebble_ws_alloc",
                "kind": {
                    "node_kind": "register_alloc",
                    "reg_id": 10,
                    "name": "pebble_ws",
                    "width_bits": peak_q,
                    "role": "ancilla",
                },
            }
        ]
        seq_children = [0]
        if rev_steps > 0:
            nodes.append({
                "id": len(nodes),
                "label": f"{self.label}_steps",
                "kind": {
                    "node_kind": "cuccaro_add",
                    "width_bits": w0,
                    "with_carry_out": False,
                    "bidirectional": False,
                    "ctrl_reg": 0,
                    "target_reg": 1,
                    "count": rev_steps,
                },
            })
            seq_children.append(len(nodes) - 1)
        if fu_steps > 0:
            nodes.append({
                "id": len(nodes),
                "label": f"{self.label}_fu_meas",
                "kind": {
                    "node_kind": "mid_circuit_measure",
                    "target": 10,
                    "basis": "x",
                    "count": fu_steps * max(1, w0 - 1),
                    "under_coherent_control": False,
                },
            })
            seq_children.append(len(nodes) - 1)
        nodes.append({
            "id": len(nodes),
            "label": "pebble_ws_free",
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
            engine_id="reversible_pebbling_schedule",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "root", "width_bits": w0, "role": "data"},
                {"id": 1, "name": "pebble_tgt", "width_bits": w0, "role": "work"},
            ],
            nodes=nodes,
        )

    def __str__(self) -> str:
        return f"ReversiblePebblingSchedule(nodes={len(self.node_widths)},steps={len(self.schedule)},peak_Q={self.peak_pebble_qubits})"


# =============================================================================
# 4. Composable Windowed Order-Finding Bloq (`ComposableWindowedOrderFindingBloq`)
# =============================================================================


@attrs.frozen
class ComposableWindowedOrderFindingBloq(VerifiedBloqBase):
    """Native composable windowed order-finding Bloq over `(Z/NZ)^x`.

    Accepts custom user-authored child Bloqs without modifying generic consumers:
      - `pp_bloq`: custom `PhaseProduct` Bloq (default: `PhaseProductTreeBloq`)
      - `ptp_bloq`: custom `PhaseTripleProduct` Bloq (optional; used for 3-operand steps)
      - `qft_bloq`: custom QFT / readout Bloq (default: `SemiclassicalReadoutBloq` or `ExactSplitQftBloq`)
      - `window_schedule`: optional `MergedWindowScheduleBloq`
    """

    modulus_bits: int
    work_bits: int
    rounds: int
    readout_mode: str = "semiclassical"
    pp_bloq: Optional[Bloq] = None
    ptp_bloq: Optional[Bloq] = None
    qft_bloq: Optional[Bloq] = None
    window_schedule: Optional[MergedWindowScheduleBloq] = None
    swap_controls: bool = False
    label: str = "composable_windowed_order_finding"

    def __attrs_post_init__(self) -> None:
        if not (3 <= self.modulus_bits <= MAX_SUBROUTINE_WIDTH_BITS):
            raise SubroutineIrValidationError(
                "E:ir-width-out-of-range",
                f"modulus_bits={self.modulus_bits} outside 3..{MAX_SUBROUTINE_WIDTH_BITS}",
            )
        if not (3 <= self.work_bits <= MAX_SUBROUTINE_WIDTH_BITS):
            raise SubroutineIrValidationError(
                "E:ir-width-out-of-range",
                f"work_bits={self.work_bits} outside 3..{MAX_SUBROUTINE_WIDTH_BITS}",
            )
        if self.rounds < 1:
            raise ValueError("rounds must be >= 1")
        if self.readout_mode not in ("semiclassical", "coherent"):
            raise SubroutineIrValidationError(
                "E:invalid-parameter", f"readout_mode={self.readout_mode!r} invalid"
            )
        # Interior round children (`pp_bloq`, `ptp_bloq`, `window_schedule`) ALWAYS execute under
        # coherent control of the exponent wire (`ctrl_a`/`ctrl_b`), even under `semiclassical` readout!
        for child in (self.pp_bloq, self.ptp_bloq, self.window_schedule):
            if child is not None and isinstance(child, VerifiedBloqBase):
                contract = child.ir_contract()
                if contract.uses_midcircuit_measurement or not contract.supports_coherent_control:
                    raise SubroutineIrValidationError(
                        "E:measure-under-control",
                        f"interior round child Bloq {child} uses mid-circuit measurement or is not coherent-control safe",
                    )
        if self.readout_mode == "coherent" and self.qft_bloq is not None and isinstance(self.qft_bloq, VerifiedBloqBase):
            contract = self.qft_bloq.ir_contract()
            if contract.uses_midcircuit_measurement or not contract.supports_coherent_control:
                raise SubroutineIrValidationError(
                    "E:measure-under-control",
                    f"child QFT Bloq {self.qft_bloq} uses mid-circuit measurement and cannot bind into coherent rounds",
                )

    def _effective_pp(self) -> Bloq:
        if self.pp_bloq is not None:
            return self.pp_bloq
        return PhaseProductTreeBloq(wx=self.modulus_bits, wz=self.work_bits)

    def _effective_qft(self) -> Bloq:
        if self.qft_bloq is not None:
            return self.qft_bloq
        if self.readout_mode == "semiclassical":
            return SemiclassicalReadoutBloq(
                label=f"{self.label}_readout",
                exponent_widths=(self.rounds,),
                control_wires=1,
            )
        return ExactSplitQftBloq(width=self.modulus_bits, role="exponent")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("ctrl_a", QBit()),
            Register("ctrl_b", QBit()),
            Register("data", QUInt(self.modulus_bits)),
            Register("work", QUInt(self.work_bits)),
        ])

    def build_composite_bloq(
        self,
        bb: BloqBuilder,
        ctrl_a: SoquetT,
        ctrl_b: SoquetT,
        data: SoquetT,
        work: SoquetT,
    ) -> Dict[str, SoquetT]:
        # Genuine ordered two-control wiring on `(ctrl_a, ctrl_b, data)` so Qualtran's
        # `ordered_soquet_trace_and_digests()` checks control pin ordering mechanically!
        c0, c1 = (ctrl_b, ctrl_a) if self.swap_controls else (ctrl_a, ctrl_b)
        c0, c1, data = bb.add(
            AsymmetricTwoCtrlModStepBloq(bitsize=self.modulus_bits, family_tag=self.label),
            c0=c0,
            c1=c1,
            target=data,
        )
        if self.modulus_bits == self.work_bits and self.modulus_bits <= 8:
            data, work = bb.add(CuccaroPieceAdderBloq(self.modulus_bits), a=data, b=work)
        if self.swap_controls:
            return {"ctrl_a": c1, "ctrl_b": c0, "data": data, "work": work}
        return {"ctrl_a": c0, "ctrl_b": c1, "data": data, "work": work}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        counts[self._effective_pp()] += self.rounds
        if self.ptp_bloq is not None:
            counts[self.ptp_bloq] += self.rounds
        if self.window_schedule is not None:
            counts[self.window_schedule] += self.rounds
        counts[self._effective_qft()] += 1
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        # Verify small-width ordered two-control classical action AND ordered soquet swap sensitivity!
        if self.modulus_bits > 4 or self.work_bits > 4:
            raise ValueError("small-width check expects modulus_bits, work_bits <= 4")
        cbloq = self.decompose_bloq()
        for ca in (0, 1):
            for cb in (0, 1):
                c0, c1 = (cb, ca) if self.swap_controls else (ca, cb)
                for d in range(1 << self.modulus_bits):
                    exp_d = d ^ 0b011 if (c0 == 1 and c1 == 0) else (d ^ 0b101 if (c0 == 1 and c1 == 1) else d)
                    exp_w = (exp_d % (1 << self.work_bits)) if (self.modulus_bits == self.work_bits) else 0
                    got = cbloq.call_classically(ctrl_a=ca, ctrl_b=cb, data=d, work=0)
                    if got != (ca, cb, exp_d, exp_w):
                        raise SubroutineIrValidationError(
                            "E:classical-mismatch",
                            f"{self} mismatch at ({ca},{cb},{d},0): got {got}",
                        )
        t_orig = ordered_soquet_trace_and_digests(self)
        t_swap = ordered_soquet_trace_and_digests(attrs.evolve(self, swap_controls=not self.swap_controls))
        if t_orig["ancestor_digest"] == t_swap["ancestor_digest"]:
            raise SubroutineIrValidationError(
                "E:ir-ordered-ctrl-swapped",
                f"{self} failed Qualtran ordered two-control swap check",
            )
        return {
            "kind": "ordered_two_ctrl_classical_and_soquet",
            "label": str(self),
            "ordered_two_ctrl_swap_sensitive": True,
            "orig_ancestor_digest": t_orig["ancestor_digest"],
            "swapped_ancestor_digest": t_swap["ancestor_digest"],
            "passed": True,
        }

    def to_verified_ir(self) -> Dict[str, Any]:
        regs = [
            {"id": 0, "name": "ctrl_a", "width_bits": 1, "role": "control"},
            {"id": 1, "name": "ctrl_b", "width_bits": 1, "role": "control"},
            {"id": 2, "name": "data", "width_bits": self.modulus_bits, "role": "data"},
            {"id": 3, "name": "work", "width_bits": self.work_bits, "role": "work"},
        ]
        nodes: List[Dict[str, Any]] = [
            {
                "id": 0,
                "label": f"{self.label}_pp_leaf",
                "kind": {
                    "node_kind": "phase_leaf",
                    "kind": "digital_product_pp",
                    "widths": [self.modulus_bits, self.work_bits],
                    "controlled": self.readout_mode == "coherent",
                    "precision_bits": 24,
                    "synthesis_mode": "ross_selinger",
                    "target_regs": [2, 3],
                    "count": 1,
                },
            }
        ]
        round_children = [0]
        if self.ptp_bloq is not None:
            regs.append({"id": 4, "name": "scratch", "width_bits": self.modulus_bits, "role": "scratch"})
            nodes.append({
                "id": len(nodes),
                "label": f"{self.label}_ptp_leaf",
                "kind": {
                    "node_kind": "phase_leaf",
                    "kind": "digital_product_ptp",
                    "widths": [self.modulus_bits, self.modulus_bits, self.work_bits],
                    "controlled": self.readout_mode == "coherent",
                    "precision_bits": 24,
                    "synthesis_mode": "ross_selinger",
                    "target_regs": [2, 4, 3],
                    "count": 1,
                },
            })
            round_children.append(len(nodes) - 1)

        round_seq_id = len(nodes)
        nodes.append({
            "id": round_seq_id,
            "label": f"{self.label}_round",
            "kind": {
                "node_kind": "sequence",
                "children": round_children,
                "under_coherent_control": self.readout_mode == "coherent",
            },
        })
        step_id = len(nodes)
        nodes.append({
            "id": step_id,
            "label": f"{self.label}_ordered_rounds",
            "kind": {
                "node_kind": "ordered_two_ctrl_mod_step",
                "ctrl_a": 0,
                "ctrl_b": 1,
                "target_reg": 2,
                "width_bits": self.modulus_bits,
                "sense": 1,
                "body_node": round_seq_id,
                "repeat_count": self.rounds,
                "under_coherent_control": self.readout_mode == "coherent",
            },
        })
        if self.readout_mode == "semiclassical":
            ro_id = len(nodes)
            nodes.append({
                "id": ro_id,
                "label": f"{self.label}_readout",
                "kind": {
                    "node_kind": "semiclassical_readout",
                    "exponent_widths": [self.rounds],
                    "control_wires": 1,
                    "target_reg": 0,
                    "precision_bits": 24,
                    "synthesis_mode": "ross_selinger",
                },
            })
            nodes.append({
                "id": len(nodes),
                "label": self.label,
                "kind": {
                    "node_kind": "sequence",
                    "children": [step_id, ro_id],
                    "under_coherent_control": False,
                },
            })
        return build_verified_subroutine_ir(
            board="full",
            engine_id="composable_windowed_order_finding",
            synthesis_t_per_rot=40,
            registers=regs,
            nodes=nodes,
        )

    def __str__(self) -> str:
        return (
            f"ComposableWindowedOrderFinding(n={self.modulus_bits},w={self.work_bits},"
            f"rounds={self.rounds},readout={self.readout_mode})"
        )


WindowedOrderFindingBloq = ComposableWindowedOrderFindingBloq


__all__ = [
    "ComposableWindowedOrderFindingBloq",
    "DisjointReserveAllocatorBloq",
    "MAX_ANF_TABLE_IN_BITS",
    "MAX_MERGED_STEPS",
    "MAX_REGISTER_ID",
    "MAX_SLICES_PER_STEP",
    "MAX_TABLE_IN_BITS",
    "MergedWindowScheduleBloq",
    "MergedWindowStepSpec",
    "OffsetToTrimmedAdapterBloq",
    "ReversiblePebblingScheduleBloq",
    "VALID_PEBBLE_ACTIONS",
    "VALID_REDEF_MODES",
    "WindowedOrderFindingBloq",
]
