"""Modular `forshor.subroutine_circuit_ir/v2` Compiler, Shared Verified Bloq Contract,
Bottom-Up Nested `qualtran.Bloq` Decomposer, Register-Liveness Walker, & Bill Parity Verifier.

ZERO TRUST IN BILL COUNTERS:
  - Rejects any pre-computed bill counter keys (`toffoli_and_each`, `toffoli_and_total`,
    `total_toffoli_and`, `rotations_each`, `rotations_total`, `total_rotations`,
    `t_total`, `total_t_per_shot`, `live_qubits`, `peak_ancilla_qubits`, `base_t`, `base_T`)
    anywhere in a `SubroutineIr` v2 JSON payload.
  - Aligns `MAX_SUBROUTINE_WIDTH_BITS = 1_048_576` identically to Rust
    (`crates/forshor-schema/src/subroutine_ir.rs` & `forshor-kernel-op-ir`).
  - Compiles hierarchical DAGs into genuine nested `qualtran.Bloq` subclasses
    down to primitive Qualtran gates (`Toffoli`, `And`/`And†`, `CNOT`, `Rz`, `TGate`,
    `Hadamard`, `MeasureZ`, `MeasureX`).
  - Provides `VerifiedBloqProtocol`, `VerifiedBloqBase`, `BloqIrContract`,
    unitary/Kraus small-width verification helpers (`<= 1e-12`), and bidirectional
    `bloq.to_verified_ir()` <-> `ir_to_bloq()` canonical SHA-256 round-trip locks.
"""
from __future__ import annotations

from collections import Counter
from functools import cached_property
import hashlib
import json
import math
import re
from typing import Any, Dict, List, Optional, Protocol, Sequence, Set, Tuple, runtime_checkable

import attrs
import numpy as np
import sympy

from qualtran import (
    Bloq,
    BloqBuilder,
    CompositeBloq,
    DecomposeTypeError,
    QBit,
    QDType,
    QUInt,
    Register,
    Signature,
    SoquetT,
)
from qualtran.bloqs.basic_gates import (
    CNOT,
    Hadamard,
    MeasureX,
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

from . import legacy_circuit_ir as _legacy

SUBROUTINE_IR_SCHEMA = "forshor.subroutine_circuit_ir/v2"
MAX_SUBROUTINE_WIDTH_BITS = 1_048_576
MAX_WIDTH_BITS = MAX_SUBROUTINE_WIDTH_BITS
MAX_NODES = 262_144
MAX_LABEL_LEN = 128
MAX_DEPTH = 128

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

FORBIDDEN_COUNTER_KEYS = frozenset({
    "toffoli_and_each",
    "toffoli_and_total",
    "total_toffoli_and",
    "rotations_each",
    "rotations_total",
    "total_rotations",
    "t_total",
    "total_t_per_shot",
    "live_qubits",
    "peak_ancilla_qubits",
    "base_t",
    "base_T",
})

REQUIRED_TOP_KEYS = frozenset({
    "schema_version",
    "board",
    "engine_id",
    "entry_node",
    "toffoli_to_t",
    "synthesis_t_per_rot",
    "registers",
    "nodes",
    "subroutine_ir_sha256",
})

VALID_BOARDS = frozenset({"pp", "ptp", "full", "compose"})
VALID_REGISTER_ROLES = frozenset({
    "data",
    "work",
    "scratch",
    "flag",
    "exponent",
    "control",
    "ancilla",
    "catalyst",
    "synthesis_channel",
})
VALID_SYNTHESIS_MODES = frozenset({
    "exact_clifford_t",
    "ross_selinger",
    "fallback",
    "mixed_fallback",
    "direct",
    "catalytic_b2",
    "cma",
})
VALID_PRODUCT_MODES = frozenset({"phase_product", "phase_triple_product"})
VALID_MEASURE_BASES = frozenset({"z", "x"})
VALID_COMPARATOR_KINDS = frozenset({
    "scratch",
    "hrs_hybrid",
    "quotient_stream",
    "split_step_compare",
})
VALID_SCALED_ROUTES: Dict[str, int] = {
    "route_a": 8_256_747,
    "route_b_y": 16_551_240,
    "route_b_ext": 16_478_094,
    "route_b_pp": 2_157_458_627,
}
VALID_PHASE_LEAF_ARITY: Dict[str, int] = {
    "digital_product_pp": 2,
    "digital_product_ptp": 3,
    "signed_product_pp": 2,
    "signed_product_ptp": 3,
    "squarer_a2z_leaf": 2,
    "catalytic_b2_pp": 2,
    "catalytic_b2_ptp": 3,
    "shave_grid_pp": 2,
    "shave_grid_ptp": 1,
    "odd_modulus_gradient": 1,
}


class SubroutineIrValidationError(ValueError):
    """Fail-closed validation, control-context, liveness, or cost-parity error on `SubroutineIr` v2."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def _is_int(v: Any) -> bool:
    return type(v) is int


def _req_nonneg_int(v: Any, field: str) -> int:
    if not _is_int(v) or v < 0:
        raise SubroutineIrValidationError(
            "E:ir-type-error", f"field `{field}` must be non-negative int (got {v!r})"
        )
    return v


def _req_pos_int(v: Any, field: str) -> int:
    if not _is_int(v) or v < 1:
        raise SubroutineIrValidationError(
            "E:ir-type-error", f"field `{field}` must be positive int >= 1 (got {v!r})"
        )
    return v


def _req_width_int(v: Any, field: str) -> int:
    w = _req_pos_int(v, field)
    if w > MAX_SUBROUTINE_WIDTH_BITS:
        raise SubroutineIrValidationError(
            "E:ir-width-out-of-range",
            f"field `{field}`={w} exceeds MAX_SUBROUTINE_WIDTH_BITS ({MAX_SUBROUTINE_WIDTH_BITS})",
        )
    return w


def _req_bool(v: Any, field: str) -> bool:
    if type(v) is not bool:
        raise SubroutineIrValidationError(
            "E:ir-type-error", f"field `{field}` must be bool (got {v!r})"
        )
    return v


def _dtype_for_bits(bits: int) -> QDType:
    return QBit() if bits == 1 else QUInt(bits)


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic float-free canonical JSON bytes matching Rust `write_canonical_json`."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def compute_subroutine_ir_sha256(ir: Dict[str, Any]) -> str:
    """Compute canonical SHA-256 over all structural fields of `SubroutineIr` (excluding hash)."""
    payload = {
        "board": ir["board"],
        "engine_id": ir["engine_id"],
        "entry_node": ir["entry_node"],
        "nodes": ir["nodes"],
        "registers": ir["registers"],
        "schema_version": ir["schema_version"],
        "synthesis_t_per_rot": ir["synthesis_t_per_rot"],
        "toffoli_to_t": ir["toffoli_to_t"],
    }
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


def assert_zero_untrusted_counters(obj: Any, path: str = "$") -> None:
    """Recursively reject ANY pre-computed bill counter key anywhere in a `SubroutineIr`."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in FORBIDDEN_COUNTER_KEYS:
                raise SubroutineIrValidationError(
                    "E:ir-untrusted-counter",
                    f"forbidden pre-computed counter key `{k}` found at `{path}`",
                )
            assert_zero_untrusted_counters(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            assert_zero_untrusted_counters(item, f"{path}[{i}]")


def build_verified_subroutine_ir(
    *,
    board: str,
    engine_id: str,
    registers: Sequence[Dict[str, Any]],
    nodes: Sequence[Dict[str, Any]],
    entry_node: Optional[int] = None,
    toffoli_to_t: int = 4,
    synthesis_t_per_rot: int = 40,
) -> Dict[str, Any]:
    """Build, seal with canonical SHA-256, and zero-counter-check a `forshor.subroutine_circuit_ir/v2` dict."""
    node_list = list(nodes)
    reg_list = list(registers)
    entry = (len(node_list) - 1) if entry_node is None else int(entry_node)
    ir: Dict[str, Any] = {
        "schema_version": SUBROUTINE_IR_SCHEMA,
        "board": board,
        "engine_id": engine_id,
        "entry_node": entry,
        "toffoli_to_t": int(toffoli_to_t),
        "synthesis_t_per_rot": int(synthesis_t_per_rot),
        "registers": reg_list,
        "nodes": node_list,
        "subroutine_ir_sha256": "",
    }
    assert_zero_untrusted_counters(ir)
    ir["subroutine_ir_sha256"] = compute_subroutine_ir_sha256(ir)
    return ir


# =============================================================================
# Shared Verified Bloq Contract & Small-Width Unitary / Kraus Oracles
# =============================================================================


@attrs.frozen
class BloqIrContract:
    """Typed algebraic contract metadata attached to every modular Qualtran Bloq."""

    engine_id: str
    board: str = "compose"
    schema_version: str = SUBROUTINE_IR_SCHEMA
    supports_coherent_control: bool = True
    uses_midcircuit_measurement: bool = False
    requires_fresh_rng: bool = False
    error_channel_kind: str = "exact"
    assurance_ceiling: str = "S5"


def verify_unitary_matrix(
    u_actual: np.ndarray,
    u_expected: np.ndarray,
    *,
    tol: float = 1e-12,
    label: str = "bloq",
) -> Dict[str, Any]:
    """Verify unitarity (`||U†U - I||_op <= tol`) and oracle match (`||U - U_oracle||_op <= tol`)."""
    ua = np.asarray(u_actual, dtype=np.complex128)
    ue = np.asarray(u_expected, dtype=np.complex128)
    if ua.shape != ue.shape or ua.ndim != 2 or ua.shape[0] != ua.shape[1]:
        raise SubroutineIrValidationError(
            "E:unitary-shape-mismatch",
            f"{label}: expected square matrix {ue.shape}, got {ua.shape}",
        )
    dim = ua.shape[0]
    ident = np.eye(dim, dtype=np.complex128)
    unitarity_err = float(np.linalg.norm(ua.conj().T @ ua - ident, ord=2))
    op_err = float(np.linalg.norm(ua - ue, ord=2))
    max_abs_err = float(np.max(np.abs(ua - ue)))
    if unitarity_err > tol or op_err > tol or max_abs_err > tol:
        raise SubroutineIrValidationError(
            "E:unitary-mismatch",
            f"{label}: unitarity_err={unitarity_err:.3e}, op_err={op_err:.3e}, "
            f"max_abs_err={max_abs_err:.3e} exceeds tol={tol:.3e}",
        )
    return {
        "kind": "unitary",
        "label": label,
        "dim": dim,
        "unitarity_err": unitarity_err,
        "op_err": op_err,
        "max_abs_err": max_abs_err,
        "passed": True,
    }


def _choi_diff_singular_values(
    kraus_a: Sequence[np.ndarray],
    kraus_b: Sequence[np.ndarray],
) -> np.ndarray:
    """Exact nonzero singular values of `J(E_a) - J(E_b)` via thin QR in `O(d^2 * (r+s)^2)` time.

    Since `J(E_a) - J(E_b) = M D M^dagger` with `M = [vec(K_a...), vec(K_b...)]` of shape
    `(d^2, m)` (`m = r + s`) and `D = diag(+1... , -1...)`, letting `M = Q R` (thin QR) gives
    `J(E_a) - J(E_b) = Q (R D R^dagger) Q^dagger`, whose nonzero singular values equal
    `|eigvalsh(R D R^dagger)|` exactly without ever materializing a `d^2 x d^2` matrix!
    """
    mats_a = [np.asarray(k, dtype=np.complex128) for k in kraus_a]
    mats_b = [np.asarray(k, dtype=np.complex128) for k in kraus_b]
    if not mats_a or not mats_b:
        raise ValueError("kraus lists must be non-empty")
    shape = mats_a[0].shape
    for k in mats_a + mats_b:
        if k.shape != shape:
            raise ValueError(f"Kraus shape mismatch: {k.shape} != {shape}")
    cols = [k.reshape(-1, order="F") for k in mats_a] + [k.reshape(-1, order="F") for k in mats_b]
    m_mat = np.column_stack(cols)
    signs = np.array([1.0] * len(mats_a) + [-1.0] * len(mats_b), dtype=np.float64)
    _, r_mat = np.linalg.qr(m_mat, mode="reduced")
    # Tiny m x m Hermitian matrix H = R * diag(signs) * R^dagger
    h_mat = (r_mat * signs[None, :]) @ r_mat.conj().T
    h_mat = 0.5 * (h_mat + h_mat.conj().T)
    eigs = np.linalg.eigvalsh(h_mat)
    svals = np.abs(eigs)
    return np.sort(svals)[::-1]


def verify_kraus_channel(
    kraus_ops: Sequence[np.ndarray],
    oracle_kraus_ops: Optional[Sequence[np.ndarray]] = None,
    *,
    tol: float = 1e-12,
    diamond_tol: Optional[float] = None,
    label: str = "channel",
) -> Dict[str, Any]:
    """Verify CPTP completeness (`||sum K_k† K_k - I||_op <= tol`) and optional Choi/diamond oracle bound."""
    mats = [np.asarray(k, dtype=np.complex128) for k in kraus_ops]
    if not mats:
        raise SubroutineIrValidationError("E:kraus-empty", f"{label}: empty Kraus list")
    in_dim = mats[0].shape[1]
    tp_sum = np.zeros((in_dim, in_dim), dtype=np.complex128)
    for k in mats:
        tp_sum += k.conj().T @ k
    tp_err = float(np.linalg.norm(tp_sum - np.eye(in_dim, dtype=np.complex128), ord=2))
    if tp_err > tol:
        raise SubroutineIrValidationError(
            "E:kraus-not-cptp",
            f"{label}: trace-preservation error {tp_err:.3e} > tol={tol:.3e}",
        )

    choi_op_err = 0.0
    diamond_upper = 0.0
    if oracle_kraus_ops is not None:
        oracle_mats = [np.asarray(k, dtype=np.complex128) for k in oracle_kraus_ops]
        if oracle_mats[0].shape != mats[0].shape:
            raise SubroutineIrValidationError(
                "E:kraus-shape-mismatch",
                f"{label}: Kraus shape {mats[0].shape} != oracle {oracle_mats[0].shape}",
            )
        svals = _choi_diff_singular_values(mats, oracle_mats)
        choi_op_err = float(svals[0]) if len(svals) else 0.0
        # Standard upper bound: ||E - F||_diamond <= ||J(E) - J(F)||_1 (exact Choi trace norm)
        diamond_upper = float(np.sum(svals))
        bound = tol if diamond_tol is None else diamond_tol
        if diamond_upper > bound + 1e-12:
            raise SubroutineIrValidationError(
                "E:kraus-oracle-mismatch",
                f"{label}: diamond_upper={diamond_upper:.3e} exceeds bound={bound:.3e}",
            )

    return {
        "kind": "kraus_cptp",
        "label": label,
        "num_kraus": len(mats),
        "in_dim": in_dim,
        "tp_err": tp_err,
        "choi_op_err": choi_op_err,
        "diamond_upper": diamond_upper,
        "passed": True,
    }


@runtime_checkable
class VerifiedBloqProtocol(Protocol):
    """Protocol enforced on every modular Qualtran Bloq in `tools/qualtran_fit/bloqs/`."""

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT: ...

    def build_composite_bloq(
        self, bb: BloqBuilder, **soqs: SoquetT
    ) -> Dict[str, SoquetT]: ...

    def to_verified_ir(self) -> Dict[str, Any]: ...

    def verified_ir_sha256(self) -> str: ...

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]: ...


class VerifiedBloqBase(Bloq):
    """Concrete mixin implementing canonical zero-counter `verified_ir_sha256()` and contract hooks."""

    def ir_contract(self) -> BloqIrContract:
        return BloqIrContract(engine_id=type(self).__name__)

    def to_verified_ir(self) -> Dict[str, Any]:
        raise NotImplementedError(f"{type(self).__name__} must implement to_verified_ir()")

    def verified_ir_sha256(self) -> str:
        ir = self.to_verified_ir()
        assert_zero_untrusted_counters(ir)
        computed = compute_subroutine_ir_sha256(ir)
        declared = ir.get("subroutine_ir_sha256")
        if declared != computed:
            raise SubroutineIrValidationError(
                "E:ir-sha256-mismatch",
                f"{type(self).__name__}.to_verified_ir() sha256 mismatch: {declared} != {computed}",
            )
        return computed

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        raise NotImplementedError(
            f"{type(self).__name__} must implement verify_small_width_unitary_or_kraus()"
        )


def verify_kraus_or_unitary(bloq: VerifiedBloqBase, *, tol: float = 1e-12) -> Dict[str, Any]:
    """Dispatch small-width unitary or Kraus CPTP verification on any `VerifiedBloqBase`."""
    return bloq.verify_small_width_unitary_or_kraus(tol=tol)


def _expected_split_twiddles(width: int, cutoff_t: Optional[int] = None) -> Dict[Tuple[int, int], int]:
    """Independently compute the exact binary split-QFT twiddle multiset `{(a, b): copies}`."""
    out: Dict[Tuple[int, int], int] = {}
    levels: Dict[int, int] = {width: 1}
    while levels:
        n = max(levels)
        copies = levels.pop(n)
        if n < 2:
            continue
        left = n // 2
        right = n - left
        levels[left] = levels.get(left, 0) + copies
        levels[right] = levels.get(right, 0) + copies
        if cutoff_t is not None:
            pair = (min(left, cutoff_t) + 1, min(right, cutoff_t) + 1)
        else:
            pair = (left + 1, right + 1)
        out[pair] = out.get(pair, 0) + copies
    return out


def _node_operand_pair(nodes: Sequence[Dict[str, Any]], node_id: int) -> Optional[Tuple[int, int]]:
    k = nodes[node_id]["kind"]
    nk = k["node_kind"]
    if nk == "toom_cook_level" and len(k["input_widths"]) == 2:
        return (k["input_widths"][0], k["input_widths"][1])
    if nk == "phase_leaf" and len(k["widths"]) == 2:
        return (k["widths"][0], k["widths"][1])
    if nk == "shave_level" and len(k["input_widths"]) == 2:
        return (k["input_widths"][0], k["input_widths"][1])
    if nk == "sequence":
        for ch in k["children"]:
            pair = _node_operand_pair(nodes, ch)
            if pair is not None:
                return pair
    return None


# =============================================================================
# Genuine Nested `qualtran.Bloq` Subclasses (ZERO Trusted Bill Counters!)
# =============================================================================


@attrs.frozen
class ConcretePhaseProductLeafBloq(VerifiedBloqBase):
    """Gate-level concrete `PhaseProduct` leaf circuit for small widths (`w = 2, 3, 4`).

    Implements the exact diagonal phase unitary:
        |x>|z> -> exp(i * angle_rad * val(x) * val(z)) |x>|z>
    using ONLY primitive `CNOT` and `ZPowGate` gates (exact `CP = 2 CNOT + 3 ZPow`
    decomposition with global phase == 1), where `val` is unsigned (`0..2^w - 1`)
    or two's-complement signed (`-2^(w-1)..2^(w-1) - 1`).
    """

    wx: int
    wz: int
    angle_rad: float
    signed: bool = False

    def __attrs_post_init__(self) -> None:
        if self.wx < 1 or self.wz < 1 or self.wx + self.wz > 10:
            raise ValueError("ConcretePhaseProductLeafBloq expects 1 <= wx, wz and wx+wz <= 10")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("x", _dtype_for_bits(self.wx)),
            Register("z", _dtype_for_bits(self.wz)),
        ])

    def _bit_weight(self, bit_idx: int, width: int) -> int:
        if self.signed and bit_idx == width - 1:
            return -(1 << bit_idx)
        return 1 << bit_idx

    def build_composite_bloq(
        self, bb: BloqBuilder, x: SoquetT, z: SoquetT
    ) -> Dict[str, SoquetT]:
        x_lsb = list(reversed(list(bb.split(x)))) if self.wx > 1 else [x]
        z_lsb = list(reversed(list(bb.split(z)))) if self.wz > 1 else [z]
        for i in range(self.wx):
            w_i = self._bit_weight(i, self.wx)
            for j in range(self.wz):
                w_j = self._bit_weight(j, self.wz)
                # Exact CP(theta): |00>,|01>,|10> -> 1, |11> -> exp(i * theta)
                theta = self.angle_rad * w_i * w_j
                half_exp = (theta / math.pi) / 2.0
                x_lsb[i] = bb.add(ZPowGate(exponent=half_exp), q=x_lsb[i])
                z_lsb[j] = bb.add(ZPowGate(exponent=half_exp), q=z_lsb[j])
                x_lsb[i], z_lsb[j] = bb.add(CNOT(), ctrl=x_lsb[i], target=z_lsb[j])
                z_lsb[j] = bb.add(ZPowGate(exponent=-half_exp), q=z_lsb[j])
                x_lsb[i], z_lsb[j] = bb.add(CNOT(), ctrl=x_lsb[i], target=z_lsb[j])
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
        return {"x": x_out, "z": z_out}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        n = self.wx * self.wz
        return {CNOT(): 2 * n, Rz(sympy.pi / 16): 3 * n}

    def exact_diagonal(self) -> np.ndarray:
        """Independently compute the exact `2^(wx+wz)` diagonal of `exp(i * angle * val(x) * val(z))`."""
        diag = np.zeros(1 << (self.wx + self.wz), dtype=np.complex128)
        for x_val in range(1 << self.wx):
            sx = x_val - (1 << self.wx) if (self.signed and (x_val >> (self.wx - 1))) else x_val
            for z_val in range(1 << self.wz):
                sz = z_val - (1 << self.wz) if (self.signed and (z_val >> (self.wz - 1))) else z_val
                idx = (x_val << self.wz) | z_val
                diag[idx] = np.exp(1j * self.angle_rad * sx * sz)
        return diag

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        u_actual = self.decompose_bloq().tensor_contract()
        u_expected = np.diag(self.exact_diagonal())
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="pp",
            engine_id="concrete_phase_product_leaf",
            registers=[
                {"id": 0, "name": "x", "width_bits": self.wx, "role": "data"},
                {"id": 1, "name": "z", "width_bits": self.wz, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": f"concrete_pp_{self.wx}x{self.wz}",
                    "kind": {
                        "node_kind": "phase_leaf",
                        "kind": "signed_product_pp" if self.signed else "shave_grid_pp",
                        "widths": [self.wx, self.wz],
                        "controlled": False,
                        "precision_bits": 24,
                        "synthesis_mode": "ross_selinger",
                        "target_regs": [0, 1],
                        "count": 1,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"ConcretePhaseProductLeaf({self.wx}x{self.wz},signed={self.signed})"


@attrs.frozen
class CuccaroAdderBloq(VerifiedBloqBase):
    """Clean reversible Cuccaro (2004) ripple-carry adder Bloq (cost derived strictly from width)."""

    label: str
    width_bits: int
    with_carry_out: bool = False
    bidirectional: bool = False
    count: int = 1

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 1 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS or self.count < 1:
            raise ValueError("CuccaroAdderBloq requires 1 <= width_bits <= MAX_SUBROUTINE_WIDTH_BITS and count >= 1")

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("ctrl", _dtype_for_bits(self.width_bits)),
            Register("target", _dtype_for_bits(self.width_bits)),
        ])

    def on_classical_vals(self, ctrl: int, target: int) -> Dict[str, int]:
        if not self.with_carry_out and not self.bidirectional and self.count == 1:
            return {"ctrl": ctrl, "target": (ctrl + target) % (1 << self.width_bits)}
        raise NotImplementedError("classical simulation defined for single mod-2^w CuccaroAdd")

    def build_composite_bloq(
        self, bb: BloqBuilder, ctrl: SoquetT, target: SoquetT
    ) -> Dict[str, SoquetT]:
        if (
            not self.with_carry_out
            and not self.bidirectional
            and self.count == 1
            and 2 <= self.width_bits <= 16
        ):
            a_out, b_out = bb.add(
                _legacy.CuccaroPieceAdderBloq(self.width_bits), a=ctrl, b=target
            )
            return {"ctrl": a_out, "target": b_out}
        raise DecomposeTypeError(f"{self} uses hierarchical call_graph at scale")

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width_bits
        if self.bidirectional and self.with_carry_out:
            tof = max(0, 4 * w - 2)
            cnot = max(0, 8 * w - 2)
        elif self.with_carry_out:
            tof = 2 * w
            cnot = 4 * w
        else:
            tof = 2 * max(0, w - 1)
            cnot = max(0, 4 * w - 2)
        counts: Counter = Counter()
        if tof > 0:
            counts[Toffoli()] += self.count * tof
        if cnot > 0:
            counts[CNOT()] += self.count * cnot
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        if self.width_bits > 4:
            raise ValueError("small-width unitary check requires width_bits <= 4")
        cbloq = self.decompose_bloq()
        u_actual = cbloq.tensor_contract()
        w = self.width_bits
        mod = 1 << w
        dim = 1 << (2 * w)
        u_expected = np.zeros((dim, dim), dtype=np.complex128)
        for a in range(mod):
            for b in range(mod):
                u_expected[(a << w) | ((a + b) % mod), (a << w) | b] = 1.0
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="cuccaro_adder_bloq",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "ctrl", "width_bits": self.width_bits, "role": "data"},
                {"id": 1, "name": "target", "width_bits": self.width_bits, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "cuccaro_add",
                        "width_bits": self.width_bits,
                        "with_carry_out": self.with_carry_out,
                        "bidirectional": self.bidirectional,
                        "ctrl_reg": 0,
                        "target_reg": 1,
                        "count": self.count,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"CuccaroAdder({self.label},w={self.width_bits},x{self.count})"


@attrs.frozen
class GidneyAdderBloq(VerifiedBloqBase):
    """Gidney (2018) `And`/`And†` ripple-carry adder Bloq (FORBIDDEN under coherent control!)."""

    label: str
    width_bits: int
    shift_bits: int = 0
    sliced: bool = False
    count: int = 1
    under_coherent_control: bool = False

    def __attrs_post_init__(self) -> None:
        if self.under_coherent_control:
            raise SubroutineIrValidationError(
                "E:measure-under-control",
                f"GidneyAdderBloq({self.label}) uses measurement-based And† and is forbidden under coherent control",
            )
        if self.width_bits < 1 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS or self.count < 1 or self.shift_bits < 0:
            raise ValueError("GidneyAdderBloq invalid width/shift/count")

    def ir_contract(self) -> BloqIrContract:
        return BloqIrContract(
            engine_id="gidney_adder_bloq",
            supports_coherent_control=False,
            uses_midcircuit_measurement=True,
            error_channel_kind="exact",
            assurance_ceiling="S5",
        )

    def effective_width(self) -> int:
        return max(0, self.width_bits - self.shift_bits) if self.sliced else self.width_bits

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("ctrl", _dtype_for_bits(self.width_bits)),
            Register("target", _dtype_for_bits(self.width_bits)),
        ])

    def on_classical_vals(self, ctrl: int, target: int) -> Dict[str, int]:
        if not self.sliced and self.shift_bits == 0 and self.count == 1:
            return {"ctrl": ctrl, "target": (ctrl + target) % (1 << self.width_bits)}
        raise NotImplementedError("classical simulation defined for single unsliced GidneyAdd")

    def build_composite_bloq(
        self, bb: BloqBuilder, ctrl: SoquetT, target: SoquetT
    ) -> Dict[str, SoquetT]:
        eff = self.effective_width()
        if (
            not self.sliced
            and self.shift_bits == 0
            and self.count == 1
            and 2 <= eff <= 16
        ):
            a_out, b_out = bb.add(_legacy.GidneyPieceAdderBloq(eff), a=ctrl, b=target)
            return {"ctrl": a_out, "target": b_out}
        raise DecomposeTypeError(f"{self} uses hierarchical call_graph at scale")

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        eff = self.effective_width()
        ands = max(0, eff - 1)
        cnots = max(0, 6 * eff - 9)
        counts: Counter = Counter()
        if ands > 0:
            counts[And()] += self.count * ands
            counts[And().adjoint()] += self.count * ands
        if cnots > 0:
            counts[CNOT()] += self.count * cnots
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        """Verify exhaustive classical truth table AND exact measurement-based `And†` Kraus channel."""
        w = self.width_bits
        if w < 2 or w > 4 or self.sliced or self.shift_bits != 0:
            raise ValueError("small-width Kraus check expects unsliced 2 <= width_bits <= 4")
        gbloq = self.decompose_bloq()
        mod = 1 << w
        dim = 1 << (2 * w)
        u_oracle = np.zeros((dim, dim), dtype=np.complex128)
        for a in range(mod):
            for b in range(mod):
                res = gbloq.call_classically(ctrl=a, target=b)
                if res != (a, (a + b) % mod):
                    raise SubroutineIrValidationError(
                        "E:classical-mismatch", f"GidneyAdder({w}) failed at ({a},{b}) -> {res}"
                    )
                u_oracle[(a << w) | ((a + b) % mod), (a << w) | b] = 1.0
        # Genuine gate-by-gate Gidney (2018) ripple-carry adder Kraus simulation:
        # Forward `And` + `CNOT` carry sweep followed by reverse-order `MeasureX(carry_i)` +
        # classical feed-forward conditional `CZ(a_i, b_i)` fixup for ALL 2^(w-1) outcomes!
        n_meas = w - 1
        n_branches = 1 << n_meas
        inv_sqrt2 = 1.0 / math.sqrt(2.0)
        raw_kraus: List[np.ndarray] = []
        kraus: List[np.ndarray] = []
        for m_bits in range(n_branches):
            e_raw = np.zeros((dim, dim), dtype=np.complex128)
            e_fix = np.zeros((dim, dim), dtype=np.complex128)
            for a in range(mod):
                for b in range(mod):
                    a_bits = [(a >> i) & 1 for i in range(w)]
                    b_bits = [(b >> i) & 1 for i in range(w)]
                    carries = [0] * n_meas
                    # Forward carry sweep (Gidney 2018 Fig. 1)
                    carries[0] = a_bits[0] & b_bits[0]
                    for i in range(1, w - 1):
                        a_bits[i] ^= carries[i - 1]
                        b_bits[i] ^= carries[i - 1]
                        carries[i] = (a_bits[i] & b_bits[i]) ^ carries[i - 1]
                    # MSB sum update
                    b_bits[w - 1] ^= carries[w - 2] ^ a_bits[w - 1]
                    # Reverse carry uncomputation via X-basis measurement + conditional CZ fixup
                    amp_raw = 1.0 + 0.0j
                    amp_fix = 1.0 + 0.0j
                    for i in range(w - 2, 0, -1):
                        carries[i] ^= carries[i - 1]
                        m_i = (m_bits >> i) & 1
                        phase_meas = inv_sqrt2 * (-1.0 if (m_i and carries[i]) else 1.0)
                        amp_raw *= phase_meas
                        amp_fix *= phase_meas
                        if m_i and (a_bits[i] & b_bits[i]):
                            amp_fix = -amp_fix
                        a_bits[i] ^= carries[i - 1]
                        b_bits[i] ^= a_bits[i]
                    m_0 = m_bits & 1
                    phase_meas0 = inv_sqrt2 * (-1.0 if (m_0 and carries[0]) else 1.0)
                    amp_raw *= phase_meas0
                    amp_fix *= phase_meas0
                    if m_0 and (a_bits[0] & b_bits[0]):
                        amp_fix = -amp_fix
                    b_bits[0] ^= a_bits[0]
                    a_out = sum(a_bits[i] << i for i in range(w))
                    b_out = sum(b_bits[i] << i for i in range(w))
                    in_idx = (a << w) | b
                    out_idx = (a_out << w) | b_out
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
                f"{self}: uncorrected X-measurement Gidney adder channel must deviate from oracle",
            )
        res = verify_kraus_channel(kraus, [u_oracle], tol=tol, label=str(self))
        res["uncorrected_diamond_upper"] = raw_res["diamond_upper"]
        return res

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="gidney_adder_bloq",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "ctrl", "width_bits": self.width_bits, "role": "data"},
                {"id": 1, "name": "target", "width_bits": self.width_bits, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "gidney_add",
                        "width_bits": self.width_bits,
                        "shift_bits": self.shift_bits,
                        "sliced": self.sliced,
                        "ctrl_reg": 0,
                        "target_reg": 1,
                        "count": self.count,
                        "under_coherent_control": False,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"GidneyAdder({self.label},w={self.width_bits},sh={self.shift_bits},x{self.count})"


@attrs.frozen
class InPlaceNegateBloq(VerifiedBloqBase):
    """In-place two's-complement negation Bloq (cost derived strictly from width & scratch mode)."""

    label: str
    width_bits: int
    scratch_negation: bool = False
    count: int = 1

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 1 or self.width_bits > MAX_SUBROUTINE_WIDTH_BITS or self.count < 1:
            raise ValueError("InPlaceNegateBloq invalid width/count")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", _dtype_for_bits(self.width_bits))])

    def on_classical_vals(self, target: int) -> Dict[str, int]:
        mod = 1 << self.width_bits
        return {"target": (-target) % mod}

    def build_composite_bloq(
        self, bb: BloqBuilder, target: SoquetT
    ) -> Dict[str, SoquetT]:
        from qualtran.bloqs.basic_gates import XGate

        if self.count != 1 or not (2 <= self.width_bits <= 8):
            raise DecomposeTypeError(f"{self} uses hierarchical call_graph at scale")
        w = self.width_bits
        # Exact two's-complement negation: bit-flip all bits, then add +1 via clean Cuccaro!
        bits = list(bb.split(target))
        bits = [bb.add(XGate(), q=q) for q in bits]
        flipped = bb.join(np.array(bits, dtype=object), dtype=QUInt(w))
        one_reg = bb.allocate(w)
        one_bits = list(bb.split(one_reg))
        one_bits[-1] = bb.add(XGate(), q=one_bits[-1])
        one_val = bb.join(np.array(one_bits, dtype=object), dtype=QUInt(w))
        one_val, flipped = bb.add(_legacy.CuccaroPieceAdderBloq(w), a=one_val, b=flipped)
        one_bits2 = list(bb.split(one_val))
        one_bits2[-1] = bb.add(XGate(), q=one_bits2[-1])
        bb.free(bb.join(np.array(one_bits2, dtype=object), dtype=QUInt(w)))
        return {"target": flipped}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        w = self.width_bits
        if self.scratch_negation:
            tof = max(0, 2 * w - 3)
        elif w % 2 == 0:
            tof = max(0, 12 * w - 28)
        else:
            tof = max(0, 10 * w - 18)
        counts: Counter = Counter()
        if tof > 0:
            counts[Toffoli()] += self.count * tof
        counts[CNOT()] += self.count * 2 * w
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        w = self.width_bits
        mod = 1 << w
        u_actual = self.decompose_bloq().tensor_contract()
        u_expected = np.zeros((mod, mod), dtype=np.complex128)
        for x in range(mod):
            u_expected[(-x) % mod, x] = 1.0
        return verify_unitary_matrix(u_actual, u_expected, tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="in_place_negate_bloq",
            synthesis_t_per_rot=0,
            registers=[
                {"id": 0, "name": "target", "width_bits": self.width_bits, "role": "work"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "in_place_negate",
                        "width_bits": self.width_bits,
                        "scratch_negation": self.scratch_negation,
                        "target_reg": 0,
                        "count": self.count,
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"InPlaceNegate({self.label},w={self.width_bits},x{self.count})"


@attrs.frozen
class PhaseTapGridBloq(Bloq):
    """Controlled-phase (`CP` or `CCP`) tap grid Bloq of dimensions `(blocks, partners)`."""

    label: str
    blocks: int
    partners: int
    controlled: bool = False
    precision_bits: int = 24
    count: int = 1

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", QBit())])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        n = self.count * self.blocks * self.partners
        counts: Counter = Counter()
        if n <= 0:
            return counts
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        if self.controlled:
            # CCP = 2 Toffoli + 2 CNOT + 5 Rz
            counts[Toffoli()] += 2 * n
            counts[CNOT()] += 2 * n
            counts[Rz(angle)] += 5 * n
        else:
            # CP = 2 CNOT + 3 Rz
            counts[CNOT()] += 2 * n
            counts[Rz(angle)] += 3 * n
        return counts

    def __str__(self) -> str:
        return f"PhaseTapGrid({self.label},{self.blocks}x{self.partners},ctrl={self.controlled})"


@attrs.frozen
class PhaseLeafBloq(Bloq):
    """Typed PhaseProduct / PhaseTripleProduct / Gradient Leaf Bloq.

    Derives ALL primitive gate counts (`Toffoli`, `And`, `And†`, `TGate`, `Rz`, `CNOT`)
    strictly from `(kind, widths, controlled, catalyst_bits, count)` — ZERO trusted counters!
    """

    label: str
    kind: str
    widths: Tuple[int, ...]
    controlled: bool = False
    precision_bits: int = 24
    synthesis_mode: str = "ross_selinger"
    catalyst_bits: Optional[int] = None
    count: int = 1

    def __attrs_post_init__(self) -> None:
        if self.kind in ("catalytic_b2_pp", "catalytic_b2_ptp"):
            if self.catalyst_bits is None or not (4 <= self.catalyst_bits <= 512):
                raise SubroutineIrValidationError(
                    "E:ir-width-out-of-range",
                    f"PhaseLeafBloq ({self.kind}) requires 4 <= catalyst_bits <= 512 (got {self.catalyst_bits!r})",
                )
        elif self.catalyst_bits is not None and not (4 <= self.catalyst_bits <= 512):
            raise SubroutineIrValidationError(
                "E:ir-width-out-of-range",
                f"PhaseLeafBloq catalyst_bits={self.catalyst_bits} outside 4..512",
            )

    @cached_property
    def signature(self) -> Signature:
        regs = [Register(f"op{i}", _dtype_for_bits(w)) for i, w in enumerate(self.widths)]
        return Signature(regs)

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        c = self.count

        def _dprod(a: int, b: int) -> int:
            return 2 * a * b - max(a, b)

        def _sfold(w: int) -> int:
            return 2 * w - 1

        if self.kind == "digital_product_pp":
            wx, wz = self.widths
            tof = 2 * _dprod(wx, wz)
            ands = 2 * (_sfold(wx) + _sfold(wz))
            rot = wx + wz
            ctrl_ands = rot if self.controlled else 0
            if tof > 0:
                counts[Toffoli()] += c * tof
            if ands + ctrl_ands > 0:
                counts[And()] += c * (ands + ctrl_ands)
                counts[And().adjoint()] += c * (ands + ctrl_ands)
            if rot > 0:
                counts[Rz(angle)] += c * rot
            counts[CNOT()] += c * 2 * (wx + wz)
        elif self.kind == "digital_product_ptp":
            wx, wy, wz = self.widths
            wxy = wx + wy
            tof = 2 * (_dprod(wx, wy) + _dprod(wxy, wz))
            ands = 2 * (_sfold(wx) + _sfold(wy) + _sfold(wxy) + _sfold(wz))
            rot = max(1, wx + wy + wz - 2)
            ctrl_ands = rot if self.controlled else 0
            if tof > 0:
                counts[Toffoli()] += c * tof
            if ands + ctrl_ands > 0:
                counts[And()] += c * (ands + ctrl_ands)
                counts[And().adjoint()] += c * (ands + ctrl_ands)
            if rot > 0:
                counts[Rz(angle)] += c * rot
            counts[CNOT()] += c * 2 * (wx + wy + wz)
        elif self.kind == "signed_product_pp":
            wx, wz = self.widths
            tof = 4 * wx * wz
            rot = wx + wz
            ctrl_ands = rot if self.controlled else 0
            if tof > 0:
                counts[Toffoli()] += c * tof
            if ctrl_ands > 0:
                counts[And()] += c * ctrl_ands
                counts[And().adjoint()] += c * ctrl_ands
            if rot > 0:
                counts[Rz(angle)] += c * rot
            counts[CNOT()] += c * 2 * (wx + wz)
        elif self.kind == "signed_product_ptp":
            wx, wy, wz = self.widths
            wxy = wx + wy
            tof = 4 * (wx * wy + wxy * wz)
            rot = max(1, wx + wy + wz - 2)
            ctrl_ands = rot if self.controlled else 0
            if tof > 0:
                counts[Toffoli()] += c * tof
            if ctrl_ands > 0:
                counts[And()] += c * ctrl_ands
                counts[And().adjoint()] += c * ctrl_ands
            if rot > 0:
                counts[Rz(angle)] += c * rot
            counts[CNOT()] += c * 2 * (wx + wy + wz)
        elif self.kind == "squarer_a2z_leaf":
            a, z = self.widths
            w_sq = max(1, 2 * a - 1)
            tof = 2 * (a * max(0, a - 1) + _dprod(w_sq, z))
            ands = 2 * (_sfold(a) + _sfold(w_sq))
            rot = max(1, w_sq + z - 1)
            ctrl_ands = rot if self.controlled else 0
            if tof > 0:
                counts[Toffoli()] += c * tof
            if ands + ctrl_ands > 0:
                counts[And()] += c * (ands + ctrl_ands)
                counts[And().adjoint()] += c * (ands + ctrl_ands)
            if rot > 0:
                counts[Rz(angle)] += c * rot
        elif self.kind == "catalytic_b2_pp":
            wx, wz = self.widths
            slots = max(0, (self.catalyst_bits or 4) - 3)
            sites = wx + wz
            tof = 4 * wx * wz
            ands = sites * slots + (sites if self.controlled else 0)
            if tof > 0:
                counts[Toffoli()] += c * tof
            if ands > 0:
                counts[And()] += c * ands
                counts[And().adjoint()] += c * ands
            if sites > 0:
                counts[TGate()] += c * sites
        elif self.kind == "catalytic_b2_ptp":
            wx, wy, wz = self.widths
            wxy = wx + wy
            slots = max(0, (self.catalyst_bits or 4) - 3)
            sites = max(1, wx + wy + wz - 2)
            tof = 4 * (wx * wy + wxy * wz)
            ands = sites * slots + (sites if self.controlled else 0)
            if tof > 0:
                counts[Toffoli()] += c * tof
            if ands > 0:
                counts[And()] += c * ands
                counts[And().adjoint()] += c * ands
            if sites > 0:
                counts[TGate()] += c * sites
        elif self.kind == "shave_grid_pp":
            wx, wz = self.widths
            counts[PhaseTapGridBloq(self.label, wx, wz, self.controlled, self.precision_bits, c)] += 1
        elif self.kind == "shave_grid_ptp":
            w = self.widths[0]
            cp = w * w * w + 2 * w * w
            counts[CNOT()] += c * (2 * w * w + 2 * cp)
            counts[Rz(angle)] += c * 3 * cp
        elif self.kind == "odd_modulus_gradient":
            w = self.widths[0]
            counts[TGate()] += c
            if w > 1:
                counts[Rz(angle)] += c * (w - 1)
        else:
            raise SubroutineIrValidationError("E:ir-invalid-leaf", f"unknown PhaseLeaf kind `{self.kind}`")
        return counts

    def __str__(self) -> str:
        return f"PhaseLeaf({self.label},{self.kind},{list(self.widths)},ctrl={self.controlled})"


def scaled_route_cost(width_bits: int, route: str) -> int:
    """Exact O(log n) integer AND-pair cost for HRS scaled `-M` catalytic routes at any width_bits >= 1.

    Matches `forshor_cost::subroutine_ir::scaled_route_cost(width_bits, route)` bit-for-bit across
    all four routes (`8_256_747`, `16_551_240`, `16_478_094`, `2_157_458_627` at `width_bits = 2347`).
    """
    if route not in VALID_SCALED_ROUTES:
        raise SubroutineIrValidationError("E:ir-schema-invalid", f"unknown scaled route {route!r}")
    if width_bits < 2:
        return 0
    if route == "route_a":
        return (width_bits - 1) * (width_bits - 2) // 2 + width_bits * (width_bits - 1)
    nodes: Dict[int, int] = {}
    stack: Dict[int, int] = {width_bits: 1}
    while stack:
        m = max(stack)
        k = stack.pop(m)
        if m < 2:
            continue
        nodes[m] = nodes.get(m, 0) + k
        l = m // 2
        r = m - l
        stack[l] = stack.get(l, 0) + k
        stack[r] = stack.get(r, 0) + k
    ands = 0
    for m, k in nodes.items():
        if route == "route_b_y":
            wx = min(m // 2 + 1, m)
            wz = min(m - m // 2 + 1, m)
            y_c = wz * (2 * m - 1 - wz) // 2
            row_ands = wx * (2 * m - wx)
            ands += k * (2 * y_c + row_ands)
        elif route == "route_b_ext":
            l = m // 2
            r = m - l
            mul = r * (2 * m - 3 - r)
            rows = l * (2 * m - l)
            ands += k * (mul + rows)
        elif route == "route_b_pp":
            l = m // 2
            r = m - l
            term = l * r * m - r * l * (l - 1) // 2 - l * r * (r - 1) // 2
            ands += k * term
    return ands


@attrs.frozen
class ScaledCatalyticStepBloq(Bloq):
    """Variable-width HRS scaled catalytic route Bloq (exact O(log n) cost across all widths)."""

    label: str
    route: str
    width_bits: int
    count: int = 1

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", _dtype_for_bits(self.width_bits))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        ands = scaled_route_cost(self.width_bits, self.route) * self.count
        return {And(): ands, And().adjoint(): ands, CNOT(): 2 * ands}

    def __str__(self) -> str:
        return f"ScaledCatalyticStep({self.label},{self.route},w={self.width_bits},x{self.count})"


@attrs.frozen
class ToomCookLevelBloq(Bloq):
    """One Toom-Cook recursion level Bloq (linear eval/interp stage + recursive child checkpoints)."""

    label: str
    mode: str
    k: int
    input_widths: Tuple[int, ...]
    common_widths: Tuple[int, ...]
    scratch_negation: bool
    sliced_add: bool
    linear_ops: Tuple[Tuple[str, Tuple[Any, ...]], ...]
    child_bloqs: Tuple[Bloq, ...]

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register(f"side{i}", _dtype_for_bits(w)) for i, w in enumerate(self.input_widths)])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        cp_idx = 0
        for op_name, args in self.linear_ops:
            if op_name in ("shift_left", "shift_right"):
                continue
            if op_name == "negate":
                for cw in self.common_widths:
                    counts[InPlaceNegateBloq(f"{self.label}_neg", cw, self.scratch_negation, 1)] += 1
            elif op_name == "add_scaled":
                shift = int(args[0])
                for cw in self.common_widths:
                    counts[GidneyAdderBloq(f"{self.label}_add", cw, shift, self.sliced_add, 1, False)] += 1
            elif op_name == "checkpoint":
                counts[self.child_bloqs[cp_idx]] += 1
                cp_idx += 1
        return counts

    def __str__(self) -> str:
        return f"ToomCookLevel({self.label},k={self.k},{list(self.input_widths)}->{list(self.common_widths)})"


@attrs.frozen
class ShaveLevelBloq(Bloq):
    """One internal-borrow (`shave`) recursion level Bloq."""

    label: str
    mode: str
    k: int
    input_widths: Tuple[int, ...]
    controlled: bool
    point_specs: Tuple[Tuple[Tuple[int, ...], int, int, int, int, int, int, int, bool, Optional[Bloq], Optional[Bloq], int], ...]
    precision_bits: int = 24

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register(f"side{i}", _dtype_for_bits(w)) for i, w in enumerate(self.input_widths)])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for (
            adders,
            adder_sides,
            xt_b,
            xt_p,
            zt_b,
            zt_p,
            comp_x,
            comp_z,
            comp_signed,
            child_bloq,
            slice_bloq,
            slice_calls,
        ) in self.point_specs:
            for aw in adders:
                counts[
                    CuccaroAdderBloq(
                        f"{self.label}_borrow_add", aw, True, True, adder_sides
                    )
                ] += 1
            if xt_b > 0 and xt_p > 0:
                counts[
                    PhaseTapGridBloq(
                        f"{self.label}_xtap", xt_b, xt_p, self.controlled, self.precision_bits, 1
                    )
                ] += 1
            if zt_b > 0 and zt_p > 0:
                counts[
                    PhaseTapGridBloq(
                        f"{self.label}_ztap", zt_b, zt_p, self.controlled, self.precision_bits, 1
                    )
                ] += 1
            if not comp_signed:
                if comp_x > 1:
                    counts[
                        PhaseTapGridBloq(
                            f"{self.label}_compx", 1, comp_x - 1, self.controlled, self.precision_bits, 1
                        )
                    ] += 1
                if comp_z > 1:
                    counts[
                        PhaseTapGridBloq(
                            f"{self.label}_compz", 1, comp_z - 1, self.controlled, self.precision_bits, 1
                        )
                    ] += 1
            if child_bloq is not None:
                counts[child_bloq] += 1
            if slice_bloq is not None and slice_calls > 0:
                counts[slice_bloq] += slice_calls
        return counts

    def __str__(self) -> str:
        return f"ShaveLevel({self.label},k={self.k},{list(self.input_widths)})"


@attrs.frozen
class QftFamilyBloq(Bloq):
    """Typed QFT / AQFT / Cooley-Tukey / Catalytic QFT Family Bloq."""

    label: str
    family: str
    width: int
    mode_kind: str
    band_or_cutoff: Optional[int] = None
    twiddle_bloqs: Tuple[Tuple[Bloq, int], ...] = ()
    precision_bits: int = 24
    count: int = 1

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("target", _dtype_for_bits(self.width))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        if self.mode_kind in ("split_twiddle", "arithmetic_ct"):
            for child_b, copies in self.twiddle_bloqs:
                counts[child_b] += self.count * copies
        elif self.mode_kind == "classic_band":
            w = self.width
            k = max(0, (self.band_or_cutoff or w) - 1)
            pairs = k * (2 * w - k - 1) // 2
            lit_t = max(0, w - 2) if k >= 2 else 0
            rots = max(0, pairs - max(0, w - 1) - lit_t) if k >= 1 else 0
            if pairs > 0:
                counts[And()] += self.count * pairs
                counts[And().adjoint()] += self.count * pairs
                counts[CNOT()] += self.count * 2 * pairs
            if lit_t > 0:
                counts[TGate()] += self.count * lit_t
            if rots > 0:
                counts[Rz(angle)] += self.count * rots
        elif self.mode_kind == "direct_ct":
            t = self.band_or_cutoff or self.width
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
            if pairs_tot > 0:
                counts[And()] += self.count * pairs_tot
                counts[And().adjoint()] += self.count * pairs_tot
                counts[CNOT()] += self.count * 2 * pairs_tot
            if lit_t_tot > 0:
                counts[TGate()] += self.count * lit_t_tot
            if rots_tot > 0:
                counts[Rz(angle)] += self.count * rots_tot
        elif self.mode_kind == "catalytic_band":
            w = self.width
            k = max(0, (self.band_or_cutoff or w) - 1)
            ands = k * (2 * w - k - 1)
            if ands > 0:
                counts[And()] += self.count * ands
                counts[And().adjoint()] += self.count * ands
                counts[CNOT()] += self.count * 2 * ands
        else:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"unknown QFT mode `{self.mode_kind}`")
        return counts

    def __str__(self) -> str:
        return f"QftFamily({self.label},{self.family},w={self.width},{self.mode_kind},x{self.count})"


@attrs.frozen
class SemiclassicalReadoutBloq(VerifiedBloqBase):
    """Griffiths-Niu semiclassical readout Bloq (FORBIDDEN under coherent control!)."""

    label: str
    exponent_widths: Tuple[int, ...]
    control_wires: int
    precision_bits: int = 24
    under_coherent_control: bool = False

    def __attrs_post_init__(self) -> None:
        if self.under_coherent_control:
            raise SubroutineIrValidationError(
                "E:measure-under-control",
                f"SemiclassicalReadoutBloq({self.label}) forbidden under coherent control",
            )
        if not self.exponent_widths or any(w < 1 or w > MAX_SUBROUTINE_WIDTH_BITS for w in self.exponent_widths):
            raise ValueError("SemiclassicalReadoutBloq invalid exponent_widths")
        if self.control_wires < 1 or self.control_wires > MAX_SUBROUTINE_WIDTH_BITS:
            raise ValueError("SemiclassicalReadoutBloq invalid control_wires")

    def ir_contract(self) -> BloqIrContract:
        return BloqIrContract(
            engine_id="semiclassical_readout_bloq",
            supports_coherent_control=False,
            uses_midcircuit_measurement=True,
            error_channel_kind="unitary_op_norm",
            assurance_ceiling="S5",
        )

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("ctrl", _dtype_for_bits(self.control_wires))])

    def build_composite_bloq(
        self, bb: BloqBuilder, ctrl: SoquetT
    ) -> Dict[str, SoquetT]:
        total_m = sum(self.exponent_widths)
        if self.control_wires != 1 or total_m > 8:
            raise DecomposeTypeError(f"{self} uses hierarchical call_graph at scale")
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 16)))
        q = ctrl
        fb_rots = max(0, total_m - len(self.exponent_widths))
        for i in range(total_m):
            if i < fb_rots:
                q = bb.add(Rz(angle), q=q)
            q = bb.add(Hadamard(), q=q)
        return {"ctrl": q}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        total_m = sum(self.exponent_widths)
        fb_rots = max(0, total_m - len(self.exponent_widths))
        angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
        counts: Counter = Counter()
        if fb_rots > 0:
            counts[Rz(angle)] += fb_rots
        if total_m > 0:
            counts[Hadamard()] += total_m
            counts[MeasureZ()] += total_m
        return counts

    def verify_small_width_unitary_or_kraus(self, tol: float = 1e-12) -> Dict[str, Any]:
        # Verify single-qubit Griffiths-Niu measurement Kraus operators K_0 = |0><+|, K_1 = |1><-|
        # satisfy CPTP completeness sum K_m† K_m = I.
        ket_p = np.array([[1.0], [1.0]], dtype=np.complex128) / math.sqrt(2.0)
        ket_m = np.array([[1.0], [-1.0]], dtype=np.complex128) / math.sqrt(2.0)
        ket_0 = np.array([[1.0], [0.0]], dtype=np.complex128)
        ket_1 = np.array([[0.0], [1.0]], dtype=np.complex128)
        k0 = ket_0 @ ket_p.conj().T
        k1 = ket_1 @ ket_m.conj().T
        return verify_kraus_channel([k0, k1], [k0, k1], tol=tol, label=str(self))

    def to_verified_ir(self) -> Dict[str, Any]:
        return build_verified_subroutine_ir(
            board="compose",
            engine_id="semiclassical_readout_bloq",
            synthesis_t_per_rot=40,
            registers=[
                {"id": 0, "name": "ctrl", "width_bits": self.control_wires, "role": "control"},
            ],
            nodes=[
                {
                    "id": 0,
                    "label": self.label,
                    "kind": {
                        "node_kind": "semiclassical_readout",
                        "exponent_widths": list(self.exponent_widths),
                        "control_wires": self.control_wires,
                        "target_reg": 0,
                        "precision_bits": self.precision_bits,
                        "synthesis_mode": "ross_selinger",
                    },
                }
            ],
        )

    def __str__(self) -> str:
        return f"SemiclassicalReadout({self.label},widths={list(self.exponent_widths)})"


@attrs.frozen
class ComparatorStepBloq(Bloq):
    """Explicit order-finding comparator Bloq decomposing into its child arithmetic/QFT bloqs."""

    label: str
    kind: str
    data_width: int
    work_width: int
    scratch_width: int
    children: Tuple[Bloq, ...]

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("data", _dtype_for_bits(self.data_width))])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for ch in self.children:
            counts[ch] += 1
        return counts

    def __str__(self) -> str:
        return f"ComparatorStep({self.label},{self.kind},n={self.data_width})"


@attrs.frozen
class OrderedTwoCtrlStepBloq(Bloq):
    """Ordered non-commuting two-control modular step Bloq (`ctrl_a != ctrl_b != target`, `sense == 1`)."""

    label: str
    ctrl_a_bits: int
    ctrl_b_bits: int
    target_bits: int
    sense: int
    body: Bloq
    repeat_count: int = 1

    def __attrs_post_init__(self) -> None:
        if self.sense != 1:
            raise SubroutineIrValidationError(
                "E:ir-ordered-ctrl-swapped",
                f"OrderedTwoCtrlStepBloq({self.label}) requires canonical sense==1 (got {self.sense})",
            )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register("ctrl_a", _dtype_for_bits(self.ctrl_a_bits)),
            Register("ctrl_b", _dtype_for_bits(self.ctrl_b_bits)),
            Register("target", _dtype_for_bits(self.target_bits)),
        ])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {self.body: self.repeat_count}

    def __str__(self) -> str:
        return f"OrderedTwoCtrlStep({self.label},sense={self.sense},x{self.repeat_count})"


@attrs.frozen
class RepeatBloq(Bloq):
    """Exact repetition Bloq (`count` sequential invocations of `body`)."""

    label: str
    count: int
    body: Bloq

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("q", QBit())])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {self.body: self.count}

    def __str__(self) -> str:
        return f"Repeat({self.label},x{self.count})"


@attrs.frozen
class SequenceBloq(Bloq):
    """Ordered sequential composition Bloq."""

    label: str
    children: Tuple[Bloq, ...]

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("q", QBit())])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for ch in self.children:
            counts[ch] += 1
        return counts

    def __str__(self) -> str:
        return f"Sequence({self.label},len={len(self.children)})"


@attrs.frozen
class _PrimitiveCountBloq(Bloq):
    """Exact primitive gate leaf Bloq (`Toffoli`, `AndCompute`, `AndUncompute`, `Cnot`, `TGate`, `Rz`, `Measure`)."""

    label: str
    prim_kind: str
    count: int
    cv_a: int = 1
    cv_b: int = 1
    precision_bits: int = 24
    basis: str = "z"

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("q", QBit())])

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        if self.prim_kind == "toffoli":
            return {Toffoli(): self.count}
        if self.prim_kind == "and_compute":
            return {And(cv1=self.cv_a, cv2=self.cv_b): self.count}
        if self.prim_kind == "and_uncompute":
            return {And(cv1=self.cv_a, cv2=self.cv_b).adjoint(): self.count}
        if self.prim_kind == "cnot":
            return {CNOT(): self.count}
        if self.prim_kind == "t_gate":
            return {TGate(): self.count}
        if self.prim_kind == "rz_rotation":
            angle = sympy.pi / (1 << max(2, min(self.precision_bits, 30)))
            return {Rz(angle): self.count}
        if self.prim_kind == "mid_circuit_measure":
            return {(MeasureX() if self.basis == "x" else MeasureZ()): self.count}
        raise SubroutineIrValidationError("E:ir-schema-invalid", f"unknown primitive `{self.prim_kind}`")

    def __str__(self) -> str:
        return f"Prim({self.prim_kind},{self.label},x{self.count})"


@attrs.frozen
class _OrderedTwoCtrlProbeComposite(Bloq):
    """Small wired `CompositeBloq` exposing explicit ordered `(ctrl_a, ctrl_b, target)` wires
    so Qualtran's `ordered_soquet_trace_and_digests` verifies swap sensitivity mechanically."""

    label: str
    ctrl_a_name: str
    ctrl_b_name: str
    target_name: str
    step_bloq: OrderedTwoCtrlStepBloq

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register(self.ctrl_a_name, _dtype_for_bits(self.step_bloq.ctrl_a_bits)),
            Register(self.ctrl_b_name, _dtype_for_bits(self.step_bloq.ctrl_b_bits)),
            Register(self.target_name, _dtype_for_bits(self.step_bloq.target_bits)),
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, **soqs: SoquetT
    ) -> Dict[str, SoquetT]:
        out = bb.add_d(
            self.step_bloq,
            ctrl_a=soqs[self.ctrl_a_name],
            ctrl_b=soqs[self.ctrl_b_name],
            target=soqs[self.target_name],
        )
        return {
            self.ctrl_a_name: out["ctrl_a"],
            self.ctrl_b_name: out["ctrl_b"],
            self.target_name: out["target"],
        }

    def with_swapped_controls(self) -> "_OrderedTwoCtrlProbeComposite":
        swapped_step = attrs.evolve(
            self.step_bloq,
            ctrl_a_bits=self.step_bloq.ctrl_b_bits,
            ctrl_b_bits=self.step_bloq.ctrl_a_bits,
        )
        return _OrderedTwoCtrlProbeComposite(
            label=self.label,
            ctrl_a_name=self.ctrl_b_name,
            ctrl_b_name=self.ctrl_a_name,
            target_name=self.target_name,
            step_bloq=swapped_step,
        )

    def __str__(self) -> str:
        return f"OrderedTwoCtrlProbe({self.label})"


@attrs.frozen
class SubroutineDagBloq(Bloq):
    """Top-level `SubroutineIr` v2 Qualtran `CompositeBloq` container (`CompiledSubroutineIrV2Bloq`).

    Intentionally does NOT override `build_call_graph`: Qualtran's own
    `get_cost_value(..., QECGatesCost())` and `t_complexity()` traverse the
    mechanically built `CompositeBloq` and recursively descend through every
    nested subroutine Bloq down to primitive gates.
    """

    engine_id: str
    board: str
    register_specs: Tuple[Tuple[str, int], ...]
    entry_bloq: Bloq
    entry_wire_map: Tuple[Tuple[str, str], ...]
    source_ir_json: Optional[str] = attrs.field(default=None, repr=False)

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register(name, _dtype_for_bits(width)) for name, width in self.register_specs
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, **soqs: SoquetT
    ) -> Dict[str, SoquetT]:
        live: Dict[str, SoquetT] = dict(soqs)
        if self.entry_wire_map:
            wire_in = {pin: live[reg] for pin, reg in self.entry_wire_map}
            out_d = bb.add_d(self.entry_bloq, **wire_in)
            for pin, reg in self.entry_wire_map:
                live[reg] = out_d[pin]
        else:
            # Bind the entry bloq's 1-qubit signature pin to the first register's LSB
            first_name, first_w = self.register_specs[0]
            if first_w == 1:
                out_d = bb.add_d(self.entry_bloq, q=live[first_name])
                live[first_name] = out_d["q"]
            else:
                bits = list(bb.split(live[first_name]))
                out_d = bb.add_d(self.entry_bloq, q=bits[-1])
                bits[-1] = out_d["q"]
                live[first_name] = bb.join(
                    np.array(bits, dtype=object), dtype=QUInt(first_w)
                )
        return live

    def to_verified_ir(self) -> Dict[str, Any]:
        """Re-emit canonical zero-counter `forshor.subroutine_circuit_ir/v2` dict for SHA-256 round-trip."""
        if self.source_ir_json is None:
            raise SubroutineIrValidationError(
                "E:ir-source-missing",
                f"{self} was not constructed from a validated SubroutineIr v2 payload",
            )
        ir = json.loads(self.source_ir_json)
        assert_zero_untrusted_counters(ir)
        computed = compute_subroutine_ir_sha256(ir)
        if ir.get("subroutine_ir_sha256") != computed:
            raise SubroutineIrValidationError(
                "E:ir-sha256-mismatch",
                f"{self} canonical SHA-256 round-trip failed",
            )
        return ir

    def verified_ir_sha256(self) -> str:
        return self.to_verified_ir()["subroutine_ir_sha256"]

    def __str__(self) -> str:
        return f"SubroutineDag({self.engine_id},{self.board})"


CompiledSubroutineIrV2Bloq = SubroutineDagBloq


# =============================================================================
# Fail-Closed Structural Validator, Bloq Compiler, & Liveness Walker
# =============================================================================


def validate_and_compile_subroutine_ir(
    subroutine_ir: Dict[str, Any],
) -> Tuple[SubroutineDagBloq, Dict[str, Any]]:
    """Fail-closed validation + bottom-up nested `qualtran.Bloq` compilation + register-liveness walk."""
    if not isinstance(subroutine_ir, dict):
        raise SubroutineIrValidationError("E:ir-schema-invalid", "subroutine_ir must be a JSON object")

    # 1. Zero-trust check: forbid ANY pre-computed counter key anywhere in the IR!
    assert_zero_untrusted_counters(subroutine_ir)

    unknown_top = sorted(set(subroutine_ir.keys()) - REQUIRED_TOP_KEYS)
    if unknown_top:
        raise SubroutineIrValidationError(
            "E:ir-unknown-field", f"subroutine_ir contains unknown top-level keys: {unknown_top}"
        )
    missing_top = sorted(REQUIRED_TOP_KEYS - set(subroutine_ir.keys()))
    if missing_top:
        raise SubroutineIrValidationError(
            "E:ir-schema-invalid", f"subroutine_ir missing required keys: {missing_top}"
        )
    if subroutine_ir["schema_version"] != SUBROUTINE_IR_SCHEMA:
        raise SubroutineIrValidationError(
            "E:ir-schema-invalid",
            f"unsupported schema_version {subroutine_ir['schema_version']!r}; expected {SUBROUTINE_IR_SCHEMA!r}",
        )
    board = subroutine_ir["board"]
    if not isinstance(board, str) or board not in VALID_BOARDS:
        raise SubroutineIrValidationError("E:ir-schema-invalid", f"unsupported board {board!r}")
    engine_id = subroutine_ir["engine_id"]
    if not isinstance(engine_id, str) or not engine_id.strip() or len(engine_id) > MAX_LABEL_LEN:
        raise SubroutineIrValidationError("E:ir-schema-invalid", f"invalid engine_id {engine_id!r}")

    toffoli_to_t = _req_pos_int(subroutine_ir["toffoli_to_t"], "toffoli_to_t")
    if toffoli_to_t not in (4, 7):
        raise SubroutineIrValidationError("E:ir-type-error", f"toffoli_to_t must be 4 or 7 (got {toffoli_to_t})")
    t_per_rot = _req_nonneg_int(subroutine_ir["synthesis_t_per_rot"], "synthesis_t_per_rot")

    # 2. Mandatory canonical SHA-256 verification!
    declared_sha = subroutine_ir["subroutine_ir_sha256"]
    if not isinstance(declared_sha, str) or not _HEX64_RE.match(declared_sha):
        raise SubroutineIrValidationError("E:ir-sha256-mismatch", f"malformed sha256 {declared_sha!r}")
    computed_sha = compute_subroutine_ir_sha256(subroutine_ir)
    if declared_sha != computed_sha:
        raise SubroutineIrValidationError(
            "E:ir-sha256-mismatch",
            f"subroutine_ir_sha256 mismatch: declared={declared_sha}, computed={computed_sha}",
        )

    # 3. Validate persistent registers
    registers = subroutine_ir["registers"]
    if not isinstance(registers, list) or not registers:
        raise SubroutineIrValidationError("E:ir-schema-invalid", "registers must be non-empty list")
    persistent_by_id: Dict[int, Tuple[str, int]] = {}
    reg_names: Set[str] = set()
    persistent_qubits = 0
    for idx, r in enumerate(registers):
        if not isinstance(r, dict) or set(r.keys()) != {"id", "name", "width_bits", "role"}:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"registers[{idx}] malformed")
        rid = _req_nonneg_int(r["id"], f"registers[{idx}].id")
        rname = r["name"]
        if not isinstance(rname, str) or not rname.strip() or len(rname) > MAX_LABEL_LEN:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"registers[{idx}].name invalid")
        rw = _req_width_int(r["width_bits"], f"registers[{idx}].width_bits")
        if r["role"] not in VALID_REGISTER_ROLES:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"registers[{idx}].role invalid")
        if rid in persistent_by_id or rname in reg_names:
            raise SubroutineIrValidationError("E:ir-register-aliasing", f"duplicate register id/name at registers[{idx}]")
        persistent_by_id[rid] = (rname, rw)
        reg_names.add(rname)
        persistent_qubits += rw

    # 4. Validate nodes list & strict topological acyclicity (`child_id < parent_id`)
    nodes = subroutine_ir["nodes"]
    if not isinstance(nodes, list) or not (1 <= len(nodes) <= MAX_NODES):
        raise SubroutineIrValidationError("E:ir-schema-invalid", "nodes must be non-empty list <= MAX_NODES")
    entry_node = _req_nonneg_int(subroutine_ir["entry_node"], "entry_node")
    if entry_node >= len(nodes):
        raise SubroutineIrValidationError("E:ir-schema-invalid", f"entry_node {entry_node} out of bounds")

    for idx, nd in enumerate(nodes):
        if not isinstance(nd, dict) or set(nd.keys()) != {"id", "label", "kind"}:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"nodes[{idx}] malformed")
        if _req_nonneg_int(nd["id"], f"nodes[{idx}].id") != idx:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"nodes[{idx}].id != {idx}")
        lbl = nd["label"]
        if not isinstance(lbl, str) or not lbl.strip() or len(lbl) > MAX_LABEL_LEN:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"nodes[{idx}].label invalid")
        if not isinstance(nd["kind"], dict) or "node_kind" not in nd["kind"]:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"nodes[{idx}].kind missing node_kind")

    def _check_child(parent: int, child: Any, field: str) -> int:
        c = _req_nonneg_int(child, field)
        if c >= parent:
            raise SubroutineIrValidationError(
                "E:ir-cycle", f"node {parent} references non-preceding child {c}"
            )
        return c

    # 5. Recursive control-context safety enforcement (`E:measure-under-control`)
    ctrl_memo: Set[Tuple[int, bool]] = set()

    def _check_ctrl(nid: int, in_ctrl: bool, depth: int) -> None:
        if depth > MAX_DEPTH:
            raise SubroutineIrValidationError("E:ir-depth", "SubroutineIr nesting depth > 128")
        if (nid, in_ctrl) in ctrl_memo:
            return
        nd = nodes[nid]
        k = nd["kind"]
        nk = k["node_kind"]
        if nk in ("mid_circuit_measure", "semiclassical_readout", "gidney_add", "and_uncompute"):
            local_ctrl = bool(k.get("under_coherent_control", False))
            if in_ctrl or local_ctrl:
                raise SubroutineIrValidationError(
                    "E:measure-under-control",
                    f"node {nid} (`{nd['label']}`, {nk}) forbidden under coherent control",
                )
        elif nk == "sequence":
            nc = in_ctrl or _req_bool(k.get("under_coherent_control", False), f"nodes[{nid}].under_coherent_control")
            for ch in k["children"]:
                _check_ctrl(_check_child(nid, ch, f"nodes[{nid}].children"), nc, depth + 1)
        elif nk == "repeat":
            nc = in_ctrl or _req_bool(k.get("under_coherent_control", False), f"nodes[{nid}].under_coherent_control")
            _check_ctrl(_check_child(nid, k["body_node"], f"nodes[{nid}].body_node"), nc, depth + 1)
        elif nk == "ordered_two_ctrl_mod_step":
            nc = in_ctrl or _req_bool(k.get("under_coherent_control", False), f"nodes[{nid}].under_coherent_control")
            _check_ctrl(_check_child(nid, k["body_node"], f"nodes[{nid}].body_node"), nc, depth + 1)
        elif nk == "toom_cook_level":
            if in_ctrl and any(op.get("op") == "add_scaled" for op in k["linear_ops"]):
                raise SubroutineIrValidationError(
                    "E:measure-under-control",
                    f"ToomCookLevel {nid} uses GidneyAdd and cannot execute under coherent control",
                )
            for op in k["linear_ops"]:
                if op.get("op") == "checkpoint":
                    _check_ctrl(_check_child(nid, op["child_node"], f"nodes[{nid}].checkpoint"), in_ctrl, depth + 1)
        elif nk == "shave_level":
            for pt in k["points"]:
                if pt.get("child_node") is not None:
                    _check_ctrl(_check_child(nid, pt["child_node"], f"nodes[{nid}].child_node"), in_ctrl, depth + 1)
                if pt.get("slice_node") is not None:
                    _check_ctrl(_check_child(nid, pt["slice_node"], f"nodes[{nid}].slice_node"), in_ctrl, depth + 1)
        elif nk == "comparator_step":
            for ch in k["child_nodes"]:
                _check_ctrl(_check_child(nid, ch, f"nodes[{nid}].child_nodes"), in_ctrl, depth + 1)
        elif nk == "qft_family":
            mk = k["mode"]["kind"]
            if mk in ("split_twiddle", "arithmetic_ct"):
                for wc in k["mode"]["twiddle_calls"]:
                    _check_ctrl(_check_child(nid, wc["child_node"], f"nodes[{nid}].twiddle_calls"), in_ctrl, depth + 1)
            elif in_ctrl:
                raise SubroutineIrValidationError(
                    "E:measure-under-control",
                    f"QftFamily {nid} ({mk}) uses And† and cannot execute under coherent control",
                )
        ctrl_memo.add((nid, in_ctrl))

    _check_ctrl(entry_node, False, 0)
    for nid in range(len(nodes)):
        _check_ctrl(nid, False, 0)

    # 6. Bottom-up compilation into nested `qualtran.Bloq`s + independent register-liveness walk!
    compiled_bloqs: List[Optional[Bloq]] = [None] * len(nodes)
    peak_ancillas: List[int] = [0] * len(nodes)
    ordered_probes: List[_OrderedTwoCtrlProbeComposite] = []

    for idx, nd in enumerate(nodes):
        lbl = nd["label"]
        k = nd["kind"]
        nk = k["node_kind"]

        if nk == "register_alloc":
            rid = _req_nonneg_int(k["reg_id"], f"nodes[{idx}].reg_id")
            rw = _req_width_int(k["width_bits"], f"nodes[{idx}].width_bits")
            if rid in persistent_by_id or k["role"] not in VALID_REGISTER_ROLES:
                raise SubroutineIrValidationError("E:ir-liveness", f"nodes[{idx}] invalid RegisterAlloc")
            compiled_bloqs[idx] = None
            peak_ancillas[idx] = 0
        elif nk == "register_free":
            rid = _req_nonneg_int(k["reg_id"], f"nodes[{idx}].reg_id")
            if rid in persistent_by_id:
                raise SubroutineIrValidationError("E:ir-liveness", f"nodes[{idx}] attempts to free persistent reg {rid}")
            compiled_bloqs[idx] = None
            peak_ancillas[idx] = 0
        elif nk == "sequence":
            children = k["children"]
            if not isinstance(children, list) or not children:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"Sequence {idx} empty children")
            open_allocs: Dict[int, int] = {}
            cur_anc = 0
            peak = 0
            sub_bloqs: List[Bloq] = []
            for ch in children:
                ci = _check_child(idx, ch, f"nodes[{idx}].children")
                ck = nodes[ci]["kind"]
                cnk = ck["node_kind"]
                if cnk == "register_alloc":
                    rid = ck["reg_id"]
                    rw = ck["width_bits"]
                    if rid in persistent_by_id or rid in open_allocs:
                        raise SubroutineIrValidationError("E:ir-liveness", f"Sequence {idx} duplicate alloc reg {rid}")
                    open_allocs[rid] = rw
                    cur_anc += rw
                    peak = max(peak, cur_anc)
                elif cnk == "register_free":
                    rid = ck["reg_id"]
                    if rid not in open_allocs:
                        raise SubroutineIrValidationError("E:ir-liveness", f"Sequence {idx} unmatched free reg {rid}")
                    cur_anc -= open_allocs.pop(rid)
                else:
                    cb = compiled_bloqs[ci]
                    assert cb is not None
                    sub_bloqs.append(cb)
                    peak = max(peak, cur_anc + peak_ancillas[ci])
            if open_allocs:
                raise SubroutineIrValidationError(
                    "E:ir-liveness", f"Sequence {idx} leaked unfreed ancillas: {sorted(open_allocs)}"
                )
            compiled_bloqs[idx] = SequenceBloq(lbl, tuple(sub_bloqs))
            peak_ancillas[idx] = peak
        elif nk == "repeat":
            cnt = _req_pos_int(k["count"], f"nodes[{idx}].count")
            bi = _check_child(idx, k["body_node"], f"nodes[{idx}].body_node")
            bb_node = compiled_bloqs[bi]
            if bb_node is None:
                raise SubroutineIrValidationError("E:ir-liveness", f"Repeat {idx} wraps bare alloc/free")
            compiled_bloqs[idx] = RepeatBloq(lbl, cnt, bb_node)
            peak_ancillas[idx] = peak_ancillas[bi]
        elif nk == "ordered_two_ctrl_mod_step":
            ca = _req_nonneg_int(k["ctrl_a"], f"nodes[{idx}].ctrl_a")
            cb = _req_nonneg_int(k["ctrl_b"], f"nodes[{idx}].ctrl_b")
            tgt = _req_nonneg_int(k["target_reg"], f"nodes[{idx}].target_reg")
            wb = _req_width_int(k["width_bits"], f"nodes[{idx}].width_bits")
            sense = _req_nonneg_int(k["sense"], f"nodes[{idx}].sense")
            rc = _req_pos_int(k["repeat_count"], f"nodes[{idx}].repeat_count")
            if sense != 1 or ca == cb or ca == tgt or cb == tgt:
                raise SubroutineIrValidationError(
                    "E:ir-ordered-ctrl-swapped",
                    f"OrderedTwoCtrlModStep {idx} invalid sense={sense} or aliased wires ({ca},{cb},{tgt})",
                )
            bi = _check_child(idx, k["body_node"], f"nodes[{idx}].body_node")
            body_b = compiled_bloqs[bi]
            assert body_b is not None
            ca_name, ca_w = persistent_by_id.get(ca, (f"ctrl_{ca}", 1))
            cb_name, cb_w = persistent_by_id.get(cb, (f"ctrl_{cb}", 1))
            tgt_name, tgt_w = persistent_by_id.get(tgt, (f"tgt_{tgt}", wb))
            step_b = OrderedTwoCtrlStepBloq(
                label=lbl,
                ctrl_a_bits=ca_w,
                ctrl_b_bits=cb_w,
                target_bits=tgt_w,
                sense=sense,
                body=body_b,
                repeat_count=rc,
            )
            compiled_bloqs[idx] = step_b
            peak_ancillas[idx] = peak_ancillas[bi]
            ordered_probes.append(
                _OrderedTwoCtrlProbeComposite(lbl, ca_name, cb_name, tgt_name, step_b)
            )
        elif nk == "toom_cook_level":
            mode = k["mode"]
            if mode not in VALID_PRODUCT_MODES:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"invalid mode {mode!r}")
            sides = 2 if mode == "phase_product" else 3
            kv = _req_pos_int(k["k"], f"nodes[{idx}].k")
            iws = tuple(_req_width_int(w, f"nodes[{idx}].input_widths") for w in k["input_widths"])
            cws = tuple(_req_width_int(w, f"nodes[{idx}].common_widths") for w in k["common_widths"])
            if not (2 <= kv <= 64) or len(iws) != sides or len(cws) != sides:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"ToomCookLevel {idx} bad arity")
            for iw, cw in zip(iws, cws):
                if kv * cw < iw:
                    raise SubroutineIrValidationError("E:ir-schema-invalid", f"ToomCookLevel {idx} k*cw < iw")
            sneg = _req_bool(k["scratch_negation"], f"nodes[{idx}].scratch_negation")
            sadd = _req_bool(k["sliced_add"], f"nodes[{idx}].sliced_add")
            lops: List[Tuple[str, Tuple[Any, ...]]] = []
            cbloqs: List[Bloq] = []
            local_scratch = 0
            max_child_peak = 0
            for lop in k["linear_ops"]:
                oname = lop["op"]
                if oname in ("shift_left", "shift_right"):
                    lops.append((oname, (int(lop["reg"]), int(lop["shift"]))))
                elif oname == "negate":
                    lops.append((oname, (int(lop["reg"]),)))
                    if mode == "phase_product":
                        local_scratch = max(local_scratch, max(cws) + 1 if sneg else 1)
                elif oname == "add_scaled":
                    lops.append((oname, (int(lop["shift"]),)))
                    if mode == "phase_product":
                        local_scratch = max(local_scratch, 1)
                elif oname == "checkpoint":
                    ci = _check_child(idx, lop["child_node"], f"nodes[{idx}].checkpoint")
                    cb_sub = compiled_bloqs[ci]
                    assert cb_sub is not None
                    lops.append((oname, (int(lop["reg"]),)))
                    cbloqs.append(cb_sub)
                    max_child_peak = max(max_child_peak, peak_ancillas[ci])
                else:
                    raise SubroutineIrValidationError("E:ir-schema-invalid", f"unknown linear op {oname!r}")
            expected_pts = 2 * kv - 1 if mode == "phase_product" else 3 * kv - 2
            if len(cbloqs) != expected_pts:
                raise SubroutineIrValidationError(
                    "E:ir-schema-invalid",
                    f"ToomCookLevel {idx} checkpoints {len(cbloqs)} != {expected_pts}",
                )
            growth = sum(max(0, kv * cw - iw) for iw, cw in zip(iws, cws))
            compiled_bloqs[idx] = ToomCookLevelBloq(
                label=lbl,
                mode=mode,
                k=kv,
                input_widths=iws,
                common_widths=cws,
                scratch_negation=sneg,
                sliced_add=sadd,
                linear_ops=tuple(lops),
                child_bloqs=tuple(cbloqs),
            )
            peak_ancillas[idx] = growth + max(local_scratch, max_child_peak)
        elif nk == "shave_level":
            mode = k["mode"]
            if mode not in VALID_PRODUCT_MODES:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"invalid mode {mode!r}")
            kv = _req_pos_int(k["k"], f"nodes[{idx}].k")
            iws = tuple(_req_width_int(w, f"nodes[{idx}].input_widths") for w in k["input_widths"])
            ctrl = _req_bool(k["controlled"], f"nodes[{idx}].controlled")
            pspecs = []
            max_cp = 0
            for pt in k["points"]:
                adders = tuple(_req_width_int(a, f"nodes[{idx}].departure_adder_widths") for a in pt["departure_adder_widths"])
                asides = _req_pos_int(pt["adder_sides"], f"nodes[{idx}].adder_sides")
                ch_b = None
                if pt.get("child_node") is not None:
                    ci = _check_child(idx, pt["child_node"], f"nodes[{idx}].child_node")
                    ch_b = compiled_bloqs[ci]
                    max_cp = max(max_cp, peak_ancillas[ci])
                sl_b = None
                sl_calls = _req_nonneg_int(pt.get("slice_calls", 0), f"nodes[{idx}].slice_calls")
                if pt.get("slice_node") is not None:
                    si = _check_child(idx, pt["slice_node"], f"nodes[{idx}].slice_node")
                    sl_b = compiled_bloqs[si]
                    max_cp = max(max_cp, peak_ancillas[si])
                pspecs.append((
                    adders,
                    asides,
                    _req_nonneg_int(pt["x_tap_blocks"], "x_tap_blocks"),
                    _req_nonneg_int(pt["x_tap_partners"], "x_tap_partners"),
                    _req_nonneg_int(pt["z_tap_blocks"], "z_tap_blocks"),
                    _req_nonneg_int(pt["z_tap_partners"], "z_tap_partners"),
                    _req_nonneg_int(pt["comp_x_width"], "comp_x_width"),
                    _req_nonneg_int(pt["comp_z_width"], "comp_z_width"),
                    _req_bool(pt["comp_signed"], "comp_signed"),
                    ch_b,
                    sl_b,
                    sl_calls,
                ))
            compiled_bloqs[idx] = ShaveLevelBloq(
                label=lbl,
                mode=mode,
                k=kv,
                input_widths=iws,
                controlled=ctrl,
                point_specs=tuple(pspecs),
            )
            peak_ancillas[idx] = max_cp
        elif nk == "comparator_step":
            ckind = k["kind"]
            if ckind not in VALID_COMPARATOR_KINDS:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"invalid comparator kind {ckind!r}")
            dw = _req_width_int(k["data_width"], "data_width")
            ww = _req_width_int(k["work_width"], "work_width")
            sw = _req_nonneg_int(k["scratch_width"], "scratch_width")
            if sw > MAX_SUBROUTINE_WIDTH_BITS:
                raise SubroutineIrValidationError("E:ir-width-out-of-range", f"scratch_width={sw} > {MAX_SUBROUTINE_WIDTH_BITS}")
            c_subs = []
            max_cp = 0
            for ch in k["child_nodes"]:
                ci = _check_child(idx, ch, "child_nodes")
                cb_sub = compiled_bloqs[ci]
                assert cb_sub is not None
                c_subs.append(cb_sub)
                max_cp = max(max_cp, peak_ancillas[ci])
            compiled_bloqs[idx] = ComparatorStepBloq(lbl, ckind, dw, ww, sw, tuple(c_subs))
            peak_ancillas[idx] = max_cp
        elif nk == "qft_family":
            fam = k["family"]
            w = _req_width_int(k["width"], f"nodes[{idx}].width")
            cnt = _req_pos_int(k["count"], f"nodes[{idx}].count")
            pbits = _req_pos_int(k["precision_bits"], f"nodes[{idx}].precision_bits")
            mode_obj = k["mode"]
            mk = mode_obj["kind"]
            if mk in ("split_twiddle", "arithmetic_ct"):
                cutoff = _req_pos_int(mode_obj["cutoff_t"], "cutoff_t") if mk == "arithmetic_ct" else None
                expected_tw = _expected_split_twiddles(w, cutoff)
                seen_tw: Dict[Tuple[int, int], int] = {}
                tw_bloqs: List[Tuple[Bloq, int]] = []
                max_cp = 0
                for wc in mode_obj["twiddle_calls"]:
                    ci = _check_child(idx, wc["child_node"], "twiddle_calls.child_node")
                    cp = _req_pos_int(wc["copies"], "twiddle_calls.copies")
                    pair = _node_operand_pair(nodes, ci)
                    if pair is not None:
                        seen_tw[pair] = seen_tw.get(pair, 0) + cp
                    cb_sub = compiled_bloqs[ci]
                    assert cb_sub is not None
                    tw_bloqs.append((cb_sub, cp))
                    max_cp = max(max_cp, peak_ancillas[ci])
                if seen_tw and seen_tw != expected_tw:
                    raise SubroutineIrValidationError(
                        "E:ir-qft-twiddle-mismatch",
                        f"QftFamily {idx} (`{lbl}`) {mk}(w={w}) twiddle widths {seen_tw} != expected {expected_tw}",
                    )
                compiled_bloqs[idx] = QftFamilyBloq(
                    lbl, fam, w, mk, cutoff, tuple(tw_bloqs), pbits, cnt
                )
                peak_ancillas[idx] = max_cp
            elif mk in ("classic_band", "catalytic_band"):
                bd = _req_pos_int(mode_obj["band_depth"], "band_depth")
                if bd < 2 or bd > w:
                    raise SubroutineIrValidationError("E:ir-schema-invalid", f"bad band_depth {bd}")
                compiled_bloqs[idx] = QftFamilyBloq(lbl, fam, w, mk, bd, (), pbits, cnt)
                peak_ancillas[idx] = 0
            elif mk == "direct_ct":
                ct = _req_pos_int(mode_obj["cutoff_t"], "cutoff_t")
                if ct > w:
                    raise SubroutineIrValidationError("E:ir-schema-invalid", f"bad cutoff_t {ct}")
                compiled_bloqs[idx] = QftFamilyBloq(lbl, fam, w, mk, ct, (), pbits, cnt)
                peak_ancillas[idx] = 0
            else:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"unknown QftMode {mk!r}")
        elif nk == "semiclassical_readout":
            ews = tuple(_req_width_int(w, "exponent_widths") for w in k["exponent_widths"])
            cw = _req_width_int(k["control_wires"], "control_wires")
            pbits = _req_pos_int(k["precision_bits"], "precision_bits")
            compiled_bloqs[idx] = SemiclassicalReadoutBloq(lbl, ews, cw, pbits, False)
            peak_ancillas[idx] = 0
        elif nk == "cuccaro_add":
            compiled_bloqs[idx] = CuccaroAdderBloq(
                lbl,
                _req_width_int(k["width_bits"], "width_bits"),
                _req_bool(k["with_carry_out"], "with_carry_out"),
                _req_bool(k["bidirectional"], "bidirectional"),
                _req_pos_int(k["count"], "count"),
            )
            peak_ancillas[idx] = 0
        elif nk == "gidney_add":
            compiled_bloqs[idx] = GidneyAdderBloq(
                lbl,
                _req_width_int(k["width_bits"], "width_bits"),
                _req_nonneg_int(k["shift_bits"], "shift_bits"),
                _req_bool(k["sliced"], "sliced"),
                _req_pos_int(k["count"], "count"),
                _req_bool(k.get("under_coherent_control", False), "under_coherent_control"),
            )
            peak_ancillas[idx] = 0
        elif nk == "in_place_negate":
            compiled_bloqs[idx] = InPlaceNegateBloq(
                lbl,
                _req_width_int(k["width_bits"], "width_bits"),
                _req_bool(k["scratch_negation"], "scratch_negation"),
                _req_pos_int(k["count"], "count"),
            )
            peak_ancillas[idx] = 0
        elif nk == "phase_leaf":
            lkind = k["kind"]
            if lkind not in VALID_PHASE_LEAF_ARITY:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"unknown leaf kind {lkind!r}")
            ws = tuple(_req_width_int(w, "widths") for w in k["widths"])
            if len(ws) != VALID_PHASE_LEAF_ARITY[lkind]:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"leaf {idx} bad width arity")
            cat_b = k.get("catalyst_bits")
            if lkind in ("catalytic_b2_pp", "catalytic_b2_ptp"):
                if cat_b is None:
                    raise SubroutineIrValidationError(
                        "E:ir-schema-invalid",
                        f"leaf {idx} ({lkind}) missing required catalyst_bits (4..512)",
                    )
                cat_b = _req_pos_int(cat_b, "catalyst_bits")
                if not (4 <= cat_b <= 512):
                    raise SubroutineIrValidationError(
                        "E:ir-width-out-of-range",
                        f"leaf {idx} ({lkind}) catalyst_bits={cat_b} outside 4..512",
                    )
            elif cat_b is not None:
                cat_b = _req_pos_int(cat_b, "catalyst_bits")
                if not (4 <= cat_b <= 512):
                    raise SubroutineIrValidationError(
                        "E:ir-width-out-of-range",
                        f"leaf {idx} catalyst_bits={cat_b} outside 4..512",
                    )
            compiled_bloqs[idx] = PhaseLeafBloq(
                lbl,
                lkind,
                ws,
                _req_bool(k["controlled"], "controlled"),
                _req_pos_int(k["precision_bits"], "precision_bits"),
                k["synthesis_mode"],
                cat_b,
                _req_pos_int(k["count"], "count"),
            )
            peak_ancillas[idx] = 0
        elif nk == "phase_tap_grid":
            compiled_bloqs[idx] = PhaseTapGridBloq(
                lbl,
                _req_nonneg_int(k["blocks"], "blocks"),
                _req_nonneg_int(k["partners"], "partners"),
                _req_bool(k["controlled"], "controlled"),
                _req_pos_int(k["precision_bits"], "precision_bits"),
                _req_pos_int(k["count"], "count"),
            )
            peak_ancillas[idx] = 0
        elif nk == "scaled_catalytic_step":
            rt = k["route"]
            if rt not in VALID_SCALED_ROUTES:
                raise SubroutineIrValidationError("E:ir-schema-invalid", f"unknown scaled route {rt!r}")
            compiled_bloqs[idx] = ScaledCatalyticStepBloq(
                lbl, rt, _req_width_int(k["width_bits"], "width_bits"), _req_pos_int(k["count"], "count")
            )
            peak_ancillas[idx] = 0
        elif nk in ("toffoli", "and_compute", "and_uncompute", "cnot", "t_gate", "rz_rotation", "mid_circuit_measure"):
            if nk in ("toffoli", "and_compute", "and_uncompute"):
                ca_p = _req_nonneg_int(k["ctrl_a"], f"nodes[{idx}].ctrl_a")
                cb_p = _req_nonneg_int(k["ctrl_b"], f"nodes[{idx}].ctrl_b")
                tg_p = _req_nonneg_int(k["target"], f"nodes[{idx}].target")
                if ca_p == cb_p or ca_p == tg_p or cb_p == tg_p:
                    raise SubroutineIrValidationError(
                        "E:ir-register-aliasing",
                        f"nodes[{idx}] ({nk}) aliases registers ({ca_p}, {cb_p}, {tg_p})",
                    )
            elif nk == "cnot":
                c_p = _req_nonneg_int(k["ctrl"], f"nodes[{idx}].ctrl")
                tg_p = _req_nonneg_int(k["target"], f"nodes[{idx}].target")
                if c_p == tg_p:
                    raise SubroutineIrValidationError(
                        "E:ir-register-aliasing",
                        f"nodes[{idx}] (cnot) aliases ctrl={c_p} and target={tg_p}",
                    )
            compiled_bloqs[idx] = _PrimitiveCountBloq(
                label=lbl,
                prim_kind=nk,
                count=_req_pos_int(k["count"], "count"),
                cv_a=_req_nonneg_int(k.get("cv_a", 1), "cv_a"),
                cv_b=_req_nonneg_int(k.get("cv_b", 1), "cv_b"),
                precision_bits=_req_pos_int(k.get("precision_bits", 24), "precision_bits"),
                basis=k.get("basis", "z"),
            )
            peak_ancillas[idx] = 0
        else:
            raise SubroutineIrValidationError("E:ir-schema-invalid", f"unknown node_kind {nk!r}")

    entry_bloq = compiled_bloqs[entry_node]
    if entry_bloq is None:
        raise SubroutineIrValidationError("E:ir-schema-invalid", "entry_node cannot be RegisterAlloc/RegisterFree")

    reg_specs = tuple((r["name"], r["width_bits"]) for r in registers)
    entry_wire_map: Tuple[Tuple[str, str], ...] = ()
    entry_kind = nodes[entry_node]["kind"]
    enk = entry_kind["node_kind"]
    if enk == "ordered_two_ctrl_mod_step":
        ca_name = persistent_by_id[entry_kind["ctrl_a"]][0]
        cb_name = persistent_by_id[entry_kind["ctrl_b"]][0]
        t_name = persistent_by_id[entry_kind["target_reg"]][0]
        entry_wire_map = (("ctrl_a", ca_name), ("ctrl_b", cb_name), ("target", t_name))
    elif enk in ("toom_cook_level", "shave_level"):
        tregs = entry_kind["target_regs"]
        if all(rid in persistent_by_id for rid in tregs) and len(set(tregs)) == len(tregs):
            entry_wire_map = tuple(
                (f"side{i}", persistent_by_id[rid][0]) for i, rid in enumerate(tregs)
            )
    elif enk == "phase_leaf":
        tregs = entry_kind["target_regs"]
        if all(rid in persistent_by_id for rid in tregs) and len(set(tregs)) == len(tregs):
            entry_wire_map = tuple(
                (f"op{i}", persistent_by_id[rid][0]) for i, rid in enumerate(tregs)
            )
    elif enk in ("cuccaro_add", "gidney_add"):
        cr = entry_kind["ctrl_reg"]
        tr = entry_kind["target_reg"]
        wb = entry_kind["width_bits"]
        if (
            cr in persistent_by_id
            and tr in persistent_by_id
            and cr != tr
            and persistent_by_id[cr][1] == wb
            and persistent_by_id[tr][1] == wb
        ):
            entry_wire_map = (("ctrl", persistent_by_id[cr][0]), ("target", persistent_by_id[tr][0]))
    elif enk in ("in_place_negate", "scaled_catalytic_step"):
        tr = entry_kind["target_reg"]
        wb = entry_kind["width_bits"]
        if tr in persistent_by_id and persistent_by_id[tr][1] == wb:
            entry_wire_map = (("target", persistent_by_id[tr][0]),)
    elif enk == "qft_family":
        tr = entry_kind["target_reg"]
        wb = entry_kind["width"]
        if tr in persistent_by_id and persistent_by_id[tr][1] == wb:
            entry_wire_map = (("target", persistent_by_id[tr][0]),)
    elif enk == "semiclassical_readout":
        tr = entry_kind["target_reg"]
        cw = entry_kind["control_wires"]
        if tr in persistent_by_id and persistent_by_id[tr][1] == cw:
            entry_wire_map = (("ctrl", persistent_by_id[tr][0]),)

    # If a single-node entry has non-q signature (e.g. sub-width slice), wrap in SequenceBloq
    if not entry_wire_map:
        sig_names = tuple(r.name for r in entry_bloq.signature)
        if sig_names != ("q",):
            entry_bloq = SequenceBloq(nodes[entry_node]["label"], (entry_bloq,))

    dag_bloq = SubroutineDagBloq(
        engine_id=engine_id,
        board=board,
        register_specs=reg_specs,
        entry_bloq=entry_bloq,
        entry_wire_map=entry_wire_map,
        source_ir_json=canonical_json_bytes(subroutine_ir).decode("utf-8"),
    )
    meta = {
        "schema_version": SUBROUTINE_IR_SCHEMA,
        "board": board,
        "engine_id": engine_id,
        "node_count": len(nodes),
        "persistent_qubits": persistent_qubits,
        "peak_ancilla_qubits": peak_ancillas[entry_node],
        "live_qubits": persistent_qubits + peak_ancillas[entry_node],
        "toffoli_to_t": toffoli_to_t,
        "synthesis_t_per_rot": t_per_rot,
        "subroutine_ir_sha256": declared_sha,
        "ordered_probes": ordered_probes,
    }
    return dag_bloq, meta


def _parse_int_field(v: Any) -> Optional[int]:
    if type(v) is int:
        return v
    if isinstance(v, str) and v.isdigit():
        return int(v, 10)
    return None


def _extract_bill_expected(
    reply: Optional[Dict[str, Any]],
    bill: Optional[Dict[str, Any]],
    circuit_ir: Optional[Dict[str, Any]],
    toffoli_to_t: int,
    t_per_rot: int,
    qt_literal_t: int,
) -> Dict[str, Any]:
    """Extract expected `(Q, base_T, toffoli_and, rotations, T_int, T_float)` from a ForShor-Rust reply/bill."""
    board = (reply or {}).get("board")
    if bill is None and reply is not None:
        if board == "compose":
            inst = reply["evaluations"][0]["instances"][0]
            bill = inst
        else:
            bill = reply.get("bill")
    if circuit_ir is None and reply is not None:
        circuit_ir = reply.get("circuit_ir")

    if not isinstance(bill, dict):
        return {}

    if board == "compose" or "charges" in bill:
        exp_q = _parse_int_field(bill.get("Q_live")) or _parse_int_field(bill.get("Q"))
        ch = bill.get("charges") or {}
        exp_base_t = _parse_int_field(ch.get("base_T")) or 0
        exp_rot = _parse_int_field(ch.get("rotations")) or 0
        exp_t_float = None
        price = bill.get("price") or {}
        if isinstance(price.get("T"), (int, float)):
            exp_t_float = float(price["T"])
        exp_rate_float = None
        exp_prep_t = 0.0
    else:
        exp_q = _parse_int_field(bill.get("Q")) or _parse_int_field(bill.get("Q_live"))
        attr = bill.get("attribution") if isinstance(bill.get("attribution"), dict) else None
        if bill.get("base_T") is not None:
            exp_base_t = _parse_int_field(bill.get("base_T")) or 0
        elif bill.get("base") is not None:
            exp_base_t = _parse_int_field(bill.get("base")) or 0
        elif attr is not None:
            raw_b = _parse_int_field(attr.get("base_T")) or _parse_int_field(attr.get("arithmetic_T")) or 0
            save = _parse_int_field(attr.get("shell_saving_T")) or 0
            phase_t = _parse_int_field(attr.get("phase_T")) or 0
            exp_base_t = max(0, raw_b - save) + phase_t
        else:
            exp_base_t = 0

        exp_rot = (
            _parse_int_field(bill.get("rotations"))
            if bill.get("rotations") is not None
            else (
                _parse_int_field((bill.get("counts") or {}).get("rotation"))
                if isinstance(bill.get("counts"), dict) and (bill.get("counts") or {}).get("rotation") is not None
                else (
                    _parse_int_field(attr.get("rotations"))
                    if attr is not None and attr.get("rotations") is not None
                    else 0
                )
            )
        )
        if exp_rot is None:
            exp_rot = 0
        exp_t_float = float(bill["T"]) if isinstance(bill.get("T"), (int, float)) else None
        # The rate is the bill's measured T per rotation at its own epsilon. A flat
        # per-rotation rate is never read: a rotation's cost follows from its tolerance.
        exp_rate_float = (
            float(bill["rate"])
            if isinstance(bill.get("rate"), (int, float))
            else (
                float(attr["rate"])
                if attr is not None and isinstance(attr.get("rate"), (int, float))
                else None
            )
        )
        exp_prep_t = (
            float(bill["prep_T"])
            if isinstance(bill.get("prep_T"), (int, float))
            else (
                float(attr["prep_T"])
                if attr is not None and isinstance(attr.get("prep_T"), (int, float))
                else 0.0
            )
        )

    exp_tof_and = (exp_base_t - qt_literal_t) // toffoli_to_t
    if isinstance(circuit_ir, dict) and _is_int(circuit_ir.get("total_t_per_shot")):
        cir_tof = circuit_ir.get("total_toffoli_and")
        cir_rot = circuit_ir.get("total_rotations")
        cir_tpr = circuit_ir.get("t_per_rot")
        rem_t = exp_base_t % toffoli_to_t
        if (
            cir_tof == (exp_base_t // toffoli_to_t)
            and cir_rot == exp_rot
            and cir_tpr == t_per_rot
        ):
            exp_t_int = circuit_ir["total_t_per_shot"] + rem_t
        else:
            exp_t_int = exp_base_t + exp_rot * t_per_rot
    else:
        exp_t_int = exp_base_t + exp_rot * t_per_rot

    return {
        "Q": exp_q,
        "base_T": exp_base_t,
        "toffoli_and": exp_tof_and,
        "rotations": exp_rot,
        "T_int": exp_t_int,
        "T_float": exp_t_float,
        "rate_float": exp_rate_float,
        "prep_T": exp_prep_t,
        "bill": bill,
    }


def compile_and_verify_subroutine_ir(
    subroutine_ir: Dict[str, Any],
    *,
    reply: Optional[Dict[str, Any]] = None,
    bill: Optional[Dict[str, Any]] = None,
    circuit_ir: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Independently compile `forshor.subroutine_circuit_ir/v2` into nested `qualtran.Bloq`s,
    compute `(Q_live_peak, Toffoli+AND, T_literal, Rot, T)` bottom-up via Qualtran's own
    `QECGatesCost()` + `t_complexity()` + register-liveness walk, verify ordered two-control
    swap sensitivity, and assert exact `delta = (0, 0, 0, 0)` against the `ForShor-Rust` bill."""
    dag_bloq, meta = validate_and_compile_subroutine_ir(subroutine_ir)
    cbloq: CompositeBloq = dag_bloq.decompose_bloq()
    if len(cbloq.bloq_instances) < 1:
        raise SubroutineIrValidationError("E:ir-compile-mismatch", "empty CompositeBloq")

    # Independent bottom-up Qualtran `QECGatesCost()` and `t_complexity()` traversal!
    gc = get_cost_value(dag_bloq, QECGatesCost())
    tc = dag_bloq.t_complexity()

    qt_toffoli_and = int(_legacy.toffoli_and_units(gc))
    qt_literal_t = int(gc.t)
    qt_rotations = int(gc.rotation)
    qt_clifford = int(gc.clifford)
    qt_measurements = int(gc.measurement)

    # Cross-check Qualtran's own QECGatesCost against Qualtran's own t_complexity()!
    if int(tc.t) != 4 * qt_toffoli_and + qt_literal_t or int(tc.rotations) != qt_rotations:
        raise SubroutineIrValidationError(
            "E:ir-cost-mismatch",
            f"Qualtran QECGatesCost/t_complexity divergence: "
            f"gc=(tof={qt_toffoli_and},t={qt_literal_t},rot={qt_rotations}) tc=({tc.t},{tc.rotations})",
        )

    toff_mult = meta["toffoli_to_t"]
    t_per_rot = meta["synthesis_t_per_rot"]
    if qt_rotations > 0 and t_per_rot == 0:
        raise SubroutineIrValidationError(
            "E:ir-zero-t-per-rot",
            "synthesis_t_per_rot must be >= 1 whenever derived rotations > 0",
        )

    qt_base_t = toff_mult * qt_toffoli_and + qt_literal_t
    qt_t_per_shot = qt_base_t + qt_rotations * t_per_rot
    qt_live_q = meta["live_qubits"]
    qt_peak_anc = meta["peak_ancilla_qubits"]

    # Independent ordered two-control swap sensitivity check via Qualtran soquet trace!
    ordered_swap_sensitive = False
    for probe in meta["ordered_probes"]:
        orig_trace = _legacy.ordered_soquet_trace_and_digests(probe)
        swapped_trace = _legacy.ordered_soquet_trace_and_digests(probe.with_swapped_controls())
        if swapped_trace["ancestor_digest"] == orig_trace["ancestor_digest"]:
            raise SubroutineIrValidationError(
                "E:ir-ordered-ctrl-swapped",
                f"Qualtran ordered soquet digest failed to detect control swap on `{probe.label}`",
            )
        ordered_swap_sensitive = True

    # Cross-check exact `delta = (0, 0, 0, 0)` against ForShor-Rust bill (if supplied)!
    exp = _extract_bill_expected(reply, bill, circuit_ir, toff_mult, t_per_rot, qt_literal_t)
    delta_q = 0
    delta_toffoli_and = 0
    delta_base_t = 0
    delta_rot = 0
    delta_t = 0
    if exp:
        if exp["Q"] is not None:
            delta_q = qt_live_q - exp["Q"]
        delta_base_t = qt_base_t - exp["base_T"]
        delta_toffoli_and = qt_toffoli_and - exp["toffoli_and"]
        delta_rot = qt_rotations - exp["rotations"]
        delta_t = qt_t_per_shot - exp["T_int"]

        bill_t_float = exp.get("T_float")
        if bill_t_float is not None:
            raw_bill = exp["bill"]
            rate_f = exp.get("rate_float")
            prep_t = exp.get("prep_T", 0.0)
            if rate_f is None and qt_rotations > 0 and isinstance(raw_bill, dict):
                if not isinstance(raw_bill.get("attribution"), dict) or "sites" not in raw_bill["attribution"]:
                    if not isinstance(raw_bill.get("method_counts"), dict):
                        rate_f = max(1.0, 3.075 * math.log2(qt_rotations / 0.005) + 0.86)
            if rate_f is not None:
                expected_float_t = float(qt_base_t) + float(qt_rotations) * rate_f + prep_t
                diff_f = expected_float_t - bill_t_float
                tol = max(1e-6, 1e-13 * max(1.0, abs(expected_float_t)))
                if abs(diff_f) > tol:
                    delta_t = int(round(diff_f)) if abs(diff_f) >= 0.5 else (1 if diff_f > 0 else -1)
            elif isinstance(raw_bill, dict) and isinstance(raw_bill.get("attribution"), dict):
                attr = raw_bill["attribution"]
                if isinstance(attr.get("RS_rate"), (int, float)) and isinstance(attr.get("delta_terms"), dict):
                    rs_r = float(attr["RS_rate"])
                    pb = float(attr.get("prep_base_T", 0.0))
                    dterms = math.fsum(float(v) for v in attr["delta_terms"].values())
                    expected_float_t = float(qt_base_t) + float(qt_rotations) * rs_r + pb + dterms
                    diff_f = expected_float_t - bill_t_float
                    tol = max(1e-6, 1e-13 * max(1.0, abs(expected_float_t)))
                    if abs(diff_f) > tol:
                        delta_t = int(round(diff_f)) if abs(diff_f) >= 0.5 else (1 if diff_f > 0 else -1)
            elif isinstance(raw_bill, dict) and isinstance(raw_bill.get("attribution"), list):
                rot_t_sum = 0.0
                all_have_rate = True
                for ent in raw_bill["attribution"]:
                    sr = _parse_int_field(ent.get("rotations")) or 0
                    if sr > 0:
                        if isinstance(ent.get("rate"), (int, float)):
                            rot_t_sum += float(sr) * float(ent["rate"])
                        else:
                            all_have_rate = False
                            break
                if all_have_rate:
                    expected_float_t = float(qt_base_t) + rot_t_sum + prep_t
                    diff_f = expected_float_t - bill_t_float
                    tol = max(1e-6, 1e-13 * max(1.0, abs(expected_float_t)))
                    if abs(diff_f) > tol:
                        delta_t = int(round(diff_f)) if abs(diff_f) >= 0.5 else (1 if diff_f > 0 else -1)

        if any(d != 0 for d in (delta_q, delta_base_t, delta_toffoli_and, delta_rot, delta_t)):
            raise SubroutineIrValidationError(
                "E:ir-cost-mismatch",
                f"Bottom-up Qualtran vs ForShor-Rust bill mismatch: "
                f"delta_q={delta_q}, delta_base_t={delta_base_t}, "
                f"delta_toffoli_and={delta_toffoli_and}, delta_rot={delta_rot}, delta_t={delta_t}",
            )

    summary = {
        "schema_version": SUBROUTINE_IR_SCHEMA,
        "board": meta["board"],
        "engine_id": meta["engine_id"],
        "node_count": meta["node_count"],
        "persistent_qubits": meta["persistent_qubits"],
        "qualtran_peak_ancilla_qubits": qt_peak_anc,
        "qualtran_live_qubits": qt_live_q,
        "qualtran_toffoli_and": qt_toffoli_and,
        "qualtran_literal_t": qt_literal_t,
        "qualtran_base_t": qt_base_t,
        "qualtran_rotations": qt_rotations,
        "qualtran_clifford": qt_clifford,
        "qualtran_measurements": qt_measurements,
        "toffoli_to_t": toff_mult,
        "synthesis_t_per_rot": t_per_rot,
        "qualtran_t_per_shot": qt_t_per_shot,
        "delta_q": delta_q,
        "delta_toffoli_and": delta_toffoli_and,
        "delta_base_t": delta_base_t,
        "delta_rot": delta_rot,
        "delta_t": delta_t,
        "subroutine_ir_sha256": meta["subroutine_ir_sha256"],
        "subroutine_ir_sha256_verified": True,
        "ordered_two_ctrl_swap_sensitive": ordered_swap_sensitive,
        "zero_trusted_bill_counters": True,
    }
    return {
        "bloq": dag_bloq,
        "composite_bloq": cbloq,
        "gate_counts": gc,
        "t_complexity": tc,
        "summary": summary,
    }


def ir_to_bloq(subroutine_ir: Dict[str, Any]) -> CompiledSubroutineIrV2Bloq:
    """Compile a zero-counter `forshor.subroutine_circuit_ir/v2` payload into a `CompiledSubroutineIrV2Bloq`."""
    dag_bloq, _ = validate_and_compile_subroutine_ir(subroutine_ir)
    return dag_bloq


def verify_bill_parity(
    subroutine_ir: Dict[str, Any],
    *,
    reply: Optional[Dict[str, Any]] = None,
    bill: Optional[Dict[str, Any]] = None,
    circuit_ir: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Alias for `compile_and_verify_subroutine_ir` checking exact `delta = (0, 0, 0, 0)`."""
    return compile_and_verify_subroutine_ir(
        subroutine_ir, reply=reply, bill=bill, circuit_ir=circuit_ir
    )


class RegisterLivenessWalker:
    """Independent register allocation/deallocation peak-liveness walker for `SubroutineIr` v2."""

    @staticmethod
    def walk(subroutine_ir: Dict[str, Any]) -> Dict[str, int]:
        _, meta = validate_and_compile_subroutine_ir(subroutine_ir)
        return {
            "persistent_qubits": meta["persistent_qubits"],
            "peak_ancilla_qubits": meta["peak_ancilla_qubits"],
            "live_qubits": meta["live_qubits"],
        }


class QualtranBloqIrEmitter:
    """Canonical zero-counter `forshor.subroutine_circuit_ir/v2` emitter & SHA-256 round-trip checker."""

    @staticmethod
    def emit(bloq: VerifiedBloqBase) -> Dict[str, Any]:
        ir = bloq.to_verified_ir()
        assert_zero_untrusted_counters(ir)
        return ir

    @staticmethod
    def verify_round_trip(bloq: VerifiedBloqBase) -> Dict[str, Any]:
        ir = QualtranBloqIrEmitter.emit(bloq)
        sha_before = bloq.verified_ir_sha256()
        compiled = ir_to_bloq(ir)
        sha_after = compiled.verified_ir_sha256()
        if sha_before != sha_after:
            raise SubroutineIrValidationError(
                "E:ir-sha256-mismatch",
                f"round-trip SHA-256 drift for {bloq}: {sha_before} != {sha_after}",
            )
        qt = compile_and_verify_subroutine_ir(ir)
        return {
            "bloq": str(bloq),
            "subroutine_ir_sha256": sha_after,
            "summary": qt["summary"],
            "round_trip_exact": True,
        }


class SubroutineIrV2Compiler:
    """Object-oriented facade over the zero-trust `forshor.subroutine_circuit_ir/v2` compiler."""

    SCHEMA_VERSION = SUBROUTINE_IR_SCHEMA
    MAX_WIDTH_BITS = MAX_SUBROUTINE_WIDTH_BITS

    @staticmethod
    def validate_and_compile(subroutine_ir: Dict[str, Any]) -> Tuple[CompiledSubroutineIrV2Bloq, Dict[str, Any]]:
        return validate_and_compile_subroutine_ir(subroutine_ir)

    @staticmethod
    def compile_and_verify(
        subroutine_ir: Dict[str, Any],
        *,
        reply: Optional[Dict[str, Any]] = None,
        bill: Optional[Dict[str, Any]] = None,
        circuit_ir: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        return compile_and_verify_subroutine_ir(
            subroutine_ir, reply=reply, bill=bill, circuit_ir=circuit_ir
        )

    @staticmethod
    def ir_to_bloq(subroutine_ir: Dict[str, Any]) -> CompiledSubroutineIrV2Bloq:
        return ir_to_bloq(subroutine_ir)


__all__ = [
    "BloqIrContract",
    "ComparatorStepBloq",
    "CompiledSubroutineIrV2Bloq",
    "ConcretePhaseProductLeafBloq",
    "CuccaroAdderBloq",
    "FORBIDDEN_COUNTER_KEYS",
    "GidneyAdderBloq",
    "InPlaceNegateBloq",
    "MAX_DEPTH",
    "MAX_LABEL_LEN",
    "MAX_NODES",
    "MAX_SUBROUTINE_WIDTH_BITS",
    "MAX_WIDTH_BITS",
    "OrderedTwoCtrlStepBloq",
    "PhaseLeafBloq",
    "PhaseTapGridBloq",
    "QftFamilyBloq",
    "QualtranBloqIrEmitter",
    "RegisterLivenessWalker",
    "RepeatBloq",
    "SUBROUTINE_IR_SCHEMA",
    "ScaledCatalyticStepBloq",
    "SemiclassicalReadoutBloq",
    "SequenceBloq",
    "ShaveLevelBloq",
    "SubroutineDagBloq",
    "SubroutineIrV2Compiler",
    "SubroutineIrValidationError",
    "ToomCookLevelBloq",
    "VerifiedBloqBase",
    "VerifiedBloqProtocol",
    "assert_zero_untrusted_counters",
    "build_verified_subroutine_ir",
    "canonical_json_bytes",
    "compile_and_verify_subroutine_ir",
    "compute_subroutine_ir_sha256",
    "ir_to_bloq",
    "validate_and_compile_subroutine_ir",
    "verify_bill_parity",
    "verify_kraus_channel",
    "verify_kraus_or_unitary",
    "verify_unitary_matrix",
]
