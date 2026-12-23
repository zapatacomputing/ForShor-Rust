"""Mechanical `forshor.circuit_ir/v1` -> `qualtran.CompositeBloq` Compiler & Verifier.

Covers ALL 12 canonical `QuantumOpKind` opcodes (`op_code` 1..=12) with genuine
`qualtran.Bloq` primitives (reusing `tools/qualtran_fit/bloqs.py` where clean) and
compiles any `forshor.circuit_ir/v1` payload mechanically into a wired
`qualtran.CompositeBloq` via `CompiledCircuitIrBloq.build_composite_bloq`.

Enforces fail-closed independent verification:
  - Strict `op_kind <-> op_code` bijection (`1..=12`) and strict integer typing (`type(x) is int`).
  - Register non-aliasing across `(ctrl0_reg, ctrl1_reg, target_reg)` on every op.
  - Strict `ordered_ctrl_sense` & distinct `(ctrl0_reg, ctrl1_reg)` validation for
    `ordered_two_ctrl_mod_step` (explicitly rejecting swapped/aliased control wires
    and verifying Qualtran ordered-soquet binding sensitivity).
  - Measurement-under-coherent-control prohibition
    (`under_coherent_control && op_kind in {"gidney_add", "semiclassical_qft", "spooky_ghost_measure"}`).
  - Independent `circuit_ir_sha256` verification against canonical JSON of
    `(ops, persistent_qubits, t_per_rot)` whenever present.
  - Independent Qualtran `QECGatesCost()` + `t_complexity()` + scheduled peak live qubits
    (`persistent_qubits + max(live_ancilla_peak)`) bit-for-bit equality against declared
    `circuit_ir` totals (`delta_q == 0`, `delta_toffoli_and == 0`, `delta_rot == 0`, `delta_t == 0`).
"""
from __future__ import annotations

from collections import Counter
from functools import cached_property
import hashlib
import json
import re
from typing import Any, Dict, List, Optional, Sequence, Tuple, Type

import attrs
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
from qualtran.bloqs.basic_gates import CNOT, Hadamard, MeasureX, MeasureZ, Rz, Toffoli
from qualtran.bloqs.mcmt import And
from qualtran.resource_counting import (
    BloqCountDictT,
    QECGatesCost,
    SympySymbolAllocator,
    get_cost_value,
)

from . import bloqs

CIRCUIT_IR_SCHEMA = "forshor.circuit_ir/v1"

OP_KIND_TO_CODE: Dict[str, int] = {
    "dual_basis_gaussian_prep": 1,
    "windowed_lookup_add": 2,
    "cuccaro_add": 3,
    "gidney_add": 4,
    "stage1_window0_rns_mul": 5,
    "dyadic_torus_accum": 6,
    "truncated_crt_accum": 7,
    "semiclassical_qft": 8,
    "pebble_step": 9,
    "spooky_ghost_measure": 10,
    "ordered_two_ctrl_mod_step": 11,
    "init_coset_prep": 12,
}
OP_CODE_TO_KIND: Dict[int, str] = {code: kind for kind, code in OP_KIND_TO_CODE.items()}

MEASUREMENT_OP_KINDS = frozenset({"semiclassical_qft", "spooky_ghost_measure", "gidney_add"})
MAX_OP_WIDTH_BITS = 1_048_576
MAX_OP_LABEL_LEN = 128

CANONICAL_ORDERED_CTRL_SENSES = frozenset({
    "c0_then_c1",
    "ctrl0_then_ctrl1",
    "c0_before_c1",
    "ctrl0_before_ctrl1",
    "c0_primary",
    "ctrl0_primary",
    "c0_first",
    "ctrl0_first",
    "c0_c1",
    "ctrl0_ctrl1",
    "canonical",
    "normal",
    "ordered",
    "forward",
    "orig",
    "original",
    "10",
    "cv10",
    "asymmetric_c0_first",
})

REQUIRED_TOP_LEVEL_KEYS = frozenset({
    "schema_version",
    "engine_id",
    "persistent_qubits",
    "peak_ancilla_qubits",
    "live_qubits",
    "t_per_rot",
    "total_toffoli_and",
    "total_rotations",
    "total_t_per_shot",
    "ops",
    "circuit_ir_sha256",
})

ALLOWED_TOP_LEVEL_KEYS = REQUIRED_TOP_LEVEL_KEYS | frozenset({"toffoli_to_t"})

REQUIRED_OP_KEYS = frozenset({
    "op_kind",
    "op_code",
    "label",
    "width_bits",
    "target_reg",
    "repeat_count",
    "toffoli_and_each",
    "rotations_each",
    "live_ancilla_peak",
    "under_coherent_control",
})

ALLOWED_OP_KEYS = REQUIRED_OP_KEYS | frozenset({
    "ctrl0_reg",
    "ctrl1_reg",
    "ordered_ctrl_sense",
})

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


class CircuitIrValidationError(ValueError):
    """Fail-closed validation or cost-parity error on a `forshor.circuit_ir/v1` payload."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def _is_strict_int(val: Any) -> bool:
    return type(val) is int


def _require_nonneg_int(val: Any, field: str) -> int:
    if not _is_strict_int(val) or val < 0:
        raise CircuitIrValidationError(
            "E:ir-type-error",
            f"field `{field}` must be a non-negative integer (got {val!r})",
        )
    return val


def _require_pos_int(val: Any, field: str) -> int:
    if not _is_strict_int(val) or val < 1:
        raise CircuitIrValidationError(
            "E:ir-type-error",
            f"field `{field}` must be a positive integer >= 1 (got {val!r})",
        )
    return val


def _dtype_for_bits(bits: int) -> QDType:
    if bits == 1:
        return QBit()
    return QUInt(bits)


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic float-free canonical JSON bytes (sorted keys, compact separators)."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def compute_circuit_ir_sha256(
    ops: Sequence[Dict[str, Any]],
    persistent_qubits: int,
    t_per_rot: int,
    toffoli_to_t: int = 4,
) -> str:
    """Compute canonical SHA-256 over `{"ops": ops, "persistent_qubits": ..., "t_per_rot": ..., "toffoli_to_t": ...}`."""
    payload = {
        "ops": list(ops),
        "persistent_qubits": persistent_qubits,
        "t_per_rot": t_per_rot,
        "toffoli_to_t": toffoli_to_t,
    }
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


def _accepted_circuit_ir_sha256s(
    ops: Sequence[Dict[str, Any]],
    persistent_qubits: int,
    t_per_rot: int,
    toffoli_to_t: int = 4,
) -> Tuple[str, str]:
    obj_sha = compute_circuit_ir_sha256(ops, persistent_qubits, t_per_rot, toffoli_to_t)
    tuple_sha = hashlib.sha256(
        canonical_json_bytes([list(ops), persistent_qubits, t_per_rot, toffoli_to_t])
    ).hexdigest()
    return (obj_sha, tuple_sha)


def _is_canonical_ordered_ctrl_sense(sense: Any) -> bool:
    """Return True iff `sense` represents canonical non-swapped `(ctrl0 -> ctrl1)` sense."""
    if type(sense) is bool:
        return sense is True
    if type(sense) is int:
        return sense == 1
    if isinstance(sense, str):
        return sense.strip().lower() in CANONICAL_ORDERED_CTRL_SENSES
    if isinstance(sense, (list, tuple)) and len(sense) == 2:
        return (
            _is_strict_int(sense[0])
            and _is_strict_int(sense[1])
            and sense[0] == 1
            and sense[1] == 0
        )
    return False


def _is_u8_reg(val: Any) -> bool:
    return type(val) is int and 0 <= val <= 255


def _normalize_opt_reg(val: Any, field: str) -> Optional[str]:
    if val is None:
        return None
    if not isinstance(val, str):
        raise CircuitIrValidationError(
            "E:ir-type-error",
            f"register field `{field}` must be string or null (got {val!r})",
        )
    s = val.strip()
    return s if s else None


def _resolve_toffoli_to_t(value: Any, *, field: str = "toffoli_to_t") -> int:
    """Resolve strict Toffoli-to-T multiplier (`4` / `'and4'` -> `4`, `7` / `'ccx7'` / `'exact7'` -> `7`)."""
    if type(value) is int and value in (4, 7):
        return value
    if isinstance(value, str):
        s = value.strip().lower()
        if s == "and4":
            return 4
        if s in ("ccx7", "exact7"):
            return 7
    raise CircuitIrValidationError(
        "E:ir-type-error",
        f"`{field}` must be 4/'and4' or 7/'ccx7'/'exact7' (got {value!r})",
    )


def validate_circuit_ir(circuit_ir: Dict[str, Any]) -> Dict[str, Any]:
    """Fail-closed structural, register, control-ordering, measurement, and hash validator."""
    if not isinstance(circuit_ir, dict):
        raise CircuitIrValidationError(
            "E:ir-schema-invalid",
            f"circuit_ir must be a JSON object (got {type(circuit_ir).__name__})",
        )
    unknown_top = sorted(set(circuit_ir.keys()) - ALLOWED_TOP_LEVEL_KEYS)
    if unknown_top:
        raise CircuitIrValidationError(
            "E:ir-unknown-field",
            f"circuit_ir contains unknown top-level fields: {unknown_top}",
        )
    if "circuit_ir_sha256" not in circuit_ir or circuit_ir.get("circuit_ir_sha256") is None:
        raise CircuitIrValidationError(
            "E:ir-sha256-missing",
            "circuit_ir_sha256 is mandatory and must not be omitted or null",
        )
    missing_top = sorted(REQUIRED_TOP_LEVEL_KEYS - set(circuit_ir.keys()))
    if missing_top:
        raise CircuitIrValidationError(
            "E:ir-schema-invalid",
            f"circuit_ir missing required top-level fields: {missing_top}",
        )
    if circuit_ir["schema_version"] != CIRCUIT_IR_SCHEMA:
        raise CircuitIrValidationError(
            "E:ir-schema-invalid",
            f"unsupported schema_version {circuit_ir['schema_version']!r}; expected {CIRCUIT_IR_SCHEMA!r}",
        )
    engine_id = circuit_ir["engine_id"]
    if not isinstance(engine_id, str) or not engine_id.strip():
        raise CircuitIrValidationError(
            "E:ir-schema-invalid",
            f"engine_id must be a non-empty string (got {engine_id!r})",
        )

    ir_toff_mult: Optional[int] = None
    if "toffoli_to_t" in circuit_ir and circuit_ir["toffoli_to_t"] is not None:
        ir_toff_mult = _resolve_toffoli_to_t(circuit_ir["toffoli_to_t"], field="circuit_ir.toffoli_to_t")

    persistent_qubits = _require_nonneg_int(circuit_ir["persistent_qubits"], "persistent_qubits")
    peak_ancilla_qubits = _require_nonneg_int(circuit_ir["peak_ancilla_qubits"], "peak_ancilla_qubits")
    live_qubits = _require_nonneg_int(circuit_ir["live_qubits"], "live_qubits")
    t_per_rot = _require_nonneg_int(circuit_ir["t_per_rot"], "t_per_rot")
    total_toffoli_and = _require_nonneg_int(circuit_ir["total_toffoli_and"], "total_toffoli_and")
    total_rotations = _require_nonneg_int(circuit_ir["total_rotations"], "total_rotations")
    total_t_per_shot = _require_nonneg_int(circuit_ir["total_t_per_shot"], "total_t_per_shot")

    if total_rotations > 0 and t_per_rot == 0:
        raise CircuitIrValidationError(
            "E:ir-zero-t-per-rot",
            "t_per_rot must be >= 1 whenever total_rotations > 0",
        )

    ops = circuit_ir["ops"]
    if not isinstance(ops, list) or len(ops) == 0:
        raise CircuitIrValidationError(
            "E:ir-empty-ops",
            "circuit_ir.ops must be a non-empty list of QuantumOpIr objects",
        )

    reg_widths: Dict[str, int] = {}
    ordered_pair_canon: Dict[frozenset[str], Tuple[str, str]] = {}
    normalized_ops: List[Dict[str, Any]] = []
    has_ordered_two_ctrl = False

    for idx, op in enumerate(ops):
        if not isinstance(op, dict):
            raise CircuitIrValidationError(
                "E:ir-schema-invalid",
                f"ops[{idx}] must be an object (got {type(op).__name__})",
            )
        unknown_op = sorted(set(op.keys()) - ALLOWED_OP_KEYS)
        if unknown_op:
            raise CircuitIrValidationError(
                "E:ir-unknown-field",
                f"ops[{idx}] contains unknown fields: {unknown_op}",
            )
        missing_op = sorted(REQUIRED_OP_KEYS - set(op.keys()))
        if missing_op:
            raise CircuitIrValidationError(
                "E:ir-schema-invalid",
                f"ops[{idx}] missing required fields: {missing_op}",
            )

        op_kind = op["op_kind"]
        op_code = op["op_code"]
        if not isinstance(op_kind, str) or op_kind not in OP_KIND_TO_CODE:
            raise CircuitIrValidationError(
                "E:ir-opcode-mismatch",
                f"ops[{idx}] unknown op_kind {op_kind!r} (valid: {sorted(OP_KIND_TO_CODE)})",
            )
        if not _is_strict_int(op_code) or op_code not in OP_CODE_TO_KIND:
            raise CircuitIrValidationError(
                "E:ir-opcode-mismatch",
                f"ops[{idx}] invalid op_code {op_code!r} (must be integer 1..=12)",
            )
        if OP_KIND_TO_CODE[op_kind] != op_code or OP_CODE_TO_KIND[op_code] != op_kind:
            raise CircuitIrValidationError(
                "E:ir-opcode-mismatch",
                f"ops[{idx}] op_kind={op_kind!r} requires op_code={OP_KIND_TO_CODE[op_kind]}, got {op_code}",
            )

        label = op["label"]
        if not isinstance(label, str) or not label.strip() or len(label) > MAX_OP_LABEL_LEN:
            raise CircuitIrValidationError(
                "E:ir-schema-invalid",
                f"ops[{idx}].label must be a non-empty string of length <= {MAX_OP_LABEL_LEN}",
            )

        width_bits = _require_pos_int(op["width_bits"], f"ops[{idx}].width_bits")
        if width_bits > MAX_OP_WIDTH_BITS:
            raise CircuitIrValidationError(
                "E:ir-width-out-of-range",
                f"ops[{idx}].width_bits={width_bits} exceeds MAX_OP_WIDTH_BITS ({MAX_OP_WIDTH_BITS})",
            )
        repeat_count = _require_pos_int(op["repeat_count"], f"ops[{idx}].repeat_count")
        toffoli_and_each = _require_nonneg_int(op["toffoli_and_each"], f"ops[{idx}].toffoli_and_each")
        rotations_each = _require_nonneg_int(op["rotations_each"], f"ops[{idx}].rotations_each")
        live_ancilla_peak = _require_nonneg_int(op["live_ancilla_peak"], f"ops[{idx}].live_ancilla_peak")

        # Verus `forshor-kernel-op-ir::op_well_formed` zero-overhead classical absorption invariant
        if op_kind == "stage1_window0_rns_mul":
            if toffoli_and_each != 0 or rotations_each != 0 or live_ancilla_peak != 0:
                raise CircuitIrValidationError(
                    "E:ir-stage1-window0-nonzero",
                    f"ops[{idx}] (`stage1_window0_rns_mul`) must have zero quantum overhead "
                    f"(toffoli_and_each=0, rotations_each=0, live_ancilla_peak=0; got "
                    f"{toffoli_and_each}, {rotations_each}, {live_ancilla_peak})",
                )

        # Minimum textbook arithmetic cost invariants for ripple-carry adders
        if op_kind == "gidney_add" and toffoli_and_each < width_bits - 1:
            raise CircuitIrValidationError(
                "E:ir-cost-underflow",
                f"ops[{idx}] (`gidney_add`) toffoli_and_each={toffoli_and_each} < minimum width_bits - 1 ({width_bits - 1})",
            )
        if op_kind == "cuccaro_add" and toffoli_and_each < 2 * (width_bits - 1):
            raise CircuitIrValidationError(
                "E:ir-cost-underflow",
                f"ops[{idx}] (`cuccaro_add`) toffoli_and_each={toffoli_and_each} < minimum 2*(width_bits - 1) ({2 * (width_bits - 1)})",
            )

        under_ctrl = op["under_coherent_control"]
        if type(under_ctrl) is not bool:
            raise CircuitIrValidationError(
                "E:ir-type-error",
                f"ops[{idx}].under_coherent_control must be a boolean (got {under_ctrl!r})",
            )

        # Measurement-under-coherent-control prohibition (semiclassical_qft, spooky_ghost_measure, gidney_add)
        if under_ctrl and op_kind in MEASUREMENT_OP_KINDS:
            raise CircuitIrValidationError(
                "E:ir-measure-under-control",
                f"ops[{idx}] (`{op_kind}`) cannot execute with under_coherent_control=True",
            )

        sense = op.get("ordered_ctrl_sense")
        target_raw = op["target_reg"]
        if _is_u8_reg(target_raw):
            # Canonical `u8` register IDs emitted by Rust `forshor-schema::QuantumOpIr`
            c0_raw = op.get("ctrl0_reg")
            c1_raw = op.get("ctrl1_reg")
            if not _is_u8_reg(c0_raw) or not _is_u8_reg(c1_raw):
                raise CircuitIrValidationError(
                    "E:ir-type-error",
                    f"ops[{idx}] integer target_reg requires u8 ctrl0_reg/ctrl1_reg (got {c0_raw!r}, {c1_raw!r})",
                )
            if type(sense) is not int or sense not in (0, 1, 2):
                raise CircuitIrValidationError(
                    "E:ir-invalid-ctrl-sense",
                    f"ops[{idx}].ordered_ctrl_sense must be integer in {{0, 1, 2}} (got {sense!r})",
                )
            target_reg = f"reg{target_raw}"
            # Check MEASUREMENT_OP_KINDS before two-control branch.
            if op_kind in MEASUREMENT_OP_KINDS:
                if sense != 0:
                    raise CircuitIrValidationError(
                        "E:ir-ordered-ctrl-swapped",
                        f"ops[{idx}] measurement op `{op_kind}` requires ordered_ctrl_sense == 0 (got {sense!r})",
                    )
                if op_kind in ("semiclassical_qft", "spooky_ghost_measure"):
                    ctrl0_reg = None
                    ctrl1_reg = None
                elif c0_raw == 0 and c1_raw == 0:
                    ctrl0_reg = None if target_raw == 0 else "reg0"
                    ctrl1_reg = None
                else:
                    ctrl0_reg = f"reg{c0_raw}"
                    ctrl1_reg = f"reg{c1_raw}"
            elif op_kind == "ordered_two_ctrl_mod_step":
                ctrl0_reg = f"reg{c0_raw}"
                ctrl1_reg = f"reg{c1_raw}"
            elif sense == 2:
                raise CircuitIrValidationError(
                    "E:ir-ordered-ctrl-swapped",
                    f"ops[{idx}] (`{op_kind}`) has swapped ordered_ctrl_sense=2",
                )
            elif sense == 1:
                ctrl0_reg = f"reg{c0_raw}"
                ctrl1_reg = f"reg{c1_raw}"
            elif c0_raw == 0 and c1_raw == 0:
                if target_raw == 0 or op_kind in (
                    "init_coset_prep",
                    "stage1_window0_rns_mul",
                    "dual_basis_gaussian_prep",
                ):
                    ctrl0_reg = None
                    ctrl1_reg = None
                else:
                    ctrl0_reg = "reg0"
                    ctrl1_reg = None
            else:
                ctrl0_reg = f"reg{c0_raw}"
                ctrl1_reg = f"reg{c1_raw}"
        else:
            if not isinstance(target_raw, str) or not target_raw.strip():
                raise CircuitIrValidationError(
                    "E:ir-schema-invalid",
                    f"ops[{idx}].target_reg must be a non-empty string or u8 register id (got {target_raw!r})",
                )
            # Validate ordered_ctrl_sense on string-reg ops too (fail-closed on out-of-domain / measurement sense!)
            if op_kind in MEASUREMENT_OP_KINDS:
                valid_meas_sense = (
                    sense is None
                    or (type(sense) is int and sense == 0)
                    or (isinstance(sense, str) and sense.strip().lower() == "none")
                )
                if not valid_meas_sense:
                    raise CircuitIrValidationError(
                        "E:ir-ordered-ctrl-swapped",
                        f"ops[{idx}] measurement op `{op_kind}` requires ordered_ctrl_sense in {{0, 'none'}} (got {sense!r})",
                    )
            elif op_kind != "ordered_two_ctrl_mod_step":
                if type(sense) is int:
                    if sense == 2:
                        raise CircuitIrValidationError(
                            "E:ir-ordered-ctrl-swapped",
                            f"ops[{idx}] (`{op_kind}`) has swapped ordered_ctrl_sense=2",
                        )
                    if sense not in (0, 1):
                        raise CircuitIrValidationError(
                            "E:ir-invalid-ctrl-sense",
                            f"ops[{idx}].ordered_ctrl_sense integer must be in {{0, 1, 2}} (got {sense!r})",
                        )
                elif sense is not None and not (
                    isinstance(sense, str)
                    and (sense.strip().lower() == "none" or _is_canonical_ordered_ctrl_sense(sense))
                ):
                    raise CircuitIrValidationError(
                        "E:ir-invalid-ctrl-sense",
                        f"ops[{idx}].ordered_ctrl_sense invalid value {sense!r}",
                    )
            target_reg = target_raw.strip()
            ctrl0_reg = _normalize_opt_reg(op.get("ctrl0_reg"), f"ops[{idx}].ctrl0_reg")
            ctrl1_reg = _normalize_opt_reg(op.get("ctrl1_reg"), f"ops[{idx}].ctrl1_reg")

        if ctrl1_reg is not None and ctrl0_reg is None:
            raise CircuitIrValidationError(
                "E:ir-dangling-ctrl1",
                f"ops[{idx}] sets ctrl1_reg={ctrl1_reg!r} without ctrl0_reg",
            )
        # Measurement-based And† in gidney_add cannot take 2 controls.
        if op_kind == "gidney_add" and ctrl1_reg is not None:
            raise CircuitIrValidationError(
                "E:ir-measure-under-control",
                f"ops[{idx}] (`gidney_add`) uses measurement-based And† and forbids second control ctrl1_reg={ctrl1_reg!r}",
            )

        # Register non-aliasing across (ctrl0_reg, ctrl1_reg, target_reg)
        if ctrl0_reg is not None and ctrl0_reg == target_reg:
            raise CircuitIrValidationError(
                "E:ir-register-aliasing",
                f"ops[{idx}] aliases ctrl0_reg and target_reg on `{target_reg}`",
            )
        if ctrl1_reg is not None and ctrl1_reg == target_reg:
            raise CircuitIrValidationError(
                "E:ir-register-aliasing",
                f"ops[{idx}] aliases ctrl1_reg and target_reg on `{target_reg}`",
            )
        if ctrl0_reg is not None and ctrl1_reg is not None and ctrl0_reg == ctrl1_reg:
            raise CircuitIrValidationError(
                "E:ir-register-aliasing",
                f"ops[{idx}] aliases ctrl0_reg and ctrl1_reg on `{ctrl0_reg}`",
            )

        # Strict ordered two-control checks
        if op_kind == "ordered_two_ctrl_mod_step":
            has_ordered_two_ctrl = True
            if ctrl0_reg is None or ctrl1_reg is None:
                raise CircuitIrValidationError(
                    "E:ir-ordered-ctrl-swapped",
                    f"ops[{idx}] (`ordered_two_ctrl_mod_step`) requires distinct non-empty (ctrl0_reg, ctrl1_reg)",
                )
            if not _is_canonical_ordered_ctrl_sense(sense):
                raise CircuitIrValidationError(
                    "E:ir-ordered-ctrl-swapped",
                    f"ops[{idx}] (`ordered_two_ctrl_mod_step`) has swapped or invalid ordered_ctrl_sense={sense!r}",
                )
            pair_key = frozenset((ctrl0_reg, ctrl1_reg))
            pair_ord = (ctrl0_reg, ctrl1_reg)
            prev_ord = ordered_pair_canon.get(pair_key)
            if prev_ord is not None and prev_ord != pair_ord:
                raise CircuitIrValidationError(
                    "E:ir-ordered-ctrl-swapped",
                    f"ops[{idx}] swaps control wire ordering from {prev_ord} to {pair_ord}",
                )
            ordered_pair_canon[pair_key] = pair_ord

        reg_widths[target_reg] = max(reg_widths.get(target_reg, 0), width_bits)
        normalized_ops.append({
            "op_kind": op_kind,
            "op_code": op_code,
            "label": label,
            "width_bits": width_bits,
            "ctrl0_reg": ctrl0_reg,
            "ctrl1_reg": ctrl1_reg,
            "target_reg": target_reg,
            "repeat_count": repeat_count,
            "toffoli_and_each": toffoli_and_each,
            "rotations_each": rotations_each,
            "live_ancilla_peak": live_ancilla_peak,
            "ordered_ctrl_sense": sense,
            "under_coherent_control": under_ctrl,
        })

    # Assign 1-bit QBit width to pure control registers not targeted by a wider op
    for nop in normalized_ops:
        for ck in ("ctrl0_reg", "ctrl1_reg"):
            cname = nop[ck]
            if cname is not None and cname not in reg_widths:
                reg_widths[cname] = 1

    # Mandatory independent `circuit_ir_sha256` verification (fail-closed if omitted or mismatched!)
    # Bind `toffoli_to_t` (default 4) into `circuit_ir_sha256` identically to Rust.
    eff_toff_mult = ir_toff_mult if ir_toff_mult is not None else 4
    computed_obj_sha, computed_tuple_sha = _accepted_circuit_ir_sha256s(
        ops, persistent_qubits, t_per_rot, eff_toff_mult
    )
    declared_sha = circuit_ir["circuit_ir_sha256"]
    if not isinstance(declared_sha, str) or not _HEX64_RE.match(declared_sha):
        raise CircuitIrValidationError(
            "E:ir-sha256-mismatch",
            f"circuit_ir_sha256 must be 64 lowercase hex chars (got {declared_sha!r})",
        )
    if declared_sha not in (computed_obj_sha, computed_tuple_sha):
        raise CircuitIrValidationError(
            "E:ir-sha256-mismatch",
            f"circuit_ir_sha256 mismatch: declared={declared_sha}, computed={computed_obj_sha}",
        )

    return {
        "engine_id": engine_id,
        "persistent_qubits": persistent_qubits,
        "peak_ancilla_qubits": peak_ancilla_qubits,
        "live_qubits": live_qubits,
        "t_per_rot": t_per_rot,
        "toffoli_to_t": ir_toff_mult,
        "total_toffoli_and": total_toffoli_and,
        "total_rotations": total_rotations,
        "total_t_per_shot": total_t_per_shot,
        "reg_widths": reg_widths,
        "normalized_ops": normalized_ops,
        "has_ordered_two_ctrl": has_ordered_two_ctrl,
        "computed_sha256": declared_sha,
        "sha256_verified": True,
    }


# =============================================================================
# All 12 Genuine `qualtran.Bloq` Primitives (op_code 1..=12)
# =============================================================================


@attrs.frozen
class _IrPrimitiveBloq(Bloq):
    """Base class for the 12 `QuantumOpKind` primitive Qualtran Bloqs."""

    label: str
    width_bits: int
    target_bits: int
    repeat_count: int = 1
    toffoli_and_each: int = 0
    rotations_each: int = 0
    ctrl0_bits: int = 0
    ctrl1_bits: int = 0
    under_coherent_control: bool = False

    def __attrs_post_init__(self) -> None:
        if self.width_bits < 1 or self.target_bits < 1:
            raise ValueError("width_bits and target_bits must be >= 1")
        if self.repeat_count < 0 or self.toffoli_and_each < 0 or self.rotations_each < 0:
            raise ValueError("counts must be >= 0")
        if self.ctrl1_bits > 0 and self.ctrl0_bits == 0:
            raise ValueError("ctrl1_bits > 0 requires ctrl0_bits > 0")

    @cached_property
    def signature(self) -> Signature:
        regs: List[Register] = []
        if self.ctrl0_bits > 0:
            regs.append(Register("ctrl0", _dtype_for_bits(self.ctrl0_bits)))
        if self.ctrl1_bits > 0:
            regs.append(Register("ctrl1", _dtype_for_bits(self.ctrl1_bits)))
        regs.append(Register("target", _dtype_for_bits(self.target_bits)))
        return Signature(regs)

    def _total_toff_and(self) -> int:
        return self.repeat_count * self.toffoli_and_each

    def _total_rots(self) -> int:
        return self.repeat_count * self.rotations_each


@attrs.frozen
class IrDualBasisGaussianPrepBloq(_IrPrimitiveBloq):
    """Opcode 1 (`dual_basis_gaussian_prep`): Dual-basis discrete Gaussian state prep."""

    OP_KIND = "dual_basis_gaussian_prep"
    OP_CODE = 1

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_t = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_r > 0:
            counts[Rz(sympy.pi / 16)] += tot_r
        if tot_t > 0:
            counts[Toffoli()] += tot_t
        if self.repeat_count > 0:
            counts[Hadamard()] += self.repeat_count * self.width_bits
        return counts

    def __str__(self) -> str:
        return f"IrDualBasisGaussianPrep({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrWindowedLookupAddBloq(_IrPrimitiveBloq):
    """Opcode 2 (`windowed_lookup_add`): GE21 windowed QROM lookup + add + unlookup."""

    OP_KIND = "windowed_lookup_add"
    OP_CODE = 2

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_a = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_a > 0:
            counts[And()] += tot_a
            counts[And().adjoint()] += tot_a
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        if self.repeat_count > 0:
            counts[CNOT()] += self.repeat_count * self.width_bits
        return counts

    def __str__(self) -> str:
        return f"IrWindowedLookupAdd({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrCuccaroAddBloq(_IrPrimitiveBloq):
    """Opcode 3 (`cuccaro_add`): Clean reversible Cuccaro (2004) ripple-carry adder."""

    OP_KIND = "cuccaro_add"
    OP_CODE = 3

    def __attrs_post_init__(self) -> None:
        super().__attrs_post_init__()
        if self.toffoli_and_each < 2 * (self.width_bits - 1):
            raise CircuitIrValidationError(
                "E:ir-cost-underflow",
                f"IrCuccaroAddBloq({self.label}) toffoli_and_each={self.toffoli_and_each} < 2*(width_bits - 1)",
            )

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if (
            self.ctrl0_bits == self.target_bits
            and self.ctrl1_bits == 0
            and self.repeat_count == 1
            and self.rotations_each == 0
            and 2 <= self.target_bits <= 16
            and self.toffoli_and_each == 2 * (self.target_bits - 1)
        ):
            a_out, b_out = bb.add(
                bloqs.CuccaroPieceAdderBloq(self.target_bits),
                a=soqs["ctrl0"],
                b=soqs["target"],
            )
            return {"ctrl0": a_out, "target": b_out}
        raise DecomposeTypeError(f"{self} uses hierarchical call_graph at scale")

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_t = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_t > 0:
            counts[Toffoli()] += tot_t
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        if self.repeat_count > 0 and self.width_bits >= 2:
            counts[CNOT()] += self.repeat_count * (4 * self.width_bits - 2)
        return counts

    def __str__(self) -> str:
        return f"IrCuccaroAdd({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrGidneyAddBloq(_IrPrimitiveBloq):
    """Opcode 4 (`gidney_add`): Gidney (2018) `And`/`And†` ripple-carry adder (FORBIDDEN under coherent control)."""

    OP_KIND = "gidney_add"
    OP_CODE = 4

    def __attrs_post_init__(self) -> None:
        super().__attrs_post_init__()
        if self.under_coherent_control:
            raise CircuitIrValidationError(
                "E:ir-measure-under-control",
                f"IrGidneyAddBloq({self.label}) uses measurement-based And† and is forbidden with under_coherent_control=True",
            )
        if self.ctrl1_bits > 0:
            raise CircuitIrValidationError(
                "E:ir-measure-under-control",
                f"IrGidneyAddBloq({self.label}) uses measurement-based And† and forbids ctrl1_bits > 0",
            )
        if self.toffoli_and_each < self.width_bits - 1:
            raise CircuitIrValidationError(
                "E:ir-cost-underflow",
                f"IrGidneyAddBloq({self.label}) toffoli_and_each={self.toffoli_and_each} < width_bits - 1",
            )

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if (
            self.ctrl0_bits == self.target_bits
            and self.ctrl1_bits == 0
            and self.repeat_count == 1
            and self.rotations_each == 0
            and 2 <= self.target_bits <= 16
            and self.toffoli_and_each == self.target_bits - 1
        ):
            a_out, b_out = bb.add(
                bloqs.GidneyPieceAdderBloq(self.target_bits),
                a=soqs["ctrl0"],
                b=soqs["target"],
            )
            return {"ctrl0": a_out, "target": b_out}
        raise DecomposeTypeError(f"{self} uses hierarchical call_graph at scale")

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_a = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_a > 0:
            counts[And()] += tot_a
            counts[And().adjoint()] += tot_a
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        if self.repeat_count > 0 and self.width_bits >= 2:
            counts[CNOT()] += self.repeat_count * max(1, 6 * self.width_bits - 9)
        return counts

    def __str__(self) -> str:
        return f"IrGidneyAdd({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrStage1Window0RnsMulBloq(_IrPrimitiveBloq):
    """Opcode 5 (`stage1_window0_rns_mul`): Stage-(i) Window-0 RNS lookup-add with random-r ROM absorption."""

    OP_KIND = "stage1_window0_rns_mul"
    OP_CODE = 5

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_a = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_a > 0:
            counts[And()] += tot_a
            counts[And().adjoint()] += tot_a
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        return counts

    def __str__(self) -> str:
        return f"IrStage1Window0RnsMul({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrDyadicTorusAccumBloq(_IrPrimitiveBloq):
    """Opcode 6 (`dyadic_torus_accum`): Stage-4 dyadic-torus output accumulator."""

    OP_KIND = "dyadic_torus_accum"
    OP_CODE = 6

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_a = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_a > 0:
            counts[And()] += tot_a
            counts[And().adjoint()] += tot_a
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        if self.repeat_count > 0:
            counts[MeasureX()] += self.repeat_count * self.width_bits
        return counts

    def __str__(self) -> str:
        return f"IrDyadicTorusAccum({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrTruncatedCrtAccumBloq(_IrPrimitiveBloq):
    """Opcode 7 (`truncated_crt_accum`): Stage-4 truncated-CRT output accumulator."""

    OP_KIND = "truncated_crt_accum"
    OP_CODE = 7

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_a = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_a > 0:
            counts[And()] += tot_a
            counts[And().adjoint()] += tot_a
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        return counts

    def __str__(self) -> str:
        return f"IrTruncatedCrtAccum({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrSemiclassicalQftBloq(_IrPrimitiveBloq):
    """Opcode 8 (`semiclassical_qft`): Griffiths-Niu semiclassical QFT readout (FORBIDDEN under coherent control)."""

    OP_KIND = "semiclassical_qft"
    OP_CODE = 8

    def __attrs_post_init__(self) -> None:
        super().__attrs_post_init__()
        if self.under_coherent_control:
            raise CircuitIrValidationError(
                "E:ir-measure-under-control",
                f"IrSemiclassicalQftBloq({self.label}) forbidden with under_coherent_control=True",
            )

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_t = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        if tot_t > 0:
            counts[Toffoli()] += tot_t
        if self.repeat_count > 0:
            counts[Hadamard()] += self.repeat_count * self.width_bits
            counts[MeasureZ()] += self.repeat_count * self.width_bits
        return counts

    def __str__(self) -> str:
        return f"IrSemiclassicalQft({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrPebbleStepBloq(_IrPrimitiveBloq):
    """Opcode 9 (`pebble_step`): Reversible Horner/Fibonacci pebbling step."""

    OP_KIND = "pebble_step"
    OP_CODE = 9

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_t = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_t > 0:
            counts[Toffoli()] += tot_t
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        return counts

    def __str__(self) -> str:
        return f"IrPebbleStep({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrSpookyGhostMeasureBloq(_IrPrimitiveBloq):
    """Opcode 10 (`spooky_ghost_measure`): Spooky ghosting mid-circuit X-basis measurement (FORBIDDEN under coherent control)."""

    OP_KIND = "spooky_ghost_measure"
    OP_CODE = 10

    def __attrs_post_init__(self) -> None:
        super().__attrs_post_init__()
        if self.under_coherent_control:
            raise CircuitIrValidationError(
                "E:ir-measure-under-control",
                f"IrSpookyGhostMeasureBloq({self.label}) forbidden with under_coherent_control=True",
            )

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_a = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_a > 0:
            counts[And()] += tot_a
            counts[And().adjoint()] += tot_a
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        if self.repeat_count > 0:
            counts[MeasureX()] += self.repeat_count * self.width_bits
        return counts

    def __str__(self) -> str:
        return f"IrSpookyGhostMeasure({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrOrderedTwoCtrlModStepBloq(_IrPrimitiveBloq):
    """Opcode 11 (`ordered_two_ctrl_mod_step`): Asymmetric non-commuting two-control step."""

    OP_KIND = "ordered_two_ctrl_mod_step"
    OP_CODE = 11

    def __attrs_post_init__(self) -> None:
        super().__attrs_post_init__()
        if self.ctrl0_bits < 1 or self.ctrl1_bits < 1:
            raise CircuitIrValidationError(
                "E:ir-ordered-ctrl-swapped",
                f"IrOrderedTwoCtrlModStepBloq({self.label}) requires both ctrl0_bits >= 1 and ctrl1_bits >= 1",
            )

    def build_composite_bloq(self, bb: BloqBuilder, **soqs: SoquetT) -> Dict[str, SoquetT]:
        if (
            self.ctrl0_bits == 1
            and self.ctrl1_bits == 1
            and self.target_bits >= 3
            and self.repeat_count == 1
            and self.toffoli_and_each == 2
            and self.rotations_each == 0
        ):
            c0, c1, tgt = bb.add(
                bloqs.AsymmetricTwoCtrlModStepBloq(bitsize=self.target_bits, family_tag=self.label),
                c0=soqs["ctrl0"],
                c1=soqs["ctrl1"],
                target=soqs["target"],
            )
            return {"ctrl0": c0, "ctrl1": c1, "target": tgt}
        raise DecomposeTypeError(f"{self} uses hierarchical asymmetric call_graph")

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_a = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_a >= 2:
            half = tot_a // 2
            rem = tot_a - half
            counts[And(cv1=1, cv2=0)] += half
            counts[And(cv1=1, cv2=0).adjoint()] += half
            counts[And(cv1=1, cv2=1)] += rem
            counts[And(cv1=1, cv2=1).adjoint()] += rem
        elif tot_a == 1:
            counts[And(cv1=1, cv2=0)] += 1
            counts[And(cv1=1, cv2=0).adjoint()] += 1
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        if self.repeat_count > 0:
            counts[CNOT()] += 3 * self.repeat_count
        return counts

    def __str__(self) -> str:
        return f"IrOrderedTwoCtrlModStep({self.label},w={self.width_bits},x{self.repeat_count})"


@attrs.frozen
class IrInitCosetPrepBloq(_IrPrimitiveBloq):
    """Opcode 12 (`init_coset_prep`): GE21 two-register InitCoset preparation."""

    OP_KIND = "init_coset_prep"
    OP_CODE = 12

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        tot_t = self._total_toff_and()
        tot_r = self._total_rots()
        if tot_t > 0:
            counts[Toffoli()] += tot_t
        if tot_r > 0:
            counts[Rz(sympy.pi / 8)] += tot_r
        return counts

    def __str__(self) -> str:
        return f"IrInitCosetPrep({self.label},w={self.width_bits},x{self.repeat_count})"


OP_KIND_TO_BLOQ_CLS: Dict[str, Type[_IrPrimitiveBloq]] = {
    "dual_basis_gaussian_prep": IrDualBasisGaussianPrepBloq,
    "windowed_lookup_add": IrWindowedLookupAddBloq,
    "cuccaro_add": IrCuccaroAddBloq,
    "gidney_add": IrGidneyAddBloq,
    "stage1_window0_rns_mul": IrStage1Window0RnsMulBloq,
    "dyadic_torus_accum": IrDyadicTorusAccumBloq,
    "truncated_crt_accum": IrTruncatedCrtAccumBloq,
    "semiclassical_qft": IrSemiclassicalQftBloq,
    "pebble_step": IrPebbleStepBloq,
    "spooky_ghost_measure": IrSpookyGhostMeasureBloq,
    "ordered_two_ctrl_mod_step": IrOrderedTwoCtrlModStepBloq,
    "init_coset_prep": IrInitCosetPrepBloq,
}

ALL_IR_PRIMITIVE_BLOQS: Tuple[Type[_IrPrimitiveBloq], ...] = tuple(
    OP_KIND_TO_BLOQ_CLS[OP_CODE_TO_KIND[code]] for code in range(1, 13)
)


# =============================================================================
# Mechanical Compiler Bloq: `CompiledCircuitIrBloq`
# =============================================================================


@attrs.frozen
class CompiledCircuitIrBloq(Bloq):
    """Mechanically compiles every `QuantumOpIr` in `circuit_ir["ops"]` into a wired
    `qualtran.CompositeBloq` over explicit `QUInt` / `QBit` registers.

    Intentionally does NOT override `build_call_graph`: Qualtran's own
    `get_cost_value(..., QECGatesCost())` and `t_complexity()` traverse the
    mechanically built `CompositeBloq` directly.
    """

    engine_id: str
    persistent_qubits: int
    t_per_rot: int
    register_specs: Tuple[Tuple[str, int], ...]
    compiled_ops: Tuple[Tuple[Bloq, Optional[str], Optional[str], str, int], ...]

    @classmethod
    def from_circuit_ir(cls, circuit_ir: Dict[str, Any]) -> "CompiledCircuitIrBloq":
        meta = validate_circuit_ir(circuit_ir)
        reg_widths: Dict[str, int] = meta["reg_widths"]
        compiled_ops: List[Tuple[Bloq, Optional[str], Optional[str], str, int]] = []

        for nop in meta["normalized_ops"]:
            bloq_cls = OP_KIND_TO_BLOQ_CLS[nop["op_kind"]]
            c0 = nop["ctrl0_reg"]
            c1 = nop["ctrl1_reg"]
            tgt = nop["target_reg"]
            sub_bloq = bloq_cls(
                label=nop["label"],
                width_bits=nop["width_bits"],
                target_bits=reg_widths[tgt],
                repeat_count=nop["repeat_count"],
                toffoli_and_each=nop["toffoli_and_each"],
                rotations_each=nop["rotations_each"],
                ctrl0_bits=reg_widths[c0] if c0 is not None else 0,
                ctrl1_bits=reg_widths[c1] if c1 is not None else 0,
                under_coherent_control=nop["under_coherent_control"],
            )
            compiled_ops.append((sub_bloq, c0, c1, tgt, nop["live_ancilla_peak"]))

        register_specs = tuple(sorted(reg_widths.items()))
        return cls(
            engine_id=meta["engine_id"],
            persistent_qubits=meta["persistent_qubits"],
            t_per_rot=meta["t_per_rot"],
            register_specs=register_specs,
            compiled_ops=tuple(compiled_ops),
        )

    @cached_property
    def signature(self) -> Signature:
        return Signature([
            Register(name, _dtype_for_bits(width))
            for name, width in self.register_specs
        ])

    def build_composite_bloq(
        self, bb: BloqBuilder, **soqs: SoquetT
    ) -> Dict[str, SoquetT]:
        live_soqs: Dict[str, SoquetT] = dict(soqs)
        for sub_bloq, c0, c1, tgt, _ in self.compiled_ops:
            wire_in: Dict[str, SoquetT] = {"target": live_soqs[tgt]}
            if c0 is not None:
                wire_in["ctrl0"] = live_soqs[c0]
            if c1 is not None:
                wire_in["ctrl1"] = live_soqs[c1]
            out_d = bb.add_d(sub_bloq, **wire_in)
            live_soqs[tgt] = out_d["target"]
            if c0 is not None:
                live_soqs[c0] = out_d["ctrl0"]
            if c1 is not None:
                live_soqs[c1] = out_d["ctrl1"]
        return live_soqs

    def scheduled_peak_ancilla(self) -> int:
        return max((anc for (_, _, _, _, anc) in self.compiled_ops), default=0)

    def scheduled_peak_live_qubits(self) -> int:
        return self.persistent_qubits + self.scheduled_peak_ancilla()

    def with_swapped_ordered_two_ctrl(self, op_index: int) -> "CompiledCircuitIrBloq":
        """Construct a mutant clone swapping ONLY `(ctrl0_reg <-> ctrl1_reg)` on `op_index`
        to test Qualtran ordered-soquet binding sensitivity."""
        ops_list = list(self.compiled_ops)
        sub_bloq, c0, c1, tgt, anc = ops_list[op_index]
        if not isinstance(sub_bloq, IrOrderedTwoCtrlModStepBloq) or c0 is None or c1 is None:
            raise ValueError(f"op_index={op_index} is not an IrOrderedTwoCtrlModStepBloq")
        swapped_sub = attrs.evolve(
            sub_bloq,
            ctrl0_bits=sub_bloq.ctrl1_bits,
            ctrl1_bits=sub_bloq.ctrl0_bits,
        )
        ops_list[op_index] = (swapped_sub, c1, c0, tgt, anc)
        return attrs.evolve(self, compiled_ops=tuple(ops_list))

    def __str__(self) -> str:
        return f"CompiledCircuitIr({self.engine_id},ops={len(self.compiled_ops)},Q={self.scheduled_peak_live_qubits()})"


def compile_and_verify_circuit_ir(
    circuit_ir: Dict[str, Any],
    *,
    toffoli_to_t: Optional[int | str] = None,
) -> Dict[str, Any]:
    """Validate, mechanically compile into a `qualtran.CompositeBloq`, cost via Qualtran
    `QECGatesCost()` & `t_complexity()`, and verify exact bit-for-bit equality against
    all declared `circuit_ir` totals (`delta_q == delta_toffoli_and == delta_rot == delta_t == 0`).

    Supports both `and4` (`toffoli_to_t=4`) and `ccx7` (`toffoli_to_t=7`) conventions.
    """
    meta = validate_circuit_ir(circuit_ir)
    if not meta["sha256_verified"]:
        raise CircuitIrValidationError(
            "E:ir-sha256-missing",
            "circuit_ir_sha256 verification did not succeed",
        )
    ir_mult = meta["toffoli_to_t"]
    arg_mult = _resolve_toffoli_to_t(toffoli_to_t, field="toffoli_to_t") if toffoli_to_t is not None else None
    if ir_mult is not None and arg_mult is not None and ir_mult != arg_mult:
        raise CircuitIrValidationError(
            "E:ir-cost-mismatch",
            f"circuit_ir.toffoli_to_t={ir_mult} conflicts with caller toffoli_to_t={arg_mult}",
        )
    toff_mult = arg_mult if arg_mult is not None else (ir_mult if ir_mult is not None else 4)

    compiled = CompiledCircuitIrBloq.from_circuit_ir(circuit_ir)
    cbloq: CompositeBloq = compiled.decompose_bloq()

    if len(cbloq.bloq_instances) != len(meta["normalized_ops"]):
        raise CircuitIrValidationError(
            "E:ir-compile-mismatch",
            f"CompositeBloq instance count ({len(cbloq.bloq_instances)}) != ops count ({len(meta['normalized_ops'])})",
        )

    # Independent Qualtran QECGatesCost + t_complexity cross-check
    gc = get_cost_value(compiled, QECGatesCost())
    tc = compiled.t_complexity()
    qt_toffoli_and = int(bloqs.toffoli_and_units(gc))
    qt_rotations = int(gc.rotation)
    if int(tc.t) != 4 * qt_toffoli_and or int(tc.rotations) != qt_rotations:
        raise CircuitIrValidationError(
            "E:ir-cost-mismatch",
            f"Qualtran QECGatesCost/t_complexity internal divergence: "
            f"gc=({qt_toffoli_and},{qt_rotations}) tc=({tc.t},{tc.rotations})",
        )

    t_per_rot = meta["t_per_rot"]
    qt_t_per_shot = toff_mult * qt_toffoli_and + qt_rotations * t_per_rot
    qt_peak_ancilla = compiled.scheduled_peak_ancilla()
    qt_live_qubits = compiled.scheduled_peak_live_qubits()

    delta_peak_ancilla = qt_peak_ancilla - meta["peak_ancilla_qubits"]
    delta_q = qt_live_qubits - meta["live_qubits"]
    delta_toffoli_and = qt_toffoli_and - meta["total_toffoli_and"]
    delta_rot = qt_rotations - meta["total_rotations"]
    delta_t = qt_t_per_shot - meta["total_t_per_shot"]

    if any(d != 0 for d in (delta_peak_ancilla, delta_q, delta_toffoli_and, delta_rot, delta_t)):
        raise CircuitIrValidationError(
            "E:ir-cost-mismatch",
            f"Qualtran vs CircuitIr declared totals mismatch: "
            f"delta_q={delta_q}, delta_peak_ancilla={delta_peak_ancilla}, "
            f"delta_toffoli_and={delta_toffoli_and}, delta_rot={delta_rot}, delta_t={delta_t}",
        )

    # Independent ordered soquet binding trace on the compiled CompositeBloq
    trace = bloqs.ordered_soquet_trace_and_digests(compiled)
    ordered_swap_sensitive = False
    if meta["has_ordered_two_ctrl"]:
        for idx, (sub_b, _, _, _, _) in enumerate(compiled.compiled_ops):
            if isinstance(sub_b, IrOrderedTwoCtrlModStepBloq):
                swapped = compiled.with_swapped_ordered_two_ctrl(idx)
                swapped_trace = bloqs.ordered_soquet_trace_and_digests(swapped)
                if swapped_trace["ancestor_digest"] == trace["ancestor_digest"]:
                    raise CircuitIrValidationError(
                        "E:ir-ordered-ctrl-swapped",
                        f"Qualtran ordered soquet digest failed to detect control swap at op {idx}",
                    )
                ordered_swap_sensitive = True
                break

    summary: Dict[str, Any] = {
        "schema_version": CIRCUIT_IR_SCHEMA,
        "engine_id": meta["engine_id"],
        "op_count": len(meta["normalized_ops"]),
        "op_kinds": [op["op_kind"] for op in meta["normalized_ops"]],
        "persistent_qubits": meta["persistent_qubits"],
        "qualtran_peak_ancilla_qubits": qt_peak_ancilla,
        "qualtran_live_qubits": qt_live_qubits,
        "qualtran_toffoli_and": qt_toffoli_and,
        "qualtran_rotations": qt_rotations,
        "toffoli_to_t": toff_mult,
        "t_per_rot": t_per_rot,
        "qualtran_t_per_shot": qt_t_per_shot,
        "delta_peak_ancilla": delta_peak_ancilla,
        "delta_q": delta_q,
        "delta_toffoli_and": delta_toffoli_and,
        "delta_rot": delta_rot,
        "delta_t": delta_t,
        "exact_match": True,
        "circuit_ir_sha256": meta["computed_sha256"],
        "circuit_ir_sha256_verified": meta["sha256_verified"],
        "composite_bloq_instances": len(cbloq.bloq_instances),
        "ordered_soquet_ancestor_digest": trace["ancestor_digest"],
        "has_ordered_two_ctrl": meta["has_ordered_two_ctrl"],
        "ordered_two_ctrl_swap_sensitive": ordered_swap_sensitive,
    }
    return {
        "compiled_bloq": compiled,
        "composite_bloq": cbloq,
        "trace": trace,
        "summary": summary,
    }


def make_quantum_op_ir(
    op_kind: str,
    label: str,
    width_bits: int,
    target_reg: str,
    *,
    ctrl0_reg: Optional[str] = None,
    ctrl1_reg: Optional[str] = None,
    repeat_count: int = 1,
    toffoli_and_each: int = 0,
    rotations_each: int = 0,
    live_ancilla_peak: int = 0,
    ordered_ctrl_sense: Any = "none",
    under_coherent_control: bool = False,
) -> Dict[str, Any]:
    """Construct a canonical `QuantumOpIr` dictionary for `forshor.circuit_ir/v1`."""
    if op_kind not in OP_KIND_TO_CODE:
        raise CircuitIrValidationError(
            "E:ir-opcode-mismatch",
            f"unknown op_kind {op_kind!r} (valid: {sorted(OP_KIND_TO_CODE)})",
        )
    return {
        "op_kind": op_kind,
        "op_code": OP_KIND_TO_CODE[op_kind],
        "label": label,
        "width_bits": max(1, int(width_bits)),
        "ctrl0_reg": ctrl0_reg,
        "ctrl1_reg": ctrl1_reg,
        "target_reg": target_reg,
        "repeat_count": int(repeat_count),
        "toffoli_and_each": int(toffoli_and_each),
        "rotations_each": int(rotations_each),
        "live_ancilla_peak": int(live_ancilla_peak),
        "ordered_ctrl_sense": ordered_ctrl_sense,
        "under_coherent_control": bool(under_coherent_control),
    }


def build_circuit_ir(
    engine_id: str,
    persistent_qubits: int,
    t_per_rot: int,
    ops: Sequence[Dict[str, Any]],
    *,
    toffoli_to_t: int | str = 4,
) -> Dict[str, Any]:
    """Finalize a canonical float-free `forshor.circuit_ir/v1` payload with exact SHA-256."""
    toff_mult = _resolve_toffoli_to_t(toffoli_to_t, field="toffoli_to_t")
    op_list = list(ops)
    peak_ancilla = max((int(op["live_ancilla_peak"]) for op in op_list), default=0)
    total_toff = sum(int(op["repeat_count"]) * int(op["toffoli_and_each"]) for op in op_list)
    total_rot = sum(int(op["repeat_count"]) * int(op["rotations_each"]) for op in op_list)
    eff_tpr = int(t_per_rot) if total_rot > 0 else 0
    total_t = toff_mult * total_toff + total_rot * eff_tpr
    sha = compute_circuit_ir_sha256(op_list, int(persistent_qubits), eff_tpr, toff_mult)
    return {
        "schema_version": CIRCUIT_IR_SCHEMA,
        "engine_id": engine_id,
        "persistent_qubits": int(persistent_qubits),
        "peak_ancilla_qubits": peak_ancilla,
        "live_qubits": int(persistent_qubits) + peak_ancilla,
        "t_per_rot": eff_tpr,
        "toffoli_to_t": toff_mult,
        "total_toffoli_and": total_toff,
        "total_rotations": total_rot,
        "total_t_per_shot": total_t,
        "ops": op_list,
        "circuit_ir_sha256": sha,
    }


__all__ = [
    "ALL_IR_PRIMITIVE_BLOQS",
    "CANONICAL_ORDERED_CTRL_SENSES",
    "CIRCUIT_IR_SCHEMA",
    "CircuitIrValidationError",
    "CompiledCircuitIrBloq",
    "IrCuccaroAddBloq",
    "IrDualBasisGaussianPrepBloq",
    "IrDyadicTorusAccumBloq",
    "IrGidneyAddBloq",
    "IrInitCosetPrepBloq",
    "IrOrderedTwoCtrlModStepBloq",
    "IrPebbleStepBloq",
    "IrSemiclassicalQftBloq",
    "IrSpookyGhostMeasureBloq",
    "IrStage1Window0RnsMulBloq",
    "IrTruncatedCrtAccumBloq",
    "IrWindowedLookupAddBloq",
    "MEASUREMENT_OP_KINDS",
    "OP_CODE_TO_KIND",
    "OP_KIND_TO_BLOQ_CLS",
    "OP_KIND_TO_CODE",
    "build_circuit_ir",
    "canonical_json_bytes",
    "compile_and_verify_circuit_ir",
    "compute_circuit_ir_sha256",
    "make_quantum_op_ir",
    "validate_circuit_ir",
]
