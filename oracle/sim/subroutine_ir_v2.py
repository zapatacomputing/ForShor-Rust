"""Oracle executor and validator for `forshor.subroutine_ir/v2` (`SubroutineIrV2`).

Reads `forshor.subroutine_ir/v2` (and `forshor.subroutine_circuit_ir/v2`) and derives
`(peak_qubits, live_qubits, toffoli_and, rotations)` strictly by executing the gate-level
ops bottom-up. No `v2 -> Bloq` builder lives here: Qualtran reads the `DesignTree` only.
"""
from __future__ import annotations

import hashlib
import json
import re
from typing import Any, Dict, List, Sequence, Tuple

SUBROUTINE_IR_SCHEMA = "forshor.subroutine_ir/v2"
MAX_OP_WIDTH_BITS = 1_048_576
MAX_DEPTH = 128

ORDERED_CTRL_SENSE_STANDARD_C0_C1 = 1
ORDERED_CTRL_SENSE_SWAPPED_C1_C0 = 2

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

ALLOWED_TOP_KEYS = frozenset({"schema", "ops", "subroutine_ir_v2_sha256"})

OP_ALLOWED_KEYS: Dict[str, frozenset[str]] = {
    "toffoli": frozenset({"op", "width_bits", "count", "controls"}),
    "and_pair": frozenset({"op", "width_bits", "count", "under_coherent_control"}),
    "rotation": frozenset({"op", "width_bits", "count", "group"}),
    "workspace": frozenset({"op", "live_q", "peak_q"}),
    "measure": frozenset({"op", "width_bits", "count", "under_coherent_control"}),
    "ordered_two_ctrl": frozenset({"op", "width_bits", "ctrl0", "ctrl1", "sense", "ops"}),
    "seq": frozenset({"op", "ops"}),
    "ctrl": frozenset({"op", "controls", "ops"}),
    "adj": frozenset({"op", "ops"}),
    "repeat": frozenset({"op", "repeat_count", "ops"}),
    "par": frozenset({"op", "branches"}),
    "tree_node": frozenset({"op", "arity", "frame", "children"}),
    "window_step": frozenset({"op", "windows", "ops"}),
    "module": frozenset({"op", "slot", "ops"}),
    "overlay": frozenset({"op", "scope", "form", "ops"}),
}


class SubroutineIrV2Error(ValueError):
    """Fail-closed validation error on a `forshor.subroutine_ir/v2` payload."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def _is_int(v: Any) -> bool:
    return type(v) is int


def compute_subroutine_ir_v2_sha256(ops: Sequence[Dict[str, Any]]) -> str:
    payload = {"ops": list(ops), "schema": SUBROUTINE_IR_SCHEMA}
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _check_width(w: Any, where: str) -> int:
    if not _is_int(w) or w <= 0 or w > MAX_OP_WIDTH_BITS:
        raise SubroutineIrV2Error("E:op-width", f"{where}: width_bits={w!r} outside 1..={MAX_OP_WIDTH_BITS}")
    return w


def _validate_and_execute_op(op: Any, in_ctrl: bool, depth: int) -> Tuple[int, int, int, int]:
    if depth > MAX_DEPTH:
        raise SubroutineIrV2Error("E:subroutine-ir-depth", "SubroutineIrV2 nesting depth exceeds limit")
    if not isinstance(op, dict):
        raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"op must be a dict, got {type(op).__name__}")
    kind = op.get("op")
    if not isinstance(kind, str) or kind not in OP_ALLOWED_KEYS:
        raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"unknown op kind {kind!r}")
    extra = set(op.keys()) - OP_ALLOWED_KEYS[kind]
    if extra:
        raise SubroutineIrV2Error("E:parse-unknown-field", f"op {kind!r} has unknown fields {sorted(extra)}")

    if kind == "toffoli":
        _check_width(op.get("width_bits"), "toffoli")
        cnt = op.get("count")
        if not _is_int(cnt) or cnt < 0:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"toffoli count={cnt!r} invalid")
        return 0, 0, cnt, 0

    if kind == "and_pair":
        _check_width(op.get("width_bits"), "and_pair")
        cnt = op.get("count")
        if not _is_int(cnt) or cnt < 0:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"and_pair count={cnt!r} invalid")
        uc = bool(op.get("under_coherent_control", False))
        if cnt > 0 and (uc or in_ctrl):
            raise SubroutineIrV2Error(
                "E:measure-under-control",
                "and_pair (gidney_add) uses mid-circuit measurement and is forbidden under coherent control",
            )
        return 0, 0, cnt, 0

    if kind == "rotation":
        _check_width(op.get("width_bits"), "rotation")
        cnt = op.get("count")
        if not _is_int(cnt) or cnt < 0:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"rotation count={cnt!r} invalid")
        return 0, 0, 0, cnt

    if kind == "workspace":
        lq = op.get("live_q")
        pq = op.get("peak_q")
        if not _is_int(lq) or not _is_int(pq) or lq < 0 or pq < lq or pq > MAX_OP_WIDTH_BITS:
            raise SubroutineIrV2Error("E:op-width", f"workspace live_q={lq!r}, peak_q={pq!r} invalid")
        return pq, lq, 0, 0

    if kind == "measure":
        _check_width(op.get("width_bits"), "measure")
        cnt = op.get("count")
        if not _is_int(cnt) or cnt < 0:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"measure count={cnt!r} invalid")
        uc = bool(op.get("under_coherent_control", False))
        if cnt > 0 and (uc or in_ctrl):
            raise SubroutineIrV2Error("E:measure-under-control", "measure forbidden under coherent control")
        return 0, 0, 0, 0

    if kind == "ordered_two_ctrl":
        _check_width(op.get("width_bits"), "ordered_two_ctrl")
        c0 = op.get("ctrl0")
        c1 = op.get("ctrl1")
        sense = op.get("sense")
        if not _is_int(c0) or not _is_int(c1) or c0 == c1 or sense != ORDERED_CTRL_SENSE_STANDARD_C0_C1:
            raise SubroutineIrV2Error(
                "E:circuit-ir-ordered-ctrl-swapped",
                f"ordered_two_ctrl invalid sense={sense!r} or aliased controls ({c0!r}, {c1!r})",
            )
        return _execute_list(op.get("ops"), True, depth + 1)

    if kind in ("seq", "adj", "module"):
        return _execute_list(op.get("ops"), in_ctrl, depth + 1)

    if kind == "ctrl":
        ctrls = op.get("controls")
        if not _is_int(ctrls) or ctrls <= 0:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"ctrl controls={ctrls!r} must be >= 1")
        return _execute_list(op.get("ops"), True, depth + 1)

    if kind == "repeat":
        rc = op.get("repeat_count")
        if not _is_int(rc) or rc <= 0:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"repeat repeat_count={rc!r} must be >= 1")
        p, l, ta, r = _execute_list(op.get("ops"), in_ctrl, depth + 1)
        return p, l, ta * rc, r * rc

    if kind == "window_step":
        win = op.get("windows")
        if not _is_int(win) or win <= 0:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"window_step windows={win!r} must be >= 1")
        p, l, ta, r = _execute_list(op.get("ops"), in_ctrl, depth + 1)
        return p, l, ta * win, r * win

    if kind == "par":
        branches = op.get("branches")
        if not isinstance(branches, list) or not branches:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", "par requires non-empty branches")
        peak = 0
        live = 0
        tof_and = 0
        rot = 0
        for b in branches:
            bp, bl, bta, br = _execute_list(b, in_ctrl, depth + 1)
            peak = max(peak + bl, bp + live)
            live += bl
            tof_and += bta
            rot += br
        return peak, live, tof_and, rot

    if kind == "tree_node":
        arity = op.get("arity")
        frame = op.get("frame")
        children = op.get("children")
        if (
            not _is_int(arity)
            or arity < 2
            or not _is_int(frame)
            or frame < 0
            or frame > MAX_OP_WIDTH_BITS
            or not isinstance(children, list)
            or len(children) != arity
        ):
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", "tree_node invalid arity/frame/children")
        peak = 0
        live = 0
        tof_and = 0
        rot = 0
        for ch in children:
            cp, cl, cta, cr = _execute_list(ch, in_ctrl, depth + 1)
            peak = max(peak, cp)
            live = max(live, cl)
            tof_and += cta
            rot += cr
        return peak + frame, live + frame, tof_and, rot

    if kind == "overlay":
        scope = op.get("scope")
        form = op.get("form")
        if not isinstance(scope, str) or not scope or not isinstance(form, str) or not form:
            raise SubroutineIrV2Error("E:subroutine-ir-invalid", "overlay requires scope and form")
        if in_ctrl and form in ("b3", "kick"):
            raise SubroutineIrV2Error("E:measure-under-control", "measured overlay forbidden under coherent control")
        return _execute_list(op.get("ops"), in_ctrl, depth + 1)

    raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"unhandled op kind {kind!r}")


def _execute_list(ops: Any, in_ctrl: bool, depth: int) -> Tuple[int, int, int, int]:
    if not isinstance(ops, list) or not ops:
        raise SubroutineIrV2Error("E:subroutine-ir-invalid", "ops list must be non-empty")
    peak = 0
    live = 0
    tof_and = 0
    rot = 0
    for item in ops:
        p, l, ta, r = _validate_and_execute_op(item, in_ctrl, depth)
        peak = max(peak, p)
        live = max(live, l)
        tof_and += ta
        rot += r
    return peak, live, tof_and, rot


def execute_subroutine_ir_v2(doc: Dict[str, Any]) -> Dict[str, Any]:
    """Validate and execute a `forshor.subroutine_ir/v2` document, returning derived counts."""
    if not isinstance(doc, dict):
        raise SubroutineIrV2Error("E:subroutine-ir-invalid", "SubroutineIrV2 must be a JSON object")
    extra_top = set(doc.keys()) - ALLOWED_TOP_KEYS
    if extra_top:
        raise SubroutineIrV2Error("E:parse-unknown-field", f"SubroutineIrV2 has unknown keys {sorted(extra_top)}")
    missing_top = ALLOWED_TOP_KEYS - set(doc.keys())
    if missing_top:
        raise SubroutineIrV2Error("E:parse-missing-field", f"SubroutineIrV2 missing keys {sorted(missing_top)}")
    if doc["schema"] != SUBROUTINE_IR_SCHEMA:
        raise SubroutineIrV2Error("E:subroutine-ir-schema", f"unexpected schema {doc['schema']!r}")
    sha = doc["subroutine_ir_v2_sha256"]
    if not isinstance(sha, str) or not _HEX64_RE.match(sha):
        raise SubroutineIrV2Error("E:subroutine-ir-sha256-mismatch", "invalid subroutine_ir_v2_sha256 format")
    ops = doc["ops"]
    if not isinstance(ops, list) or not ops:
        raise SubroutineIrV2Error("E:subroutine-ir-invalid", "ops must be a non-empty list")
    peak, live, tof_and, rot = _execute_list(ops, False, 0)
    expected_sha = compute_subroutine_ir_v2_sha256(ops)
    if sha != expected_sha:
        raise SubroutineIrV2Error(
            "E:subroutine-ir-sha256-mismatch",
            f"subroutine_ir_v2_sha256 mismatch: declared={sha}, computed={expected_sha}",
        )
    return {
        "schema": SUBROUTINE_IR_SCHEMA,
        "peak_qubits": peak,
        "live_qubits": live,
        "toffoli_and": tof_and,
        "rotations": rot,
        "subroutine_ir_v2_sha256": sha,
    }


def emit_and_execute_design_tree(tree_doc: Dict[str, Any]) -> Dict[str, Any]:
    """Emit a `forshor.subroutine_ir/v2` document from a `DesignTree` JSON and execute it."""
    root = tree_doc.get("root")
    if not isinstance(root, dict):
        raise SubroutineIrV2Error("E:subroutine-ir-invalid", "DesignTree missing root")
    geom = tree_doc.get("geometry") or {"n": 2048, "data_bits": 2048}
    data_bits = int(geom.get("data_bits") or geom.get("n") or 2048)

    def emit_node(node: Dict[str, Any]) -> List[Dict[str, Any]]:
        prov = str(node.get("provider", ""))
        params = node.get("params") or {}
        if prov == "pp.signed_leaf":
            ws = [int(x) for x in params["widths"]]
            if len(ws) == 2:
                wx, wz = ws
                tof = 2 * (2 * wx * wz - max(wx, wz))
                ands = 4 * (wx + wz) - 4
                rot = wx + wz
                need = wx + wz + 2 * max(wx, wz)
            else:
                wx, wy, wz = ws
                xy = wx + wy
                p1 = 2 * wx * wy - max(wx, wy)
                p2 = 2 * xy * wz - max(xy, wz)
                tof = 2 * (p1 + p2)
                ands = 2 * ((2 * wx - 1) + (2 * wy - 1) + (2 * wz - 1) + (2 * xy - 1))
                rot = xy + wz - 2
                need = xy + xy + wz + 2 * max(xy, wz)
            w_max = max(ws)
            out: List[Dict[str, Any]] = [{"op": "workspace", "live_q": need, "peak_q": need}]
            if tof > 0:
                out.append({"op": "toffoli", "width_bits": w_max, "count": tof, "controls": 2})
            if ands > 0:
                out.append({"op": "and_pair", "width_bits": w_max, "count": ands, "under_coherent_control": False})
            if rot > 0:
                out.append({"op": "rotation", "width_bits": w_max, "count": rot, "group": "ross_selinger"})
            return out
        if prov == "adder.template":
            w = int(params["width"])
            shift = int(params.get("shift", 0))
            sliced = bool(params.get("sliced", False))
            gidney = bool(params.get("gidney", False))
            eff = max(0, w - shift) if sliced else w
            if eff < 2:
                units, anc = 0, 0
            elif gidney:
                units, anc = eff - 1, eff - 1
            else:
                units, anc = 2 * eff - 3, 1
            out = [{"op": "workspace", "live_q": anc, "peak_q": anc}]
            if units > 0:
                if gidney:
                    out.append({"op": "and_pair", "width_bits": w, "count": units, "under_coherent_control": False})
                else:
                    out.append({"op": "toffoli", "width_bits": w, "count": units, "controls": 2})
            return out
        if prov == "negate.template":
            w = int(params["width"])
            scratch = bool(params.get("scratch", False))
            if scratch:
                tof = max(0, 2 * w - 3)
                held = w + 1
            else:
                held = 1
                if w <= 2:
                    tof = 0
                elif w == 3:
                    tof = 1
                elif w == 4:
                    tof = 9
                elif w == 5:
                    tof = 11
                elif w == 6:
                    tof = 23
                elif w % 2 == 0:
                    tof = 12 * w - 28
                else:
                    tof = 10 * w - 18
            out = [{"op": "workspace", "live_q": held, "peak_q": held}]
            if tof > 0:
                out.append({"op": "toffoli", "width_bits": w, "count": tof, "controls": 2})
            return out
        if prov == "pp.operands":
            q = sum(int(x) for x in params["widths"])
            return [{"op": "workspace", "live_q": q, "peak_q": q}]
        if prov == "full.part":
            bt = int(params["base_t"])
            rot = int(params["rotations"])
            out = [{"op": "workspace", "live_q": 0, "peak_q": 0}]
            if bt // 4 > 0:
                out.append({"op": "toffoli", "width_bits": data_bits, "count": bt // 4, "controls": 2})
            if rot > 0:
                out.append({"op": "rotation", "width_bits": data_bits, "count": rot, "group": "ross_selinger"})
            return out
        if prov == "full.registers":
            q = int(params.get("qubits", params.get("width", 0)))
            return [{"op": "workspace", "live_q": q, "peak_q": q}]
        if prov in ("full.workspace", "full.iqft_workspace"):
            q = int(params.get("qubits", params.get("width", 0)))
            return [{"op": "workspace", "live_q": 0, "peak_q": q}]
        live_q = int(params.get("live_q", params.get("qubits", 0) if params.get("resident") else 0))
        peak_q = int(params.get("peak_q", params.get("qubits", live_q)))
        tof = int(params.get("toffoli", int(params["base_t"]) // 4 if "base_t" in params else 0))
        ands = int(params.get("and", 0))
        rot = int(params.get("rotations", 0))
        w = int(params.get("width", data_bits))
        out = [{"op": "workspace", "live_q": live_q, "peak_q": peak_q}]
        if tof > 0:
            out.append({"op": "toffoli", "width_bits": w, "count": tof, "controls": 2})
        if ands > 0:
            out.append({"op": "and_pair", "width_bits": w, "count": ands, "under_coherent_control": False})
        if rot > 0:
            out.append({"op": "rotation", "width_bits": w, "count": rot, "group": "ross_selinger"})
        return out

    def walk(t: Dict[str, Any]) -> List[Dict[str, Any]]:
        if "Node" in t:
            return emit_node(t["Node"])
        conn_blk = t["Conn"]
        conn = conn_blk["conn"]
        children = conn_blk["children"]
        if conn == "Seq":
            ops: List[Dict[str, Any]] = []
            for ch in children:
                ops.extend(walk(ch))
            return [{"op": "seq", "ops": ops}]
        if conn == "Adj":
            ops = []
            for ch in reversed(children):
                sub = walk(ch)
                sub.reverse()
                ops.extend(sub)
            return [{"op": "adj", "ops": ops}]
        if conn == "Par":
            return [{"op": "par", "branches": [walk(ch) for ch in children]}]
        if isinstance(conn, dict):
            if "Ctrl" in conn:
                ops = []
                for ch in children:
                    ops.extend(walk(ch))
                return [{"op": "ctrl", "controls": int(conn["Ctrl"]["controls"]), "ops": ops}]
            if "Repeat" in conn:
                ops = []
                for ch in children:
                    ops.extend(walk(ch))
                return [{"op": "repeat", "repeat_count": int(conn["Repeat"]["count"]), "ops": ops}]
            if "TreeNode" in conn:
                tn = conn["TreeNode"]
                return [{
                    "op": "tree_node",
                    "arity": int(tn["arity"]),
                    "frame": int(tn["frame"]),
                    "children": [walk(ch) for ch in children],
                }]
            if "WindowStep" in conn:
                ops = []
                for ch in children:
                    ops.extend(walk(ch))
                return [{"op": "window_step", "windows": int(conn["WindowStep"]["windows"]), "ops": ops}]
            if "Module" in conn:
                ops = []
                for ch in children:
                    ops.extend(walk(ch))
                return [{"op": "module", "slot": str(conn["Module"]["slot"]), "ops": ops}]
            if "Overlay" in conn:
                ov = conn["Overlay"]
                ops = []
                for ch in children:
                    ops.extend(walk(ch))
                return [{"op": "overlay", "scope": str(ov["scope"]), "form": str(ov["form"]), "ops": ops}]
        raise SubroutineIrV2Error("E:subroutine-ir-invalid", f"unknown DesignTree connector {conn!r}")

    ops = walk(root)
    doc = {
        "schema": SUBROUTINE_IR_SCHEMA,
        "ops": ops,
        "subroutine_ir_v2_sha256": compute_subroutine_ir_v2_sha256(ops),
    }
    return execute_subroutine_ir_v2(doc)
