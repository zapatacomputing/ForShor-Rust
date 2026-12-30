#!/usr/bin/env python3
"""Independently authored ForShor-Rust Bounded Ingress & Cache Reference Parser.

Zero imports from `forshor` and zero `json.loads` bypass — built strictly on
`json_strict.py` (independent recursive-descent RFC-8259 parser).
Validates:
  - strict RFC-8259 integer-only framing, depth limits, duplicate keys, reserved serde internal tokens
  - `schema_version` migration gate (`"forshor/v1"` / `1` / omitted; refuses future versions)
  - exact 15 retained ForShor-Rust boards & field whitelists (refusing unsupported boards)
  - `RotationPricingMode` admissibility & anti-promotion rules on `comp_plan`
  - persistent cache dir/entry symlink, FIFO, Verus `FS5\\0` seal & exact-byte binding checks
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from json_strict import ParseError, encode_canonical_bytes, parse_strict_json_object

MAX_FRAME_BYTES = 17 * 1024 * 1024
MAX_DECLARATIVE_BYTES = 1_048_576
MAX_DEPTH = 256
MAX_DECLARATIVE_DEPTH = 64
SUPPORTED_SCHEMA_VERSION = "forshor/v1"
SUPPORTED_SUBMISSION_SCHEMA = "forshor-rust.submission/v1"
SUBMISSION_SCHEMA_BOARDS = frozenset(("pp", "ptp", "full"))
COMP_PLAN_SCHEMA = "forshor.comp_plan/v1"
LOWER_HEX = frozenset("0123456789abcdef")

RETAINED_BOARDS = frozenset((
    "full",
    "pp",
    "ptp",
    "compose",
    "comp_plan",
    "substitute",
    "capabilities",
    "capabilities_v2",
    "qft",
    "iqft",
    "comparator",
    "reference",
    "refine",
    "word",
    "cache_stats",
))

ALLOWED_FIELDS: dict[str, frozenset[str]] = {
    "cache_stats": frozenset(("board",)),
    "capabilities_v2": frozenset(("board",)),
    "pp": frozenset(("board", "head", "request", "submitted", "delta")),
    "ptp": frozenset(("board", "head", "request", "submitted", "delta")),
    "full": frozenset(("board", "head", "request", "submitted", "phaseProductEntry", "experiment", "power_order", "delta")),
    "compose": frozenset((
        "board", "modules", "use", "readout", "power_order", "iqft", "synthesis", "pool_ppb",
        "shares_ppb", "limit_ppb", "sizes", "plan_sha256", "contract_version", "comparator",
        "multiplier", "mlowgate", "transforms", "fourier", "preparations",
        "primitive", "leaf", "provider", "disabled_providers",
    )),
    "comp_plan": frozenset((
        "board", "schema", "plan_id", "algorithm", "allow_torus_encoding", "toffoli_to_t",
        "rotation_pricing", "rot_eps_num", "rot_eps_den", "env", "claimed_assurance", "root",
        "action", "widths", "measured", "control_wires", "aqft_cutoff", "eps_num", "eps_den",
        "trace",
    )),
    "substitute": frozenset(("board", "contract_version", "before", "site", "replacement", "name")),
    "capabilities": frozenset(("board", "contract_version", "site", "selectors")),
    "qft": frozenset((
        "board", "width", "widths", "rounds", "driver", "choice", "m", "t", "cutoff",
        "aqft_cut", "backend", "target", "readout", "control_wires", "synthesis", "delta",
        "max_error", "calls", "provider", "claimed_assurance",
    )),
    "iqft": frozenset(("board", "rounds", "iqft")),
    "comparator": frozenset((
        "board", "kind", "comparator", "n", "width", "work", "rounds", "step3", "cuts",
        "kernel", "request", "synthesis", "delta", "readout", "claimed_assurance",
    )),
    "reference": frozenset(("board", "modulus", "base", "bases", "h", "rows", "rows_sha256")),
    "refine": frozenset(("board", "version", "spec", "reference", "trace", "implementation_sha256")),
    "word": frozenset(("board", "a", "d", "word")),
}

REQUIRED_FIELDS: dict[str, tuple[str, ...]] = {
    "compose": ("modules", "use"),
    "substitute": ("contract_version", "before", "site", "replacement", "name"),
    "iqft": ("rounds", "iqft"),
    "reference": ("modulus", "h"),
    "refine": ("version",),
    "word": ("a", "d", "word"),
}


@dataclass(frozen=True)
class RefVerdict:
    accepted: bool
    board: str | None
    family: str | None
    error_code: str | None
    reason: str | None
    canonical_sha256: str | None = None


def _is_int(v) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _reject_nulls_and_huge_ints(val, parent_key: str | None = None) -> None:
    if val is None:
        if parent_key != "control":
            raise ParseError("E:parse-unknown-field", f"invalid_or_duplicate_json: null forbidden for key {parent_key!r}")
        return
    if _is_int(val):
        if val < -(1 << 63) or val > (1 << 64) - 1:
            raise ParseError("E:parse-integer-too-large", "integer outside i64..=u64 range")
        return
    if isinstance(val, list):
        for item in val:
            _reject_nulls_and_huge_ints(item, None)
    elif isinstance(val, dict):
        for k, v in val.items():
            _reject_nulls_and_huge_ints(v, k)


def _check_schema_version(obj: dict) -> None:
    if "schema_version" not in obj:
        return
    sv = obj["schema_version"]
    if (isinstance(sv, str) and sv == SUPPORTED_SCHEMA_VERSION) or (_is_int(sv) and sv == 1):
        return
    raise ParseError(
        "E:unsupported-schema-version",
        f"unsupported_schema_version: unsupported schema_version {sv!r} (supported: {SUPPORTED_SCHEMA_VERSION})",
    )


def _check_and_strip_submission_schema(board: str, obj: dict) -> dict:
    checked = {k: v for k, v in obj.items() if k != "schema_version"}
    if board in SUBMISSION_SCHEMA_BOARDS and "schema" in checked:
        sc = checked["schema"]
        if isinstance(sc, str) and sc == SUPPORTED_SUBMISSION_SCHEMA:
            checked.pop("schema")
        else:
            raise ParseError(
                "E:unsupported-submission-schema",
                f"unsupported_submission_schema: unsupported schema {sc!r} (supported: {SUPPORTED_SUBMISSION_SCHEMA})",
            )
    return checked


def _check_allowed_fields(board: str, obj: dict) -> None:
    allowed = ALLOWED_FIELDS[board]
    for k in obj:
        if k not in allowed:
            raise ParseError("E:parse-unknown-field", f"unknown_field: {k!r} on board {board!r}")


APPROVED_PP_CLASS_BUNDLES: dict[str, tuple[int, int, int]] = {
    "a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4": (22, 24_332, 40),
}
ASSURANCE_RANK: dict[str, int] = {"S0": 0, "S1": 1, "S2": 2, "S3": 3, "S4": 4, "S5": 5}


def _parse_pos_decimal_int(val, field_name: str) -> int:
    if isinstance(val, str) and val and val.isascii() and val.isdigit() and not val.startswith("0"):
        return int(val, 10)
    raise ParseError("E:parse-type-error", f"{field_name} must be a positive decimal string")


def _validate_rotation_pricing(
    rp_obj,
    *,
    total_rot: int | None,
    eps_num: int,
    eps_den: int,
    claimed: str | None,
) -> None:
    if not isinstance(rp_obj, dict) or not isinstance(rp_obj.get("mode"), str):
        raise ParseError("E:parse-type-error", "rotation_pricing must be an object with string mode")
    rp_mode = rp_obj["mode"]
    if eps_num <= 0 or eps_den <= 0 or eps_num > eps_den:
        raise ParseError("E:rot-pricing-eps", "eps must satisfy 0 < eps_num <= eps_den")
    if eps_num == eps_den:
        k_bits = 1
    else:
        k_bits = max(1, eps_den.bit_length() - eps_num.bit_length())
        while (eps_num << k_bits) < eps_den:
            k_bits += 1
        while k_bits > 1 and (eps_num << (k_bits - 1)) >= eps_den:
            k_bits -= 1

    has_rots = total_rot is not None and total_rot > 0
    claimed_rank = ASSURANCE_RANK.get(claimed, 5) if isinstance(claimed, str) else 5

    if rp_mode == "pp_class_bundle_v1":
        sha = rp_obj.get("bundle_sha256")
        if not isinstance(sha, str) or len(sha) != 64 or any(c not in LOWER_HEX for c in sha):
            raise ParseError("E:parse-type-error", "pp_class_bundle_v1 requires 64-hex bundle_sha256")
        if sha not in APPROVED_PP_CLASS_BUNDLES:
            raise ParseError("E:unpinned-rotation-bundle", f"unpinned pp_class_bundle_v1 digest {sha!r}")
        pin_classes, pin_milli, pin_max_k = APPROVED_PP_CLASS_BUNDLES[sha]
        ac = rp_obj.get("angle_classes")
        if not _is_int(ac) or ac != pin_classes or not (1 <= ac <= 65_536):
            raise ParseError("E:pp-bundle-classes", f"pp_class_bundle_v1 angle_classes={ac} != pinned {pin_classes}")
        if k_bits > pin_max_k:
            raise ParseError("E:pp-bundle-domain", f"pp_class_bundle_v1 k={k_bits} > pinned max {pin_max_k}")
        floor_milli = max(pin_milli, max(1_000, k_bits * 500))
        mt = rp_obj.get("mean_t_per_rot_milli")
        if not _is_int(mt) or mt < floor_milli or mt > 10_000_000:
            raise ParseError("E:pp-bundle-rate", f"pp_class_bundle_v1 mean_t_per_rot_milli={mt} outside [{floor_milli}, 10000000]")
        if has_rots and claimed_rank > 4:
            raise ParseError("E:assurance-promotion", "pp_class_bundle_v1 capped at S4/FIT")
    elif rp_mode == "mixed_rounding_b1":
        fr = rp_obj.get("fresh_rng")
        if not isinstance(fr, bool):
            raise ParseError("E:parse-type-error", "mixed_rounding_b1 requires boolean fresh_rng")
        if not fr:
            raise ParseError("E:seed-not-fresh", "mixed_rounding_b1 requires fresh_rng=true")
        pb = rp_obj.get("precision_bits")
        cb = rp_obj.get("catalyst_bits")
        if not _is_int(cb) or not (4 <= cb <= 64):
            raise ParseError("E:mixed-rounding-catalyst", f"mixed_rounding_b1 catalyst_bits={cb} outside 4..=64")
        if not _is_int(pb) or pb < 2 or pb > cb:
            raise ParseError("E:mixed-rounding-precision", f"mixed_rounding_b1 precision_bits={pb} outside 2..={cb}")
        if eps_den * 5 >= (eps_num << (2 * pb)):
            raise ParseError("E:mixed-rounding-eps", f"mixed_rounding_b1 precision_bits={pb} violates 5/2^(2p) < eps")
        if has_rots and claimed_rank > 4:
            raise ParseError("E:assurance-promotion", "mixed_rounding_b1 capped at S4/BOUND")
    elif rp_mode == "per_turn_exact_angle":
        dens = rp_obj.get("turn_denominators")
        if not isinstance(dens, list) or not (1 <= len(dens) <= 64) or any(not _is_int(d) or d <= 0 for d in dens):
            raise ParseError("E:per-turn-denominators", "per_turn_exact_angle requires 1..=64 positive turn denominators")
        if has_rots:
            if len(dens) != total_rot:
                raise ParseError("E:rot-pricing-turn-coverage", "per_turn_exact_angle requires exact 1-to-1 turn_denominators coverage")
            if all(d in (1, 2, 4) for d in dens):
                raise ParseError("E:rot-pricing-zero-t", "per_turn_exact_angle cannot assign 0 T-gates to non-Clifford rotations")
            if claimed_rank > 2:
                raise ParseError("E:assurance-promotion", "per_turn_exact_angle capped at S2/MODEL")
    elif rp_mode == "exact_certified_words":
        etpr = rp_obj.get("exact_t_per_rot")
        if not _is_int(etpr) or etpr < 0:
            raise ParseError("E:parse-type-error", "exact_certified_words requires non-negative integer exact_t_per_rot")
        if has_rots:
            if etpr == 0:
                raise ParseError("E:rot-pricing-zero-t", "ExactCertifiedWords cannot assign 0 T-gates per rotation when rotations > 0")
            floor_milli = max(1_000, k_bits * 500)
            if etpr * 1_000 < floor_milli:
                raise ParseError("E:rot-pricing-rate-floor", f"exact_certified_words exact_t_per_rot={etpr} violates floor {floor_milli} milli-T/rot at k={k_bits}")
            if claimed_rank > 4:
                raise ParseError("E:assurance-promotion", "unpinned exact_certified_words capped at S4")
    elif rp_mode == "deferred_unpriced":
        if has_rots and claimed_rank > 2:
            raise ParseError("E:assurance-promotion", "deferred_unpriced rotations capped at S2")
    elif rp_mode not in ("constructive_bound4_log10", "ross_selinger_fit"):
        raise ParseError("E:parse-type-error", f"unknown rotation_pricing mode {rp_mode!r}")


def _validate_comp_plan_rotation_pricing(checked: dict) -> None:
    if "action" in checked:
        act = checked["action"]
        if act not in ("evaluate_qft_readout", "verify_trace_cert"):
            raise ParseError("E:parse-unknown-field", f"unknown comp_plan action {act!r}")
        if act == "evaluate_qft_readout" and "rotation_pricing" in checked:
            widths = checked.get("widths")
            measured = checked.get("measured", True)
            aqft_cutoff = checked.get("aqft_cutoff")
            total_rot: int | None = None
            if isinstance(widths, list) and widths and all(_is_int(w) and w > 0 for w in widths):
                if measured is True:
                    total_rot = sum(max(0, w - 3) for w in widths)
                elif measured is False:
                    total_rot = 0
                    for w in widths:
                        b_cut = min(aqft_cutoff, w) if _is_int(aqft_cutoff) else w
                        for k in range(w):
                            span = min(k, max(0, b_cut - 1))
                            total_rot += max(0, span - min(span, 2))
            eps_num = _parse_pos_decimal_int(checked.get("eps_num", "1"), "eps_num")
            eps_den = _parse_pos_decimal_int(checked.get("eps_den", "1000000"), "eps_den")
            _validate_rotation_pricing(
                checked["rotation_pricing"],
                total_rot=total_rot,
                eps_num=eps_num,
                eps_den=eps_den,
                claimed=checked.get("claimed_assurance", "S5"),
            )
    elif "rotation_pricing" in checked:
        eps_num = _parse_pos_decimal_int(checked.get("rot_eps_num", "1"), "rot_eps_num")
        eps_den = _parse_pos_decimal_int(checked.get("rot_eps_den", "1000000"), "rot_eps_den")
        _validate_rotation_pricing(
            checked["rotation_pricing"],
            total_rot=None,
            eps_num=eps_num,
            eps_den=eps_den,
            claimed=checked.get("claimed_assurance", "S5"),
        )


def validate_request_bytes(raw: bytes) -> RefVerdict:
    try:
        obj = parse_strict_json_object(raw, max_bytes=MAX_FRAME_BYTES, max_depth=MAX_DEPTH)
        board = obj.get("board")
        if not isinstance(board, str) or board not in RETAINED_BOARDS:
            raise ParseError("E:parse-unknown-field", f"unknown or unsupported board: {board!r}")
        if board == "comp_plan":
            obj = parse_strict_json_object(raw, max_bytes=MAX_DECLARATIVE_BYTES, max_depth=MAX_DECLARATIVE_DEPTH)
        _reject_nulls_and_huge_ints(obj)
        _check_schema_version(obj)
        checked = _check_and_strip_submission_schema(board, obj)
        _check_allowed_fields(board, checked)
        if board == "comp_plan":
            if "action" in checked and "schema" in checked:
                raise ParseError("E:parse-unknown-field", "unknown_field: 'schema' on comp_plan action")
            if "action" not in checked and checked.get("schema") != COMP_PLAN_SCHEMA:
                raise ParseError("E:parse-unknown-field", f"comp_plan schema must be {COMP_PLAN_SCHEMA!r}")
        for f in REQUIRED_FIELDS.get(board, ()):
            if f not in checked:
                raise ParseError("E:parse-unknown-field", f"missing required field {f!r} on board {board!r}")
        if board in ("pp", "ptp", "full"):
            if "head" in checked:
                if len(checked) != 2 or not isinstance(checked["head"], str):
                    raise ParseError("E:parse-unknown-field", "archive_override: head must be sole field and string")
            elif "request" not in checked and not (board == "full" and "phaseProductEntry" in checked):
                raise ParseError("E:parse-unknown-field", f"missing_product on board {board!r}")
            req_obj = checked.get("request")
            if isinstance(req_obj, dict) and req_obj.get("adder") == "takahashi_dirty":
                var = req_obj.get("dirty_target_toffoli") or req_obj.get("variant")
                if var not in ("clean_helper_4t", "ancilla_free_7t"):
                    raise ParseError(
                        "toffoli_variant_required",
                        "takahashi_dirty requires dirty_target_toffoli in {clean_helper_4t, ancilla_free_7t}",
                    )
        if board == "qft":
            if sum(1 for k in ("width", "rounds", "widths") if k in checked) != 1:
                raise ParseError("E:parse-unknown-field", "qft requires exactly one of width/rounds/widths")
        if board == "comparator":
            if sum(1 for k in ("n", "width") if k in checked) != 1:
                raise ParseError("E:parse-unknown-field", "comparator requires exactly one of n/width")
        if board == "comp_plan":
            _validate_comp_plan_rotation_pricing(checked)
        canon = encode_canonical_bytes(checked)
        return RefVerdict(True, board, "v1", None, None, hashlib.sha256(canon).hexdigest())
    except ParseError as err:
        return RefVerdict(False, None, None, err.code, err.reason, None)


def validate_cache_dir(path: Path) -> RefVerdict:
    cur = Path("/") if path.is_absolute() else Path(".")
    for part in path.parts:
        if part == "/":
            continue
        cur = cur / part
        if str(cur) in ("/tmp", "/var", "/etc"):
            continue
        try:
            st = os.lstat(cur)
        except FileNotFoundError:
            continue
        if stat.S_ISLNK(st.st_mode):
            return RefVerdict(False, None, "cache", "E:cache-symlink", f"symlink component: {cur}")
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        return RefVerdict(True, None, "cache", None, None)
    if stat.S_ISLNK(st.st_mode):
        return RefVerdict(False, None, "cache", "E:cache-symlink", "cache dir is symlink")
    if not stat.S_ISDIR(st.st_mode):
        return RefVerdict(False, None, "cache", "E:cache-io", "cache dir is not a directory")
    return RefVerdict(True, None, "cache", None, None)


def _decode_lower_hex_strict(val) -> bytes:
    if not isinstance(val, str) or len(val) % 2 != 0 or any(c not in LOWER_HEX for c in val):
        raise ValueError("malformed non-lowercase hex")
    return bytes.fromhex(val)


def _is_sha256_lower_hex(val) -> bool:
    return isinstance(val, str) and len(val) == 64 and all(c in LOWER_HEX for c in val)


def _format_footprint_q(fp) -> str:
    return "none" if fp is None else f"some:{fp}"


def _format_seal_key(epoch: str, board_family: str, slot: str, fp, key_hex: str) -> bytes:
    slot_hex = slot.encode("utf-8").hex()
    return f"{epoch}|{board_family}|{slot_hex}|{_format_footprint_q(fp)}|{key_hex}".encode("utf-8")


def validate_cache_entry(
    entry_path: Path,
    *,
    expected_epoch: str,
    expected_board_family: str,
    expected_canonical_req: bytes,
    expected_slot: str | None = None,
) -> RefVerdict:
    try:
        st = os.lstat(entry_path)
    except FileNotFoundError:
        return RefVerdict(True, None, "cache", None, "miss")
    if stat.S_ISLNK(st.st_mode):
        return RefVerdict(False, None, "cache", "E:cache-symlink", "cache entry is symlink")
    if not stat.S_ISREG(st.st_mode):
        return RefVerdict(False, None, "cache", "E:cache-io", "cache entry is non-regular (FIFO/dir)")
    if st.st_size > 2_097_152:
        return RefVerdict(False, None, "cache", "E:cache-tampered", "cache entry exceeds 2 MiB")
    raw = entry_path.read_bytes()
    try:
        obj = parse_strict_json_object(raw, max_bytes=2_097_152, max_depth=64)
    except ParseError as exc:
        return RefVerdict(False, None, "cache", "E:cache-tampered", exc.reason)
    required = {
        "schema", "epoch", "board_family", "slot", "footprint_q",
        "key_hex", "canonical_request_hex", "response_hex", "guard_seal_hex", "seal_sha256",
    }
    if set(obj.keys()) != required or obj["schema"] != "forshor.fs5.cache/v2":
        return RefVerdict(False, None, "cache", "E:cache-tampered", "malformed cache entry schema")
    if not (
        isinstance(obj["epoch"], str)
        and isinstance(obj["board_family"], str)
        and isinstance(obj["slot"], str)
        and _is_sha256_lower_hex(obj["key_hex"])
        and _is_sha256_lower_hex(obj["seal_sha256"])
    ):
        return RefVerdict(False, None, "cache", "E:cache-tampered", "malformed cache entry string/hex metadata")
    fp = obj["footprint_q"]
    if fp is not None and (not _is_int(fp) or fp < 0 or fp > 0xFFFFFFFFFFFFFFFF):
        return RefVerdict(False, None, "cache", "E:cache-tampered", "malformed footprint_q")
    try:
        s_req = _decode_lower_hex_strict(obj["canonical_request_hex"])
        s_resp = _decode_lower_hex_strict(obj["response_hex"])
        s_seal = _decode_lower_hex_strict(obj["guard_seal_hex"])
    except (TypeError, ValueError):
        return RefVerdict(False, None, "cache", "E:cache-tampered", "invalid lowercase hex payload")
    slot_hex = obj["slot"].encode("utf-8").hex()
    fp_tag = _format_footprint_q(fp)
    int_key = _format_seal_key(obj["epoch"], obj["board_family"], obj["slot"], fp, obj["key_hex"])
    expected_int_frame = b"FS5\x00" + int_key + b"\x00" + s_resp
    int_sha = hashlib.sha256(
        f"FS5-CACHE-V2|{obj['epoch']}|{obj['board_family']}|{slot_hex}|{fp_tag}|{obj['key_hex']}|"
        f"{hashlib.sha256(s_req).hexdigest()}|{hashlib.sha256(s_resp).hexdigest()}|"
        f"{hashlib.sha256(s_seal).hexdigest()}".encode("utf-8")
    ).hexdigest()
    if s_seal != expected_int_frame or obj["seal_sha256"] != int_sha:
        return RefVerdict(False, None, "cache", "E:cache-tampered", "tampered cache entry")
    exp_key_hex = hashlib.sha256(
        f"{expected_epoch}|{expected_board_family}|{hashlib.sha256(expected_canonical_req).hexdigest()}".encode("utf-8")
    ).hexdigest()
    exp_slot = expected_slot if expected_slot is not None else obj["slot"]
    exp_key = _format_seal_key(expected_epoch, expected_board_family, exp_slot, fp, exp_key_hex)
    exp_frame = b"FS5\x00" + exp_key + b"\x00" + s_resp
    if (
        obj["epoch"] != expected_epoch
        or obj["board_family"] != expected_board_family
        or obj["slot"] != exp_slot
        or obj["key_hex"] != exp_key_hex
        or s_req != expected_canonical_req
        or s_seal != exp_frame
    ):
        return RefVerdict(False, None, "cache", "E:cache-forged", "forged/mismatched cache key, slot, or request")
    return RefVerdict(True, None, "cache", None, None, hashlib.sha256(s_resp).hexdigest())


def main(argv: list[str]) -> int:
    raw = sys.stdin.buffer.read()
    v = validate_request_bytes(raw)
    if v.accepted:
        print(f"ACCEPT board={v.board} family={v.family} sha256={v.canonical_sha256}")
        return 0
    print(f"REFUSE code={v.error_code} reason={v.reason}")
    return 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
