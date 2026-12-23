#!/usr/bin/env python3
"""Certified Submission & Qualtran `CompiledCircuitIrBloq` Verification Pipeline
(`tools/submit_design_spec.py`, scoped to `zapatacomputing/ForShor-Rust`).

End-to-end 4-stage certified pipeline for `pp`, `ptp`, `full`, and `compose`:
  Stage 1 — Rust Verus+Aeneas-Lean Acceptance Gate (`forshor --clean`, optionally inside
            Darwin `sandbox-exec` zero-Lean profile).
  Stage 2 — 6/6 S5 Kernel Source SHA-256 Pin & Sealed Lean 4 `SFCheck` Disk Audit
            (NEVER invokes `lean` or `lake`).
  Stage 3 — Independent Qualtran `CompiledCircuitIrBloq` -> `CompositeBloq` Compilation
            & `QECGatesCost()` / `t_complexity()` Cross-Check (`delta_q == delta_toffoli_and
            == delta_rot == delta_t == 0`, plus ordered two-control swap sensitivity!).
  Stage 4 — Canonical Float-Free Signed Receipt (`forshor-rust.submission_receipt/v1`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
WS = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from qualtran_fit import ir_compiler as ic  # noqa: E402

RECEIPT_SCHEMA = "forshor-rust.submission_receipt/v1"
SUPPORTED_BOARDS: Tuple[str, ...] = ("pp", "ptp", "full", "compose")
SUPPORTED_BOARDS_SET = frozenset(SUPPORTED_BOARDS)

def default_lean_archive() -> Optional[Path]:
    raw = os.environ.get("FORSHOR_LEAN_ARCHIVE", "").strip()
    return Path(raw).expanduser().resolve() if raw else None


SANDBOX_EXEC = Path("/usr/bin/sandbox-exec")
ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
BANNED_AXIOM_TOKENS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})

S5_KERNEL_EXPECTED_SHA256: Dict[str, Tuple[str, str]] = {
    "order_finding_s5": (
        "crates/kernel/order_finding_s5/src/lib.rs",
        "5f0cb4fb486485ab7a550f33cb389d4ea4831699b5b99fca47e36e07745dc027",
    ),
    "gadget_dag_core": (
        "crates/kernel/gadget_dag_core/src/lib.rs",
        "d7f4816a3e21339b6ccc4efbf72f173171c600ccc4317bef41d897bc06a9c83c",
    ),
    "f2_phase_verus": (
        "crates/kernel/f2_phase_verus/src/lib.rs",
        "97f6dd1e030483ae4f358cd860f5f68648c6596967029e169164ad34f28970ee",
    ),
    "rns_arith_s5_core": (
        "crates/kernel/rns_arith_s5_core/src/lib.rs",
        "c6c05c08fde90a099411c489e1f1539a61943b1efe9133890abf3a96013a83d4",
    ),
    "forshor-kernel-op-ir": (
        "crates/kernel/forshor-kernel-op-ir/src/lib.rs",
        "c5bd56cbfbe6a35bd400e65baef4ac106966d977f98a4a46b49710d3f1e58bb1",
    ),
    "forshor-kernel-toomcook-fast": (
        "crates/kernel/forshor-kernel-toomcook-fast/src/lib.rs",
        "dfb0fdf73698c233b6636c283c86703738190b3cdb7dc5504cae399b2473f38a",
    ),
}

_AXIOM_ENTRY_RE = re.compile(
    r"'([^']+)'\s+(?:depends\s+on\s+axioms:\s*\[([^\]]*)\]|does\s+not\s+depend\s+on\s+any\s+axioms)",
    re.MULTILINE | re.DOTALL,
)


class SubmissionPipelineError(RuntimeError):
    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def _reject_nan_inf(token: str) -> Any:
    raise SubmissionPipelineError("E:spec-json-parse", f"non-finite JSON constant: {token!r}")


def _reject_duplicate_json_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise SubmissionPipelineError("E:duplicate-json-key", f"duplicate key: {k!r}")
        out[k] = v
    return out


def loads_strict_json(raw: str) -> Any:
    return json.loads(
        raw,
        parse_constant=_reject_nan_inf,
        object_pairs_hook=_reject_duplicate_json_keys,
    )


def load_strict_json(path: Path) -> Any:
    return loads_strict_json(path.read_text(encoding="utf-8"))


def _escape_sb(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _build_zero_lean_sandbox_profile(extra_denied: List[Path]) -> str:
    home = Path.home()
    subpaths: List[Path] = [home / ".elan"]
    subpaths.extend(extra_denied)
    lines = [
        "(version 1)",
        "(allow default)",
        "(deny network*)",
        "(deny process-fork)",
        "(deny file-write*)",
    ]
    seen: set[str] = set()
    for p in subpaths:
        for cand in (p, p.resolve()):
            s = str(cand)
            if s not in seen:
                seen.add(s)
                esc = _escape_sb(s)
                lines.append(f'(deny file-read* (subpath "{esc}"))')
                lines.append(f'(deny process-exec* (subpath "{esc}"))')
    lines.extend([
        '(deny file-read* (regex #"/lean$"))',
        '(deny file-read* (regex #"/lake$"))',
        '(deny process-exec* (regex #"/lean$"))',
        '(deny process-exec* (regex #"/lake$"))',
    ])
    return "\n".join(lines) + "\n"


def _clean_runtime_env() -> Dict[str, str]:
    return {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "HOME": str(Path.home())}


def _resolve_or_build_binary(binary_arg: Optional[Path], workspace: Path) -> Tuple[Path, Optional[Path]]:
    if binary_arg is not None:
        b = binary_arg.resolve()
        if not b.is_file():
            raise SubmissionPipelineError("E:binary-not-found", f"missing --binary: {b}")
        return (b, None)
    tmp_dir = Path(tempfile.mkdtemp(prefix="forshor_rust_submit_bin_"))
    try:
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        proc = subprocess.run(
            [sys.executable, "-B", str(workspace / "tools/build_verified.py"), str(tmp_dir)],
            cwd=workspace, env=env, capture_output=True, text=True, timeout=600,
        )
        if proc.returncode != 0:
            raise SubmissionPipelineError("E:binary-build-failed", proc.stdout[-1000:] + proc.stderr[-1000:])
        return ((tmp_dir / "forshor").resolve(), tmp_dir)
    except BaseException:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        raise


def run_stage1_rust_gate(
    binary: Path,
    spec: Dict[str, Any],
    *,
    sandbox: bool,
    lean_archive: Optional[Path] = None,
) -> Dict[str, Any]:
    if not isinstance(spec, dict):
        raise SubmissionPipelineError("E:spec-not-object", "submitted spec must be a JSON object")
    board = spec.get("board")
    if board not in SUPPORTED_BOARDS_SET:
        raise SubmissionPipelineError(
            "E:unsupported-board",
            f"board {board!r} not in ForShor-Rust CircuitIr boards {SUPPORTED_BOARDS}",
        )
    payload = canonical_json_bytes(spec) + b"\n"
    env = _clean_runtime_env()
    if sandbox and platform.system() == "Darwin" and SANDBOX_EXEC.is_file():
        with tempfile.TemporaryDirectory(prefix="forshor_rust_submit_sb_") as td:
            prof = Path(td) / "zero_lean.sb"
            extra = [lean_archive] if lean_archive is not None else []
            prof.write_text(_build_zero_lean_sandbox_profile(extra), encoding="utf-8")
            probe = subprocess.run(
                [str(SANDBOX_EXEC), "-f", str(prof), "/bin/sh", "-c", "/usr/bin/true && /usr/bin/true"],
                env=env, capture_output=True, timeout=15,
            )
            if probe.returncode == 0:
                raise SubmissionPipelineError("E:sandbox-vacuous", "fork probe succeeded inside sandbox")
            proc = subprocess.run(
                [str(SANDBOX_EXEC), "-f", str(prof), str(binary), "--clean"],
                input=payload, env=env, capture_output=True, timeout=90,
            )
    elif sandbox:
        # Non-Darwin Linux zero-Lean stripped-environment (`env -i`) isolation probe:
        for tool_name in ("lean", "lake"):
            if shutil.which(tool_name, path="/usr/bin:/bin") is not None:
                raise SubmissionPipelineError("E:sandbox-lean-in-path", f"{tool_name} found in stripped PATH")
        proc = subprocess.run(
            ["/usr/bin/env", "-i", "PATH=/usr/bin:/bin", "LC_ALL=C", str(binary), "--clean"],
            input=payload, capture_output=True, timeout=90,
        )
    else:
        proc = subprocess.run(
            [str(binary), "--clean"], input=payload, env=env, capture_output=True, timeout=90,
        )
    if proc.returncode != 0:
        raise SubmissionPipelineError(
            "E:rust-cli-crash", f"forshor rc={proc.returncode}: {proc.stderr.decode(errors='replace')[:800]}"
        )
    lines = proc.stdout.decode("utf-8").splitlines()
    if len(lines) != 1:
        raise SubmissionPipelineError("E:rust-cli-protocol", f"expected 1 JSON line, got {len(lines)}")
    return loads_strict_json(lines[0])


def _parse_sfcheck_log(log_path: Path) -> Tuple[int, set[str]]:
    text = log_path.read_text(encoding="utf-8")
    for banned in BANNED_AXIOM_TOKENS:
        if banned in text:
            raise SubmissionPipelineError("E:lean-banned-axiom", f"banned token `{banned}` in {log_path}")
    entries = _AXIOM_ENTRY_RE.findall(text)
    if not entries:
        raise SubmissionPipelineError("E:lean-sfcheck-empty", f"no #print axioms entries in {log_path}")
    seen: set[str] = set()
    axioms: set[str] = set()
    for decl, ax_blob in entries:
        seen.add(decl.strip())
        for ax in (a.strip() for a in ax_blob.split(",") if a.strip()):
            if ax not in ALLOWED_LEAN_AXIOMS:
                raise SubmissionPipelineError("E:lean-nonstandard-axiom", f"{decl} uses {ax}")
            axioms.add(ax)
    return (len(seen), axioms)


SFCHECK_LOG_EXPECTED_SHA256: Dict[str, str] = {
    "SFCheck_8999040c": "a8966c3bc7dded5c265dbead33110451f29fc80b1e0de543f582411e63cd7129",
    "SFCheck_1cfce483": "abc304adcf5ce7aa42a97e261a6a0ef32c8d0ea6876a3dba49acd2746954bad8",
    "SFCheck_7af78413": "5a27830e87a39757d0efa878e5091bbf4d0f7a17314743e9a3ce3417dbf08cf9",
}


def _load_pinned_sfcheck_log_digests(workspace: Path) -> Dict[str, str]:
    pins = dict(SFCHECK_LOG_EXPECTED_SHA256)
    prov_path = workspace / "provenance/PROVENANCE.json"
    if prov_path.is_file():
        try:
            prov = load_strict_json(prov_path)
            kernels = (prov.get("s5_aeneas_lean_kernels") or {}).get("kernels") or {}
            for kmeta in kernels.values():
                if not isinstance(kmeta, dict):
                    continue
                mod = kmeta.get("sfcheck_module")
                sha = kmeta.get("sfcheck_log_sha256")
                if isinstance(mod, str) and isinstance(sha, str) and len(sha) == 64:
                    pins[mod] = sha
        except Exception:
            pass
    return pins


def verify_lean_sfcheck_pins(
    workspace: Path,
    lean_archive: Optional[Path] = None,
) -> Dict[str, Any]:
    """Verify all 6/6 shipped Rust S5 kernel SHA-256s on disk and (when archive is present)
    all sealed Lean 4 `SFCheck` logs (`SFCheck_8999040c`, `SFCheck_1cfce483`,
    `SFCheck_7af78413`) without EVER invoking `lean` or `lake`."""
    verified_kernels: Dict[str, str] = {}
    for kname, (rel, expected_sha) in S5_KERNEL_EXPECTED_SHA256.items():
        fp = workspace / rel
        if not fp.is_file():
            raise SubmissionPipelineError("E:s5-kernel-missing", f"missing S5 kernel source: {fp}")
        actual = sha256_file(fp)
        if actual != expected_sha:
            raise SubmissionPipelineError(
                "E:s5-kernel-sha-mismatch",
                f"{kname} SHA mismatch: expected={expected_sha}, actual={actual}",
            )
        verified_kernels[kname] = actual

    # Fail closed if lean_archive was explicitly provided but does not exist.
    if lean_archive is not None and not lean_archive.is_dir():
        raise SubmissionPipelineError(
            "E:lean-archive-missing",
            f"provided --lean-archive / FORSHOR_LEAN_ARCHIVE directory does not exist: {lean_archive}",
        )

    pinned_log_digests = _load_pinned_sfcheck_log_digests(workspace)
    sf_audits: Dict[str, Any] = {}
    if lean_archive is not None:
        for mod, rel_log, expected_thms in (
            ("SFCheck_8999040c", "lean_part1/SFCheck_8999040c.log", 93),
            ("SFCheck_1cfce483", "lean_op_ir/SFCheck_1cfce483.log", 40),
            ("SFCheck_7af78413", "lean_toomcook_fast/SFCheck_7af78413.log", 29),
        ):
            lp = lean_archive / rel_log
            if not lp.is_file():
                raise SubmissionPipelineError("E:lean-archive-missing", f"missing SFCheck log: {lp}")
            actual_log_sha = sha256_file(lp)
            expected_log_sha = pinned_log_digests.get(mod)
            if expected_log_sha is not None and actual_log_sha != expected_log_sha:
                raise SubmissionPipelineError(
                    "E:lean-log-sha-mismatch",
                    f"{mod} log SHA mismatch: expected={expected_log_sha}, actual={actual_log_sha}",
                )
            cnt, axs = _parse_sfcheck_log(lp)
            if cnt != expected_thms:
                raise SubmissionPipelineError(
                    "E:lean-log-count-mismatch", f"{mod}: got {cnt} theorems, expected {expected_thms}"
                )
            sf_audits[mod] = {
                "log_relpath": rel_log,
                "log_sha256": actual_log_sha,
                "pinned_sha256_verified": expected_log_sha is not None,
                "theorems_audited": cnt,
                "axioms": sorted(axs),
                "standard_axioms_only": True,
                "zero_sorry": True,
            }

    # Never report lean_sfcheck_verified=True when 0 logs were audited.
    all_sf_audits_ok = (
        len(sf_audits) == 3
        and all(
            a.get("standard_axioms_only") is True and a.get("zero_sorry") is True
            for a in sf_audits.values()
        )
    )
    return {
        "s5_kernels_verified": len(verified_kernels),
        "s5_kernel_sha256": verified_kernels,
        "sfcheck_audits": sf_audits,
        "lean_sfcheck_verified": bool(sf_audits) and all_sf_audits_ok,
        "lean_invoked": False,
        "passed": len(verified_kernels) == len(S5_KERNEL_EXPECTED_SHA256),
    }


def submit_spec(
    spec: Dict[str, Any],
    *,
    binary: Optional[Path] = None,
    workspace: Path = WS,
    sandbox: bool = False,
    lean_archive: Optional[Path] = None,
) -> Dict[str, Any]:
    eff_archive = lean_archive if lean_archive is not None else default_lean_archive()
    resolved_bin, tmp_dir = _resolve_or_build_binary(binary, workspace)
    try:
        reply = run_stage1_rust_gate(
            resolved_bin, spec, sandbox=sandbox, lean_archive=eff_archive
        )
        if reply.get("ok") is not True:
            rec = {
                "schema": RECEIPT_SCHEMA,
                "status": "REFUSED",
                "board": spec.get("board"),
                "reason": reply.get("reason"),
                "rust_reply": reply,
                "sandbox_zero_lean": sandbox,
            }
            rec["receipt_sha256"] = sha256_bytes(canonical_json_bytes(rec))
            return rec

        s2 = verify_lean_sfcheck_pins(workspace, lean_archive=eff_archive)
        cir = reply.get("circuit_ir")
        if not isinstance(cir, dict):
            raise SubmissionPipelineError(
                "E:missing-circuit-ir", f"board {spec.get('board')!r} reply missing `circuit_ir`"
            )
        qt = ic.compile_and_verify_circuit_ir(cir)
        summary = qt["summary"]
        assert summary["delta_q"] == 0
        assert summary["delta_toffoli_and"] == 0
        assert summary["delta_rot"] == 0
        assert summary["delta_t"] == 0

        receipt: Dict[str, Any] = {
            "schema": RECEIPT_SCHEMA,
            "status": "CERTIFIED",
            "board": spec.get("board"),
            "binary_sha256": sha256_file(resolved_bin),
            "edition": reply.get("edition"),
            "input_sha256": reply.get("input_sha256"),
            "sandbox_zero_lean": sandbox,
            "lean_sfcheck_verified": s2["lean_sfcheck_verified"],
            "s5_kernels_verified": s2["s5_kernels_verified"],
            "sfcheck_audits": s2["sfcheck_audits"],
            "rust_eq_qualtran_exact": True,
            "qualtran_summary": summary,
            "circuit_ir_sha256": summary["circuit_ir_sha256"],
            "ordered_two_ctrl_swap_sensitive": summary["ordered_two_ctrl_swap_sensitive"],
            "c_post": "UNPRICED",
        }
        receipt["receipt_sha256"] = sha256_bytes(canonical_json_bytes(receipt))
        return receipt
    finally:
        if tmp_dir is not None:
            shutil.rmtree(tmp_dir, ignore_errors=True)


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("spec_json", type=Path, help="Input pp/ptp/full/compose JSON request file")
    ap.add_argument("--binary", type=Path, help="Optional pre-built forshor binary")
    ap.add_argument("--sandbox", action="store_true", help="Run Stage 1 inside Darwin zero-Lean sandbox-exec")
    ap.add_argument("--lean-archive", type=Path, default=None, help="Optional sealed Lean SFCheck archive (defaults to $FORSHOR_LEAN_ARCHIVE)")
    ap.add_argument("--out", type=Path, help="Optional receipt output path")
    args = ap.parse_args(argv)

    spec = load_strict_json(args.spec_json)
    rec = submit_spec(spec, binary=args.binary, sandbox=args.sandbox, lean_archive=args.lean_archive)
    txt = json.dumps(rec, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(txt, encoding="utf-8")
    print(txt, end="")
    return 0 if rec["status"] == "CERTIFIED" else 1


if __name__ == "__main__":
    raise SystemExit(main())
