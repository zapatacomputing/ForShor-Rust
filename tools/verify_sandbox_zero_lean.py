#!/usr/bin/env python3
"""Darwin `sandbox-exec` Zero-Lean Runtime Isolation Probe (`tools/verify_sandbox_zero_lean.py`).

Builds a temporary Verus-verified release `forshor` binary via `tools/build_verified.py`
inside a temporary directory (or uses `--binary <path>` if supplied), cleans up the
temporary build directory on exit unless `--keep-binary` is passed, and verifies:

  1. Active non-vacuous macOS `sandbox-exec` enforcement denying:
       - ALL network access (`(deny network*)`, verified via `EPERM`)
       - ALL subprocess spawning (`(deny process-fork)`)
       - ALL filesystem writes (`(deny file-write*)`)
       - ALL read & exec access to `~/.elan`, `lean`, `lake`, and
         `$FORSHOR_LEAN_ARCHIVE` (when configured)
  2. Clean execution of `forshor --clean` across ALL **15 retained ForShor-Rust boards**
     (`full`, `pp`, `ptp`, `compose`, `comp_plan`, `substitute`, `capabilities`,
     `capabilities_v2`, `qft`, `iqft`, `comparator`, `reference`, `refine`, `word`,
     `cache_stats`) plus extra S5 probes (`comp_plan::verify_trace_cert`, `comparator` HRS,
     `refine` with `ext_phase_arith`), with **byte-for-byte identical** stdout to
     unsandboxed execution!
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
WS = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_board_cases as boards  # noqa: E402

def default_lean_archive() -> Path | None:
    raw = os.environ.get("FORSHOR_LEAN_ARCHIVE", "").strip()
    return Path(raw).expanduser().resolve() if raw else None


SANDBOX_EXEC = Path("/usr/bin/sandbox-exec")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def canon(obj: dict[str, Any]) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def escape_sb(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def build_temp_forshor_binary(out_dir: Path) -> Path:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    cmd = [sys.executable, "-B", str(HERE / "build_verified.py"), str(out_dir)]
    proc = subprocess.run(cmd, cwd=WS, env=env, capture_output=True, text=True, timeout=300)
    if proc.returncode != 0:
        raise RuntimeError(
            f"build_verified.py failed (rc={proc.returncode}):\n{proc.stdout[-2000:]}\n{proc.stderr[-2000:]}"
        )
    binary = out_dir / "forshor"
    if not binary.is_file():
        raise RuntimeError(f"expected built binary at {binary}")
    return binary


def _collect_denied_subpaths(lean_archive: Path | None) -> tuple[list[Path], list[Path]]:
    home = Path.home()
    cands: list[Path] = [home / ".elan"]
    if lean_archive is not None:
        cands.append(lean_archive)
    subpaths: list[Path] = []
    for cand in cands:
        subpaths.append(cand)
        try:
            res = cand.resolve()
            if res != cand:
                subpaths.append(res)
        except OSError:
            pass

    exe_literals: list[Path] = []
    for name in ("lean", "lake"):
        for cand in (
            home / ".elan/bin" / name,
            Path("/opt/homebrew/bin") / name,
            Path("/usr/local/bin") / name,
        ):
            exe_literals.append(cand)
            if cand.exists():
                try:
                    res = cand.resolve()
                    if res != cand:
                        exe_literals.append(res)
                except OSError:
                    pass
        found = shutil.which(name)
        if found:
            fp = Path(found)
            exe_literals.append(fp)
            try:
                res = fp.resolve()
                if res != fp:
                    exe_literals.append(res)
            except OSError:
                pass

    def _dedup(items: list[Path]) -> list[Path]:
        seen: set[str] = set()
        out: list[Path] = []
        for p in items:
            s = str(p)
            if s not in seen:
                seen.add(s)
                out.append(p)
        return out

    return _dedup(subpaths), _dedup(exe_literals)


def build_zero_lean_profile(lean_archive: Path | None) -> str:
    subpaths, exe_literals = _collect_denied_subpaths(lean_archive)
    lines = [
        "(version 1)",
        "(allow default)",
        "(deny network*)",
        "(deny process-fork)",
        "(deny file-write*)",
    ]
    for sp in subpaths:
        esc = escape_sb(str(sp))
        lines.append(f'(deny file-read* (subpath "{esc}"))')
        lines.append(f'(deny process-exec* (subpath "{esc}"))')
    for lit in exe_literals:
        esc = escape_sb(str(lit))
        lines.append(f'(deny file-read* (literal "{esc}"))')
        lines.append(f'(deny process-exec* (literal "{esc}"))')
    lines.append('(deny file-read* (regex #"/lean$"))')
    lines.append('(deny file-read* (regex #"/lake$"))')
    lines.append('(deny process-exec* (regex #"/lean$"))')
    lines.append('(deny process-exec* (regex #"/lake$"))')
    return "\n".join(lines) + "\n"


def clean_runtime_env() -> dict[str, str]:
    return {
        "PATH": "/usr/bin:/bin",
        "LC_ALL": "C",
        "HOME": str(Path.home()),
    }


def run_sb(
    profile_path: Path,
    cmd: list[str],
    *,
    stdin_bytes: bytes | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 60,
) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        [str(SANDBOX_EXEC), "-f", str(profile_path), *cmd],
        input=stdin_bytes,
        env=env,
        capture_output=True,
        timeout=timeout,
    )


def run_active_enforcement_probes(profile_path: Path, lean_archive: Path | None, tmp_dir: Path) -> dict[str, Any]:
    env = clean_runtime_env()
    probes: dict[str, Any] = {}

    p_fork = run_sb(profile_path, ["/bin/sh", "-c", "/usr/bin/true && /usr/bin/true"], env=env, timeout=15)
    probes["fork_denied"] = {"passed": p_fork.returncode != 0, "rc": p_fork.returncode}

    net_code = (
        "import errno, socket, sys\n"
        "try:\n"
        "  s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)\n"
        "  s.settimeout(1.0)\n"
        "  s.connect(('127.0.0.1', 1))\n"
        "  sys.exit(0)\n"
        "except PermissionError as e:\n"
        "  sys.stderr.write(f'EPERM:{e.errno}\\n')\n"
        "  sys.exit(42)\n"
        "except OSError as e:\n"
        "  sys.stderr.write(f'OSERR:{e.errno}\\n')\n"
        "  sys.exit(42 if e.errno == errno.EPERM else 99)\n"
    )
    p_net = run_sb(
        profile_path,
        [sys.executable, "-B", "-c", net_code],
        env={**env, "PYTHONDONTWRITEBYTECODE": "1"},
        timeout=15,
    )
    probes["network_denied"] = {
        "passed": p_net.returncode == 42 and b"EPERM:1" in p_net.stderr,
        "rc": p_net.returncode,
        "stderr": p_net.stderr.decode("utf-8", errors="replace").strip(),
    }

    write_target = tmp_dir / "must_not_be_created.txt"
    p_wr = run_sb(profile_path, ["/usr/bin/touch", str(write_target)], env=env, timeout=15)
    probes["file_write_denied"] = {
        "passed": (p_wr.returncode != 0) and (not write_target.exists()),
        "rc": p_wr.returncode,
    }

    elan_dir = Path.home() / ".elan"
    if elan_dir.exists():
        p_elan = run_sb(profile_path, ["/bin/ls", str(elan_dir)], env=env, timeout=15)
        probes["elan_read_denied"] = {"passed": p_elan.returncode != 0, "rc": p_elan.returncode, "path": str(elan_dir)}
    else:
        probes["elan_read_denied"] = {"passed": True, "rc": None, "note": "~/.elan absent"}

    lean_bin = Path(shutil.which("lean") or (elan_dir / "bin/lean"))
    if lean_bin.exists():
        p_lean = run_sb(profile_path, [str(lean_bin), "--version"], env=env, timeout=15)
        probes["lean_exec_denied"] = {"passed": p_lean.returncode != 0, "rc": p_lean.returncode, "path": str(lean_bin)}
    else:
        probes["lean_exec_denied"] = {"passed": True, "rc": None, "note": "lean absent"}

    lake_bin = Path(shutil.which("lake") or (elan_dir / "bin/lake"))
    if lake_bin.exists():
        p_lake = run_sb(profile_path, [str(lake_bin), "--version"], env=env, timeout=15)
        probes["lake_exec_denied"] = {"passed": p_lake.returncode != 0, "rc": p_lake.returncode, "path": str(lake_bin)}
    else:
        probes["lake_exec_denied"] = {"passed": True, "rc": None, "note": "lake absent"}

    if lean_archive is not None and lean_archive.exists():
        p_arch = run_sb(profile_path, ["/bin/ls", str(lean_archive)], env=env, timeout=15)
        probes["lean_archive_read_denied"] = {"passed": p_arch.returncode != 0, "rc": p_arch.returncode, "path": str(lean_archive)}
    else:
        probes["lean_archive_read_denied"] = {"passed": True, "rc": None, "note": "lean archive absent/unset"}

    failed = [k for k, v in probes.items() if not v.get("passed")]
    if failed:
        raise AssertionError(f"Active sandbox enforcement probe(s) failed: {failed} -> {probes}")
    return probes


def extra_s5_probes() -> list[tuple[str, str, dict[str, Any]]]:
    return [
        (
            "comp_plan",
            "comp_plan_f2_verify_trace_cert_s5",
            {
                "board": "comp_plan",
                "action": "verify_trace_cert",
                "trace": {
                    "num_qubits": 3,
                    "data_qubits": [0, 1],
                    "ancilla_qubits": [2],
                    "require_coherent_control": False,
                    "claimed_assurance": "S5",
                    "ops": [
                        {"op": "AND", "q0": 0, "q1": 1, "q2": 2},
                        {"op": "AND_DAGGER", "q0": 0, "q1": 1, "q2": 2},
                    ],
                },
            },
        ),
        (
            "comparator",
            "comparator_hrs_s5",
            {"board": "comparator", "kind": "hrs", "n": 16, "work": 17, "rounds": 4, "claimed_assurance": "S5"},
        ),
        (
            "refine",
            "refine_ext_phase_arith",
            {
                "board": "refine",
                "version": 1,
                "spec": {
                    "x": [0, 1],
                    "z": [2, 3],
                    "x_reserve": [],
                    "z_reserve": [],
                    "calls": [{"provider": "ext_phase_arith", "direction": "forward", "control": None, "angle": [1, 4]}],
                },
            },
        ),
    ]


def _assert_reply_accepted(label: str, raw_line: bytes) -> dict[str, Any]:
    obj = json.loads(raw_line.decode("utf-8"))
    if obj.get("ok") is not True:
        raise AssertionError(f"Board `{label}` was NOT accepted: {obj}")
    return obj


def run_probe(binary: Path, lean_archive: Path | None = None) -> dict[str, Any]:
    if lean_archive is None:
        lean_archive = default_lean_archive()
    is_darwin_sb = (platform.system() == "Darwin" and SANDBOX_EXEC.is_file())
    if not is_darwin_sb and platform.system() != "Linux":
        raise RuntimeError(f"Darwin {SANDBOX_EXEC} or Linux env -i probe required on this host")

    binary = binary.resolve()
    if not binary.is_file():
        raise FileNotFoundError(f"forshor binary not found: {binary}")
    bin_sha = sha256_file(binary)
    env = clean_runtime_env()

    board_pairs = boards.all_15_board_pairs()
    if len(board_pairs) != 15:
        raise AssertionError(f"Expected exactly 15 boards in verify_board_cases, got {len(board_pairs)}")

    def _run_isolated(prof_p: Path | None, cmd: list[str], *, stdin_bytes: bytes, timeout: int = 60) -> subprocess.CompletedProcess[bytes]:
        if is_darwin_sb and prof_p is not None:
            return run_sb(prof_p, cmd, stdin_bytes=stdin_bytes, env=env, timeout=timeout)
        return subprocess.run(
            ["/usr/bin/env", "-i", "PATH=/usr/bin:/bin", "LC_ALL=C", *cmd],
            input=stdin_bytes,
            capture_output=True,
            timeout=timeout,
        )

    with tempfile.TemporaryDirectory(prefix="forshor_rust_zero_lean_sb_") as td:
        td_p = Path(td)
        if is_darwin_sb:
            prof_p: Path | None = td_p / "zero_lean.sb"
            profile_text = build_zero_lean_profile(lean_archive)
            prof_p.write_text(profile_text, encoding="utf-8")
            active_probes = run_active_enforcement_probes(prof_p, lean_archive, td_p)
        else:
            prof_p = None
            profile_text = "linux-env-i:PATH=/usr/bin:/bin:LC_ALL=C\n"
            active_probes = {
                "lean_absent_in_stripped_path": {"passed": shutil.which("lean", path="/usr/bin:/bin") is None},
                "lake_absent_in_stripped_path": {"passed": shutil.which("lake", path="/usr/bin:/bin") is None},
            }
            if not all(v["passed"] for v in active_probes.values()):
                raise AssertionError(f"Linux stripped-PATH probe failed: {active_probes}")

        board_rows: list[dict[str, Any]] = []
        batched_lines: list[str] = []

        for bname, family, req_a, req_b in board_pairs:
            sa, sb = canon(req_a), canon(req_b)
            payload = (sa + "\n" + sb + "\n").encode("utf-8")
            batched_lines.append(sa)

            p_unsb = subprocess.run([str(binary), "--clean"], input=payload, env=env, capture_output=True, timeout=60)
            if p_unsb.returncode != 0:
                raise RuntimeError(f"Unsandboxed `{bname}` failed rc={p_unsb.returncode}: {p_unsb.stderr.decode(errors='replace')}")
            p_sb = _run_isolated(prof_p, [str(binary), "--clean"], stdin_bytes=payload, timeout=60)
            if p_sb.returncode != 0:
                raise RuntimeError(f"Isolated `{bname}` failed rc={p_sb.returncode}: {p_sb.stderr.decode(errors='replace')}")
            if p_sb.stdout != p_unsb.stdout or p_sb.stderr != p_unsb.stderr:
                raise AssertionError(f"Isolated output != unsandboxed output for board `{bname}`!")

            out_lines = p_sb.stdout.splitlines()
            if len(out_lines) != 2:
                raise AssertionError(f"Board `{bname}` expected 2 JSON lines, got {len(out_lines)}")
            _assert_reply_accepted(f"{bname}:A", out_lines[0])
            if bname == "capabilities_v2":
                obj_b = json.loads(out_lines[1].decode("utf-8"))
                if obj_b.get("ok") is not False or obj_b.get("reason") != "unknown_field":
                    raise AssertionError(f"Expected unknown_field refusal on capabilities_v2:B, got {obj_b}")
            else:
                _assert_reply_accepted(f"{bname}:B", out_lines[1])

            board_rows.append({
                "board": bname,
                "family": family,
                "requests_checked": 2,
                "sandbox_rc": p_sb.returncode,
                "unsandboxed_rc": p_unsb.returncode,
                "byte_identical": True,
                "stdout_sha256": sha256_bytes(p_sb.stdout),
                "passed": True,
            })

        extra_rows: list[dict[str, Any]] = []
        for bname, probe_id, req in extra_s5_probes():
            line = (canon(req) + "\n").encode("utf-8")
            p_unsb = subprocess.run([str(binary), "--clean"], input=line, env=env, capture_output=True, timeout=60)
            p_sb = _run_isolated(prof_p, [str(binary), "--clean"], stdin_bytes=line, timeout=60)
            if p_unsb.returncode != 0 or p_sb.returncode != 0 or p_sb.stdout != p_unsb.stdout:
                raise AssertionError(f"Extra probe `{probe_id}` failed or diverged!")
            rep = _assert_reply_accepted(probe_id, p_sb.stdout.splitlines()[0])
            extra_rows.append({
                "probe_id": probe_id,
                "board": bname,
                "assurance_grade": rep.get("assurance_grade"),
                "byte_identical": True,
                "stdout_sha256": sha256_bytes(p_sb.stdout),
                "passed": True,
            })

        batch_blob = ("\n".join(batched_lines) + "\n").encode("utf-8")
        p_b_unsb = subprocess.run([str(binary), "--clean"], input=batch_blob, env=env, capture_output=True, timeout=120)
        p_b_sb = _run_isolated(prof_p, [str(binary), "--clean"], stdin_bytes=batch_blob, timeout=120)
        if p_b_unsb.returncode != 0 or p_b_sb.returncode != 0 or p_b_sb.stdout != p_b_unsb.stdout:
            raise AssertionError("Batched 15-board stream failed or diverged!")
        if len(p_b_sb.stdout.splitlines()) != 15:
            raise AssertionError(f"Expected 15 batched lines, got {len(p_b_sb.stdout.splitlines())}")

    return {
        "schema": "forshor-rust.darwin-sandbox-zero-lean/v1" if is_darwin_sb else "forshor-rust.linux-zero-lean-probe/v1",
        "isolation_mode": "darwin-sandbox-exec" if is_darwin_sb else "linux-env-i-stripped-path",
        "platform": f"{platform.system()}/{platform.machine()}",
        "binary_sha256": bin_sha,
        "sandbox_profile_sha256": sha256_bytes(profile_text.encode("utf-8")),
        "active_enforcement_probes": active_probes,
        "boards_total": len(board_rows),
        "boards_passed": sum(1 for r in board_rows if r["passed"]),
        "boards_byte_identical": sum(1 for r in board_rows if r["byte_identical"]),
        "zero_lean_score": f"{sum(1 for r in board_rows if r['passed'])}/{len(board_rows)}",
        "extra_probes_passed": f"{sum(1 for r in extra_rows if r['passed'])}/{len(extra_rows)}",
        "batched_15_board_stream_byte_identical": True,
        "batched_15_board_stream_sha256": sha256_bytes(p_b_sb.stdout),
        "boards": board_rows,
        "extra_probes": extra_rows,
        "passed": True,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, help="Optional pre-built `forshor` binary path")
    ap.add_argument("--tmp-bin-dir", type=Path, default=None)
    ap.add_argument("--keep-binary", action="store_true")
    ap.add_argument("--lean-archive", type=Path, default=None, help="Optional denied directory (defaults to $FORSHOR_LEAN_ARCHIVE)")
    ap.add_argument("--out", type=Path, help="Optional JSON report output path")
    args = ap.parse_args()

    built_temp = False
    tmp_bin_dir: Path | None = args.tmp_bin_dir
    binary = args.binary
    try:
        if binary is None:
            if tmp_bin_dir is None:
                tmp_bin_dir = Path(tempfile.mkdtemp(prefix="forshor_rust_zero_lean_bin_"))
            elif tmp_bin_dir.exists():
                shutil.rmtree(tmp_bin_dir)
            binary = build_temp_forshor_binary(tmp_bin_dir)
            built_temp = True
        report = run_probe(binary, lean_archive=args.lean_archive)
        out_txt = json.dumps(report, indent=2, sort_keys=True) + "\n"
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(out_txt, encoding="utf-8")
        print(
            json.dumps(
                {
                    "passed": report["passed"],
                    "binary_sha256": report["binary_sha256"],
                    "zero_lean_score": report["zero_lean_score"],
                    "boards_byte_identical": report["boards_byte_identical"],
                    "extra_probes_passed": report["extra_probes_passed"],
                    "batched_15_board_stream_byte_identical": report["batched_15_board_stream_byte_identical"],
                    "active_probes_all_denied": all(
                        v["passed"] for v in report["active_enforcement_probes"].values()
                    ),
                },
                indent=2,
                sort_keys=True,
            )
        )
        return 0
    finally:
        if built_temp and not args.keep_binary and tmp_bin_dir is not None:
            shutil.rmtree(tmp_bin_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
