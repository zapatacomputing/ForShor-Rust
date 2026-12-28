"""Standalone Verus proof-mutation harness for `forshor-kernel-merged-window`."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

CRATE_NAME = "forshor_kernel_merged_window"

MUTANTS: list[tuple[str, str, str]] = [
    (
        "mw-cl05-drop-meas-under-ctrl",
        "if coherent_ctx && m == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP {\n            return LIVENESS_ERR_MEASURE_UNDER_CONTROL;\n        }",
        "if false && coherent_ctx && m == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP {\n            return LIVENESS_ERR_MEASURE_UNDER_CONTROL;\n        }",
    ),
    (
        "mw-cl05-drop-adj-ctx",
        "let coherent_ctx: bool = under_coherent_control || under_adjoint;",
        "let coherent_ctx: bool = under_coherent_control;",
    ),
    (
        "mw-cl06-drop-reg-id-zero",
        "if r < 1u64 || r > max_register_id {\n            return LIVENESS_ERR_REG_ID_RANGE;\n        }",
        "if r > max_register_id {\n            return LIVENESS_ERR_REG_ID_RANGE;\n        }",
    ),
    (
        "mw-cl06-drop-slice-reg-max",
        "if sr < 1u64 || sr > max_register_id {\n            return LIVENESS_ERR_REG_ID_RANGE;\n        }",
        "if sr < 1u64 {\n            return LIVENESS_ERR_REG_ID_RANGE;\n        }",
    ),
    (
        "mw-cl06-drop-current-alias",
        "if sreg == step_target_regs[s] {\n                proof {",
        "if false && sreg == step_target_regs[s] {\n                proof {",
    ),
    (
        "mw-cl06-drop-prior-alias",
        "if sreg == step_target_regs[p] {\n                    proof {",
        "if false && sreg == step_target_regs[p] {\n                    proof {",
    ),
    (
        "mw-cl06-drop-dirty-reuse",
        "if !clean_before {\n                return LIVENESS_ERR_DIRTY_REUSE;\n            }",
        "if false && !clean_before {\n                return LIVENESS_ERR_DIRTY_REUSE;\n            }",
    ),
    (
        "mw-cl06-drop-dirty-final-ctrl",
        "if !clean_end {\n                return LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL;\n            }",
        "if false && !clean_end {\n                return LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL;\n            }",
    ),
    (
        "mw-part-drop-overlap",
        "if !(hi_a <= lo_b || hi_b <= lo_a) {",
        "if false && !(hi_a <= lo_b || hi_b <= lo_a) {",
    ),
    (
        "mw-part-drop-uncovered",
        "if sum_bits != (total_bits as u128) {\n        return PARTITION_ERR_UNCOVERED;\n    }",
        "if false && sum_bits != (total_bits as u128) {\n        return PARTITION_ERR_UNCOVERED;\n    }",
    ),
    (
        "mw-b6-drop-bad-tail",
        "if offset_bits < 1u64 || offset_bits > w_trim || w_trim > MAX_TRIM_BITS || bad_tail_count != 0u64 {",
        "if offset_bits < 1u64 || offset_bits > w_trim || w_trim > MAX_TRIM_BITS {",
    ),
    (
        "mw-b6-wrong-t-formula",
        "let delta_t: u64 = 4u64 * w_trim + 8u64;",
        "let delta_t: u64 = 4u64 * w_trim + 4u64;",
    ),
]


def resolve_verus_env() -> tuple[str, dict[str, str]]:
    env = dict(os.environ)
    home = Path.home()
    verus_bin = env.get("VERUS_BIN")
    if not verus_bin:
        cand = home / ".local" / "verus-x86-linux" / "verus"
        if cand.exists():
            verus_bin = str(cand)
        else:
            verus_bin = shutil.which("verus") or ""
    if not verus_bin or not Path(verus_bin).exists():
        raise FileNotFoundError("verus binary not found; set VERUS_BIN")
    verus_dir = Path(verus_bin).resolve().parent
    env.setdefault("VERUS_Z3_PATH", str(verus_dir / "z3"))
    env.setdefault("RUSTUP_HOME", str(home / ".rustup"))
    env.setdefault("RUSTUP_TOOLCHAIN", "1.100.1-x86_64-unknown-linux-gnu")
    local_bin = str(home / ".local" / "bin")
    env["PATH"] = f"{local_bin}:{env.get('PATH', '')}"
    return verus_bin, env


def run_verus(verus_bin: str, env: dict[str, str], src: Path, out_dir: Path) -> subprocess.CompletedProcess[bytes]:
    cmd = [
        verus_bin,
        "--no-cheating",
        "-V",
        "spinoff-all",
        "--crate-type=lib",
        f"--crate-name={CRATE_NAME}",
        "--out-dir",
        str(out_dir),
        str(src),
    ]
    return subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)


def main() -> int:
    verus_bin, env = resolve_verus_env()
    src_path = Path(__file__).resolve().parent / "src" / "lib.rs"
    src_text = src_path.read_text(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="verus_mut_mw_") as tmp:
        tmp_dir = Path(tmp)
        clean_proc = run_verus(verus_bin, env, src_path, tmp_dir)
        clean_out = clean_proc.stdout.decode("utf-8", errors="replace")
        if clean_proc.returncode != 0:
            print("CLEAN VERUS FAILED:\n" + clean_out, file=sys.stderr)
            return 1
        if "warning:" in clean_out:
            print("CLEAN VERUS HAD WARNINGS:\n" + clean_out, file=sys.stderr)
            return 1
        m = re.search(r"verification results:: (\d+) verified, 0 errors", clean_out)
        if not m:
            print("CLEAN VERUS OUTPUT UNEXPECTED:\n" + clean_out, file=sys.stderr)
            return 1
        verified_count = int(m.group(1))
        print(f"[CLEAN PASS] {CRATE_NAME}: {verified_count} verified, 0 errors, 0 warnings")

        jobs: list[tuple[str, Path]] = []
        for label, old_s, new_s in MUTANTS:
            cnt = src_text.count(old_s)
            if cnt != 1:
                print(f"MUTANT ANCHOR ERROR ({label}): count={cnt}", file=sys.stderr)
                return 1
            mfile = tmp_dir / f"_mut_{label}.rs"
            mfile.write_text(src_text.replace(old_s, new_s), encoding="utf-8")
            jobs.append((label, mfile))

        def _check(job: tuple[str, Path]) -> tuple[str, bool, str]:
            label, mfile = job
            mdir = tmp_dir / f"out_{label}"
            mdir.mkdir(exist_ok=True)
            proc = run_verus(verus_bin, env, mfile, mdir)
            out = proc.stdout.decode("utf-8", errors="replace")
            killed = proc.returncode != 0 and bool(
                re.search(r"verification results:: \d+ verified, [1-9]\d* errors", out)
            )
            return label, killed, out

        survivors: list[str] = []
        with ThreadPoolExecutor(max_workers=4) as pool:
            for label, killed, out in pool.map(_check, jobs):
                status = "KILLED" if killed else "SURVIVED"
                print(f"  [{status}] {label}")
                if not killed:
                    survivors.append(label)
                    print(out, file=sys.stderr)

        total = len(MUTANTS)
        killed_n = total - len(survivors)
        print(f"[MUTANTS] {CRATE_NAME}: {killed_n}/{total} killed ({len(survivors)} survivors)")
        return 0 if not survivors else 1


if __name__ == "__main__":
    raise SystemExit(main())
