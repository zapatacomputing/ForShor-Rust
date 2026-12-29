"""Standalone Verus proof-mutation harness for `forshor-kernel-mb-linear-qft`."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

CRATE_NAME = "forshor_kernel_mb_linear_qft"

MUTANTS: list[tuple[str, str, str]] = [
    (
        "q2-nc1-drop-causal-depth",
        "if reads_record_up_to > available_meas_depth {\n        return MB_QFT_ERR_CAUSALITY;\n    }",
        "if false && reads_record_up_to > available_meas_depth {\n        return MB_QFT_ERR_CAUSALITY;\n    }",
    ),
    (
        "q2-nc1-drop-par-block",
        "if in_par_block {\n        return MB_QFT_ERR_CAUSALITY;\n    }",
        "if false && in_par_block {\n        return MB_QFT_ERR_CAUSALITY;\n    }",
    ),
    (
        "q2-nc2-drop-coherent-ctrl",
        "if under_coherent_control {\n        return MB_QFT_ERR_UNDER_COHERENT_CONTROL;\n    }",
        "if false && under_coherent_control {\n        return MB_QFT_ERR_UNDER_COHERENT_CONTROL;\n    }",
    ),
    (
        "q2-nc3-drop-adjoint-ban",
        "if requires_adjoint {\n        return MB_QFT_ERR_ADJOINT_OF_MEASUREMENT;\n    }",
        "if false && requires_adjoint {\n        return MB_QFT_ERR_ADJOINT_OF_MEASUREMENT;\n    }",
    ),
    (
        "q2-nc4-drop-fresh-rng",
        "if !fresh_rng {\n            return MB_QFT_ERR_SEED_NOT_FRESH;\n        }",
        "if false && !fresh_rng {\n            return MB_QFT_ERR_SEED_NOT_FRESH;\n        }",
    ),
    (
        "q2-nc4-drop-rng-stream-id",
        "if rng_stream_id == 0u64 {\n            return MB_QFT_ERR_SEED_NOT_FRESH;\n        }",
        "if false && rng_stream_id == 0u64 {\n            return MB_QFT_ERR_SEED_NOT_FRESH;\n        }",
    ),
    (
        "q2-nc5-drop-m-mod4",
        "if m < 4u64 || m > MAX_MB_QFT_M || m % 4u64 != 0u64 {\n            return None;\n        }",
        "if m < 4u64 || m > MAX_MB_QFT_M {\n            return None;\n        }",
    ),
    (
        "q2-nc5-drop-w0-upper",
        "if w_0 < 1u64 || w_0 > p {\n        return None;\n    }",
        "if w_0 < 1u64 {\n        return None;\n    }",
    ),
    (
        "q2-nc5-drop-alpha-lt-tau",
        "if !mb_qft_lemma42_transition_ok(w_0, p, tau_num, tau_den) {\n            return MB_QFT_ERR_PARAM_RANGE;\n        }",
        "if false && !mb_qft_lemma42_transition_ok(w_0, p, tau_num, tau_den) {\n            return MB_QFT_ERR_PARAM_RANGE;\n        }",
    ),
    (
        "q2-nc5-drop-eps-budget",
        "if lhs_err > rhs_bud {\n        return MB_QFT_ERR_ERROR_BUDGET_EXCEEDED;\n    }",
        "if false && lhs_err > rhs_bud {\n        return MB_QFT_ERR_ERROR_BUDGET_EXCEEDED;\n    }",
    ),
    (
        "q2-nc6-promote-ztkgg26-s3",
        "    if compilation_mode == COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL {\n        return claimed_rank <= 2u8;\n    }",
        "    if compilation_mode == COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL {\n        return claimed_rank <= 3u8;\n    }",
    ),
    (
        "q2-nc6-promote-asymptotic-crt23-s3",
        "    if mode == MODE_BREEDING_FACTORY && !explicit_expander_verified {\n        return claimed_rank <= 2u8;\n    }",
        "    if mode == MODE_BREEDING_FACTORY && !explicit_expander_verified {\n        return claimed_rank <= 3u8;\n    }",
    ),
    (
        "q2-qlive-modeb-wrong-coeff",
        "let bank_q: u64 = if double_buffered {\n            12u64 * mb\n        } else {\n            6u64 * mb\n        };",
        "let bank_q: u64 = if double_buffered {\n            12u64 * mb\n        } else {\n            3u64 * mb\n        };",
    ),
    (
        "q2-ntof-breeding-drop-4md",
        "3u128 * m128 + 4u128 * m128 * d128",
        "3u128 * m128",
    ),
    (
        "q2-trunc-drop-4pi-factor",
        "let four_pi: u128 = 4u128 * PI_HI_NUM;",
        "let four_pi: u128 = 2u128 * PI_HI_NUM;",
    ),
    (
        "q2-tvd-drop-half",
        "let tvd_den: u128 = 2u128 * scale_den;",
        "let tvd_den: u128 = scale_den;",
    ),
    (
        "q2-drop-decoder-item",
        "    let sum1: u128 = match checked_add_u128(trunc_scaled, fact_scaled) {",
        "    let sum1: u128 = match checked_add_u128(trunc_scaled, 0u128) {",
    ),
    (
        "q2-alpha-le-tau",
        "    if lhs < rhs {",
        "    if lhs <= rhs {",
    ),
    (
        "q2-per-site-ceil-expected-t",
        "    let t_ceil: u128 = ceil_div_u128(total_num, t_den);",
        "    let t_ceil: u128 = ceil_div_u128(site_t_num, t_den) * (n_sites as u128);",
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

    with tempfile.TemporaryDirectory(prefix="verus_mut_mb_qft_") as tmp:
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
