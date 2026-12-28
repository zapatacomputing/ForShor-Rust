"""Standalone Verus proof-mutation harness for `forshor-kernel-anf-window`."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

CRATE_NAME = "forshor_kernel_anf_window"

MUTANTS: list[tuple[str, str, str]] = [
    (
        "anf-dag-allow-cycle",
        "if lhs >= idx_u64 || rhs >= idx_u64 {\n            return None;\n        }",
        "if lhs > idx_u64 || rhs >= idx_u64 {\n            return None;\n        }",
    ),
    (
        "anf-dag-allow-self-and",
        "if lhs == rhs {\n            return None;\n        }",
        "if false && lhs == rhs {\n            return None;\n        }",
    ),
    (
        "anf-dag-drop-node-id",
        "if node_id[idx] != idx_u64 {\n            return None;\n        }",
        "if false && node_id[idx] != idx_u64 {\n            return None;\n        }",
    ),
    (
        "anf-dag-drop-degree-bound",
        "let pop: u64 = popcount_u64(got_mask);\n        if pop > max_degree {\n            return None;\n        }",
        "let pop: u64 = popcount_u64(got_mask);\n        if false && pop > max_degree {\n            return None;\n        }",
    ),
    (
        "anf-enc-drop-norm-check",
        "    if from_cliff && to_cliff {\n        return COERCE_TIER_ZERO_FREE;\n    }\n    if has_normalizer {\n        COERCE_TIER_ONE_BILLED_NORM\n    } else {\n        COERCE_TIER_REFUSED\n    }",
        "    if from_cliff && to_cliff {\n        return COERCE_TIER_ZERO_FREE;\n    }\n    COERCE_TIER_ONE_BILLED_NORM",
    ),
    (
        "anf-cl10-alias-ancilla-to-and",
        "let total_and_pairs: u64 = if uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT {\n        2u64 * declared_and_nodes\n    } else if uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {\n        declared_and_nodes + f2_phase_fixup_ands\n    } else {\n        declared_and_nodes\n    };",
        "let total_and_pairs: u64 = if uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT {\n        2u64 * declared_clean_ancilla_peak\n    } else if uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {\n        declared_and_nodes + f2_phase_fixup_ands\n    } else {\n        declared_and_nodes\n    };",
    ),
    (
        "anf-cl10-max-instead-of-add",
        "let live_base: u64 = persistent_q + declared_clean_ancilla_peak;",
        "let live_base: u64 = if persistent_q > declared_clean_ancilla_peak { persistent_q } else { declared_clean_ancilla_peak };",
    ),
    (
        "anf-cl13-allow-mx-under-ctrl",
        "if coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {\n        return None;\n    }",
        "if false && coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {\n        return None;\n    }",
    ),
    (
        "anf-cl13-allow-clean-reset-under-ctrl",
        "if coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_CLEAN_RESET {\n        return None;\n    }",
        "if false && coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_CLEAN_RESET {\n        return None;\n    }",
    ),
    (
        "anf-tt-drop-mismatch",
        "if actual != expected_outputs[x as usize] {\n                    return false;\n                }",
        "if false && actual != expected_outputs[x as usize] {\n                    return false;\n                }",
    ),
    (
        "anf-cap-promote-unverified-s3",
        "    claimed_rank <= 2u8\n}",
        "    claimed_rank <= 3u8\n}",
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

    with tempfile.TemporaryDirectory(prefix="verus_mut_anf_") as tmp:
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
