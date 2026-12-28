#!/usr/bin/env python3
"""Standalone Verus proof-mutation suite for `forshor-kernel-synth-seven`."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

CRATE_NAME = "forshor_kernel_synth_seven"
DEFAULT_TOOLCHAIN = "1.100.1-x86_64-unknown-linux-gnu"

MUTANTS: list[tuple[str, str, str]] = [
    (
        "direct-allow-past-72",
        "    let cap: u64 = if table_profile == DIRECT_TABLE_EXT_72 {\n"
        "        MAX_DIRECT_EXT_72_BITS\n"
        "    } else if table_profile == DIRECT_TABLE_EXT_128 {",
        "    let cap: u64 = if table_profile == DIRECT_TABLE_EXT_72 {\n"
        "        MAX_DIRECT_EXT_128_BITS\n"
        "    } else if table_profile == DIRECT_TABLE_EXT_128 {",
    ),
    (
        "direct-allow-extrapolate",
        "    if k_bits > cap {\n        return ERR_DIRECT_PRECISION_EXCEEDED;\n    }",
        "    if false && k_bits > cap {\n        return ERR_DIRECT_PRECISION_EXCEEDED;\n    }",
    ),
    (
        "fallback-uncert-promote-s5",
        "    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {\n"
        "        return ERR_PRECISION_RANGE;\n"
        "    }\n"
        "    let max_a: u8 = if has_interval_certified_words { ASSURANCE_S5 } else { ASSURANCE_S2 };",
        "    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {\n"
        "        return ERR_PRECISION_RANGE;\n"
        "    }\n"
        "    let max_a: u8 = ASSURANCE_S5;",
    ),
    (
        "mixed-fallback-stale-rng",
        "    if !fresh_rng || rng_stream_id == 0u64 || deterministic_lane {\n"
        "        return ERR_SEED_NOT_FRESH;\n"
        "    }\n"
        "    if !diamond_half_error_billed {",
        "    if rng_stream_id == 0u64 || deterministic_lane {\n"
        "        return ERR_SEED_NOT_FRESH;\n"
        "    }\n"
        "    if !diamond_half_error_billed {",
    ),
    (
        "mixed-fallback-zero-stream",
        "    if !fresh_rng || rng_stream_id == 0u64 || deterministic_lane {\n"
        "        return ERR_SEED_NOT_FRESH;\n"
        "    }\n"
        "    if !diamond_half_error_billed {",
        "    if !fresh_rng || deterministic_lane {\n"
        "        return ERR_SEED_NOT_FRESH;\n"
        "    }\n"
        "    if !diamond_half_error_billed {",
    ),
    (
        "ross-selinger-promote-s5",
        "    if claimed_assurance > ASSURANCE_S4 {\n"
        "        return (ERR_ASSURANCE_PROMOTION, 0u128, 0u128);\n"
        "    }\n"
        "    let per_rot: u128 = 3u128 * (k_bits as u128) + (c_rs as u128);",
        "    if claimed_assurance > ASSURANCE_S5 {\n"
        "        return (ERR_ASSURANCE_PROMOTION, 0u128, 0u128);\n"
        "    }\n"
        "    let per_rot: u128 = 3u128 * (k_bits as u128) + (c_rs as u128);",
    ),
    (
        "constructive-4log10-wrong-const",
        "    let per_rot: u128 = 4u128 * (k_bits as u128) + 10u128;",
        "    let per_rot: u128 = 4u128 * (k_bits as u128) + 8u128;",
    ),
    (
        "cma-allow-w-gt-256",
        "    if w_bits < 1u64 || w_bits > MAX_CMA_W_BITS {\n"
        "        return ERR_CMA_WIDTH_EXCEEDED;\n"
        "    }",
        "    if w_bits < 1u64 || w_bits > 512u64 {\n"
        "        return ERR_CMA_WIDTH_EXCEEDED;\n"
        "    }",
    ),
    (
        "cma-drop-catalyst-disjoint",
        "    if !(data_hi <= cat_lo || cat_hi <= data_lo) {\n"
        "        return ERR_CMA_REGISTER_ALIAS;\n"
        "    }",
        "    if false && !(data_hi <= cat_lo || cat_hi <= data_lo) {\n"
        "        return ERR_CMA_REGISTER_ALIAS;\n"
        "    }",
    ),
    (
        "cma-drop-shift-headroom",
        "    if shift_bits > MAX_CMA_SHIFT_HEADROOM - w_bits {\n"
        "        return ERR_CMA_SHIFT_HEADROOM;\n"
        "    }",
        "    if false && shift_bits > MAX_CMA_SHIFT_HEADROOM - w_bits {\n"
        "        return ERR_CMA_SHIFT_HEADROOM;\n"
        "    }",
    ),
    (
        "b1-drop-quadratic-bound",
        "    if 2u64 * precision_bits < k_bits + 3u64 {\n"
        "        return ERR_B1_QUADRATIC_BOUND;\n"
        "    }",
        "    if 2u64 * precision_bits < k_bits {\n"
        "        return ERR_B1_QUADRATIC_BOUND;\n"
        "    }",
    ),
    (
        "b1-absorb-catalyst-q",
        "    let live_q: u64 = base_q + catalyst_bits;",
        "    let live_q: u64 = base_q;",
    ),
    (
        "b9-drop-minus-i-cancel",
        "    if sub_site_controlled && !has_s_dag_minus_i_cancel {\n"
        "        return ERR_GLOBAL_PHASE_MINUS_I;\n"
        "    }",
        "    if false && sub_site_controlled && !has_s_dag_minus_i_cancel {\n"
        "        return ERR_GLOBAL_PHASE_MINUS_I;\n"
        "    }",
    ),
    (
        "g1-role-allow-invalid-driver",
        "    if qft_role > QFT_ROLE_EXPONENT || aqft_driver > AQFT_DRIVER_ARITHMETIC_CT {\n"
        "        return ERR_ROLE_OR_DRIVER_INVALID;\n"
        "    }",
        "    if qft_role > QFT_ROLE_EXPONENT {\n"
        "        return ERR_ROLE_OR_DRIVER_INVALID;\n"
        "    }",
    ),
    (
        "g1-role-promote-rs-s5",
        "    } else if synth_mode == SYNTH_ROSS_SELINGER {\n"
        "        ASSURANCE_S4\n"
        "    } else if synth_mode == SYNTH_CONSTRUCTIVE_4LOG10 {\n"
        "        ASSURANCE_S5\n"
        "    } else if synth_mode == SYNTH_CATALYTIC_CMA {\n"
        "        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S4 }\n"
        "    } else {\n"
        "        ASSURANCE_S4\n"
        "    };",
        "    } else if synth_mode == SYNTH_ROSS_SELINGER {\n"
        "        ASSURANCE_S5\n"
        "    } else if synth_mode == SYNTH_CONSTRUCTIVE_4LOG10 {\n"
        "        ASSURANCE_S5\n"
        "    } else if synth_mode == SYNTH_CATALYTIC_CMA {\n"
        "        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S4 }\n"
        "    } else {\n"
        "        ASSURANCE_S4\n"
        "    };",
    ),
    (
        "g1-error-budget-drop-check",
        "    if lhs > rhs {\n        return (false, 0u128, 0u128);\n    }",
        "    if false && lhs > rhs {\n        return (false, 0u128, 0u128);\n    }",
    ),
]


def _resolve_tool_env() -> tuple[str, dict[str, str]]:
    verus_bin = (
        os.environ.get("VERUS_BIN")
        or shutil.which("verus")
        or str(Path.home() / ".local" / "verus-x86-linux" / "verus")
    )
    env = dict(os.environ)
    env.setdefault("VERUS_Z3_PATH", str(Path(verus_bin).parent / "z3"))
    env.setdefault("RUSTUP_HOME", str(Path.home() / ".rustup"))
    env.setdefault("RUSTUP_TOOLCHAIN", DEFAULT_TOOLCHAIN)
    local_bin = str(Path.home() / ".local" / "bin")
    env["PATH"] = f"{local_bin}:{env.get('PATH', '')}"
    return verus_bin, env


def _run_verus(verus_bin: str, env: dict[str, str], target_rs: Path) -> subprocess.CompletedProcess[bytes]:
    cmd = [
        verus_bin,
        "--no-cheating",
        "-V",
        "spinoff-all",
        f"--crate-name={CRATE_NAME}",
        "--crate-type=lib",
        str(target_rs),
    ]
    return subprocess.run(
        cmd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=180,
    )


def main() -> int:
    crate_dir = Path(__file__).resolve().parent
    src_path = crate_dir / "src" / "lib.rs"
    src_text = src_path.read_text(encoding="utf-8")
    verus_bin, env = _resolve_tool_env()

    t0 = time.monotonic()
    base = _run_verus(verus_bin, env, src_path)
    base_out = base.stdout.decode("utf-8", errors="replace")
    if base.returncode != 0 or not re.search(r"verification results:: \d+ verified, 0 errors", base_out):
        print(f"BASELINE FAILED (rc={base.returncode}):\n{base_out}", file=sys.stderr)
        return 1
    if re.search(r"^warning(\[|:)", base_out, flags=re.MULTILINE):
        print(f"BASELINE HAS WARNINGS:\n{base_out}", file=sys.stderr)
        return 1
    m_base = re.search(r"verification results:: (\d+) verified, 0 errors", base_out)
    verified_count = int(m_base.group(1)) if m_base else -1
    print(f"[baseline] {CRATE_NAME}: {verified_count} verified, 0 errors, 0 warnings ({time.monotonic() - t0:.2f}s)")

    with tempfile.TemporaryDirectory(prefix=f"{CRATE_NAME}_mut_") as tmp:
        tmp_dir = Path(tmp)
        jobs: list[tuple[str, Path]] = []
        for label, old_s, new_s in MUTANTS:
            cnt = src_text.count(old_s)
            if cnt != 1:
                raise RuntimeError(f"mutant anchor {label!r} matched {cnt} times (expected 1)")
            mpath = tmp_dir / f"mutant_{label}.rs"
            mpath.write_text(src_text.replace(old_s, new_s, 1), encoding="utf-8")
            jobs.append((label, mpath))

        def _check(job: tuple[str, Path]) -> tuple[str, bool, str]:
            label, mpath = job
            proc = _run_verus(verus_bin, env, mpath)
            out = proc.stdout.decode("utf-8", errors="replace")
            killed = proc.returncode == 1 and bool(
                re.search(r"verification results:: \d+ verified, [1-9]", out)
            )
            return label, killed, out

        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(_check, jobs))

    survivors = [(lbl, out) for lbl, killed, out in results if not killed]
    for lbl, killed, _ in results:
        status = "KILLED" if killed else "SURVIVED"
        print(f"  [{status}] {lbl}")

    total = len(MUTANTS)
    killed_n = total - len(survivors)
    print(f"[summary] {CRATE_NAME}: {killed_n}/{total} mutants killed ({len(survivors)} survivors)")
    if survivors:
        for lbl, out in survivors:
            print(f"\n--- SURVIVOR {lbl} ---\n{out}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
