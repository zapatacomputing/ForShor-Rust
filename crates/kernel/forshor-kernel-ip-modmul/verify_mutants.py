#!/usr/bin/env python3
"""Standalone Verus proof-mutation suite for `forshor-kernel-ip-modmul`."""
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

CRATE_NAME = "forshor_kernel_ip_modmul"
DEFAULT_TOOLCHAIN = "1.100.1-aarch64-apple-darwin"

MUTANTS: list[tuple[str, str, str]] = [
    (
        "width-bounds-drop-max",
        "n >= MIN_MODULUS_BITS && n <= MAX_MODULUS_BITS",
        "n >= MIN_MODULUS_BITS",
    ),
    (
        "width-bounds-allow-n1",
        "n >= MIN_WITNESS_BITS && n < MIN_MODULUS_BITS",
        "n >= 1u64 && n < MIN_MODULUS_BITS",
    ),
    (
        "unit-witness-allow-even",
        "if n_val < 3u64 || (n_val % 2u64) != 1u64 {",
        "if n_val < 3u64 {",
    ),
    (
        "dialog-approx-promote-s5",
        "    } else if variant == VARIANT_DIALOG_APPROX {\n"
        "        if adder_kind == ADDER_CUCCARO_CLEAN {\n"
        "            (true, ASSURANCE_S4, BASIS_BOUND)",
        "    } else if variant == VARIANT_DIALOG_APPROX {\n"
        "        if adder_kind == ADDER_CUCCARO_CLEAN {\n"
        "            (true, ASSURANCE_S5, BASIS_BOUND)",
    ),
    (
        "beauregard-draper-one-word-per-cphase",
        "        let fm: u128 = 12u128 * m128;",
        "        let fm: u128 = 4u128 * m128;",
    ),
    (
        "beauregard-gidney-promote-s4",
        "        } else if adder_kind == ADDER_GIDNEY_MX {\n"
        "            (true, ASSURANCE_S2, BASIS_MODEL)\n"
        "        } else {\n"
        "            (false, 0u8, 0u8)\n"
        "        }\n"
        "    } else {\n"
        "        (false, 0u8, 0u8)\n"
        "    }",
        "        } else if adder_kind == ADDER_GIDNEY_MX {\n"
        "            (true, ASSURANCE_S4, BASIS_BOUND)\n"
        "        } else {\n"
        "            (false, 0u8, 0u8)\n"
        "        }\n"
        "    } else {\n"
        "        (false, 0u8, 0u8)\n"
        "    }",
    ),
    (
        "beauregard-qft-uncert-promote-s4",
        "        } else if adder_kind == ADDER_QFT_DRAPER {\n"
        "            if has_certified_synthesis_bound {\n"
        "                (true, ASSURANCE_S4, BASIS_BOUND)\n"
        "            } else {\n"
        "                (true, ASSURANCE_S2, BASIS_MODEL)\n"
        "            }",
        "        } else if adder_kind == ADDER_QFT_DRAPER {\n"
        "            if has_certified_synthesis_bound {\n"
        "                (true, ASSURANCE_S4, BASIS_BOUND)\n"
        "            } else {\n"
        "                (true, ASSURANCE_S4, BASIS_BOUND)\n"
        "            }",
    ),
    (
        "admissible-allow-approx-exact",
        "        if require_worst_case_exact {\n            return ERR_EXACTNESS_MISMATCH;\n        }",
        "        if false && require_worst_case_exact {\n            return ERR_EXACTNESS_MISMATCH;\n        }",
    ),
    (
        "admissible-allow-mx-coherent",
        "        if !global_phase_exact || variant == VARIANT_DIALOG_APPROX || adder_kind == ADDER_GIDNEY_MX {",
        "        if !global_phase_exact || variant == VARIANT_DIALOG_APPROX {",
    ),
    (
        "b10-reserve-alias-drop-ar",
        "    if !disj_ar || !disj_ro || !disj_ao {\n        return ERR_RESERVE_REGISTER_ALIAS;\n    }",
        "    if !disj_ro || !disj_ao {\n        return ERR_RESERVE_REGISTER_ALIAS;\n    }",
    ),
    (
        "b10-reserve-cost-absorb",
        "    (true, base_q + reserve_extra)\n}",
        "    (true, base_q)\n}",
    ),
    (
        "b2-drop-bennett-wrap",
        "    if !has_bennett_wrap || (under_coherent_control && !inside_outer_ctrl) {\n"
        "        return ERR_DIRTY_GARBAGE_LEAK;\n"
        "    }",
        "    if under_coherent_control && !inside_outer_ctrl {\n"
        "        return ERR_DIRTY_GARBAGE_LEAK;\n"
        "    }",
    ),
    (
        "b2-drop-canonical-mod",
        "    if !output_canonical_mod_n {\n        return ERR_NON_CANONICAL_MOD;\n    }",
        "    if false && !output_canonical_mod_n {\n        return ERR_NON_CANONICAL_MOD;\n    }",
    ),
    (
        "b2-drop-minus-i-cancel",
        "    if under_coherent_control && !has_s_dag_minus_i_cancel {\n"
        "        return ERR_GLOBAL_PHASE_MINUS_I;\n"
        "    }",
        "    if false && under_coherent_control && !has_s_dag_minus_i_cancel {\n"
        "        return ERR_GLOBAL_PHASE_MINUS_I;\n"
        "    }",
    ),
    (
        "b2-cost-drop-2x-prim",
        "    let two_prim: u128 = 2u128 * t_prim;",
        "    let two_prim: u128 = t_prim;",
    ),
]


def _resolve_tool_env() -> tuple[str, dict[str, str]]:
    verus_dir = os.environ.get("FORSHOR_VERUS_DIR")
    verus_bin = (
        os.environ.get("VERUS_BIN")
        or (str(Path(verus_dir) / "verus") if verus_dir else None)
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
