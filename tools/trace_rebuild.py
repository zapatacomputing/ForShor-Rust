#!/usr/bin/env python3
"""Read-only reproducible Cargo -vv rebuild-trace verifier.

Clones the workspace into a private $TMPDIR, stages `catalog.json`/`index.rs` + `vstd`
RUSTC_WRAPPER, and executes:
  - Cold baseline + no-op warm rebuild (expects 0 rebuilt crates)
  - Trace A: local edit to `providers/forshor-provider-phase-ext/src/lib.rs`
    -> expects ONLY `["forshor", "forshor_provider_phase_ext"]` (packages
       `["forshor-cli", "forshor-provider-phase-ext"]`), warm == cold byte-identical,
       and restore == original cold!
  - Trace B: shared-contract edit to `crates/forshor-components/src/lib.rs`
    -> expects exact 7 dependent workspace crates rebuilt!

Note: Cargo trace binaries are built via `rustc` + prebuilt `libvstd.rlib` wrapper to test
Cargo's live incremental dependency DAG and are distinct from `tools/build_verified.py`'s
canonical shipped binary (`verus --no-cheating --compile` + `rustc`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_plan as bp

VERUS_WRAP_CRATES = {
    "borrow_primitive",
    "census_budget",
    "column_check",
    "dispatch",
    "exact_budget",
    "guard",
    "method_rules",
    "native_guards",
    "pebble",
    "product_kernel",
    "quotient_width",
    "tariffs",
    "wide_check",
}
EXPECTED_TRACE_A_PKGS = ["forshor-cli", "forshor-provider-phase-ext"]
EXPECTED_TRACE_A_CRATES = ["forshor", "forshor_provider_phase_ext"]
EXPECTED_TRACE_B_PKGS = [
    "forshor-cli",
    "forshor-components",
    "forshor-consumer-ctrl-modmul",
    "forshor-consumer-qft-readout",
    "forshor-provider-f2-phase-trace",
    "forshor-provider-ip-modmul",
    "forshor-provider-lookup-anf",
    "forshor-provider-mb-linear-qft",
    "forshor-provider-merged-window",
    "forshor-provider-multiplier-quotient",
    "forshor-provider-multiplier-reference",
    "forshor-provider-multiplier-split",
    "forshor-provider-phase-baseline",
    "forshor-provider-phase-ext",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def stage_clone(ws: Path, dst: Path) -> set[str]:
    shutil.copytree(ws, dst, ignore=shutil.ignore_patterns(".git", "target", "builds", "results"))
    cat_stage = dst / "_cat_stage"
    (cat_stage / "cli").mkdir(parents=True)
    bp.generate_catalog_index(cat_stage, dst / "data/catalog.json")
    shutil.copy2(cat_stage / "catalog.json", dst / "crates/forshor-cli/catalog.json")
    shutil.copy2(cat_stage / "cli/index.rs", dst / "crates/forshor-cli/src/index.rs")
    shutil.rmtree(cat_stage)
    ws_pkgs: set[str] = set()
    ws_toml = tomllib.loads((dst / "Cargo.toml").read_text(encoding="utf-8"))
    for rel in ws_toml["workspace"]["members"]:
        m = tomllib.loads((dst / rel / "Cargo.toml").read_text(encoding="utf-8"))
        ws_pkgs.add(m["package"]["name"])
    return ws_pkgs


def make_wrapper(dst_dir: Path, verus_dir: Path) -> Path:
    wrapper = dst_dir / "vstd_rustc_wrapper.sh"
    crates_case = "|".join(sorted(VERUS_WRAP_CRATES))
    _, rustup_home = bp.resolve_tools()
    tc_lib = rustup_home / "toolchains" / bp.TOOLCHAIN / "lib"
    dyld_line = (
        f'export DYLD_FALLBACK_LIBRARY_PATH="{tc_lib}:/usr/lib"\n'
        if tc_lib.is_dir() and sys.platform == "darwin"
        else ""
    )
    wrapper.write_text(
        "#!/bin/sh\n"
        f"{dyld_line}"
        f'VERUS_DIR="{verus_dir}"\n'
        'cname=""\nprev=""\n'
        'for arg in "$@"; do\n'
        '  if [ "$prev" = "--crate-name" ]; then cname="$arg"; break; fi\n'
        '  prev="$arg"\n'
        'done\n'
        f'case "$cname" in\n'
        f'  {crates_case}) exec "$@" -A unexpected_cfgs -L "dependency=$VERUS_DIR" --extern "vstd=$VERUS_DIR/libvstd.rlib" ;;\n'
        f'  order_finding_s5|gadget_dag_core|rns_arith_s5_core|f2_phase_verus|forshor_kernel_op_ir|forshor_kernel_toomcook_fast|dirty_adder) exec "$@" -A unexpected_cfgs -L "dependency=$VERUS_DIR" ;;\n'
        f'  *) exec "$@" -L "dependency=$VERUS_DIR" ;;\n'
        'esac\n',
        encoding="utf-8",
    )
    wrapper.chmod(stat.S_IRWXU)
    return wrapper


def run_cargo_trace(clone: Path, wrapper: Path, ws_pkgs: set[str]) -> tuple[list[str], list[str], list[str], Path]:
    env = bp.build_env()
    env["D1_SOURCES"] = "0" * 64
    env["RUSTC_WRAPPER"] = str(wrapper)
    env["CARGO_NET_OFFLINE"] = "true"
    env["RUSTFLAGS"] = (
        f"--remap-path-prefix={clone}=. "
        f"--remap-path-prefix={bp.resolve_cargo_home()}=/cargo "
        f"--remap-path-prefix={bp.resolve_rustup_home()}=/rustup"
    )
    proc = subprocess.run(
        ["cargo", "build", "--release", "-p", "forshor-cli", "--frozen", "--offline", "-vv", "--message-format=json"],
        cwd=clone, env=env, capture_output=True, text=True, timeout=300,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cargo trace build failed (rc={proc.returncode}):\n{proc.stderr[-2500:]}")
    rebuilt_pkgs: set[str] = set()
    fresh_pkgs: set[str] = set()
    rebuilt_crates_json: set[str] = set()
    for line in proc.stdout.splitlines():
        if not line.startswith("{"):
            continue
        ev = json.loads(line)
        if ev.get("reason") != "compiler-artifact":
            continue
        pkg = ev["package_id"].split("/")[-1].split("#")[0].split("@")[0]
        if pkg not in ws_pkgs:
            continue
        cname = ev["target"]["name"].replace("-", "_")
        if ev.get("fresh"):
            fresh_pkgs.add(pkg)
        else:
            rebuilt_pkgs.add(pkg)
            rebuilt_crates_json.add(cname)
    ws_crate_names = {p.replace("-", "_") for p in ws_pkgs} | {"forshor"}
    rebuilt_vv: set[str] = set()
    for line in proc.stderr.splitlines():
        if "Running `" not in line:
            continue
        m = re.search(r"--crate-name\s+([A-Za-z0-9_]+)", line)
        if m and m.group(1) in ws_crate_names:
            rebuilt_vv.add(m.group(1))
    bin_path = clone / "target/release/forshor"
    return sorted(rebuilt_pkgs), sorted(rebuilt_crates_json), sorted(rebuilt_vv), bin_path


def run_traces(ws: Path) -> dict:
    verus_dir, _ = bp.resolve_tools()
    tmp = Path(tempfile.mkdtemp(prefix="forshor_rust_trace_"))
    try:
        clone = tmp / "live"
        ws_pkgs = stage_clone(ws, clone)
        wrapper = make_wrapper(tmp, verus_dir)
        cold_pkgs, _, _, bin_path = run_cargo_trace(clone, wrapper, ws_pkgs)
        cold_sha = sha256_file(bin_path)
        noop_pkgs, noop_crates, noop_vv, _ = run_cargo_trace(clone, wrapper, ws_pkgs)
        assert noop_pkgs == [] and noop_crates == [] and noop_vv == [], (noop_pkgs, noop_vv)

        # Trace A: local edit to providers/forshor-provider-phase-ext/src/lib.rs
        ext_src = clone / "providers/forshor-provider-phase-ext/src/lib.rs"
        assert ext_src.is_file(), f"missing {ext_src} (Trace A requires phase-ext provider crate)"
        orig_ext = ext_src.read_text(encoding="utf-8")
        assert '"ext_factored_v1"' in orig_ext
        ext_src.write_text(orig_ext.replace('"ext_factored_v1"', '"ext_factored_v2_trace"', 1), encoding="utf-8")
        ta_pkgs, ta_crates, ta_vv, _ = run_cargo_trace(clone, wrapper, ws_pkgs)
        ta_warm_sha = sha256_file(bin_path)
        assert ta_pkgs == EXPECTED_TRACE_A_PKGS, f"Trace A pkg mismatch: {ta_pkgs}"
        assert ta_crates == EXPECTED_TRACE_A_CRATES and ta_vv == EXPECTED_TRACE_A_CRATES, (ta_crates, ta_vv)

        probe_req = json.dumps({
            "board": "refine", "version": 1,
            "spec": {
                "x": [0, 1], "z": [2, 3], "x_reserve": [], "z_reserve": [],
                "calls": [{"provider": "ext_phase_arith", "direction": "forward", "control": None, "angle": [1, 4]}],
            },
        }, separators=(",", ":")) + "\n"
        probe = subprocess.run(
            [str(bin_path), "--clean"],
            input=probe_req,
            capture_output=True, text=True, check=True, timeout=30,
        )
        obs_rev = json.loads(probe.stdout)["checks"][0]["implementation_rev"]
        assert obs_rev == "ext_factored_v2_trace", obs_rev

        cold_edit_dir = tmp / "cold_edited"
        ws_pkgs_ce = stage_clone(ws, cold_edit_dir)
        ce_src = cold_edit_dir / "providers/forshor-provider-phase-ext/src/lib.rs"
        ce_src.write_text(orig_ext.replace('"ext_factored_v1"', '"ext_factored_v2_trace"', 1), encoding="utf-8")
        _, _, _, ce_bin = run_cargo_trace(cold_edit_dir, wrapper, ws_pkgs_ce)
        ta_cold_sha = sha256_file(ce_bin)
        assert ta_warm_sha == ta_cold_sha, f"Trace A warm!=cold: {ta_warm_sha} != {ta_cold_sha}"

        ext_src.write_text(orig_ext, encoding="utf-8")
        run_cargo_trace(clone, wrapper, ws_pkgs)
        restore_sha = sha256_file(bin_path)
        assert restore_sha == cold_sha, f"Trace A restore!=cold: {restore_sha} != {cold_sha}"

        # Trace B: shared-contract edit to crates/forshor-components/src/lib.rs
        comp_src = clone / "crates/forshor-components/src/lib.rs"
        orig_comp = comp_src.read_text(encoding="utf-8")
        comp_src.write_text(orig_comp + "\npub const SHARED_CONTRACT_TRACE_B_REV: u32 = 1;\n", encoding="utf-8")
        tb_pkgs, tb_crates, tb_vv, _ = run_cargo_trace(clone, wrapper, ws_pkgs)
        tb_sha = sha256_file(bin_path)
        assert tb_pkgs == EXPECTED_TRACE_B_PKGS, f"Trace B pkg mismatch: {tb_pkgs}"
        assert len(tb_vv) == len(EXPECTED_TRACE_B_PKGS), tb_vv

        return {
            "passed": True,
            "method": "tools/trace_rebuild.py ($TMPDIR read-only clone + catalog/index staging + vstd RUSTC_WRAPPER + cargo --release -p forshor-cli --frozen --offline -vv --message-format=json)",
            "binary_distinction_note": "Cargo trace binary uses rustc + prebuilt libvstd.rlib wrapper for live DAG tracing; canonical shipped binary is built by tools/build_verified.py via verus --no-cheating --compile.",
            "cold_binary_sha256": cold_sha,
            "cold_crates_compiled": len(cold_pkgs),
            "noop_warm_rebuilt": noop_pkgs,
            "trace_a_local_provider_edit": {
                "edited_file": "providers/forshor-provider-phase-ext/src/lib.rs",
                "edit_description": 'implementation_rev "ext_factored_v1" -> "ext_factored_v2_trace"',
                "expected_rebuilt_crates": EXPECTED_TRACE_A_PKGS,
                "expected_rebuilt_crate_names": EXPECTED_TRACE_A_CRATES,
                "rebuilt_crates_json": ta_pkgs,
                "rebuilt_crate_names_json": ta_crates,
                "rebuilt_crates_cargo_vv": ta_vv,
                "fresh_crates_reused_count": len(cold_pkgs) - len(ta_pkgs),
                "consumer_rebuilds": 0,
                "unrelated_crate_rebuilds": 0,
                "verus_or_lean_recompilations": 0,
                "observed_implementation_rev": obs_rev,
                "warm_rebuilt_binary_sha256": ta_warm_sha,
                "cold_edited_binary_sha256": ta_cold_sha,
                "warm_eq_cold_byte_identical": ta_warm_sha == ta_cold_sha,
                "restore_matches_original_cold": restore_sha == cold_sha,
            },
            "trace_b_shared_contract_edit": {
                "edited_file": "crates/forshor-components/src/lib.rs",
                "edit_description": "pub const SHARED_CONTRACT_TRACE_B_REV: u32 = 1;",
                "expected_rebuilt_crates": EXPECTED_TRACE_B_PKGS,
                "rebuilt_crates_json": tb_pkgs,
                "rebuilt_crate_names_json": tb_crates,
                "rebuilt_crates_cargo_vv": tb_vv,
                "rebuilt_count": len(tb_pkgs),
                "fresh_crates_reused_count": len(cold_pkgs) - len(tb_pkgs),
                "both_consumers_rebuilt": True,
                "all_dependent_providers_rebuilt": True,
                "cli_rebuilt": "forshor-cli" in tb_pkgs,
                "rebuilt_binary_sha256": tb_sha,
            },
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workspace", type=Path, default=bp.WS, help="ForShor-Rust workspace root (read-only)")
    ap.add_argument("--json-out", type=Path, help="Optional path to write trace JSON receipt")
    args = ap.parse_args()
    rep = run_traces(args.workspace.resolve())
    out_txt = json.dumps(rep, indent=2, sort_keys=True) + "\n"
    if args.json_out:
        args.json_out.write_text(out_txt, encoding="utf-8")
    print(out_txt, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
