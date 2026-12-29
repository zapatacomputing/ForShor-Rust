#!/usr/bin/env python3
"""Canonical offline verified build for all 66 ForShor-Rust product/kernel/legacy crates (23 Verus, 6 S5).

Enforces:
  - Extern digest verification: Records SHA-256 of every `.rlib` extern input + target identity in `build.json`
    and verifies all 67 product crates (77-crate canonical workspace) against `graph.verify_product_build` before publishing.
  - Transactional publication: Compiles strictly in a unique private temp staging directory, automatically
    discards staging outputs on ANY failure/signal, and publishes `forshor` + `build.json`
    to the public output path ONLY via atomic `os.replace()` after all checks succeed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import signal
import subprocess
import sys
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_plan as bp
import graph
import mutants


def _atomic_publish_file(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst.parent / f".{dst.name}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    try:
        shutil.copy2(src, tmp)
        os.replace(tmp, dst)
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise


def _atomic_publish_text(text: str, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst.parent / f".{dst.name}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    try:
        tmp.write_text(text, encoding="utf-8")
        os.replace(tmp, dst)
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise


def _parse_dep_info(dep_path: Path, stage: Path) -> list[str]:
    """Parse Makefile-style rustc/verus `.d` file into normalized stage-relative paths."""
    stage_res = stage.resolve()
    found: set[str] = set()
    for raw_line in dep_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or ":" not in line:
            continue
        _, rhs = line.split(":", 1)
        rhs = rhs.strip()
        if not rhs:
            continue
        tokens: list[str] = []
        buf: list[str] = []
        i = 0
        while i < len(rhs):
            if rhs[i] == "\\" and i + 1 < len(rhs) and rhs[i + 1] == " ":
                buf.append(" ")
                i += 2
            elif rhs[i].isspace():
                if buf:
                    tokens.append("".join(buf))
                    buf.clear()
                i += 1
            else:
                buf.append(rhs[i])
                i += 1
        if buf:
            tokens.append("".join(buf))
        for tok in tokens:
            res = (stage_res / tok).resolve()
            try:
                rel = res.relative_to(stage_res)
            except ValueError as exc:
                raise ValueError(f"dep-info escape outside stage in {dep_path.name}: {tok}") from exc
            found.add(rel.as_posix())
    return sorted(found)


def _copy_sources(stage: Path) -> None:
    shutil.copytree(bp.WS / "crates/forshor-schema/src", stage / "forshor_schema/src")
    for name, _ in bp.VERUS_CRATES:
        shutil.copytree(bp.WS / "crates/kernel" / name / "src", stage / "kernel" / name / "src")
    shutil.copytree(bp.WS / "crates/product/borrow_cost/src", stage / "borrow_cost/src")
    shutil.copytree(bp.WS / "crates/product/forshor_product/src", stage / "forshor_product/src")
    for name in bp.MODERN_CRATES:
        shutil.copytree(bp.WS / "crates/components" / name / "src", stage / "components" / name / "src")
    for pkg in bp.EXTRA_PROVIDER_CRATES:
        shutil.copytree(bp.WS / "crates/providers" / pkg / "src", stage / "providers" / pkg.replace("-", "_") / "src")
    for name in bp.LEGACY_CRATES:
        shutil.copytree(bp.WS / "crates/legacy" / name / "src", stage / "legacy" / name / "src")
    for _, rel_dir, out_dir in bp.MODULAR_CRATES:
        shutil.copytree(bp.WS / rel_dir / "src", stage / out_dir / "src")
    shutil.copytree(bp.WS / "crates/forshor-cli/src", stage / "cli")
    bp.generate_catalog_index(stage, bp.WS / "data/catalog.json")


def resolve_features(requested: list[str]) -> dict[str, list[str]]:
    """Cargo-style `package/feature` requests, closed under each package's own
    `[features]` table (entries `dep/feature` enable a dependency's feature),
    as `{normalized crate name: sorted features}`."""
    import tomllib
    tables: dict[str, dict] = {}
    for toml_path in bp.WS.glob("crates/**/Cargo.toml"):
        doc = tomllib.loads(toml_path.read_text(encoding="utf-8"))
        if "package" in doc:
            tables[doc["package"]["name"].replace("-", "_")] = doc.get("features", {})
    enabled: dict[str, set[str]] = {}
    todo = list(requested)
    while todo:
        item = todo.pop()
        pkg, sep, feat = item.partition("/")
        if not sep or not feat:
            raise ValueError(f"feature {item!r} is not of the form package/feature")
        pkg = pkg.replace("-", "_")
        table = tables.get(pkg)
        if table is None or feat not in table:
            raise ValueError(f"package {pkg!r} declares no feature {feat!r}")
        if feat in enabled.setdefault(pkg, set()):
            continue
        enabled[pkg].add(feat)
        for entry in table[feat]:
            todo.append(entry if "/" in entry else f"{pkg}/{entry}")
    return {k: sorted(v) for k, v in sorted(enabled.items())}


def build(out: Path, *, adverse: bool = False, public_binary: Path | None = None,
          rustc_wrapper: Path | None = None, keep_rlibs: bool = True, unit_tests: bool = False,
          features: list[str] | None = None) -> dict:
    out = out.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    pub_bin = (public_binary.resolve() if public_binary is not None else out / "forshor")
    stage = out.parent / f".stage_{out.name}_{os.getpid()}_{secrets.token_hex(4)}"
    stage.mkdir(mode=0o700, parents=True, exist_ok=False)

    verus_dir, rustup_home = bp.resolve_tools()
    env = bp.build_env()
    wrapper_env = rustc_wrapper or (Path(os.environ["FORSHOR_RUSTC_WRAPPER"]) if os.environ.get("FORSHOR_RUSTC_WRAPPER") else None)

    installed_sigs = False
    prev_term = None
    prev_int = None
    if threading.current_thread() is threading.main_thread():
        def _on_signal(signum: int, _frame) -> None:
            raise SystemExit(128 + signum)
        prev_term = signal.signal(signal.SIGTERM, _on_signal)
        prev_int = signal.signal(signal.SIGINT, _on_signal)
        installed_sigs = True

    try:
        _copy_sources(stage)
        sources = {str(p.relative_to(stage)): bp.sha(p) for p in sorted(stage.rglob("*")) if p.is_file()}
        edition = hashlib.sha256(json.dumps({"inputs": sources}, sort_keys=True).encode()).hexdigest()
        env["D1_SOURCES"] = edition
        steps: list[dict] = []
        warnings_found: list[str] = []

        def run(label: str, cmd: list[str], *, wrap: bool = False) -> bytes:
            full_cmd = ([str(wrapper_env), *cmd] if (wrap and wrapper_env is not None) else cmd)
            t0 = time.monotonic()
            proc = subprocess.run(full_cmd, cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
            log = stage / f"{label}.log"
            log.write_bytes(proc.stdout)
            steps.append({"label": label, "code": proc.returncode, "seconds": round(time.monotonic() - t0, 3), "log": bp.sha(log)})
            if proc.returncode != 0:
                raise RuntimeError(f"{label} failed (rc={proc.returncode}):\n{proc.stdout.decode(errors='replace')[-2000:]}")
            txt = proc.stdout.decode(errors="replace")
            if re.search(r"^warning(\[[^\]]+\])?:", txt, re.M):
                warnings_found.append(label)
                sys.stderr.write(f"WARNING in {label}:\n{txt[-3000:]}\n")
            return proc.stdout

        remap = [
            f"--remap-path-prefix={stage}=.",
            f"--remap-path-prefix={bp.resolve_cargo_home()}=/cargo",
            f"--remap-path-prefix={verus_dir}=/verus",
            f"--remap-path-prefix={rustup_home}=/rustup",
        ]
        flags = [*bp.FLAGS, *remap]

        # 1. Verify & compile ALL Verus crates (--no-cheating + dep-info)
        verus_checks: dict[str, int] = {}
        verus_libs: dict[str, Path] = {}
        artifacts: dict[str, dict] = {}
        for name, imports in bp.VERUS_CRATES:
            rname = name.replace("-", "_")
            dest = stage / f"lib{rname}.rlib"
            dep_f = stage / f"lib{rname}.d"
            cmd = [str(verus_dir / "verus"), "--no-cheating", "-V", "spinoff-all", "--num-threads", "4",
                   "--crate-type=lib", f"--crate-name={rname}",
                   f"--emit=dep-info={dep_f.name},link={dest.name}", *flags]
            ext_meta: dict[str, dict] = {}
            for dep in imports:
                dep_r = dep.replace("-", "_")
                dep_lib = stage / f"lib{dep_r}.rlib"
                cmd += ["--import", f"{dep_r}={dep_r}.vir", "--extern", f"{dep_r}=lib{dep_r}.rlib"]
                ext_meta[dep_r] = {"path": str(dep_lib), "sha256": bp.sha(dep_lib)}
            vtoml = (bp.WS / "crates/kernel" / name / "Cargo.toml").read_text(encoding="utf-8")
            if "vstd" in vtoml:
                vstd_lib = verus_dir / "libvstd.rlib"
                ext_meta["vstd"] = {"path": str(vstd_lib), "sha256": bp.sha(vstd_lib)}
            cmd += ["--export", f"{rname}.vir", "--compile", f"kernel/{name}/src/lib.rs"]
            text = run(f"verus_{rname}", cmd)
            m = re.search(rb"verification results:: (\d+) verified, 0 errors", text)
            if not m or int(m[1]) == 0:
                raise RuntimeError(f"no verification count for {name}")
            verus_checks[name] = int(m[1])
            verus_libs[rname] = dest
            artifacts[name] = {
                "compiler": "verus", "argv": cmd,
                "name": rname, "kind": ["lib"], "crate_types": ["lib"], "edition": "2021",
                "src_path": f"crates/kernel/{name}/src/lib.rs", "artifact_path": str(dest),
                "artifact_sha256": bp.sha(dest), "externs": ext_meta,
                "dep_info": _parse_dep_info(dep_f, stage), "dep_info_sha256": bp.sha(dep_f),
            }

        # 2. Build offline transport crates via Cargo
        ext_deps, search_dirs = bp.stage_transport_cargo(stage, env)
        transport_digests = {k: bp.sha(p) for k, p in sorted(ext_deps.items())}
        transport_digests["vstd"] = bp.sha(verus_dir / "libvstd.rlib")
        rust = ["rustc", *flags, "-L", "dependency=.", "-L", f"dependency={verus_dir}"]
        enabled = resolve_features(features or [])

        def cfgs(rname: str) -> list[str]:
            return [a for f in enabled.get(rname, []) for a in ("--cfg", f'feature="{f}"')]
        for sd in search_dirs:
            rust += ["-L", f"dependency={sd}"]
        libs: dict[str, Path] = {**ext_deps, **verus_libs}

        test_targets: list[tuple[str, list[str]]] = []
        unit_results: dict[str, str] = {}

        def compile_lib(pkg: str, ws_rel: str, stage_src: str) -> None:
            rname = pkg.replace("-", "_")
            if unit_tests:
                t_args, _ = bp.declared_externs(bp.WS / ws_rel / "Cargo.toml", libs, stage)
                test_targets.append((rname, [*rust, *cfgs(rname), *t_args, "--test", f"--crate-name={rname}",
                                             "-o", f"test_{rname}", stage_src]))
            dest = stage / f"lib{rname}.rlib"
            dep_f = stage / f"lib{rname}.d"
            ext_args, ext_meta = bp.declared_externs(bp.WS / ws_rel / "Cargo.toml", libs, stage)
            cmd = [*rust, *cfgs(rname), *ext_args, "--crate-type=lib", f"--crate-name={rname}",
                   f"--emit=dep-info={dep_f.name},link={dest.name}", stage_src]
            run(rname, cmd, wrap=True)
            libs[rname] = dest
            artifacts[pkg] = {
                "compiler": "rustc", "argv": cmd,
                "name": rname, "kind": ["lib"], "crate_types": ["lib"], "edition": "2021",
                "src_path": f"{ws_rel}/src/lib.rs", "artifact_path": str(dest),
                "artifact_sha256": bp.sha(dest), "externs": ext_meta,
                "dep_info": _parse_dep_info(dep_f, stage), "dep_info_sha256": bp.sha(dep_f),
            }

        compile_lib("forshor-schema", "crates/forshor-schema", "forshor_schema/src/lib.rs")
        for pkg, rel_dir, out_dir in bp.MODULAR_CORE_CRATES:
            compile_lib(pkg, rel_dir, f"{out_dir}/src/lib.rs")
        compile_lib("borrow_cost", "crates/product/borrow_cost", "borrow_cost/src/lib.rs")
        compile_lib("forshor_product", "crates/product/forshor_product", "forshor_product/src/lib.rs")
        for name in bp.MODERN_CRATES:
            compile_lib(name, f"crates/components/{name}", f"components/{name}/src/lib.rs")
        for pkg in bp.EXTRA_PROVIDER_CRATES:
            compile_lib(pkg, f"crates/providers/{pkg}", f"providers/{pkg.replace('-', '_')}/src/lib.rs")
        for name in bp.LEGACY_CRATES:
            compile_lib(name, f"crates/legacy/{name}", f"legacy/{name}/src/lib.rs")
        for pkg, rel_dir, out_dir in bp.MODULAR_PROVIDER_CRATES:
            compile_lib(pkg, rel_dir, f"{out_dir}/src/lib.rs")

        # 3. Link unified `forshor` CLI binary (ONLY declared Cargo.toml deps + dep-info)
        staged_bin = stage / "forshor"
        cli_dep = stage / "forshor.d"
        cli_ext_args, cli_ext_meta = bp.declared_externs(bp.WS / "crates/forshor-cli/Cargo.toml", libs, stage)
        cli_cmd = [*rust, *cfgs("forshor_cli"), *cli_ext_args, "--crate-name=forshor",
                   f"--emit=dep-info={cli_dep.name},link={staged_bin.name}", "cli/main.rs"]
        run("link_cli", cli_cmd, wrap=True)
        bin_sha = bp.sha(staged_bin)
        if unit_tests:
            # Unit tests of every product crate and of the CLI. They never
            # touch the published artifact; any failure aborts publication.
            test_targets.append(("forshor", [*rust, *cfgs("forshor_cli"), *cli_ext_args, "--test", "--crate-name=forshor",
                                             "-o", "test_forshor", "cli/main.rs"]))
            for rname, cmd in test_targets:
                comp = subprocess.run(cmd, cwd=stage, env=env, capture_output=True, text=True)
                if comp.returncode != 0:
                    sys.stderr.write(comp.stderr[-20000:])
                    raise RuntimeError(f"unit test compile failed: {rname}")
                res = subprocess.run([str(stage / f"test_{rname}"), "-q", "--test-threads", "4"], cwd=stage,
                                     env=env, capture_output=True, text=True)
                tail = (res.stdout.strip().splitlines() or [""])[-1]
                unit_results[rname] = tail
                if res.returncode != 0:
                    sys.stderr.write(res.stdout[-20000:] + res.stderr[-5000:])
                    raise RuntimeError(f"unit tests failed: {rname}")

        artifacts["forshor-cli"] = {
            "compiler": "rustc", "argv": cli_cmd,
            "name": "forshor", "kind": ["bin"], "crate_types": ["bin"], "edition": "2021",
            "src_path": "crates/forshor-cli/src/main.rs", "artifact_path": str(staged_bin),
            "artifact_sha256": bin_sha, "externs": cli_ext_meta,
            "dep_info": _parse_dep_info(cli_dep, stage), "dep_info_sha256": bp.sha(cli_dep),
        }

        # 4. Adverse Verus proof-mutation battery (ALL Verus crates)
        mut_steps, mut_by_crate = mutants.run_mutants(stage, verus_dir, flags, env) if adverse else ([], {})
        steps.extend(mut_steps)

        manifest = {
            "schema": "forshor.workspace-build/v2",
            "edition": edition,
            "adverse": adverse,
            "features": enabled,
            "order_finding_s5_source_sha256": sources["kernel/order_finding_s5/src/lib.rs"],
            "gadget_dag_core_source_sha256": sources["kernel/gadget_dag_core/src/lib.rs"],
            "rns_arith_s5_core_source_sha256": sources["kernel/rns_arith_s5_core/src/lib.rs"],
            "f2_phase_verus_source_sha256": sources["kernel/f2_phase_verus/src/lib.rs"],
            "forshor-kernel-op-ir_source_sha256": sources["kernel/forshor-kernel-op-ir/src/lib.rs"],
            "forshor-kernel-toomcook-fast_source_sha256": sources["kernel/forshor-kernel-toomcook-fast/src/lib.rs"],
            "forshor-kernel-windowed_source_sha256": sources["kernel/forshor-kernel-windowed/src/lib.rs"],
            "verus_checks": verus_checks,
            "verus_total_checks": sum(verus_checks.values()),
            "mutants_rejected": len(mut_steps),
            "mutants_by_crate": mut_by_crate,
            "compiler_warnings": warnings_found,
            "transport_extern_digests": transport_digests,
            "artifacts": artifacts,
            "binary": str(pub_bin),
            "binary_sha256": bin_sha,
            "unit_tests": unit_results,
            "steps": steps,
        }
        # 5. Extern-digest & workspace DAG verification BEFORE atomic publication.
        verified_dag = graph.verify_product_build(bp.WS, manifest, check_disk=True)
        manifest["extern_digests"] = verified_dag["extern_digests"]

        # 6. Transactional publication (backup-and-swap rlibs/, atomic os.replace for binary & manifest).
        out.mkdir(parents=True, exist_ok=True)
        rlib_dir = out / "rlibs"
        rlib_tmp: Path | None = None
        rlib_prev: Path | None = None
        swapped_rlibs = False
        try:
            if keep_rlibs:
                rlib_tmp = out / f".rlibs_tmp_{os.getpid()}_{secrets.token_hex(4)}"
                rlib_tmp.mkdir(mode=0o700)
                for p in stage.glob("lib*.rlib"):
                    shutil.copy2(p, rlib_tmp / p.name)
                for sd in search_dirs:
                    for p in sd.glob("lib*"):
                        if p.suffix in (".rlib", ".dylib", ".so") and not (rlib_tmp / p.name).exists():
                            shutil.copy2(p, rlib_tmp / p.name)
                shutil.copy2(stage / "cargo_deps.log", rlib_tmp / "cargo_deps.log")
                if rlib_dir.exists():
                    rlib_prev = out / f".rlibs.prev_{os.getpid()}_{secrets.token_hex(4)}"
                    os.replace(rlib_dir, rlib_prev)
                os.replace(rlib_tmp, rlib_dir)
                rlib_tmp = None
                swapped_rlibs = True
                for pkg, art in manifest["artifacts"].items():
                    if art["kind"] == ["lib"]:
                        art["artifact_path"] = str(rlib_dir / Path(art["artifact_path"]).name)
                    for dep_k, dinfo in art["externs"].items():
                        cand = rlib_dir / Path(dinfo["path"]).name
                        if cand.is_file():
                            dinfo["path"] = str(cand)
            manifest["artifacts"]["forshor-cli"]["artifact_path"] = str(pub_bin)
            _atomic_publish_file(staged_bin, pub_bin)
            if pub_bin != out / "forshor":
                _atomic_publish_file(staged_bin, out / "forshor")
            _atomic_publish_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", out / "build.json")
            if rlib_prev is not None and rlib_prev.exists():
                shutil.rmtree(rlib_prev, ignore_errors=True)
                rlib_prev = None
        except BaseException:
            if swapped_rlibs and rlib_prev is not None and rlib_prev.exists():
                if rlib_dir.exists():
                    shutil.rmtree(rlib_dir, ignore_errors=True)
                os.replace(rlib_prev, rlib_dir)
            if rlib_tmp is not None and rlib_tmp.exists():
                shutil.rmtree(rlib_tmp, ignore_errors=True)
            raise
        return manifest
    finally:
        # Always discard private staging dir (automatic cleanup on success OR failure/signal).
        shutil.rmtree(stage, ignore_errors=True)
        if installed_sigs:
            signal.signal(signal.SIGTERM, prev_term)
            signal.signal(signal.SIGINT, prev_int)


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path, help="Output build directory")
    p.add_argument("--adverse", action="store_true", help="Run Verus proof-mutation suite across every Verus crate")
    p.add_argument("--public-binary", type=Path, help="Optional explicit public binary path")
    p.add_argument("--unit-tests", action="store_true", help="Also compile and run every crate's unit tests")
    p.add_argument("--features", default="",
                   help="Comma-separated Cargo features as package/feature (e.g. forshor-cli/trap-legacy-fold); "
                        "each package's own [features] table is followed")
    args = p.parse_args()
    feats = [f for f in args.features.split(",") if f]
    m = build(args.out, adverse=args.adverse, public_binary=args.public_binary, unit_tests=args.unit_tests,
              features=feats)
    print(json.dumps({
        "verus_crates": len(m["verus_checks"]),
        "verus_total_checks": m["verus_total_checks"],
        "verus_checks": m["verus_checks"],
        "mutants_rejected": m["mutants_rejected"],
        "mutants_by_crate": m["mutants_by_crate"],
        "compiler_warnings": m["compiler_warnings"],
        "binary_sha256": m["binary_sha256"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
