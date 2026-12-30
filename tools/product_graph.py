"""Canonical 82-crate ForShor-Rust workspace profile & product extern-digest verifier."""
from __future__ import annotations

from graphlib import CycleError, TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

import build_plan as bp
from provision import digest

LAYER_RANK = {
    "forshor-schema": 0,
    "forshor-kernel": 1,
    "forshor-components": 2,
    "forshor-cost": 3,
    "forshor-receipt": 4,
    "forshor-legacy-compat": 4,
    "forshor_legacy_compat": 4,
    "forshor-cli": 5,
}

EXPECTED_VERUS_CRATES = (
    "dispatch",
    "product_kernel",
    "tariffs",
    "wide_check",
    "column_check",
    "guard",
    "borrow_primitive",
    "method_rules",
    "exact_budget",
    "native_guards",
    "order_finding_s5",
    "gadget_dag_core",
    "rns_arith_s5_core",
    "f2_phase_verus",
    "forshor-kernel-op-ir",
    "forshor-kernel-toomcook-fast",
    "b3_atlas",
    "design_fold",
    "design_decode",
    "exact_ledger",
    "adder_split",
    "b2u_kick",
    "hrs_signed_leaf",
    "expander_check",
    "forshor-kernel-merged-window",
    "forshor-kernel-anf-window",
    "forshor-kernel-mb-linear-qft",
    "forshor-kernel-ip-modmul",
    "forshor-kernel-synth-seven",
)

S5_AENEAS_CRATES = (
    "order_finding_s5",
    "gadget_dag_core",
    "rns_arith_s5_core",
    "f2_phase_verus",
    "forshor-kernel-op-ir",
    "forshor-kernel-toomcook-fast",
)


def _req(cond: bool, reason: str) -> None:
    if not cond:
        raise ValueError(reason)


def _layer_of(name: str, rel_dir: Path) -> int | None:
    if name in LAYER_RANK:
        return LAYER_RANK[name]
    parts = rel_dir.parts
    if "kernel" in parts:
        return 1
    if "product" in parts or "components" in parts or "providers" in parts:
        return 2
    if "cost" in parts:
        return 3
    if "receipt" in parts or "legacy" in parts:
        return 4
    if "cli" in parts:
        return 5
    return None


def _is_provider(name: str, rel_dir: Path) -> bool:
    return "-provider-" in name or name.startswith("provider-") or "providers" in rel_dir.parts


def _is_legacy(name: str, rel_dir: Path) -> bool:
    return name in ("forshor-legacy-compat", "forshor_legacy_compat") or "legacy" in rel_dir.parts


def _is_cli(name: str, rel_dir: Path) -> bool:
    return name in ("forshor-cli", "field-layout") or rel_dir.parts[-1] == "cli" or "forshor-cli" in rel_dir.parts


def _dep_names(table: dict | None) -> set[str]:
    out: set[str] = set()
    for key, val in (table or {}).items():
        out.add(val.get("package", key) if isinstance(val, dict) else key)
    return out


def _strip_comments(src: str) -> str:
    src = re.sub(r"/\*.*?\*/", " ", src, flags=re.S)
    return re.sub(r"//[^\n]*", "", src)


def _scan_cross_crate_escapes(root: Path, crate_dirs: dict[str, Path]) -> None:
    skip = {"target", "builds", ".git", "results"}
    sorted_crates = sorted(crate_dirs.items(), key=lambda kv: len(kv[1].parts), reverse=True)

    def owner(p: Path) -> tuple[str | None, Path | None]:
        ap = Path(p.absolute())
        for pkg, croot in sorted_crates:
            try:
                ap.relative_to(croot)
                return pkg, croot
            except ValueError:
                continue
        return None, None

    sdk_root = (root / "sdk").resolve()
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dp = Path(dirpath)
        kept: list[str] = []
        for dn in sorted(dirnames):
            if dn in skip:
                continue
            sub = dp / dn
            _req(not sub.is_symlink(), f"symlink directory escape: {sub}")
            kept.append(dn)
        dirnames[:] = kept
        for fn in sorted(filenames):
            fp = dp / fn
            _req(not fp.is_symlink(), f"symlink file escape: {fp}")
            if not fn.endswith(".rs"):
                continue
            pkg, croot = owner(fp)
            if croot is None:
                try:
                    fp.resolve().relative_to(sdk_root)
                except ValueError:
                    raise ValueError(f"unowned rust file: {fp}")
                sdk_txt = _strip_comments(fp.read_text(encoding="utf-8"))
                _req("#![forbid(unsafe_code)]" in sdk_txt, f"unsafe policy in sdk fixture {fp}")
                pkg, croot = "<sdk>", sdk_root
            txt = _strip_comments(fp.read_text(encoding="utf-8"))
            for m in re.finditer(r'(?:#!?\[[^\]]*\bpath\s*=\s*"([^"]+)"|\binclude(?:_str|_bytes)?!\s*\(\s*"([^"]+)"\s*\))', txt):
                rel_t = m.group(1) or m.group(2)
                resolved = (fp.parent / rel_t).resolve()
                try:
                    resolved.relative_to(croot)
                except ValueError as exc:
                    raise ValueError(f"source escape in {pkg} ({fp}): {rel_t}") from exc


def declare_canonical_root(root: Path, fixture_profile, fixture_lock_text: str) -> dict:
    """Validate canonical ForShor-Rust root: 10 build-graph fixtures + all product/legacy crates."""
    root = root.resolve()
    ws_data = tomllib.loads((root / "Cargo.toml").read_text(encoding="utf-8"))
    members = ws_data.get("workspace", {}).get("members", [])
    _req(ws_data.get("workspace", {}).get("resolver") == "3", "workspace resolver")
    _req(ws_data.get("profile", {}).get("release") == {"overflow-checks": True, "strip": "debuginfo"},
         "workspace release profile")
    _req(len(members) == len(set(members)) and len(members) == 82, "workspace member coverage")
    for fdir in fixture_profile.dirs.values():
        _req(fdir in members, f"missing fixture member {fdir}")
    _req((root / "Cargo.lock.fixtures").read_text(encoding="utf-8") == fixture_lock_text,
         "fixture lock coverage")

    crate_dirs: dict[str, Path] = {}
    raw_deps: dict[str, set[str]] = {}
    pkg_meta: dict[str, dict] = {}
    for rel in members:
        cdir = (root / rel).resolve()
        manifest = tomllib.loads((cdir / "Cargo.toml").read_text(encoding="utf-8"))
        pkg = manifest["package"]["name"]
        _req(pkg not in crate_dirs, f"duplicate package {pkg}")
        crate_dirs[pkg] = cdir
        is_bin = "bin" in manifest or (cdir / "src/main.rs").is_file() and not (cdir / "src/lib.rs").is_file()
        src_rel = manifest.get("bin", [{}])[0].get("path", "src/main.rs") if is_bin else manifest.get("lib", {}).get("path", "src/lib.rs")
        tname = manifest.get("bin", [{}])[0].get("name", pkg) if is_bin else pkg.replace("-", "_")
        entry = cdir / src_rel
        _req(entry.is_file() and "#![forbid(unsafe_code)]" in _strip_comments(entry.read_text(encoding="utf-8")),
             f"unsafe policy in {pkg}")
        deps = _dep_names(manifest.get("dependencies")) | _dep_names(manifest.get("build-dependencies"))
        for tc in (manifest.get("target") or {}).values():
            if isinstance(tc, dict):
                deps |= _dep_names(tc.get("dependencies")) | _dep_names(tc.get("build-dependencies"))
        raw_deps[pkg] = deps
        pkg_meta[pkg] = {
            "dir": rel,
            "name": tname,
            "kind": ["bin" if is_bin else "lib"],
            "crate_types": ["bin" if is_bin else "lib"],
            "edition": manifest["package"]["edition"],
            "src_path": f"{rel}/{src_rel}",
            "all_deps": sorted(d.replace("-", "_") for d in deps),
        }

    edges = {p: sorted(d for d in ds if d in crate_dirs) for p, ds in raw_deps.items()}
    try:
        list(TopologicalSorter(edges).static_order())
    except CycleError as exc:
        raise ValueError("cycle") from exc
    for pkg, ds in edges.items():
        p_rel = Path(pkg_meta[pkg]["dir"])
        p_prov = _is_provider(pkg, p_rel)
        p_layer = _layer_of(pkg, p_rel)
        for dep in ds:
            d_rel = Path(pkg_meta[dep]["dir"])
            d_prov = _is_provider(dep, d_rel)
            d_layer = _layer_of(dep, d_rel)
            _req(not (p_prov and d_prov), f"sibling provider: {pkg} -> {dep}")
            _req(not (p_layer is not None and p_layer <= 3 and _is_legacy(dep, d_rel)),
                 f"legacy contamination: {pkg} -> {dep}")
            _req(not (not _is_cli(pkg, p_rel) and d_prov),
                 f"generic to provider (non-cli): {pkg} -> {dep}")
            _req(not (p_layer is not None and d_layer is not None and d_layer > p_layer),
                 f"layer inversion: {pkg} -> {dep}")

    _scan_cross_crate_escapes(root, crate_dirs)
    lock_pkgs = {p["name"] for p in tomllib.loads((root / "Cargo.lock").read_text(encoding="utf-8")).get("package", [])}
    _req(set(crate_dirs).issubset(lock_pkgs), "root Cargo.lock coverage")
    _validate_cargo_metadata(root, crate_dirs, pkg_meta, edges)
    return {"edges": edges, "packages": pkg_meta}


def _validate_cargo_metadata(root: Path, crate_dirs: dict[str, Path], pkg_meta: dict[str, dict],
                             edges: dict[str, list[str]]) -> None:
    """Run `cargo metadata --format-version=1 --frozen --offline` and enforce exact target & edge lists."""
    env = dict(bp.build_env(), CARGO_NET_OFFLINE="true")
    proc = subprocess.run(
        ["cargo", "metadata", "--format-version=1", "--frozen", "--offline",
         "--manifest-path", str(root / "Cargo.toml")],
        cwd=root, env=env, capture_output=True, text=True, timeout=60,
    )
    _req(proc.returncode == 0, f"cargo metadata failed: {proc.stderr.strip()[-400:]}")
    meta = json.loads(proc.stdout)
    ws_ids = set(meta.get("workspace_members") or [])
    ws_pkgs = {p["id"]: p for p in (meta.get("packages") or []) if p["id"] in ws_ids}
    id_to_name = {pid: p["name"] for pid, p in ws_pkgs.items()}
    _req(set(id_to_name.values()) == set(crate_dirs), "cargo metadata workspace member mismatch")

    for pid, pkg in ws_pkgs.items():
        name = pkg["name"]
        expected = pkg_meta[name]
        cdir = crate_dirs[name]
        non_test = []
        for tgt in pkg.get("targets") or []:
            kind = tgt.get("kind")
            _req(kind in (["lib"], ["bin"], ["test"]), f"undeclared target kind in {name}: {kind}")
            tpath = Path(tgt["src_path"]).resolve()
            if kind == ["test"]:
                try:
                    tpath.relative_to(cdir / "tests")
                except ValueError as exc:
                    raise ValueError(f"test target outside tests/ in {name}: {tpath}") from exc
                continue
            non_test.append(tgt)
        _req(len(non_test) == 1, f"unexpected target count in {name}: {[t.get('name') for t in non_test]}")
        tgt = non_test[0]
        _req(tgt["name"] == expected["name"], f"metadata target name mismatch ({name})")
        _req(tgt["kind"] == expected["kind"], f"metadata target kind mismatch ({name})")
        _req(tgt["crate_types"] == expected["crate_types"], f"metadata crate_types mismatch ({name})")
        _req(tgt["edition"] == expected["edition"], f"metadata edition mismatch ({name})")
        _req(Path(tgt["src_path"]).resolve() == (root / expected["src_path"]).resolve(),
             f"metadata src_path mismatch ({name})")

    resolved_edges: dict[str, list[str]] = {}
    for node in (meta.get("resolve") or {}).get("nodes") or []:
        nid = node["id"]
        if nid not in id_to_name:
            continue
        pname = id_to_name[nid]
        resolved_edges[pname] = sorted(id_to_name[d] for d in node.get("dependencies") or [] if d in id_to_name)
    _req(resolved_edges == edges, "cargo metadata resolved edges mismatch")


def _expected_stage_dir(pkg: str, ws_rel: str) -> str:
    if pkg == "forshor-cli":
        return "cli"
    if pkg == "forshor-schema":
        return "forshor_schema"
    if ws_rel.startswith("crates/kernel/"):
        kname = ws_rel.split("/", 2)[2]
        return f"kernel/{kname}"
    if ws_rel.startswith("crates/product/"):
        return ws_rel.split("/", 2)[2]
    if ws_rel.startswith("crates/components/"):
        return f"components/{ws_rel.split('/', 2)[2]}"
    if ws_rel.startswith("crates/providers/"):
        return f"providers/{ws_rel.split('/', 2)[2].replace('-', '_')}"
    if ws_rel.startswith("crates/legacy/"):
        return f"legacy/{ws_rel.split('/', 2)[2]}"
    if ws_rel.startswith("providers/"):
        return ws_rel.split("/", 1)[1].replace("-", "_")
    return pkg.replace("-", "_")


def _verify_argv_and_depinfo(pkg: str, meta: dict, art: dict, is_verus: bool) -> None:
    argv = art.get("argv")
    _req(isinstance(argv, list) and len(argv) >= 5 and all(isinstance(a, str) for a in argv),
         f"missing observed argv ({pkg})")
    _req("--edition=2021" in argv, f"missing --edition=2021 ({pkg})")
    has_ovf = any(
        (argv[i] == "-C" and i + 1 < len(argv) and argv[i + 1] in ("overflow-checks=yes", "overflow-checks=on"))
        or argv[i] in ("-Coverflow-checks=yes", "-Coverflow-checks=on")
        for i in range(len(argv))
    )
    _req(has_ovf, f"missing -C overflow-checks=yes ({pkg})")
    _req(not any("overflow-checks=off" in a or "overflow-checks=no" in a for a in argv),
         f"forbidden overflow-checks=off ({pkg})")
    _req(not any(a == "-l" or a.startswith("-l") for a in argv), f"forbidden -l flag ({pkg})")
    _req(not any("link-arg" in a for a in argv), f"forbidden link-arg flag ({pkg})")
    _req(any(a.startswith("--emit=dep-info=") for a in argv), f"missing --emit=dep-info ({pkg})")
    _req(f"--crate-name={meta['name']}" in argv, f"missing --crate-name ({pkg})")
    for i, tok in enumerate(argv):
        if tok == "-L":
            _req(i + 1 < len(argv) and argv[i + 1].startswith("dependency="), f"forbidden -L flag ({pkg})")
        elif tok.startswith("-L") and not tok.startswith("-Ldependency="):
            raise ValueError(f"forbidden -L flag ({pkg})")
    if is_verus:
        _req(art.get("compiler") == "verus" and Path(argv[0]).name == "verus", f"expected verus compiler ({pkg})")
        _req("--no-cheating" in argv, f"missing --no-cheating ({pkg})")
    else:
        _req(art.get("compiler") == "rustc" and Path(argv[0]).name == "rustc", f"expected rustc compiler ({pkg})")
        obs_ext = sorted(argv[i + 1].split("=", 1)[0] for i in range(len(argv) - 1) if argv[i] == "--extern")
        _req(obs_ext == meta["all_deps"], f"observed rustc --extern mismatch ({pkg})")

    dep_sha = art.get("dep_info_sha256")
    _req(isinstance(dep_sha, str) and len(dep_sha) == 64, f"missing dep_info_sha256 ({pkg})")
    deps = art.get("dep_info")
    _req(isinstance(deps, list) and len(deps) >= 1 and all(isinstance(p, str) for p in deps),
         f"missing dep_info list ({pkg})")
    sdir = _expected_stage_dir(pkg, meta["dir"])
    entry_rel = "cli/main.rs" if pkg == "forshor-cli" else f"{sdir}/src/lib.rs"
    _req(entry_rel in deps, f"dep_info missing crate root {entry_rel} ({pkg})")
    for dp in deps:
        _req(not dp.startswith("/") and ".." not in Path(dp).parts, f"dep_info path escape ({pkg}): {dp}")
        if pkg == "forshor-cli":
            _req(dp.startswith("cli/") or dp == "catalog.json", f"out-of-crate dep_info ({pkg}): {dp}")
        else:
            _req(dp.startswith(f"{sdir}/"), f"out-of-crate dep_info ({pkg}): {dp}")


def verify_product_build(ws_root: Path, manifest: dict, fixture_profile, fixture_lock_text: str,
                         *, expected_extern_digests: dict[str, str] | None = None,
                         check_disk: bool = True) -> dict:
    """Verify the 69-crate product Cargo+Verus build manifest & extern digests."""
    declared = declare_canonical_root(ws_root, fixture_profile, fixture_lock_text)
    pkg_meta = declared["packages"]
    product_pkgs = {p: m for p, m in pkg_meta.items() if p not in fixture_profile.dirs}
    artifacts = manifest.get("artifacts")
    _req(isinstance(artifacts, dict) and set(artifacts) == set(product_pkgs), "product artifact coverage")

    verus_checks = manifest.get("verus_checks")
    _req(isinstance(verus_checks, dict) and set(verus_checks) == set(EXPECTED_VERUS_CRATES),
         "verus crate coverage")
    for vc, cnt in verus_checks.items():
        _req(isinstance(cnt, int) and cnt > 0, f"vacuous verus count: {vc}")
    _req(manifest.get("compiler_warnings") == [], "compiler_warnings must be empty")

    transport = manifest.get("transport_extern_digests") or {}
    lib_digests: dict[str, str] = {k: v for k, v in transport.items()}
    for pkg, art in artifacts.items():
        if art.get("kind") == ["lib"]:
            lib_digests[pkg.replace("-", "_")] = art["artifact_sha256"]

    for pkg, meta in sorted(product_pkgs.items()):
        art = artifacts[pkg]
        for field in ("name", "kind", "crate_types", "edition", "src_path"):
            _req(art.get(field) == meta[field], f"target identity mismatch ({pkg}.{field})")
        _verify_argv_and_depinfo(pkg, meta, art, pkg in EXPECTED_VERUS_CRATES)
        ext = art.get("externs")
        _req(isinstance(ext, dict) and sorted(ext) == meta["all_deps"],
             f"declared extern coverage mismatch ({pkg})")
        for dep_rust, info in ext.items():
            sha_val = info.get("sha256")
            _req(isinstance(sha_val, str) and len(sha_val) == 64, f"invalid extern digest ({pkg}->{dep_rust})")
            _req(dep_rust in lib_digests and sha_val == lib_digests[dep_rust],
                 f"warm extern digest mismatch ({pkg}->{dep_rust})")
            if expected_extern_digests is not None and dep_rust in expected_extern_digests:
                _req(sha_val == expected_extern_digests[dep_rust],
                     f"warm extern digest mismatch vs baseline ({pkg}->{dep_rust})")
            if check_disk:
                ext_path = Path(info["path"])
                _req(ext_path.is_file() and digest(ext_path) == sha_val,
                     f"on-disk extern digest mismatch ({pkg}->{dep_rust})")
        if check_disk:
            ap = Path(art["artifact_path"])
            _req(ap.is_file() and digest(ap) == art["artifact_sha256"],
                 f"on-disk artifact digest mismatch ({pkg})")

    mut_total = manifest.get("mutants_rejected", 0)
    if manifest.get("adverse") or mut_total > 0:
        mbc = manifest.get("mutants_by_crate")
        _req(isinstance(mbc, dict) and set(mbc) == set(EXPECTED_VERUS_CRATES),
             "per-crate mutant coverage must cover all 29 Verus crates")
        for vc in EXPECTED_VERUS_CRATES:
            _req(isinstance(mbc[vc], int) and mbc[vc] >= 1, f"missing Verus mutant coverage for {vc}")
        _req(sum(mbc.values()) == mut_total, "mutants_by_crate sum mismatch")
        mut_steps = [s for s in (manifest.get("steps") or []) if str(s.get("label", "")).startswith("mutant_")]
        _req(len(mut_steps) == mut_total and all(s.get("code") == 1 for s in mut_steps),
             "surviving or missing mutant step")

    cli_art = artifacts["forshor-cli"]
    _req(manifest.get("binary_sha256") == cli_art["artifact_sha256"], "binary digest mismatch")

    for s5c in S5_AENEAS_CRATES:
        key = f"{s5c}_source_sha256"
        s5_sha = manifest.get(key)
        _req(isinstance(s5_sha, str) and len(s5_sha) == 64, f"missing or invalid {key}")
        if check_disk:
            src_p = ws_root / "crates/kernel" / s5c / "src/lib.rs"
            _req(src_p.is_file() and digest(src_p) == s5_sha, f"on-disk source digest mismatch ({key})")
    return {"verified_crates": len(product_pkgs), "verus_crates": len(verus_checks), "extern_digests": lib_digests}
