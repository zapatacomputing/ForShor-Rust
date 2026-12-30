"""Static crate layout, catalog generator & offline transport staging for build_verified.py."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tomllib

WS = Path(__file__).resolve().parent.parent


def resolve_cargo_home() -> Path:
    for var in ("FORSHOR_CARGO_HOME", "CARGO_HOME"):
        val = os.environ.get(var, "").strip()
        if val:
            return Path(val).expanduser().resolve()
    return (Path.home() / ".cargo").resolve()


def resolve_rustup_home() -> Path:
    for var in ("FORSHOR_RUSTUP_HOME", "RUSTUP_HOME"):
        val = os.environ.get(var, "").strip()
        if val:
            return Path(val).expanduser().resolve()
    return (Path.home() / ".rustup").resolve()


def resolve_verus_dir() -> Path:
    env_verus = os.environ.get("FORSHOR_VERUS_DIR", "").strip()
    if env_verus:
        return Path(env_verus).expanduser().resolve()
    found = shutil.which("verus")
    if found:
        return Path(found).resolve().parent
    return (Path.home() / ".verus").resolve()


def detect_host_platform() -> tuple[str, str]:
    sys_name = platform.system()
    mach = platform.machine().lower()
    if sys_name == "Darwin" and mach in ("arm64", "aarch64"):
        return "1.100.1-aarch64-apple-darwin", "verus-arm64-macos"
    if sys_name == "Linux" and mach in ("x86_64", "amd64"):
        return "1.100.1-x86_64-unknown-linux-gnu", "verus-x86-linux"
    raise RuntimeError(f"unsupported host platform: {sys_name}/{mach}")


CARGO_HOME = resolve_cargo_home()
TOOLCHAIN, VERUS_SUBDIR = detect_host_platform()
FLAGS = ["--edition=2021", "-C", "overflow-checks=yes", "-C", "opt-level=3", "-C", "strip=debuginfo"]

VERUS_CRATES = [
    ('dispatch', []),
    ('product_kernel', []),
    ('tariffs', []),
    ('wide_check', []),
    ('column_check', ['product_kernel']),
    ('guard', ['product_kernel', 'dispatch', 'tariffs', 'wide_check']),
    ('borrow_primitive', []),
    ('method_rules', []),
    ('exact_budget', []),
    ('native_guards', []),
    ('order_finding_s5', []),
    ('pebble', []),
    ('gadget_dag_core', []),
    ('rns_arith_s5_core', []),
    ('f2_phase_verus', []),
    ('forshor-kernel-op-ir', []),
    ('forshor-kernel-toomcook-fast', []),
    ('forshor-kernel-windowed', []),
    ('b3_atlas', []),
    ('design_fold', []),
    ('design_decode', []),
    ('exact_ledger', []),
    ('adder_split', []),
    ('b2u_kick', []),
    ('hrs_signed_leaf', []),
    ('expander_check', []),
    ('forshor-kernel-merged-window', []),
    ('forshor-kernel-anf-window', []),
    ('forshor-kernel-mb-linear-qft', []),
    ('forshor-kernel-ip-modmul', []),
    ('forshor-kernel-synth-seven', []),
    ('census_budget', []),
    ('quotient_width', []),
    ('dirty_adder', []),
]

MODERN_CRATES = [
    "native_words",
    "native_channel14",
    "native_ccx14",
    "native_lowering",
    "native_param",
    "native_j5param",
    "native_triple",
    "native_driver12",
    "native_assembly",
    "native_compare12",
    "native_literal",
    "native_catalytic",
    "native_kick12",
    "native_catalyst12",
]

EXTRA_PROVIDER_CRATES = []

LEGACY_CRATES = [
    "legacy_shared",
    "forshor_legacy_compat",
    "native_census",
    "native_synthesis",
    "native_borrow",
    "native_grow",
    "native_rounds",
    "native_taps",
    "native_controlled",
    "native_kicks",
    "native_hrs",
    "native_sliced",
    "native_j5hybrid",
]

MODULAR_CORE_CRATES = [
    ('forshor-components', 'crates/forshor-components', 'forshor_components'),
    ('forshor-consumer-qft-readout', 'crates/components/forshor-consumer-qft-readout', 'components/forshor-consumer-qft-readout'),
    ('forshor-consumer-ctrl-modmul', 'crates/components/forshor-consumer-ctrl-modmul', 'components/forshor-consumer-ctrl-modmul'),
    ('forshor-cost', 'crates/forshor-cost', 'forshor_cost'),
    ('forshor-receipt', 'crates/forshor-receipt', 'forshor_receipt'),
]

MODULAR_PROVIDER_CRATES = [
    ('forshor-provider-adder-takahashi-dirty', 'providers/forshor-provider-adder-takahashi-dirty', 'forshor_provider_adder_takahashi_dirty'),
    ('forshor-provider-phase-baseline', 'providers/forshor-provider-phase-baseline', 'forshor_provider_phase_baseline'),
    ('forshor-provider-phase-ext', 'providers/forshor-provider-phase-ext', 'forshor_provider_phase_ext'),
    ('forshor-provider-f2-phase-trace', 'providers/forshor-provider-f2-phase-trace', 'forshor_provider_f2_phase_trace'),
    ('forshor-provider-ip-modmul', 'providers/forshor-provider-ip-modmul', 'forshor_provider_ip_modmul'),
    ('forshor-provider-lookup-anf', 'providers/forshor-provider-lookup-anf', 'forshor_provider_lookup_anf'),
    ('forshor-provider-mb-linear-qft', 'providers/forshor-provider-mb-linear-qft', 'forshor_provider_mb_linear_qft'),
    ('forshor-provider-merged-window', 'providers/forshor-provider-merged-window', 'forshor_provider_merged_window'),
    ('forshor-provider-pinned-site', 'providers/forshor-provider-pinned-site', 'forshor_provider_pinned_site'),
    ('forshor-provider-windowed-modexp', 'providers/forshor-provider-windowed-modexp', 'forshor_provider_windowed_modexp'),
    ('forshor-provider-multiplier-reference', 'providers/forshor-provider-multiplier-reference', 'forshor_provider_multiplier_reference'),
    ('forshor-provider-multiplier-split', 'providers/forshor-provider-multiplier-split', 'forshor_provider_multiplier_split'),
    ('forshor-provider-multiplier-quotient', 'providers/forshor-provider-multiplier-quotient', 'forshor_provider_multiplier_quotient'),
]

MODULAR_CRATES = MODULAR_CORE_CRATES + MODULAR_PROVIDER_CRATES


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_tools() -> tuple[Path, Path]:
    return resolve_verus_dir(), resolve_rustup_home()


def build_env() -> dict[str, str]:
    verus_dir, rustup_home = resolve_tools()
    cargo_home = resolve_cargo_home()
    tc_dir = rustup_home / "toolchains" / TOOLCHAIN
    tc_bin = tc_dir / "bin"
    tc_lib = tc_dir / "lib"
    path_parts: list[str] = [str(tc_bin)]
    cargo_bin = cargo_home / "bin"
    if cargo_bin.is_dir():
        path_parts.append(str(cargo_bin))
    home_cargo_bin = Path.home() / ".cargo/bin"
    if home_cargo_bin.is_dir() and str(home_cargo_bin) not in path_parts:
        path_parts.append(str(home_cargo_bin))
    path_parts.extend(["/usr/bin", "/bin"])
    env = {k: os.environ[k] for k in ("HOME", "TMPDIR") if k in os.environ}
    env.update(
        PATH=":".join(path_parts),
        CARGO_HOME=str(cargo_home),
        RUSTUP_HOME=str(rustup_home),
        RUSTUP_TOOLCHAIN=TOOLCHAIN,
        VERUS_Z3_PATH=str(verus_dir / "z3"),
        LC_ALL="C",
    )
    if platform.system() == "Darwin" and tc_lib.is_dir():
        env["DYLD_FALLBACK_LIBRARY_PATH"] = f"{tc_lib}:/usr/lib"
    return env


def generate_catalog_index(stage: Path, catalog_src: Path) -> None:
    catalog_dst = stage / "catalog.json"
    shutil.copy2(catalog_src, catalog_dst)
    blob = bytearray(b"[")
    seen: set[str] = set()
    lines = ['fn head(key:&str)->Option<Value> { let raw:&[u8]=match key {']
    for item in json.loads(catalog_dst.read_bytes()):
        code = item["id"]
        if not re.fullmatch(r"[0-9a-f]{40}", code) or code in seen:
            raise ValueError("non-unique or malformed catalog head id")
        if seen:
            blob.extend(b",")
        seen.add(code)
        start = len(blob)
        blob.extend(json.dumps(item, sort_keys=True, separators=(",", ":"), allow_nan=False).encode())
        lines.append(f'"{code}" => &CATALOG[{start}..{len(blob)}],')
    catalog_dst.write_bytes(blob + b"]\n")
    lines.append('_=>return None, }; Some(serde_json::from_slice(raw).expect("frozen row")) }')
    (stage / "cli/index.rs").write_text("\n".join(lines) + "\n", encoding="utf-8")


def stage_transport_cargo(stage: Path, env: dict[str, str]) -> tuple[dict[str, Path], list[Path]]:
    """Build only the pinned external transport crates offline."""
    dst = stage / "_deps_stage"
    (dst / "src").mkdir(parents=True)
    (dst / "src/lib.rs").write_text(
        "pub use num_bigint; pub use num_traits; pub use serde; pub use serde_json; pub use sha2;\n",
        encoding="utf-8",
    )
    (dst / "Cargo.toml").write_text(
        '[workspace]\n\n[package]\nname = "forshor_transport_deps"\nversion = "0.1.0"\nedition = "2021"\npublish = false\n\n'
        '[dependencies]\nnum-bigint = "0.4"\nnum-traits = "0.2"\n'
        'serde = { version = "1", features = ["derive"] }\n'
        'serde_json = { version = "1", features = ["raw_value", "arbitrary_precision"] }\n'
        'sha2 = "0.10"\n\n[profile.release]\noverflow-checks = true\n',
        encoding="utf-8",
    )
    shutil.copy2(WS / "Cargo.lock.transport", dst / "Cargo.lock")
    cargo_env = dict(
        env,
        RUSTFLAGS=(
            f"--remap-path-prefix={stage}=. "
            f"--remap-path-prefix={resolve_cargo_home()}=/cargo "
            f"--remap-path-prefix={resolve_rustup_home()}=/rustup"
        ),
    )
    proc = subprocess.run(
        ["cargo", "build", "--release", "--locked", "--offline", "-j2", "--message-format=json"],
        cwd=dst, env=cargo_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180,
    )
    (stage / "cargo_deps.log").write_bytes(proc.stdout)
    if proc.returncode != 0:
        raise RuntimeError(f"cargo transport deps failed:\n{proc.stdout.decode()[-2000:]}")
    required = {"serde", "serde_json", "sha2", "num_bigint", "num_integer", "num_traits"}
    deps: dict[str, Path] = {}
    search: set[Path] = set()
    for line in proc.stdout.splitlines():
        if not line.startswith(b"{"):
            continue
        ev = json.loads(line)
        if ev.get("reason") != "compiler-artifact":
            continue
        name = ev["target"]["name"]
        if name in required:
            deps[name], = [Path(p) for p in ev["filenames"] if p.endswith(".rlib")]
        if name != "forshor_transport_deps":
            search.update(Path(p).parent for p in ev["filenames"] if p.endswith((".rlib", ".dylib", ".so")))
    if set(deps) != required:
        raise RuntimeError(f"incomplete transport deps: got {set(deps)}")
    return deps, sorted(search)


def declared_externs(toml_path: Path, available: dict[str, Path], stage: Path) -> tuple[list[str], dict[str, dict]]:
    """Return ONLY dependencies declared in Cargo.toml, plus SHA-256 extern map."""
    data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
    selected: dict[str, Path] = {}
    for dep_key in (data.get("dependencies") or {}):
        rust_name = dep_key.replace("-", "_")
        if rust_name not in available:
            raise RuntimeError(f"{toml_path}: declared dep {dep_key!r} ({rust_name}) not yet built")
        selected[rust_name] = available[rust_name]
    args: list[str] = []
    meta: dict[str, dict] = {}
    for k, p in sorted(selected.items()):
        try:
            rel_p = str(p.relative_to(stage))
        except ValueError:
            rel_p = str(p)
        args.extend(["--extern", f"{k}={rel_p}"])
        meta[k] = {"path": str(p), "sha256": sha(p)}
    return args, meta
