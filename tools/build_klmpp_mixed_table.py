#!/usr/bin/env python3
"""Build the pinned mixed-fallback table (exact dyadic sampler data) from the pinned klmpp-fast panel.

Off-line tool, never on the hot path. Reads the panel read-only and refuses unless `SHA256SUMS`
is the pinned one and every file it reads or runs matches its `SHA256SUMS` line (the source pin
helpers are shared with `build_sampled_mean_table.py`).

One row per grid precision eps = 10^-k of the panel's `mixed` protocols (2,048 angles each):
  * k_grid                  eps as "p/q".
  * mean_T                  the measured mean expected T: copied byte for byte from the `mixed` row
                            of `sampled_mean_v1.json` (pinned in pin.json), after checking that it
                            equals the mean of the certified upper ends recomputed here. It is the
                            only column that prices a site.
  * draw_bits               the largest m over every weight p/2^m of every angle's protocol: one
                            uniform integer of draw_bits bits selects a component exactly. It is the
                            empirical maximum over the pinned 2,048-angle panel, not a proven bound:
                            an out-of-panel protocol needing more bits is refused when it is selected
                            or emitted (the Rust `SamplerDecl::select` / `admits_weight`), never rounded.
  * certified_max           the largest stored certificate (generalised Thm 3.17 bound on the
                            diamond distance of the averaged channel); refused unless < eps.
  * max_component_distance  the largest certified diamond distance of one component alone
                            (one projective word with its fallback word, run without re-drawing),
                            recomputed from the words by the synthesis kernel's own certifier. It is
                            the worst case over ALL components of all angles: a fixed seed may select
                            any component, so only the worst case is a sound deterministic bound. At
                            coarse k it can exceed the site eps (a tiny-weight diagonal word); a fixed
                            seed then cannot meet the pool and takes the over-pool refusal or fallback.
  * expected_T_max          the largest per-angle certified upper end of expected T (evidence).
  * expected_T_hi           the upper end of the panel's 95% bootstrap interval of mean expected T
                            (evidence): the panel's own resamples (PCG64 seed 5701, 10,000 x 2,048
                            counts), each resample mean computed exactly from the certified upper
                            ends, then linear interpolation at exactly 39/40.
Floats in `summary.csv` only cross-check these values.

Kernel: before certifying components the tool runs the original `klmpp_synth` source and the
klmpp-fast source on the klmpp-fast pilot subset and compares the full results (words, weights,
T counts, certificates) byte for byte. klmpp-fast is used only if they are identical; otherwise
the original source certifies the components.

Extension: finer rows (k = 16..60) come from a second pinned panel; this tool will read both and
write one merged table under a new name (same schema, its own pin entry). The Rust parser refuses
a duplicate k.

Usage:
  python3 tools/build_klmpp_mixed_table.py --panel DIR --original DIR [--python PY] [--workers N] [--check]
  --original DIR (or FORSHOR_KLMPP_ORIGINAL): the original klmpp_synth checkout; required, no default.
  --python PY (or FORSHOR_KLMPP_PYTHON): interpreter with the synthesis dependencies; default this one.
  FORSHOR_KLMPP_PANEL: the panel directory.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from fractions import Fraction
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))

import build_sampled_mean_table as bsm  # noqa: E402  (shared source pins and exact helpers)

SCHEMA = "forshor.klmpp_mixed/v1"
ORIGINAL_ENV = "FORSHOR_KLMPP_ORIGINAL"
PYTHON_ENV = "FORSHOR_KLMPP_PYTHON"
FAST = "klmpp-fast"
PILOT = f"{FAST}/tests/data/pilot_subset.json"
VALIDATION = "results/validation.txt"
BOOT_SEED, BOOT_REPS = 5701, 10_000  # the panel's angle bootstrap (results/manifest.json)
BOOT_Q = Fraction(39, 40)
REL_TOL = 1e-10  # float cross-check tolerance
VALIDATION_LINES = {
    "identical_pairs": "1440 identical pairs",
    "original_replay": "Verified 6144 protocols at k = [12]",
    "fast_replay": "Verified 43008 protocols at k = [4, 6, 8, 10, 12, 14, 15]",
}
BASIS = (
    "mean_T is the measured mean expected T of the panel's mixed protocols at eps = k_grid "
    "(the mixed row of sampled_mean_v1.json, byte for byte) and is the only column that prices a site. "
    "draw_bits is the largest m over every exact dyadic weight p/2^m, so one uniform integer of draw_bits bits "
    "selects a component exactly; it is the empirical maximum over the pinned panel, not a proven bound, and a "
    "protocol needing more bits is refused when selected or emitted, never rounded. certified_max is the largest certified diamond distance of an averaged channel "
    "(strictly below k_grid). max_component_distance is the largest certified diamond distance of a single "
    "component run without re-drawing, the worst case over every component (a fixed seed may select any); "
    "at coarse k it can exceed k_grid. expected_T_max (largest per-angle certified upper end) and "
    "expected_T_hi (97.5% point of the panel's bootstrap of the mean, computed exactly) are evidence only."
)

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data/synthesis/klmpp-mixed-v1.json"
EMBEDDED = ROOT / "crates/forshor-schema/src/klmpp-mixed-v1.json"
SAMPLED_MEAN = ROOT / "data/synthesis/sampled_mean_v1.json"
PIN = ROOT / "data/synthesis/pin.json"


class KernelError(RuntimeError):
    pass


# ---------------------------------------------------------------- source pins

def verify_listed(panel: Path, names) -> dict[str, str]:
    """SHA-check further panel files (after `bsm.verify_sources` pinned SHA256SUMS)."""
    return bsm.check_sums(panel, names)


def fast_files(panel: Path) -> list[str]:
    """Every klmpp-fast file the kernel workers import or read."""
    names = [n for n in bsm.read_sums(panel) if n.startswith(f"{FAST}/src/")]
    return sorted(names + [f"{FAST}/bench/run.py", f"{FAST}/bench/valid.json", PILOT])


def check_validation_record(panel: Path) -> dict[str, str]:
    """The pinned validation record must report the identical-pair and replay checks."""
    verify_listed(panel, [VALIDATION])
    text = (Path(panel) / VALIDATION).read_text(encoding="utf-8")
    for key, line in VALIDATION_LINES.items():
        if line not in text.splitlines():
            raise bsm.PanelError(f"{VALIDATION} lacks the line {line!r}")
    return dict(VALIDATION_LINES)


def grid_k(eps: Fraction) -> int:
    """k with eps == 10^-k, else PanelError."""
    if eps.numerator != 1 or eps.denominator < 10:
        raise bsm.PanelError(f"{eps} is not a grid precision 10^-k")
    k = len(str(eps.denominator)) - 1
    if 10 ** k != eps.denominator:
        raise bsm.PanelError(f"{eps} is not a grid precision 10^-k")
    return k


def exponent2(w: Fraction) -> int:
    """m with w = p/2^m in lowest terms, else PanelError."""
    d = w.denominator
    if d & (d - 1):
        raise bsm.PanelError(f"weight {w} is not dyadic")
    return d.bit_length() - 1


# ---------------------------------------------------------------- protocol columns

def scan_protocols(panel: Path) -> dict[int, dict]:
    """Per k: draw bits, certified max, expected-T max and per-angle upper ends of the mixed rows."""
    panel = Path(panel)
    bsm.verify_sources(panel)
    out: dict[int, dict] = {}
    with zipfile.ZipFile(panel / "protocols.zip") as z:
        names = sorted(n for n in z.namelist() if bsm.SWEEP.match(n))
        if not names:
            raise bsm.PanelError("no sweep protocol files")
        for name in names:
            for rec in json.loads(gzip.decompress(z.read(name)))["rows"]:
                if rec["mode"] != "mixed":
                    continue
                k = int(rec["k"])
                if int(bsm.SWEEP.match(name).group(1)) != k:
                    raise bsm.PanelError(f"{name} holds k={k}")
                eps = Fraction(1, 10 ** k)
                s = out.setdefault(k, {"n": 0, "draw_bits": 0,
                                       "certified_max": Fraction(0), "expected_T_max": Fraction(0),
                                       "hi": {}, "files": set()})
                ident = int(rec["id"])
                if ident in s["hi"]:
                    raise bsm.PanelError(f"duplicate angle {ident} at k={k}")
                weights = [Fraction(c[0]) for c in rec["program"]]
                if not weights or any(w <= 0 for w in weights) or sum(weights) != 1:
                    raise bsm.PanelError(f"weights of id {ident} k {k} are not a distribution")
                m = max(exponent2(w) for w in weights)
                cert = Fraction(rec["certified"])
                if not 0 < cert < eps:
                    raise bsm.PanelError(f"certificate {cert} of id {ident} k {k} is not strictly below {eps}")
                lo, hi = (Fraction(v) for v in rec["expected_interval"])
                if lo > hi:
                    raise bsm.PanelError(f"empty expected-T interval for id {ident} k {k}")
                s["n"] += 1
                s["draw_bits"] = max(s["draw_bits"], m)
                s["certified_max"] = max(s["certified_max"], cert)
                s["expected_T_max"] = max(s["expected_T_max"], hi)
                s["hi"][ident] = hi
                s["files"].add(name)
    counts = {s["n"] for s in out.values()}
    if len(counts) != 1:
        raise bsm.PanelError(f"uneven angle counts {sorted(counts)}")
    return out


def percentile_linear(xs, q: Fraction) -> Fraction:
    """numpy's `linear` percentile, exact: index q*(n-1), linear interpolation between neighbours."""
    xs = sorted(xs)
    h = Fraction(q) * (len(xs) - 1)
    i = math.floor(h)
    if i + 1 >= len(xs):
        return Fraction(xs[-1])
    return xs[i] + (h - i) * (xs[i + 1] - xs[i])


def boot_counts(n: int):
    """The panel's resample counts (klmpp-fast bench/analyze.py `boot_weights` times n)."""
    import numpy as np

    rng = np.random.Generator(np.random.PCG64(BOOT_SEED))
    m = np.empty((BOOT_REPS, n), dtype=np.int64)
    for r in m:
        r[:] = np.bincount(rng.integers(n, size=n), minlength=n)
    return m


def numpy_version() -> str:
    import numpy as np

    return np.__version__


def bootstrap_hi(hi: dict[int, Fraction], counts) -> Fraction:
    """Exact 97.5% point of the bootstrap of the mean of the per-angle upper ends."""
    import numpy as np

    ids = sorted(hi)
    if ids != list(range(len(ids))):
        raise bsm.PanelError("angle ids are not 0..n-1")
    n = len(ids)
    den = 1
    for i in ids:
        den = den * hi[i].denominator // math.gcd(den, hi[i].denominator)
    nums = np.array([hi[i].numerator * (den // hi[i].denominator) for i in ids], dtype=object)
    sums = counts.astype(object) @ nums  # exact integer resample sums
    return percentile_linear([Fraction(int(s), den * n) for s in sums], BOOT_Q)


# ---------------------------------------------------------------- kernel workers

def kernel_python() -> str:
    """Interpreter with the synthesis dependencies (mpmath, pygridsynth): FORSHOR_KLMPP_PYTHON or this one."""
    return os.environ.get(PYTHON_ENV) or sys.executable


def original_src() -> Path:
    """`src/` of the original klmpp_synth checkout named by FORSHOR_KLMPP_ORIGINAL (no default)."""
    root = os.environ.get(ORIGINAL_ENV)
    if not root:
        raise KernelError(f"set {ORIGINAL_ENV} (or pass --original) to the original klmpp_synth checkout")
    src = Path(root) / "src"
    if not (src / "klmpp_synth/__init__.py").is_file():
        raise KernelError(f"{ORIGINAL_ENV}={root} has no src/klmpp_synth")
    return src


def kernels_available(panel: Path) -> bool:
    try:
        original_src()
    except KernelError:
        return False
    return (Path(panel) / FAST / "src/klmpp_synth/__init__.py").is_file() and Path(kernel_python()).exists()


def run_worker(src: Path, args: list[str]) -> dict:
    env = dict(os.environ, PYTHONPATH=str(src))
    proc = subprocess.run([kernel_python(), "-B", "-s", str(Path(__file__).resolve()), "--worker", *args],
                          env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        raise KernelError(f"worker {args[0]} under {src} failed:\n{proc.stderr[-4000:]}")
    out = json.loads(proc.stdout)
    if Path(out["module"]).resolve() != (src / "klmpp_synth/__init__.py").resolve():
        raise KernelError(f"worker imported {out['module']}, not {src}")
    return out


def compare_kernels(panel: Path) -> dict:
    """Run both sources on the pilot subset; identical iff the canonical result bytes are equal."""
    panel = Path(panel)
    bsm.verify_sources(panel)
    verify_listed(panel, fast_files(panel))
    pilot = str(panel / PILOT)
    res = {}
    for name, src in (("original", original_src()), ("fast", panel / FAST / "src")):
        out = run_worker(src, ["pilot", pilot])
        res[name] = json.dumps(out["rows"], sort_keys=True, separators=(",", ":")).encode()
    return {"rows": len(json.loads(res["fast"])), "identical": res["fast"] == res["original"],
            "fast_sha256": hashlib.sha256(res["fast"]).hexdigest(),
            "original_sha256": hashlib.sha256(res["original"]).hexdigest()}


def component_distances(panel: Path, src: Path, scan: dict, workers: int) -> dict[int, Fraction]:
    """Per k, the largest certified distance of one component, from the words (kernel's certifier)."""
    jobs = sorted(f for s in scan.values() for f in s["files"])
    chunks = [jobs[i:i + 4] for i in range(0, len(jobs), 4)]
    with ThreadPoolExecutor(max_workers=workers) as ex:
        results = list(ex.map(lambda c: run_worker(src, ["components", str(panel), *c]), chunks))
    out: dict[int, Fraction] = {}
    seen: dict[int, int] = {}
    for r in results:
        for k, (mx, n) in r["max"].items():
            k = int(k)
            out[k] = max(out.get(k, Fraction(0)), Fraction(mx))
            seen[k] = seen.get(k, 0) + n
    for k, s in scan.items():
        if seen.get(k) != s["n"]:
            raise bsm.PanelError(f"component certification covered {seen.get(k)} of {s['n']} angles at k={k}")
    return out


def _signature(x):
    """Canonical JSON form of a kernel result (dataclasses, tuples, intervals, Fractions)."""
    if isinstance(x, (tuple, list)):
        return [_signature(v) for v in x]
    if hasattr(x, "__dataclass_fields__"):
        return {f: _signature(getattr(x, f)) for f in x.__dataclass_fields__}
    if hasattr(x, "_mpi_"):
        from klmpp_synth.exact.certify import interval_endpoints

        return [str(v) for v in interval_endpoints(x)]
    if isinstance(x, Fraction):
        return str(x)
    return x


def worker_main(argv: list[str]) -> int:
    import klmpp_synth

    mode, rest = argv[0], argv[1:]
    out = {"module": klmpp_synth.__file__}
    if mode == "pilot":
        rows = json.loads(Path(rest[0]).read_text(encoding="utf-8"))["rows"]
        sig = []
        for r in rows:
            turn, eps = Fraction(r["turn"]), Fraction(r["eps"])
            fn = {"direct": klmpp_synth.rs_word_info, "fallback": klmpp_synth.fallback,
                  "mixed_fallback": klmpp_synth.mixed_fallback}[r["method"]]
            sig.append({"index": r["index"], "method": r["method"], "result": _signature(fn(turn, eps))})
        out["rows"] = sig
    elif mode == "components":
        from klmpp_synth.exact.certify import interval_endpoints
        from klmpp_synth.synth.common import certify_fallback_channel

        panel = Path(rest[0])
        sys.path.insert(0, str(panel / FAST / "bench"))
        from run import panel as angles_of, target  # the panel's own radian -> dyadic turn conversion

        angles = angles_of()
        mx: dict[int, list] = {}
        with zipfile.ZipFile(panel / "protocols.zip") as z:
            for name in rest[1:]:
                for rec in json.loads(gzip.decompress(z.read(name)))["rows"]:
                    if rec["mode"] != "mixed":
                        continue
                    k = int(rec["k"])
                    eps = Fraction(1, 10 ** k)
                    turn, _gap = target(angles[int(rec["id"])])
                    best = Fraction(0)
                    for _w, proj, fb, ft in rec["program"]:
                        c = certify_fallback_channel(turn, proj, fb, None if ft is None else Fraction(ft), eps)
                        best = max(best, interval_endpoints(c.eps)[1])
                    cur = mx.setdefault(k, [Fraction(0), 0])
                    cur[0] = max(cur[0], best)
                    cur[1] += 1
        out["max"] = {str(k): [str(v), n] for k, (v, n) in mx.items()}
    else:
        raise SystemExit(f"unknown worker {mode}")
    sys.stdout.write(json.dumps(out, sort_keys=True))
    return 0


# ---------------------------------------------------------------- table

def sampled_mean_mixed() -> tuple[dict[int, str], dict]:
    """The `mixed` mean_T strings of the pinned sampled-mean table (pin checked first)."""
    raw = SAMPLED_MEAN.read_bytes()
    pin = json.loads(PIN.read_text(encoding="utf-8"))["sampledMean"]
    if hashlib.sha256(raw).hexdigest() != pin["fileSha256"]:
        raise bsm.SourceMismatch("sampled_mean_v1.json does not match its pin")
    t = json.loads(raw)
    return {r["k"]: r["mean_T"] for r in t["rows"] if r["mode"] == "mixed"}, t


def build(panel, workers: int = 8) -> dict:
    panel = Path(panel)
    pins = bsm.verify_sources(panel)
    pins.update(verify_listed(panel, fast_files(panel)))
    validation = check_validation_record(panel)
    pins.update(verify_listed(panel, [VALIDATION]))
    cmp = compare_kernels(panel)
    kernel = FAST if cmp["identical"] else "original"
    src = panel / FAST / "src" if cmp["identical"] else original_src()
    mixed_mean, sm = sampled_mean_mixed()
    if sm["source_sha256"] != {k: pins[k] for k in sm["source_sha256"]}:
        raise bsm.SourceMismatch("sampled_mean_v1.json was built from another panel")
    scan = scan_protocols(panel)
    summary = bsm.summary_expected(panel)
    with open(panel / "results/summary.csv", newline="") as fh:
        floats = {int(r["k"]): r for r in csv.DictReader(fh) if r["mode"] == "mixed"}
    dist = component_distances(panel, src, scan, workers)
    counts = boot_counts(next(iter(scan.values()))["n"])
    rows = []
    for k in sorted(scan):
        s = scan[k]
        n = s["n"]
        mean_hi = sum(s["hi"].values(), Fraction(0)) / n
        if bsm._s(mean_hi) != mixed_mean[k]:
            raise bsm.PanelError(f"sampled-mean mixed row k={k} is not the mean of the certified upper ends")
        e_hi = bootstrap_hi(s["hi"], counts)
        f = floats[k]
        for name, val in (("expected_hi", e_hi), ("maximum", s["expected_T_max"]), ("max_error", s["certified_max"])):
            if bsm._rel(float(val), float(f[name])) > REL_TOL:
                raise bsm.PanelError(f"summary.csv {name} disagrees at k={k}: {float(val)} vs {f[name]}")
        if bsm._rel(float(mean_hi), summary[("mixed", k)]) > REL_TOL:
            raise bsm.PanelError(f"summary.csv expected disagrees at k={k}")
        if not dist[k] > s["certified_max"]:
            raise bsm.PanelError(f"component distance at k={k} is not above the mixture certificate")
        rows.append({"k_grid": bsm._s(Fraction(1, 10 ** k)), "mean_T": mixed_mean[k],
                     "expected_T_hi": bsm._s(e_hi), "expected_T_max": bsm._s(s["expected_T_max"]),
                     "max_component_distance": bsm._s(dist[k]), "draw_bits": s["draw_bits"],
                     "certified_max": bsm._s(s["certified_max"])})
    return {"schema": SCHEMA, "basis": BASIS, "source_sha256": pins, "n_angles": counts.shape[1],
            "kernel": {"used": kernel, "pilot_rows": cmp["rows"], "pilot_identical": cmp["identical"],
                       "pilot_result_sha256": {"klmpp-fast": cmp["fast_sha256"], "original": cmp["original_sha256"]},
                       "validation_record": validation},
            "bootstrap": {"seed": BOOT_SEED, "resamples": BOOT_REPS, "generator": "numpy PCG64",
                          "numpy": numpy_version(),
                          "point": bsm._s(BOOT_Q)},
            "rows": rows}


def pin_entry(raw: bytes, table: dict) -> dict:
    return {"file": OUT.name, "schema": SCHEMA, "fileSha256": hashlib.sha256(raw).hexdigest(),
            "sampledMeanSha256": hashlib.sha256(SAMPLED_MEAN.read_bytes()).hexdigest(),
            "sourceSha256": table["source_sha256"]}


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["--worker"]:
        return worker_main(argv[1:])
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--panel", default=os.environ.get(bsm.PANEL_ENV))
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--check", action="store_true", help="rebuild and compare, write nothing")
    ap.add_argument("--original", help=f"original klmpp_synth checkout (else {ORIGINAL_ENV}; required)")
    ap.add_argument("--python", help=f"interpreter with the synthesis dependencies (else {PYTHON_ENV})")
    args = ap.parse_args(argv)
    if args.original:
        os.environ[ORIGINAL_ENV] = args.original
    if args.python:
        os.environ[PYTHON_ENV] = args.python
    if not os.environ.get(ORIGINAL_ENV):
        ap.error(f"--original or {ORIGINAL_ENV} is required")
    if not args.panel:
        ap.error(f"--panel or {bsm.PANEL_ENV} is required")
    table = build(Path(args.panel), args.workers)
    raw = bsm.serialize(table)
    pin = json.loads(PIN.read_text(encoding="utf-8"))
    if args.check:
        ok = (OUT.read_bytes() == raw and EMBEDDED.read_bytes() == raw
              and pin.get("klmppMixed") == pin_entry(raw, table))
        print("mixed-fallback table: " + ("up to date" if ok else "STALE"))
        return 0 if ok else 1
    OUT.write_bytes(raw)
    EMBEDDED.write_bytes(raw)
    pin["klmppMixed"] = pin_entry(raw, table)
    PIN.write_text(json.dumps(pin, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)} ({len(table['rows'])} rows, kernel {table['kernel']['used']}, "
          f"sha256 {pin['klmppMixed']['fileSha256']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
