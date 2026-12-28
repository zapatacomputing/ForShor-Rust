#!/usr/bin/env python3
"""Build the sampled-mean rotation table as exact rationals from the pinned klmpp-fast panel.

Off-line tool. Reads the panel read-only, refuses unless every input's SHA-256
equals its `SHA256SUMS` line (and `SHA256SUMS` itself equals the pinned digest).

Values (per (mode, k), eps = 10^-k, averaged over the panel's angles):
  * direct: the integer T count of each certified word (`program.count("T")`),
    mean = sum / n_angles, an exact dyadic rational.
  * fallback, mixed: per angle the code's expected T is
        sum_i w_i * (T(proj_i) + (1 - q_i) * T(fb_i)),
    w_i exact dyadic weights (1 for fallback), q_i = |a_i|^2 of the projective
    word's exact D[omega] matrix, so 1 - q_i = |c_i|^2 lies in Z[1/sqrt2].  The
    exact mean is therefore A + B*sqrt2 (A, B rational, B != 0): it is not
    rational.  The priced value `mean_T` is the mean of the panel's certified
    rational upper ends (`expected_interval[1]`); `mean_T_lo` is the mean of the
    lower ends and `mean_T_exact` carries A and B.  Every angle is checked to
    satisfy lo <= exact <= hi in exact arithmetic.
The float `expected` columns of `rows.csv.gz` / `summary.csv` are only checks.

Extension: finer rows (k = 16..60) will be a second pinned source read by this tool and merged
with these rows into one `sampled_mean_v2.json` (same schema, its own pin entry); the Rust
parser refuses a duplicate (mode, k).

Usage:
  python3 tools/build_sampled_mean_table.py --panel DIR [--check]   (or set FORSHOR_KLMPP_PANEL)
"""
from __future__ import annotations

import argparse
import csv
from fractions import Fraction
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import zipfile

SCHEMA = "forshor.sampled_mean/v1"
PANEL_ENV = "FORSHOR_KLMPP_PANEL"  # directory of the klmpp-fast panel release (holds SHA256SUMS)
SUMS_SHA256 = "4f6660bc6b5fc54cf0d7838f861b457fa876c8fd4aa95fa19d6080b897ed5b03"
SUMMARY_SHA256 = "bea9d79b4c34ebb7968a050a847bb4f1f879342bdd45c46471e433097355ecd3"
INPUTS = ("protocols.zip", "results/rows.csv.gz", "results/summary.csv")
MODES = ("direct", "fallback", "mixed")
REL_TOL = 1e-12  # check tolerance against the float columns
WIDTH_TOL = Fraction(1, 10 ** 14)  # max certified interval width of a row mean
SWEEP = re.compile(r"^sweep/k(\d+)-\d+\.json\.gz$")
MEAN_T_BASIS = (
    "direct: exact mean of the integer T counts of the certified words. "
    "fallback and mixed: the exact mean expected T is a number a + b*sqrt(2) with rational a and b "
    "(the branch probabilities are squared moduli of exact Clifford+T matrix entries), so it is not rational; "
    "mean_T is the mean of the certified rational upper ends of each angle's expected-T interval, "
    "an upper bound on that exact value, mean_T_lo the mean of the lower ends, "
    "and mean_T_exact gives a (rational) and b (sqrt2). Each row averages the same n_angles angles; eps = 10^-k."
)

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data/synthesis/sampled_mean_v1.json"
EMBEDDED = ROOT / "crates/forshor-schema/src/sampled_mean_v1.json"
PIN = ROOT / "data/synthesis/pin.json"


class SourceMismatch(RuntimeError):
    pass


class PanelError(RuntimeError):
    pass


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_sums(panel: Path) -> dict[str, str]:
    """The panel's SHA256SUMS lines as {relative path: digest}."""
    sums = {}
    for line in (Path(panel) / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        if line.strip():
            digest, name = line.split(None, 1)
            sums[name.strip()] = digest
    return sums


def check_sums(panel: Path, names) -> dict[str, str]:
    """SHA-check each named panel file against its SHA256SUMS line; {name: digest}."""
    panel = Path(panel)
    sums = read_sums(panel)
    out = {}
    for rel in names:
        if rel not in sums:
            raise SourceMismatch(f"{rel} has no SHA256SUMS line")
        got = sha256_file(panel / rel)
        if got != sums[rel]:
            raise SourceMismatch(f"{rel} digest {got} != SHA256SUMS {sums[rel]}")
        out[rel] = got
    return out


def verify_sources(panel: Path) -> dict[str, str]:
    """Refuse unless SHA256SUMS is the pinned one and every input matches its line."""
    panel = Path(panel)
    got = sha256_file(panel / "SHA256SUMS")
    if got != SUMS_SHA256:
        raise SourceMismatch(f"SHA256SUMS digest {got} != pinned {SUMS_SHA256}")
    out = {"SHA256SUMS": got}
    out.update(check_sums(panel, INPUTS))
    if out["results/summary.csv"] != SUMMARY_SHA256:
        raise SourceMismatch(f"results/summary.csv digest {out['results/summary.csv']} != pinned {SUMMARY_SHA256}")
    return out


# ---------------------------------------------------------------- exact Z[omega] / sqrt2^k arithmetic
# An element of Z[omega] is (a, b, c, d) = a*w^3 + b*w^2 + c*w + d, w = e^{i pi/4}, w^4 = -1.

def _w(x):
    a, b, c, d = x
    return (b, c, d, -a)


def _add(x, y):
    return tuple(p + q for p, q in zip(x, y))


def _sub(x, y):
    return tuple(p - q for p, q in zip(x, y))


def first_column(word: str):
    """(a, c, k): first column of the chronological word's matrix, entries z / sqrt2^k.

    Alphabet H, T, S, X, W with H = [[1,1],[1,-1]]/sqrt2, T = diag(1, w), S = diag(1, i),
    X = [[0,1],[1,0]], W = w*I; word[0] is applied first (each gate multiplies on the left).
    """
    a, c, k = (0, 0, 0, 1), (0, 0, 0, 0), 0
    for g in word:
        if g == "H":
            a, c = _add(a, c), _sub(a, c)
            k += 1
        elif g == "T":
            c = _w(c)
        elif g == "S":
            c = _w(_w(c))
        elif g == "X":
            a, c = c, a
        elif g == "W":
            a, c = _w(a), _w(c)
        else:
            raise PanelError(f"letter {g!r} outside the H/T/S/X/W alphabet")
    return a, c, k


def abs2(z, k):
    """|z / sqrt2^k|^2 as (x, y) with value x + y*sqrt2, x and y rational."""
    a, b, c, d = z
    # complex form z = (d + (c - a)/sqrt2) + i (b + (c + a)/sqrt2).
    # |z|^2 = (d^2 + b^2) + ((c-a)^2 + (c+a)^2)/2 + sqrt2*(d(c-a) + b(c+a))
    x = Fraction(d * d + b * b) + Fraction((c - a) ** 2 + (c + a) ** 2, 2)
    y = Fraction(d * (c - a) + b * (c + a))
    # divide by 2^k
    s = Fraction(1, 2 ** k)
    return x * s, y * s


def sign_q_sqrt2(x: Fraction, y: Fraction) -> int:
    """Exact sign of x + y*sqrt2 (x, y rational), by comparing squares."""
    sx = (x > 0) - (x < 0)
    sy = (y > 0) - (y < 0)
    if sx == 0:
        return sy
    if sy == 0 or sx == sy:
        return sx
    # opposite signs: compare x^2 with 2 y^2 (never equal unless both are zero)
    return sx if x * x > 2 * y * y else sy


def angle_exact(rec: dict):
    """Exact expected T of one panel record as (A, B): value A + B*sqrt2."""
    if rec["mode"] == "direct":
        prog = rec["program"]
        if not isinstance(prog, str):
            raise PanelError("direct program is not a word")
        t = prog.count("T")
        if rec["expected"] != t or not isinstance(rec["expected"], int):
            raise PanelError(f"direct T count mismatch for id {rec['id']} k {rec['k']}")
        return Fraction(t), Fraction(0)
    A = B = Fraction(0)
    total = Fraction(0)
    for weight, proj, fb, _fb_turn in rec["program"]:
        w = Fraction(weight)
        if w <= 0 or (w.denominator & (w.denominator - 1)):
            raise PanelError(f"non-dyadic or non-positive weight {weight}")
        total += w
        _, c, k = first_column(proj)
        x, y = abs2(c, k)  # 1 - q = |c|^2
        tp, tf = proj.count("T"), fb.count("T")
        A += w * (tp + x * tf)
        B += w * (y * tf)
    if total != 1:
        raise PanelError(f"weights of id {rec['id']} k {rec['k']} sum to {total}")
    return A, B


def rows_csv_expected(panel: Path) -> dict:
    out = {}
    with gzip.open(panel / "results/rows.csv.gz", "rt", newline="") as fh:
        for r in csv.DictReader(fh):
            out[(r["mode"], int(r["k"]), int(r["id"]))] = float(r["expected"])
    return out


def summary_expected(panel: Path) -> dict:
    out = {}
    with open(panel / "results/summary.csv", newline="") as fh:
        for r in csv.DictReader(fh):
            if r["mode"] in MODES:
                out[(r["mode"], int(r["k"]))] = float(r["expected"])
    return out


def _rel(a: float, b: float) -> float:
    return abs(a - b) / abs(b) if b else abs(a)


def _qsqrt2_float(a: Fraction, b: Fraction) -> float:
    return float(a) + float(b) * 2 ** 0.5


def _s(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def build(panel) -> dict:
    panel = Path(panel)
    pins = verify_sources(panel)
    per_angle = rows_csv_expected(panel)
    summary = summary_expected(panel)
    acc: dict = {}
    seen: dict = {}
    with zipfile.ZipFile(panel / "protocols.zip") as z:
        names = sorted(n for n in z.namelist() if SWEEP.match(n))
        if not names:
            raise PanelError("no sweep protocol files")
        for name in names:
            for rec in json.loads(gzip.decompress(z.read(name)))["rows"]:
                mode, k, ident = rec["mode"], int(rec["k"]), int(rec["id"])
                if mode not in MODES:
                    continue
                if int(SWEEP.match(name).group(1)) != k:
                    raise PanelError(f"{name} holds k={k}")
                key = (mode, k)
                ids = seen.setdefault(key, set())
                if ident in ids:
                    raise PanelError(f"duplicate angle {ident} for {key}")
                ids.add(ident)
                lo, hi = (Fraction(v) for v in rec["expected_interval"])
                A, B = angle_exact(rec)
                if sign_q_sqrt2(A - lo, B) < 0 or sign_q_sqrt2(A - hi, B) > 0:
                    raise PanelError(f"exact expected T outside the certified interval for {key} id {ident}")
                want = per_angle.get((mode, k, ident))
                if want is None or _rel(_qsqrt2_float(A, B), want) > REL_TOL:
                    raise PanelError(f"rows.csv.gz expected disagrees for {key} id {ident}")
                s = acc.setdefault(key, [Fraction(0)] * 4)
                s[0] += A
                s[1] += B
                s[2] += lo
                s[3] += hi
    counts = {len(v) for v in seen.values()}
    if len(counts) != 1:
        raise PanelError(f"uneven angle counts {sorted(counts)}")
    n = counts.pop()
    if set(acc) != set(summary):
        raise PanelError("protocol (mode, k) set differs from summary.csv")
    rows = []
    for mode, k in sorted(acc, key=lambda t: (t[1], MODES.index(t[0]))):
        A, B, lo, hi = (v / n for v in acc[(mode, k)])
        want = summary[(mode, k)]
        if _rel(float(hi), want) > REL_TOL or _rel(_qsqrt2_float(A, B), want) > REL_TOL:
            raise PanelError(f"summary.csv expected disagrees for {(mode, k)}")
        r = {"mode": mode, "k": k, "eps": _s(Fraction(1, 10 ** k))}
        if mode == "direct":
            if B != 0 or lo != hi or lo != A:
                raise PanelError(f"direct row {k} is not an exact integer mean")
            r["mean_T"] = _s(A)
        else:
            if hi - lo >= WIDTH_TOL:
                raise PanelError(f"certified width of {(mode, k)} is {float(hi - lo)}")
            r["mean_T"] = _s(hi)
            r["mean_T_lo"] = _s(lo)
            r["mean_T_exact"] = {"rational": _s(A), "sqrt2": _s(B)}
        rows.append(r)
    return {"schema": SCHEMA, "mean_T_basis": MEAN_T_BASIS, "source_sha256": pins, "n_angles": n, "rows": rows}


def serialize(table: dict) -> bytes:
    return (json.dumps(table, sort_keys=True, indent=1) + "\n").encode("utf-8")


def pin_entry(raw: bytes, table: dict) -> dict:
    return {"file": OUT.name, "schema": SCHEMA, "fileSha256": hashlib.sha256(raw).hexdigest(),
            "sourceSha256": table["source_sha256"]}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--panel", default=os.environ.get(PANEL_ENV))
    ap.add_argument("--check", action="store_true", help="rebuild and compare, write nothing")
    args = ap.parse_args(argv)
    if not args.panel:
        ap.error(f"--panel or {PANEL_ENV} is required")
    table = build(Path(args.panel))
    raw = serialize(table)
    pin = json.loads(PIN.read_text(encoding="utf-8"))
    if args.check:
        ok = (OUT.read_bytes() == raw and EMBEDDED.read_bytes() == raw
              and pin.get("sampledMean") == pin_entry(raw, table))
        print("sampled-mean table: " + ("up to date" if ok else "STALE"))
        return 0 if ok else 1
    OUT.write_bytes(raw)
    EMBEDDED.write_bytes(raw)
    pin["sampledMean"] = pin_entry(raw, table)
    PIN.write_text(json.dumps(pin, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)} ({len(table['rows'])} rows, sha256 {pin['sampledMean']['fileSha256']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
