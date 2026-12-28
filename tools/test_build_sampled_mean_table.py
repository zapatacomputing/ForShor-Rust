"""Checks for the sampled-mean rotation table (exact rationals from the pinned panel)."""
from fractions import Fraction
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import build_sampled_mean_table as bsm  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "data/synthesis/sampled_mean_v1.json"
PIN = ROOT / "data/synthesis/pin.json"
EMBEDDED = ROOT / "crates/forshor-schema/src/sampled_mean_v1.json"
PANEL = Path(os.environ.get(bsm.PANEL_ENV, "/nonexistent-panel"))
HAVE_PANEL = all((PANEL / rel).is_file() for rel in bsm.INPUTS) and (PANEL / "SHA256SUMS").is_file()


def frac(s):
    return Fraction(s)


def rel(a, b):
    return abs(a - b) / abs(b)


def committed():
    return json.loads(TABLE.read_text(encoding="utf-8"))


def row(table, mode, k):
    hits = [r for r in table["rows"] if r["mode"] == mode and r["k"] == k]
    assert len(hits) == 1, (mode, k, len(hits))
    return hits[0]


def summary_expected():
    out = {}
    with open(PANEL / "results/summary.csv", newline="") as fh:
        for r in csv.DictReader(fh):
            out[(r["mode"], int(r["k"]))] = float(r["expected"])
    return out


def exact_float(e):
    return float(frac(e["rational"])) + float(frac(e["sqrt2"])) * 2 ** 0.5


class CommittedTableTests(unittest.TestCase):
    """Checks that need only the committed files."""

    def test_schema_and_shape(self):
        t = committed()
        self.assertEqual(t["schema"], "forshor.sampled_mean/v1")
        self.assertEqual(t["n_angles"], 2048)
        self.assertIn("upper bound", t["mean_T_basis"])
        self.assertEqual(len(t["rows"]), 36)
        keys = {(r["mode"], r["k"]) for r in t["rows"]}
        self.assertEqual(keys, {(m, k) for m in ("direct", "fallback", "mixed") for k in range(4, 16)})
        for r in t["rows"]:
            self.assertEqual(frac(r["eps"]), Fraction(1, 10 ** r["k"]))
            self.assertGreater(frac(r["mean_T"]), 0)
            if r["mode"] == "direct":
                self.assertNotIn("mean_T_exact", r)
            else:
                self.assertEqual(set(r["mean_T_exact"]), {"rational", "sqrt2"})
                self.assertIn("mean_T_lo", r)

    def test_direct_1e12_exact(self):
        self.assertEqual(row(committed(), "direct", 12)["mean_T"], "250685/2048")
        self.assertEqual(float(Fraction(250685, 2048)), 122.40478515625)

    def test_bounds_hold_exactly(self):
        for r in committed()["rows"]:
            if r["mode"] == "direct":
                continue
            lo, hi = frac(r["mean_T_lo"]), frac(r["mean_T"])
            a, b = frac(r["mean_T_exact"]["rational"]), frac(r["mean_T_exact"]["sqrt2"])
            with self.subTest(mode=r["mode"], k=r["k"]):
                self.assertNotEqual(b, 0)  # the exact value is irrational
                self.assertGreaterEqual(bsm.sign_q_sqrt2(a - lo, b), 0)  # lo <= exact
                self.assertLessEqual(bsm.sign_q_sqrt2(a - hi, b), 0)  # exact <= hi
                self.assertLess(hi - lo, Fraction(1, 10 ** 14))

    def test_sign_q_sqrt2(self):
        cases = [((0, 0), 0), ((1, 0), 1), ((0, -1), -1), ((-1, 1), 1), ((-2, 1), -1),
                 ((3, -2), 1), ((Fraction(-7, 5), 1), 1), ((Fraction(-3, 2), 1), -1)]
        for (x, y), want in cases:
            with self.subTest(x=x, y=y):
                self.assertEqual(bsm.sign_q_sqrt2(Fraction(x), Fraction(y)), want)

    def test_pin_and_embedded_copy(self):
        raw = TABLE.read_bytes()
        pin = json.loads(PIN.read_text(encoding="utf-8"))
        entry = pin["sampledMean"]
        self.assertEqual(entry["file"], "sampled_mean_v1.json")
        self.assertEqual(entry["schema"], "forshor.sampled_mean/v1")
        self.assertEqual(entry["fileSha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(EMBEDDED.read_bytes(), raw)
        self.assertEqual(committed()["source_sha256"], entry["sourceSha256"])

    def test_no_float_literals_in_table(self):
        def walk(v):
            if isinstance(v, float):
                raise AssertionError(f"float in table: {v!r}")
            if isinstance(v, dict):
                for x in v.values():
                    walk(x)
            if isinstance(v, list):
                for x in v:
                    walk(x)
        walk(committed())


@unittest.skipUnless(HAVE_PANEL, f"set {bsm.PANEL_ENV} to the pinned panel directory")
class RebuildTests(unittest.TestCase):
    """Rebuild from the pinned panel and compare."""

    @classmethod
    def setUpClass(cls):
        cls.built = bsm.build(PANEL)
        cls.summary = summary_expected()

    def test_rebuild_is_byte_identical(self):
        self.assertEqual(bsm.serialize(self.built), TABLE.read_bytes())

    def test_mixed_1e12_exact(self):
        # recomputed from protocols.zip
        r = row(self.built, "mixed", 12)
        self.assertEqual(r, row(committed(), "mixed", 12))
        self.assertLess(rel(float(frac(r["mean_T"])), 26.117946707385506), 1e-12)
        self.assertLess(rel(exact_float(r["mean_T_exact"]), 26.117946707385506), 1e-12)

    def test_fallback_1e12_exact(self):
        r = row(self.built, "fallback", 12)
        self.assertEqual(r, row(committed(), "fallback", 12))
        self.assertLess(rel(float(frac(r["mean_T"])), 47.96827707819493), 1e-12)
        self.assertLess(rel(exact_float(r["mean_T_exact"]), 47.96827707819493), 1e-12)

    def test_every_row_matches_summary_expected(self):
        self.assertEqual(len(self.built["rows"]), 36)
        for r in self.built["rows"]:
            want = self.summary[(r["mode"], r["k"])]
            with self.subTest(mode=r["mode"], k=r["k"]):
                self.assertLess(rel(float(frac(r["mean_T"])), want), 1e-12)
                if r["mode"] != "direct":
                    self.assertLess(rel(exact_float(r["mean_T_exact"]), want), 1e-12)
                    self.assertLess(rel(float(frac(r["mean_T_lo"])), want), 1e-12)

    def test_source_pinned(self):
        with tempfile.TemporaryDirectory() as td:
            fake = Path(td)
            (fake / "results").mkdir()
            for name in ("SHA256SUMS", *bsm.INPUTS):
                (fake / name).symlink_to(PANEL / name)
            # untouched mirror passes the source check
            bsm.verify_sources(fake)
            target = fake / "results/summary.csv"
            target.unlink()
            shutil.copyfile(PANEL / "results/summary.csv", target)
            with open(target, "a") as fh:
                fh.write("\n")
            with self.assertRaisesRegex(bsm.SourceMismatch, "results/summary.csv"):
                bsm.verify_sources(fake)
            with self.assertRaises(bsm.SourceMismatch):
                bsm.build(fake)
            # a rewritten SHA256SUMS is refused too
            sums = fake / "SHA256SUMS"
            sums.unlink()
            sums.write_text((PANEL / "SHA256SUMS").read_text() + "\n")
            with self.assertRaisesRegex(bsm.SourceMismatch, "SHA256SUMS"):
                bsm.verify_sources(fake)


if __name__ == "__main__":
    unittest.main()
