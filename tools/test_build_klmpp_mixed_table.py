"""Checks for the pinned mixed-fallback table (exact dyadic sampler data from the pinned panel)."""
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import build_klmpp_mixed_table as bkm  # noqa: E402
import build_sampled_mean_table as bsm  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "data/synthesis/klmpp-mixed-v1.json"
EMBEDDED = ROOT / "crates/forshor-schema/src/klmpp-mixed-v1.json"
SAMPLED_MEAN = ROOT / "data/synthesis/sampled_mean_v1.json"
PIN = ROOT / "data/synthesis/pin.json"
PANEL = Path(os.environ.get(bsm.PANEL_ENV, "/nonexistent-panel"))
HAVE_PANEL = all((PANEL / rel).is_file() for rel in bsm.INPUTS) and (PANEL / "SHA256SUMS").is_file()
HAVE_KERNELS = HAVE_PANEL and bkm.kernels_available(PANEL)
FULL = os.environ.get("FORSHOR_KLMPP_FULL_REBUILD") == "1"

FIELDS = {"k_grid", "mean_T", "expected_T_hi", "expected_T_max", "max_component_distance",
          "draw_bits", "certified_max"}


def frac(s):
    return Fraction(s)


def committed():
    return json.loads(TABLE.read_text(encoding="utf-8"))


def by_k(table):
    out = {}
    for r in table["rows"]:
        k = bkm.grid_k(frac(r["k_grid"]))
        assert k not in out, k
        out[k] = r
    return out


class CommittedTableTests(unittest.TestCase):
    """Checks that need only the committed files."""

    def test_schema_and_shape(self):
        t = committed()
        self.assertEqual(t["schema"], "forshor.klmpp_mixed/v1")
        self.assertEqual(t["n_angles"], 2048)
        rows = by_k(t)
        self.assertEqual(set(rows), set(range(4, 16)))
        for k, r in rows.items():
            with self.subTest(k=k):
                self.assertEqual(set(r), FIELDS)
                self.assertIsInstance(r["draw_bits"], int)
                self.assertEqual(frac(r["k_grid"]), Fraction(1, 10 ** k))

    def test_mean_t_matches_sampled_mean_table(self):
        sm = json.loads(SAMPLED_MEAN.read_text(encoding="utf-8"))
        mixed = {r["k"]: r["mean_T"] for r in sm["rows"] if r["mode"] == "mixed"}
        rows = by_k(committed())
        for k in range(4, 16):
            with self.subTest(k=k):
                self.assertEqual(rows[k]["mean_T"], mixed[k])  # the same string, byte for byte

    def test_certified_strictly_below_tolerance(self):
        rows = by_k(committed())
        for k, r in rows.items():
            with self.subTest(k=k):
                self.assertLess(frac(r["certified_max"]), frac(r["k_grid"]))
                self.assertGreater(frac(r["certified_max"]), 0)
        c12 = frac(rows[12]["certified_max"])
        self.assertLess(c12, Fraction(1, 10 ** 12))
        self.assertLess(abs(float(c12) - 9.99712445e-13), 1e-21)

    def test_draw_bits_derived_values(self):
        rows = by_k(committed())
        self.assertEqual(rows[12]["draw_bits"], 168)
        self.assertEqual(rows[13]["draw_bits"], 176)
        self.assertEqual(rows[15]["draw_bits"], 188)
        bits = [rows[k]["draw_bits"] for k in sorted(rows)]
        self.assertEqual(bits, sorted(bits))

    def test_evidence_columns(self):
        rows = by_k(committed())
        r = rows[12]
        self.assertLess(abs(float(frac(r["mean_T"])) - 26.117946707385506), 1e-12)
        self.assertLess(abs(float(frac(r["expected_T_hi"])) - 26.1889), 1e-4)
        self.assertLess(abs(float(frac(r["expected_T_max"])) - 33.30), 1e-2)
        for k, r in rows.items():
            with self.subTest(k=k):
                self.assertLess(frac(r["mean_T"]), frac(r["expected_T_hi"]))
                self.assertLess(frac(r["expected_T_hi"]), frac(r["expected_T_max"]))
                # one component alone is an under- or over-rotation: far coarser than the mixture
                self.assertGreater(frac(r["max_component_distance"]), frac(r["certified_max"]))
                self.assertLess(frac(r["max_component_distance"]), 2)

    def test_pin_and_embedded_copy(self):
        raw = TABLE.read_bytes()
        entry = json.loads(PIN.read_text(encoding="utf-8"))["klmppMixed"]
        self.assertEqual(entry["file"], "klmpp-mixed-v1.json")
        self.assertEqual(entry["schema"], "forshor.klmpp_mixed/v1")
        self.assertEqual(entry["fileSha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(EMBEDDED.read_bytes(), raw)
        self.assertEqual(committed()["source_sha256"], entry["sourceSha256"])
        self.assertEqual(entry["sampledMeanSha256"], hashlib.sha256(SAMPLED_MEAN.read_bytes()).hexdigest())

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

    def test_percentile_exact(self):
        # linear interpolation at exactly 39/40 of the sorted values
        xs = [Fraction(i) for i in range(10_000)]
        self.assertEqual(bkm.percentile_linear(xs, Fraction(39, 40)), Fraction(389961, 40))  # 9749.025
        self.assertEqual(bkm.percentile_linear([Fraction(1), Fraction(3)], Fraction(1, 2)), 2)


@unittest.skipUnless(HAVE_PANEL, f"set {bsm.PANEL_ENV} to the pinned panel directory")
class PanelTests(unittest.TestCase):
    def test_non_dyadic_weight_refused(self):
        self.assertEqual(bkm.exponent2(Fraction(3, 2 ** 168)), 168)
        with self.assertRaises(bsm.PanelError):
            bkm.exponent2(Fraction(1, 3))

    """Re-derive the protocol columns from the pinned protocols.zip."""

    @classmethod
    def setUpClass(cls):
        cls.scan = bkm.scan_protocols(PANEL)

    def test_weights_exact_dyadic(self):
        rows = by_k(committed())
        for k, s in self.scan.items():
            with self.subTest(k=k):
                # scan refuses any weight that is not p/2^m or any angle whose weights do not sum to 1;
                # draw_bits is the largest m seen, so every weight fits the row's draw
                self.assertEqual(s["draw_bits"], rows[k]["draw_bits"])
                self.assertEqual(s["n"], 2048)

    def test_protocol_columns_match(self):
        rows = by_k(committed())
        for k, s in self.scan.items():
            with self.subTest(k=k):
                self.assertEqual(bsm._s(s["certified_max"]), rows[k]["certified_max"])
                self.assertEqual(bsm._s(s["expected_T_max"]), rows[k]["expected_T_max"])

    def test_validation_record_pinned(self):
        rec = bkm.check_validation_record(PANEL)
        self.assertIn("identical pairs", rec["identical_pairs"])


@unittest.skipUnless(HAVE_KERNELS, "needs the original klmpp_synth source and its environment")
class KernelTests(unittest.TestCase):
    def test_fast_and_original_outputs_byte_identical(self):
        res = bkm.compare_kernels(PANEL)
        self.assertEqual(res["rows"], 24)
        self.assertTrue(res["identical"], res)
        self.assertEqual(res["fast_sha256"], res["original_sha256"])


@unittest.skipUnless(HAVE_KERNELS and FULL, "set FORSHOR_KLMPP_FULL_REBUILD=1 (certifies every component)")
class FullRebuildTests(unittest.TestCase):
    def test_rebuild_is_byte_identical(self):
        self.assertEqual(bsm.serialize(bkm.build(PANEL)), TABLE.read_bytes())


if __name__ == "__main__":
    unittest.main()
