"""Greening counts come from the compatibility map, and the negative controls stay refused."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

import greening_counts as gc

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
FIXTURE = TOOLS / "fixtures" / "after_compat_map.json"
FIXTURE_SHA256 = "17e80c810290d5fd72535e997b9f3976602917558e726b2b850b0e885898e879"
# sha256 of the full map the fixture was cut from (the cut is done outside this repo).
SOURCE_SHA256 = "3e7c34841147216b6989e90a3897fbfc285b15ac77b96f14999b4dea78ac6741"
MATRIX = ROOT / "sdk" / "compat_matrix.json"


class GreeningCountTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = gc.derive(gc.load(FIXTURE))

    def test_fixture_is_pinned(self):
        self.assertEqual(hashlib.sha256(FIXTURE.read_bytes()).hexdigest(), FIXTURE_SHA256)

    def test_liftable_cells_43(self):
        r = self.report
        self.assertEqual(r["liftable"]["total"], 43)
        self.assertEqual(r["liftable"]["by_category"], {
            "aqft_role_synthesis": 27, "leaf_full_only": 6, "ptp_cma_leaf": 6,
            "ptp_signed_product": 2, "sliced_scratch": 1, "shave_tree_scope": 1})
        self.assertEqual(len(r["a2z_stay_refused"]["cells"]), 6)
        self.assertEqual(len(r["exclusive_primitive_leaf_to_second_owner"]["cells"]), 10)
        self.assertEqual(r["refused_by_these_rules"], 43 + 6 + 10)
        for cell in r["a2z_stay_refused"]["cells"]:
            self.assertIn("ext.ptp_squarer_a2z", cell.split("|"))

    def test_buckets_are_disjoint(self):
        r = self.report
        sets = [set(r["liftable"]["cells"]), set(r["a2z_stay_refused"]["cells"]),
                set(r["exclusive_primitive_leaf_to_second_owner"]["cells"])]
        self.assertEqual(sum(map(len, sets)), len(set().union(*sets)))

    def test_counts_follow_the_map(self):
        m = gc.load(FIXTURE)
        m["cells"] = [c for c in m["cells"] if c["id"] != "adder.sliced|neg.scratch"]
        self.assertEqual(gc.derive(m)["liftable"]["by_category"]["sliced_scratch"], 0)
        src = (TOOLS / "greening_counts.py").read_text()
        self.assertNotRegex(src, r"==\s*(43|59|6|10)\b")

    def test_default_map_is_the_fixture(self):
        self.assertEqual(Path(gc.DEFAULT_MAP), FIXTURE)


CHARTER = re.compile(r"\b(?:[BGL][0-9]{1,2}|WS[0-9]+|P[0-9]{2})\b")


class HygieneTests(unittest.TestCase):
    def test_no_charter_codes_in_published_text(self):
        out = subprocess.run([sys.executable, "-B", str(TOOLS / "greening_counts.py"), "--json"],
                             capture_output=True, text=True, check=True).stdout
        for name, text in (("fixture", FIXTURE.read_text()), ("tool output", out),
                           ("tool", (TOOLS / "greening_counts.py").read_text()),
                           ("matrix", MATRIX.read_text())):
            self.assertIsNone(CHARTER.search(text), name)


class NegativeControlTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = json.loads(MATRIX.read_text())["negative_control_rows"]

    def test_rows_present_and_clean(self):
        self.assertGreaterEqual(len(self.rows), 10)
        ids = [r["id"] for r in self.rows]
        self.assertEqual(len(ids), len(set(ids)))
        for r in self.rows:
            self.assertRegex(r["id"], r"^NEG-[a-z0-9-]+$")
            self.assertIs(r["rust_accepted"], False)
            self.assertEqual(r["rust_error"], r["expected_code"])
            self.assertTrue(r["agree"])

    def test_every_still_refused_family_is_controlled(self):
        codes = {r["expected_code"] for r in self.rows}
        for needed in ("a2z_not_phase_triple_product", "shave_options", "uncovered_shave", "tree",
                       "seed_not_fresh", "measure_under_control", "error_pool_exhausted",
                       "semiclassical_disallows_aqft_params"):
            self.assertIn(needed, codes)


if __name__ == "__main__":
    unittest.main()
