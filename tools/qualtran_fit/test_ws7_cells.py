"""Independent Qualtran bloq checks for PTP signed-product, 3-operand CMA, and PTP tree cells."""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import subprocess
import sys
import unittest

import numpy as np
from qualtran.resource_counting import QECGatesCost, get_cost_value

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
WS = TOOLS.parent
for _p in (str(TOOLS), str(WS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from qualtran_fit import design_tree_reader as dtr  # noqa: E402
from qualtran_fit.bloqs.phase_product import HwpCoherentPpLeafBloq  # noqa: E402
from qualtran_fit.bloqs.phase_triple_product import (  # noqa: E402
    HwpCoherentPtpLeafBloq,
    PtpCmaLeafBloq,
    PtpTreeNodeBloq,
    SignedTripleShellBloq,
)


def _bin() -> Path | None:
    raw = os.environ.get("FORSHOR_BIN", "").strip()
    if not raw:
        return None
    p = Path(raw).expanduser().resolve()
    return p if (p.is_file() and os.access(p, os.X_OK)) else None


class PtpParityBloqTests(unittest.TestCase):
    """Independent Qualtran bloq verification for PTP signed shell, CMA leaf, and tree node."""

    def test_signed_triple_shell_unitary_widths_2_and_3(self) -> None:
        """Contract `SignedTripleShellBloq` against the two's-complement diagonal at widths 2 and 3."""
        angle = math.pi / 16.0
        for w in (2, 3):
            bloq = SignedTripleShellBloq(w, w, w, angle_rad=angle, controlled=False)
            with self.subTest(width=w):
                u = bloq.decompose_bloq().tensor_contract()
                ref = bloq.reference_unitary()
                self.assertLessEqual(float(np.linalg.norm(u - ref, ord=2)), 1e-12)
                self.assertEqual(
                    get_cost_value(bloq, QECGatesCost()),
                    get_cost_value(bloq.decompose_bloq(), QECGatesCost()),
                )

    def test_call_graph_independent(self) -> None:
        """No import of Rust-derived formulas and no flat `synthesis_t_per_rot=40` in PTP bloqs."""
        from qualtran_fit.test_bloq_library import FORBIDDEN_IDENTIFIERS

        ptp_src = (HERE / "bloqs" / "phase_triple_product.py").read_text(encoding="utf-8")
        self.assertNotIn("synthesis_t_per_rot=40", ptp_src)
        for bad in FORBIDDEN_IDENTIFIERS:
            self.assertNotIn(bad, ptp_src)

        for bloq in (
            SignedTripleShellBloq(2, 2, 2),
            SignedTripleShellBloq(2, 3, 2),
            SignedTripleShellBloq(2, 2, 2, controlled=True),
            PtpCmaLeafBloq(2, 2, 2, catalyst_bits=5, guards=2),
            PtpCmaLeafBloq(2, 3, 2, catalyst_bits=6, guards=1),
            PtpTreeNodeBloq(4, 4, 4, k=2, child_width=2, adds=2, negates=1),
            PtpTreeNodeBloq(4, 4, 4, k=2, child_width=2, adds=2, negates=1, sliced_add=True, shifts=(0, 1)),
        ):
            with self.subTest(bloq=str(bloq)):
                declared = get_cost_value(bloq, QECGatesCost())
                built = get_cost_value(bloq.decompose_bloq(), QECGatesCost())
                self.assertEqual(declared, built)

        cma = PtpCmaLeafBloq(2, 2, 2, catalyst_bits=5, guards=2)
        cma_cost = get_cost_value(cma, QECGatesCost())
        self.assertEqual(cma_cost.rotation, 0)
        self.assertEqual(cma_cost.and_bloq, cma.shell_units + cma.row_ands)

        from qualtran_fit.test_bloq_library import _node, _tree, _tree_node

        own = _node("pp.band_own", {"n": 4, "scratch": 2})
        kid = _node("ptp.signed_triple", {"wx": 2, "wy": 2, "wz": 2})
        w_info = dtr.widths_for(_tree(_tree_node(5, 6, own, kid, kid, kid, kid)))
        self.assertGreater(w_info.peak, 6)

    def test_leaf_items_match_bloq_at_small_widths(self) -> None:
        """At w <= 3, `SignedTripleShellBloq` T, Toffoli, and peak equal the binary's `leaf_items`."""
        for w, expected_peak in ((1, 8), (2, 15), (3, 22)):
            bloq = SignedTripleShellBloq(w, w, w)
            cost = get_cost_value(bloq, QECGatesCost())
            self.assertEqual(cost.and_bloq, bloq.toffoli_units)
            self.assertEqual(cost.and_bloq, 12 * w * w)
            self.assertEqual(4 * cost.and_bloq, 48 * w * w)
            self.assertEqual(bloq.shell_base_t, 48 * w * w)
            self.assertEqual(cost.rotation, max(3 * w - 2, 1))
            self.assertEqual(bloq.ancilla_peak, expected_peak)

        bin_path = _bin()
        if bin_path is None:
            return
        ptp_tmpl = json.loads((TOOLS / "fixtures" / "ptp_submission.json").read_text(encoding="utf-8"))
        for w in (128, 129):
            doc = json.loads(json.dumps(ptp_tmpl))
            doc["request"]["widths"] = [w, w, w]
            doc["submitted"] = {
                "submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "signed_product"}
            }
            proc = subprocess.run(
                [str(bin_path), "--clean"],
                input=(json.dumps(doc) + "\n").encode("utf-8"),
                capture_output=True,
                timeout=30,
                check=True,
            )
            reply = json.loads(proc.stdout.decode("utf-8").strip().splitlines()[-1])
            self.assertTrue(reply.get("ok"), reply)
            items = reply["bill"]["leaf_items"]
            self.assertEqual(len(items), 1)
            item = items[0]
            bloq = SignedTripleShellBloq(w, w, w)
            self.assertEqual(item["shape"], [w, w, w])
            self.assertEqual(item["t_exact"], f"{bloq.shell_base_t}/1")
            self.assertEqual(item["peak"], bloq.ancilla_peak)

    def test_asym_toom_and_hwp_measured_uncompute_bloqs(self) -> None:
        """Asymmetric `PtpTreeNodeBloq(kx, ky, kz)` and `HwpCoherent{Pp,Ptp}LeafBloq(measured_uncompute)` checks."""
        asym_node = PtpTreeNodeBloq(4, 4, 6, kx=2, ky=2, kz=3, child_width=2, adds=2, negates=1)
        self.assertEqual(asym_node.arity, 5)
        self.assertEqual(
            get_cost_value(asym_node, QECGatesCost()),
            get_cost_value(asym_node.decompose_bloq(), QECGatesCost()),
        )

        pp_coh = HwpCoherentPpLeafBloq(4, 4, r_cap=3, measured_uncompute=False)
        pp_meas = HwpCoherentPpLeafBloq(4, 4, r_cap=3, measured_uncompute=True)
        c_pp_coh = get_cost_value(pp_coh, QECGatesCost())
        c_pp_meas = get_cost_value(pp_meas, QECGatesCost())
        self.assertEqual(c_pp_coh.rotation, c_pp_meas.rotation)
        self.assertEqual(c_pp_coh.toffoli, 2 * c_pp_meas.toffoli)

        ptp_coh = HwpCoherentPtpLeafBloq(3, 3, 3, r_cap=3, measured_uncompute=False)
        ptp_meas = HwpCoherentPtpLeafBloq(3, 3, 3, r_cap=3, measured_uncompute=True)
        c_ptp_coh = get_cost_value(ptp_coh, QECGatesCost())
        c_ptp_meas = get_cost_value(ptp_meas, QECGatesCost())
        self.assertEqual(c_ptp_coh.rotation, c_ptp_meas.rotation)
        self.assertEqual(c_ptp_coh.toffoli, 2 * c_ptp_meas.toffoli)


if __name__ == "__main__":
    unittest.main()
