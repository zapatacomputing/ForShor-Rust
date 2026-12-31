"""Tests for `tools/qualtran_fit/bloqs/mb_linear_qft.py` (Task 25)."""
from __future__ import annotations

import ast
from pathlib import Path
import unittest

import numpy as np

from tools.qualtran_fit.bloqs.mb_linear_qft import MbLinearQftBloq
from tools.qualtran_fit.bloqs.qft import _block_truncated_qft_matrix


class TestMbLinearQftBloq(unittest.TestCase):
    def test_kraus_channel_equals_unb_n4_b2(self) -> None:
        """Averaged Kraus channel of `MbLinearQftBloq(4, 2)` equals `U_{4, 2}` channel to 1e-12."""
        bloq = MbLinearQftBloq(4, 2, "a")
        kraus = bloq.kraus_operators()
        d = 16
        self.assertEqual(len(kraus), d * d)

        # 1. Trace preservation: sum K^\dagger K == I_16
        tp_sum = sum((k.conj().T @ k for k in kraus), np.zeros((d, d), dtype=np.complex128))
        tp_err = float(np.linalg.norm(tp_sum - np.eye(d, dtype=np.complex128), ord=2))
        self.assertLessEqual(tp_err, 1e-12)

        # 2. Averaged channel equality against U_{4, 2} rho U_{4, 2}^\dagger on Choi matrix
        u_unb = _block_truncated_qft_matrix(4, 2, inverse=False)
        choi_actual = np.zeros((d * d, d * d), dtype=np.complex128)
        for k in kraus:
            vec_k = k.reshape(-1, 1)
            choi_actual += vec_k @ vec_k.conj().T
        vec_u = u_unb.reshape(-1, 1)
        choi_target = vec_u @ vec_u.conj().T
        choi_err = float(np.linalg.norm(choi_actual - choi_target, ord=2))
        self.assertLessEqual(choi_err, 1e-12)

    def test_no_copied_counts(self) -> None:
        """AST scan: `MbLinearQftBloq.build_call_graph` has no hardcoded count formulas or magic totals."""
        src_path = Path(__file__).resolve().parent / "bloqs" / "mb_linear_qft.py"
        tree = ast.parse(src_path.read_text(encoding="utf-8"))
        mb_cls = next(
            node for node in tree.body if isinstance(node, ast.ClassDef) and node.name == "MbLinearQftBloq"
        )
        cg_fn = next(
            node for node in mb_cls.body if isinstance(node, ast.FunctionDef) and node.name == "build_call_graph"
        )
        # In MbLinearQftBloq.build_call_graph, all numeric constants must be <= 2 (no copied n=2048 counts)
        constants = [
            node.value
            for node in ast.walk(cg_fn)
            if isinstance(node, ast.Constant) and isinstance(node.value, int)
        ]
        for c in constants:
            self.assertLessEqual(abs(c), 2, f"unexpected hardcoded integer constant {c} in build_call_graph")

    def test_crosscheck_mode_a_n2048_delta_zero(self) -> None:
        """Composed counts of `MbLinearQftBloq(2048, 32, 'a')` match the Task 24 Mode A receipt with delta = 0."""
        bloq = MbLinearQftBloq(2048, 32, "a")
        composed = bloq.composed_resource_tally()
        # Task 24 Verus kernel receipt for Mode A at (n=2048, b=32, p=64, L=64, Q=127, a_L=32):
        expected_receipt = {
            "q_live": 2335,
            "n_tof_and": 17986,
            "n_t_lit": 24323,
            "n_rot": 753629,
            "n_clifford": 651850,
            "n_meas": 18304,
        }
        delta = {k: composed[k] - expected_receipt[k] for k in expected_receipt}
        self.assertEqual(delta, {k: 0 for k in expected_receipt}, f"non-zero delta: {delta}")

    def test_crosscheck_mode_b_n2048_delta_zero(self) -> None:
        """Composed counts of `MbLinearQftBloq(2048, 32, 'b', m=128, w0=8, d_exp=12)` match the Mode B receipt with delta = 0."""
        bloq = MbLinearQftBloq(2048, 32, "b", m=128, w0=8, d_exp=12)
        composed = bloq.composed_resource_tally()
        # Verus kernel receipt for Mode B at (n=2048, b=32, p=64, L=64, Q=127, m=128, B=2, w0=8, d=12):
        expected_receipt = {
            "q_live": 26783,
            "n_tof_and": 840514,
            "n_t_lit": 61696,
            "n_rot": 713856,
            "n_clifford": 5606346,
            "n_meas": 34688,
        }
        delta = {k: composed[k] - expected_receipt[k] for k in expected_receipt}
        self.assertEqual(delta, {k: 0 for k in expected_receipt}, f"non-zero delta: {delta}")


if __name__ == "__main__":
    unittest.main()
