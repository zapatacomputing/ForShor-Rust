"""The controlled -i phase fixup is S = diag(1, i), never S-dagger.

A coherent control on a block whose action carries a global factor -i must
multiply the control by S = diag(1, i): ctrl(-i U) then S on the control is
ctrl(U).  S-dagger would instead give ctrl(-U).
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

import numpy as np

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
WS = TOOLS.parent
for p in (str(TOOLS), str(WS)):
    if p not in sys.path:
        sys.path.insert(0, p)

from qualtran import BloqBuilder  # noqa: E402
from qualtran import QUInt
from qualtran.bloqs.basic_gates import CNOT, CZ, SGate, TGate, Toffoli, ZPowGate
from qualtran.bloqs.bookkeeping import Join, Split  # noqa: E402
from qualtran.resource_counting import QECGatesCost, get_cost_value  # noqa: E402

from qualtran_fit.bloqs import arithmetic  # noqa: E402
from qualtran_fit.bloqs.arithmetic import TtkCleanAdderBloq  # noqa: E402
from qualtran_fit.bloqs.phase_product import LoadFreeLeafPBloq  # noqa: E402
from qualtran_fit.bloqs.phase_triple_product import LoadFreePtpLeafPBloq  # noqa: E402

S_MATRIX = np.diag([1, 1j])
EYE2 = np.eye(2)


def _ctrl(u: np.ndarray) -> np.ndarray:
    d = u.shape[0]
    out = np.zeros((2 * d, 2 * d), dtype=complex)
    out[:d, :d] = np.eye(d)
    out[d:, d:] = u
    return out


def _on_control(g: np.ndarray, d: int) -> np.ndarray:
    return np.kron(g, np.eye(d))


def _bloqs():
    return {
        "pp_2x2": LoadFreeLeafPBloq(2, 2, controlled=True),
        "pp_8x8": LoadFreeLeafPBloq(8, 8, controlled=True),
        "ptp_2x2x2": LoadFreePtpLeafPBloq(2, 2, 2, controlled=True),
        "ptp_8x8x8": LoadFreePtpLeafPBloq(8, 8, 8, controlled=True),
    }


def _fixup_gates(bloq):
    """The single-qubit phase gates the call graph bills (S or its adjoint)."""
    counts = dict(bloq.build_call_graph(None))
    s_like = [k for k in counts if k == SGate() or k == SGate().adjoint()]
    assert sum(counts[k] for k in s_like) == 1
    return s_like


# T counts of the four bloqs at the base commit (S and S-dagger are Clifford).
BASE_T = {
    "pp_2x2": 276,
    "pp_8x8": 1872,
    "ptp_2x2x2": 404,
    "ptp_8x8x8": 4238,
}


class SFixupTests(unittest.TestCase):
    def test_s_matrix_is_diag_1_i(self) -> None:
        np.testing.assert_allclose(SGate().tensor_contract(), S_MATRIX, atol=1e-12)

    def test_positive_billed_gate_times_hand_built_ctrl_minus_i_u(self) -> None:
        # Small width: U = diagonal phase block on a 2-qubit target.
        u = np.diag(np.exp(1j * np.array([0.3, 1.1, -0.7, 2.0])))
        ctrl_minus_i_u = _ctrl(-1j * u)
        for name, bloq in _bloqs().items():
            (g,) = _fixup_gates(bloq)
            g_mat = np.asarray(g.tensor_contract())
            got = _on_control(g_mat, 4) @ ctrl_minus_i_u
            np.testing.assert_allclose(got, _ctrl(u), atol=1e-12, err_msg=name)

    def test_billed_gate_is_s_not_s_dagger(self) -> None:
        for name, bloq in _bloqs().items():
            self.assertEqual(_fixup_gates(bloq), [SGate()], name)

    def test_negative_control_s_dagger_gives_ctrl_minus_u(self) -> None:
        u = np.diag(np.exp(1j * np.array([0.3, 1.1, -0.7, 2.0])))
        sdag = np.asarray(SGate().adjoint().tensor_contract())
        got = _on_control(sdag, 4) @ _ctrl(-1j * u)
        self.assertFalse(np.allclose(got, _ctrl(u), atol=1e-9))
        np.testing.assert_allclose(got, _ctrl(-u), atol=1e-12)

    def test_contracted_bloq_fixup_restores_ctrl_u(self) -> None:
        # Real contraction: ctrl(-i Z) = (-i phase on control) then CZ; the billed
        # fixup gate after it must give CZ = ctrl(Z).  The -i on the control is
        # diag(1, -i) = S-dagger by construction of the test circuit.
        def circuit(fix):
            bb = BloqBuilder()
            c, t = bb.add_register("c", 1), bb.add_register("t", 1)
            c = bb.add(SGate().adjoint(), q=c)
            c, t = bb.add(CZ(), q1=c, q2=t)
            c = bb.add(fix, q=c)
            return bb.finalize(c=c, t=t).tensor_contract()

        cz = np.diag([1, 1, 1, -1])
        for name, bloq in _bloqs().items():
            (g,) = _fixup_gates(bloq)
            np.testing.assert_allclose(circuit(g), cz, atol=1e-12, err_msg=name)
        # negative control: S-dagger leaves ctrl(-Z)
        self.assertFalse(np.allclose(circuit(SGate().adjoint()), cz, atol=1e-9))

    def test_ttk_adder_adds_no_phase_gate(self) -> None:
        phase = {SGate(), SGate().adjoint(), TGate(), TGate().adjoint(), ZPowGate(exponent=1), ZPowGate(exponent=-1)}
        for w in range(2, 7):
            b = TtkCleanAdderBloq(w)
            cg = dict(b.build_call_graph(None))
            self.assertEqual(set(cg), {Toffoli(), CNOT()}, w)
            for bi in b.decompose_bloq().bloq_instances:
                self.assertNotIn(bi.bloq, phase, w)
                self.assertIn(bi.bloq, (Toffoli(), CNOT(), Split(QUInt(w)), Join(QUInt(w))), w)

    def test_ttk_adder_unitary_is_exact_permutation(self) -> None:
        for w in (2, 3, 4):
            u = np.asarray(TtkCleanAdderBloq(w).decompose_bloq().tensor_contract())
            self.assertTrue(np.all(np.isclose(u, 0) | np.isclose(u, 1)), w)
            np.testing.assert_allclose(u.sum(axis=0), 1, atol=1e-12)
            np.testing.assert_allclose(u.sum(axis=1), 1, atol=1e-12)

    def test_ttk_adder_toffoli_count_is_2_w_minus_1(self) -> None:
        for w in range(2, 7):
            b = TtkCleanAdderBloq(w)
            cg = dict(b.build_call_graph(None))[Toffoli()]
            dec = sum(1 for bi in b.decompose_bloq().bloq_instances if bi.bloq == Toffoli())
            self.assertEqual(cg, 2 * (w - 1), w)
            self.assertEqual(dec, cg, w)

    def test_bennett_doubled_takahashi_is_retired(self) -> None:
        # The doubled (4(w-1) Toffoli) bridge disagrees with the exact 2(w-1) census.
        self.assertFalse(hasattr(arithmetic, "TakahashiDirtyBennettBloq"))

    def test_t_counts_unchanged_from_base(self) -> None:
        for name, bloq in _bloqs().items():
            t = get_cost_value(bloq, QECGatesCost()).total_t_count()
            self.assertEqual(t, BASE_T[name], name)


if __name__ == "__main__":
    unittest.main()
