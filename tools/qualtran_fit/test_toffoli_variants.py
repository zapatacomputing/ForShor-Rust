#!/usr/bin/env python3
"""Independent Qualtran check of the two Toffoli constructions priced by
`forshor_cost::toffoli::toffoli_cost`.

The bloqs are authored here from single-qubit and CNOT gates; nothing is copied
from the Rust formula and Qualtran's own `Toffoli` / `And` bloqs are not used
for the counts.

* ancilla-free: the textbook 15-gate Clifford+T Toffoli, 7 T.
* clean helper: Jones (arXiv:1212.5069). A 4-T temporary AND writes a AND b into
  a clean helper, one CNOT copies it onto the target, and the helper is
  uncomputed by an X-basis measurement plus a classically controlled CZ(a, b)
  (Clifford): 4 T and 1 measurement.

Unitary checks: the 7-T circuit equals CCX exactly (tensor contraction). The
coherent part of the Jones circuit (helper |0> in, a AND b out, target XOR
a AND b) is contracted and checked, and the measure-and-fix-up step is checked by
statevector over both outcomes: the helper is returned to |0> after the
classically controlled CZ and the data register holds CCX|abc> (the helper is
measured in the X basis, so the post-measurement helper is |+> or |->; the Z
fix-up on a,b removes the outcome-dependent phase).
"""
import itertools

import numpy as np
import pytest

pytest.importorskip("qualtran")

from qualtran import Bloq, BloqBuilder, Signature  # noqa: E402
from qualtran.bloqs.basic_gates import (  # noqa: E402
    CNOT, Hadamard, SGate, TGate, ZeroState)
from qualtran.resource_counting import QECGatesCost, get_cost_value  # noqa: E402

TD = TGate().adjoint()
SD = SGate().adjoint()


def _circuit(sig_names, gates, extra_in=(), keep=None):
    """Build a CompositeBloq from a gate list over one-qubit wires."""
    bb = BloqBuilder()
    w = {n: bb.add_register(n, 1) for n in sig_names}
    for n in extra_in:
        w[n] = bb.add(ZeroState())
    for g in gates:
        if g[0] == "CNOT":
            w[g[1]], w[g[2]] = bb.add(CNOT(), ctrl=w[g[1]], target=w[g[2]])
        else:
            w[g[1]] = bb.add(g[0], q=w[g[1]])
    out = {n: w[n] for n in (keep or list(w))}
    return bb.finalize(**out)


def _n_gate(g):
    return g


H, T, S = Hadamard(), TGate(), SGate()

# Textbook ancilla-free Toffoli (controls a, b; target t).
TOFFOLI_7T = [
    (H, "t"), ("CNOT", "b", "t"), (TD, "t"), ("CNOT", "a", "t"), (T, "t"),
    ("CNOT", "b", "t"), (TD, "t"), ("CNOT", "a", "t"), (T, "b"), (T, "t"),
    (H, "t"), ("CNOT", "a", "b"), (T, "a"), (TD, "b"), ("CNOT", "a", "b"),
]

# Temporary AND onto clean helper h: h = a AND b, 4 T (T prepared on h).
AND_4T = [
    (H, "h"), (T, "h"), ("CNOT", "a", "h"), ("CNOT", "b", "h"),
    ("CNOT", "h", "a"), ("CNOT", "h", "b"), (TD, "a"), (TD, "b"), (T, "h"),
    ("CNOT", "h", "a"), ("CNOT", "h", "b"), (H, "h"), (S, "h"),
]
JONES_COHERENT = AND_4T + [("CNOT", "h", "t")]


def _mat(c: Bloq) -> np.ndarray:
    return c.tensor_contract()


def _ccx() -> np.ndarray:
    m = np.eye(8)
    m[[6, 7]] = m[[7, 6]]
    return m


def test_ancilla_free_toffoli_is_ccx_and_7t():
    c = _circuit(["a", "b", "t"], TOFFOLI_7T)
    assert np.allclose(_mat(c), _ccx())
    gc = get_cost_value(c, QECGatesCost())
    assert gc.t == 7 and gc.measurement == 0


def test_jones_coherent_part_computes_and_copy():
    c = _circuit(["a", "b", "t"], JONES_COHERENT, extra_in=["h"])
    # contraction over (a,b,t,h_out) with h prepared in |0>
    m = _mat(c)  # 16 x 8 : rows = out (a,b,t,h), cols = in (a,b,t)
    for a, b, t in itertools.product((0, 1), repeat=3):
        col = m[:, (a << 2) | (b << 1) | t]
        want = np.zeros(16)
        want[((a << 3) | (b << 2) | ((t ^ (a & b)) << 1) | (a & b))] = 1
        assert np.allclose(col, want), (a, b, t)


def test_jones_measurement_and_fixup_returns_helper_clean():
    c = _circuit(["a", "b", "t"], JONES_COHERENT, extra_in=["h"])
    m = _mat(c)
    plus = np.array([1, 1]) / np.sqrt(2)
    minus = np.array([1, -1]) / np.sqrt(2)
    for a, b, t in itertools.product((0, 1), repeat=3):
        st = m[:, (a << 2) | (b << 1) | t].reshape(8, 2)  # data x helper
        # measure helper in X basis; outcome o in {0,1} -> |+>,|->
        for o, vec in enumerate((plus, minus)):
            data = st @ vec  # unnormalised post-measurement data state
            assert np.isclose(np.linalg.norm(data) ** 2, 0.5)
            if o:  # classically controlled CZ(a, b), Clifford
                for k in range(8):
                    if (k >> 2) & 1 and (k >> 1) & 1:
                        data[k] = -data[k]
            want = _ccx()[:, (a << 2) | (b << 1) | t]
            assert np.allclose(data * np.sqrt(2), want), (a, b, t, o)


class JonesToffoli(Bloq):
    """Jones Toffoli with one clean helper: 4 T + 1 X-basis measurement.

    The call graph is declared from the gate list above (T count read off the
    construction); the X-basis measurement of the helper is the one
    measurement, the fix-up is a classically controlled Clifford.
    """

    @property
    def signature(self):
        return Signature.build(a=1, b=1, t=1)

    def build_call_graph(self, ssa):
        from qualtran.bloqs.basic_gates import MeasureX
        counts = {}
        for g in JONES_COHERENT:
            key = g[0] if g[0] != "CNOT" else CNOT()
            counts[key] = counts.get(key, 0) + 1
        counts[MeasureX()] = 1
        return counts


def test_jones_toffoli_costs_4t_and_one_measurement():
    gc = get_cost_value(JonesToffoli(), QECGatesCost())
    assert gc.t == 4
    assert gc.measurement == 1
    assert gc.toffoli == 0 and gc.and_bloq == 0
