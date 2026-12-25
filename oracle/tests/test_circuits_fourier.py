"""Fourier kernels, checked on the state vector at small widths."""

import math

import numpy as np
import pytest

from sim import fourier as F
from sim.rsim import Circ, bits


@pytest.mark.parametrize("w", [2, 3, 4, 5, 6])
def test_full_band_qft_is_the_exact_qft(w):
    U = F.banded_qft_matrix(w, w - 1)
    assert np.max(np.abs(U - F.qft_matrix(w))) < 1e-12


@pytest.mark.parametrize("w", [3, 4, 5, 6])
def test_banded_qft_error_is_under_the_declared_tail_bound(w):
    for band in range(1, w):
        depth = band + 1
        dropped = w - depth
        err = F.banded_qft_error(w, band)
        if dropped == 0:
            assert err < 1e-12
            continue
        bound = 44 / 7 * (((dropped - 1) << dropped) + 1) / (1 << w)
        assert err <= bound + 1e-12, (w, band, err, bound)


@pytest.mark.parametrize("w", [4, 6, 8, 10])
def test_band_rotation_count_matches_the_price(w):
    """The binary's `rotations` is exactly the count of non-Clifford controlled phases."""
    for band in range(1, w):
        mine = F.banded_qft_counts(w, band)
        priced = F.priced_band(w, band)
        assert mine["rotations"] == priced["rotations"], (w, band)
        assert priced["base_T"] >= mine["T"], (w, band)


@pytest.mark.parametrize("w,p", [(4, 2), (4, 4), (5, 3), (6, 2), (6, 3), (8, 2), (8, 4)])
def test_cooley_tukey_qft(w, p):
    """Exact once no twiddle is truncated; otherwise inside the declared tail bound."""
    err = F.ct_qft_error(w, p)
    if p >= -(-w // 2):
        assert err < 1e-10, (w, p, err)
    else:
        assert err <= F.ct_tail_bound(w, p) + 1e-12, (w, p, err, F.ct_tail_bound(w, p))


@pytest.mark.parametrize("b", [3, 4, 5, 6])
def test_phase_gradient_kick(b):
    """Adding v into a b-bit gradient register imparts exp(2 pi i v / 2^b) exactly."""
    for v in range(1 << b):
        assert F.kick_check(b, v) < 1e-12


@pytest.mark.parametrize("m", [2, 3, 4, 5, 6, 7, 8])
def test_hamming_weight_costs_m_minus_popcount(m):
    C = Circ()
    x = C.alloc(m)
    C.inputs_done()
    out = F.hamming_weight(C, x)
    for v in range(1 << m):
        st, _ = C.run(dict(zip(x, bits(v, m))))
        got = sum(st[q] << i for i, q in enumerate(out))
        assert got == bin(v).count("1"), (m, v, got)
    c = C.counts()
    assert c["and"] == m - bin(m).count("1"), (m, c["and"])
    assert c["toffoli"] == 0
    assert len(out) == m.bit_length()
