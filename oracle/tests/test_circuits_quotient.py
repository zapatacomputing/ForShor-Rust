"""The quotient-stream round, checked on every basis state at small widths."""

import pytest

from sim import quotient as Q
from sim.dirty import ntof, run, to_nat, write

CELLS = [(d, m) for d in (3, 4, 5) for m in (2, 3, 4) if d <= m + 2]


def _wires(d, m):
    data = list(range(d))
    work = list(range(100, 100 + m))
    idx = list(range(200, 200 + Q.index_width(m)))
    return data, work, idx, 50, 51, 52      # flag, valid, greater


@pytest.mark.parametrize("d,m", CELLS)
def test_step3_matches_its_spec_on_every_basis_state(d, m):
    data, work, idx, flag, valid, greater = _wires(d, m)
    for N in range(3, 1 << (d - 1), 2):
        ops = Q.step3(N, data, work, flag)
        assert ntof(ops) == Q.c_step3(N, d)
        for D in range(1 << d):
            for W in range(1 << m):
                b = write(work, W, write(data, D, {flag: False}))
                got = run(ops, b)
                want = Q.step3_spec(N, data, flag, b)
                assert all(got.get(q, False) == want.get(q, False) for q in data + [flag])


@pytest.mark.parametrize("d,m", CELLS)
def test_step4_matches_its_spec_and_returns_workspace_clean(d, m):
    data, work, idx, flag, valid, greater = _wires(d, m)
    for N in range(3, 1 << (d - 1), 2):
        ops = Q.step4(N, data, work, flag, valid, greater, idx)
        assert ntof(ops) == Q.c_step4(N, d, m)
        for D in range(1 << d):
            for W in range(1 << m):
                init = {flag: False, valid: False, greater: False}
                init.update({q: False for q in idx})
                b = write(work, W, write(data, D, init))
                got = run(ops, b)
                want = Q.step4_spec(N, data, work, flag, b)
                assert got[flag] == want[flag], (N, D, W)
                assert not got[valid] and not got[greater]
                assert not any(got[q] for q in idx)
                assert to_nat(data, got) == D and to_nat(work, got) == W


def test_lean_numerals_2048():
    """The modulus-free bounds reproduce the Lean Numerals2048 statement exactly."""
    assert Q.c_step3_ub(2049) == 178276
    assert Q.c_step4_ub(2049, 2347) == 836740653
    assert Q.index_width(2347) == 12
    assert Q.clean_peak(2347) == 14
