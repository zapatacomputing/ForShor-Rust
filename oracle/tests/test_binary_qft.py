"""End-to-end: the standalone ``qft`` board at small widths against state-vector checks."""

import pytest

from sim import fourier as F


def _qft(price, **kw):
    req = {"board": "qft"}
    req.update(kw)
    r = price(req)
    return r


def _nums(r):
    return int(r["base_T"]), int(r["rotations"]), int(r["live_q"]), int(r.get("catalyst_q", 0))


@pytest.mark.parametrize("w", [4, 6, 8, 10])
def test_exact_driver_prices_a_full_qft(price, w):
    r = _qft(price, width=w)
    assert r.get("ok"), r
    base, rot, q, cat = _nums(r)
    mine = F.banded_qft_counts(w, w - 1)
    priced = F.priced_band(w, w - 1)
    assert (base, rot) == (priced["base_T"], priced["rotations"])
    assert rot == mine["rotations"], "rotation count must be the non-Clifford pairs"
    assert base >= mine["T"], "T must cover one real circuit"
    assert q == w + 1, "one reusable AND target beside the register"
    assert F.banded_qft_error(w, w - 1) < 1e-12 if w <= 6 else True


@pytest.mark.parametrize("w,m", [(6, 3), (6, 4), (8, 4), (10, 5)])
def test_classic_driver_band_and_omission_error(price, w, m):
    r = _qft(price, width=w, driver="classic", m=m)
    assert r.get("ok"), r
    base, rot, q, _ = _nums(r)
    band = m - 1
    mine = F.banded_qft_counts(w, band)
    priced = F.priced_band(w, band)
    assert (base, rot) == (priced["base_T"], priced["rotations"])
    assert base >= mine["T"] and rot == mine["rotations"]
    if w <= 6:
        dropped = w - m
        bound = 44 / 7 * (((dropped - 1) << dropped) + 1) / (1 << w) if dropped else 0.0
        assert F.banded_qft_error(w, band) <= bound + 1e-12


@pytest.mark.parametrize("w,t", [(4, 2), (6, 3), (8, 4), (8, 2)])
def test_direct_ct_driver(price, w, t):
    r = _qft(price, width=w, driver="directCT", t=t)
    assert r.get("ok"), r
    base, rot, q, _ = _nums(r)
    kept, my_base, my_rot = F.ct_pairs_tree(w, t)
    assert (base, rot) == (my_base, my_rot), (w, t)
    honest_t = 4 * my_rot                      # one AND per non-Clifford twiddle
    assert base >= honest_t
    assert q == w + 1
    if w <= 8:
        err = F.ct_qft_error(w, t)
        assert err <= F.ct_tail_bound(w, t) + 1e-9, (w, t, err)


@pytest.mark.parametrize("w,t", [(6, 3), (8, 4)])
def test_arithmetic_ct_takes_direct_ct_t_with_a_different_q(price, w, t):
    """Ledger G5/P7: arithmeticCT reports directCT's T but a larger Q.

    Either the T or the Q belongs to a different circuit; the oracle records which.
    """
    d = _qft(price, width=w, driver="directCT", t=t)
    a = _qft(price, width=w, driver="arithmeticCT", t=t)
    assert d.get("ok") and a.get("ok")
    same_t = (int(a["base_T"]), int(a["rotations"])) == (int(d["base_T"]), int(d["rotations"]))
    same_q = int(a["live_q"]) == int(d["live_q"])
    assert not (same_t and not same_q), (
        f"arithmeticCT at w={w}, t={t} charges directCT's T ({d['base_T']}) with "
        f"Q {a['live_q']} against {d['live_q']}: the two come from different circuits")


@pytest.mark.parametrize("w,m", [(8, 4), (10, 5)])
def test_catalytic_driver_declares_its_catalyst(price, w, m):
    """The catalytic Fourier must charge the gradient register it rotates against."""
    r = _qft(price, width=w, driver="catalytic", m=m)
    assert r.get("ok"), r
    base, rot, q, cat = _nums(r)
    k = m - 1
    assert base == 4 * k * (2 * w - k - 1)
    assert rot == 0, "the catalytic route pays no rotations"
    assert cat >= m, "a resident gradient of m bits must be live"
    # the gradient has to be PREPARED somewhere: m-3 rotations + 1 T (compose charges
    # this as `fourier_prep`).  On the standalone board it is absent (ledger G5/P7).
    assert q >= w + cat
