"""End-to-end: the HRS comparator board at small n against the built circuits.

``{"board":"comparator","kind":"hrs","n":n,"work":n+2}`` accepts small sizes, so every
PhaseProduct site of one round can be built and checked here.
"""

import pytest

from sim import hrs
from sim.leaves import build_product_leaf, check_leaf

NS = [4, 6, 8, 12]


def _reply(price, n):
    r = price({"board": "comparator", "kind": "hrs", "n": n, "work": n + 2})
    assert r.get("ok", True) and "ledger" in r, f"comparator board refused n={n}: {r}"
    return r


@pytest.mark.parametrize("n", NS)
def test_every_phase_product_site_prices_exactly_its_circuit(price, n):
    r = _reply(price, n)
    rows = hrs.check_leaf_sites(r)
    assert rows, "no PhaseProduct sites in the ledger"
    for row in rows:
        assert row["binary_base_T"] == row["priced_T"], row
        assert row["binary_rotations"] == row["priced_rotations"], row
        if row["simulated"]:
            assert row["simulated"]["T"] == row["binary_base_T"], row
            assert row["simulated"]["rotations"] == row["binary_rotations"], row


@pytest.mark.parametrize("n", NS)
def test_simulated_site_ancilla_matches_the_measured_law(price, n):
    r = _reply(price, n)
    for row in hrs.check_leaf_sites(r):
        if row["simulated"]:
            assert row["simulated"]["ancilla_peak"] == row["need_min_t"], row


@pytest.mark.parametrize("n", NS)
def test_whole_comparator_q_covers_one_real_circuit(price, n):
    """Q must be at least registers + the product register the T price already assumes.

    This is the (Q, T) honesty rule: the rotations of each leaf act on a wx+wz-bit
    register, so that register is live.  v1.0.2 charges 2 qubits for it (ledger A2/A4).
    """
    r = _reply(price, n)
    h = hrs.honest_q(r)
    assert h["binary_Q_live"] >= h["Q_floor"], (
        f"n={n}: Q_live {h['binary_Q_live']} < floor {h['Q_floor']} "
        f"(registers {h['registers']} + product register of site "
        f"{h['worst_site']['slot']} PP({h['worst_site'].get('xw')},"
        f"{h['worst_site'].get('zw')}))")


@pytest.mark.parametrize("n", NS)
def test_qft_sites_are_not_underpriced_in_t(price, n):
    """Every Fourier site must cost at least the honest banded-QFT circuit."""
    from sim.fourier import banded_qft_counts
    r = _reply(price, n)
    for s in r["ledger"]["evidence"]["sites"]:
        if s.get("template") not in hrs.QFT_TEMPLATES:
            continue
        w = int(s["xw"])
        honest = banded_qft_counts(w, w - 1)
        assert int(s["per_call"]["base_T"]) >= honest["T"], (s["slot"], w)
        assert int(s["per_call"]["rotations"]) >= honest["rotations"], (s["slot"], w)


@pytest.mark.parametrize("n", NS)
def test_hrs_shell_row(price, n):
    """The shell: two Toffolis plus phase-gradient rotations, one workspace qubit."""
    r = _reply(price, n)
    own = [p for p in r["comparator_parts"] if p["role"] == "own"]
    assert own, "no shell row"
    row = own[0]
    ref = row["reference"]
    assert ref["kernel"] == "hrs_shell"
    assert int(row["per_call"]["base_T"]) >= 4 * int(ref["toffolis"]), row
    # the gradient rotations act on wires that are already live; one workspace qubit
    # covers the in-place Toffolis (Jones' 4 T construction needs one clean ancilla)
    assert row["phase_extra"] >= 1, row
    assert int(row["per_call"]["rotations"]) == int(ref["gradients"]) * (int(ref["gradient_width"]) - 3), row
