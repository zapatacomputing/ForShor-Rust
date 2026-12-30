"""End-to-end: the ``compose`` board at small sizes."""

import pytest

from sim import quotient as Q

# (n, work, rounds) = (n, n + 299, 2n - 1): the order-finding sizes of an n-bit run
SIZES = [(128, 427, 255), (256, 555, 511)]


def _request(n, work, rounds, multiplier=None, leaf=None):
    req = {"board": "compose", "contract_version": 1, "modules": {"A": "leaf"},
           "use": {"default": "A"}, "readout": "semiclassical",
           "leaf": leaf or {"form": "signed_product", "schema": "forshor.phase-leaf/v1"},
           "sizes": [{"n": n, "work": work, "rounds": rounds}]}
    if multiplier:
        req["multiplier"] = multiplier
    return req


def _ledger(price, **kw):
    r = price(_request(**kw))
    assert r.get("ok", True) and "evaluations" in r, f"compose refused: {str(r)[:300]}"
    inst = r["evaluations"][0]["instances"][0]
    return inst["ledger"], {p["role"]: p for p in inst["ledger"]["parts"]}


@pytest.mark.parametrize("n,work,rounds", SIZES)
def test_reference_topology_prices_every_role(price, n, work, rounds):
    led, rows = _ledger(price, n=n, work=work, rounds=rounds)
    for role in ("step1", "step2", "step5", "data", "work", "own"):
        assert role in rows, role
    assert int(led["Q_live"]) >= n + work + 2


@pytest.mark.parametrize("n,work,rounds", SIZES)
def test_quotient_stream_own_row_covers_the_verified_construction(price, n, work, rounds):
    """The scratch-free Steps 3/4 are priced at their verified lowering.

    ``Shor.AF.Quotient`` (re-verified in sim/quotient.py on every basis state at small
    widths; the closed form is evaluated here at the priced sizes) costs 4*(step3 + step4) T per round with 2 + indexWidth(work) clean qubits.
    """
    led, rows = _ledger(price, n=n, work=work, rounds=rounds, multiplier="quotient_stream")
    own = rows["own"]
    per_round = int(own["base_T"]) // int(own["count"])
    want = 4 * Q.round_toffoli_ub(n, work)
    assert per_round >= want, (
        f"quotient_stream own row charges {per_round} T/round at n={n}, work={work}; "
        f"the verified construction costs {want} ({want / max(per_round, 1):.0f}x more)")
    assert int(own["phase_extra"]) >= Q.clean_peak(work), (
        f"own peak {own['phase_extra']} < the construction's {Q.clean_peak(work)} clean qubits")


@pytest.mark.parametrize("n,work,rounds", SIZES)
def test_quotient_stream_drops_the_step4_product_pair(price, n, work, rounds):
    """A quotient stream replaces Step 4's product pair; keeping it would double-charge."""
    led, rows = _ledger(price, n=n, work=work, rounds=rounds, multiplier="quotient_stream")
    assert "step4" not in rows or int(rows["step4"]["base_T"]) == 0, rows.get("step4")


@pytest.mark.parametrize("n,work,rounds", SIZES)
def test_compose_leaf_sites_charge_their_product_register(price, n, work, rounds):
    """Each step site's T is a product-leaf T; its Q holds the product register."""
    led, rows = _ledger(price, n=n, work=work, rounds=rounds)
    # step1 multiplies the data register (n+1) by the work register: the rotations of
    # its leaves act on registers whose total width is at least the site's rotations
    for role in ("step1", "step2", "step5"):
        row = rows[role]
        rot_per_call = int(row["base_T"]) and int(row.get("rotations", 0)) // max(int(row["count"]), 1)
        if not rot_per_call:
            continue
        assert int(row["phase_extra"]) >= 1, row
