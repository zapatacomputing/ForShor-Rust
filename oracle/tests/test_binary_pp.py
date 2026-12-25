"""End-to-end: the ``pp`` board.

The pp board is pinned to 2048-bit operands, so the leaf cannot be made small; the
checks therefore compare the bill's *leaf census* (leaf count and rotations, which fix
the leaf width) with the leaf closed form this package verified circuit-by-circuit at
small widths, and compare Q with the register that the leaf's rotations act on.
"""

import copy

import pytest

from sim.leaves import priced_product_leaf, priced_signed_leaf

BAND = {
    "k": 3,
    "ops": [[3, 1, 2, 0, 0], [3, 1, 0, 0, 0], [4, 0], [4, 1], [4, 2], [2, 1],
            [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [3, 0, 1, 0, 0], [3, 1, 0, 0, 0],
            [3, 1, 2, 0, 1], [4, 0], [4, 1], [2, 1], [3, 1, 2, 0, 1], [0, 0, 1],
            [3, 0, 1, 0, 0], [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [1, 1, 1]],
    "points": [[False, 0], [False, 1], [True, 0], [False, -1], [False, -2]],
    "threshold": 41,
}


def _request(threshold, leaf=None, scratch_negation=False, sliced_add=False):
    band = copy.deepcopy(BAND)
    band["threshold"] = threshold
    req = {
        "board": "pp",
        "request": {"bands": [band], "exact_widths": True, "mode": "PhaseProduct",
                    "overflow": "grow", "scratch_negation": scratch_negation},
    }
    if sliced_add:
        req["request"]["sliced_add"] = True
    if leaf is not None:
        req["submitted"] = {"submitted_phase_leaf": leaf}
    return req


def _bill(price, **kw):
    r = price(_request(**kw))
    assert r.get("ok"), f"pp board refused: {str(r)[:300]}"
    return r["bill"]


@pytest.mark.parametrize("threshold", [41, 160])
def test_leaf_census_matches_the_leaf_closed_form(price, threshold):
    """leaves * (wx+wz) rotations, and base_T at least the leaves' own T."""
    b = _bill(price, threshold=threshold)
    leaves = int(b["leaves"])
    rots = int(b["rotations"])
    assert rots % (2 * leaves) == 0, (leaves, rots)
    w = rots // (2 * leaves)                      # square leaves of width w
    leaf = priced_product_leaf(w, w)
    assert leaf["rotations"] * leaves == rots
    assert int(b["base_T"]) >= leaf["T"] * leaves, (threshold, w)


@pytest.mark.parametrize("threshold", [41, 160])
def test_pp_q_covers_the_leaf_product_register(price, threshold):
    """The leaf's rotations act on a wx+wz-bit register, so Q must include it.

    v1.0.2 charges 0 for it on pp (ledger A2/A3) -- this check is the reproduction.
    """
    b = _bill(price, threshold=threshold)
    leaves, rots = int(b["leaves"]), int(b["rotations"])
    w = rots // (2 * leaves)
    extra = int(b["Q"]) - 2 * 2048
    assert extra >= 4 * w, (
        f"pp threshold {threshold}: leaf width {w}, Q extra {extra} < product leaf "
        f"ancillas {4 * w} (register 2w, row w, carries w)")


def test_signed_leaf_charges_its_shell(price):
    """The signed shell holds min(wx+3wz, wz+3wx)+1 beyond the operands (CIRCUITS.md);
    the product leaf holds (wx+wz)+2max. Q must hold the shell at a leaf and never
    drop below the product-leaf design by more than the shell saves."""
    leaf = {"schema": "forshor.phase-leaf/v1", "form": "signed_product"}
    base = _bill(price, threshold=41)
    signed = _bill(price, threshold=41, leaf=leaf)
    leaves, rots = int(base["leaves"]), int(base["rotations"])
    w = rots // (2 * leaves)
    shell, product = 4 * w + 1, 4 * w
    assert int(signed["Q"]) - 2 * 2048 >= shell, (
        f"signed shell at leaf width {w}: Q extra {int(signed['Q']) - 4096} < shell {shell}")
    assert int(signed["Q"]) >= int(base["Q"]) - max(0, product - shell)
    # T: the shell replaces the board leaf, and must cost 16*wx*wz per leaf
    # the signed bill reports the unsigned base and the shell saving it applied
    attr = signed["attribution"]
    assert int(attr["base_T"]) == int(base["base_T"])
    signed_base = int(attr["base_T"]) - int(attr["shell_saving_T"])
    assert signed_base <= int(base["base_T"]), "the shell is cheaper in T"
    saving = int(base["base_T"]) - signed_base
    per_leaf = priced_product_leaf(w, w)["T"] - priced_signed_leaf(w, w)["T"]
    assert saving == per_leaf * leaves, (saving, per_leaf * leaves)


def test_scratch_negation_charges_its_register(price):
    """Scratch negation is honest: T falls and Q rises by about the register width."""
    base = _bill(price, threshold=41)
    scr = _bill(price, threshold=41, scratch_negation=True)
    assert int(scr["Q"]) > int(base["Q"])
    assert int(scr["toffoli"]) < int(base["toffoli"])


def test_sliced_add_only_removes_ands(price):
    base = _bill(price, threshold=41)
    sl = _bill(price, threshold=41, sliced_add=True)
    assert int(sl["and"]) <= int(base["and"])
    assert int(sl["toffoli"]) == int(base["toffoli"])


@pytest.mark.parametrize("width", [128, 512])
def test_g33_signed_leaf_prices_at_small_widths_and_a8_flags_them(price, width):
    """G33: leaf options price below 2048 (small-n checks); A8: such a result is
    marked as not the board's operands, so it is never ranked."""
    plain = _request(41)
    plain["request"]["widths"] = [width, width]
    signed = _request(41, leaf={"form": "signed_product", "schema": "forshor.phase-leaf/v1"})
    signed["request"]["widths"] = [width, width]
    r0, r1 = price(plain), price(signed)
    assert r0.get("ok") and r1.get("ok"), (r0.get("reason"), r1.get("reason"))
    assert r0["board_operands"] is False and r1["board_operands"] is False
    assert r1["bill"]["Q"] >= r0["bill"]["Q"]
    assert price(_request(41))["board_operands"] is True
