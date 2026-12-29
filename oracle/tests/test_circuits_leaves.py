"""Leaf circuits: the phase is checked on every input, then the price is compared."""

import pytest

from sim.leaves import (build_cphase_leaf, build_product_leaf, build_signed_leaf,
                        build_signed_triple_leaf, build_triple_leaf, check_leaf,
                        priced_product_leaf, priced_signed_leaf,
                        priced_signed_triple_leaf, priced_triple_leaf,
                        signed_shell_need, signed_triple_shell_need)

PP_SHAPES = [(2, 2), (3, 3), (4, 4), (2, 5), (5, 2), (3, 5), (4, 6)]


@pytest.mark.parametrize("wx,wz", PP_SHAPES)
def test_product_leaf_attains_the_priced_t_exactly(wx, wz):
    c = check_leaf(build_product_leaf, (wx, wz))
    p = priced_product_leaf(wx, wz)
    assert c["T"] == p["T"], (wx, wz, c["T"], p["T"])
    assert c["rotations"] == p["rotations"]
    assert c["toffoli"] + c["and"] == p["toffoli"] + p["and"]


@pytest.mark.parametrize("wx,wz", PP_SHAPES)
def test_product_leaf_ancilla_law(wx, wz):
    """At exactly the priced T the leaf holds (wx+wz) + 2*max(wx,wz) ancillas.

    (wx+wz) is the product register the rotations act on -- the unavoidable floor --
    and 2*max is the row register plus the Gidney carries of the row adder.
    """
    c = check_leaf(build_product_leaf, (wx, wz))
    assert c["ancilla_peak"] == (wx + wz) + 2 * max(wx, wz)


@pytest.mark.parametrize("wx,wz", [(3, 3), (4, 4), (3, 5)])
def test_product_leaf_min_q_variant_costs_more_t(wx, wz):
    """The min-Q leaf (Cuccaro row adds) holds (wx+wz)+max+2 and costs more T."""
    gid = check_leaf(build_product_leaf, (wx, wz))
    cuc = check_leaf(build_product_leaf, (wx, wz), adder="cuccaro")
    assert cuc["ancilla_peak"] == (wx + wz) + max(wx, wz) + 2
    assert cuc["ancilla_peak"] < gid["ancilla_peak"]
    assert cuc["T"] > gid["T"]
    assert cuc["rotations"] == gid["rotations"]


@pytest.mark.parametrize("wx,wz", [(3, 3), (4, 4)])
def test_controlled_product_leaf(wx, wz):
    """One control gating the whole phase: +4 T per rotation, and no extra peak."""
    plain = check_leaf(build_product_leaf, (wx, wz))
    ctrl = check_leaf(build_product_leaf, (wx, wz), controlled=True)
    p = priced_product_leaf(wx, wz, controlled=True)
    assert ctrl["T"] == p["T"] == plain["T"] + 4 * plain["rotations"]
    assert ctrl["ancilla_peak"] == plain["ancilla_peak"]


@pytest.mark.parametrize("wx,wz", [(2, 2), (3, 3), (4, 4), (3, 5), (2, 6)])
def test_signed_product_shell(wx, wz):
    c = check_leaf(build_signed_leaf, (wx, wz))
    p = priced_signed_leaf(wx, wz)
    assert c["T"] == p["T"] == 16 * wx * wz
    assert c["rotations"] == p["rotations"] == wx + wz
    assert c["ancilla_peak"] == wx + 3 * wz + 1


@pytest.mark.parametrize("wx,wy,wz", [(2, 2, 2), (3, 3, 3), (2, 3, 4)])
def test_triple_leaf(wx, wy, wz):
    c = check_leaf(build_triple_leaf, (wx, wy, wz))
    p = priced_triple_leaf(wx, wy, wz)
    assert c["T"] == p["T"]
    assert c["rotations"] == p["rotations"]
    assert c["ancilla_peak"] == (wx + wy) + (wx + wy + wz) + 2 * max(wx + wy, wz)


def test_signed_triple_shell_diagonal():
    """Exhaustive diagonal check at w = 2, 3 plus measured peak and T at w = 1..4."""
    for w, expected_peak in [(1, 8), (2, 15), (3, 22), (4, 29)]:
        c = check_leaf(build_signed_triple_leaf, (w, w, w), exhaustive_limit=512)
        p = priced_signed_triple_leaf(w, w, w)
        assert c["T"] == p["T"] == 48 * w * w
        assert c["rotations"] == p["rotations"] == max(3 * w - 2, 1)
        assert c["ancilla_peak"] == expected_peak == (w + w) + signed_shell_need(w + w, w)
        assert signed_triple_shell_need(w, w, w) == expected_peak
    for wx, wy, wz in [(2, 3, 4), (4, 2, 3), (3, 4, 2), (2, 2, 5)]:
        c = check_leaf(build_signed_triple_leaf, (wx, wy, wz), exhaustive_limit=512)
        p = priced_signed_triple_leaf(wx, wy, wz)
        assert c["T"] == p["T"]
        assert c["rotations"] == p["rotations"]
        assert c["ancilla_peak"] == (wx + wy) + signed_shell_need(wx + wy, wz)


@pytest.mark.parametrize("wx,wz,controlled",
                         [(2, 2, False), (3, 3, False), (3, 4, False), (3, 3, True)])
def test_cphase_leaf(wx, wz, controlled):
    """Lean's naive leaf: no product register at all, wx*wz+wx+wz merged rotations."""
    c = check_leaf(build_cphase_leaf, (wx, wz), controlled=controlled)
    assert c["rotations"] == wx * wz + wx + wz
    assert c["ancilla_peak"] == (1 if controlled else 0)
    assert c["toffoli"] == 0
    assert c["and"] == (wx if controlled else 0)
