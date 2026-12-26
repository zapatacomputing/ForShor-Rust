"""The AF-B2u kick form on the PhaseTripleProduct, phase by phase on every input.

A triple product's phase is ``a * val(X) * val(Y) * val(Z)``, so its taps are not one bit against one register: the
leaf turns each bit pair into its parity with a CNOT (``x * y = (x + y - (x XOR y)) / 2``), and every slice of the walk
is a pairwise product under an overflow bit, ``theta * c * b * val(R)``, carried by the `and` form on one clean
transient (``t = c AND b``).  `sim/kickform.py` builds both emissions gate by gate (transcribed from ForShor
`PTP/AF/Kick.lean`: `leafK3`, the controlled slices `realise cfg (some b)`); these checks hold them to the exact triple
product on every basis state of small signed and unsigned registers, every wire and the transient restored, their
site counts to the binary's census law (`kick_inst`, the kick-form leaf), and the transient as the one qubit the kick
form adds.  Negative controls: a transient on an operand qubit, a slice without its control, a dropped kick, a leaf
pair without its CNOT.

These need no binary; `test_b3_sites_and_kick_budget.py` holds ForShor-Rust's PTP price to the same circuit.
"""

from fractions import Fraction
import itertools

import pytest

from sim.kickform import (CX, KICK, TOF, b2u_program, cnots, exact_phase3, kick_inst_law, leaf3_b2u, leaf3_law,
                          leaf3_plain, phase_of, plain_program, sites, slice_blocks, toffolis, triple_by_slices,
                          triple_walk_step, wires)

T = 99  # the transient: a fresh wire outside every operand


def regs(wx, wy, wz):
    X = list(range(0, wx))
    Y = list(range(10, 10 + wy))
    Z = list(range(20, 20 + wz))
    return X, Y, Z


def states(X, Y, Z, transient=True):
    ws = X + Y + Z
    for vals in itertools.product((0, 1), repeat=len(ws)):
        st = dict(zip(ws, vals))
        if transient:
            st[T] = 0
        yield st


SHAPES = [(1, 1, 1), (2, 2, 2), (2, 3, 1), (3, 2, 3), (3, 3, 3)]
SIGNS = [(True, True, True), (False, False, False), (True, False, True)]
ANGLES = [Fraction(3, 7), Fraction(-5, 16)]


def _check(ops, a, X, Y, Z, fx, fy, fz, transient=True):
    n = 0
    for st in states(X, Y, Z, transient):
        assert phase_of(ops, st) == exact_phase3(a, X, Y, Z, fx, fy, fz, st), st
        n += 1
    return n


# ----------------------------------------------------------------- the same diagonal unitary

@pytest.mark.parametrize("a", ANGLES)
@pytest.mark.parametrize("fx,fy,fz", SIGNS)
@pytest.mark.parametrize("wx,wy,wz", SHAPES)
def test_the_leaf_in_kick_form_is_the_triple_product(wx, wy, wz, fx, fy, fz, a):
    """`leafK3` and the plain CPhase grids: both ``a*X*Y*Z`` on every input, every wire restored, no transient."""
    X, Y, Z = regs(wx, wy, wz)
    plain = leaf3_plain(a, X, Y, Z, fx, fy, fz)
    kicked = leaf3_b2u(a, X, Y, Z, fx, fy, fz)
    assert _check(plain, a, X, Y, Z, fx, fy, fz, transient=False) == 2 ** (wx + wy + wz)
    assert _check(kicked, a, X, Y, Z, fx, fy, fz, transient=False) == 2 ** (wx + wy + wz)
    assert wires(kicked) <= set(X + Y + Z) and toffolis(kicked) == 0


@pytest.mark.parametrize("a", ANGLES)
@pytest.mark.parametrize("fx,fy,fz", SIGNS)
@pytest.mark.parametrize("wx,wy,wz", SHAPES)
def test_controlled_slices_in_the_and_form_are_the_triple_product(wx, wy, wz, fx, fy, fz, a):
    """Every bit of Z a control over the pairwise product X*Y: the `and` form on one transient, which starts and ends
    at 0, is ``a*X*Y*Z`` on every input; so is the plain slice."""
    X, Y, Z = regs(wx, wy, wz)
    for form in ("plain", "b2u"):
        ops = triple_by_slices(a, X, Y, Z, fx, fy, fz, T, form)
        assert _check(ops, a, X, Y, Z, fx, fy, fz) == 2 ** (wx + wy + wz), form


@pytest.mark.parametrize("a", ANGLES)
@pytest.mark.parametrize("fx,fy,fz", SIGNS)
@pytest.mark.parametrize("wx,wy,wz", [(2, 2, 2), (2, 3, 3), (3, 3, 3), (3, 2, 4)])
def test_a_walk_node_slice_and_child_is_the_triple_product(wx, wy, wz, fx, fy, fz, a):
    """The walk's shape: Z's top bit an overflow bit consumed by a controlled slice, the rest a child triple product
    (the leaf). Both forms are ``a*X*Y*Z``; the kick form names exactly one wire beyond the operands, the transient."""
    X, Y, Z = regs(wx, wy, wz)
    plain = triple_walk_step(a, X, Y, Z, fx, fy, fz, T, "plain")
    kicked = triple_walk_step(a, X, Y, Z, fx, fy, fz, T, "b2u")
    _check(plain, a, X, Y, Z, fx, fy, fz)
    _check(kicked, a, X, Y, Z, fx, fy, fz)
    assert wires(kicked) - set(X + Y + Z) == {T}
    assert sites(kicked) < sites(plain)


# ----------------------------------------------------------------- the site census

@pytest.mark.parametrize("wx,wy,wz", SHAPES + [(4, 3, 5)])
def test_the_kick_form_leaf_census_is_the_binarys_law(wx, wy, wz):
    """Per pair a site kick, ``wz`` partner kicks and ``wz`` flushed kicks; then one ``X x Z`` and one ``Y x Z``
    grid with one flush each. CNOTs: the pair conjugation and two per partner bit per block."""
    X, Y, Z = regs(wx, wy, wz)
    kicked = leaf3_b2u(Fraction(1, 3), X, Y, Z, True, True, True)
    assert (sites(kicked), cnots(kicked)) == leaf3_law(wx, wy, wz)
    plain = leaf3_plain(Fraction(1, 3), X, Y, Z, True, True, True)
    assert sites(plain) == 3 * (wx * wy * wz + wx * wz + wy * wz)


@pytest.mark.parametrize("nb,m", [(1, 1), (2, 3), (3, 2), (4, 4)])
def test_a_controlled_block_costs_one_and_and_the_uncontrolled_kicks(nb, m):
    """A controlled instance of ``nb`` blocks against an ``m``-bit register: the same kicks as uncontrolled (a site
    kick per block, ``m`` partner kicks per block, ``m`` at the flush), plus one `and` per block (two Toffolis)."""
    B, R = list(range(nb)), list(range(10, 10 + m))
    blocks = slice_blocks(Fraction(1, 5), B, R, False, True)
    ctrl = b2u_program(blocks, 50, T)
    unctrl = b2u_program(blocks)
    law = kick_inst_law([(nb, [m])], [m], True)
    assert (sites(ctrl), cnots(ctrl), toffolis(ctrl) // 2) == law
    assert sites(ctrl) == sites(unctrl) and toffolis(ctrl) == 2 * nb and toffolis(unctrl) == 0


@pytest.mark.parametrize("wx,wy,wz", SHAPES)
def test_slices_in_kick_form_spend_fewer_sites_than_the_plain_rotations(wx, wy, wz):
    """The plain slice spends three rotations on every (bit, partner bit) pair under the control; the kick form one per
    pair plus one merged kick per block and per flushed wire."""
    X, Y, Z = regs(wx, wy, wz)
    plain = triple_by_slices(Fraction(1, 3), X, Y, Z, True, True, True, T, "plain")
    kicked = triple_by_slices(Fraction(1, 3), X, Y, Z, True, True, True, T, "b2u")
    pairs = wz * wx * wy
    assert sites(plain) == 3 * pairs
    assert sites(kicked) == pairs + wz * wx + wz * wy
    assert toffolis(kicked) == 2 * wz * wx


# ----------------------------------------------------------------- negative controls

def test_a_transient_on_an_operand_qubit_breaks_the_slices():
    X, Y, Z = regs(2, 2, 2)
    a = Fraction(3, 7)
    ops = triple_by_slices(a, X, Y, Z, True, True, True, Y[0], "b2u")
    with pytest.raises(AssertionError):
        _check(ops, a, X, Y, Z, True, True, True, transient=False)


def test_a_slice_without_its_control_is_not_the_triple_product():
    X, Y, Z = regs(2, 2, 2)
    a = Fraction(3, 7)
    ops = triple_by_slices(a, X, Y, Z, True, True, True, T, "b2u")
    unctrl = [o for o in ops if o[0] != TOF]
    # Without the Toffolis the blocks kick the transient, which never leaves 0: the phase is lost.
    assert any(phase_of(unctrl, st) != exact_phase3(a, X, Y, Z, True, True, True, st) for st in states(X, Y, Z))


def test_every_kick_of_the_kick_form_leaf_is_needed():
    X, Y, Z = regs(2, 2, 2)
    a = Fraction(3, 7)
    ops = leaf3_b2u(a, X, Y, Z, True, True, True)
    for drop in range(len(ops)):
        if ops[drop][0] != KICK or ops[drop][2] == 0:
            continue
        broken = ops[:drop] + ops[drop + 1:]
        assert any(phase_of(broken, st) != exact_phase3(a, X, Y, Z, True, True, True, st)
                   for st in states(X, Y, Z, transient=False)), drop


def test_a_leaf_pair_without_its_parity_cnot_is_not_the_triple_product():
    X, Y, Z = regs(2, 2, 2)
    a = Fraction(3, 7)
    ops = leaf3_b2u(a, X, Y, Z, True, True, True)
    stripped = [o for o in ops if not (o[0] == CX and o[1] in X and o[2] in Y)]
    assert any(phase_of(stripped, st) != exact_phase3(a, X, Y, Z, True, True, True, st)
               for st in states(X, Y, Z, transient=False))
