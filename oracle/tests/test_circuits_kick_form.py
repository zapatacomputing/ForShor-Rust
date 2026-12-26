"""The AF-B2u kick form against the plain tap emission, phase by phase on every input.

The ancilla-free walk phases a bit against partner registers.  The plain emission spends three
rotations on each (b, p) bit pair; the AF-B2u kick form spends one kick per pair and merges
every remaining share into one kick per wire (`sim/kickform.py`, transcribed from ForShor
`AF/KickForm.lean`).  Merging rotations on a wire is exact, so the two must be the same
diagonal unitary: the same phase on every basis state, every wire restored.

These checks need no binary.  `test_shave_kick_scopes.py` and `test_b3_sites_and_kick_budget.py`
hold ForShor-Rust's own prices to the census this file's law describes.
"""

from fractions import Fraction
import itertools
import random

import pytest

from sim.kickform import (b2u_program, exact_phase, pairs, phase_of, plain_program, sites)

# (name, blocks, controlled): a block is (b, [(register, signed, coefficient), ...]).
# Wire ids are disjoint; the control is 90 and the `and` transient 91.
PROGRAMS = [
    ("one pair", [(0, [([1], False, Fraction(1))])]),
    ("one unsigned register", [(0, [([1, 2, 3], False, Fraction(1, 2))])]),
    ("one signed register", [(0, [([1, 2, 3], True, Fraction(3, 4))])]),
    ("two partners of one bit", [(0, [([1, 2], False, Fraction(1)), ([3, 4], True, Fraction(-1, 2))])]),
    ("two bits, the same register", [(0, [([2, 3], False, Fraction(1, 4))]),
                                     (1, [([2, 3], False, Fraction(3, 8))])]),
    ("two bits, flushed between", [(0, [([2, 3], False, Fraction(1, 4))]), "flush",
                                   (1, [([2, 3], False, Fraction(3, 8))])]),
    # A register keeps one reading inside an accumulator scope (Lean `addAcc` keys on the register).
    ("shared and private registers", [(0, [([2, 3], True, Fraction(1, 2)), ([4], False, Fraction(1))]),
                                      (1, [([2, 3], True, Fraction(-1, 4))])]),
    ("coefficients that cancel", [(0, [([1, 2], False, Fraction(1, 2))]),
                                  (0, [([1, 2], False, Fraction(-1, 2))])]),
]


def _wires(blocks, controlled):
    out = set()
    for item in blocks:
        if item == "flush":
            continue
        out.add(item[0])
        for reg, _, _ in item[1]:
            out.update(reg)
    if controlled:
        out.add(90)
    return sorted(out)


def _states(wires, controlled, limit=4096):
    """Every basis state of the wires (the transient always starts at 0)."""
    if 1 << len(wires) > limit:
        rng = random.Random(11)
        picks = [[rng.randrange(2) for _ in wires] for _ in range(300)]
    else:
        picks = list(itertools.product((0, 1), repeat=len(wires)))
    for vals in picks:
        st = dict(zip(wires, vals))
        if controlled:
            st[91] = 0
        yield st


@pytest.mark.parametrize("controlled", [False, True])
@pytest.mark.parametrize("name,blocks", PROGRAMS)
def test_the_kick_form_is_the_plain_emissions_phase(name, blocks, controlled):
    """Same phase on every input, and every wire (the transient included) restored."""
    ctrl, t = (90, 91) if controlled else (None, None)
    plain = plain_program(blocks, ctrl, t)
    kicked = b2u_program(blocks, ctrl, t)
    wires = _wires(blocks, controlled)
    checked = 0
    for st in _states(wires, controlled):
        want = exact_phase(blocks, st, ctrl)
        assert phase_of(plain, st) == want, (name, st, "plain")
        assert phase_of(kicked, st) == want, (name, st, "b2u")
        checked += 1
    assert checked > 0


@pytest.mark.parametrize("name,blocks", PROGRAMS)
def test_the_plain_emission_spends_three_rotations_a_pair(name, blocks):
    assert sites(plain_program(blocks)) == 3 * pairs(blocks)


@pytest.mark.parametrize("name,blocks", PROGRAMS)
def test_the_kick_form_spends_one_kick_a_pair_plus_one_a_merged_wire(name, blocks):
    """`CP + LIN`: one kick per pair, one site kick per block and one per deferred register bit."""
    blocks_only = [b for b in blocks if b != "flush"]
    merged = len(blocks_only)
    seen: list[tuple] = []
    for item in blocks:
        if item == "flush":
            seen = []
            continue
        for reg, _, _ in item[1]:
            if tuple(reg) not in seen:
                seen.append(tuple(reg))
                merged += len(reg)
    got = sites(b2u_program(blocks))
    assert got == pairs(blocks) + merged
    assert got <= 3 * pairs(blocks)


def test_a_dropped_deferred_kick_breaks_the_phase():
    """The negative control: the merged shares are not spare."""
    blocks = [(0, [([1, 2], False, Fraction(1, 2))])]
    ops = b2u_program(blocks)
    for drop in range(len(ops)):
        if ops[drop][0] != "kick":
            continue
        broken = ops[:drop] + ops[drop + 1:]
        assert any(phase_of(broken, st) != exact_phase(blocks, st)
                   for st in _states(_wires(blocks, False), False))
