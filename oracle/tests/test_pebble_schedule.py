"""Pebbling schedules replayed as real circuits.

A three-level tree of ancilla-free adders (Takahashi-Tani-Kunihiro 2010, from
``sim.dirty``): every node holds a width-w output register; a leaf adds its own input
register into it, an inner node adds both children's outputs. A compute of node v
allocates v's output and runs its adds; an uncompute runs the adjoint (the adds
reversed) and frees the output. The replay is executed on basis states and counted by
``sim.rsim``.

The fixture ``crates/forshor-cli/src/pebble_fixtures.json`` pins, per schedule, the
values the verified kernel reports (``pebble_peak``, per-node multiplicity); the Rust
tests of the same names assert the kernel reproduces them. Here the circuit must
measure exactly those: peak ancilla = ``pebble_peak`` and Toffoli = sum of multiplicity
x one node's measured Toffoli.
"""

import json
import os
import random

import pytest

from sim.dirty import emit, inv, takahashi_add
from sim.rsim import Circ, DirtyFree, bits, inverse, value

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIXTURE = os.path.join(ROOT, "crates", "forshor-cli", "src", "pebble_fixtures.json")


def _fixture():
    with open(FIXTURE, encoding="utf-8") as fh:
        return json.load(fh)


F = _fixture()
W = F["width"]
PARENTS = F["parents"]
K = len(PARENTS)
CHILDREN = [[c for c in range(K - 1) if PARENTS[c] == v] for v in range(K)]


class Tree:
    """Inputs for the leaves; node outputs allocated and freed as the schedule runs."""

    def __init__(self):
        self.C = Circ()
        self.inputs = {v: self.C.alloc(W) for v in range(K) if not CHILDREN[v]}
        self.C.inputs_done()
        self.out = {}

    def sources(self, v):
        if not CHILDREN[v]:
            return [self.inputs[v]]
        return [self.out[c] for c in CHILDREN[v]]

    def adds(self, v):
        ops = []
        for src in self.sources(v):
            ops += takahashi_add(src, self.out[v])
        return ops

    def compute(self, v):
        assert v not in self.out, f"node {v} computed while live"
        self.out[v] = self.C.alloc(W)
        emit(self.C, self.adds(v))

    def uncompute(self, v, force=False):
        if v not in self.out:
            assert force, f"node {v} uncomputed while not live"
            self.out[v] = self.C.alloc(W)
        emit(self.C, inv(self.adds(v)))
        self.C.free(self.out.pop(v))

    def replay(self, schedule):
        for op, v in schedule:
            (self.compute if op == "compute" else self.uncompute)(v)
        return self

    def check(self, trials=64, seed=7):
        """Root holds the sum of the leaf inputs; inputs restored; nothing else left."""
        rng = random.Random(seed)
        root = self.out[K - 1]
        for _ in range(trials):
            vals = {v: rng.randrange(1 << W) for v in self.inputs}
            init = {}
            for v, reg in self.inputs.items():
                init.update(dict(zip(reg, bits(vals[v], W))))
            st, phase = self.C.run(init)
            assert phase == 0
            assert value(st, root) == sum(vals.values()) % (1 << W)
            for v, reg in self.inputs.items():
                assert value(st, reg) == vals[v]
            assert len(st) == W * (len(self.inputs) + 1), "an intermediate output leaked"


def _node_toffoli(v):
    """One compute of node v, alone, with its sources already present."""
    t = Tree()
    for c in range(v):
        t.compute(c)
    before = t.C.counts()["toffoli"]
    t.compute(v)
    return t.C.counts()["toffoli"] - before


def _measure(name):
    t = Tree().replay(F["schedules"][name]["schedule"])
    t.check()
    c = t.C.counts()
    return c["ancilla_peak"], c["toffoli"]


def _predicted(name):
    s = F["schedules"][name]
    cost = [_node_toffoli(v) for v in range(K)]
    assert cost == F["node_toffoli"]
    return s["pebble_peak"], sum(m * c for m, c in zip(s["multiplicity"], cost))


def test_node_costs_are_the_built_adders():
    assert [_node_toffoli(v) for v in range(K)] == F["node_toffoli"]
    assert F["node_toffoli"][0] == 2 * W - 2


def test_pebble_bennett_schedule_equals_unscheduled_price():
    # The unscheduled tree, built directly: compute every node, then the inverse of
    # every non-root compute block.
    u = Tree()
    start = u.C.mark()
    for v in range(K - 1):
        u.compute(v)
    below = u.C.block(start)
    u.compute(K - 1)
    u.C.extend(inverse(below))
    for v in range(K - 1):
        u.out.pop(v)
    u.check()
    cu = u.C.counts()

    b = Tree().replay(F["schedules"]["bennett"]["schedule"])
    b.check()
    cb = b.C.counts()
    assert (cb["ancilla_peak"], cb["toffoli"]) == (cu["ancilla_peak"], cu["toffoli"])
    assert b.C.ops == u.C.ops
    assert (cb["ancilla_peak"], cb["toffoli"]) == _predicted("bennett")
    assert cb["and"] == 0 and cb["rotations"] == 0


def test_pebble_lower_peak_more_t():
    pb, tb = _measure("bennett")
    pl, tl = _measure("lower_peak")
    assert pl < pb and tl > tb
    assert (pl, tl) == _predicted("lower_peak")


def test_pebble_uncompute_before_compute_refused():
    # Forced into a circuit, an uncompute before its compute subtracts the input from a
    # fresh zero register and frees it dirty.
    t = Tree()
    t.uncompute(0, force=True)
    init = {}
    for reg in t.inputs.values():
        init.update(dict(zip(reg, bits(1, W))))
    with pytest.raises(DirtyFree):
        t.C.run(init)
    # The schedule replay refuses it outright.
    bad = [["uncompute", 0]] + F["schedules"]["bennett"]["schedule"]
    with pytest.raises(AssertionError):
        Tree().replay(bad)
