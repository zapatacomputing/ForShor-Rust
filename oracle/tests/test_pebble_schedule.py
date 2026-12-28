"""Pebbling schedules replayed as real circuits.

A two-level band tree of ancilla-free adders (Takahashi-Tani-Kunihiro 2010, from
``sim.dirty``): every node holds a width-w output register; a leaf adds its own input
register into it, a band node adds each sub-part's output. A compute of node v allocates
v's output and runs its adds; an uncompute runs the adjoint (the adds reversed) and
frees the output. The replay is executed on basis states and counted by ``sim.rsim``.

The shape is not declared anywhere: the fixture
``crates/forshor-cli/src/pebble_fixtures.json`` holds the band tree as nested sub-part
lists, and both sides derive the parent array from it by the same postorder walk -- here
in :func:`derive_parents`, in the pricer by reading the design subtree. The fixture also
pins, per schedule, what the verified kernel reports (``pebble_peak``, per-node
multiplicity); the Rust tests of the same names assert the kernel reproduces them. Here
the circuit must measure exactly those: peak ancilla = ``pebble_peak`` and Toffoli = sum
of multiplicity x one node's measured Toffoli.
"""

import json
import os
import random

import pytest

from sim.dirty import emit, inv, takahashi_add
from sim.rsim import Circ, DirtyFree, bits, inverse, value

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIXTURE = os.path.join(ROOT, "crates", "forshor-cli", "src", "pebble_fixtures.json")


class ScheduleError(AssertionError):
    """A schedule step that no legal pebbling can contain."""


def derive_parents(shape):
    """Parent array of the band tree, in postorder: children first, root last."""
    parent = []

    def walk(node):
        kids = [walk(sub) for sub in node]
        parent.append(None)
        me = len(parent) - 1
        for k in kids:
            parent[k] = me
        return me

    root = walk(shape)
    parent[root] = root
    return parent


def _fixture():
    with open(FIXTURE, encoding="utf-8") as fh:
        return json.load(fh)


F = _fixture()
W = F["width"]
PARENTS = derive_parents(F["shape"])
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
        if v in self.out:
            raise ScheduleError(f"node {v} computed while live")
        for c in CHILDREN[v]:
            if c not in self.out:
                raise ScheduleError(f"node {v} computed while its child {c} is not pebbled")
        self.out[v] = self.C.alloc(W)
        emit(self.C, self.adds(v))

    def uncompute(self, v, force=False):
        if v not in self.out:
            if not force:
                raise ScheduleError(f"node {v} uncomputed while not live")
            self.out[v] = self.C.alloc(W)
        for c in CHILDREN[v]:
            if c not in self.out and not force:
                raise ScheduleError(f"node {v} uncomputed while its child {c} is not pebbled")
        emit(self.C, inv(self.adds(v)))
        self.C.free(self.out.pop(v))

    def replay(self, schedule):
        for op, v in schedule:
            (self.compute if op == "compute" else self.uncompute)(v)
        return self

    def check(self, trials=48, seed=7):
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
    """One execution of node v's own work, with its sources already present."""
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


def test_shape_is_derived_not_declared():
    assert PARENTS == F["parents"], "the fixture's parent array is the derived one"
    assert PARENTS[K - 1] == K - 1, "the root comes last"
    for c in range(K - 1):
        assert c < PARENTS[c], "children come before their parent"


def test_node_costs_are_the_built_adders():
    assert [_node_toffoli(v) for v in range(K)] == F["node_toffoli"]
    assert F["node_toffoli"][0] == 2 * W - 2


def test_pebble_bennett_schedule_equals_unscheduled_price():
    # The compute-then-uncompute circuit, built directly from the adders: compute every
    # node, then the inverse of every non-root compute block. (The null control is
    # against this circuit, not against any design-tree connector's own price.)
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
    with pytest.raises(ScheduleError):
        Tree().replay(bad)


def test_pebble_uncompute_without_children_refused():
    # The counterexample a declared shape used to allow: release node 3's children,
    # then uncompute node 3.
    assert CHILDREN[3] == [0, 1, 2]
    steps = [["compute", v] for v in range(4)]
    steps += [["uncompute", v] for v in (2, 1, 0)]
    steps += [["uncompute", 3]]
    with pytest.raises(ScheduleError):
        Tree().replay(steps)
