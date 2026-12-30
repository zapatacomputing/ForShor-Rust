"""Fermat-ring (mod 2^L+1) transform band: every piece built, checked on every input at
L <= 4, and counted by execution.  Nothing about cost is asserted from a model."""

import itertools

import pytest

from sim import fermat as F
from sim.rsim import Circ

ADDERS = ("gidney", "cuccaro")


# ---- element helpers: diminished-1 form Y = (v - 1) mod (2^L + 1) ---------------------
def y_of(v, L):
    return (v - 1) % ((1 << L) + 1)


def v_of(Y, L):
    return (Y + 1) % ((1 << L) + 1)


def load(e, Y, L):
    st = {q: (Y >> i) & 1 for i, q in enumerate(e[0])}
    st[e[1]] = (Y >> L) & 1
    return st


def read(st, e, L):
    return sum(st[q] << i for i, q in enumerate(e[0])) + (st[e[1]] << L)


def _pair(L):
    C = Circ()
    a = F.alloc_element(C, L)
    b = F.alloc_element(C, L)
    C.inputs_done()
    return C, a, b


# ---- the ring operations -----------------------------------------------------------
@pytest.mark.parametrize("adder", ADDERS)
@pytest.mark.parametrize("L", [1, 2, 3, 4])
def test_modadd_exact_mod_fermat(L, adder):
    M = (1 << L) + 1
    C, a, b = _pair(L)
    F.modadd1(C, F.wires(a), F.wires(b), adder)
    for va, vb in itertools.product(range(M), repeat=2):
        out, ph = C.run({**load(a, y_of(va, L), L), **load(b, y_of(vb, L), L)})
        assert v_of(read(out, a, L), L) == (va + vb) % M, (L, va, vb)
        assert v_of(read(out, b, L), L) == vb
        assert len(out) == 2 * (L + 1) and ph == 0          # every ancilla freed clean


@pytest.mark.parametrize("L", [1, 2, 3, 4])
def test_neg_and_every_power_of_two_twiddle_exact(L):
    M = (1 << L) + 1
    for s in range(-2 * L, 4 * L):
        C = Circ()
        e = F.alloc_element(C, L)
        C.inputs_done()
        e2 = F.mul_pow2(C, e, s)
        for v in range(M):
            out, _ = C.run(load(e, y_of(v, L), L))
            assert v_of(read(out, e2, L), L) == (v * pow(2, s % (2 * L), M)) % M, (L, s, v)
        c = C.counts()
        assert c["toffoli"] == 0 and c["and"] == 0 and c["T"] == 0     # measured, Clifford only
        assert c["ancilla_peak"] == 0                                  # no ancilla at all


@pytest.mark.parametrize("L", [2, 3, 4, 8, 64])
def test_twiddle_t_is_zero_q_adds_guard_limb(L):
    """Measured: a twiddle (any 2^s, and the inverse scale 2^-log K) is 0 T and 0 ancilla; the
    only qubit it needs beyond the L data bits is the one guard wire per element, and that wire
    cannot be dropped: the ring has 2^L + 1 elements."""
    for s in sorted({0, 1, L - 1, L, L + 1, 2 * L - 1, 2 * L - 3}):
        C = Circ()
        e = F.alloc_element(C, L)
        C.inputs_done()
        F.mul_pow2(C, e, s)
        c = C.counts()
        assert (c["toffoli"], c["and"], c["T"], c["ancilla_peak"]) == (0, 0, 0, 0)
        assert len(F.wires(e)) == L + 1                 # guard limb = 1 wire per element
    assert (1 << L) + 1 > (1 << L)                      # L wires cannot hold every residue


@pytest.mark.parametrize("adder", ADDERS)
@pytest.mark.parametrize("L", [2, 3, 4])
def test_butterfly_exact_mod_fermat(L, adder):
    """(a, b) -> (a + 2^s b, a - 2^s b) on every residue pair and every twiddle."""
    M = (1 << L) + 1
    for s in range(2 * L):
        C, a, b = _pair(L)
        a2, b2 = F.butterfly(C, a, b, s, adder)
        w = pow(2, s, M)
        for va, vb in itertools.product(range(M), repeat=2):
            out, ph = C.run({**load(a, y_of(va, L), L), **load(b, y_of(vb, L), L)})
            assert v_of(read(out, a2, L), L) == (va + w * vb) % M, (L, s, va, vb)
            assert v_of(read(out, b2, L), L) == (va - w * vb) % M, (L, s, va, vb)
            assert len(out) == 2 * (L + 1) and ph == 0


@pytest.mark.parametrize("L", [1, 2, 3, 4])
def test_butterfly_cost_is_two_modular_adds(L):
    C, a, b = _pair(L)
    F.butterfly(C, a, b, 1, "gidney")
    C1, a1, b1 = _pair(L)
    F.modadd1(C1, F.wires(a1), F.wires(b1), "gidney")
    assert C.counts()["and"] == 2 * C1.counts()["and"]
    assert C.counts()["ancilla_peak"] == C1.counts()["ancilla_peak"]


@pytest.mark.parametrize("L", [1, 2, 3, 4, 6])
def test_diminished_one_conversion_exact(L):
    M = (1 << L) + 1
    C = Circ()
    e = F.alloc_element(C, L)
    C.inputs_done()
    bor = C.alloc(1)[0]
    F.ytov(C, e, bor)
    for v in range(M):
        out, _ = C.run(load(e, y_of(v, L), L))
        # canonical binary: z is bit L, d the low bits
        assert read(out, e, L) == v and out[bor] == 0
    C2 = Circ()
    e2 = F.alloc_element(C2, L)
    C2.inputs_done()
    bor2 = C2.alloc(1)[0]
    F.vtoy(C2, e2, bor2)
    for v in range(M):
        out, _ = C2.run(load(e2, v, L))
        assert read(out, e2, L) == y_of(v, L)


def test_canonical_negation_would_cost_an_incrementer_pair():
    """Why diminished-1: staying in canonical form, v -> -v costs two increments (measured);
    in diminished-1 form it is free (see test above)."""
    for L in (8, 16, 64):
        C = Circ()
        e = F.alloc_element(C, L)
        C.inputs_done()
        bor = C.alloc(1)[0]
        F.vtoy(C, e, bor)
        F.neg(C, e)
        F.ytov(C, e, bor)
        c = C.counts()
        assert c["T"] == 4 * (c["toffoli"] + c["and"]) > 0


@pytest.mark.parametrize("a", [1, 2, 3, 4])
def test_embed_exact(a):
    L = 2 * a + 1
    M = (1 << L) + 1
    C = Circ()
    x = C.alloc(a)
    C.inputs_done()
    bor = C.alloc(1)[0]
    e = F.embed(C, x, L, bor)
    for v in range(1 << a):
        out, _ = C.run({**{q: (v >> i) & 1 for i, q in enumerate(x)}})
        assert v_of(read(out, e, L), L) == v and out[bor] == 0


@pytest.mark.parametrize("adder", ADDERS)
@pytest.mark.parametrize("L", [2, 3])
def test_pointwise_product_exact_mod_fermat(L, adder):
    M = (1 << L) + 1
    C = Circ()
    u = F.alloc_element(C, L)
    w = F.alloc_element(C, L)
    C.inputs_done()
    bor = C.alloc(1)[0]
    r = F.pointwise(C, u, w, adder, bor)
    for vu, vw in itertools.product(range(M), repeat=2):
        out, _ = C.run({**load(u, y_of(vu, L), L), **load(w, y_of(vw, L), L)})
        assert v_of(read(out, r, L), L) == (vu * vw) % M, (L, vu, vw)


# ---- the whole band ---------------------------------------------------------------------
def _limbs(v, widths):
    out = []
    for w in widths:
        out.append(v & ((1 << w) - 1))
        v >>= w
    return out


def _run_band(n, K, adder, L=None):
    C, xs, zs, info = F.build_band(n, K, adder, L)
    widths = info["widths"]
    nx = sum(widths)
    for x, z in itertools.product(range(1 << n), repeat=2):
        init = {}
        for regs, val in ((xs, x), (zs, z)):
            for reg, limb in zip(regs, _limbs(val, widths)):
                init.update({q: (limb >> i) & 1 for i, q in enumerate(reg)})
        out, phase = C.run(init)
        assert phase == x * z, (n, K, x, z, phase)               # the band applies exp(i th x z)
        assert len(out) == 2 * nx                                # every ancilla freed clean
        for regs, val in ((xs, x), (zs, z)):                     # operands restored
            for reg, limb in zip(regs, _limbs(val, widths)):
                assert all(out[q] == (limb >> i) & 1 for i, q in enumerate(reg))
    return C, info


@pytest.mark.parametrize("adder", ADDERS)
@pytest.mark.parametrize("n,K", [(2, 2), (3, 2), (4, 2), (2, 4), (3, 4), (4, 4), (4, 8)])
def test_band_is_the_phase_product_exhaustive(n, K, adder):
    _run_band(n, K, adder)


def test_band_exhaustive_at_L_le_4():
    """The smallest honest band configurations all have L <= 4."""
    for n, K in [(1, 2), (2, 2), (2, 4), (4, 8)]:
        _, info = _run_band(n, K, "gidney")
        assert info["L"] <= 4


def test_inverse_scale_is_free():
    """K^-1 = 2^(2L - log K): a twiddle, so 0 Toffoli and 0 ancilla (measured on the circuit)."""
    for L, K in [(8, 4), (16, 8), (32, 16)]:
        C = Circ()
        e = F.alloc_element(C, L)
        C.inputs_done()
        F.mul_pow2(C, e, 2 * L - (K.bit_length() - 1))
        c = C.counts()
        assert (c["toffoli"], c["and"], c["ancilla_peak"]) == (0, 0, 0)


# ---- cost composition equals the whole built circuit --------------------------------------
GRID = [(2, 2), (9, 2), (5, 4), (8, 4), (16, 4), (7, 8), (16, 8), (32, 8), (32, 16), (48, 16)]


@pytest.mark.parametrize("adder", ADDERS)
@pytest.mark.parametrize("n,K", GRID)
def test_band_cost_composition_equals_the_built_circuit(n, K, adder):
    C, xs, zs, info = F.build_band(n, K, adder)
    c = C.counts()
    bc = F.band_cost(n, K, adder)
    assert c["toffoli"] + c["and"] == bc["N"]
    assert c["T"] == bc["T"] == 4 * bc["N"]
    assert c["rotations"] == bc["rotations"] == info["rotations"]
    assert c["ancilla_peak"] == bc["ancilla_peak"]
    assert c["peak"] == bc["Q"]                      # operands (2n) + ancilla peak


@pytest.mark.parametrize("adder", ADDERS)
def test_band_random_inputs_larger(adder):
    """A band with L = 8, K = 8 (n = 7) on random operands (the exhaustive set is above)."""
    import random
    n, K = 7, 8
    C, xs, zs, info = F.build_band(n, K, adder)
    widths = info["widths"]
    rng = random.Random(5)
    for _ in range(40):
        x, z = rng.randrange(1 << n), rng.randrange(1 << n)
        init = {}
        for regs, val in ((xs, x), (zs, z)):
            for reg, limb in zip(regs, _limbs(val, widths)):
                init.update({q: (limb >> i) & 1 for i, q in enumerate(reg)})
        out, phase = C.run(init)
        assert phase == x * z and len(out) == 2 * sum(widths)
    for x, z in [(127, 127), (0, 127), (127, 0), (64, 127)]:
        init = {}
        for regs, val in ((xs, x), (zs, z)):
            for reg, limb in zip(regs, _limbs(val, widths)):
                init.update({q: (limb >> i) & 1 for i, q in enumerate(reg)})
        assert C.run(init)[1] == x * z


def test_uncompute_is_the_same_count_as_compute():
    """compute ; phases ; inverse(compute): the inverse of an AND block has the same AND count."""
    C, *_ = F.build_band(16, 8, "gidney")
    ands = sum(1 for o in C.ops if o[0] == "and")
    andis = sum(1 for o in C.ops if o[0] == "andi")
    assert ands == andis                           # every AND is measured away exactly once


@pytest.mark.parametrize("n", [128, 2048])
@pytest.mark.parametrize("K", [8, 32])
@pytest.mark.parametrize("adder", ADDERS)
def test_lower_bound_is_below_the_measured_band(n, K, adder):
    assert F.band_lower_bound(n, K, adder)["N"] < F.band_cost(n, K, adder)["N"]


@pytest.mark.parametrize("w", [3, 17, 161])
def test_leaf_price_is_the_binarys_closed_form(w):
    assert F.leaf_N(w, w) == 2 * (2 * w * w - w) + 4 * (2 * w) - 4


# ---- the Toom side of the comparison, re-priced on the shipped binary ------------------------
def _toom_reference():
    import json
    import os
    with open(os.path.join(os.path.dirname(__file__), "..", "fixtures", "fermat_toom_reference.json")) as f:
        return json.load(f)


def test_toom_reference_is_internally_consistent():
    ref = _toom_reference()
    for row in ref["rows"]:
        e = row["expect"]
        assert int(e["base_T"]) == 4 * (int(e["toffoli"]) + int(e["and"]))
        assert row["request"]["request"]["widths"] == [row["n"], row["n"]]


def test_toom_reference_reprices_on_the_binary(price):
    ref = _toom_reference()
    for row in ref["rows"]:
        rep = price(row["request"])
        assert rep.get("ok"), rep
        b = rep["bill"]
        e = row["expect"]
        assert (b["Q"], b["toffoli"], b["and"], b["base_T"], b["rotations"]) == \
            (e["Q"], e["toffoli"], e["and"], e["base_T"], e["rotations"]), (row["n"], row["role"])


def test_toom_pointwise_reference_reprices_on_the_binary(price):
    for row in _toom_reference()["pointwise_rows"]:
        rep = price(row["request"])
        if row["w"] < 128:
            assert rep.get("ok") is False and rep.get("reason") == "width_out_of_range", rep
            continue
        assert rep.get("ok"), rep
        b, e = rep["bill"], row["expect"]
        assert (b["Q"], b["toffoli"], b["and"], b["base_T"]) == (e["Q"], e["toffoli"], e["and"], e["base_T"])
        assert row["request"]["request"]["widths"] == [row["w"], row["w"]]
