"""The lookup options against the circuits they build.

Each option's price must be the count of one real circuit.  `sim/lookup.py` builds those
circuits, checks their function on every address at small widths, and counts them by
execution; the counts below are what the providers price.

The binary's own lookup route arrives with the windowed provider (it is not reachable
from the CLI yet), so `PRICED` holds what the Rust providers return today, asserted
there by their unit tests at the same widths.  `test_binary_lookup_route` exercises the
binary as soon as that route exists and skips until then.
"""

import random

import pytest

from sim import binary
from sim.lookup import (
    anf_coefficients,
    anf_dag,
    measured_unlookup,
    merged_lookup,
    monomial_plan,
    select_swap,
    spanned_by,
    unary_qrom,
)
from sim.rsim import DirtyFree, bits, value

ADDR_BITS = [4, 8, 12]


def table_for(a, out_w, seed=0):
    rng = random.Random(1000 + seed * 31 + a)
    return [rng.randrange(1 << out_w) for _ in range(1 << a)]


def load(reg, v):
    return dict(zip(reg, bits(v, len(reg))))


# --------------------------------------------------------------- unary iteration


@pytest.mark.parametrize("a", [1, 2, 3, 4, 6])
def test_unary_qrom_loads_every_address_and_costs_two_to_the_a_minus_two(a):
    out_w = 5
    table = table_for(a, out_w)
    C, addr, out = unary_qrom(a, table, out_w)
    for x in range(1 << a):
        st, _ = C.run({**load(addr, x), **load(out, 0)})
        assert value(st, out) == table[x], f"a={a}, x={x}"
    c = C.counts()
    assert c["and"] + c["toffoli"] == (1 << a) - 2, c
    # the walk is depth first: only the current path's lines are live
    assert c["ancilla_peak"] <= a


# ----------------------------------------------------------------- merged lookup


@pytest.mark.parametrize("a", [4, 8, 12])
def test_merged_lookup_coherent_costs_the_load_and_its_inverse(a):
    """The option prices `2 * (2^c - 2)`: the unary load and its coherent inverse."""
    out_w = 8
    table = table_for(a, out_w)
    slices = [(a - 2, 0, a - 2), (7, 5, 7)]
    C, regs, addr, out = merged_lookup(slices, table, out_w, coherent=True)
    for x in random.Random(7).sample(range(1 << a), min(16, 1 << a)):
        init = {}
        for reg in regs:
            init.update(load(reg, 0))
        for i, q in enumerate(addr):
            init[q] = (x >> i) & 1
        init.update(load(out, 0))
        st, _ = C.run(init)
        assert value(st, out) == table[x], f"a={a}, x={x}"
    c = C.counts()
    assert c["toffoli"] + c["and"] == 2 * ((1 << a) - 2), c
    assert c["T"] == 4 * 2 * ((1 << a) - 2)
    assert c["and"] == 0, "a coherent inverse is not a measured uncompute"


@pytest.mark.parametrize("a", [4, 8, 12])
def test_merged_lookup_measured_costs_the_load_once(a):
    out_w = 8
    table = table_for(a, out_w)
    slices = [(a, 0, a)]
    C, _, _, _ = merged_lookup(slices, table, out_w, coherent=False)
    c = C.counts()
    assert c["and"] + c["toffoli"] == (1 << a) - 2, c


@pytest.mark.parametrize("a", [4, 8, 12])
def test_measured_unlookup_costs_two_half_address_loads(a):
    rng = random.Random(a)
    lo_w, hi_w = a // 2, (a + 1) // 2
    want_lo = [rng.randrange(2) for _ in range(1 << lo_w)]
    want_hi = [rng.randrange(2) for _ in range(1 << hi_w)]
    C, low, high, fix = measured_unlookup(a, want_lo, want_hi)
    for _ in range(8):
        xl, xh = rng.randrange(1 << lo_w), rng.randrange(1 << hi_w)
        st, _ = C.run({**load(low, xl), **load(high, xh), **load(fix, 0)})
        assert st[fix[0]] == (want_lo[xl] ^ want_hi[xh])
    c = C.counts()
    assert c["and"] + c["toffoli"] == (1 << lo_w) + (1 << hi_w) - 4, c


# -------------------------------------------------------------------- select-swap


@pytest.mark.parametrize("a,k,data_w", [(4, 1, 3), (4, 2, 2), (6, 2, 3)])
def test_select_swap_loads_every_address_and_costs_the_published_form(a, k, data_w):
    table = table_for(a, data_w)
    C, addr, out, bank = select_swap(a, k, data_w, table)
    for x in range(1 << a):
        init = {**load(addr, x), **load(out, 0)}
        for reg in bank:
            init.update(load(reg, 0))
        st, _ = C.run(init)
        assert value(st, out) == table[x], f"a={a}, k={k}, x={x}"
    c = C.counts()
    expected = (1 << (a - k)) - 2 + 2 * data_w * ((1 << k) - 1)
    assert c["and"] + c["toffoli"] == expected, c


# ------------------------------------------------------------------- ANF lookups


def _anf_case(family, a, degree, out_w, **shape):
    """A table this family can represent exactly, and the circuit that evaluates it."""
    rng = random.Random(hash((family, a, degree)) & 0xFFFF)
    masks = sorted(spanned_by(family, a, degree, **shape))
    coef = {m: rng.randrange(1 << out_w) for m in masks if rng.randrange(2)}
    table = []
    for x in range(1 << a):
        v = 0
        for m, cv in coef.items():
            if (x & m) == m:
                v ^= cv
        table.append(v)
    assert anf_coefficients(table, a).keys() <= set(masks)
    C, addr, out, _ = anf_dag(family, a, degree, out_w, coef, **shape)
    return C, addr, out, table


@pytest.mark.parametrize("a,degree", [(4, 2), (8, 3), (12, 2), (12, 3)])
def test_rolling_anf_evaluates_its_table_and_costs_two_ands_per_monomial(a, degree):
    out_w = 8
    C, addr, out, table = _anf_case("rolling_anf", a, degree, out_w)
    for x in random.Random(3).sample(range(1 << a), min(24, 1 << a)):
        st, _ = C.run({**load(addr, x), **load(out, 0)})
        assert value(st, out) == table[x], f"a={a}, d={degree}, x={x}"
    m_and = len(monomial_plan("rolling_anf", a, degree))
    c = C.counts()
    assert c["toffoli"] + c["and"] == 2 * m_and, c
    assert c["ancilla_peak"] == m_and, "every monomial wire is live at the XOR stage"


@pytest.mark.parametrize("a,n1,cross", [(8, 4, 5), (8, 4, 0), (12, 6, 20)])
def test_bilinear_anf_costs_both_halves_and_its_cross_terms(a, n1, cross):
    out_w = 6
    shape = {"n1": n1, "cross_nnz": cross}
    C, addr, out, table = _anf_case("bilinear_anf", a, a, out_w, **shape)
    for x in random.Random(5).sample(range(1 << a), min(24, 1 << a)):
        st, _ = C.run({**load(addr, x), **load(out, 0)})
        assert value(st, out) == table[x], f"a={a}, x={x}"
    n2 = a - n1
    m_and = ((1 << n1) - n1 - 1) + ((1 << n2) - n2 - 1) + cross
    assert len(monomial_plan("bilinear_anf", a, a, **shape)) == m_and
    assert C.counts()["toffoli"] == 2 * m_and


def test_packed_zero_tail_costs_only_its_significant_bits():
    a, degree, skip, out_w = 8, 5, 3, 6
    shape = {"skip_prefix_bits": skip}
    C, addr, out, table = _anf_case("packed_zero_tail", a, degree, out_w, **shape)
    for x in range(1 << (a - skip)):
        st, _ = C.run({**load(addr, x), **load(out, 0)})
        assert value(st, out) == table[x], f"x={x}"
    m_and = (1 << (a - skip)) - (a - skip) - 1
    assert len(monomial_plan("packed_zero_tail", a, degree, **shape)) == m_and
    assert C.counts()["toffoli"] == 2 * m_and


def test_the_anf_scratch_comes_back_to_zero():
    """A Bennett uncompute returns every monomial wire to |0>; the walk would raise."""
    C, addr, out, _ = _anf_case("rolling_anf", 6, 3, 4)
    try:
        C.run({**load(addr, 0b101010), **load(out, 0)})
    except DirtyFree as exc:  # pragma: no cover - the point is that it does not happen
        pytest.fail(f"scratch not restored: {exc}")


# ------------------------------------------------- what the providers price today

#: What the Rust lookup providers price at these widths, from the same circuits.
#: Each row is asserted against the executed count below and, in Rust, by the provider
#: unit tests of `forshor-provider-merged-window` / `forshor-provider-lookup-anf`.
PRICED = {
    ("merged_window", 4): 2 * ((1 << 4) - 2),
    ("merged_window", 8): 2 * ((1 << 8) - 2),
    ("merged_window", 12): 2 * ((1 << 12) - 2),
    ("merged_window_measured", 8): ((1 << 8) - 2) + ((1 << 4) + (1 << 4) - 4),
    ("anf_rolling_d2", 4): 2 * 6,
    ("anf_rolling_d3", 8): 2 * (28 + 56),
    ("anf_rolling_d2", 12): 2 * 66,
}


@pytest.mark.parametrize("a", ADDR_BITS)
def test_lookup_oracle_parity_merged(a):
    table = table_for(a, 8)
    C, _, _, _ = merged_lookup([(a, 0, a)], table, 8, coherent=True)
    c = C.counts()
    assert c["toffoli"] + c["and"] == PRICED[("merged_window", a)]


def test_lookup_oracle_parity_merged_measured():
    a = 8
    table = table_for(a, 8)
    load_c = merged_lookup([(a, 0, a)], table, 8, coherent=False)[0].counts()
    rng = random.Random(0)
    erase_c = measured_unlookup(
        a,
        [rng.randrange(2) for _ in range(1 << (a // 2))],
        [rng.randrange(2) for _ in range(1 << ((a + 1) // 2))],
    )[0].counts()
    total = load_c["and"] + load_c["toffoli"] + erase_c["and"] + erase_c["toffoli"]
    assert total == PRICED[("merged_window_measured", a)]


@pytest.mark.parametrize("a,degree,key", [(4, 2, "anf_rolling_d2"), (8, 3, "anf_rolling_d3"), (12, 2, "anf_rolling_d2")])
def test_lookup_oracle_parity_anf(a, degree, key):
    C, _, _, _ = _anf_case("rolling_anf", a, degree, 8)
    assert C.counts()["toffoli"] == PRICED[(key, a)]


def test_binary_lookup_route(fsbin):
    """Price a merged lookup through the binary, once the CLI routes lookups.

    The windowed provider that reaches these options lands in a later task; until then
    the binary refuses the request and this skips.
    """
    reply = binary.price(
        {
            "board": "comp_plan",
            "action": "evaluate_qrom_lookup",
            "variant": "merged_window",
            "addr_bits": 8,
        }
    )
    if not binary.ok(reply):
        pytest.skip(f"the CLI does not route lookups yet: {reply.get('reason', reply)}")
    cost = reply["cert"]["ty"]["cost"]
    assert int(cost["and_pairs"]) == PRICED[("merged_window", 8)]
