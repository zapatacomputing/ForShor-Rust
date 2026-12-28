"""The lookup options against the circuits they build.

Each option's price must be the count of one real circuit.  `sim/lookup.py` builds those
circuits, checks their function on every address at small widths, and counts them by
execution.  The counts this file executes are written to a fixture inside each provider's
`src/`, and the provider's own `lookup_oracle_parity` test reads that fixture: no count is
typed twice, and a drift on either side fails here or there.

`test_binary_lookup_route` drives the real binary and skips while the CLI has no lookup
route (it arrives with the windowed provider in a later task).
"""

import json
import os
import random
from pathlib import Path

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

REPO = Path(__file__).resolve().parents[2]
FIXTURES = {
    "merged": REPO / "providers/forshor-provider-merged-window/src/oracle_counts.json",
    "anf": REPO / "providers/forshor-provider-lookup-anf/src/oracle_counts.json",
}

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


@pytest.mark.parametrize("a", ADDR_BITS)
def test_merged_coherent_redefinition_loads_then_erases(a):
    """The coherent arm: load the table, then erase it by running the load again.

    The table register must come back to |0> -- that is what makes this a redefinition
    the next step can write into -- and both loads are paid in full.
    """
    out_w = 8
    table = table_for(a, out_w)
    slices = [(a - 2, 0, a - 2), (7, 5, 7)]
    C, regs, addr, out = merged_lookup(slices, table, out_w, erase=True)
    for x in random.Random(7).sample(range(1 << a), min(16, 1 << a)):
        init = {}
        for reg in regs:
            init.update(load(reg, 0))
        for i, q in enumerate(addr):
            init[q] = (x >> i) & 1
        init.update(load(out, 0))
        st, _ = C.run(init)
        assert value(st, out) == 0, f"the erase left the table register dirty at x={x}"
    c = C.counts()
    total = c["and"] + c["toffoli"]
    assert total == 2 * ((1 << a) - 2), c
    assert c["T"] == 4 * total


@pytest.mark.parametrize("a", ADDR_BITS)
def test_merged_load_alone_costs_one_unary_iteration(a):
    out_w = 8
    table = table_for(a, out_w)
    C, regs, addr, out = merged_lookup([(a, 0, a)], table, out_w, erase=False)
    for x in random.Random(11).sample(range(1 << a), min(16, 1 << a)):
        st, _ = C.run({**load(addr, x), **load(out, 0)})
        assert value(st, out) == table[x]
    c = C.counts()
    assert c["and"] + c["toffoli"] == (1 << a) - 2, c
    # the load holds the iteration path and the table register
    assert c["ancilla_peak"] <= a - 1


@pytest.mark.parametrize("a", ADDR_BITS)
def test_measured_unlookup_realises_an_arbitrary_phase_function(a):
    """The measured erase must handle ANY f(x), not a separable one.

    f is drawn at random over the whole address, which is non-separable with probability
    essentially 1, and the circuit is checked on every basis state at the small width.
    """
    rng = random.Random(a)
    lo_bits, hi_bits = a // 2, (a + 1) // 2
    f = [[rng.randrange(2) for _ in range(1 << lo_bits)] for _ in range(1 << hi_bits)]
    C, low, high = measured_unlookup(a, f)
    sample = (
        [(xh, xl) for xh in range(1 << hi_bits) for xl in range(1 << lo_bits)]
        if a <= 8
        else [
            (rng.randrange(1 << hi_bits), rng.randrange(1 << lo_bits))
            for _ in range(32)
        ]
    )
    for xh, xl in sample:
        st, phase = C.run({**load(low, xl), **load(high, xh)})
        assert phase % 2 == f[xh][xl], f"a={a}, high={xh}, low={xl}"
    c = C.counts()
    total = c["and"] + c["toffoli"]
    assert total == (1 << lo_bits) + (1 << hi_bits) - 4, c
    # the one-hot register of the low half, plus the high half's iteration path
    assert c["ancilla_peak"] == (1 << lo_bits) + hi_bits - 1, c


@pytest.mark.parametrize("a", ADDR_BITS)
def test_measured_merged_redefinition_is_the_load_plus_that_erase(a):
    out_w = 8
    table = table_for(a, out_w)
    load_c = merged_lookup([(a, 0, a)], table, out_w, erase=False)[0].counts()
    rng = random.Random(a + 1)
    lo_bits, hi_bits = a // 2, (a + 1) // 2
    f = [[rng.randrange(2) for _ in range(1 << lo_bits)] for _ in range(1 << hi_bits)]
    erase_c = measured_unlookup(a, f)[0].counts()
    total = load_c["and"] + load_c["toffoli"] + erase_c["and"] + erase_c["toffoli"]
    assert total == ((1 << a) - 2) + ((1 << lo_bits) + (1 << hi_bits) - 4)
    # the step's workspace: the two never coexist, the table register is measured out
    # before the fixup allocates, so the executed peaks combine as a max -- the kernel's
    # exact form, max((c - 1) + w_out, 2^(c/2) + (c+1)/2 - 1)
    assert max(load_c["ancilla_peak"] + out_w, erase_c["ancilla_peak"]) == max(
        (a - 1) + out_w, (1 << lo_bits) + hi_bits - 1
    )


def test_coherent_erase_costs_one_more_load():
    a = 8
    table = table_for(a, 8)
    load_c = merged_lookup([(a, 0, a)], table, 8, erase=False)[0].counts()
    both = merged_lookup([(a, 0, a)], table, 8, erase=True)[0].counts()
    erase_only = (both["and"] + both["toffoli"]) - (load_c["and"] + load_c["toffoli"])
    assert erase_only == (1 << a) - 2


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


def _anf_case(family, a, out_w, **shape):
    """A table of this family's FULL basis, and the circuit that evaluates it.

    Only the full basis is priced: it spans every table over the significant bits, so the
    count never depends on which table (hence on which modulus) turns up.
    """
    degree = shape.pop("degree", a)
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


def _check_anf(C, addr, out, table, a, seed):
    for x in random.Random(seed).sample(range(1 << a), min(24, 1 << a)):
        st, _ = C.run({**load(addr, x), **load(out, 0)})
        assert value(st, out) == table[x], f"a={a}, x={x}"


@pytest.mark.parametrize("a", ADDR_BITS)
def test_rolling_anf_full_basis_costs_two_ands_per_monomial(a):
    out_w = 8
    C, addr, out, table = _anf_case("rolling_anf", a, out_w)
    _check_anf(C, addr, out, table, a, 3)
    m_and = len(monomial_plan("rolling_anf", a, a))
    assert m_and == (1 << a) - a - 1, "the full basis of a bits"
    c = C.counts()
    assert c["toffoli"] + c["and"] == 2 * m_and, c
    assert c["ancilla_peak"] == m_and, "every monomial wire is live at the XOR stage"


@pytest.mark.parametrize("a,n1", [(4, 2), (8, 4), (12, 6)])
def test_bilinear_anf_full_cross_is_the_same_basis_in_another_order(a, n1):
    out_w = 6
    n2 = a - n1
    cross = ((1 << n1) - 1) * ((1 << n2) - 1)
    shape = {"n1": n1, "cross_nnz": cross}
    C, addr, out, table = _anf_case("bilinear_anf", a, out_w, **shape)
    _check_anf(C, addr, out, table, a, 5)
    m_and = ((1 << n1) - n1 - 1) + ((1 << n2) - n2 - 1) + cross
    assert m_and == (1 << a) - a - 1, "the full cross set spans the whole basis"
    assert len(monomial_plan("bilinear_anf", a, a, **shape)) == m_and
    c = C.counts()
    assert c["toffoli"] + c["and"] == 2 * m_and, c


@pytest.mark.parametrize("a,skip", [(4, 1), (8, 3), (12, 6)])
def test_packed_zero_tail_costs_only_its_significant_bits(a, skip):
    out_w = 6
    sig = a - skip
    shape = {"skip_prefix_bits": skip, "degree": sig}
    C, addr, out, table = _anf_case("packed_zero_tail", a, out_w, **shape)
    for x in range(1 << sig):
        st, _ = C.run({**load(addr, x), **load(out, 0)})
        assert value(st, out) == table[x], f"x={x}"
    m_and = (1 << sig) - sig - 1
    assert len(monomial_plan("packed_zero_tail", a, sig, skip_prefix_bits=skip)) == m_and
    c = C.counts()
    assert c["toffoli"] + c["and"] == 2 * m_and, c


def test_the_anf_scratch_comes_back_to_zero():
    """A Bennett uncompute returns every monomial wire to |0>; the walk would raise."""
    C, addr, out, _ = _anf_case("rolling_anf", 6, 4)
    try:
        C.run({**load(addr, 0b101010), **load(out, 0)})
    except DirtyFree as exc:  # pragma: no cover - the point is that it does not happen
        pytest.fail(f"scratch not restored: {exc}")


# ------------------------------------------------- the fixtures the providers read


def executed_counts():
    """Build every priced circuit once more and count it, with nothing asserted here.

    This is the single source of the numbers the providers are held to: it executes the
    constructions and reads the counts off the op lists.
    """
    merged: dict[str, int] = {}
    anf: dict[str, int] = {}
    for a in ADDR_BITS:
        t = table_for(a, 8)
        load_c = merged_lookup([(a, 0, a)], t, 8, erase=False)[0].counts()
        both_c = merged_lookup([(a, 0, a)], t, 8, erase=True)[0].counts()
        lo_bits, hi_bits = a // 2, (a + 1) // 2
        rng = random.Random(a + 1)
        f = [[rng.randrange(2) for _ in range(1 << lo_bits)] for _ in range(1 << hi_bits)]
        erase_c = measured_unlookup(a, f)[0].counts()
        tof = lambda c: c["and"] + c["toffoli"]  # noqa: E731
        merged[f"coherent_{a}"] = tof(both_c)
        merged[f"coherent_workspace_{a}"] = load_c["ancilla_peak"] + 8
        merged[f"measured_{a}"] = tof(load_c) + tof(erase_c)
        merged[f"measured_workspace_{a}"] = max(
            load_c["ancilla_peak"] + 8, erase_c["ancilla_peak"]
        )
        merged[f"coherent_erase_{a}"] = tof(load_c)
        merged[f"coherent_erase_workspace_{a}"] = load_c["ancilla_peak"]
        # the coherent erase is the load again, run with the table register still holding
        # its value: the executed peak counts the address, that register and the path
        merged[f"coherent_erase_live_{a}"] = load_c["peak"]
        merged[f"measured_erase_{a}"] = tof(erase_c)
        merged[f"measured_erase_workspace_{a}"] = erase_c["ancilla_peak"]
        # the measured erase: address + table register until the measurement, then the
        # fixup circuit (address + one-hot + path) once the register is gone -- the
        # larger of the two executed peaks
        merged[f"measured_erase_live_{a}"] = max(a + 8, erase_c["peak"])

        rolling = _anf_case("rolling_anf", a, 8)[0].counts()
        anf[f"rolling_{a}"] = tof(rolling)
        anf[f"rolling_m_and_{a}"] = tof(rolling) // 2
    for a, n1 in [(4, 2), (8, 4), (12, 6)]:
        cross = ((1 << n1) - 1) * ((1 << (a - n1)) - 1)
        c = _anf_case("bilinear_anf", a, 6, n1=n1, cross_nnz=cross)[0].counts()
        anf[f"bilinear_{a}_{n1}"] = c["and"] + c["toffoli"]
    for a, skip in [(4, 1), (8, 3), (12, 6)]:
        c = _anf_case(
            "packed_zero_tail", a, 6, skip_prefix_bits=skip, degree=a - skip
        )[0].counts()
        anf[f"packed_{a}_{skip}"] = c["and"] + c["toffoli"]
    return {"merged": merged, "anf": anf}


def test_executed_counts_match_the_committed_provider_fixtures():
    """The counts the providers read are the counts these circuits just executed.

    Run with FORSHOR_WRITE_LOOKUP_FIXTURES=1 to rewrite the fixtures after a deliberate
    change to a circuit; the Rust `lookup_oracle_parity` tests read the same files.
    """
    produced = executed_counts()
    for which, counts in produced.items():
        path = FIXTURES[which]
        payload = {
            "_": "counts executed by oracle/tests/test_binary_lookup.py; do not hand-edit",
            "counts": dict(sorted(counts.items())),
        }
        if os.environ.get("FORSHOR_WRITE_LOOKUP_FIXTURES") == "1":
            path.write_text(json.dumps(payload, indent=2) + "\n")
        committed = json.loads(path.read_text())
        assert committed["counts"] == payload["counts"], (
            f"{path} disagrees with the circuits just executed"
        )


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
    committed = json.loads(FIXTURES["merged"].read_text())["counts"]
    assert int(cost["and_pairs"]) == committed["coherent_8"]
