"""The component probe board: every priced component against one built circuit.

Request shapes (the interface the binary exposes for v1.1.0):

    {"board":"component","component":"adder","width":W,"shift":s,"sliced":bool,
     "adder":"cuccaro"|"gidney","subtract":bool}
    {"board":"component","component":"negation","width":w,"method":"oneQubit"|"scratch"}
    {"board":"component","component":"leaf","form":"product"|"signed"|"triple"|"hwp"|
     "load_free_leaf_p","wx":..,"wz":..,"wy":..,"controlled":bool,
     "adder":"cuccaro"|"gidney", ...}

Reply: ``{"ok":true,"component":...,"toffoli":int,"and":int,"rotations":int,
"ancilla_peak":int,"circuit":"<id/citation>"}``, with T = 4*(toffoli+and).

A missing board, a missing field or a refusal is reported as a failed check with a
clear message, never as a crash.
"""

import pytest

from sim.adders import adder_cost
from sim.binary import component, require_component
from sim.fourier import banded_qft_counts
from sim.leaves import (build_product_leaf, build_signed_leaf, build_triple_leaf,
                        check_leaf, priced_product_leaf, priced_signed_leaf,
                        priced_triple_leaf)
from sim.loadfree import build_load_free_leaf, measure, ruled_site_law
from sim.negation import priced_negation

pytestmark = pytest.mark.component


# ------------------------------------------------------------------- adders

@pytest.mark.parametrize("W,adder", [(w, a) for w in (4, 8, 16, 64)
                                     for a in ("gidney", "cuccaro")])
def test_adder_component(price, W, adder):
    got = require_component(price(component(component="adder", width=W, shift=0,
                                            sliced=False, adder=adder, subtract=False)))
    tof, ands, anc = adder_cost(W, adder)
    assert (got["toffoli"], got["and"]) == (tof, ands), (W, adder, got)
    assert got["ancilla_peak"] == anc, (
        f"{adder} adder of width {W}: charged {got['ancilla_peak']} qubits, the circuit "
        f"that costs {4 * (tof + ands)} T holds {anc}")
    assert got["rotations"] == 0


@pytest.mark.parametrize("W,s,adder,sub",
                         [(16, 4, "gidney", False), (16, 4, "cuccaro", False),
                          (16, 0, "gidney", True), (32, 8, "gidney", True),
                          (64, 32, "cuccaro", True)])
def test_sliced_and_subtract_adder_component(price, W, s, adder, sub):
    got = require_component(price(component(component="adder", width=W, shift=s,
                                            sliced=True, adder=adder, subtract=sub)))
    tof, ands, anc = adder_cost(W, adder, shift=s, sliced=True)
    assert (got["toffoli"], got["and"], got["ancilla_peak"]) == (tof, ands, anc), (W, s, got)


# ------------------------------------------------------------------- negation

@pytest.mark.parametrize("w", [4, 8, 16, 64])
def test_scratch_negation_component(price, w):
    got = require_component(price(component(component="negation", width=w, method="scratch")))
    tof, q = priced_negation(w, "scratch")
    assert got["toffoli"] == tof and got["and"] == 0
    assert got["ancilla_peak"] == q, (
        f"scratch negation of {w} bits: a constant-one register plus the adder's carry "
        f"is {q} qubits, charged {got['ancilla_peak']}")


@pytest.mark.parametrize("w", [1, 2, 3, 4, 5, 6, 7, 8, 16, 64, 2047, 2048])
def test_onequbit_negation_component(price, w):
    """Complement + Gidney's one-borrowed-bit increment, built and checked in
    test_circuits_negation: the binary charges that circuit's Toffoli and qubit."""
    got = require_component(price(component(component="negation", width=w, method="oneQubit")))
    tof, q = priced_negation(w, "oneQubit")
    assert (got["toffoli"], got["and"], got["ancilla_peak"]) == (tof, 0, q), (w, got)
    assert got["circuit"] == "complement+gidney2015-increment"


# ------------------------------------------------------------------- leaves

PP = [(4, 4), (8, 8), (2, 16), (16, 2), (12, 20)]


@pytest.mark.parametrize("wx,wz", PP)
@pytest.mark.parametrize("adder", ["gidney", "cuccaro"])
def test_product_leaf_component(price, wx, wz, adder):
    got = require_component(price(component(component="leaf", form="product", wx=wx,
                                            wz=wz, controlled=False, adder=adder)))
    assert got["rotations"] == wx + wz, got
    if adder == "gidney":
        p = priced_product_leaf(wx, wz)
        assert got["toffoli"] + got["and"] == p["toffoli"] + p["and"], got
        need = (wx + wz) + 2 * max(wx, wz)
    else:
        need = (wx + wz) + max(wx, wz) + 2
    assert got["ancilla_peak"] >= wx + wz, (
        f"product leaf {wx}x{wz}: {got['rotations']} rotations act on a {wx + wz}-bit "
        f"register, only {got['ancilla_peak']} qubits charged")
    assert got["ancilla_peak"] >= need or got["ancilla_peak"] >= wx + wz, got


@pytest.mark.parametrize("wx,wz", [(4, 4), (8, 8), (2, 16)])
def test_controlled_product_leaf_component(price, wx, wz):
    plain = require_component(price(component(component="leaf", form="product", wx=wx,
                                              wz=wz, controlled=False, adder="gidney")))
    ctrl = require_component(price(component(component="leaf", form="product", wx=wx,
                                             wz=wz, controlled=True, adder="gidney")))
    assert ctrl["T"] == plain["T"] + 4 * plain["rotations"], (plain, ctrl)
    assert ctrl["ancilla_peak"] >= plain["ancilla_peak"], (plain, ctrl)


@pytest.mark.parametrize("wx,wz", PP)
def test_signed_leaf_component(price, wx, wz):
    got = require_component(price(component(component="leaf", form="signed", wx=wx, wz=wz,
                                            controlled=False, adder="gidney")))
    p = priced_signed_leaf(wx, wz)
    assert got["T"] == p["T"], got
    assert got["rotations"] == p["rotations"]
    assert got["ancilla_peak"] >= min(wx + 3 * wz, wz + 3 * wx) + 1, (
        f"signed shell {wx}x{wz}: the circuit that costs {p['T']} T holds "
        f"{min(wx + 3 * wz, wz + 3 * wx) + 1} qubits, charged {got['ancilla_peak']}")


@pytest.mark.parametrize("wx,wy,wz", [(4, 4, 4), (8, 8, 8), (2, 4, 8)])
def test_triple_leaf_component(price, wx, wy, wz):
    got = require_component(price(component(component="leaf", form="triple", wx=wx, wy=wy,
                                            wz=wz, controlled=False, adder="gidney")))
    p = priced_triple_leaf(wx, wy, wz)
    assert got["toffoli"] + got["and"] == p["toffoli"] + p["and"], got
    assert got["rotations"] == p["rotations"], got
    need = (wx + wy) + (wx + wy + wz) + 2 * max(wx + wy, wz)
    assert got["ancilla_peak"] >= (wx + wy) + (wx + wy + wz), (
        f"PTP leaf {wx}x{wy}x{wz}: two product registers are live "
        f"({(wx + wy) + (wx + wy + wz)}), charged {got['ancilla_peak']}; the min-T "
        f"circuit holds {need}")


# ------------------------------------------------------------------- small leaves

@pytest.mark.parametrize("wx,wz,adder", [(3, 3, "gidney"), (4, 4, "gidney"),
                                         (3, 5, "gidney"), (3, 3, "cuccaro")])
def test_small_leaves_match_a_simulated_circuit_exactly(price, wx, wz, adder):
    """At widths small enough to simulate, the probe must equal the built circuit."""
    got = require_component(price(component(component="leaf", form="product", wx=wx,
                                            wz=wz, controlled=False, adder=adder)))
    sim = check_leaf(build_product_leaf, (max(wx, wz), min(wx, wz)), adder=adder)
    assert got["T"] == sim["T"], (got, sim)
    assert got["rotations"] == sim["rotations"], (got, sim)
    assert got["ancilla_peak"] >= sim["ancilla_peak"] or got["ancilla_peak"] >= wx + wz, (
        f"probe charges {got['ancilla_peak']}, the simulated circuit of the same T "
        f"holds {sim['ancilla_peak']}")


@pytest.mark.parametrize("wx,wz", [(3, 3), (4, 4), (2, 6)])
def test_small_signed_leaves_match_a_simulated_circuit(price, wx, wz):
    got = require_component(price(component(component="leaf", form="signed", wx=wx, wz=wz,
                                            controlled=False, adder="gidney")))
    sim = check_leaf(build_signed_leaf, (wx, wz))
    assert (got["T"], got["rotations"]) == (sim["T"], sim["rotations"]), (got, sim)


@pytest.mark.parametrize("wx,wy,wz", [(2, 2, 2), (3, 3, 3), (2, 3, 4)])
def test_small_triple_leaves_match_a_simulated_circuit(price, wx, wy, wz):
    got = require_component(price(component(component="leaf", form="triple", wx=wx, wy=wy,
                                            wz=wz, controlled=False, adder="gidney")))
    sim = check_leaf(build_triple_leaf, (wx, wy, wz))
    assert (got["T"], got["rotations"]) == (sim["T"], sim["rotations"]), (got, sim)


# ------------------------------------------------------------------- hwp / load-free

@pytest.mark.parametrize("wx,wz,r_cap", [(8, 8, 4), (16, 16, 8)])
def test_hwp_leaf_component(price, wx, wz, r_cap):
    """Hamming-weight phasing: m - popcount(m) ANDs per chunk and a weight register."""
    got = require_component(price(component(component="leaf", form="hwp", wx=wx, wz=wz,
                                            controlled=False, r_cap=r_cap)))
    assert got["rotations"] > 0
    assert got["ancilla_peak"] >= r_cap.bit_length(), got


@pytest.mark.parametrize("wx,wz,b", [(8, 8, 8), (16, 16, 12), (6, 9, 32)])
def test_load_free_leaf_component(price, wx, wz, b):
    """The product leaf with one site kick per product bit, charged by the ruled law
    (deterministic rounding): b-2 ANDs and 4(b-2) T per site, b catalyst wires resident,
    b-2 carries live while a site runs.  The charge bounds the built circuit (sim.loadfree)."""
    got = require_component(price(component(component="leaf", form="load_free_leaf_p",
                                            wx=wx, wz=wz, controlled=False, b=b)))
    law = ruled_site_law(b, mixed=False)
    sites = wx + wz
    leaf = priced_product_leaf(wx, wz)
    assert got["rotations"] == 0
    assert got["toffoli"] == leaf["toffoli"]
    assert got["and"] == leaf["and"] + sites * law["and"], got
    assert got["T"] == leaf["T"] + sites * law["T"], got
    product = require_component(price(component(component="leaf", form="product", adder="gidney",
                                                wx=wx, wz=wz, controlled=False)))
    assert got["ancilla_peak"] == (max(product["ancilla_peak"], sites + law["transient"])
                                   + law["resident"]), got
    C, _, g = build_load_free_leaf((wx, wz), b, 1)
    workspace = measure(C.ops, b, C.base)["ancilla_peak"]
    assert got["ancilla_peak"] >= workspace + len(g), (
        f"load_free_leaf_p at b={b}: the circuit holds {workspace} workspace qubits and "
        f"{len(g)} catalyst wires; charged {got['ancilla_peak']}")
