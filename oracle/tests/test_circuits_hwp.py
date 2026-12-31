"""The hwp leaf site, built gate by gate (``sim.hwp``), against the binary's charge.

Exhaustive at small widths: every operand value is run, the phase checked and every
ancilla returned clean.  A coherent site undoes each AND by a coherent Toffoli, so it
holds ``2 * ANDs`` Toffoli-cost gates (8 T per AND at the board's 4 T per Toffoli);
a measured site undoes each AND by measurement (0 T), ``ANDs`` gates (4 T per AND).
"""

import json
import subprocess

import pytest

from sim.binary import component, require_component
from sim.hwp import check_hwp_site, site_chunks

SITES = [(1, 1, None), (2, 2, None), (2, 3, None), (3, 3, None), (3, 4, 2), (4, 4, None),
         (4, 4, 3), (2, 5, None)]


def site_ands(lx, lz, r_cap):
    """ANDs the site computes: its cells plus the tree's ``m - popcount(m)`` per chunk."""
    return sum(len(c) + len(c) - bin(len(c)).count("1") for _, c in site_chunks(lx, lz, r_cap))


@pytest.mark.parametrize("lx,lz,r_cap", SITES)
def test_coherent_site_holds_two_toffolis_per_and(lx, lz, r_cap):
    m = check_hwp_site(lx, lz, r_cap, coherent=True)
    ands = site_ands(lx, lz, r_cap)
    assert m["and"] == ands and m["toffoli"] == ands, (lx, lz, m)
    assert m["T"] == 8 * ands


@pytest.mark.parametrize("lx,lz,r_cap", SITES)
def test_measured_site_uncomputes_for_free(lx, lz, r_cap):
    m = check_hwp_site(lx, lz, r_cap, coherent=False)
    ands = site_ands(lx, lz, r_cap)
    assert m["and"] == ands and m["toffoli"] == 0, (lx, lz, m)
    assert m["T"] == 4 * ands


def _site(price, lx, lz, r_cap, measured):
    kw = dict(component="leaf", form="hwp", wx=lx, wz=lz, controlled=False,
              measured_uncompute=measured)
    if r_cap is not None:
        kw["r_cap"] = r_cap
    return require_component(price(component(**kw)))


@pytest.mark.parametrize("lx,lz,r_cap", SITES)
def test_hwp_coherent_site_pays_uncompute(price, lx, lz, r_cap):
    """The binary bills a coherent site the built circuit: compute plus coherent uncompute."""
    got = _site(price, lx, lz, r_cap, measured=False)
    sim = check_hwp_site(lx, lz, r_cap, coherent=True)
    assert got["T"] == sim["T"] == 8 * site_ands(lx, lz, r_cap), (got, sim)
    assert got["rotations"] == sim["rotations"], (got, sim)
    assert got["ancilla_peak"] == sim["ancilla_peak"], (got, sim)


@pytest.mark.parametrize("lx,lz,r_cap", SITES)
def test_hwp_measured_site_stays_compute_only(price, fsbin, lx, lz, r_cap):
    """A measured site stays at 4 T per AND and is ranked by its recorded Lean validator."""
    got = _site(price, lx, lz, r_cap, measured=True)
    sim = check_hwp_site(lx, lz, r_cap, coherent=False)
    assert got["T"] == sim["T"] == 4 * site_ands(lx, lz, r_cap), (got, sim)
    assert got["rotations"] == sim["rotations"], (got, sim)
    rows = json.loads(subprocess.run([str(fsbin), "rules", "--json"], capture_output=True,
                                     check=True, timeout=60).stdout)["rules"]
    row = {r["id"]: r for r in rows}["leaf.hwp.measured_uncompute"]
    assert row["class"] == "rule" and row["rankable"] is True, row
    assert "binary" not in row["applies_to"], row
    assert row["lean"] == "node_sound_leafForm_hwp", row
    assert "4 T per AND" in row["message"], row
