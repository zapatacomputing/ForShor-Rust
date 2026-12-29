"""The Hamming-weight phasing (``hwp``) leaf site, built gate by gate.

A site at operand widths ``(lx, lz)`` owes ``exp(i sum_s theta_s sum_{i+j=s} x_i z_j)``:
one angle per antidiagonal ``s`` of the ``lx x lz`` product grid.  The cells of each
antidiagonal are cut into chunks of at most ``r_cap`` cells (default ``min(lx, lz)``).
Each chunk:

* computes its ``m`` cells ``x_i AND z_j`` into fresh qubits (``m`` ANDs);
* computes their Hamming weight with the full-adder tree (Gidney 2018; Kivlichan et
  al. 2020; :func:`sim.fourier.hamming_weight`): ``m - popcount(m)`` ANDs and
  ``bit_length(m)`` weight bits;
* rotates each weight bit ``k`` by ``2^k theta_s`` (one rotation per weight bit);
* uncomputes the tree and the cells.

The uncompute is where the two sites differ.  A *measured* site undoes every AND by
measurement (AND-dagger, 0 T).  A *coherent* site (``measured_uncompute: false``)
cannot measure, so every AND is undone by a coherent Toffoli: the site holds one
Toffoli per AND on top of the ANDs, ``2 * ANDs`` Toffoli-cost gates in all.

Phases are integers: weight bit ``k`` of a chunk on antidiagonal ``s`` carries
``2^k * W^s`` with ``W`` larger than any diagonal sum, so the phase read back on a
basis input is ``sum_s W^s * (cells set on diagonal s)``.  Everything is measured
from the op list; nothing here reads ForShor-Rust.
"""

from __future__ import annotations

from .fourier import hamming_weight
from .rsim import ANDI, CCX, Circ, bits, counts, inverse


def site_chunks(lx: int, lz: int, r_cap: int | None = None):
    """``(s, cells)`` per chunk, antidiagonal by antidiagonal, cells ``(i, j)`` with ``i + j = s``."""
    cap = max(r_cap if r_cap is not None else min(lx, lz), 1)
    out = []
    for s in range(lx + lz - 1):
        cells = [(i, s - i) for i in range(lx) if 0 <= s - i < lz]
        for a in range(0, len(cells), cap):
            out.append((s, cells[a:a + cap]))
    return out


def build_hwp_site(lx: int, lz: int, r_cap: int | None = None, coherent: bool = True):
    """The site circuit.  Returns ``(C, x, z, W)``."""
    C = Circ()
    x = C.alloc(lx)
    z = C.alloc(lz)
    C.inputs_done()
    W = min(lx, lz) + 1
    for s, cells in site_chunks(lx, lz, r_cap):
        start = C.mark()
        q = C.alloc(len(cells))
        for (i, j), t in zip(cells, q):
            C.and_(x[i], z[j], t)
        weight = hamming_weight(C, q)
        compute = C.block(start)
        for k, w in enumerate(weight):
            C.ph(w, (1 << k) * W ** s)
        undo = inverse(compute)
        if coherent:
            undo = [(CCX,) + o[1:] if o[0] == ANDI else o for o in undo]
        C.extend(undo)
    return C, x, z, W


def check_hwp_site(lx: int, lz: int, r_cap: int | None = None, coherent: bool = True):
    """Run the site on every operand value; return its measured counts.

    Asserts the phase on every input and that every ancilla is returned clean (the
    simulator raises on a dirty free).
    """
    C, x, z, W = build_hwp_site(lx, lz, r_cap, coherent)
    for vx in range(1 << lx):
        for vz in range(1 << lz):
            init = dict(zip(x, bits(vx, lx)))
            init.update(zip(z, bits(vz, lz)))
            st, phase = C.run(init)
            want = sum(W ** (i + j) for i in range(lx) for j in range(lz)
                       if (vx >> i) & 1 and (vz >> j) & 1)
            assert phase == want, (lx, lz, vx, vz, phase, want)
            assert set(st) == set(x) | set(z), "ancilla left live"
    return counts(C.ops, C.base)
