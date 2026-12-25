"""Fourier kernels, checked on the state vector.

Everything here is built from the textbook QFT and from the papers named below; the
binary is only asked for prices.

* :func:`qft_matrix`         the exact w-qubit QFT, as a dense unitary.
* :func:`banded_qft`         the approximate (banded) QFT: controlled phases dropped
  beyond distance ``band``.  Coppersmith 1994 / Barenco et al. 1996.  Counts:
  ``pairs(w, band)`` controlled rotations, of which ``w-1`` are controlled-Z and
  ``w-2`` controlled-S (both Clifford), so ``pairs - (2w-3)`` need a T-costed rotation.
* :func:`ct_qft`             the Cooley-Tukey recursive QFT with the twiddle block
  truncated at ``p`` bits (the ``directCT`` / ``arithmeticCT`` drivers).
* :func:`phase_gradient_state`, :func:`kick_add` -- the phase-gradient trick
  (Gidney 2018; Sanders, Berry et al. 2020): adding ``v`` into a b-bit register that
  holds the gradient state applies ``exp(2 pi i v / 2^b)``.
* :func:`hamming_weight`     Hamming-weight phasing (Gidney 2018; Kivlichan et al. 2020).

Distances are reported as the worst-case 2-norm over basis states, which upper-bounds
the operator distance used by the omission-error bounds.
"""

from __future__ import annotations

import cmath
import math

import numpy as np

from .rsim import Circ


# ------------------------------------------------------------------ exact QFT

def qft_matrix(w):
    n = 1 << w
    j = np.arange(n)
    return np.exp(2j * np.pi * np.outer(j, j) / n) / math.sqrt(n)


# ------------------------------------------------------------------ banded QFT

def pairs(w, band):
    """Number of controlled-phase pairs kept at band (= depth-1)."""
    band = max(0, min(band, w - 1))
    return band * (2 * w - band - 1) // 2


def banded_qft_matrix(w, band):
    """Dense unitary of the banded QFT (little-endian input, output bit-reversed back)."""
    n = 1 << w
    U = np.eye(n, dtype=complex)

    def apply_1q(U, q, m):
        out = np.zeros_like(U)
        for s in range(n):
            b = (s >> q) & 1
            s0 = s & ~(1 << q)
            s1 = s | (1 << q)
            if b == 0:
                out[s] += m[0, 0] * U[s0] + m[0, 1] * U[s1]
            else:
                out[s] += m[1, 0] * U[s0] + m[1, 1] * U[s1]
        return out

    H = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2)
    for i in range(w - 1, -1, -1):          # most significant first
        U = apply_1q(U, i, H)
        for j in range(i - 1, -1, -1):
            d = i - j
            if d > band:
                continue
            ang = 2 * np.pi / (1 << (d + 1))
            diag = np.ones(n, dtype=complex)
            for s in range(n):
                if (s >> i) & 1 and (s >> j) & 1:
                    diag[s] = cmath.exp(1j * ang)
            U = diag[:, None] * U
    # swap network: bit k <-> bit w-1-k
    perm = np.zeros(n, dtype=int)
    for s in range(n):
        t = 0
        for k in range(w):
            if (s >> k) & 1:
                t |= 1 << (w - 1 - k)
        perm[s] = t
    return U[perm, :]


def banded_qft_error(w, band):
    """Worst-case 2-norm distance of the banded QFT from the exact one."""
    U = banded_qft_matrix(w, band)
    E = qft_matrix(w)
    d = U - E
    return float(max(np.linalg.norm(d[:, k]) for k in range(1 << w)))


def banded_qft_counts(w, band):
    """Honest counts of the banded QFT built with one reusable AND ancilla.

    Each kept pair at distance 1 is a controlled-Z and at distance 2 a controlled-S:
    both Clifford, no T, no rotation.  Every other pair is one AND (4 T) + one rotation
    on the AND target, uncomputed by measurement.
    """
    p = pairs(w, band)
    cliff = (w - 1 if band >= 1 else 0) + (w - 2 if band >= 2 else 0)
    rot = max(p - cliff, 0)
    return {"toffoli": 0, "and": rot, "rotations": rot, "T": 4 * rot,
            "ancilla_peak": 1 if rot else 0, "pairs": p, "clifford_pairs": cliff}


def priced_band(w, band):
    """ForShor-Rust ``qft_band_cost(width, k)``: base T and rotations."""
    p = pairs(w, band)
    t = w - 2 if band >= 2 else 0
    r = max(p - (w - 1) - t, 0) if band >= 1 else 0
    return {"base_T": 4 * p + t, "rotations": r}


# ------------------------------------------------------------------ Cooley-Tukey

def ct_pairs_tree(w, p):
    """Walk the directCT recursion, returning (kept_pairs, second_order_sites, rots)."""
    nodes = {w: 1}
    base = rots = 0
    kept = 0
    while nodes:
        n = max(nodes)
        copies = nodes.pop(n)
        if n < 2:
            continue
        left, right = n // 2, n - n // 2
        nodes[left] = nodes.get(left, 0) + copies
        nodes[right] = nodes.get(right, 0) + copies
        u, v = min(left, p), min(right, p)
        pr = u * v
        second = int(u >= 2) + int(v >= 2)
        kept += copies * pr
        base += copies * (4 * pr + second)
        rots += copies * max(pr - 1 - second, 0)
    return kept, base, rots


def ct_qft_matrix(w, p):
    """Dense unitary of the recursive (Cooley-Tukey) QFT, twiddles truncated at p.

    A block of width ``n`` is its high half, then the cross ("twiddle") phases between
    the two halves, then its low half -- exactly the regrouping of the textbook QFT
    circuit that the directCT driver prices, with the cross block keeping only the
    ``min(left,p) * min(right,p)`` closest pairs.  The bit-reversal network closes it.
    """
    n = 1 << w
    H = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2)

    def apply_1q(U, q, m):
        out = np.zeros_like(U)
        for s in range(n):
            s0, s1 = s & ~(1 << q), s | (1 << q)
            r = (s >> q) & 1
            out[s] = m[r, 0] * U[s0] + m[r, 1] * U[s1]
        return out

    def cphase(U, qa, qb, d):
        ang = 2 * np.pi / (1 << (d + 1))
        diag = np.ones(n, dtype=complex)
        for s in range(n):
            if (s >> qa) & 1 and (s >> qb) & 1:
                diag[s] = cmath.exp(1j * ang)
        return diag[:, None] * U

    def rec(U, lo, width):
        if width <= 0:
            return U
        if width == 1:
            return apply_1q(U, lo, H)
        left = width // 2                      # low half
        right = width - left                   # high half
        U = rec(U, lo + left, right)           # most significant half first
        u, v = min(left, p), min(right, p)
        for a in range(u):                     # highest u bits of the low half
            for b in range(v):                 # lowest v bits of the high half
                qb = lo + left - 1 - a
                qa = lo + left + b
                U = cphase(U, qa, qb, qa - qb)
        return rec(U, lo, left)

    U = rec(np.eye(n, dtype=complex), 0, w)
    perm = np.zeros(n, dtype=int)
    for s in range(n):
        t = 0
        for k in range(w):
            if (s >> k) & 1:
                t |= 1 << (w - 1 - k)
        perm[s] = t
    return U[perm, :]


def ct_tail_bound(w, p):
    """The omission bound ForShor-Rust declares for the truncated CT tree."""
    from fractions import Fraction
    nodes = {w: 1}
    num = 0
    while nodes:
        n = max(nodes)
        copies = nodes.pop(n)
        if n < 2:
            continue
        left, right = n // 2, n - n // 2
        nodes[left] = nodes.get(left, 0) + copies
        nodes[right] = nodes.get(right, 0) + copies
        u, v = min(left, p), min(right, p)
        ones = lambda b: (1 << b) - 1
        omitted = ones(left) * ones(right) - ((ones(u) * ones(v)) << (n - u - v))
        num += (omitted << (w - n)) * copies
    return float(Fraction(num * 44, 7 << w))


def ct_qft_error(w, p):
    U = ct_qft_matrix(w, p)
    E = qft_matrix(w)
    return float(max(np.linalg.norm((U - E)[:, k]) for k in range(1 << w)))


# ------------------------------------------------------------------ phase gradient

def phase_gradient_state(b):
    """|gamma_b> = 2^-b/2 sum_k exp(-2 pi i k / 2^b) |k>."""
    k = np.arange(1 << b)
    return np.exp(-2j * np.pi * k / (1 << b)) / math.sqrt(1 << b)


def kick_phase(b, v):
    """The phase a gradient register of width b imparts when v is added into it."""
    return cmath.exp(2j * np.pi * (v % (1 << b)) / (1 << b))


def kick_check(b, v):
    """Add v into the gradient state by cyclic shift and read the global phase back."""
    g = phase_gradient_state(b)
    shifted = np.roll(g, v % (1 << b))
    ratio = shifted / g
    return float(np.max(np.abs(ratio - kick_phase(b, v))))


# ------------------------------------------------------------------ Hamming weight

def hamming_weight(C: Circ, x):
    """Compute the Hamming weight of x into a fresh register, Toffoli-counted.

    Full-adder tree (Gidney 2018 "Halving the cost of quantum addition" App.; also
    Kivlichan et al. 2020): a full adder on three bits costs one AND; the weight of m
    bits costs m - popcount(m) ANDs and gives a register of bit_length(m) bits.
    """
    cols = {0: list(x)}
    out = []
    k = 0
    while True:
        col = cols.get(k, [])
        while len(col) >= 2:
            if len(col) >= 3:
                a, b_, c = col.pop(), col.pop(), col.pop()
                s, carry = _full_adder(C, a, b_, c)
            else:
                a, b_ = col.pop(), col.pop()
                s, carry = _half_adder(C, a, b_)
            col.append(s)
            cols.setdefault(k + 1, []).append(carry)
        out.append(col[0] if col else None)
        k += 1
        if not cols.get(k):
            break
    return [q for q in out if q is not None]


def _full_adder(C, a, b, c):
    """sum into a, carry into a fresh qubit: one AND (Gidney's measured-uncompute adder cell)."""
    carry = C.alloc(1)[0]
    C.cx(a, b)
    C.cx(a, c)
    C.and_(b, c, carry)
    C.cx(a, carry)
    C.cx(a, b)
    C.cx(b, c)
    C.cx(a, b)
    return c, carry


def _half_adder(C, a, b):
    carry = C.alloc(1)[0]
    C.and_(a, b, carry)
    C.cx(a, b)
    return b, carry
