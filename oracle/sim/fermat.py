"""A Fermat-ring (mod 2^L + 1) number-theoretic-transform band, built gate by gate.

Question this module answers by measurement: could a band step that multiplies two
n-bit registers through a length-K transform over ``Z/(2^L+1)`` beat the Toom-Cook
band for the PhaseProduct multiplication?

Why the band is a *register* computation.  A Toom band is linear over the integers,
so its interpolation is a classical rescaling of the child rotation angles and no
interpolation circuit exists.  A Fermat transform is only linear *modulo* ``2^L+1``:
the pointwise products must be reduced, the inverse transform must run on registers,
and only then can the phase ``exp(i theta * sum_m B^m C_m)`` be read off the
coefficient registers ``C_m`` (one rotation per coefficient bit).  Everything is then
undone, so the band is ``compute ; phases ; inverse(compute)``.

Representation (diminished-1).  A ring element ``v`` in ``[0, 2^L]`` is stored as the
integer ``Y = (v - 1) mod (2^L + 1)`` in ``L + 1`` wires ``d_0..d_{L-1}, z``.  ``z = 1``
(and ``d = 0``) is ``v = 0``; the single extra wire ``z`` is the *guard limb*.  In this
form

* negation ``v -> -v``: ``d_i ^= not z`` on every bit (X and CNOT only);
* doubling ``v -> 2v``: rotate ``d`` left by one, the wrapped bit becoming
  ``not (top xor z)`` (a relabelling, one CNOT and one X);
* so every twiddle ``2^s`` is a relabelling plus Clifford gates: no Toffoli, no ancilla;
* addition ``v1 += v2`` is ``Y1 += Y2 + 1 (mod 2^L+1)``: a real carry-propagate circuit
  (:func:`modadd1`, five adders), the only non-Clifford part of a butterfly.

Butterfly ``(a, b) -> (a + w b, a - w b)`` with ``w = 2^s``: twiddle ``b <- w b`` (free),
``a += b`` (one modular add), ``b <- -2b`` (free), ``b += a`` (one modular add).

Counts are read off the op list by :mod:`oracle.sim.rsim`; nothing here is asserted.
"""

from __future__ import annotations

from .rsim import Circ, inverse
from .adders import add, sub
from . import increment as I
from .leaves import _rows_product


# ------------------------------------------------------------------ elements
# An element is (d, z): d = list of L wires (little-endian, logical order), z = guard wire.

def wires(e):
    return list(e[0]) + [e[1]]


def alloc_element(C, L):
    d = C.alloc(L)
    z = C.alloc(1)[0]
    return (d, z)


def free_element(C, e):
    C.free(wires(e))


def neg(C, e):
    """v -> -v.  X and CNOT only."""
    d, z = e
    for q in d:
        C.x(q)
        C.cx(z, q)
    return e


def double(C, e):
    """v -> 2v.  Relabel + one CNOT + one X.  Returns the element under its new labels."""
    d, z = e
    top = d[-1]
    C.cx(z, top)
    C.x(top)
    return ([top] + list(d[:-1]), z)


def mul_pow2(C, e, s):
    """v -> 2^s v for any integer s (2 has multiplicative order 2L, and 2^L = -1)."""
    L = len(e[0])
    s %= 2 * L
    if s >= L:
        neg(C, e)
        s -= L
    for _ in range(s):
        e = double(C, e)
    return e


# ------------------------------------------------------------------ modular add
def _add_cin(C, b, ext, adder):
    """ext += b + 1 mod 2^len(ext); len(b) in {len(ext)-1, len(ext)}.  The +1 is a carry-in
    made from a prepended (1, 1) bit pair, which comes back to (0, 1) and is freed."""
    p = C.alloc(2)
    C.x(p[0])
    C.x(p[1])
    add(C, [p[1]] + list(b), [p[0]] + list(ext), adder)
    C.x(p[1])
    C.free(p)


def _sub_cin(C, b, ext, adder):
    """ext -= b + 1 mod 2^len(ext)   (= ~(~ext + b + 1))."""
    for q in ext:
        C.x(q)
    _add_cin(C, b, ext, adder)
    for q in ext:
        C.x(q)


def modadd1(C, a, b, adder="gidney"):
    """a <- a + b + 1 (mod 2^L + 1) on two (L+1)-wire diminished-1 registers.

    s = A + B + 1 (L+2 bits); t = s - F; if t < 0 add F back; the flag n = [s < F] is
    uncomputed by the comparison n = [R > B] (R the reduced result).  Five adders.
    """
    L = len(a) - 1
    c = C.alloc(1)
    ext = list(a) + c                      # L+2 bits
    _add_cin(C, b, ext, adder)             # ext = A + B + 1
    k = C.alloc(L + 2)
    C.x(k[0])
    C.x(k[L])
    sub(C, k, ext, adder)                  # ext = s - F (two's complement)
    C.x(k[0])
    C.x(k[L])
    n = ext[L + 1]
    C.cx(n, k[0])
    C.cx(n, k[L])
    add(C, k, ext, adder)                  # ext = s mod F, top bit 0
    _sub_cin(C, b, ext, adder)             # ext = R - B - 1; sign = not [R > B] = not n
    sign = ext[L + 1]
    C.x(k[0])
    C.cx(sign, k[0])
    C.x(k[L])
    C.cx(sign, k[L])
    _add_cin(C, b, ext, adder)
    C.free(k)
    C.free(c)


def butterfly(C, a, b, s, adder="gidney"):
    """(a, b) -> (a + 2^s b, a - 2^s b) mod 2^L+1.  Two modular adds; every other step is free.

    Returns the two elements under their new labels.
    """
    b = mul_pow2(C, b, s)
    modadd1(C, wires(a), wires(b), adder)
    b = mul_pow2(C, b, len(b[0]) + 1)      # -2 b
    modadd1(C, wires(b), wires(a), adder)
    return a, b


# ------------------------------------------------------------------ conversions
def _apply(C, ops, wire):
    for op in ops:
        if op[0] == I.X:
            C.x(wire[op[1]])
        elif op[0] == I.CX:
            C.cx(wire[op[1]], wire[op[2]])
        else:
            C.ccx(wire[op[1]], wire[op[2]], wire[op[3]])


def ytov(C, e, bor):
    """Y -> v.  v = Y + 1 on the (L+1)-bit word, except Y = 2^L (zero) -> 0.

    A binary increment sends Y = 2^L to 2^L + 1 and never produces 0, so the two basis states
    0 and 2^L + 1 are swapped.  They differ in (z, d0) only and agree on d_1..d_{L-1} = 0, so the
    swap is the five-gate (z, d0) permutation  CX(z,d0) X(d0) CX(d0,z) X(d0) CX(z,d0)  under a
    flag t = [d_1..d_{L-1} all zero] (an AND ladder, 0-T uncompute).
    """
    d, z = e
    L = len(d)
    w = wires(e)
    ops = I.increment_ops(L + 1)
    _apply(C, ops, w + [bor] if I.uses_ancilla(L + 1) else w)
    rest = list(d[1:])
    d0 = d[0]
    t, undo = _zero_flag(C, rest)
    C.ccx(t, z, d0)
    C.cx(t, d0)
    C.ccx(t, d0, z)
    C.cx(t, d0)
    C.ccx(t, z, d0)
    undo()


def _zero_flag(C, bits_):
    """Clean qubit t = [all of bits_ are 0], and a closure that uncomputes it."""
    if not bits_:
        t = C.alloc(1)[0]
        C.x(t)
        return t, lambda: (C.x(t), C.free([t]))
    for q in bits_:
        C.x(q)
    if len(bits_) == 1:
        t = C.alloc(1)[0]
        C.cx(bits_[0], t)

        def undo1():
            C.cx(bits_[0], t)
            C.free([t])
            C.x(bits_[0])
        return t, undo1
    anc = C.alloc(len(bits_) - 1)
    C.and_(bits_[0], bits_[1], anc[0])
    for i in range(2, len(bits_)):
        C.and_(anc[i - 2], bits_[i], anc[i - 1])
    t = anc[-1]

    def undo():
        for i in range(len(bits_) - 1, 1, -1):
            C.andi(anc[i - 2], bits_[i], anc[i - 1])
        C.andi(bits_[0], bits_[1], anc[0])
        C.free(anc)
        for q in bits_:
            C.x(q)
    return t, undo


def vtoy(C, e, bor):
    """v -> Y: the exact inverse circuit of :func:`ytov`."""
    start = C.mark()
    ytov(C, e, bor)
    blk = C.block(start)
    del C.ops[start:]
    C.extend(inverse(blk))


def embed(C, x, L, bor):
    """Limb x (a wires, little-endian, value in [0, 2^a)) -> the diminished-1 element of x.

    Y = x - 1 (mod 2^L+1): decrement the (a+1)-bit word (x, z) and, if x was 0, clear x.
    The padding wires d_a..d_{L-1} are fresh zeros.
    """
    a = len(x)
    pad = C.alloc(L - a)
    z = C.alloc(1)[0]
    d = list(x) + pad
    t = list(x) + [z]
    for q in t:
        C.x(q)
    ops = list(I.increment_ops(a + 1))
    wire = t + [pad[0]] if I.uses_ancilla(a + 1) else t      # a dirty (zero) pad bit is borrowed
    _apply(C, ops, wire)
    for q in t:
        C.x(q)
    for q in x:
        C.cx(z, q)
    return (d, z)


# ------------------------------------------------------------------ the transform
def _rev(i, m):
    r = 0
    for _ in range(m):
        r = (r << 1) | (i & 1)
        i >>= 1
    return r


def ntt(C, E, K, L, adder, inverse_root=False):
    """In-place length-K transform of the list E (None = a known-zero element).

    X_j = sum_i E_i w^{ij}, w = 2^{2L/K}.  With ``inverse_root`` the root is w^{-1} (the
    caller scales by K^{-1} afterwards).  A butterfly whose second operand is a known zero is a
    copy (CNOTs only).  Returns the output list in natural order.
    """
    m = K.bit_length() - 1
    assert 1 << m == K and (2 * L) % K == 0
    A = [E[_rev(i, m)] for i in range(K)]
    for stage in range(1, m + 1):
        ln = 1 << stage
        half = ln >> 1
        for st in range(0, K, ln):
            for j in range(half):
                s = (2 * L // ln) * j
                if inverse_root:
                    s = (-s) % (2 * L)
                a, b = A[st + j], A[st + j + half]
                assert a is not None
                if b is None:                      # (a, 0) -> (a, a)
                    nb = alloc_element(C, L)
                    for qa, qb in zip(wires(a), wires(nb)):
                        C.cx(qa, qb)
                    A[st + j], A[st + j + half] = a, nb
                else:
                    A[st + j], A[st + j + half] = butterfly(C, a, b, s, adder)
    return A


def pointwise(C, u, w, adder, bor):
    """r = u * w mod 2^L+1 in diminished-1 form, as a new element.  u and w are left in
    canonical v form (the caller's inverse block restores them).  The 2L-bit product is
    reduced as lo - hi; the high half stays as garbage until the block is inverted."""
    L = len(u[0])
    ytov(C, u, bor)
    ytov(C, w, bor)
    P = C.alloc(2 * L + 1)
    _rows_product(C, wires(u), wires(w), P, adder)
    zlo = C.alloc(1)[0]
    lo = (P[:L], zlo)
    hi = (P[L:2 * L], P[2 * L])
    vtoy(C, lo, bor)
    vtoy(C, hi, bor)
    neg(C, hi)
    modadd1(C, wires(lo), wires(hi), adder)
    return lo


# ------------------------------------------------------------------ the band
def band_params(n, K):
    """(limbs l, limb width b, L) for an n-bit by n-bit product through a length-K transform."""
    assert K >= 2 and K & (K - 1) == 0
    l = K // 2
    b = -(-n // l)
    need = 2 * b + (l - 1).bit_length()
    half = K // 2
    L = -(-need // half) * half
    return l, b, L


def limb_widths(n, l, b):
    w = [b] * (l - 1) + [n - (l - 1) * b]
    assert all(v > 0 for v in w), (n, l, b)
    return w


def coeff_bits(m, l, b):
    """Bit length of C_m <= terms * (2^b - 1)^2 (so the rotations on higher bits are known zero)."""
    terms = min(m + 1, 2 * l - 1 - m)
    return (terms * ((1 << b) - 1) ** 2).bit_length()


def build_band(n, K, adder="gidney", L=None):
    """The whole band as one circuit.  Operands: x then z, ``n`` wires each (limb-major, LSB first).

    Returns (C, xs, zs, info).  The phase accumulated on a basis state is exactly x * z.
    """
    l, b, L_default = band_params(n, K)
    L = L or L_default
    assert (2 * L) % K == 0 and L >= 2 * b + (l - 1).bit_length()
    widths = limb_widths(n, l, b)
    C = Circ()
    xs = [C.alloc(w) for w in widths]
    zs = [C.alloc(w) for w in widths]
    C.inputs_done()
    bor = C.alloc(1)[0]
    start = C.mark()

    def transform(limbs):
        E = [embed(C, limb, L, bor) for limb in limbs] + [None] * (K - l)
        return ntt(C, E, K, L, adder)

    X = transform(xs)
    Z = transform(zs)
    R = [pointwise(C, X[j], Z[j], adder, bor) for j in range(K)]
    m = K.bit_length() - 1
    O = ntt(C, R, K, L, adder, inverse_root=True)
    O = [mul_pow2(C, e, 2 * L - m) for e in O]       # K^{-1} = 2^{2L-m}
    for e in O[:K - 1]:
        ytov(C, e, bor)
    end = C.mark()
    for mi in range(K - 1):
        w = wires(O[mi])
        for i in range(coeff_bits(mi, l, b)):
            C.ph(w[i], 1 << (b * mi + i))
    C.extend(inverse(C.block(start, end)))
    C.free([bor])
    return C, xs, zs, {"l": l, "b": b, "L": L, "K": K, "widths": widths,
                       "rotations": sum(coeff_bits(mi, l, b) for mi in range(K - 1))}


# ------------------------------------------------------------------ costs by composition
# A unit is built once as a standalone circuit and measured; a band is the schedule of units.
# ``tests/test_circuits_fermat.py`` checks the composition equals the count of the whole
# built circuit (``build_band``) on a grid of small bands, so the large-n rows are the same
# measurement scaled by a validated schedule, not a model.
from functools import lru_cache


def _N(counts):
    return counts["toffoli"] + counts["and"]


@lru_cache(maxsize=None)
def unit_modadd(L, adder):
    C = Circ()
    a, b = alloc_element(C, L), alloc_element(C, L)
    C.inputs_done()
    modadd1(C, wires(a), wires(b), adder)
    c = C.counts()
    return _N(c), c["ancilla_peak"]


@lru_cache(maxsize=None)
def unit_embed(a, L):
    C = Circ()
    x = C.alloc(a)
    C.inputs_done()
    bor = C.alloc(1)[0]
    embed(C, x, L, bor)
    return _N(C.counts())


@lru_cache(maxsize=None)
def unit_ytov(L):
    C = Circ()
    e = alloc_element(C, L)
    C.inputs_done()
    bor = C.alloc(1)[0]
    ytov(C, e, bor)
    return _N(C.counts())


@lru_cache(maxsize=None)
def unit_pointwise(L, adder):
    C = Circ()
    u, w = alloc_element(C, L), alloc_element(C, L)
    C.inputs_done()
    bor = C.alloc(1)[0]
    pointwise(C, u, w, adder, bor)
    return _N(C.counts())


def schedule(K):
    """(butterflies in one forward transform of a half-zero input, copies, butterflies in a dense one)."""
    m = K.bit_length() - 1
    return (m - 1) * (K // 2), K // 2, m * (K // 2)


def modadd_workspace(L, adder):
    """Clean qubits a modular add holds at its widest point (carry bit, constant, carry-in, adder)."""
    return unit_modadd(L, adder)[1]


def band_cost(n, K, adder="gidney"):
    """Exact (Toffoli + AND) count, T = 4(Toffoli + AND), rotations and qubits of one band.

    Q = 2n operands + ancilla peak.  The peak is reached when all K products are live and the
    last modular add of the last pointwise product (or the inverse transform) runs.
    """
    l, b, L = band_params(n, K)
    widths = limb_widths(n, l, b)
    MA = unit_modadd(L, adder)[0]
    nb_half, copies, nb_dense = schedule(K)
    embeds = sum(unit_embed(w, L) for w in widths)
    comp = (2 * embeds + 2 * nb_half * 2 * MA + K * unit_pointwise(L, adder)
            + nb_dense * 2 * MA + (K - 1) * unit_ytov(L))
    N = 2 * comp
    pw = 2 * K * unit_pointwise(L, adder)
    anc = 2 * K * (L + 1) - 2 * n + K * (2 * L + 2) + 1 + modadd_workspace(L, adder)
    rot = sum(coeff_bits(mi, l, b) for mi in range(K - 1))
    return {"n": n, "K": K, "l": l, "b": b, "L": L, "adder": adder, "N": N, "T": 4 * N,
            "N_pointwise": pw, "N_rest": N - pw,
            "rotations": rot, "ancilla_peak": anc, "Q": 2 * n + anc,
            "butterflies_dense": nb_dense, "butterflies_half": nb_half}


def leaf_N(wx, wz):
    """(Toffoli + AND) of one PhaseProduct leaf, exactly what the binary charges
    (:func:`oracle.sim.leaves.priced_product_leaf`, attained by the built leaf circuit in
    ``test_circuits_leaves.py``)."""
    from .leaves import priced_product_leaf
    c = priced_product_leaf(wx, wz)
    return c["toffoli"] + c["and"]


def band_lower_bound(n, K, adder="gidney"):
    """Transforms granted as bare adders, pointwise stage still schoolbook.  Every ring addition is
    a single bare (L+1)-bit adder (no reduction, no flag uncompute), embeddings and conversions are
    free, and the K pointwise products are priced as the binary's schoolbook PhaseProduct *phase*
    leaves of width (L+1) x (L+1) (no product register, no reduction, no uncompute doubling).
    This is NOT a bound against a cheaper pointwise multiplier: ``N_pointwise`` is ~95% of it at
    n = 2048.  Only the transforms, run and undone (``N_transforms``), are lower-bounded."""
    l, b, L = band_params(n, K)
    nb_half, _, nb_dense = schedule(K)
    w = L + 1
    ADD = (w - 1) if adder == "gidney" else max(2 * w - 3, 0)
    transforms = 2 * (2 * nb_half * 2 + nb_dense * 2) * ADD      # compute + inverse(compute)
    return {"n": n, "K": K, "L": L, "N": transforms + K * leaf_N(w, w), "adder": adder,
            "N_transforms": transforms, "N_pointwise": K * leaf_N(w, w)}
