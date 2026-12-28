"""Table-lookup circuits, counted by execution.

Every circuit here is built gate by gate from the published construction, its function is
checked on **every** address at small widths, and its Toffoli/AND count and ancilla peak
are then *measured* from the op list.  Nothing in this file restates a formula the binary
uses; the counts come out of the walk.

Circuits
--------
``unary_iteration``   Babbush et al. unary iteration over an ``a``-bit address: a
                      depth-first binary tree whose leaves are the one-hot address lines.
                      The root split is Clifford (the address bit and a copy of its
                      negation), so the tree costs ``2^a - 2`` AND gates and holds the
                      path's ancillas only.
``unary_qrom``        unary iteration plus one CNOT per set output bit: loads ``T(x)``.
``merged_lookup``     one table whose address is the concatenation of disjoint bit slices
                      of several registers, loaded coherently (the load and its coherent
                      inverse, every AND charged twice) or with a measured uncompute.
``measured_unlookup`` the measurement-based erase: the table register is measured and the
                      phase fixup is two loads over the halves of the address, so it costs
                      ``2^(a/2) + 2^((a+1)/2) - 4`` ANDs.
``select_swap``       select-swap QROM with ``k`` swap bits: unary iteration over the high
                      ``a - k`` bits (``2^(a-k) - 2`` ANDs) and a swap network over the low
                      ``k`` bits (``2 * data_w * (2^k - 1)`` Toffolis).
``anf_dag``           the ANF monomial DAG of one N-independent family: one AND per
                      monomial, the output XORs of the table's ANF coefficients, and a
                      clean reversible uncompute, so every AND is charged twice.

Cost convention (the board's own): T = 4 * (Toffoli + AND), measured AND-dagger = 0 T.
"""

from __future__ import annotations

from itertools import combinations

from .rsim import Circ


# --------------------------------------------------------------------- helpers

def anf_coefficients(table, a):
    """Mobius transform: the ANF coefficients of ``table`` over ``a`` variables.

    Returns ``{mask: value}``; the table at address ``x`` is the XOR of the values of
    every mask contained in ``x``.
    """
    coef = {x: table[x] for x in range(1 << a)}
    for i in range(a):
        bit = 1 << i
        for x in range(1 << a):
            if x & bit:
                coef[x] ^= coef[x ^ bit]
    return {m: v for m, v in coef.items() if v}


def fredkin(C, ctrl, x, y):
    """Controlled swap of two qubits: one Toffoli, no ancilla."""
    C.cx(y, x)
    C.ccx(ctrl, x, y)
    C.cx(y, x)


# ------------------------------------------------------------- unary iteration

def unary_iteration(C, addr, emit, *, coherent=False):
    """Walk the ``2^a`` one-hot address lines depth-first, calling ``emit(x, line)``.

    The tree is computed and uncomputed along the walk, so only the ancillas of the
    current path are live.  With ``coherent=True`` the nodes are Toffolis and their
    inverse is coherent (charged again); otherwise they are Gidney ANDs whose inverse is
    measured (0 T).
    """
    a = len(addr)
    assert a >= 1

    def node(ctrl, level, prefix):
        if level < 0:
            emit(prefix, ctrl)
            return
        if ctrl is None:
            # root: the address bit is the "1" line, a Clifford copy gives the "0" line
            node(addr[level], level - 1, prefix | (1 << level))
            neg = C.alloc(1)[0]
            C.cx(addr[level], neg)
            C.x(neg)
            node(neg, level - 1, prefix)
            C.x(neg)
            C.cx(addr[level], neg)
            C.free([neg])
            return
        one = C.alloc(1)[0]
        if coherent:
            C.ccx(ctrl, addr[level], one)
        else:
            C.and_(ctrl, addr[level], one)
        node(one, level - 1, prefix | (1 << level))
        # ctrl XOR (ctrl AND bit) = ctrl AND NOT bit: the sibling line, for free
        C.cx(ctrl, one)
        node(one, level - 1, prefix)
        C.cx(ctrl, one)
        if coherent:
            C.ccx(ctrl, addr[level], one)
        else:
            C.andi(ctrl, addr[level], one)
        C.free([one])

    node(None, a - 1, 0)


def unary_qrom(a, table, out_w, *, coherent=False):
    """Load ``table[x]`` into a fresh ``out_w``-bit register over an ``a``-bit address."""
    C = Circ()
    addr = C.alloc(a)
    out = C.alloc(out_w)
    C.inputs_done()

    def emit(x, line):
        v = table[x]
        for j in range(out_w):
            if (v >> j) & 1:
                C.cx(line, out[j])

    unary_iteration(C, addr, emit, coherent=coherent)
    return C, addr, out


# --------------------------------------------------------------- merged lookup

def merged_lookup(slices, table, out_w, *, coherent=True):
    """One table over the concatenation of ``slices``.

    ``slices`` is a list of ``(register_width, lo, hi)``: the half-open bit range of one
    register that contributes to the merged address, in order.
    """
    C = Circ()
    regs = [C.alloc(w) for (w, _, _) in slices]
    addr = []
    for reg, (_, lo, hi) in zip(regs, slices):
        addr.extend(reg[lo:hi])
    out = C.alloc(out_w)
    C.inputs_done()

    def emit(x, line):
        v = table[x]
        for j in range(out_w):
            if (v >> j) & 1:
                C.cx(line, out[j])

    unary_iteration(C, addr, emit, coherent=coherent)
    return C, regs, addr, out


def measured_unlookup(a, fixup_low, fixup_high):
    """The measurement-based erase of a table over an ``a``-bit address.

    The table register is measured out; the phase fixup is one load over each half of the
    address, which is where the ANDs are.  ``fixup_low`` / ``fixup_high`` give, per half
    address, whether that address needs the fixup (the measured outcome decides it).
    """
    assert a >= 2
    lo_bits, hi_bits = a // 2, (a + 1) // 2
    C = Circ()
    low = C.alloc(lo_bits)
    high = C.alloc(hi_bits)
    fix = C.alloc(1)
    C.inputs_done()
    for reg, want in ((low, fixup_low), (high, fixup_high)):
        def emit(x, line, want=want):
            if want[x]:
                C.cx(line, fix[0])

        unary_iteration(C, reg, emit)
    return C, low, high, fix


# ------------------------------------------------------------------ select-swap

def select_swap(a, k, data_w, table):
    """Select-swap QROM: a unary iteration over the high ``a - k`` bits loads the whole
    bank of ``2^k`` entries, and a swap network under the low ``k`` bits folds the bank
    down to the output."""
    assert 0 <= k < a
    C = Circ()
    addr = C.alloc(a)
    out = C.alloc(data_w)
    C.inputs_done()
    low, high = addr[:k], addr[k:]
    bank = [C.alloc(data_w) for _ in range(1 << k)]

    def emit(x_hi, line):
        for j in range(1 << k):
            v = table[(x_hi << k) | j]
            for b in range(data_w):
                if (v >> b) & 1:
                    C.cx(line, bank[j][b])

    unary_iteration(C, high, emit)
    width = 1 << k
    levels = []
    for level in range(k):
        step = 1 << level
        pairs = []
        for base in range(0, width, step * 2):
            for b in range(data_w):
                fredkin(C, low[level], bank[base][b], bank[base + step][b])
                pairs.append((bank[base][b], bank[base + step][b], low[level]))
        levels.append(pairs)
    for b in range(data_w):
        C.cx(bank[0][b], out[b])
    for pairs in reversed(levels):
        for x, y, ctrl in reversed(pairs):
            fredkin(C, ctrl, x, y)
    return C, addr, out, bank


# -------------------------------------------------------------------- ANF DAGs

def monomial_plan(family, a, degree, *, n1=None, cross_nnz=0, skip_prefix_bits=0):
    """The monomial DAG of one N-independent family as ``(mask, lhs, rhs)`` triples,
    in build order: every node ANDs two masks already built (or address bits)."""

    def subsets(bits, top):
        out = []
        for size in range(2, top + 1):
            for m in combinations(bits, size):
                mask = sum(1 << b for b in m)
                head = mask & ~(1 << max(m))
                out.append((mask, head, 1 << max(m)))
        return out

    if family == "rolling_anf":
        return subsets(range(a), degree)
    if family == "packed_zero_tail":
        sig = a - skip_prefix_bits
        return subsets(range(sig), min(sig, degree))
    if family == "bilinear_anf":
        assert n1 is not None
        n2 = a - n1
        left = subsets(range(n1), n1)
        right = subsets(range(n1, a), n2)
        plan = left + right
        left_masks = [1 << b for b in range(n1)] + [m for (m, _, _) in left]
        right_masks = [1 << b for b in range(n1, a)] + [m for (m, _, _) in right]
        made = 0
        for l in left_masks:
            for r in right_masks:
                if made == cross_nnz:
                    break
                plan.append((l | r, l, r))
                made += 1
            if made == cross_nnz:
                break
        return plan
    raise ValueError(f"not an N-independent monomial family: {family}")


def anf_dag(family, a, degree, out_w, coef, **shape):
    """Evaluate a table as its ANF: one AND per monomial, the output XORs, then a clean
    reversible (Bennett) uncompute, the only form admissible under coherent control.
    Every AND is therefore charged twice."""
    C = Circ()
    addr = C.alloc(a)
    out = C.alloc(out_w)
    C.inputs_done()
    wire = {1 << i: addr[i] for i in range(a)}
    plan = monomial_plan(family, a, degree, **shape)
    scratch = []
    for mask, lhs, rhs in plan:
        if mask in wire:
            continue
        q = C.alloc(1)[0]
        C.ccx(wire[lhs], wire[rhs], q)
        wire[mask] = q
        scratch.append((mask, lhs, rhs, q))
    for mask, v in coef.items():
        if mask == 0:
            for j in range(out_w):
                if (v >> j) & 1:
                    C.x(out[j])
            continue
        q = wire.get(mask)
        if q is None:
            continue
        for j in range(out_w):
            if (v >> j) & 1:
                C.cx(q, out[j])
    for mask, lhs, rhs, q in reversed(scratch):
        C.ccx(wire[lhs], wire[rhs], q)
        C.free([q])
    return C, addr, out, wire


def spanned_by(family, a, degree, **shape):
    """The address masks this family's DAG can XOR into the output: the monomials it
    builds, the address bits themselves, and the constant term."""
    masks = {0} | {1 << i for i in range(a)}
    masks |= {mask for (mask, _, _) in monomial_plan(family, a, degree, **shape)}
    return masks
