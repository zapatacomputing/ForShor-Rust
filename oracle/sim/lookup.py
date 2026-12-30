"""Table-lookup circuits, counted by execution.

Every circuit here is built gate by gate from the published construction, its function is
checked on **every** address at small widths, and its Toffoli/AND count and ancilla peak
are then *measured* from the op list.  Nothing in this file restates a formula the binary
uses; the counts come out of the walk.

Circuits
--------
``unary_iteration``   Babbush et al. unary iteration over an ``a``-bit address: a
                      depth-first binary tree whose leaves are the one-hot address lines.
                      The root split is Clifford (one X on the top address bit), so the
                      tree costs ``2^a - 2`` AND gates and holds ``a - 1`` ancillas: the
                      path, and nothing else.
``unary_qrom``        unary iteration plus one CNOT per set output bit: loads ``T(x)``.
``merged_lookup``     one table whose address is the concatenation of disjoint bit slices
                      of several registers: the load alone, or the load followed by the
                      erase that returns the table register to |0>.
``measured_unlookup`` the measurement-based erase: the table register is measured out, and
                      the phase fixup holds the low half of the address one-hot
                      (``2^(a/2)`` qubits, ``2^(a/2) - 2`` ANDs) while a unary iteration
                      over the high half applies the measured Z pattern to it
                      (``2^((a+1)/2) - 2`` ANDs). It realises an ARBITRARY f(x), not a
                      separable one, in ``2^(a/2) + 2^((a+1)/2) - 4`` ANDs.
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

from .rsim import Circ, inverse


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

def unary_iteration(C, addr, emit):
    """Walk the ``2^a`` one-hot address lines depth-first, calling ``emit(x, line)``.

    The tree is computed and uncomputed along the walk, so only the ancillas of the
    current path are live.  Nodes are Gidney ANDs: the tree's own uncompute measures the
    AND ancilla and fixes a Clifford, which is admissible under coherent control and
    costs 0 T.  Erasing the LOADED TABLE is a different matter -- see ``merged_lookup``
    and ``measured_unlookup``.
    """
    a = len(addr)
    assert a >= 1

    def node(ctrl, level, prefix):
        if level < 0:
            emit(prefix, ctrl)
            return
        if ctrl is None:
            # root: the address bit IS the "1" line, and one X turns it into the "0"
            # line and back -- no ancilla, which is why the path costs a - 1 qubits
            node(addr[level], level - 1, prefix | (1 << level))
            C.x(addr[level])
            node(addr[level], level - 1, prefix)
            C.x(addr[level])
            return
        one = C.alloc(1)[0]
        C.and_(ctrl, addr[level], one)
        node(one, level - 1, prefix | (1 << level))
        # ctrl XOR (ctrl AND bit) = ctrl AND NOT bit: the sibling line, for free
        C.cx(ctrl, one)
        node(one, level - 1, prefix)
        C.cx(ctrl, one)
        C.andi(ctrl, addr[level], one)
        C.free([one])

    node(None, a - 1, 0)


def unary_qrom(a, table, out_w):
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

    unary_iteration(C, addr, emit)
    return C, addr, out


# --------------------------------------------------------------- merged lookup

def merged_lookup(slices, table, out_w, *, erase=False):
    """One table over the concatenation of ``slices``.

    ``slices`` is a list of ``(register_width, lo, hi)``: the half-open bit range of one
    register that contributes to the merged address, in order.  With ``erase=True`` the
    circuit continues past the load and erases the table register by running the load a
    second time (its own inverse, since the table is XORed in), which is how a coherent
    redefinition returns the register to |0> without measuring anything.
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

    unary_iteration(C, addr, emit)
    if erase:
        # the erase is the load again: every AND of the iteration is paid a second time
        unary_iteration(C, addr, emit)
    return C, regs, addr, out


def one_hot_register(C, addr):
    """Hold all ``2^a`` one-hot address lines at once, in ``2^a`` ancillas.

    Each line is split by one AND into its ``bit = 1`` child, and the parent is turned
    into its ``bit = 0`` child for free (``L ^ (L & bit) = L & ~bit``), so the register
    costs ``2^a - 2`` ANDs and never copies the address itself.  Returns
    ``(lines, block_start)``; undo it with ``C.extend(inverse(C.block(block_start)))``,
    whose AND-daggers are measured and cost 0 T.
    """
    a = len(addr)
    assert a >= 1
    start = C.mark()
    one = C.alloc(1)[0]
    zero = C.alloc(1)[0]
    C.cx(addr[a - 1], one)
    C.cx(addr[a - 1], zero)
    C.x(zero)
    lines = {1: one, 0: zero}
    for level in range(a - 2, -1, -1):
        nxt = {}
        for prefix, line in sorted(lines.items()):
            child1 = C.alloc(1)[0]
            C.and_(line, addr[level], child1)
            C.cx(child1, line)  # the parent becomes the bit = 0 child
            nxt[(prefix << 1) | 1] = child1
            nxt[prefix << 1] = line
        lines = nxt
    return lines, start


def measured_unlookup(a, f):
    """The measurement-based erase of a table over an ``a``-bit address.

    The table register is measured out; what is left is a phase ``(-1)^f(x)`` on the
    address, where ``f`` is whatever the measured outcomes and the table make it — an
    arbitrary Boolean function of the whole address, not a separable one.  The fixup holds
    the low ``floor(a/2)`` bits one-hot and iterates the high ``ceil(a/2)`` bits over that
    register, applying Z to the one-hot lines the measured pattern selects.

    ``f`` is indexed ``f[x_high][x_low]``.  Z is Clifford: it is recorded as a phase here
    so the function can be checked, and it costs no T.
    """
    assert a >= 2
    lo_bits, hi_bits = a // 2, (a + 1) // 2
    C = Circ()
    low = C.alloc(lo_bits)
    high = C.alloc(hi_bits)
    C.inputs_done()
    lines, start = one_hot_register(C, low)
    one_hot_block = C.block(start)

    def emit(y, line):
        # the measured outcomes pick, for this high half, which low-half lines take a Z:
        # one CZ between the iteration line and the one-hot line, Clifford, 0 T
        for x in range(1 << lo_bits):
            if f[y][x]:
                C.cz(line, lines[x])

    unary_iteration(C, high, emit)
    C.extend(inverse(one_hot_block))  # AND-daggers: measured, 0 T
    return C, low, high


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
