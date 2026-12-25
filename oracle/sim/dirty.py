"""Dirty-ancilla primitives: multi-controlled X, carry-out, constant addition.

Written from the papers, in the plain {X, CNOT, Toffoli} gate list style:

* :func:`mcx`        -- Barenco et al. 1995, Lemma 7.2: k controls, k-2 dirty bits.
* :func:`carry`      -- Haener, Roetteler, Svore 2017 (arXiv:1611.07995) Fig. 2/3:
  ``t ^= [ctrl] carry_out(a + k)`` with n-2 dirty bits.
* :func:`takahashi_add` -- Takahashi, Tani, Kunihiro 2010: ancilla-free adder, 2n-2 Toffoli.
* :func:`increment`  -- two Takahashi adds against a dirty register (Gidney's
  borrowed-bit trick), restoring the borrowed bits.
* :func:`offset`     -- HRS Fig. 5 divide-and-conquer constant addition
  ``x += [ctrl] c`` with ONE dirty bit plus a dirty pool.

Gate tuples are ``('x', q)``, ``('cnot', c, t)``, ``('tof', a, b, t)``; a gate whose
wires collide acts as the identity (the Lean ``getD`` convention).  :func:`emit`
replays a gate list into an :class:`~oracle.sim.rsim.Circ` so the same circuit can be
counted and peak-measured by the common simulator.
"""

from __future__ import annotations

X, CN, TOF = "x", "cnot", "tof"


def run(ops, b):
    s = dict(b)
    for g in ops:
        k = g[0]
        if k == X:
            s[g[1]] = not s.get(g[1], False)
        elif k == CN:
            c, t = g[1], g[2]
            if c != t:
                s[t] = s.get(t, False) ^ s.get(c, False)
        else:
            a, c, t = g[1], g[2], g[3]
            if not (a == c or a == t or c == t):
                s[t] = s.get(t, False) ^ (s.get(a, False) and s.get(c, False))
    return s


def ntof(ops):
    return sum(1 for g in ops if g[0] == TOF and len({g[1], g[2], g[3]}) == 3)


def inv(ops):
    return list(reversed(ops))          # every gate here is self-inverse


def emit(C, ops):
    """Replay a gate list into a Circ (Toffolis stay Toffolis: in place, 4 T)."""
    for g in ops:
        if g[0] == X:
            C.x(g[1])
        elif g[0] == CN:
            if g[1] != g[2]:
                C.cx(g[1], g[2])
        else:
            if len({g[1], g[2], g[3]}) == 3:
                C.ccx(g[1], g[2], g[3])


def to_nat(regs, b):
    return sum(1 << i for i, q in enumerate(regs) if b.get(q, False))


def write(regs, v, b):
    s = dict(b)
    for i, q in enumerate(regs):
        s[q] = bool((v >> i) & 1)
    return s


def at(l, i):
    return l[i] if 0 <= i < len(l) else 0


# ---------------------------------------------------------------- primitives

def mcx(ctrls, t, dirty):
    """t ^= AND(ctrls) using len(ctrls)-2 dirty bits (Barenco et al. 1995 Lemma 7.2)."""
    if len(ctrls) == 0:
        return [(X, t)]
    if len(ctrls) == 1:
        return [(CN, ctrls[0], t)]
    if len(ctrls) == 2:
        return [(TOF, ctrls[0], ctrls[1], t)]
    k = len(ctrls)
    c = lambda i: at(ctrls, i)
    a = lambda i: at(dirty, i)
    top = (TOF, c(k - 1), a(k - 3), t)
    down = [(TOF, c(k - 2 - s), a(k - 4 - s), a(k - 3 - s)) for s in range(k - 3)]
    bottom = (TOF, c(0), c(1), a(0))
    up = [(TOF, c(s + 2), a(s), a(s + 1)) for s in range(k - 3)]
    half = [top] + down + [bottom] + up
    return half + half


def all_x(pattern, t, dirty):
    flips = [(X, q) for q, v in pattern if not v]
    return flips + mcx([q for q, _ in pattern], t, dirty) + flips


def ctrl_gate(ctrl, spare, g):
    if ctrl is None:
        return [g]
    if g[0] == CN:
        return [(TOF, ctrl, g[1], g[2])]
    if g[0] == TOF:
        return mcx([ctrl, g[1], g[2]], g[3], spare)
    return [(CN, ctrl, g[1])]


def _carry_chain(a, kb, g, i):
    pre = lambda j: [(CN, at(a, j), g(j)), (X, at(a, j))] if kb(j) else []
    post = lambda j: [(X, at(a, j))] if kb(j) else []
    tofj = lambda j: (TOF, g(j - 1), at(a, j), g(j))
    head = []
    for s in range(max(i - 1, 0)):
        j = i - s
        head += pre(j) + [tofj(j)]
    tail = []
    for s in range(max(i - 1, 0)):
        j = s + 2
        tail += [tofj(j)] + post(j)
    base = pre(1) + ([(TOF, at(a, 0), at(a, 1), g(1))] if kb(0) else []) + post(1)
    return head + base + tail


def carry(a, k, t, dirty, ctrl, restore=True):
    """t ^= [ctrl] carry_out(a + k), len(a)-2 dirty bits (HRS 2017 Fig. 2/3)."""
    n = len(a)
    k = k % (1 << n) if n else 0
    kb = lambda i: bool((k >> i) & 1)
    g = lambda i: at(dirty, i - 1)
    spare = dirty[max(n - 2, 0):]
    on_t = lambda o: o[-1] == t
    lift = lambda os: [h for o in os for h in (ctrl_gate(ctrl, spare, o) if on_t(o) else [o])]
    if n == 0:
        return []
    top = n - 1
    if n == 1:
        return lift([(CN, at(a, 0), t)] if kb(0) else [])
    pre = [(CN, at(a, top), t), (X, at(a, top))] if kb(top) else []
    post = [(X, at(a, top))] if kb(top) else []
    if n == 2:
        return lift(pre + ([(TOF, at(a, 0), at(a, 1), t)] if kb(0) else []) + post)
    chain = _carry_chain(a, kb, g, n - 2)
    tof_t = (TOF, g(n - 2), at(a, top), t)
    return lift(pre + [tof_t] + chain + [tof_t] + post) + (chain if restore else [])


def ge_const(x, C, t, dirty, ctrl=None):
    """t ^= [ctrl] [x >= C] for an unsigned register x."""
    if C == 0:
        return ctrl_gate(ctrl, dirty, (X, t))
    if (1 << len(x)) <= C:
        return []
    return carry(x, (1 << len(x)) - C, t, dirty, ctrl)


def takahashi_add(a, bw):
    """bw += a mod 2^n, a restored, NO ancilla (Takahashi-Tani-Kunihiro 2010), 2n-2 Toffoli."""
    n = len(a)
    A, B = lambda i: at(a, i), lambda i: at(bw, i)
    if n <= 1:
        return [(CN, A(0), B(0))] if n == 1 else []
    ops = [(CN, A(s + 1), B(s + 1)) for s in range(n - 1)]
    ops += [(CN, A(n - 2 - s), A(n - 1 - s)) for s in range(n - 2)]
    ops += [(TOF, A(i), B(i), A(i + 1)) for i in range(n - 1)]
    for s in range(n - 1):
        i = n - 1 - s
        ops += [(CN, A(i), B(i)), (TOF, A(i - 1), B(i - 1), A(i))]
    ops += [(CN, A(s + 1), A(s + 2)) for s in range(n - 2)]
    ops += [(CN, A(i), B(i)) for i in range(n)]
    return ops


def increment(x, dirty):
    """x += 1 mod 2^n with n borrowed dirty bits, restored (two ancilla-free adds)."""
    if len(x) <= 1:
        return [(X, q) for q in x]
    g = dirty[: len(x)]
    sub = inv(takahashi_add(g, x))
    flip = [(X, q) for q in g]
    return sub + flip + sub + flip


def add_carry_bit(xH, g, toggle, dirty):
    inc_g = increment([g] + list(xH), dirty) + [(X, g)]
    cc = [(CN, g, q) for q in xH]
    return cc + inv(inc_g) + toggle + inc_g + toggle + cc


def _offset_aux(fuel, x, c, g, dirty, ctrl):
    if fuel == 0:
        return []
    n = len(x)
    c = c % (1 << n) if n else 0
    if c == 0:
        return []
    if n == 1:
        return [(CN, ctrl, at(x, 0))] if ctrl is not None else [(X, at(x, 0))]
    L = (n + 1) // 2
    xL, xH = x[:L], x[L:]
    cL, cH = c % (1 << L), c >> L
    part = [] if cL == 0 else add_carry_bit(xH, g, carry(xL, cL, g, list(xH) + dirty, ctrl), list(xL) + dirty)
    return (part + _offset_aux(fuel - 1, xL, cL, g, list(xH) + dirty, ctrl)
            + _offset_aux(fuel - 1, xH, cH, g, list(xL) + dirty, ctrl))


def offset(x, c, g, dirty, ctrl=None):
    """x += [ctrl] c mod 2^n with ONE dirty bit g plus a dirty pool (HRS Fig. 5)."""
    return _offset_aux(len(x), x, c, g, dirty, ctrl)


def increment_1anc(x, g, ctrl=None):
    """x += [ctrl] 1 mod 2^n with ONE extra qubit g and NO other workspace.

    Same divide-and-conquer as :func:`offset`, but the split is chosen so the low
    half is always large enough to lend the high half's conditional increment its
    borrowed bits (|L| >= |H| + 1), which a plain ``offset`` call with an empty pool
    does not guarantee at even widths.
    """
    n = len(x)
    if n == 0:
        return []
    if n == 1:
        return [(CN, ctrl, x[0])] if ctrl is not None else [(X, x[0])]
    if n == 2:
        if ctrl is None:
            return [(TOF, x[0], x[0], x[1])] if False else [(CN, x[0], x[1]), (X, x[0])]
        return [(TOF, ctrl, x[0], x[1]), (CN, ctrl, x[0])]
    k = n // 2 + 1                      # |L| = k >= |H| + 1
    xL, xH = list(x[:k]), list(x[k:])
    toggle = carry(xL, 1, g, xH + [], ctrl)
    part = add_carry_bit(xH, g, toggle, xL)
    return part + increment_1anc(xL, g, ctrl)
