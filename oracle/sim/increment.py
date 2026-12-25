"""Gidney's n-bit increment with ONE borrowed ancilla, as an explicit X / CNOT / Toffoli list.

Source: Craig Gidney, "Constructing Large Increment Gates" (2015,
https://algassert.com/circuits/2015/06/12/Constructing-Large-Increment-Gates.html) and its
companion "Constructing Large Controlled Nots" (Barenco et al. 1995, Lemmas 7.2 and 7.3 for the
multi-controlled NOT on borrowed bits).  The construction is transcribed from the posts' text and
checked here by execution, never taken on trust.

* ``mcx``: a k-controlled NOT.  With at least k-2 borrowed bits, Barenco's ladder (4(k-2)
  Toffoli); with fewer, the controls are split in two around one borrowed bit (four smaller MCX).
* ``inc_borrowed``: an m-bit increment given m borrowed bits g (m-1 of them) and c (one).  Two
  Cuccaro subtractions of g and c, with g complemented in between, and the target complemented
  under c before and after, add exactly 1 for either value of c; g and c come back unchanged.
* ``inc``: an m-bit increment with fewer borrowed bits.  The target splits into a low half L and a
  high half H.  Under the borrowed bit a, H is incremented, then decremented, with a toggle of a and
  H whenever L is all ones in between, so H gains 1 exactly when L is all ones; then L is
  incremented with H and a lent to it as borrowed bits.

Every wire other than the one ancilla is a register bit: the circuit uses ``n + 1`` qubits.  The
ancilla may hold any state, so a clean qubit is a valid (special) case.  Gate counts are read off
the generated list.
"""

from __future__ import annotations

from functools import lru_cache

# ("x", t) | ("cx", c, t) | ("ccx", a, b, t)  -- the same tags as rsim
X, CX, CCX = "x", "cx", "ccx"


def mcx(g, controls, target, borrow):
    """``target ^= AND(controls)`` using ``borrow`` as dirty bits, each restored."""
    k = len(controls)
    assert target not in controls and not (set(borrow) & (set(controls) | {target}))
    if k == 0:
        g.append((X, target))
    elif k == 1:
        g.append((CX, controls[0], target))
    elif k == 2:
        g.append((CCX, controls[0], controls[1], target))
    elif len(borrow) >= k - 2:
        c, a = list(controls), list(borrow[: k - 2])

        def up():
            for i in range(1, k - 2):
                g.append((CCX, c[i + 1], a[i - 1], a[i]))

        def down():
            for i in range(k - 3, 0, -1):
                g.append((CCX, c[i + 1], a[i - 1], a[i]))

        for _ in range(2):
            g.append((CCX, c[k - 1], a[k - 3], target))
            down()
            g.append((CCX, c[0], c[1], a[0]))
            up()
    else:
        assert borrow, "a wide MCX needs one borrowed bit"
        a, rest = borrow[0], list(borrow[1:])
        m = (k + 1) // 2
        c1, c2 = list(controls[:m]), list(controls[m:])
        for _ in range(2):
            mcx(g, c1, a, c2 + [target] + rest)
            mcx(g, c2 + [a], target, c1 + rest)


def cuccaro_add(g, c, a, b):
    """``b <- b + a + c`` mod 2^len(b), with len(a) == len(b) - 1; a and c restored (Cuccaro 2004)."""
    n = len(a)
    assert len(b) == n + 1
    chain = [c] + list(a)
    for i in range(n):
        x, y, z = chain[i], b[i], a[i]
        g += [(CX, z, y), (CX, z, x), (CCX, x, y, z)]
    g.append((CX, a[n - 1], b[n]))
    for i in reversed(range(n)):
        x, y, z = chain[i], b[i], a[i]
        g += [(CCX, x, y, z), (CX, z, x), (CX, x, y)]


def cuccaro_sub(g, c, a, b):
    """``b <- b - a - c``: the adder reversed (every gate is self-inverse)."""
    tmp = []
    cuccaro_add(tmp, c, a, b)
    g.extend(reversed(tmp))


def inc_borrowed(g, v, borrow):
    m = len(v)
    assert len(borrow) >= m
    gg, c = list(borrow[: m - 1]), borrow[m - 1]
    g += [(CX, c, t) for t in v]
    cuccaro_sub(g, c, gg, v)
    g += [(X, w) for w in gg]
    cuccaro_sub(g, c, gg, v)
    g += [(X, w) for w in gg]
    g.append((X, v[m - 1]))
    g += [(CX, c, t) for t in v]


def inc(g, v, borrow):
    """``v += 1`` mod 2^len(v) with the dirty bits ``borrow`` (one suffices once len(v) > 3)."""
    m = len(v)
    assert not (set(v) & set(borrow))
    if m <= 3:
        for i in range(m - 1, -1, -1):
            mcx(g, list(v[:i]), v[i], borrow)
        return
    if len(borrow) >= m:
        inc_borrowed(g, v, borrow)
        return
    if len(borrow) >= m - 1:
        mcx(g, list(v[: m - 1]), v[m - 1], borrow)
        inc(g, v[: m - 1], list(borrow) + [v[m - 1]])
        return
    assert borrow, "an increment wider than 3 bits needs one borrowed bit"
    a, rest = borrow[0], list(borrow[1:])
    h = (m - 1) // 2
    low, high = list(v[: m - h]), list(v[m - h:])

    def cinc():
        inc(g, [a] + high, low + rest)
        g.append((X, a))

    def toggle():
        g.extend((CX, a, t) for t in high)
        mcx(g, low, a, high + rest)
        g.extend((CX, a, t) for t in high)

    cinc()
    toggle()
    g.extend((X, t) for t in high)
    cinc()
    g.extend((X, t) for t in high)
    toggle()
    inc(g, low, high + [a] + rest)


@lru_cache(maxsize=None)
def increment_ops(n):
    """The n-bit increment on wires 0..n-1 (LSB first), borrowed ancilla on wire n."""
    g = []
    inc(g, list(range(n)), [n])
    return tuple(g)


@lru_cache(maxsize=None)
def negation_ops(n):
    """``x -> -x mod 2^n``: n NOTs (complement), then the increment."""
    return tuple((X, i) for i in range(n)) + increment_ops(n)


def uses_ancilla(n):
    return any(n in op[1:] for op in increment_ops(n))


def gate_counts(ops):
    out = {"x": 0, "cnot": 0, "toffoli": 0}
    key = {X: "x", CX: "cnot", CCX: "toffoli"}
    for op in ops:
        out[key[op[0]]] += 1
    return out


def simulate(ops, n, xs, ancillas):
    """Bit-sliced execution on many vectors at once.  Returns (register values, ancilla values)."""
    B = len(xs)
    mask = (1 << B) - 1
    s = [0] * (n + 1)
    for j, (x, a) in enumerate(zip(xs, ancillas)):
        for i in range(n):
            s[i] |= ((x >> i) & 1) << j
        s[n] |= (a & 1) << j
    for op in ops:
        if op[0] == X:
            s[op[1]] ^= mask
        elif op[0] == CX:
            s[op[2]] ^= s[op[1]]
        else:
            s[op[3]] ^= s[op[1]] & s[op[2]]
    regs = [sum(((s[i] >> j) & 1) << i for i in range(n)) for j in range(B)]
    anc = [(s[n] >> j) & 1 for j in range(B)]
    return regs, anc
