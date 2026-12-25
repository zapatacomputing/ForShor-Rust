"""The quotient-stream modular-multiplication round (ForShor ``Shor.AF.Quotient``).

Re-implemented from the specification and from the *statements* of the Lean library
(``Implementation/AF/Quotient/{Ops,Census,Statement}.lean``); no Rust, bench or
submissions code is reused.  Steps 3 and 4 are run on every basis state at small
widths and compared with their specs; the Toffoli counts are measured from the gate
list and compared with an independently derived closed form.
"""

from __future__ import annotations

from functools import lru_cache

from .dirty import (X, CN, TOF, run, ntof, inv, write, to_nat, at,
                    mcx, all_x, carry, ge_const, offset)


def index_width(m):
    return (m.bit_length() - 1 if m > 0 else 0) + 1      # Nat.log2 m + 1


def rotated(data, j):
    d = len(data)
    shift = (j + 1) % d
    return data if shift == 0 else data[d - shift:] + data[:d - shift]


def _low_bit(code):
    for j in range(code.bit_length() if code else 1):
        if (code >> j) & 1:
            return j
    return 0


def first_diff(idx, greater, wbit, qbit, code, dirty):
    pivot = _low_bit(code)
    ix = list(enumerate(idx))
    turn = [(CN, at(idx, pivot), q) for p, q in ix if p != pivot and ((code >> p) & 1)]
    mismatch = (CN, qbit, wbit)
    install = all_x([(wbit, True)] + [(q, False) for p, q in ix if p != pivot],
                    at(idx, pivot), dirty)
    mark = all_x([(wbit, True)] + [(q, bool((code >> p) & 1)) for p, q in ix], greater, dirty)
    return [mismatch] + turn + install + turn + [mismatch] + mark


def visit(N, data, work, idx, greater, j):
    m = len(work)
    rot = rotated(data, j)
    half = (N + 1) // 2
    wbit = work[m - 1 - j]
    pool = [q for q in work if q != wbit]
    hi, q = rot[1:], rot[0]
    neg_half = ((1 << len(hi)) - half % (1 << len(hi))) % (1 << len(hi))
    return (ge_const(hi, half, q, pool, None)
            + offset(hi, neg_half, at(pool, 0), pool[1:], q)
            + first_diff(idx, greater, wbit, q, j + 1, pool))


def step3(N, data, work, flag):
    d = len(data)
    return (ge_const(data, N, flag, work, None)
            + offset(data, ((1 << d) - N % (1 << d)) % (1 << d), at(work, 0), work[1:], flag))


def step4(N, data, work, flag, valid, greater, idx):
    m = len(work)
    vops = ge_const(data, N, valid, work, None) + [(X, valid)]
    visits = [visit(N, data, work, idx, greater, j) for j in range(m)]
    flat = [g for v in visits for g in v]
    unflat = [g for v in reversed(visits) for g in inv(v)]
    return vops + flat + [(TOF, valid, greater, flag)] + unflat + inv(vops)


# ------------------------------------------------------------------ the specs

def step3_spec(N, data, flag, b):
    d = len(data)
    f = b.get(flag, False) ^ (N <= to_nat(data, b))
    s = dict(b)
    s[flag] = f
    if f:
        s = write(data, (to_nat(data, b) + ((1 << d) - N % (1 << d))) % (1 << d), s)
    return s


def step4_spec(N, data, work, flag, b):
    s = dict(b)
    s[flag] = b.get(flag, False) ^ (to_nat(data, b) * (1 << len(work)) < N * to_nat(work, b))
    return s


# ------------------------------------------------------------------ census

def c_mcx(k):
    return 4 * (k - 2) if k > 2 else (1 if k == 2 else 0)


def c_ctrl_tof(c):
    return c_mcx(3) if c else 1


def c_chain(i, k0):
    return 2 * (i - 1 if i >= 1 else 0) + (1 if k0 else 0)


def c_carry(n, k, c):
    if n == 0:
        return 0
    k %= 1 << n
    k0, ktop = bool(k & 1), bool((k >> (n - 1)) & 1)
    if n == 1:
        return 1 if (c and k0) else 0
    pre = 1 if (c and ktop) else 0
    if n == 2:
        return pre + (c_ctrl_tof(c) if k0 else 0)
    return pre + 2 * c_ctrl_tof(c) + 2 * c_chain(n - 2, k0)


def c_ge(n, C, c=False):
    return 0 if (C == 0 or (1 << n) <= C) else c_carry(n, (1 << n) - C, c)


def c_takahashi(n):
    return 0 if n <= 1 else 2 * n - 2


def c_increment(n):
    return 0 if n <= 1 else 2 * c_takahashi(n)


@lru_cache(maxsize=None)
def c_offset(n, c, controlled):
    c = c % (1 << n) if n else 0
    if c == 0 or n <= 1:
        return 0
    L = (n + 1) // 2
    cL, cH = c % (1 << L), c >> L
    t = (2 * c_carry(L, cL, controlled) + 2 * c_increment(n - L + 1)) if cL else 0
    return t + c_offset(L, cL, controlled) + c_offset(n - L, cH, controlled)


def neg_mod(n, c):
    return ((1 << n) - c % (1 << n)) % (1 << n)


def c_visit(N, d, m):
    ib = index_width(m)
    half = (N + 1) // 2
    return (c_ge(d - 1, half, False) + c_offset(d - 1, neg_mod(d - 1, half), True)
            + c_mcx(ib) + c_mcx(ib + 1))


def c_step3(N, d):
    return c_ge(d, N, False) + c_offset(d, neg_mod(d, N), True)


def c_step4(N, d, m):
    return 2 * c_ge(d, N, False) + 2 * m * c_visit(N, d, m) + 1


def c_carry_ub(n, c):
    cc = 1 if c else 0
    if n == 0:
        return 0
    if n == 1:
        return cc
    if n == 2:
        return cc + c_ctrl_tof(c)
    return cc + 2 * c_ctrl_tof(c) + 2 * c_chain(n - 2, True)


@lru_cache(maxsize=None)
def c_offset_ub(n, c):
    if n <= 1:
        return 0
    L = (n + 1) // 2
    return 2 * c_carry_ub(L, c) + 2 * c_increment(n - L + 1) + c_offset_ub(L, c) + c_offset_ub(n - L, c)


def c_visit_ub(d, m):
    ib = index_width(m)
    return c_carry_ub(d - 1, False) + c_offset_ub(d - 1, True) + c_mcx(ib) + c_mcx(ib + 1)


def c_step3_ub(d):
    return c_carry_ub(d, False) + c_offset_ub(d, True)


def c_step4_ub(d, m):
    return 2 * c_carry_ub(d, False) + 2 * m * c_visit_ub(d, m) + 1


def round_toffoli_ub(n, work):
    """Toffoli per round of the verified scratch-free Steps 3+4 (modulus-free bound)."""
    d = n + 1
    return c_step3_ub(d) + c_step4_ub(d, work)


def clean_peak(work):
    """valid, greater and the index register: the construction's persistent clean qubits."""
    return 2 + index_width(work)
