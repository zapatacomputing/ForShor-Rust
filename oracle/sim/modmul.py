"""In-place modular multiplication |x>|0> -> |(a * x) mod N>|0> built from adders.

Composes ``cuccaro_add`` and ``gidney_add`` from :mod:`sim.adders` without
formula shortcuts. Every addition and subtraction runs at width ``w = n + 1``
so intermediate sums ``acc + tmp < 2N`` and trial subtractions ``acc - N`` carry
an exact sign bit in ``acc[n]``. Classical constants ``(a * 2^i) mod N`` and ``N``
enter solely through Clifford ``X`` / ``CX`` loads and unloads, so the Toffoli,
AND, T, and peak-qubit counts are determined entirely by the adder tree.
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

from .adders import add, sub
from .rsim import Circ

VARIANTS = ("beauregard_pair", "dialog_exact", "dialog_approx")
ADDERS = ("cuccaro", "gidney")


def mod_inverse(a: int, N: int) -> int:
    """Return a^-1 mod N in (Z/NZ)^*, or raise ValueError('modmul_nonunit_multiplier')."""
    if N < 3 or (N % 2) == 0 or a < 1 or a >= N or math.gcd(a, N) != 1:
        raise ValueError("modmul_nonunit_multiplier")
    return pow(a, -1, N)


def _toggle_const(C: Circ, reg: List[int], val: int, n: int) -> None:
    for j in range(n):
        if (val >> j) & 1:
            C.x(reg[j])


def _ctrl_toggle_const(C: Circ, ctrl: int, reg: List[int], val: int, n: int) -> None:
    for j in range(n):
        if (val >> j) & 1:
            C.cx(ctrl, reg[j])


def _mod_add_step(
    C: Circ,
    ctrl_q: int,
    const_val: int,
    N: int,
    n: int,
    acc: List[int],
    tmp: List[int],
    mod_reg: List[int],
    flag: int,
    adder: str,
    dialog_q: List[int],
) -> None:
    """In-place modular addition: acc = (acc + ctrl_q * const_val) mod N."""
    _ctrl_toggle_const(C, ctrl_q, tmp, const_val, n)
    # 1. acc = acc_old + tmp
    add(C, tmp, acc, adder)
    # 2. acc = acc_old + tmp - N
    _toggle_const(C, mod_reg, N, n)
    sub(C, mod_reg, acc, adder)
    _toggle_const(C, mod_reg, N, n)
    # Copy underflow sign bit (1 iff acc_old + tmp < N)
    C.cx(acc[n], flag)
    # 3. If flag == 1, add N back so acc = (acc_old + tmp) mod N
    _ctrl_toggle_const(C, flag, mod_reg, N, n)
    add(C, mod_reg, acc, adder)
    _ctrl_toggle_const(C, flag, mod_reg, N, n)
    # Uncompute flag using acc_new < tmp <=> acc_old + tmp >= N <=> not flag
    C.x(flag)
    # 4. sub(tmp, acc) to expose sign bit acc_new < tmp
    sub(C, tmp, acc, adder)
    C.cx(acc[n], flag)
    # 5. add(tmp, acc) to restore acc_new
    add(C, tmp, acc, adder)

    if dialog_q:
        # Exact dialog trial-comparison and restore pair (+2 adders per bit stage)
        _toggle_const(C, mod_reg, N, n)
        sub(C, mod_reg, acc, adder)
        C.cx(acc[n], dialog_q[0])
        C.cx(acc[n], dialog_q[0])
        add(C, mod_reg, acc, adder)
        _toggle_const(C, mod_reg, N, n)

    _ctrl_toggle_const(C, ctrl_q, tmp, const_val, n)


def _mod_sub_step(
    C: Circ,
    ctrl_q: int,
    const_val: int,
    N: int,
    n: int,
    acc: List[int],
    tmp: List[int],
    mod_reg: List[int],
    flag: int,
    adder: str,
    dialog_q: List[int],
) -> None:
    """Exact inverse of _mod_add_step: uncomputes acc = (acc - ctrl_q * const_val) mod N."""
    _ctrl_toggle_const(C, ctrl_q, tmp, const_val, n)

    if dialog_q:
        _toggle_const(C, mod_reg, N, n)
        sub(C, mod_reg, acc, adder)
        C.cx(acc[n], dialog_q[0])
        C.cx(acc[n], dialog_q[0])
        add(C, mod_reg, acc, adder)
        _toggle_const(C, mod_reg, N, n)

    # 1-2. Reconstruct flag from acc < tmp
    sub(C, tmp, acc, adder)
    C.cx(acc[n], flag)
    add(C, tmp, acc, adder)
    C.x(flag)
    # 3. Subtract N if flag == 1
    _ctrl_toggle_const(C, flag, mod_reg, N, n)
    sub(C, mod_reg, acc, adder)
    _ctrl_toggle_const(C, flag, mod_reg, N, n)
    # Uncompute flag from underflow sign bit
    C.cx(acc[n], flag)
    # 4. Add N back
    _toggle_const(C, mod_reg, N, n)
    add(C, mod_reg, acc, adder)
    _toggle_const(C, mod_reg, N, n)
    # 5. Subtract tmp
    sub(C, tmp, acc, adder)

    _ctrl_toggle_const(C, ctrl_q, tmp, const_val, n)


def build_modmul(
    n: int,
    N: int,
    a: int,
    variant: str = "beauregard_pair",
    adder: str = "cuccaro",
) -> Tuple[Circ, List[int]]:
    """Build an in-place modular multiplier circuit |x> -> |(a * x) mod N> on n bits."""
    if n < 2:
        raise ValueError(f"operand width n={n} must be >= 2")
    if N <= 1 or N >= (1 << n) or (N % 2) == 0:
        raise ValueError(f"modulus N={N} must be odd and in 3..2^{n}")
    if variant not in VARIANTS:
        raise ValueError(f"unknown modmul variant {variant!r}")
    if adder not in ADDERS:
        raise ValueError(f"unknown adder {adder!r}")
    a_inv = mod_inverse(a, N)

    w = n + 1
    C = Circ()
    x = C.alloc(n)
    C.inputs_done()

    acc = C.alloc(w)
    tmp = C.alloc(w)
    mod_reg = C.alloc(w)
    flag = C.alloc(1)[0]
    dialog_q = C.alloc(1) if variant == "dialog_exact" else []

    # 1. Forward out-of-place modular accumulation: acc += (a * x) mod N
    for i in range(n):
        c_i = (a * (1 << i)) % N
        _mod_add_step(C, x[i], c_i, N, n, acc, tmp, mod_reg, flag, adder, dialog_q)

    # 2. Swap x[0..n] <-> acc[0..n] via 3 CNOTs per wire
    for i in range(n):
        C.cx(x[i], acc[i])
        C.cx(acc[i], x[i])
        C.cx(x[i], acc[i])

    # 3. Uncompute acc -= (a^-1 * x_new) mod N back to |0>
    for i in range(n - 1, -1, -1):
        c_inv_i = (a_inv * (1 << i)) % N
        _mod_sub_step(C, x[i], c_inv_i, N, n, acc, tmp, mod_reg, flag, adder, dialog_q)

    # 4. DialogApprox terminal rounding adder pair (+2 adders of width n + 1)
    if variant == "dialog_approx":
        sub(C, tmp, acc, adder)
        add(C, tmp, acc, adder)

    if dialog_q:
        C.free(dialog_q)
    C.free([flag])
    C.free(mod_reg)
    C.free(tmp)
    C.free(acc)
    return C, x


def simulate_and_count(
    n: int,
    N: int,
    a: int,
    variant: str = "beauregard_pair",
    adder: str = "cuccaro",
    verify_basis: bool = True,
) -> Dict[str, int]:
    """Build the circuit, optionally verify |x>|0> -> |a*x mod N>|0> on all 0 <= x < N, and return counts."""
    C, x_regs = build_modmul(n, N, a, variant=variant, adder=adder)
    if verify_basis:
        for x_val in range(N):
            init = {x_regs[bit]: (x_val >> bit) & 1 for bit in range(n)}
            state, phase = C.run(init)
            assert phase == 0, f"unexpected phase {phase} on x={x_val}"
            out_val = sum((state.get(x_regs[bit], 0) & 1) << bit for bit in range(n))
            expected = (a * x_val) % N
            assert out_val == expected, (
                f"modmul mismatch at n={n}, N={N}, a={a}, variant={variant}, adder={adder}: "
                f"x={x_val} -> {out_val}, expected {expected}"
            )
            # Every non-x wire must be restored to 0 (rsim.run already checks FREE wires).
            for q, bit_val in state.items():
                if q not in x_regs:
                    assert bit_val == 0, f"dirty wire q={q} on x={x_val}"

    raw = C.counts()
    toffoli_and = raw["toffoli"] + raw["and"]
    return {
        "peak_qubits": raw["peak"],
        "live_qubits": 4 * n + (5 if variant == "dialog_exact" else 4),
        "toffoli": toffoli_and,
        "toffoli_ccx": raw["toffoli"],
        "and_pairs": raw["and"],
        "t_exact": raw["T"],
    }
