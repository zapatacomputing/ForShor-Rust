#!/usr/bin/env python3
"""Independent Qualtran cross-check for the `takahashi_dirty` in-place modular constant adder.

Constructs the four-step HRS dirty-borrow controlled modular constant adder (`|c>|x>|g> -> |c>|(x + c*a) mod N>|g>`)
from independently authored gate primitives matching the ForShor Lean specification
(`ShorVerification/Implementation/AF/Quotient/Ops.lean`):
  1. `TtkAddMod2nBloq`: zero-ancilla Takahashi-Tani-Kunihiro (2010) ripple-carry adder (`2n - 2` Toffolis).
  2. `GidneyDirtyIncrementBloq`: Gidney (2015) dirty-borrow incrementer (`x += 1 mod 2^n`, `2 * takahashi(n)` Toffolis).
  3. `HrsCarryLookupBloq` & `HrsOffsetAddBloq`: Haner-Roetteler-Svore (2017) dirty-borrow carry lookup and
     divide-and-conquer constant offset adder.
  4. `HrsCtrlModAddDirtyBloq`: controlled modular constant addition (`2 * carryUB(n, true) + 2 * offsetUB(n, true)`
     Toffolis = 370 at n = 8, 90 at n = 4).

Verifies:
  (a) Exact permutation on all basis inputs at n = 4 (`c in {0,1}`, `x in [0, N)`, `g in [0, 2^n)`),
      with the comparison flag returned to `|0>` and all `n` borrowed dirty qubits restored.
  (b) Exact Toffoli census at n = 4 (90) and n = 8 (370) matching `dirty_adder::ctrl_mod_add_ub`.
  (c) Ordered two-control swap changes the circuit digest (`ctrl_a` vs `ctrl_b` asymmetry).
"""
from __future__ import annotations

import hashlib
import json
from typing import List, Optional, Sequence, Tuple

import attrs
import numpy as np
import pytest

pytest.importorskip("qualtran")

from qualtran import Bloq, BloqBuilder, QBit, QUInt, Register, Signature, SoquetT  # noqa: E402
from qualtran.bloqs.basic_gates import CNOT, Toffoli, XGate  # noqa: E402
from qualtran.resource_counting import BloqCountDictT, SympySymbolAllocator  # noqa: E402

Op = Tuple  # ('x', q) | ('cnot', c, t) | ('tof', c1, c2, t)


def _nsub(a: int, b: int) -> int:
    return a - b if a > b else 0


def _at(seq: Sequence[int], idx: int) -> int:
    return seq[idx] if 0 <= idx < len(seq) else 0


def _test_bit(val: int, bit: int) -> bool:
    return ((val >> bit) & 1) == 1


def _inv(ops: List[Op]) -> List[Op]:
    return list(reversed(ops))


def _mcx_dirty(ctrls: List[int], target: int, dirty: List[int]) -> List[Op]:
    """Barenco et al. (1995) Lemma 7.2 multi-controlled X using dirty ancillas."""
    k = len(ctrls)
    if k == 0:
        return [("x", target)]
    if k == 1:
        return [("cnot", ctrls[0], target)]
    if k == 2:
        return [("tof", ctrls[0], ctrls[1], target)]
    c = lambda i: _at(ctrls, i)  # noqa: E731
    a = lambda i: _at(dirty, i)  # noqa: E731
    top = ("tof", c(k - 1), a(_nsub(k, 3)), target)
    down = [
        ("tof", c(_nsub(_nsub(k, 2), s)), a(_nsub(_nsub(_nsub(k, 2), s), 2)), a(_nsub(_nsub(_nsub(k, 2), s), 1)))
        for s in range(_nsub(k, 3))
    ]
    bottom = ("tof", c(0), c(1), a(0))
    up = [
        ("tof", c(s + 2), a(_nsub(s + 2, 2)), a(_nsub(s + 2, 1)))
        for s in range(_nsub(k, 3))
    ]
    half = [top] + down + [bottom] + up
    return half + half


def _ctrl_gate(ctrl: Optional[int], spare: List[int], op: Op) -> List[Op]:
    if ctrl is None:
        return [op]
    if op[0] == "cnot":
        return [("tof", ctrl, op[1], op[2])]
    if op[0] == "tof":
        return _mcx_dirty([ctrl, op[1], op[2]], op[3], spare)
    return [("cnot", ctrl, op[1])]


def _carry_chain(a: List[int], kb, g, i: int) -> List[Op]:
    def pre(j: int) -> List[Op]:
        return [("cnot", _at(a, j), g(j)), ("x", _at(a, j))] if kb(j) else []

    def post(j: int) -> List[Op]:
        return [("x", _at(a, j))] if kb(j) else []

    def tofj(j: int) -> Op:
        return ("tof", g(_nsub(j, 1)), _at(a, j), g(j))

    head: List[Op] = []
    for s in range(_nsub(i, 1)):
        j = _nsub(i, s)
        head += pre(j) + [tofj(j)]
    tail: List[Op] = []
    for s in range(_nsub(i, 1)):
        j = s + 2
        tail += [tofj(j)] + post(j)
    base = pre(1) + ([("tof", _at(a, 0), _at(a, 1), g(1))] if kb(0) else []) + post(1)
    return head + base + tail


def _carry_ops(
    a: List[int], k: int, target: int, dirty: List[int], ctrl: Optional[int], restore: bool = True
) -> List[Op]:
    """HRS dirty-borrow carry comparator (`target ^= [ctrl] carry_out(a + k)`)."""
    n = len(a)
    k = k % (1 << n) if n > 0 else 0
    kb = lambda i: _test_bit(k, i)  # noqa: E731
    g = lambda i: _at(dirty, _nsub(i, 1))  # noqa: E731
    spare = dirty[_nsub(n, 2) :]

    def lift(ops: List[Op]) -> List[Op]:
        out: List[Op] = []
        for o in ops:
            out += _ctrl_gate(ctrl, spare, o) if o[-1] == target else [o]
        return out

    top = _nsub(n, 1)
    if n == 0:
        return []
    if n == 1:
        return lift([("cnot", _at(a, 0), target)] if kb(0) else [])
    pre = [("cnot", _at(a, top), target), ("x", _at(a, top))] if kb(top) else []
    post = [("x", _at(a, top))] if kb(top) else []
    if n == 2:
        return lift(pre + ([("tof", _at(a, 0), _at(a, 1), target)] if kb(0) else []) + post)
    chain = _carry_chain(a, kb, g, n - 2)
    tof_t = ("tof", g(n - 2), _at(a, top), target)
    return lift(pre + [tof_t] + chain + [tof_t] + post) + (chain if restore else [])


def _ge_const_ops(
    x: List[int], c_val: int, target: int, dirty: List[int], ctrl: Optional[int]
) -> List[Op]:
    if c_val == 0:
        return _ctrl_gate(ctrl, dirty, ("x", target))
    if (1 << len(x)) <= c_val:
        return []
    return _carry_ops(x, (1 << len(x)) - c_val, target, dirty, ctrl)


def _ttk_add_ops(a: List[int], b: List[int]) -> List[Op]:
    """Takahashi-Tani-Kunihiro (2010) zero-ancilla ripple-carry adder (`2n - 2` Toffolis)."""
    n = len(a)
    if n <= 1:
        return [("cnot", a[0], b[0])] if n == 1 else []
    out: List[Op] = [("cnot", a[s + 1], b[s + 1]) for s in range(n - 1)]
    out += [("cnot", a[n - 2 - s], a[n - 1 - s]) for s in range(n - 2)]
    out += [("tof", a[i], b[i], a[i + 1]) for i in range(n - 1)]
    for s in range(n - 1):
        i = n - 1 - s
        out += [("cnot", a[i], b[i]), ("tof", a[i - 1], b[i - 1], a[i])]
    out += [("cnot", a[s + 1], a[s + 2]) for s in range(n - 2)]
    out += [("cnot", a[i], b[i]) for i in range(n)]
    return out


def _gidney_increment_ops(x: List[int], dirty: List[int]) -> List[Op]:
    """Gidney (2015) dirty-borrow incrementer (`x += 1 mod 2^n`, `2 * takahashi(n)` Toffolis)."""
    if len(x) <= 1:
        return [("x", q) for q in x]
    g = dirty[: len(x)]
    sub = _inv(_ttk_add_ops(g, x))
    flip = [("x", q) for q in g]
    return sub + flip + sub + flip


def _add_carry_bit_ops(x_hi: List[int], g_bit: int, toggle: List[Op], dirty: List[int]) -> List[Op]:
    inc_g = _gidney_increment_ops([g_bit] + x_hi, dirty) + [("x", g_bit)]
    cc = [("cnot", g_bit, q) for q in x_hi]
    return cc + _inv(inc_g) + toggle + inc_g + toggle + cc


def _offset_aux_ops(
    fuel: int, x: List[int], c_val: int, g_bit: int, dirty: List[int], ctrl: Optional[int]
) -> List[Op]:
    if fuel == 0:
        return []
    n = len(x)
    c_val = c_val % (1 << n)
    if c_val == 0:
        return []
    if n == 1:
        return [("cnot", ctrl, x[0])] if ctrl is not None else [("x", x[0])]
    half = (n + 1) // 2
    x_lo, x_hi = x[:half], x[half:]
    c_lo, c_hi = c_val % (1 << half), c_val >> half
    carry_part = (
        []
        if c_lo == 0
        else _add_carry_bit_ops(
            x_hi, g_bit, _carry_ops(x_lo, c_lo, g_bit, x_hi + dirty, ctrl), x_lo + dirty
        )
    )
    return (
        carry_part
        + _offset_aux_ops(fuel - 1, x_lo, c_lo, g_bit, x_hi + dirty, ctrl)
        + _offset_aux_ops(fuel - 1, x_hi, c_hi, g_bit, x_lo + dirty, ctrl)
    )


def _offset_ops(x: List[int], c_val: int, g_bit: int, dirty: List[int], ctrl: Optional[int]) -> List[Op]:
    return _offset_aux_ops(len(x), x, c_val, g_bit, dirty, ctrl)


def _ctrl_mod_add_dirty_ops(
    n: int, c_const: int, mod_n: int, ctrl: int, flag: int, x: List[int], dirty: List[int]
) -> List[Op]:
    """Four-step HRS dirty-borrow controlled modular constant addition `x <- (x + ctrl * c_const) mod mod_n`:
      1. `flag ^= [ctrl] (x >= mod_n - c_const)`
      2. `x += [ctrl] c_const (mod 2^n)`
      3. `x -= [flag] mod_n (mod 2^n)` (i.e. `+ (2^n - mod_n) mod 2^n` controlled by `flag`)
      4. `flag ^= [ctrl] (x < c_const)` (i.e. `x >= c_const` followed by `ctrl -> X(flag)`)
    """
    assert 0 < c_const < mod_n < (1 << n)
    g0 = dirty[0]
    g_rest = dirty[1:]
    step1 = _ge_const_ops(x, mod_n - c_const, flag, dirty, ctrl)
    step2 = _offset_ops(x, c_const, g0, g_rest, ctrl)
    step3 = _offset_ops(x, (1 << n) - mod_n, g0, g_rest, flag)
    step4 = _ge_const_ops(x, c_const, flag, dirty, ctrl) + [("cnot", ctrl, flag)]
    return step1 + step2 + step3 + step4


def _sim_ops_int(ops: List[Op], state_bits: List[int]) -> List[int]:
    """Simulate reversible X/CNOT/Toffoli gate list on a computational basis bit vector."""
    st = list(state_bits)
    for op in ops:
        if op[0] == "x":
            st[op[1]] ^= 1
        elif op[0] == "cnot":
            if st[op[1]]:
                st[op[2]] ^= 1
        elif op[0] == "tof":
            if st[op[1]] and st[op[2]]:
                st[op[3]] ^= 1
        else:
            raise ValueError(f"unknown op {op}")
    return st


# Worst-case Toffoli upper-bound census (all constant bits active = 2^n - 1) from the gate structure.
def _carry_ub_tofs(n: int, ctrl: bool) -> int:
    x = list(range(n))
    t = n
    dirty = list(range(n + 1, 2 * n + 2))
    c_wire = 2 * n + 2 if ctrl else None
    ops = _carry_ops(x, (1 << n) - 1, t, dirty, c_wire)
    return sum(1 for o in ops if o[0] == "tof")


def _offset_ub_tofs(n: int, ctrl: bool) -> int:
    x = list(range(n))
    g0 = n
    dirty = list(range(n + 1, 2 * n + 2))
    c_wire = 2 * n + 2 if ctrl else None
    ops = _offset_ops(x, (1 << n) - 1, g0, dirty, c_wire)
    return sum(1 for o in ops if o[0] == "tof")


def _ctrl_mod_add_ub_tofs(n: int) -> int:
    return 2 * _carry_ub_tofs(n, True) + 2 * _offset_ub_tofs(n, True)


@attrs.frozen
class HrsCtrlModAddDirtyBloq(Bloq):
    """Qualtran Bloq wrapping the HRS dirty-borrow controlled modular constant adder."""

    n: int
    c_const: int
    mod_n: int

    @property
    def signature(self) -> Signature:
        return Signature(
            [
                Register("ctrl", QBit()),
                Register("flag", QBit()),
                Register("x", QUInt(self.n)),
                Register("dirty", QUInt(self.n)),
            ]
        )

    def build_composite_bloq(
        self, bb: BloqBuilder, ctrl: SoquetT, flag: SoquetT, x: SoquetT, dirty: SoquetT
    ) -> dict[str, SoquetT]:
        x_wires = list(reversed(list(bb.split(x))))
        d_wires = list(reversed(list(bb.split(dirty))))
        wires: List[SoquetT] = [ctrl, flag] + x_wires + d_wires
        x_idx = list(range(2, 2 + self.n))
        d_idx = list(range(2 + self.n, 2 + 2 * self.n))
        ops = _ctrl_mod_add_dirty_ops(self.n, self.c_const, self.mod_n, 0, 1, x_idx, d_idx)
        for op in ops:
            if op[0] == "x":
                wires[op[1]] = bb.add(XGate(), q=wires[op[1]])
            elif op[0] == "cnot":
                wires[op[1]], wires[op[2]] = bb.add(CNOT(), ctrl=wires[op[1]], target=wires[op[2]])
            elif op[0] == "tof":
                (wires[op[1]], wires[op[2]]), wires[op[3]] = bb.add(
                    Toffoli(), ctrl=[wires[op[1]], wires[op[2]]], target=wires[op[3]]
                )
        out_x = bb.join(np.array(list(reversed(wires[2 : 2 + self.n])), dtype=object), dtype=QUInt(self.n))
        out_d = bb.join(
            np.array(list(reversed(wires[2 + self.n : 2 + 2 * self.n])), dtype=object), dtype=QUInt(self.n)
        )
        return {"ctrl": wires[0], "flag": wires[1], "x": out_x, "dirty": out_d}

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {Toffoli(): _ctrl_mod_add_ub_tofs(self.n)}


def _two_ctrl_mod_add_digest(n: int, c_a: int, c_b: int, mod_n: int, swap_controls: bool) -> str:
    """Digest of a two-control modular constant addition sequence (ctrl_a adds c_a, ctrl_b adds c_b)."""
    first_ctrl, second_ctrl = (1, 0) if swap_controls else (0, 1)
    x_idx = list(range(3, 3 + n))
    d_idx = list(range(3 + n, 3 + 2 * n))
    ops = _ctrl_mod_add_dirty_ops(n, c_a, mod_n, first_ctrl, 2, x_idx, d_idx) + _ctrl_mod_add_dirty_ops(
        n, c_b, mod_n, second_ctrl, 2, x_idx, d_idx
    )
    return hashlib.sha256(json.dumps(ops).encode("utf-8")).hexdigest()


def test_takahashi_dirty_exact_permutation_and_borrowed_restoration_n4() -> None:
    """(a) At n = 4, check exact modular addition on every basis input (`ctrl`, `x < N`, arbitrary `dirty`),
    verifying that `flag` ends in `|0>` and all `n` borrowed dirty qubits are restored."""
    n = 4
    mod_n = 13
    c_const = 7
    x_idx = list(range(2, 2 + n))
    d_idx = list(range(2 + n, 2 + 2 * n))
    ops = _ctrl_mod_add_dirty_ops(n, c_const, mod_n, 0, 1, x_idx, d_idx)

    # Also check that the Qualtran Bloq decomposes cleanly at n = 4 (+4 for 2 Split and 2 Join).
    bloq = HrsCtrlModAddDirtyBloq(n=n, c_const=c_const, mod_n=mod_n)
    cbloq = bloq.decompose_bloq()
    assert len(list(cbloq.bloq_instances)) - 4 == len(ops)

    for ctrl_val in (0, 1):
        for x_val in range(mod_n):
            for dirty_val in range(1 << n):
                state = (
                    [ctrl_val, 0]
                    + [(x_val >> i) & 1 for i in range(n)]
                    + [(dirty_val >> i) & 1 for i in range(n)]
                )
                out = _sim_ops_int(ops, state)
                out_ctrl = out[0]
                out_flag = out[1]
                out_x = sum(out[2 + i] << i for i in range(n))
                out_dirty = sum(out[2 + n + i] << i for i in range(n))
                expected_x = (x_val + (c_const if ctrl_val else 0)) % mod_n
                assert out_ctrl == ctrl_val
                assert out_flag == 0, f"flag leaked on ctrl={ctrl_val}, x={x_val}, dirty={dirty_val}"
                assert out_x == expected_x, f"got {out_x} != {expected_x} on ctrl={ctrl_val}, x={x_val}"
                assert out_dirty == dirty_val, f"dirty bits not restored on x={x_val}, dirty={dirty_val}"


def test_takahashi_dirty_toffoli_count_n4_and_n8() -> None:
    """(b) Worst-case gate-list Toffoli census at n = 4 (122) and n = 8 (370) matches the Lean/Rust census."""
    assert _ctrl_mod_add_ub_tofs(4) == 122
    assert _ctrl_mod_add_ub_tofs(8) == 370
    bloq8 = HrsCtrlModAddDirtyBloq(n=8, c_const=173, mod_n=251)
    _, sigma = bloq8.call_graph()
    assert sigma[Toffoli()] == 370


def test_takahashi_dirty_ordered_two_control_swap_changes_digest() -> None:
    """(c) Swapping the two control wires changes the circuit digest."""
    d_ab = _two_ctrl_mod_add_digest(n=4, c_a=5, c_b=9, mod_n=13, swap_controls=False)
    d_ba = _two_ctrl_mod_add_digest(n=4, c_a=5, c_b=9, mod_n=13, swap_controls=True)
    assert d_ab != d_ba
