"""The catalytic `cma` leaf at the product's width and at the run's delta.

* On an ancilla-free (``shave``) product the cma leaf is the walk's catalytic
  register kick (AF-B2r) with the register cutoff ``mstar``: its kick sites
  are the walk's, so at any ``widths`` they equal the sites of the explicit
  ``kick_form: {"form": "b2r", "mstar": m}`` walk at the same cutoff, and its
  qubits are two operand registers of that width plus the gradient and its
  add's carries.
* The leaf's claim (``max_error``) is an absolute error, so it fixes the
  gradient whatever the delta. Its preparation is a share of the RUN's pool:
  ``prep = min(pool / 10, (pool - claim) / 2)`` with ``pool = delta / 2``,
  and the preparation T is that budget's. A delta whose pool holds the claim
  prices the leaf.

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_cma_width_and_run_delta.py -q
"""
import copy
import json
import os
import subprocess
import sys
from fractions import Fraction

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run([_bin(), "--clean"], input=json.dumps(req).encode(),
                       capture_output=True, timeout=1800)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _module(overflow, width=None):
    with open(os.path.join(FIX, "af_n2048.json")) as f:
        req = json.load(f)
    m = dict(copy.deepcopy(req["modules"][req["use"]["default"]]), overflow=overflow)
    if width is not None:
        m["widths"] = [width, width]
    return m


def _cma(max_error):
    return {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "cma",
                                     "max_error": max_error}}


def _req(board, request, submitted=None, delta=None):
    req = {"board": board, "request": request}
    if board == "full":
        req["experiment"] = True
    if submitted:
        req["submitted"] = submitted
    if delta:
        req["delta"] = delta
    return req


def _bill(reply):
    assert reply.get("ok") is True, (reply.get("reason"), reply.get("detail"))
    return reply["bill"]


def _fraction(text):
    if text == "0":
        return Fraction(0)
    if "/" in text:
        n, d = text.split("/")
        return Fraction(int(n), int(d))
    digits, exp = text.split("e-")
    return Fraction(int(digits), 10 ** int(exp))


# ----------------------------------------------------------------- width

@pytest.mark.parametrize("width", [128, 256])
def test_shave_cma_is_the_b2r_walk_at_the_products_width(width):
    request = _module("shave", width)
    cma = _bill(_run(_req("pp", request, _cma("1e-3"))))["attribution"]
    kick = _bill(_run(_req("pp", dict(request, kick_form={"form": "b2r", "mstar": cma["mstar"]}))))
    assert int(cma["sites"]) == int(kick["kick"]["sites"])
    full_width = _bill(_run(_req("pp", _module("shave"), _cma("1e-3"))))["attribution"]
    assert int(cma["sites"]) < int(full_width["sites"])


@pytest.mark.parametrize("width", [128, 256])
def test_shave_cma_qubits_are_the_products_registers(width):
    bill = _bill(_run(_req("pp", _module("shave", width), _cma("1e-3"))))
    a = bill["attribution"]
    assert bill["Q"] == 2 * width + a["gradient"] + a["carries"]


# ----------------------------------------------------------------- the run's delta

@pytest.mark.parametrize("board,overflow", [("pp", "grow"), ("pp", "shave"), ("full", "grow")])
@pytest.mark.parametrize("delta", ["3e-4", "1e-6"])
def test_cma_preparation_is_a_share_of_the_runs_pool(board, overflow, delta):
    claim = Fraction(1, 10 ** 7)
    request = _module(overflow)
    at_1e2 = _bill(_run(_req(board, request, _cma("1e-7"))))
    bill = _bill(_run(_req(board, request, _cma("1e-7"), delta)))
    pool = _fraction(delta) / 2
    prep = min(pool / 10, (pool - claim) / 2)
    a, b = bill["attribution"], bill["error_budget"]
    assert _fraction(a["prep_budget"]) == prep
    assert _fraction(b["reserved_before_rotations"]) == claim + prep
    assert _fraction(b["pool"]) == pool
    # The claim fixes the gradient: the circuit is the 1e-2 one; only its
    # preparation is re-derived (a finer budget, more T).
    assert a.get("gradient") == at_1e2["attribution"].get("gradient")
    assert bill["Q"] == at_1e2["Q"]
    assert a["prep_T"] > at_1e2["attribution"]["prep_T"]
    assert abs((bill["T"] - a["prep_T"]) - (at_1e2["T"] - at_1e2["attribution"]["prep_T"])) < 1e-2


def test_cma_claim_beyond_the_runs_pool_is_refused():
    reply = _run(_req("pp", _module("grow"), _cma("1e-3"), "3e-4"))
    assert reply["ok"] is False and reply["reason"] == "error_pool_exhausted"


# ----------------------------------------------------------------- the grow HRS-PP-hybrid's leaves

def _hybrid(submitted, delta=None):
    return _run(_req("full", _module("grow"), dict(submitted, submitted_comparator="HRS-PP-hybrid"), delta))


@pytest.mark.parametrize("delta", ["3e-4", "1e-6"])
@pytest.mark.parametrize("leaf", ["b2", "cma"])
def test_hybrid_leaf_preparation_is_a_share_of_the_runs_pool(leaf, delta):
    """The grow hybrid's catalytic-b2 primitive and cma leaf size their gradient
    preparation from the run's own pool, as on the other boards: a small delta
    prices them (their 1e-2 shares, carried to a smaller pool, would exhaust
    it), and the preparation is min(pool/10, (pool - claimed)/2)."""
    sub = ({"submitted_primitive": {"schema": "forshor.primitive-selection/v1", "scope": "pp",
                                    "backend": "catalytic-b2"}} if leaf == "b2" else _cma("1e-9"))
    bill = _bill(_hybrid(sub, delta))
    budget = bill["budget"]
    den = int(budget["denominator"])
    pool = _fraction(delta) / 2
    stated = budget["pool"]
    assert (Fraction(int(stated), den) if stated.isdigit() else _fraction(stated)) == pool
    claimed = sum(Fraction(int(budget[k]), den) for k in ("cut_units", "family_units", "phase_units")
                  if k in budget)
    if leaf == "cma":
        claimed += _fraction("1e-9")
    prep = Fraction(int(budget["prep_units"]), den)
    assert prep == min(pool / 10, (pool - claimed) / 2) or prep == 0
    total = sum(Fraction(int(budget[k]), den) for k in ("cut_units", "family_units", "phase_units", "prep_units",
                                                        "synthesis_units") if k in budget)
    assert total <= pool
    default = _bill(_hybrid(sub))
    assert bill["T"] > default["T"]


# ----------------------------------------------------------------- one law, one place

ROOT = os.path.dirname(os.path.dirname(HERE))
CRATES = os.path.join(ROOT, "crates")


def _rust_sources():
    for base, _dirs, files in os.walk(CRATES):
        for name in files:
            if name.endswith(".rs"):
                yield os.path.join(base, name)


def test_cma_rows_single_definition():
    """The row law is written once, in the verified kernel, and imported."""
    defs = []
    for path in _rust_sources():
        with open(path, encoding="utf-8") as f:
            text = f.read()
        for marker in ("fn cma_rows(", "fn ands_star(", "fn kick_tail("):
            if marker in text:
                defs.append((os.path.relpath(path, ROOT), marker))
    assert set(defs) == {
        ("crates/kernel/tariffs/src/lib.rs", "fn cma_rows("),
        ("crates/kernel/hrs_signed_leaf/src/lib.rs", "fn cma_rows("),
    }, defs


def board(name, **extra):
    """The published board template request (`pp_submission.json`)."""
    with open(os.path.join(FIX, f"{name}_n2048.json")) as f:
        request = json.load(f)
    request.update(extra)
    return request


def test_pp_cma_unchanged():
    """The PhaseProduct cma leaf reprices byte-identically to v1.1.0."""
    bill = _bill(_run(_req("pp", board("pp"), _cma("1e-3"))))
    assert bill["Q"] == 4328
    assert abs(bill["T"] - 13784869.285112761) < 1e-6


# ------------------------------------------------- the leaf on three operands

sys.path.insert(0, os.path.dirname(HERE))
from sim import cma as simcma  # noqa: E402


def cma_rows_law(W, G):
    """`tariffs::cma_rows`, the price of one leaf's rows."""
    tail = max(W - 4 + G % 2, 0)
    length = (tail + 1) // 2
    return (G // 2 + 1) * max(W - 2, 0) + length * (tail + 1 - length)


@pytest.mark.parametrize("W,G", [(4, 0), (5, 2), (6, 1), (8, 3)])
def test_cma_rows_is_the_worst_case_row_circuit(W, G):
    """The kernel's row law is the most ANDs any turn's rows can cost."""
    assert cma_rows_law(W, G) == simcma.worst_row_ands(W, G)


def _worst_rows(W, G):
    best = (-1, None)
    for K in range(1 << (W + G)):
        rows = [(j, d) for j, d in simcma.naf(K) if j - G < W]
        ands = simcma.row_ands(W, G, rows)
        if ands > best[0]:
            best = (ands, rows)
    return best[1]


LEAF_CASES = [
    # (operand widths, W, G): equal triples at w = 1..3, pairs, rectangles,
    # and a gradient wide enough (W - 2 > 2w + 1) that its carries set the peak.
    ((1, 1, 1), 5, 2), ((2, 2, 2), 5, 2), ((3, 3, 3), 5, 2),
    ((2, 2), 5, 2), ((3, 3), 5, 2),
    ((2, 3, 4), 5, 2), ((4, 2, 3), 5, 2),
    ((2, 2, 2), 8, 1), ((2, 2), 8, 1),
]


@pytest.mark.parametrize("widths,W,G", LEAF_CASES)
def test_ptp_cma_catalyst_restored(widths, W, G):
    """The cma leaf, two or three operands: the gradient comes back, and the counts are the law's.

    Exhaustive over every basis state of the operand registers and of the
    gradient's lower W - 1 wires (its top wire is the |-> qubit, never a basis
    value): the operands are restored, nothing leaks, no rotation is paid, and
    the gradient is advanced by exactly the rows' value -- the |-> wire's flip
    appearing as the phase it is, which is what leaves the gradient *state*
    unchanged. The rows are a worst-case turn's, the one the price charges.
    """
    from sim.rsim import bits, twos
    rows = _worst_rows(W, G)
    C, regs, cat, p = simcma.build_cma_leaf(widths, W, G, rows)
    total = sum(widths)
    for mask in range(1 << total):
        vals, m = [], mask
        for w in widths:
            vals.append(m & ((1 << w) - 1))
            m >>= w
        P = 1
        for v, w in zip(vals, widths):
            P *= twos(v, w)
        shift = simcma.row_value(P, W, G, rows)
        for low in range(1 << (W - 1)):
            init = {}
            for reg, v in zip(regs, vals):
                init.update(dict(zip(reg, bits(v, len(reg)))))
            init.update(dict(zip(cat, bits(low, W))))
            st, coef, sign = simcma.run(C.ops, init, start=C.input_mark)
            want = (low + shift) % (1 << W)
            assert sum(st[q] << i for i, q in enumerate(cat[:W - 1])) == want % (1 << (W - 1))
            assert sign == (want >> (W - 1)) & 1
            assert coef == 0, "a cma leaf pays no rotation"
            for reg, v in zip(regs, vals):
                assert sum(st[q] << i for i, q in enumerate(reg)) == v
            assert len(st) == total + W, "ancilla leaked"
    counts = C.counts()
    if len(widths) == 2:
        wx, wz = widths
        shell, products = 4 * wx * wz, wx + wz
    else:
        wx, wy, wz = widths
        shell, products = 4 * wx * wy + 4 * (wx + wy) * wz, (wx + wy) + (wx + wy + wz)
    # The price: the signed shell(s), plus four T a row AND.
    assert counts["and"] == shell + cma_rows_law(W, G)
    assert counts["T"] == 4 * shell + 4 * cma_rows_law(W, G)
    # `tariffs::cma_leaf_need`: the product registers live, and the wider of
    # the shell's row window with its carries and the gradient add's carries.
    assert counts["ancilla_peak"] == products + max(2 * wz + 1, W - 2)


@pytest.mark.parametrize("w", [1, 2, 3])
@pytest.mark.parametrize("adder", ["gidney", "cuccaro"])
def test_ptp_cma_wide_leaf_is_the_board_leaf(w, adder):
    """A leaf above `max_leaf_bits` keeps its rotations: it is the board's
    triple leaf, and it is charged that leaf's need (`triple_need`, 9w),
    the Gidney circuit's measured peak (an upper bound on Cuccaro's)."""
    from sim import leaves
    counts = leaves.check_leaf(leaves.build_triple_leaf, (w, w, w), adder=adder)
    assert counts["ancilla_peak"] <= 9 * w
    if adder == "gidney" and w >= 2:
        assert counts["ancilla_peak"] == 9 * w


def test_ptp_cma_leaf_prices():
    """The PhaseTripleProduct board prices the cma leaf, off its own gradient.

    The same leaf form, the same validator and the same row law as the
    PhaseProduct board, on a three-operand leaf: every leaf rotation becomes
    rows against one gradient, and the shell saving is the triple shell's.
    """
    bill = _bill(_run(_req("ptp", board("ptp"), _cma("1e-3"))))
    a = bill["attribution"]
    assert a["method"] == "cma" and a["rest_rotations"] == 0
    W, = (a["gradient"],)
    (w, count), = ((int(k), v) for k, v in a["catalytic"].items())
    guard, = a["guards"]
    # One pricer: the rows are `tariffs::cma_rows(W, G)` a leaf, four T each,
    # and the shell saving is the triple signed shell's (56w - 32 a leaf).
    assert a["row_T"] == 4 * cma_rows_law(W, guard) * count
    assert a["shell_saving_T"] == (56 * w - 32) * count
    # n = 2048 probe values for the newly priced cell.
    assert bill["Q"] == 7330
    assert abs(bill["T"] - 96902349.28511277) < 1e-6
    plain = _bill(_run(_req("ptp", board("ptp"))))
    assert bill["T"] < plain["T"]
    # The leaf's workspace is the triple signed shell's with the gradient
    # add's carries on top (`oracle/sim/cma.py` measures both), and the
    # gradient is disjoint from it: the board charges exactly that swap.
    product_hold = 9 * w
    cma_hold = 5 * w + max(2 * w + 1, W - 2)
    assert plain["Q"] - bill["Q"] == product_hold - cma_hold - W


def test_shave_ptp_cma_prices_as_b2r():
    """On an ancilla-free PhaseTripleProduct walk, the cma leaf prices as the
    walk's catalytic register kick (`b2r`) at the chosen cutoff `mstar`."""
    bill = _bill(_run(_req("ptp", board("ptp", overflow="shave"), _cma("1e-3"))))
    a = bill["attribution"]
    assert a["method"] == "cma" and a["overflow"] == "shave" and a["kick_form"] == "b2r"
    kick = _bill(
        _run(
            _req(
                "ptp",
                board("ptp", overflow="shave", kick_form={"form": "b2r", "mstar": a["mstar"]}),
            )
        )
    )
    assert int(a["sites"]) == int(kick["kick"]["sites"])
    assert int(a["reg_kicks"]) == int(kick["kick"]["reg_kicks"])
    assert bill["Q"] == 3 * 2048 + 1 + a["gradient"] + a["carries"]


@pytest.mark.parametrize("board_name", ["pp", "ptp"])
def test_cma_tiny_max_error_refused_like_pp(board_name):
    """One validator: a ceiling too fine to state is refused the same way."""
    reply = _run(_req(board_name, board(board_name), _cma("1e-300")))
    pp = _run(_req("pp", board("pp"), _cma("1e-300")))
    assert reply["ok"] is False
    assert reply["reason"] == pp["reason"] == "noncanonical_ceiling"
    assert reply.get("detail") == pp.get("detail")


@pytest.mark.parametrize("board_name", ["pp", "ptp"])
def test_cma_rest_without_cutoff_refused(board_name):
    leaf = {"schema": "forshor.phase-leaf/v1", "form": "cma",
            "max_error": "1e-3", "rest": "fallback"}
    reply = _run(_req(board_name, board(board_name), {"submitted_phase_leaf": leaf}))
    assert reply["ok"] is False
    assert reply["reason"] == "cma_rest_without_cutoff"


@pytest.mark.parametrize("board_name", ["pp", "ptp"])
def test_cma_zero_max_leaf_bits_refused(board_name):
    leaf = {"schema": "forshor.phase-leaf/v1", "form": "cma",
            "max_error": "1e-3", "max_leaf_bits": 0}
    reply = _run(_req(board_name, board(board_name), {"submitted_phase_leaf": leaf}))
    assert reply["ok"] is False
    assert reply["reason"] == "integer_range"


def test_ptp_cma_cutoff_keeps_the_board_leaf():
    """With `max_leaf_bits` below every leaf, every leaf keeps its rotations:
    no gradient, and the workspace is the board's own triple leaf's."""
    leaf = {"schema": "forshor.phase-leaf/v1", "form": "cma",
            "max_error": "1e-3", "max_leaf_bits": 8}
    bill = _bill(_run(_req("ptp", board("ptp"), {"submitted_phase_leaf": leaf})))
    a = bill["attribution"]
    assert a["gradient"] == 0 and not a["catalytic"]
    assert a["rest_rotations"] > 0
    plain = _bill(_run(_req("ptp", board("ptp"))))
    assert bill["Q"] == plain["Q"]
