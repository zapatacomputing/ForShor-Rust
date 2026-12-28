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

@pytest.mark.parametrize("width", [64, 256])
def test_shave_cma_is_the_b2r_walk_at_the_products_width(width):
    request = _module("shave", width)
    cma = _bill(_run(_req("pp", request, _cma("1e-3"))))["attribution"]
    kick = _bill(_run(_req("pp", dict(request, kick_form={"form": "b2r", "mstar": cma["mstar"]}))))
    assert int(cma["sites"]) == int(kick["kick"]["sites"])
    full_width = _bill(_run(_req("pp", _module("shave"), _cma("1e-3"))))["attribution"]
    assert int(cma["sites"]) < int(full_width["sites"])


@pytest.mark.parametrize("width", [64, 256])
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
    assert defs == [("crates/kernel/tariffs/src/lib.rs", "fn cma_rows(")], defs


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
