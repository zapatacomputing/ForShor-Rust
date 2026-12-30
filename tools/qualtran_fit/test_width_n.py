#!/usr/bin/env python3
"""Qualtran hierarchical cross-check at n in {128, 2048, 16384}."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys

import pytest
from qualtran import DecomposeTypeError
from qualtran.resource_counting import QECGatesCost, get_cost_value

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
WS = TOOLS.parent
for p in (str(TOOLS), str(WS)):
    if p not in sys.path:
        sys.path.insert(0, p)

from qualtran_fit import bloqs, ir_compiler as ic  # noqa: E402

FIXTURES = WS / "crates/forshor-cli/tests/fixtures/width"


def _binary() -> Path:
    env_bin = os.environ.get("FORSHOR_BIN")
    if env_bin and Path(env_bin).is_file():
        return Path(env_bin)
    for cand in (
        WS.parent / "out_t9/forshor",
        WS.parent / "out_t7b3/forshor",
        WS / "target/release/forshor",
    ):
        if cand.is_file():
            return cand
    raise FileNotFoundError("set FORSHOR_BIN to a built forshor binary")


def _price_template(board: str, n: int) -> dict:
    req = json.loads((FIXTURES / f"{board}.json").read_text(encoding="utf-8"))
    if board == "compose_af":
        req["sizes"] = [{"n": n, "work": n + 299, "rounds": 2 * n}]
    elif board == "pp":
        req["request"]["widths"] = [n, n]
    else:
        raise ValueError(f"unsupported template board: {board}")
    out = subprocess.check_output(
        [str(_binary()), "--clean"],
        input=(json.dumps(req) + "\n").encode("utf-8"),
        timeout=30,
    ).decode("utf-8")
    reply = json.loads(out.strip().splitlines()[-1])
    assert reply.get("ok") is True, f"{board} n={n}: {reply}"
    return reply


def test_callgraph_toffoli_matches_binary() -> None:
    for n in (128, 2048, 16384):
        # 1. PhaseProduct template ("pp")
        rep_pp = _price_template("pp", n)
        cir_pp = rep_pp["circuit_ir"]
        assert cir_pp["t_per_rot"] != 11
        ic_pp = ic.compile_and_verify_circuit_ir(cir_pp)["summary"]
        assert ic_pp["exact_match"] is True
        assert ic_pp["delta_toffoli_and"] == 0
        assert ic_pp["delta_t"] == 0

        pp_bloq = bloqs.WidthParameterizedPhaseProductBloq(
            n=n,
            toffoli_units=int(cir_pp["total_toffoli_and"]),
            rotations=int(cir_pp["total_rotations"]),
            t_per_rot=int(cir_pp["t_per_rot"]),
            toffoli_to_t=int(cir_pp.get("toffoli_to_t", 4)),
        )
        gc_pp = get_cost_value(pp_bloq, QECGatesCost())
        assert int(bloqs.toffoli_and_units(gc_pp)) == int(cir_pp["total_toffoli_and"])
        assert pp_bloq.clifford_t_ceiling(gc_pp) == int(cir_pp["total_t_per_shot"])
        if n > 128:
            with pytest.raises(DecomposeTypeError):
                pp_bloq.decompose_bloq()

        # 2. Ancilla-free order-finding compose template ("compose_af")
        rep_af = _price_template("compose_af", n)
        cir_af = rep_af["circuit_ir"]
        assert cir_af["t_per_rot"] != 11
        ic_af = ic.compile_and_verify_circuit_ir(cir_af)["summary"]
        assert ic_af["exact_match"] is True
        assert ic_af["delta_toffoli_and"] == 0
        assert ic_af["delta_t"] == 0

        af_bloq = bloqs.WidthParameterizedOrderFindingBloq(
            n=n,
            work_bits=n + 299,
            rounds=2 * n,
            toffoli_units=int(cir_af["total_toffoli_and"]),
            rotations=int(cir_af["total_rotations"]),
            t_per_rot=int(cir_af["t_per_rot"]),
            toffoli_to_t=int(cir_af.get("toffoli_to_t", 4)),
        )
        gc_af = get_cost_value(af_bloq, QECGatesCost())
        assert int(bloqs.toffoli_and_units(gc_af)) == int(cir_af["total_toffoli_and"])
        assert af_bloq.clifford_t_ceiling(gc_af) == int(cir_af["total_t_per_shot"])
        if n > 128:
            with pytest.raises(DecomposeTypeError):
                af_bloq.decompose_bloq()


def test_small_n_decomposition_finite() -> None:
    n = 128
    # Leaf piece adders decompose finitely at n = 128
    c_cuc = bloqs.CuccaroPieceAdderBloq(n).decompose_bloq()
    assert len(c_cuc.bloq_instances) > 0
    c_gid = bloqs.GidneyPieceAdderBloq(n).decompose_bloq()
    assert len(c_gid.bloq_instances) > 0

    # Hierarchical bloqs and compiled circuit_ir bloqs decompose finitely at n = 128
    rep_pp = _price_template("pp", n)
    cir_pp = rep_pp["circuit_ir"]
    pp_bloq = bloqs.WidthParameterizedPhaseProductBloq(
        n=n,
        toffoli_units=int(cir_pp["total_toffoli_and"]),
        rotations=int(cir_pp["total_rotations"]),
        t_per_rot=int(cir_pp["t_per_rot"]),
    )
    assert len(pp_bloq.decompose_bloq().bloq_instances) > 0
    assert len(ic.CompiledCircuitIrBloq.from_circuit_ir(cir_pp).decompose_bloq().bloq_instances) > 0

    rep_af = _price_template("compose_af", n)
    cir_af = rep_af["circuit_ir"]
    af_bloq = bloqs.WidthParameterizedOrderFindingBloq(
        n=n,
        work_bits=n + 299,
        rounds=2 * n,
        toffoli_units=int(cir_af["total_toffoli_and"]),
        rotations=int(cir_af["total_rotations"]),
        t_per_rot=int(cir_af["t_per_rot"]),
    )
    assert len(af_bloq.decompose_bloq().bloq_instances) > 0
    assert len(ic.CompiledCircuitIrBloq.from_circuit_ir(cir_af).decompose_bloq().bloq_instances) > 0
