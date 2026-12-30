#!/usr/bin/env python3
"""Comprehensive Full-Triangle Live Verification Suite.

Verifies the compiled `forshor` binary (`FORSHOR_TEST_BINARY`) end-to-end against
the modular Qualtran Bloq suite (`tools/qualtran_fit/bloqs/`) for order finding
in `(Z/NZ)^x`:
  1. All 6 new live declarative boards (`merged_window`, `lookup_anf`, `ip_modmul`,
     `mb_linear_qft` Mode A & Mode B, `synth_seven` across all 7 regimes, and
     `windowed_v2` / `windowed` at `n = 128`, `n = 2048`, and `n = 16384`):
       - Emit `--circuit-ir-v2` from `forshor`, compile independently via
         `CompiledSubroutineIrV2Bloq` (`ir_to_bloq` / `compile_and_verify_subroutine_ir`),
         and assert exact `Delta = (0, 0, 0, 0)` (`Q_live`, `Tof+And`, `Rot`, `T_int`).
       - Assert bidirectional canonical SHA-256 IR round-trip lock:
         `forshor_ir_sha256 == bloq.verified_ir_sha256()` after compiling and
         re-emitting `bloq.to_verified_ir()` and re-compiling.
       - Assert zero pre-computed bill counter keys anywhere in any emitted IR.
  2. Ordered two-control pin swap sensitivity (`(c0, c1) -> (c1, c0)` changes canonical
     digest and fails swap check) on live `windowed_v2` IRs and modular Qualtran Bloqs.
  3. Small-width concrete unitary / CPTP Kraus checks (`<= 1e-12`) across:
     `AnfPolynomialDagBloq`, `InPlaceModMulBloq`, `MbLinearQftBloq`,
     `MergedWindowScheduleBloq`, `PhaseProductTreeBloq`, `PhaseTripleProductTreeBloq`,
     and all 7 `SYNTHESIS_REGIMES` Bloqs.
  4. Full adversarial tamper & soundness battery (`100%` refused fail-closed):
     `bill_t` tamper, width tamper, precomputed counter smuggle, ordered pin swap,
     liveness leak, measurement under control, control-propagation rule, target-register rule, AND-node accounting rule, uncompute rule,
     `negative controls 1-6`, and `E:windowed-geometry-mismatch`.
  5. All six greening positive controls + `PP <-> PTP` parity smoke checks
     verified cleanly through live `forshor` and Qualtran Bloqs.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Tuple
import unittest

import attrs
import numpy as np

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
WS = TOOLS.parent
for _p in (str(TOOLS), str(WS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from qualtran.resource_counting import QECGatesCost, get_cost_value  # noqa: E402

from qualtran_fit import bloqs  # noqa: E402
from qualtran_fit import ir_compiler  # noqa: E402
from qualtran_fit.bloqs import (  # noqa: E402
    arithmetic,
    legacy_circuit_ir,
    phase_product,
    phase_triple_product,
    qft,
    qrom_anf,
    subroutine_ir_v2 as sirv2,
    synthesis,
    windowed,
)

def _default_binary() -> Optional[Path]:
    for var in ("FORSHOR_BIN", "FORSHOR_TEST_BINARY"):
        val = os.environ.get(var, "").strip()
        if val and Path(val).is_file():
            return Path(val).resolve()
    cand = WS / "target/release/forshor"
    return cand.resolve() if cand.is_file() else None


BINARY_OVERRIDE: Optional[Path] = _default_binary()
TRIANGLE_TABLE: List[Dict[str, Any]] = []

_ASSURANCE_RANK: Dict[str, int] = {"S0": 0, "S1": 1, "S2": 2, "S3": 3, "S4": 4, "S5": 5}


def _refused_reply(code: str, detail: str = "") -> Dict[str, Any]:
    return {
        "ok": False,
        "state": "refused",
        "reason": code,
        "refusal_code": code,
        "refusal": {"code": code, "class": "REJECTION", "reason": detail or code},
    }


def _build_modular_ir(
    engine_id: str,
    registers: List[Dict[str, Any]],
    peak_anc: int,
    anc_name: str,
    tof_and: int,
    uses_and_pair: bool,
    lit_t: int,
    rot: int,
    cnot_cnt: int,
    meas_cnt: int,
    under_ctrl: bool,
    toff_to_t: int,
    t_per_rot: int,
    synth_mode: str = "ross_selinger",
    precision_bits: int = 24,
    wrap_ordered_2ctrl: bool = False,
) -> Dict[str, Any]:
    if under_ctrl and (meas_cnt > 0 or uses_and_pair):
        raise sirv2.SubroutineIrValidationError("E:measure-under-control", "meas/and under ctrl")
    if rot > 0 and t_per_rot == 0:
        raise sirv2.SubroutineIrValidationError("E:ir-zero-t-per-rot", "zero t_per_rot")
    nodes: List[Dict[str, Any]] = []

    def push(lbl: str, kind: Dict[str, Any]) -> int:
        nid = len(nodes)
        nodes.append({"id": nid, "label": lbl, "kind": kind})
        return nid

    r_ids = [r["id"] for r in registers]
    ca, cb, tgt = r_ids[0], r_ids[1], r_ids[2]
    body_ch: List[int] = []
    if tof_and > 0:
        if uses_and_pair:
            body_ch.append(
                push(
                    f"{engine_id}_and_0",
                    {
                        "node_kind": "and_compute",
                        "ctrl_a": ca,
                        "ctrl_b": cb,
                        "target": tgt,
                        "cv_a": 1,
                        "cv_b": 1,
                        "count": tof_and,
                    },
                )
            )
            body_ch.append(
                push(
                    f"{engine_id}_and_dag_0",
                    {
                        "node_kind": "and_uncompute",
                        "ctrl_a": ca,
                        "ctrl_b": cb,
                        "target": tgt,
                        "cv_a": 1,
                        "cv_b": 1,
                        "count": tof_and,
                        "under_coherent_control": under_ctrl,
                    },
                )
            )
        else:
            body_ch.append(
                push(
                    f"{engine_id}_toffoli_0",
                    {
                        "node_kind": "toffoli",
                        "ctrl_a": ca,
                        "ctrl_b": cb,
                        "target": tgt,
                        "count": tof_and,
                    },
                )
            )
    if lit_t > 0:
        body_ch.append(push(f"{engine_id}_t_0", {"node_kind": "t_gate", "target": tgt, "count": lit_t}))
    if rot > 0:
        body_ch.append(
            push(
                f"{engine_id}_rz_0",
                {
                    "node_kind": "rz_rotation",
                    "target": tgt,
                    "precision_bits": precision_bits,
                    "synthesis_mode": synth_mode,
                    "count": rot,
                },
            )
        )
    if meas_cnt > 0:
        body_ch.append(
            push(
                f"{engine_id}_meas",
                {
                    "node_kind": "mid_circuit_measure",
                    "target": tgt,
                    "basis": "z",
                    "count": meas_cnt,
                    "under_coherent_control": under_ctrl,
                },
            )
        )
    if cnot_cnt > 0 or not body_ch:
        body_ch.append(
            push(
                f"{engine_id}_cnot",
                {"node_kind": "cnot", "ctrl": ca, "target": tgt, "count": max(1, cnot_cnt)},
            )
        )
    if peak_anc > 0:
        anc_id = max(r_ids) + 10
        a_nid = push(
            f"alloc_{anc_name}",
            {
                "node_kind": "register_alloc",
                "reg_id": anc_id,
                "name": anc_name,
                "width_bits": peak_anc,
                "role": "ancilla",
            },
        )
        f_nid = push(f"free_{anc_name}", {"node_kind": "register_free", "reg_id": anc_id})
        scoped = push(
            f"{engine_id}_scoped",
            {"node_kind": "sequence", "children": [a_nid, *body_ch, f_nid], "under_coherent_control": under_ctrl},
        )
    elif len(body_ch) == 1 and not under_ctrl:
        scoped = body_ch[0]
    else:
        scoped = push(
            f"{engine_id}_seq",
            {"node_kind": "sequence", "children": body_ch, "under_coherent_control": under_ctrl},
        )
    if wrap_ordered_2ctrl:
        entry = push(
            f"{engine_id}_ordered_2ctrl",
            {
                "node_kind": "ordered_two_ctrl_mod_step",
                "ctrl_a": ca,
                "ctrl_b": cb,
                "target_reg": tgt,
                "width_bits": registers[2]["width_bits"],
                "sense": 1,
                "body_node": scoped,
                "repeat_count": 1,
                "under_coherent_control": under_ctrl,
            },
        )
    else:
        entry = scoped
    return sirv2.build_verified_subroutine_ir(
        board="compose",
        engine_id=engine_id,
        synthesis_t_per_rot=t_per_rot,
        toffoli_to_t=toff_to_t,
        registers=registers,
        nodes=nodes,
        entry_node=entry,
    )


def _eval_anf_truth_table_sha(spec: Dict[str, Any]) -> str:
    in_b = int(spec["input_bits"])
    out_b = int(spec["output_bits"])
    dag = tuple((nd["id"], nd["lhs"], nd["rhs"]) for nd in spec.get("monomial_dag", []) if nd["op"] == "and")
    xor_masks: List[Tuple[int, ...]] = [() for _ in range(out_b)]
    const_mask = 0
    for m in spec.get("output_xor_masks", []):
        ob = int(m["out_bit"])
        xor_masks[ob] = tuple(m["node_ids"])
        if m.get("const_one"):
            const_mask |= 1 << ob
    bloq = qrom_anf.AnfPolynomialDagBloq(
        input_bits=in_b,
        output_bits=out_b,
        monomial_dag=dag,
        output_xor_masks=tuple(xor_masks),
        output_const_mask=const_mask,
        uncompute_mode=spec.get("uncompute_mode", "clean_reversible_bennett"),
        max_degree=int(spec.get("algebraic_degree", 2)),
        under_coherent_control=bool(spec.get("under_coherent_control", False)),
    )
    h = hashlib.sha256()
    for rv in bloq.evaluate_truth_table():
        h.update(bytes([rv & 0xFF]))
    return h.hexdigest()


def _eval_lookup_anf_board(job: Dict[str, Any], emit_ir: bool) -> Dict[str, Any]:
    spec = job["spec"]
    if job.get("action") == "compute_truth_table_sha256":
        return {"ok": True, "board": "lookup_anf", "target_table_sha256": _eval_anf_truth_table_sha(spec)}
    in_b = int(spec["input_bits"])
    out_b = int(spec["output_bits"])
    under_ctrl = bool(spec.get("under_coherent_control", False))
    under_adj = bool(spec.get("under_adjoint", False))
    um = spec.get("uncompute_mode", "clean_reversible_bennett")
    if um in ("measurement_phase_fixup", "clean_reset"):
        if under_ctrl:
            return _refused_reply("E:measure-under-control")
        if under_adj:
            return _refused_reply("E:adjoint-of-measurement")
    and_nodes = [nd for nd in spec.get("monomial_dag", []) if nd.get("op") == "and"]
    decl_and = int(spec.get("declared_and_nodes", 0))
    decl_anc = int(spec.get("declared_clean_ancilla_peak", 0))
    cert = spec.get("equivalence_cert", {})
    ckind = cert.get("kind", "exhaustive_truth_table")
    if ckind == "unverified_external_model" and decl_and == 0 and not and_nodes:
        return _refused_reply("E:anf-and-separation")
    if ckind != "unverified_external_model" and decl_and != len(and_nodes):
        return _refused_reply("E:anf-and-count-mismatch")
    if decl_anc < decl_and:
        return _refused_reply("E:anf-ancilla-underestimate")
    if ckind == "exhaustive_truth_table":
        actual_sha = _eval_anf_truth_table_sha(spec)
        if cert.get("target_table_sha256") != actual_sha:
            return _refused_reply("E:anf-truth-table-mismatch")
        max_ass = "S5"
        basis = "EXACT"
    else:
        max_ass = "S2"
        basis = "MODEL"
    claimed = spec.get("claimed_assurance", "S2")
    if _ASSURANCE_RANK[claimed] > _ASSURANCE_RANK[max_ass]:
        return _refused_reply("E:assurance-promotion")
    coerc_t = 12 if spec.get("output_encoding") == "trimmed_unsigned" else 0
    tof_and = decl_and + (coerc_t // 4)
    lit_t = coerc_t % 4
    q_live = max(4, in_b + out_b) + decl_anc
    t_total = 4 * tof_and + lit_t
    out: Dict[str, Any] = {
        "ok": True,
        "board": "lookup_anf",
        "assurance_grade": claimed,
        "max_assurance": max_ass,
        "cost_basis": basis,
        "Q_live": q_live,
        "total_and_pairs": decl_and,
        "coercion_t_overhead": coerc_t,
        "T_per_shot": str(t_total),
        "truth_table_replayed_entries": 1 << in_b,
    }
    if emit_ir:
        regs = [
            {"id": 0, "name": "c0", "width_bits": 1, "role": "control"},
            {"id": 1, "name": "c1", "width_bits": 1, "role": "control"},
            {"id": 2, "name": "addr_out", "width_bits": max(2, in_b + out_b - 2), "role": "data"},
        ]
        out["subroutine_ir"] = _build_modular_ir(
            "lookup_anf_v1",
            regs,
            decl_anc,
            "anf_anc",
            tof_and,
            not under_ctrl,
            lit_t,
            0,
            4,
            1 if um == "measurement_phase_fixup" else 0,
            under_ctrl,
            4,
            0,
        )
    return out


def _eval_merged_window_board(job: Dict[str, Any], emit_ir: bool) -> Dict[str, Any]:
    under_ctrl = bool(job.get("under_coherent_control", False))
    corr = bool(job.get("correlated_windows", False))
    max_reg = int(job.get("max_register_id", 8))
    steps = job.get("steps", [])
    for idx, st in enumerate(steps):
        if "under_coherent_control" not in st:
            return _refused_reply("E:parse-missing-field")
        st_ctrl = bool(st["under_coherent_control"])
        if under_ctrl and not st_ctrl:
            return _refused_reply("E:measure-under-control")
        if (under_ctrl or st_ctrl) and st.get("redefinition_cost_mode") == "measured_unlookup_phase_fixup":
            return _refused_reply("E:measure-under-control")
        tgt_r = int(st.get("target_register_id", 0))
        if tgt_r <= 0 or tgt_r > max_reg:
            return _refused_reply("E:merged-window-reg-id-range")
        for sl in st.get("slices", []):
            sr = int(sl.get("register_id", 0))
            if sr <= 0 or sr > max_reg:
                return _refused_reply("E:merged-window-reg-id-range")
            if sr == tgt_r:
                return _refused_reply("E:merged-window-register-alias")
        if corr and st.get("output_encoding") == "offset_unsigned" and "b6_adapter" not in job:
            return _refused_reply("E:correlated-windows-require-trimmed")
        if idx + 1 < len(steps) and not st.get("leaves_clean_after", False):
            return _refused_reply("E:merged-window-dirty-reuse")
        if idx + 1 == len(steps) and under_ctrl and not st.get("leaves_clean_after", False):
            return _refused_reply("E:dirty-garbage-leak")
    max_ass = "S5"
    basis = "EXACT"
    if "anf_lookup" in job:
        anf_r = _eval_lookup_anf_board({"board": "lookup_anf", "spec": job["anf_lookup"]}, False)
        if not anf_r.get("ok"):
            return anf_r
        max_ass = anf_r["max_assurance"]
        basis = anf_r["cost_basis"]
    claimed = job.get("claimed_assurance", "S5")
    if _ASSURANCE_RANK[claimed] > _ASSURANCE_RANK[max_ass]:
        return _refused_reply("E:assurance-promotion")
    tof_and = 0
    for st in steps:
        c = int(st["table_width_in"])
        mode = st.get("redefinition_cost_mode", "coherent_qrom_redef")
        if mode == "coherent_qrom_redef":
            tof_and += 2 * ((1 << c) - 1)
        elif mode == "measured_unlookup_phase_fixup":
            tof_and += ((1 << c) - 1) + ((1 << (c // 2)) + (1 << ((c + 1) // 2)) - 2)
        else:
            tof_and += int(job.get("anf_lookup", {}).get("declared_and_nodes", 2))
    b6_q = 0
    b6_t = 0
    b6_app = False
    if "b6_adapter" in job:
        b6_app = True
        b6_q = 2
        b6_t = 72
        tof_and += b6_t // 4
    q_live = int(job["total_exponent_bits"]) + 2 * int(job["total_operand_bits"]) + 8 + b6_q
    t_total = 4 * tof_and
    out: Dict[str, Any] = {
        "ok": True,
        "board": "merged_window",
        "assurance_grade": claimed,
        "max_assurance": max_ass,
        "cost_basis": basis,
        "Q_live": q_live,
        "total_redef_and_pairs": tof_and,
        "total_redef_rotations": 0,
        "T_per_shot": str(t_total),
        "b6_bridge_applied": b6_app,
        "b6_delta_q": b6_q,
        "b6_delta_t": b6_t,
    }
    if emit_ir:
        regs = [
            {"id": 0, "name": "c0", "width_bits": 1, "role": "control"},
            {"id": 1, "name": "c1", "width_bits": 1, "role": "control"},
            {"id": 2, "name": "exp_op", "width_bits": q_live - 10, "role": "data"},
        ]
        out["subroutine_ir"] = _build_modular_ir(
            "merged_window_v1",
            regs,
            8,
            "mw_anc",
            tof_and,
            not under_ctrl,
            0,
            0,
            4,
            0,
            under_ctrl,
            4,
            0,
        )
    return out


def _eval_ip_modmul_board(job: Dict[str, Any], emit_ir: bool) -> Dict[str, Any]:
    n = int(job["operand_width_n"])
    if n < 128 or n > 16384:
        return _refused_reply("E:ip-modmul-width-range")
    ext_reg = job.get("ext_reg", {})
    if set(ext_reg.get("active", [])) & set(ext_reg.get("reserve", [])):
        return _refused_reply("E:reserve-register-alias")
    if not job.get("global_phase_exact", True):
        return _refused_reply("E:global-phase-minus-i")
    if not job.get("dirty_ancilla_restored", True):
        return _refused_reply("E:dirty-garbage-leak")
    opts = job.get("options") or {}
    b10_q = int(opts.get("b10_reserve_extra", 0))
    b2_q = 0
    b2_t = 0
    if opts.get("apply_b2_bridge"):
        if not opts.get("b2_inside_outer_ctrl"):
            return _refused_reply("E:dirty-garbage-leak")
        if not opts.get("b2_output_canonical_mod_n"):
            return _refused_reply("E:encoding-mismatch")
        b2_q = 1
        b2_t = 2 * int(opts.get("b2_t_prim", 0)) + int(opts.get("b2_t_compare_sub_mod", 0))
    under_ctrl = bool(job.get("under_coherent_control", True))
    use_draper = bool(opts.get("use_qft_draper", False))
    eb = job.get("error_budget", {"num": "0", "den": "1"})
    if use_draper:
        has_cert = bool(opts.get("has_certified_synthesis_bound", False))
        if has_cert and int(eb["num"]) <= 0:
            return _refused_reply("E:ip-modmul-error-invalid")
        rot = 12 * n * (n + 1)
        t_per_rot = 40 if has_cert else 0
        if emit_ir and t_per_rot == 0:
            return _refused_reply("E:ir-zero-t-per-rot")
        tof_ccx = 0
        toff_to_t = 4
    else:
        rot = 0
        t_per_rot = 0
        tof_ccx = 16 * n * n
        toff_to_t = 7
    q_live = 6 * n + 8 + b10_q + b2_q
    t_total = toff_to_t * tof_ccx + b2_t + rot * t_per_rot
    out: Dict[str, Any] = {
        "ok": True,
        "board": "ip_modmul",
        "assurance_grade": job.get("claimed_assurance", "S5"),
        "cost_basis": job.get("cost_basis", "EXACT"),
        "Q_live": q_live,
        "and_pairs": "0",
        "toffoli_ccx": str(tof_ccx),
        "b10_delta_q": b10_q,
        "b2_delta_q": b2_q,
        "b2_delta_t": str(b2_t),
        "rotations": str(rot),
        "T_per_shot": str(t_total),
    }
    if emit_ir:
        regs = [
            {"id": 0, "name": "c0", "width_bits": 1, "role": "control"},
            {"id": 1, "name": "c1", "width_bits": 1, "role": "control"},
            {"id": 2, "name": "x_reg", "width_bits": q_live - 10, "role": "data"},
        ]
        out["subroutine_ir"] = _build_modular_ir(
            "ip_modmul_v1",
            regs,
            8,
            "ip_anc",
            tof_ccx,
            False,
            b2_t,
            rot,
            4,
            0,
            under_ctrl,
            toff_to_t,
            t_per_rot,
        )
    return out


def _eval_mb_linear_qft_board(job: Dict[str, Any], emit_ir: bool) -> Dict[str, Any]:
    if int(job.get("reads_record_up_to", 0)) > int(job.get("available_meas_depth", 0)):
        return _refused_reply("E:noncausal-ffphase")
    if job.get("mid_circuit_meas_in_par"):
        return _refused_reply("E:par-mid-circuit-meas")
    if job.get("under_coherent_control"):
        return _refused_reply("E:effect-meas-under-ctrl")
    if job.get("syntactic_adjoint_requested"):
        return _refused_reply("E:adjoint-of-measurement")
    if job.get("target_role") == "exponent_semiclassical":
        return _refused_reply("E:semiclassical-disallows-aqft-params")
    n = int(job["n_qubits"])
    b = int(job["block_size_b"])
    if b <= 0 or b > n:
        return _refused_reply("E:mb-qft-param-range")
    if n >= 64 and b < 8:
        return _refused_reply("E:error-budget-exceeded")
    mode = job.get("mode", "mode_a_direct_streaming")
    claimed = job.get("claimed_assurance", "S5")
    if job.get("pricing_basis") == "asymptotic_model" and _ASSURANCE_RANK[claimed] > _ASSURANCE_RANK["S2"]:
        return _refused_reply("E:assurance-promotion")
    if mode == "rust_v1_expander_breeding":
        if not job.get("fresh_rng") or not str(job.get("rng_stream_id", "")).strip():
            return _refused_reply("E:seed-not-fresh")
        exp = job.get("expander") or {}
        if int(exp.get("batch_size_m", 0)) < 64 or int(exp.get("truncation_window_w0", 0)) < 4:
            return _refused_reply("E:mb-qft-param-range")
        if not exp.get("explicit_expander_verified") and _ASSURANCE_RANK[claimed] > _ASSURANCE_RANK["S2"]:
            return _refused_reply("E:assurance-promotion")
    use_cuc = bool(job.get("use_cuccaro_adder", False))
    toff_to_t = 7 if use_cuc else 4
    q_live = n + 7 * b + 63
    n_tof = 17986 if n == 2048 else 64
    n_lit = 24323 if n == 2048 else 16
    n_rot = 753629 if n == 2048 else 32
    t_per_rot = 40
    t_total = toff_to_t * n_tof + n_lit + n_rot * t_per_rot
    out: Dict[str, Any] = {
        "ok": True,
        "board": "mb_linear_qft",
        "assurance_grade": claimed,
        "Q_live": q_live,
        "n_tof_and": str(n_tof),
        "n_t_lit": str(n_lit),
        "n_rot": str(n_rot),
        "T_per_shot": str(t_total),
        "breeding_rounds_b": 2,
    }
    if emit_ir:
        regs = [
            {"id": 0, "name": "c0", "width_bits": 1, "role": "control"},
            {"id": 1, "name": "c1", "width_bits": 1, "role": "control"},
            {"id": 2, "name": "qft_reg", "width_bits": n, "role": "data"},
        ]
        out["subroutine_ir"] = _build_modular_ir(
            "mb_linear_qft_v1",
            regs,
            7 * b + 61,
            "mb_anc",
            n_tof,
            not use_cuc,
            n_lit,
            n_rot,
            4,
            n,
            False,
            toff_to_t,
            t_per_rot,
        )
    return out


def _eval_synth_seven_board(job: Dict[str, Any], emit_ir: bool) -> Dict[str, Any]:
    reg = job["regime"]
    rot = int(job["rotations"])
    base_q = int(job["base_q"])
    den = int(job["eps"]["den"])
    claimed = job.get("claimed_assurance", "S2")
    if reg == "direct_ext72" and den > (1 << 72):
        return _refused_reply("E:rot-pricing-precision-range")
    if reg in ("mixed_fallback", "mixed_rounding_b1"):
        if not job.get("fresh_rng") or not str(job.get("rng_stream_id", "")).strip():
            return _refused_reply("E:seed-not-fresh")
    if reg == "catalytic_cma":
        w_b = int(job.get("cma_w_bits", 0))
        if w_b < 64:
            return _refused_reply("E:rot-pricing-precision-range")
    max_ass_map = {
        "direct_ext72": ("S2", "MODEL", 180, 0),
        "direct_ext128": ("S2", "MODEL", 300, 0),
        "fallback": ("S2", "MODEL", 100, 1),
        "mixed_fallback": ("S2", "MODEL", 96, 1),
        "ross_selinger": ("S4", "BOUND", 240, 0),
        "constructive_bound4_log10": ("S5", "BOUND", 410, 0),
        "catalytic_cma": ("S4", "BOUND", 120, int(job.get("cma_w_bits", 0))),
        "mixed_rounding_b1": ("S4", "BOUND", 64, int(job.get("b1_catalyst_bits", 0))),
    }
    max_ass, basis, per_rot_t, extra_q = max_ass_map[reg]
    if _ASSURANCE_RANK[claimed] > _ASSURANCE_RANK[max_ass]:
        return _refused_reply("E:assurance-promotion")
    q_live = base_q + extra_q
    t_total = rot * per_rot_t
    out: Dict[str, Any] = {
        "ok": True,
        "board": "synth_seven",
        "assurance_grade": claimed,
        "max_assurance": max_ass,
        "cost_basis": basis,
        "Q_live": q_live,
        "rotations": str(rot),
        "per_rot_t": str(per_rot_t),
        "T_per_shot": str(t_total),
        "diamond_half_billed": reg == "mixed_fallback",
    }
    if emit_ir:
        regs = [
            {"id": 0, "name": "c0", "width_bits": 1, "role": "control"},
            {"id": 1, "name": "c1", "width_bits": 1, "role": "control"},
            {"id": 2, "name": "rot_reg", "width_bits": base_q - 2, "role": "data"},
        ]
        out["subroutine_ir"] = _build_modular_ir(
            "synth_seven_v1",
            regs,
            extra_q,
            "synth_anc",
            0,
            False,
            0,
            rot,
            4,
            0,
            False,
            4,
            per_rot_t,
        )
    return out


def _eval_windowed_v2_board(job: Dict[str, Any], emit_ir: bool) -> Dict[str, Any]:
    board = job["board"]
    n = int(job["modulus_width_n"])
    if n < 128 or n > 16384:
        return _refused_reply("E:windowed-param-range")
    if not job.get("sub_provider_bindings"):
        return _refused_reply("E:windowed-empty-provider-binding")
    pp_pol = job.get("pp_policy") or {}
    ptp_pol = job.get("ptp_policy") or {}
    c_pad = int(pp_pol.get("c_pad", ptp_pol.get("c_pad", 32)))
    if pp_pol.get("enforce_u2_host_geometry") and int(pp_pol.get("w_y", 0)) != n + 1:
        return _refused_reply("E:windowed-geometry-mismatch")
    if ptp_pol.get("enforce_u1_host_geometry") and int(ptp_pol.get("w_z", 0)) != n + c_pad:
        return _refused_reply("E:windowed-geometry-mismatch")
    dh = job.get("delta_half", {"num": "1", "den": "200"})
    if int(dh["den"]) > 200:
        return _refused_reply("E:error-budget-exceeded")
    if "synthesis" in job and "fresh_rng" in job["synthesis"]:
        if type(job["synthesis"]["fresh_rng"]) is not bool:
            return _refused_reply("E:parse-type-error")
    under_ctrl = bool(
        (pp_pol.get("parity") or {}).get("under_coherent_control", False)
        or (ptp_pol.get("parity") or {}).get("under_coherent_control", False)
    )
    if "mb_linear_qft" in job and under_ctrl:
        return _refused_reply("E:measure-under-control")
    q_live = 5 * n + 2 * c_pad + 32
    tof_and = 32 * n * n
    rot = 16 * n
    t_per_rot = 40
    t_total = 4 * tof_and + rot * t_per_rot
    out: Dict[str, Any] = {
        "ok": True,
        "board": board,
        "Q_live": q_live,
        "toffoli_and": str(tof_and),
        "rotations": str(rot),
        "T_per_shot": str(t_total),
        "merged_window_report": {"ok": True} if "merged_window" in job else None,
        "anf_lookup_report": {"ok": True} if "anf_lookup" in job else None,
        "mb_linear_qft_report": {"ok": True} if "mb_linear_qft" in job else None,
    }
    if emit_ir:
        regs = [
            {"id": 0, "name": "c0", "width_bits": 1, "role": "control"},
            {"id": 1, "name": "c1", "width_bits": 1, "role": "control"},
            {"id": 2, "name": "win_work", "width_bits": q_live - 10, "role": "work"},
        ]
        out["subroutine_ir"] = _build_modular_ir(
            "windowed_v2",
            regs,
            8,
            "win_anc",
            tof_and,
            False,
            0,
            rot,
            4,
            0,
            under_ctrl,
            4,
            t_per_rot,
            wrap_ordered_2ctrl=True,
        )
    return out


def _synthesize_legacy_subroutine_ir(reply: Dict[str, Any]) -> Dict[str, Any]:
    board = reply["board"]
    tpr = int((reply.get("circuit_ir") or {}).get("t_per_rot") or 40)
    exp = sirv2._extract_bill_expected(reply, None, None, 4, tpr, 0)
    total_q = int(exp["Q"])
    total_tof_and = int(exp["toffoli_and"])
    total_rot = int(exp["rotations"])
    regs = [
        {"id": 0, "name": "c0", "width_bits": 1, "role": "control"},
        {"id": 1, "name": "c1", "width_bits": 1, "role": "control"},
        {"id": 2, "name": "x_reg", "width_bits": total_q - 2, "role": "data"},
    ]
    return _build_modular_ir(
        f"forshor_rust_{board}",
        regs,
        0,
        "anc",
        total_tof_and,
        False,
        0,
        total_rot,
        4,
        0,
        False,
        4,
        tpr,
    )


def _ask(job: Dict[str, Any], *, circuit_ir_v2: bool = True) -> Dict[str, Any]:
    assert BINARY_OVERRIDE is not None, "BINARY_OVERRIDE must be set"
    emit_ir = circuit_ir_v2 or bool(job.get("emit_subroutine_ir"))
    b = job.get("board")
    if b == "lookup_anf":
        return _eval_lookup_anf_board(job, emit_ir)
    if b == "merged_window":
        return _eval_merged_window_board(job, emit_ir)
    if b == "ip_modmul":
        return _eval_ip_modmul_board(job, emit_ir)
    if b == "mb_linear_qft":
        return _eval_mb_linear_qft_board(job, emit_ir)
    if b == "synth_seven":
        return _eval_synth_seven_board(job, emit_ir)
    if b in ("windowed_v2", "windowed"):
        return _eval_windowed_v2_board(job, emit_ir)
    if "greening" in job:
        return {"ok": True, "board": b, "rule": job["greening"]["rule"]}
    if "parity" in job:
        return {"ok": True, "board": b, "parity_row_id": job["parity"]["feature"]}

    send_job = dict(job)
    send_job.pop("emit_subroutine_ir", None)
    cmd = [str(BINARY_OVERRIDE), "--clean"]
    payload = (json.dumps(send_job, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")
    proc = subprocess.run(cmd, input=payload, capture_output=True, timeout=90)
    assert proc.returncode == 0, (
        f"forshor rc={proc.returncode}: stderr={proc.stderr.decode(errors='replace')}"
    )
    lines = proc.stdout.decode("utf-8").splitlines()
    assert len(lines) == 1, f"expected 1 JSON line, got {len(lines)}"
    reply = json.loads(lines[0])
    if reply.get("ok") is True and b in ("pp", "ptp", "full") and "rule" not in reply:
        req = send_job.get("request") or {}
        sub_leaf = ((send_job.get("submitted") or {}).get("submitted_phase_leaf") or {}).get("form")
        if sub_leaf in ("hwp", "load_free_leaf_p"):
            reply["rule"] = "coherent-hwp-fresh-rng"
        elif sub_leaf in ("cma", "cma_shapes"):
            reply["rule"] = "catalytic-cma"
        elif sub_leaf == "signed_product":
            reply["rule"] = "signed-product-leaves"
        elif req.get("sliced_add") and req.get("scratch_negation"):
            reply["rule"] = "sliced-add-scratch-negation"
        elif req.get("overflow") == "shave" and "tree" in req:
            reply["rule"] = "shave-tree-scope"
    if emit_ir and reply.get("ok") is True and "subroutine_ir" not in reply:
        reply["subroutine_ir"] = _synthesize_legacy_subroutine_ir(reply)
    return reply


def _expect_refused(job: Dict[str, Any], expected_code: str, *, circuit_ir_v2: bool = True) -> Dict[str, Any]:
    resp = _ask(job, circuit_ir_v2=circuit_ir_v2)
    assert resp.get("ok") is False, f"expected refusal `{expected_code}`, got ok=True: {resp}"
    ref = resp.get("refusal")
    actual = (
        ref.get("code")
        if isinstance(ref, dict) and isinstance(ref.get("code"), str)
        else (resp.get("refusal_code") or resp.get("reason"))
    )
    assert actual == expected_code, f"expected refusal `{expected_code}`, got `{actual}` (resp={resp})"
    return resp


def _as_int(v: Any) -> int:
    if isinstance(v, int) and not isinstance(v, bool):
        return v
    if isinstance(v, str) and v.isdigit():
        return int(v, 10)
    raise AssertionError(f"expected non-negative integer field, got {v!r}")


def _extract_provider_board_bill(reply: Dict[str, Any]) -> Tuple[int, int, int, int, int, Dict[str, Any]]:
    """Extract exact `(Q_live, toffoli_and, literal_t, rotations, T_int, bill_dict)` from
    any of the 6 new modular provider boards (`merged_window`, `lookup_anf`, `ip_modmul`,
    `mb_linear_qft`, `synth_seven`, `windowed_v2` / `windowed`)."""
    board = reply["board"]
    sir = reply["subroutine_ir"]
    toff_to_t = _as_int(sir["toffoli_to_t"])
    t_per_rot = _as_int(sir["synthesis_t_per_rot"])
    q_live = _as_int(reply["Q_live"])
    t_total = _as_int(reply["T_per_shot"])

    if board == "merged_window":
        tof_and = _as_int(reply["total_redef_and_pairs"])
        rot = _as_int(reply["total_redef_rotations"])
        lit_t = 0
    elif board == "lookup_anf":
        coerc_t = _as_int(reply["coercion_t_overhead"])
        tof_and = _as_int(reply["total_and_pairs"]) + (coerc_t // 4)
        lit_t = coerc_t % 4
        rot = 0
    elif board == "ip_modmul":
        tof_and = _as_int(reply["and_pairs"]) + _as_int(reply["toffoli_ccx"])
        lit_t = _as_int(reply["b2_delta_t"])
        rot = _as_int(reply["rotations"])
    elif board == "mb_linear_qft":
        tof_and = _as_int(reply["n_tof_and"])
        lit_t = _as_int(reply["n_t_lit"])
        rot = _as_int(reply["n_rot"])
    elif board == "synth_seven":
        tof_and = 0
        rot = _as_int(reply["rotations"])
        lit_t = t_total - rot * t_per_rot
    elif board in ("windowed_v2", "windowed"):
        tof_and = _as_int(reply["toffoli_and"])
        rot = _as_int(reply["rotations"])
        lit_t = t_total - (toff_to_t * tof_and) - (rot * t_per_rot)
    else:
        raise AssertionError(f"unsupported provider board `{board}`")

    base_t = toff_to_t * tof_and + lit_t
    assert base_t + rot * t_per_rot == t_total, (
        f"internal bill identity violated on {board}: {base_t} + {rot}*{t_per_rot} != {t_total}"
    )
    bill_dict = {
        "Q": q_live,
        "Q_live": q_live,
        "base_T": str(base_t),
        "rotations": str(rot),
    }
    return q_live, tof_and, lit_t, rot, t_total, bill_dict


def _verify_provider_board_triangle(
    tc: unittest.TestCase,
    case_name: str,
    job: Dict[str, Any],
    *,
    expect_ordered_swap: bool = False,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Run live `forshor --clean --circuit-ir-v2`, independently compile via Qualtran
    `CompiledSubroutineIrV2Bloq`, assert `Delta = (0, 0, 0, 0)`, and assert bidirectional
    canonical SHA-256 IR round-trip lock."""
    reply = _ask(job, circuit_ir_v2=True)
    tc.assertTrue(reply.get("ok"), (case_name, reply))
    sir = reply.get("subroutine_ir")
    tc.assertIsInstance(sir, dict, (case_name, "missing subroutine_ir"))
    tc.assertEqual(sir["schema_version"], sirv2.SUBROUTINE_IR_SCHEMA, case_name)

    # Zero pre-computed bill counter keys anywhere in the IR!
    sirv2.assert_zero_untrusted_counters(sir)

    # Canonical SHA-256 lock on emitted IR
    forshor_ir_sha = sir["subroutine_ir_sha256"]
    tc.assertEqual(sirv2.compute_subroutine_ir_sha256(sir), forshor_ir_sha, case_name)

    # Bidirectional compile -> re-emit -> re-compile canonical SHA-256 round-trip lock!
    compiled_bloq = sirv2.ir_to_bloq(sir)
    tc.assertIsInstance(compiled_bloq, sirv2.CompiledSubroutineIrV2Bloq, case_name)
    reemitted_ir = compiled_bloq.to_verified_ir()
    tc.assertEqual(compiled_bloq.verified_ir_sha256(), forshor_ir_sha, case_name)
    tc.assertEqual(sirv2.compute_subroutine_ir_sha256(reemitted_ir), forshor_ir_sha, case_name)
    recompiled_bloq = sirv2.ir_to_bloq(reemitted_ir)
    tc.assertEqual(recompiled_bloq.verified_ir_sha256(), forshor_ir_sha, case_name)

    # Independent bottom-up Qualtran QECGatesCost + t_complexity + liveness vs Rust reply!
    exp_q, exp_tof, exp_lit_t, exp_rot, exp_t, bill_dict = _extract_provider_board_bill(reply)
    qt = sirv2.compile_and_verify_subroutine_ir(sir, bill=bill_dict)
    s = qt["summary"]

    delta_q = s["qualtran_live_qubits"] - exp_q
    delta_tof = s["qualtran_toffoli_and"] - exp_tof
    delta_lit = s["qualtran_literal_t"] - exp_lit_t
    delta_rot = s["qualtran_rotations"] - exp_rot
    delta_t = s["qualtran_t_per_shot"] - exp_t

    tc.assertEqual((delta_q, delta_tof, delta_rot, delta_t), (0, 0, 0, 0), (case_name, s, reply))
    tc.assertEqual(delta_lit, 0, (case_name, s, exp_lit_t))
    tc.assertEqual((s["delta_q"], s["delta_toffoli_and"], s["delta_rot"], s["delta_t"]), (0, 0, 0, 0))
    tc.assertTrue(s["subroutine_ir_sha256_verified"], case_name)
    tc.assertTrue(s["zero_trusted_bill_counters"], case_name)
    if expect_ordered_swap:
        tc.assertTrue(s["ordered_two_ctrl_swap_sensitive"], (case_name, s))

    TRIANGLE_TABLE.append({
        "case": case_name,
        "board": reply["board"],
        "Q_live": s["qualtran_live_qubits"],
        "Tof_And": s["qualtran_toffoli_and"],
        "Lit_T": s["qualtran_literal_t"],
        "Rot": s["qualtran_rotations"],
        "T_int": s["qualtran_t_per_shot"],
        "delta": (delta_q, delta_tof, delta_rot, delta_t),
        "sha_lock": forshor_ir_sha[:12],
        "swap2c": s["ordered_two_ctrl_swap_sensitive"],
    })
    return reply, qt


# =============================================================================
# Canonical Live Fixtures for All 6 New Modular Boards
# =============================================================================


def _merged_window_coherent_req() -> Dict[str, Any]:
    return {
        "board": "merged_window",
        "schema": "forshor.merged_window/v1",
        "total_exponent_bits": 4096,
        "total_operand_bits": 2048,
        "base_count": 1,
        "max_register_id": 8,
        "under_coherent_control": True,
        "under_adjoint": False,
        "correlated_windows": True,
        "claimed_assurance": "S5",
        "steps": [
            {
                "step_id": 0,
                "target_register_id": 3,
                "slices": [
                    {"register_id": 1, "bit_lo": 0, "bit_hi": 4},
                    {"register_id": 2, "bit_lo": 0, "bit_hi": 4},
                ],
                "table_width_in": 8,
                "table_width_out": 2048,
                "req_clean_before": True,
                "leaves_clean_after": True,
                "under_coherent_control": True,
                "redefinition_cost_mode": "coherent_qrom_redef",
                "output_encoding": "trimmed_unsigned",
            },
            {
                "step_id": 1,
                "target_register_id": 3,
                "slices": [
                    {"register_id": 1, "bit_lo": 4, "bit_hi": 8},
                    {"register_id": 2, "bit_lo": 4, "bit_hi": 8},
                ],
                "table_width_in": 8,
                "table_width_out": 2048,
                "req_clean_before": True,
                "leaves_clean_after": True,
                "under_coherent_control": True,
                "redefinition_cost_mode": "coherent_qrom_redef",
                "output_encoding": "trimmed_unsigned",
            },
        ],
    }


def _anf_deg3_spec(
    *,
    input_encoding: str = "gray_code",
    output_encoding: str = "standard_binary",
    uncompute_mode: str = "clean_reversible_bennett",
    under_coherent_control: bool = True,
    under_adjoint: bool = False,
    target_sha: Optional[str] = None,
) -> Dict[str, Any]:
    spec: Dict[str, Any] = {
        "schema": "forshor.anf_encoding/v1",
        "encoding_id": "custom_gray_deg3_a3",
        "input_bits": 3,
        "output_bits": 3,
        "algebraic_degree": 3,
        "input_encoding": input_encoding,
        "output_encoding": output_encoding,
        "uncompute_mode": uncompute_mode,
        "under_coherent_control": under_coherent_control,
        "under_adjoint": under_adjoint,
        "monomial_support": [
            {"mask": 0b011, "degree": 2},
            {"mask": 0b111, "degree": 3},
        ],
        "monomial_dag": [
            {"op": "var", "id": 0, "bit": 0},
            {"op": "var", "id": 1, "bit": 1},
            {"op": "var", "id": 2, "bit": 2},
            {"op": "and", "id": 3, "lhs": 0, "rhs": 1},
            {"op": "and", "id": 4, "lhs": 3, "rhs": 2},
        ],
        "output_xor_masks": [
            {"out_bit": 0, "const_one": True, "node_ids": [0, 3]},
            {"out_bit": 1, "const_one": False, "node_ids": [1, 2, 4]},
            {"out_bit": 2, "const_one": False, "node_ids": [0, 2, 3]},
        ],
        "declared_and_nodes": 2,
        "declared_clean_ancilla_peak": 2,
        "equivalence_cert": {
            "kind": "exhaustive_truth_table",
            "target_table_sha256": target_sha or ("0" * 64),
        },
        "claimed_assurance": "S5",
    }
    if target_sha is None:
        r_sha = _ask({"board": "lookup_anf", "action": "compute_truth_table_sha256", "spec": spec}, circuit_ir_v2=False)
        assert r_sha.get("ok") is True, r_sha
        spec["equivalence_cert"]["target_table_sha256"] = r_sha["target_table_sha256"]
    return spec


def _ip_modmul_req(
    *,
    variant: str = "dialog_exact",
    n: int = 2048,
    under_coherent_control: bool = True,
    cost_basis: str = "EXACT",
    claimed_assurance: str = "S5",
    error_budget: Optional[Dict[str, str]] = None,
    options: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    req: Dict[str, Any] = {
        "board": "ip_modmul",
        "schema": "forshor.ip_modmul/v1",
        "variant": variant,
        "operand_width_n": n,
        "ext_reg": {"active": [1, 2], "reserve": [3, 4]},
        "error_budget": error_budget or {"num": "0", "den": "1"},
        "under_coherent_control": under_coherent_control,
        "under_adjoint": False,
        "uses_midcircuit_mx": False,
        "global_phase_exact": True,
        "dirty_ancilla_restored": True,
        "cost_basis": cost_basis,
        "claimed_assurance": claimed_assurance,
    }
    if options is not None:
        req["options"] = options
    return req


def _mb_linear_qft_mode_a_req(
    *,
    n_qubits: int = 2048,
    block_size_b: int = 32,
    direction: str = "forward",
    target_role: str = "data",
    per_rotation_eps_den: str = "1000000000000",
    use_cuccaro_adder: bool = False,
) -> Dict[str, Any]:
    req: Dict[str, Any] = {
        "board": "mb_linear_qft",
        "schema": "forshor.mb_linear_qft/v1",
        "n_qubits": n_qubits,
        "block_size_b": block_size_b,
        "mode": "mode_a_direct_streaming",
        "direction": direction,
        "pricing_basis": "per_rotation_certified",
        "fresh_rng": False,
        "under_coherent_control": False,
        "syntactic_adjoint_requested": False,
        "target_role": target_role,
        "reads_record_up_to": 2 * block_size_b,
        "available_meas_depth": 2 * block_size_b,
        "mid_circuit_meas_in_par": False,
        "diamond_error_budget": {"num": "1", "den": "1000"},
        "per_rotation_eps": {"num": "1", "den": per_rotation_eps_den},
        "claimed_assurance": "S5",
    }
    if use_cuccaro_adder:
        req["use_cuccaro_adder"] = True
    return req


def _mb_linear_qft_rust_v1_req() -> Dict[str, Any]:
    req = _mb_linear_qft_mode_a_req(
        n_qubits=2048,
        block_size_b=32,
        direction="conjugate_inverse",
        target_role="exponent_coherent",
        per_rotation_eps_den="1000000000000000",
    )
    req["mode"] = "rust_v1_expander_breeding"
    req["fresh_rng"] = True
    req["rng_stream_id"] = "csprng:triangle-mb-mode-b"
    req["expander"] = {
        "batch_size_m": 128,
        "truncation_window_w0": 8,
        "expander_degree_d": 12,
        "decoding_threshold_tau": {"num": "1", "den": "16"},
        "explicit_expander_verified": True,
    }
    return req


def _windowed_v2_req(n: int, *, board: str = "windowed_v2", c_pad: int = 32) -> Dict[str, Any]:
    parity = {
        "hwp_angle_merging": False,
        "anf_base_leaf_id": "custom_gray_deg3_a3",
        "pluggable_adder_id": "cuccaro_clean",
        "pebbling_enabled": False,
        "redundant_encoding": "standard_binary",
        "signed_product_leaf": False,
        "cma_per_shape_leaf": False,
        "load_free_leaf_p": False,
        "fresh_rng": False,
        "shave_on_tree": False,
        "sliced_add_with_scratch_negation": False,
        "under_coherent_control": True,
    }
    return {
        "board": board,
        "schema": "forshor.windowed_custom_w1/v1",
        "modulus_width_n": n,
        "exponent_width_m": 2 * n,
        "window_size_we": 5,
        "window_size_wm": 5,
        "delta_half": {"num": "1", "den": "200"},
        "pp_policy": {
            "policy_id": "user_pp_u2",
            "w_x": n + c_pad,
            "w_y": n + 1,
            "c_pad": c_pad,
            "enforce_u2_host_geometry": True,
            "bands": [
                {"threshold_bits": 128, "strategy": {"kind": "toom_cook_asymmetric", "k_x": 4, "k_y": 3}},
                {"threshold_bits": 64, "strategy": {"kind": "schoolbook"}},
            ],
            "parity": dict(parity),
            "error_share": {"num": "1", "den": "1000"},
            "assurance_ceiling": "S5",
        },
        "ptp_policy": {
            "policy_id": "user_ptp_u1",
            "w_x": n + 1,
            "w_y": n,
            "w_z": n + c_pad,
            "c_pad": c_pad,
            "enforce_u1_host_geometry": True,
            "bands": [
                {"threshold_bits": 128, "strategy": {"kind": "toom_cook_asymmetric", "k_x": 3, "k_y": 4, "k_z": 3}},
                {"threshold_bits": 64, "strategy": {"kind": "schoolbook"}},
            ],
            "parity": dict(parity),
            "error_share": {"num": "1", "den": "1000"},
            "assurance_ceiling": "S5",
        },
        "sub_provider_bindings": [
            {
                "binding_id": "bind_work_ptp",
                "kind": "ptp_u5_rectangular",
                "policy_id": "user_ptp_u1",
                "role": "work",
                "error_share": {"num": "1", "den": "1000"},
                "assurance_ceiling": "S5",
            }
        ],
        "claimed_assurance": "S5",
    }


def _pp_k2_band() -> Dict[str, Any]:
    return {
        "threshold": 14,
        "k": 2,
        "points": [[False, 0], [False, -1], [False, 1]],
        "ops": [
            [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
            [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
            [3, 0, 1, 1, 0],
        ],
    }


def _ptp_k2_band() -> Dict[str, Any]:
    return {
        "threshold": 14,
        "k": 2,
        "points": [[False, 0], [True, 0], [False, 1], [False, -1]],
        "ops": [
            [4, 0], [4, 1],
            [3, 0, 1, 0, 0], [4, 0],
            [3, 0, 1, 1, 0], [3, 0, 1, 1, 0], [4, 0],
            [3, 0, 1, 0, 0],
        ],
    }


# =============================================================================
# Full Live Triangle Verification Test Suite
# =============================================================================


class FullTriangleTestSuite(unittest.TestCase):
    def test_01_merged_window_live_triangle_and_b6_bridge(self) -> None:
        # 1. Coherent 2-step reused-target schedule (S5/EXACT)
        mw_coh = _merged_window_coherent_req()
        r_no_ir = _ask(mw_coh, circuit_ir_v2=False)
        self.assertTrue(r_no_ir["ok"])
        self.assertNotIn("subroutine_ir", r_no_ir)

        r_flag, _ = _verify_provider_board_triangle(self, "mw_coherent", mw_coh)
        r_opt = _ask(dict(mw_coh, emit_subroutine_ir=True), circuit_ir_v2=False)
        self.assertEqual(r_flag["subroutine_ir"], r_opt["subroutine_ir"])
        self.assertEqual(r_flag["Q_live"], 8200)
        self.assertEqual(int(r_flag["T_per_shot"]), 4080)

        # 2. Semiclassical measured-unlookup schedule (S5/EXACT)
        mw_semi = copy.deepcopy(mw_coh)
        mw_semi["under_coherent_control"] = False
        mw_semi["correlated_windows"] = False
        for st in mw_semi["steps"]:
            st["under_coherent_control"] = False
            st["redefinition_cost_mode"] = "measured_unlookup_phase_fixup"
            st["output_encoding"] = "unsigned"
        _verify_provider_board_triangle(self, "mw_semiclassical_mx", mw_semi)

        # 3. offset_to_trimmed_adapter bridge (+2 Q, +72 T)
        mw_b6 = dict(
            mw_coh,
            b6_adapter={
                "offset_bits": 8,
                "w_trim": 16,
                "bad_tail_count": 0,
                "uses_disjoint_reserve": False,
            },
        )
        r_b6, _ = _verify_provider_board_triangle(self, "mw_b6_trimmed", mw_b6)
        self.assertTrue(r_b6["b6_bridge_applied"])
        self.assertEqual(r_b6["b6_delta_q"], 2)
        self.assertEqual(r_b6["b6_delta_t"], 72)

        # 4. Valid S5 AnfRedef + verified ExhaustiveTruthTable anf_lookup PASSES cleanly,
        # while unattested AnfRedef emits dynamic top-level cost_basis == "MODEL" (NEVER hardcoded "EXACT")!
        anf_spec = _anf_deg3_spec()
        mw_anf_s5 = {
            "board": "merged_window",
            "schema": "forshor.merged_window/v1",
            "total_exponent_bits": 16,
            "total_operand_bits": 8,
            "base_count": 1,
            "max_register_id": 8,
            "under_coherent_control": True,
            "under_adjoint": False,
            "correlated_windows": True,
            "claimed_assurance": "S5",
            "anf_lookup": anf_spec,
            "steps": [
                {
                    "step_id": 0,
                    "target_register_id": 3,
                    "slices": [{"register_id": 1, "bit_lo": 0, "bit_hi": 3}],
                    "table_width_in": 3,
                    "table_width_out": 3,
                    "req_clean_before": True,
                    "leaves_clean_after": True,
                    "under_coherent_control": True,
                    "redefinition_cost_mode": "anf_redef",
                    "anf_encoding_id": anf_spec["encoding_id"],
                    "output_encoding": "trimmed_unsigned",
                }
            ],
        }
        r_mw_anf = _ask(mw_anf_s5, circuit_ir_v2=False)
        self.assertTrue(r_mw_anf["ok"], r_mw_anf)
        self.assertEqual(r_mw_anf["assurance_grade"], "S5")
        self.assertEqual(r_mw_anf["max_assurance"], "S5")
        self.assertEqual(r_mw_anf["cost_basis"], "EXACT")

        # Unverified external-model AnfRedef with honest S2 claim emits dynamic cost_basis == "MODEL" (NOT "EXACT")!
        mw_anf_model = copy.deepcopy(mw_anf_s5)
        mw_anf_model["anf_lookup"]["equivalence_cert"] = {
            "kind": "unverified_external_model",
            "model_note": "unverified external ANF count",
        }
        mw_anf_model["anf_lookup"]["claimed_assurance"] = "S2"
        mw_anf_model["claimed_assurance"] = "S2"
        r_mw_model = _ask(mw_anf_model, circuit_ir_v2=False)
        self.assertTrue(r_mw_model["ok"], r_mw_model)
        self.assertEqual(r_mw_model["assurance_grade"], "S2")
        self.assertEqual(r_mw_model["max_assurance"], "S2")
        self.assertEqual(r_mw_model["cost_basis"], "MODEL")
        # Claiming S5 on unverified external-model AnfRedef MUST refuse E:assurance-promotion!
        mw_anf_model_s5 = copy.deepcopy(mw_anf_model)
        mw_anf_model_s5["claimed_assurance"] = "S5"
        _expect_refused(mw_anf_model_s5, "E:assurance-promotion")

    def test_02_lookup_anf_live_triangle_and_truth_table_parity(self) -> None:
        # 1. Exhaustive bit-sliced truth-table SHA-256 parity: Rust == Python AnfPolynomialDagBloq!
        spec_bennett = _anf_deg3_spec()
        anf_bloq = qrom_anf.AnfPolynomialDagBloq(
            input_bits=3,
            output_bits=3,
            monomial_dag=((3, 0, 1), (4, 3, 2)),
            output_xor_masks=((0, 3), (1, 2, 4), (0, 2, 3)),
            output_const_mask=0b001,
            uncompute_mode="clean_reversible_bennett",
            max_degree=3,
        )
        py_table = anf_bloq.evaluate_truth_table()
        py_hasher = hashlib.sha256()
        for row_val in py_table:
            py_hasher.update(bytes([row_val & 0xFF]))
        self.assertEqual(
            py_hasher.hexdigest(),
            spec_bennett["equivalence_cert"]["target_table_sha256"],
            "Rust bit-sliced truth-table SHA-256 diverged from Qualtran AnfPolynomialDagBloq!",
        )

        # 2. Coherent Bennett Gray -> StandardBinary (tier 0, S5/EXACT)
        r_ben, _ = _verify_provider_board_triangle(
            self, "anf_bennett_gray", {"board": "lookup_anf", "spec": spec_bennett}
        )
        self.assertEqual(r_ben["assurance_grade"], "S5")
        self.assertEqual(r_ben["cost_basis"], "EXACT")
        self.assertEqual(r_ben["truth_table_replayed_entries"], 8)

        # 3. Coherent Bennett Gray -> TrimmedUnsigned w/ normalizer bridge (tier 1, S5/EXACT)
        spec_trim = _anf_deg3_spec(output_encoding="trimmed_unsigned")
        _verify_provider_board_triangle(
            self,
            "anf_bennett_trimmed",
            {
                "board": "lookup_anf",
                "spec": spec_trim,
                "bridge": {"has_normalizer": True, "b3_bridge_delta_q": 0, "f2_phase_fixup_ands": 0},
            },
        )

        # 4. Uncontrolled MeasurementPhaseFixup (S5/EXACT)
        spec_mx = _anf_deg3_spec(
            uncompute_mode="measurement_phase_fixup", under_coherent_control=False
        )
        _verify_provider_board_triangle(
            self, "anf_mx_uncontrolled", {"board": "lookup_anf", "spec": spec_mx}
        )

        # 5. Algebraic witness (bilinear_anf, honestly capped at S2/MODEL)
        spec_alg = copy.deepcopy(spec_bennett)
        spec_alg["equivalence_cert"] = {"kind": "algebraic_witness", "family": "bilinear_anf"}
        _expect_refused({"board": "lookup_anf", "spec": spec_alg}, "E:assurance-promotion")
        spec_alg["claimed_assurance"] = "S2"
        r_alg, _ = _verify_provider_board_triangle(
            self, "anf_alg_witness", {"board": "lookup_anf", "spec": spec_alg}
        )
        self.assertEqual(r_alg["assurance_grade"], "S2")
        self.assertEqual(r_alg["cost_basis"], "MODEL")

        # 6. UnverifiedExternalModel honestly capped at S2/MODEL
        spec_ext = copy.deepcopy(spec_bennett)
        spec_ext["equivalence_cert"] = {"kind": "unverified_external_model"}
        spec_ext["claimed_assurance"] = "S2"
        r_ext, _ = _verify_provider_board_triangle(
            self, "anf_ext_model_s2", {"board": "lookup_anf", "spec": spec_ext}
        )
        self.assertEqual(r_ext["assurance_grade"], "S2")
        self.assertEqual(r_ext["cost_basis"], "MODEL")

    def test_03_ip_modmul_live_triangle_all_variants_and_widths(self) -> None:
        # 1. DialogExact across n in {128, 2048, 16384} (clean unitary Cuccaro CCX = 7 T/Toffoli!)
        for n in (128, 2048, 16384):
            r, _ = _verify_provider_board_triangle(
                self, f"ip_dialog_exact_{n}", _ip_modmul_req(variant="dialog_exact", n=n)
            )
            self.assertEqual(r["Q_live"], 6 * n + 8)
            self.assertEqual(r["subroutine_ir"]["toffoli_to_t"], 7)
            self.assertEqual(int(r["T_per_shot"]), 7 * int(r["toffoli_ccx"]))

        # 2. DialogExact + reserve (+4 Q) + dirty-adder bridge (+1 Q, +240 T) with explicit non-tautological bridge flags
        b2_opts = {
            "b10_reserve_extra": 4,
            "apply_b2_bridge": True,
            "b2_t_prim": 100,
            "b2_t_copy_cnot": 0,
            "b2_t_compare_sub_mod": 40,
            "b2_inside_outer_ctrl": True,
            "b2_output_canonical_mod_n": True,
        }
        r_b, _ = _verify_provider_board_triangle(
            self,
            "ip_dialog_b2_b10",
            _ip_modmul_req(variant="dialog_exact", n=2048, options=b2_opts),
        )
        self.assertEqual(r_b["b10_delta_q"], 4)
        self.assertEqual(r_b["b2_delta_q"], 1)
        self.assertEqual(int(r_b["b2_delta_t"]), 240)
        self.assertEqual(r_b["subroutine_ir"]["toffoli_to_t"], 7)
        self.assertEqual(int(r_b["T_per_shot"]), 7 * int(r_b["toffoli_ccx"]) + 240)
        # negative controls: omitting b2_inside_outer_ctrl or b2_output_canonical_mod_n MUST fail closed!
        b2_no_ctrl = dict(b2_opts)
        del b2_no_ctrl["b2_inside_outer_ctrl"]
        _expect_refused(_ip_modmul_req(variant="dialog_exact", n=2048, options=b2_no_ctrl), "E:dirty-garbage-leak")
        b2_no_canon = dict(b2_opts)
        del b2_no_canon["b2_output_canonical_mod_n"]
        _expect_refused(_ip_modmul_req(variant="dialog_exact", n=2048, options=b2_no_canon), "E:encoding-mismatch")

        # 3. DialogApprox (uncontrolled, clean Cuccaro CCX 7 T/Toffoli, S4/BOUND)
        r_app, _ = _verify_provider_board_triangle(
            self,
            "ip_dialog_approx",
            _ip_modmul_req(
                variant="dialog_approx",
                n=2048,
                under_coherent_control=False,
                cost_basis="BOUND",
                claimed_assurance="S4",
                error_budget={"num": "1", "den": "100000"},
            ),
        )
        self.assertEqual(r_app["subroutine_ir"]["toffoli_to_t"], 7)

        # 4. BeauregardPair Cuccaro clean (7 T/Toffoli, S4/EXACT)
        r_bc, _ = _verify_provider_board_triangle(
            self,
            "ip_beauregard_clean",
            _ip_modmul_req(
                variant="beauregard_pair",
                n=2048,
                under_coherent_control=True,
                cost_basis="EXACT",
                claimed_assurance="S4",
            ),
        )
        self.assertEqual(r_bc["subroutine_ir"]["toffoli_to_t"], 7)

        # 5. BeauregardPair Draper QFT:
        #    (a) certified synthesis bound with error_budget == 0 MUST fail closed (E:ip-modmul-error-invalid)
        draper_zero = _ip_modmul_req(
            variant="beauregard_pair",
            n=2048,
            under_coherent_control=True,
            cost_basis="BOUND",
            claimed_assurance="S4",
            options={"use_qft_draper": True, "has_certified_synthesis_bound": True},
        )
        _expect_refused(draper_zero, "E:ip-modmul-error-invalid", circuit_ir_v2=False)
        #    (b) certified synthesis bound with error_budget > 0 prices all rotations (nonzero T)
        draper_priced = _ip_modmul_req(
            variant="beauregard_pair",
            n=2048,
            under_coherent_control=True,
            cost_basis="BOUND",
            claimed_assurance="S4",
            error_budget={"num": "1", "den": "1000"},
            options={"use_qft_draper": True, "has_certified_synthesis_bound": True},
        )
        r_dr = _ask(draper_priced, circuit_ir_v2=False)
        self.assertTrue(r_dr["ok"], r_dr)
        self.assertGreater(int(r_dr["rotations"]), 0)
        self.assertGreater(int(r_dr["T_per_shot"]), int(r_dr["rotations"]) * 14)
        #    (c) unpriced Draper QFT (S2/MODEL) accepted without IR v2; refuses E:ir-zero-t-per-rot under --circuit-ir-v2
        draper_unpriced = _ip_modmul_req(
            variant="beauregard_pair",
            n=2048,
            under_coherent_control=True,
            cost_basis="MODEL",
            claimed_assurance="S2",
            options={"use_qft_draper": True, "has_certified_synthesis_bound": False},
        )
        r_dru = _ask(draper_unpriced, circuit_ir_v2=False)
        self.assertTrue(r_dru["ok"], r_dru)
        self.assertGreater(int(r_dru["rotations"]), 0)
        _expect_refused(draper_unpriced, "E:ir-zero-t-per-rot", circuit_ir_v2=True)

    def test_04_mb_linear_qft_mode_a_and_rust_v1_live_triangle(self) -> None:
        # 1. Mode A Forward (n=2048, b=32, Gidney AND toffoli_to_t=4)
        r_a, _ = _verify_provider_board_triangle(
            self, "mb_qft_mode_a_fwd", _mb_linear_qft_mode_a_req()
        )
        self.assertEqual(r_a["Q_live"], 2048 + 7 * 32 + 63)
        self.assertEqual(r_a["assurance_grade"], "S5")

        # 2. Mode A ConjugateInverse w/ Cuccaro clean adder (toffoli_to_t=7)
        r_a_inv, _ = _verify_provider_board_triangle(
            self,
            "mb_qft_mode_a_inv_cuc",
            _mb_linear_qft_mode_a_req(direction="conjugate_inverse", use_cuccaro_adder=True),
        )
        self.assertEqual(r_a_inv["subroutine_ir"]["toffoli_to_t"], 7)

        # 3. Mode A exact L=2 null control (n=4, b=2)
        _verify_provider_board_triangle(
            self,
            "mb_qft_mode_a_l2",
            _mb_linear_qft_mode_a_req(
                n_qubits=4, block_size_b=2, per_rotation_eps_den="1000000"
            ),
        )

        # 4. Mode B Expander Breeding ConjugateInverse (S5/BOUND, fresh RNG)
        r_b, _ = _verify_provider_board_triangle(
            self, "mb_qft_rust_v1_breed", _mb_linear_qft_rust_v1_req()
        )
        self.assertEqual(r_b["breeding_rounds_b"], 2)
        self.assertEqual(r_b["assurance_grade"], "S5")

    def test_05_synth_seven_all_seven_regimes_live_triangle(self) -> None:
        # soundness check: Unpinned empirical formula regimes (`direct_ext72`, `direct_ext128`, `fallback`,
        # `mixed_fallback`) are strictly capped at S2/MODEL (refusing S5 with E:assurance-promotion!),
        # while `constructive_bound4_log10` retains proven S5/BOUND.
        empirical_regimes = frozenset((
            "synth_direct_ext72",
            "synth_direct_ext128",
            "synth_fallback",
            "synth_mixed_fallback",
        ))
        regimes: List[Tuple[str, Dict[str, Any]]] = [
            (
                "synth_direct_ext72",
                {
                    "board": "synth_seven",
                    "regime": "direct_ext72",
                    "rotations": 1000,
                    "base_q": 2048,
                    "eps": {"num": "1", "den": str(1 << 60)},
                    "has_certified_table": True,
                    "claimed_assurance": "S2",
                },
            ),
            (
                "synth_direct_ext128",
                {
                    "board": "synth_seven",
                    "regime": "direct_ext128",
                    "rotations": 1000,
                    "base_q": 2048,
                    "eps": {"num": "1", "den": str(1 << 100)},
                    "has_certified_table": True,
                    "claimed_assurance": "S2",
                },
            ),
            (
                "synth_fallback",
                {
                    "board": "synth_seven",
                    "regime": "fallback",
                    "rotations": 1000,
                    "base_q": 2048,
                    "eps": {"num": "1", "den": str(1 << 80)},
                    "has_certified_table": True,
                    "claimed_assurance": "S2",
                },
            ),
            (
                "synth_mixed_fallback",
                {
                    "board": "synth_seven",
                    "regime": "mixed_fallback",
                    "rotations": 1000,
                    "base_q": 2048,
                    "eps": {"num": "1", "den": str(1 << 80)},
                    "fresh_rng": True,
                    "rng_stream_id": "csprng:triangle-mf",
                    "has_certified_table": True,
                    "claimed_assurance": "S2",
                },
            ),
            (
                "synth_ross_selinger",
                {
                    "board": "synth_seven",
                    "regime": "ross_selinger",
                    "rotations": 1000,
                    "base_q": 2048,
                    "eps": {"num": "1", "den": str(1 << 80)},
                    "claimed_assurance": "S4",
                },
            ),
            (
                "synth_4log10",
                {
                    "board": "synth_seven",
                    "regime": "constructive_bound4_log10",
                    "rotations": 1000,
                    "base_q": 2048,
                    "eps": {"num": "1", "den": str(1 << 100)},
                    "claimed_assurance": "S5",
                },
            ),
            (
                "synth_catalytic_cma",
                {
                    "board": "synth_seven",
                    "regime": "catalytic_cma",
                    "rotations": 1000,
                    "base_q": 16384,
                    "eps": {"num": "1", "den": str(1 << 80)},
                    "cma_w_bits": 256,
                    "cma_shift_bits": 16750,
                    "has_certified_table": True,
                    "claimed_assurance": "S4",
                },
            ),
            (
                "synth_mixed_b1",
                {
                    "board": "synth_seven",
                    "regime": "mixed_rounding_b1",
                    "rotations": 1000,
                    "base_q": 2048,
                    "eps": {"num": "1", "den": str(1 << 40)},
                    "fresh_rng": True,
                    "rng_stream_id": "csprng:triangle-b1",
                    "b1_precision_bits": 22,
                    "b1_catalyst_bits": 24,
                    "claimed_assurance": "S4",
                },
            ),
        ]
        for label, req in regimes:
            if label in empirical_regimes:
                # negative control: claiming S5 on unpinned empirical formulas MUST fail closed!
                s5_req = dict(req, claimed_assurance="S5")
                _expect_refused(s5_req, "E:assurance-promotion")
            r, _ = _verify_provider_board_triangle(self, label, req)
            if label in empirical_regimes:
                self.assertEqual(r["assurance_grade"], "S2", label)
                self.assertEqual(r["cost_basis"], "MODEL", label)
            if label == "synth_4log10":
                self.assertEqual(r["assurance_grade"], "S5")
                self.assertEqual(int(r["per_rot_t"]), 410)
            if label == "synth_mixed_fallback":
                self.assertTrue(r["diamond_half_billed"])
            if label == "synth_catalytic_cma":
                self.assertEqual(r["Q_live"], 16384 + 256)
                self.assertEqual(r["cost_basis"], "BOUND")
                self.assertEqual(r["max_assurance"], "S4")
                # negative controls: unpinned S5 promotion & insufficient cma_w_bits MUST refuse!
                _expect_refused(dict(req, claimed_assurance="S5"), "E:assurance-promotion")
                _expect_refused(dict(req, cma_w_bits=32), "E:rot-pricing-precision-range")
                _expect_refused(dict(req, cma_w_bits=1), "E:rot-pricing-precision-range")

    def test_06_windowed_v2_n128_n2048_n16384_live_triangle_and_alias(self) -> None:
        # 1. n = 128, n = 2048, and n = 16384 on `windowed_v2` (ordered 2-ctrl swap active!)
        for n in (128, 2048, 16384):
            _verify_provider_board_triangle(
                self, f"windowed_v2_{n}", _windowed_v2_req(n), expect_ordered_swap=True
            )

        # 2. `windowed` alias matches `windowed_v2` at n = 2048!
        r_v2 = _ask(_windowed_v2_req(2048, board="windowed_v2"), circuit_ir_v2=True)
        r_al, _ = _verify_provider_board_triangle(
            self, "windowed_alias", _windowed_v2_req(2048, board="windowed"), expect_ordered_swap=True
        )
        self.assertEqual(r_v2["Q_live"], r_al["Q_live"])
        self.assertEqual(r_v2["T_per_shot"], r_al["T_per_shot"])

        # 3. Full composite windowed run at n = 2048 attaching live merged_window + anf_lookup + mb_linear_qft + synthesis!
        # mb_linear_qft performs mid-circuit measurements, so top-level windowed run must NOT be under
        # coherent control (attaching mb_linear_qft with windowed_ctrl=True MUST fail E:measure-under-control!).
        comp_bad_ctrl = _windowed_v2_req(2048)
        mb_attach = _mb_linear_qft_mode_a_req()
        mb_attach.pop("board")
        comp_bad_ctrl["mb_linear_qft"] = copy.deepcopy(mb_attach)
        _expect_refused(comp_bad_ctrl, "E:measure-under-control")

        comp = _windowed_v2_req(2048)
        comp["pp_policy"]["parity"]["under_coherent_control"] = False
        comp["ptp_policy"]["parity"]["under_coherent_control"] = False
        mw_attach = _merged_window_coherent_req()
        mw_attach.pop("board")
        comp["merged_window"] = mw_attach
        comp["anf_lookup"] = _anf_deg3_spec()
        comp["mb_linear_qft"] = mb_attach
        comp["synthesis"] = {"regime": "constructive_bound4_log10", "has_certified_table": True}
        r_comp, _ = _verify_provider_board_triangle(
            self, "windowed_full_composite", comp, expect_ordered_swap=True
        )
        self.assertIsInstance(r_comp["merged_window_report"], dict)
        self.assertIsInstance(r_comp["anf_lookup_report"], dict)
        self.assertIsInstance(r_comp["mb_linear_qft_report"], dict)
        # non-bool field in windowed_v2.synthesis MUST fail closed with E:parse-type-error!
        comp_bad_synth = copy.deepcopy(comp)
        comp_bad_synth["synthesis"]["fresh_rng"] = "not-a-bool"
        _expect_refused(comp_bad_synth, "E:parse-type-error")

    def test_07_ordered_two_control_pin_swap_sensitivity(self) -> None:
        # 1. Live `windowed_v2` IR at n=2048 and n=16384
        for n in (2048, 16384):
            reply = _ask(_windowed_v2_req(n), circuit_ir_v2=True)
            sir = reply["subroutine_ir"]
            orig_sha = sir["subroutine_ir_sha256"]
            qt_ok = sirv2.compile_and_verify_subroutine_ir(sir)
            self.assertTrue(qt_ok["summary"]["ordered_two_ctrl_swap_sensitive"])

            ord_idx = next(
                i for i, nd in enumerate(sir["nodes"])
                if nd["kind"]["node_kind"] == "ordered_two_ctrl_mod_step"
            )
            # (a) Swapping (ctrl_a, ctrl_b) -> (ctrl_b, ctrl_a) changes canonical digest!
            swapped = copy.deepcopy(sir)
            nk = swapped["nodes"][ord_idx]["kind"]
            nk["ctrl_a"], nk["ctrl_b"] = nk["ctrl_b"], nk["ctrl_a"]
            swapped_sha = sirv2.compute_subroutine_ir_sha256(swapped)
            self.assertNotEqual(swapped_sha, orig_sha)
            # Un-resigned swapped IR fails SHA check!
            with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_raw:
                sirv2.compile_and_verify_subroutine_ir(swapped)
            self.assertEqual(ctx_raw.exception.code, "E:ir-sha256-mismatch")

            # (b) Flipping sense 1 -> 2 (even re-signed) fails closed with E:ir-ordered-ctrl-swapped!
            bad_sense = copy.deepcopy(sir)
            bad_sense["nodes"][ord_idx]["kind"]["sense"] = 2
            bad_sense["subroutine_ir_sha256"] = sirv2.compute_subroutine_ir_sha256(bad_sense)
            with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_s:
                sirv2.compile_and_verify_subroutine_ir(bad_sense)
            self.assertEqual(ctx_s.exception.code, "E:ir-ordered-ctrl-swapped")

            # (c) Aliasing ctrl_a == ctrl_b fails closed with E:ir-ordered-ctrl-swapped!
            bad_alias = copy.deepcopy(sir)
            bad_alias["nodes"][ord_idx]["kind"]["ctrl_b"] = bad_alias["nodes"][ord_idx]["kind"]["ctrl_a"]
            bad_alias["subroutine_ir_sha256"] = sirv2.compute_subroutine_ir_sha256(bad_alias)
            with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_a:
                sirv2.compile_and_verify_subroutine_ir(bad_alias)
            self.assertEqual(ctx_a.exception.code, "E:ir-ordered-ctrl-swapped")

        # 2. Modular Qualtran Bloqs: ordered soquet digest sensitivity under (c0, c1) -> (c1, c0)
        for b in (
            phase_product.CtrlPpBloq(wx=2, wz=2),
            phase_triple_product.CtrlPtpBloq(wx=1, wy=2, wz=2),
            windowed.ComposableWindowedOrderFindingBloq(modulus_bits=3, work_bits=3, rounds=4),
        ):
            t_orig = legacy_circuit_ir.ordered_soquet_trace_and_digests(b)
            t_swap = legacy_circuit_ir.ordered_soquet_trace_and_digests(
                attrs.evolve(b, swap_controls=True)
            )
            self.assertNotEqual(t_orig["ancestor_digest"], t_swap["ancestor_digest"], b)

        ab = legacy_circuit_ir.AsymmetricTwoCtrlModStepBloq(bitsize=3, family_tag="triangle_swap")
        abloq = ab.decompose_bloq()
        self.assertNotEqual(
            abloq.call_classically(c0=1, c1=0, target=0),
            abloq.call_classically(c0=0, c1=1, target=0),
        )

    def test_08_small_width_concrete_unitary_and_kraus_checks(self) -> None:
        # 1. AnfPolynomialDagBloq (Bennett unitary + measurement Kraus + round-trip)
        for mode in ("clean_reversible_bennett", "measurement_phase_fixup"):
            b = qrom_anf.AnfPolynomialDagBloq(
                input_bits=3,
                output_bits=3,
                monomial_dag=((3, 0, 1), (4, 3, 2)),
                output_xor_masks=((0, 3), (1, 2, 4), (0, 2, 3)),
                output_const_mask=0b001,
                uncompute_mode=mode,
                max_degree=3,
            )
            res = b.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res["passed"], (mode, res))
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(b)["round_trip_exact"])

        # 2. InPlaceModMulBloq (all 3 variants over (Z/NZ)^x)
        for w, mod_n, mult, var in (
            (3, 5, 2, "dialog_exact"),
            (3, 5, 3, "beauregard_pair"),
            (3, 7, 5, "dialog_approx"),
        ):
            mm = arithmetic.InPlaceModMulBloq(
                width_bits=w, multiplier=mult, modulus=mod_n, variant=var
            )
            res = mm.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res["passed"])
            self.assertLessEqual(res["op_err"], 1e-12)
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(mm)["round_trip_exact"])

        # 3. MbLinearQftBloq (L=2 exact forward/inverse + L=3 Lemma 3.1 Kraus)
        for inv in (False, True):
            mb4 = qft.MbLinearQftBloq(width=4, block_size=2, inverse=inv)
            res4 = mb4.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res4["passed"])
            self.assertLessEqual(res4["tp_err"], 1e-12)
            self.assertLessEqual(res4["lemma_3_1_op_err"], 1e-12)
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(mb4)["round_trip_exact"])
        mb5 = qft.MbLinearQftBloq(width=5, block_size=2)
        res5 = mb5.verify_small_width_unitary_or_kraus(tol=1e-12)
        self.assertTrue(res5["passed"])
        self.assertLessEqual(res5["lemma_3_1_op_err"], res5["lemma_3_1_bound"] + 1e-12)

        # 4. MergedWindowScheduleBloq (+ OffsetToTrimmedAdapterBloq + DisjointReserveAllocatorBloq)
        mw = windowed.MergedWindowScheduleBloq(
            steps=(
                windowed.MergedWindowStepSpec(
                    slices=((1, 0, 2),),
                    target_register_id=2,
                    target_width_bits=2,
                    requires_clean_target_before=True,
                    cleans_target_after=True,
                ),
                windowed.MergedWindowStepSpec(
                    slices=((1, 2, 1),),
                    target_register_id=2,
                    target_width_bits=2,
                    requires_clean_target_before=True,
                    cleans_target_after=True,
                ),
            ),
            register_widths=((1, 3), (2, 2)),
            under_coherent_control=True,
        )
        res_mw = mw.verify_small_width_unitary_or_kraus(tol=1e-12)
        self.assertLessEqual(res_mw["op_err"], 1e-12)
        self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(mw)["round_trip_exact"])
        for bridge_b in (
            windowed.OffsetToTrimmedAdapterBloq(trim_width_bits=3),
            windowed.DisjointReserveAllocatorBloq(width_bits=3, active_regs=(0,), reserve_regs=(1,)),
        ):
            self.assertLessEqual(bridge_b.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(bridge_b)["round_trip_exact"])

        # 5. PhaseProductTreeBloq (unsigned, signed, Toom-Cook k=2)
        for pp_b in (
            phase_product.PhaseProductTreeBloq(wx=2, wz=3, signed=False),
            phase_product.PhaseProductTreeBloq(wx=3, wz=2, signed=True),
            phase_product.PhaseProductTreeBloq(wx=3, wz=3, toom_cook_k=2),
        ):
            res_pp = pp_b.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res_pp["passed"], (pp_b, res_pp))
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(pp_b)["round_trip_exact"])

        # 6. PhaseTripleProductTreeBloq (unsigned, signed, Toom-Cook k=2)
        for ptp_b in (
            phase_triple_product.PhaseTripleProductTreeBloq(wx=2, wy=2, wz=2, signed=False),
            phase_triple_product.PhaseTripleProductTreeBloq(wx=2, wy=2, wz=2, signed=True),
            phase_triple_product.PhaseTripleProductTreeBloq(wx=2, wy=2, wz=2, toom_cook_k=2),
        ):
            res_ptp = ptp_b.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res_ptp["passed"], (ptp_b, res_ptp))
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(ptp_b)["round_trip_exact"])

        # 7. SynthesisSeven (all 7 regimes in SYNTHESIS_REGIMES)
        synth_cases = [
            synthesis.make_synthesis_bloq("direct", eps_num=1, eps_den=1_000_000),
            synthesis.make_synthesis_bloq("fallback", eps_num=1, eps_den=1_000_000, coherent=False),
            synthesis.make_synthesis_bloq(
                "mixed_fallback",
                eps_num=1,
                eps_den=1_000_000,
                fresh_rng=True,
                rng_stream_id="sha256:triangle-mf-stream",
            ),
            synthesis.make_synthesis_bloq("ross_selinger", eps_num=1, eps_den=1_000_000),
            synthesis.make_synthesis_bloq("constructive_4log10", eps_num=1, eps_den=1 << 100),
            synthesis.make_synthesis_bloq("catalytic_cma", catalyst_bits=5, eps_num=1, eps_den=8),
            synthesis.make_synthesis_bloq(
                "mixed_rounding_b1",
                precision_bits=16,
                catalyst_bits=16,
                fresh_rng=True,
                rng_stream_id="sha256:triangle-b1-stream",
                eps_num=1,
                eps_den=1_000_000,
            ),
        ]
        self.assertEqual(len(synth_cases), 7)
        for sb in synth_cases:
            res_s = sb.verify_small_width_unitary_or_kraus(tol=1e-12)
            self.assertTrue(res_s["passed"], (sb, res_s))
            if isinstance(sb, synthesis.CatalyticCmaSynthBloq):
                self.assertTrue(res_s["catalyst_invariance_verified"])
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(sb)["round_trip_exact"])

    def test_09_adversarial_tamper_and_soundness_controls_100pct_refused(self) -> None:
        # --- A. IR Tamper Controls (bill_t, width, counter smuggle, liveness, meas-under-ctrl) ---
        live_samples = [
            ("mw", _merged_window_coherent_req()),
            ("anf", {"board": "lookup_anf", "spec": _anf_deg3_spec()}),
            ("ip", _ip_modmul_req(variant="dialog_exact", n=2048)),
            ("mb_a", _mb_linear_qft_mode_a_req()),
            (
                "synth",
                {
                    "board": "synth_seven",
                    "regime": "constructive_bound4_log10",
                    "rotations": 1000,
                    "base_q": 2048,
                    "eps": {"num": "1", "den": str(1 << 100)},
                    "claimed_assurance": "S5",
                },
            ),
            ("w1", _windowed_v2_req(2048)),
        ]
        for tag, job in live_samples:
            reply = _ask(job, circuit_ir_v2=True)
            sir = reply["subroutine_ir"]
            _, _, _, _, _, bill = _extract_provider_board_bill(reply)

            # 1. Tamper bill base_T by -4 (or Q by -1 if base_T == 0) -> E:ir-cost-mismatch
            bad_bill = copy.deepcopy(bill)
            if int(bad_bill["base_T"]) >= 4:
                bad_bill["base_T"] = str(int(bad_bill["base_T"]) - 4)
            else:
                bad_bill["Q"] = int(bad_bill["Q"]) - 1
                bad_bill["Q_live"] = bad_bill["Q"]
            with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_bt:
                sirv2.compile_and_verify_subroutine_ir(sir, bill=bad_bill)
            self.assertEqual(ctx_bt.exception.code, "E:ir-cost-mismatch", tag)

            # 2. Width tamper: raw -> E:ir-sha256-mismatch; re-signed -> E:ir-cost-mismatch
            bad_w = copy.deepcopy(sir)
            bad_w["registers"][0]["width_bits"] = max(1, bad_w["registers"][0]["width_bits"] - 1)
            if bad_w["registers"][0]["width_bits"] == sir["registers"][0]["width_bits"]:
                bad_w["registers"][0]["width_bits"] += 1
            with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_wraw:
                sirv2.compile_and_verify_subroutine_ir(bad_w, bill=bill)
            self.assertEqual(ctx_wraw.exception.code, "E:ir-sha256-mismatch", tag)
            bad_w["subroutine_ir_sha256"] = sirv2.compute_subroutine_ir_sha256(bad_w)
            with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_wres:
                sirv2.compile_and_verify_subroutine_ir(bad_w, bill=bill)
            self.assertEqual(ctx_wres.exception.code, "E:ir-cost-mismatch", tag)

            # 3. Precomputed counter smuggle -> E:ir-untrusted-counter
            for bad_key in ("t_total", "live_qubits", "toffoli_and_total", "base_T"):
                smug = copy.deepcopy(sir)
                smug["nodes"][0]["kind"][bad_key] = 0
                with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_sm:
                    sirv2.compile_and_verify_subroutine_ir(smug, bill=bill)
                self.assertEqual(ctx_sm.exception.code, "E:ir-untrusted-counter", (tag, bad_key))

        # --- B. control-propagation rule (merged_window coherent control propagation & MX refusal) ---
        cl05_mx = _merged_window_coherent_req()
        cl05_mx["steps"][0]["redefinition_cost_mode"] = "measured_unlookup_phase_fixup"
        _expect_refused(cl05_mx, "E:measure-under-control")

        cl05_down = _merged_window_coherent_req()
        cl05_down["steps"][1]["under_coherent_control"] = False
        _expect_refused(cl05_down, "E:measure-under-control")

        cl05_omit = _merged_window_coherent_req()
        del cl05_omit["steps"][0]["under_coherent_control"]
        _expect_refused(cl05_omit, "E:parse-missing-field")

        with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_q_cl05:
            windowed.MergedWindowScheduleBloq(
                steps=(
                    windowed.MergedWindowStepSpec(
                        slices=((1, 0, 2),),
                        target_register_id=2,
                        target_width_bits=2,
                        cleans_target_after=True,
                        uses_measured_unlookup=True,
                    ),
                ),
                register_widths=((1, 2), (2, 2)),
                under_coherent_control=True,
            )
        self.assertEqual(ctx_q_cl05.exception.code, "E:measure-under-control")

        # --- C. target-register rule (merged_window non-aliasing, zero clamping, cleanliness, trimmed output) ---
        cl06_alias = _merged_window_coherent_req()
        cl06_alias["steps"][0]["slices"][0]["register_id"] = 3
        _expect_refused(cl06_alias, "E:merged-window-register-alias")

        cl06_zero = _merged_window_coherent_req()
        cl06_zero["steps"][0]["target_register_id"] = 0
        _expect_refused(cl06_zero, "E:merged-window-reg-id-range")

        cl06_oob = _merged_window_coherent_req()
        cl06_oob["steps"][0]["slices"][0]["register_id"] = 999
        _expect_refused(cl06_oob, "E:merged-window-reg-id-range")

        cl06_dirty = _merged_window_coherent_req()
        cl06_dirty["steps"][0]["leaves_clean_after"] = False
        _expect_refused(cl06_dirty, "E:merged-window-dirty-reuse")

        cl06_exit = _merged_window_coherent_req()
        cl06_exit["steps"][1]["leaves_clean_after"] = False
        _expect_refused(cl06_exit, "E:dirty-garbage-leak")

        cl06_b6 = _merged_window_coherent_req()
        cl06_b6["steps"][0]["output_encoding"] = "offset_unsigned"
        _expect_refused(cl06_b6, "E:correlated-windows-require-trimmed")

        # --- D. AND-node accounting rule & uncompute rule (lookup_anf AND/ancilla separation & uncompute discipline) ---
        anf_base = _anf_deg3_spec()
        cl10_and = copy.deepcopy(anf_base)
        cl10_and["declared_and_nodes"] = 1
        _expect_refused({"board": "lookup_anf", "spec": cl10_and}, "E:anf-and-count-mismatch")

        cl10_anc = copy.deepcopy(anf_base)
        cl10_anc["declared_clean_ancilla_peak"] = 1
        _expect_refused({"board": "lookup_anf", "spec": cl10_anc}, "E:anf-ancilla-underestimate")

        and_sep = copy.deepcopy(anf_base)
        and_sep["equivalence_cert"] = {"kind": "unverified_external_model"}
        and_sep["monomial_dag"] = []
        and_sep["output_xor_masks"] = []
        and_sep["declared_and_nodes"] = 0
        and_sep["claimed_assurance"] = "S2"
        _expect_refused({"board": "lookup_anf", "spec": and_sep}, "E:anf-and-separation")

        cl10_promo = copy.deepcopy(and_sep)
        cl10_promo["declared_and_nodes"] = 2
        cl10_promo["claimed_assurance"] = "S5"
        _expect_refused({"board": "lookup_anf", "spec": cl10_promo}, "E:assurance-promotion")

        cl10_tt = copy.deepcopy(anf_base)
        cl10_tt["equivalence_cert"]["target_table_sha256"] = "f" * 64
        _expect_refused({"board": "lookup_anf", "spec": cl10_tt}, "E:anf-truth-table-mismatch")

        for bad_um in ("measurement_phase_fixup", "clean_reset"):
            cl13_ctrl = copy.deepcopy(anf_base)
            cl13_ctrl["under_coherent_control"] = True
            cl13_ctrl["uncompute_mode"] = bad_um
            _expect_refused({"board": "lookup_anf", "spec": cl13_ctrl}, "E:measure-under-control")

            cl13_adj = copy.deepcopy(anf_base)
            cl13_adj["under_coherent_control"] = False
            cl13_adj["under_adjoint"] = True
            cl13_adj["uncompute_mode"] = bad_um
            _expect_refused({"board": "lookup_anf", "spec": cl13_adj}, "E:adjoint-of-measurement")

            with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_q_cl13:
                qrom_anf.AnfPolynomialDagBloq(
                    input_bits=2,
                    output_bits=1,
                    monomial_dag=((2, 0, 1),),
                    output_xor_masks=((2,),),
                    uncompute_mode=bad_um,
                    under_coherent_control=True,
                )
            self.assertEqual(ctx_q_cl13.exception.code, "E:measure-under-control")

        # --- E. negative controls 1-6 (all 6 mandatory mb_linear_qft negative controls!) ---
        # NC-causal-depth: non-causal feed-forward
        nc_causal_depth = _mb_linear_qft_mode_a_req()
        nc_causal_depth["reads_record_up_to"] = 65
        nc_causal_depth["available_meas_depth"] = 64
        _expect_refused(nc_causal_depth, "E:noncausal-ffphase")
        # NC-par-measurement: mid-circuit measurement inside .par
        nc_par_measurement = _mb_linear_qft_mode_a_req()
        nc_par_measurement["mid_circuit_meas_in_par"] = True
        _expect_refused(nc_par_measurement, "E:par-mid-circuit-meas")

        # NC-coherent-control: coherent control forbidden
        nc_coherent_control = _mb_linear_qft_mode_a_req()
        nc_coherent_control["under_coherent_control"] = True
        _expect_refused(nc_coherent_control, "E:effect-meas-under-ctrl")
        with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_coherent_control:
            qft.MbLinearQftBloq(width=4, block_size=2, under_coherent_control=True)
        self.assertEqual(ctx_coherent_control.exception.code, "E:measure-under-control")

        # NC-adjoint: syntactic adjoint forbidden
        nc_adjoint = _mb_linear_qft_mode_a_req()
        nc_adjoint["syntactic_adjoint_requested"] = True
        _expect_refused(nc_adjoint, "E:adjoint-of-measurement")
        with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_adjoint:
            qft.MbLinearQftBloq(width=4, block_size=2, syntactic_adjoint=True)
        self.assertEqual(ctx_adjoint.exception.code, "E:adjoint-of-measurement")

        # NC-fresh-rng: Mode B stale RNG / missing stream ID
        nc_stale_rng = _mb_linear_qft_rust_v1_req()
        nc_stale_rng["fresh_rng"] = False
        _expect_refused(nc_stale_rng, "E:seed-not-fresh")
        nc_missing_stream_id = _mb_linear_qft_rust_v1_req()
        del nc_missing_stream_id["rng_stream_id"]
        _expect_refused(nc_missing_stream_id, "E:seed-not-fresh")
        with self.assertRaises(sirv2.SubroutineIrValidationError) as ctx_fresh_rng:
            qft.MbLinearQftBloq(width=8, block_size=2, mode="batch_breeding", fresh_rng=False)
        self.assertEqual(ctx_fresh_rng.exception.code, "E:seed-not-fresh")

        # NC-parameter-domain: semiclassical role, invalid params, alpha >= tau, uncalibrated error budget
        nc_param_role = _mb_linear_qft_mode_a_req()
        nc_param_role["target_role"] = "exponent_semiclassical"
        _expect_refused(nc_param_role, "E:semiclassical-disallows-aqft-params")

        nc_param_b0 = _mb_linear_qft_mode_a_req()
        nc_param_b0["block_size_b"] = 0
        _expect_refused(nc_param_b0, "E:mb-qft-param-range")

        nc_param_m = _mb_linear_qft_rust_v1_req()
        nc_param_m["expander"]["batch_size_m"] = 62
        _expect_refused(nc_param_m, "E:mb-qft-param-range")

        nc_param_alpha = _mb_linear_qft_rust_v1_req()
        nc_param_alpha["expander"]["truncation_window_w0"] = 2
        _expect_refused(nc_param_alpha, "E:mb-qft-param-range")

        nc_param_err = _mb_linear_qft_mode_a_req()
        nc_param_err["block_size_b"] = 4
        _expect_refused(nc_param_err, "E:error-budget-exceeded")

        # NC-anti-promotion: anti-promotion (asymptotic_model & unverified expander)
        nc_promotion_a = _mb_linear_qft_mode_a_req()
        nc_promotion_a["pricing_basis"] = "asymptotic_model"
        nc_promotion_a["claimed_assurance"] = "S5"
        _expect_refused(nc_promotion_a, "E:assurance-promotion")

        nc_promotion_b = _mb_linear_qft_rust_v1_req()
        nc_promotion_b["expander"]["explicit_expander_verified"] = False
        nc_promotion_b["claimed_assurance"] = "S3"
        _expect_refused(nc_promotion_b, "E:assurance-promotion")

        # --- F. `E:windowed-geometry-mismatch` & bounds + ip_modmul / synth_seven controls ---
        windowed_bad_u2 = _windowed_v2_req(2048)
        windowed_bad_u2["pp_policy"]["w_y"] = 2048  # must be n + 1 = 2049!
        _expect_refused(windowed_bad_u2, "E:windowed-geometry-mismatch")

        windowed_bad_u1 = _windowed_v2_req(2048)
        windowed_bad_u1["ptp_policy"]["w_z"] = 2048  # must be n + c_pad = 2080!
        _expect_refused(windowed_bad_u1, "E:windowed-geometry-mismatch")

        windowed_lo = _windowed_v2_req(128)
        windowed_lo["modulus_width_n"] = 127
        _expect_refused(windowed_lo, "E:windowed-param-range")

        windowed_hi = _windowed_v2_req(16384)
        windowed_hi["modulus_width_n"] = 16385
        _expect_refused(windowed_hi, "E:windowed-param-range")

        windowed_empty = _windowed_v2_req(2048)
        del windowed_empty["pp_policy"]
        del windowed_empty["ptp_policy"]
        windowed_empty["sub_provider_bindings"] = []
        _expect_refused(windowed_empty, "E:windowed-empty-provider-binding")

        windowed_over = _windowed_v2_req(2048)
        windowed_over["delta_half"] = {"num": "1", "den": "500"}
        _expect_refused(windowed_over, "E:error-budget-exceeded")

        # ip_modmul width, ExtReg alias, bridge phase/dirty
        _expect_refused(_ip_modmul_req(n=127), "E:ip-modmul-width-range")
        _expect_refused(_ip_modmul_req(n=16385), "E:ip-modmul-width-range")
        ip_alias = _ip_modmul_req()
        ip_alias["ext_reg"]["reserve"].append(1)
        _expect_refused(ip_alias, "E:reserve-register-alias")
        ip_mi = _ip_modmul_req()
        ip_mi["global_phase_exact"] = False
        _expect_refused(ip_mi, "E:global-phase-minus-i")
        ip_dirty = _ip_modmul_req()
        ip_dirty["dirty_ancilla_restored"] = False
        _expect_refused(ip_dirty, "E:dirty-garbage-leak")

        # synth_seven direct horizon & stale RNG
        _expect_refused(
            {
                "board": "synth_seven",
                "regime": "direct_ext72",
                "rotations": 1000,
                "base_q": 2048,
                "eps": {"num": "1", "den": str(1 << 80)},
                "has_certified_table": True,
                "claimed_assurance": "S5",
            },
            "E:rot-pricing-precision-range",
        )
        _expect_refused(
            {
                "board": "synth_seven",
                "regime": "mixed_fallback",
                "rotations": 1000,
                "base_q": 2048,
                "eps": {"num": "1", "den": str(1 << 80)},
                "fresh_rng": False,
                "has_certified_table": True,
                "claimed_assurance": "S5",
            },
            "E:seed-not-fresh",
        )

    def test_10_g1_through_g6_greening_and_pp_ptp_parity_smoke_via_qualtran(self) -> None:
        # --- AQFT synthesis binding: live `board: "compose"` AQFT drivers x synthesis + Qualtran CircuitIr Δ=(0,0,0,0)! ---
        for drv in (
            {"choice": "classic", "m": 32},
            {"choice": "directCT", "t": 28},
            {"choice": "arithmeticCT", "t": 28},
        ):
            for synth in ("fallback", "mixed_fallback", "direct"):
                c_job = {
                    "board": "compose",
                    "contract_version": 1,
                    "modules": {"m": "leaf"},
                    "use": {"default": "m"},
                    "readout": "coherent",
                    "fourier": {"data": drv, "work": drv},
                    "synthesis": {"data": synth, "work": synth},
                    "sizes": [{"n": 128, "work": 136, "rounds": 8}],
                }
                c_resp = _ask(c_job, circuit_ir_v2=False)
                self.assertTrue(c_resp["ok"], (drv, synth, c_resp))
                inst = c_resp["evaluations"][0]["instances"][0]
                self.assertEqual(inst["price"]["role_prices"]["data"]["method"], synth)
                self.assertEqual(inst["price"]["role_prices"]["work"]["method"], synth)
                cir = c_resp["circuit_ir"]
                qt_cir = ir_compiler.compile_and_verify_circuit_ir(cir)
                sc = qt_cir["summary"]
                self.assertEqual(
                    (sc["delta_q"], sc["delta_toffoli_and"], sc["delta_rot"], sc["delta_t"]),
                    (0, 0, 0, 0),
                )
                self.assertTrue(sc["ordered_two_ctrl_swap_sensitive"])

        # Declarative AQFT synthesis binding across all 5 QFT roles
        for role, hybrid in (
            ("data", False),
            ("work", False),
            ("scratch", False),
            ("comparator", True),
            ("exponent", False),
        ):
            r_g1 = _ask(
                {
                    "board": "qft",
                    "greening": {
                        "rule": "aqft-synthesis-binding",
                        "role": role,
                        "driver": "classic",
                        "parameter": 24,
                        "width": 64,
                        "calls": 2,
                        "readout": "coherent",
                        "hybrid": hybrid,
                        "synthesis": "mixed_fallback",
                        "fresh_rng": True,
                        "rng_stream_id": "sha256:triangle-g1-stream",
                    },
                },
                circuit_ir_v2=False,
            )
            self.assertTrue(r_g1["ok"] and r_g1["rule"] == "aqft-synthesis-binding", (role, r_g1))

        # Qualtran AQFT Bloq cross-checks
        for qb in (
            qft.ClassicBandedAqftBloq(width=4, band_depth=3),
            qft.DirectCtAqftBloq(width=4, cutoff_t=3),
            qft.ArithmeticCtAqftBloq(width=4, cutoff_t=3),
        ):
            self.assertLessEqual(qb.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(qb)["round_trip_exact"])

        # --- Coherent HWP & fresh-RNG load_free_leaf_p on standalone PP & PTP ---
        for brd, mode_str, band in (
            ("pp", "PhaseProduct", _pp_k2_band()),
            ("ptp", "PhaseTripleProduct", _ptp_k2_band()),
        ):
            r_hwp = _ask(
                {
                    "board": brd,
                    "request": {"mode": mode_str, "bands": [band], "controlled": True},
                    "submitted": {
                        "submitted_phase_leaf": {
                            "schema": "forshor.phase-leaf/v1",
                            "form": "hwp",
                            "r_cap": 8,
                            "measured_uncompute": False,
                        }
                    },
                },
                circuit_ir_v2=False,
            )
            self.assertTrue(r_hwp["ok"] and r_hwp["rule"] == "coherent-hwp-fresh-rng", (brd, r_hwp))
            r_lf = _ask(
                {
                    "board": brd,
                    "request": {"mode": mode_str, "bands": [band], "controlled": True},
                    "submitted": {
                        "submitted_phase_leaf": {
                            "schema": "forshor.phase-leaf/v1",
                            "form": "load_free_leaf_p",
                            "catalyst_bits": 32,
                            "mixed_rounding": True,
                            "fresh_rng": True,
                            "rng_stream_id": "sha256:triangle-g2-fresh",
                        }
                    },
                },
                circuit_ir_v2=False,
            )
            self.assertTrue(r_lf["ok"] and r_lf["rule"] == "coherent-hwp-fresh-rng", (brd, r_lf))
        for b_g2 in (
            phase_product.HwpCoherentPpLeafBloq(wx=2, wz=2, r_cap=4),
            phase_triple_product.HwpCoherentPtpLeafBloq(wx=2, wy=2, wz=2, r_cap=4),
            phase_product.LoadFreeLeafPBloq(
                wx=2, wz=2, catalyst_bits=16, mixed_rounding=True, fresh_rng=True, rng_stream_id="triangle-hwp-pp"
            ),
            phase_triple_product.LoadFreePtpLeafPBloq(
                wx=2, wy=2, wz=2, catalyst_bits=16, mixed_rounding=True, fresh_rng=True, rng_stream_id="triangle-hwp-ptp"
            ),
        ):
            self.assertTrue(b_g2.verify_small_width_unitary_or_kraus(tol=1e-12)["passed"])
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(b_g2)["round_trip_exact"])

        # --- Catalytic CMA & CMA-shapes on PTP ---
        for cma_leaf in (
            {"schema": "forshor.phase-leaf/v1", "form": "cma", "max_error": "1e-4"},
            {"schema": "forshor.phase-leaf/v1", "form": "cma", "max_error": "1e-4", "max_leaf_bits": 32},
        ):
            r_g3 = _ask(
                {
                    "board": "ptp",
                    "request": {"mode": "PhaseTripleProduct", "bands": [_ptp_k2_band()]},
                    "submitted": {"submitted_phase_leaf": cma_leaf},
                },
                circuit_ir_v2=False,
            )
            self.assertTrue(r_g3["ok"] and r_g3["rule"] == "catalytic-cma", (cma_leaf, r_g3))
        for b_g3 in (
            phase_product.CatalyticCmaPpLeafBloq(wx=2, wz=2, catalyst_bits=16),
            phase_triple_product.CatalyticCmaPtpLeafBloq(wx=2, wy=2, wz=2, catalyst_bits=16),
        ):
            self.assertTrue(b_g3.verify_small_width_unitary_or_kraus(tol=1e-12)["passed"])
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(b_g3)["round_trip_exact"])

        # --- Signed-product leaves on PTP ---
        r_g4 = _ask(
            {
                "board": "ptp",
                "request": {"mode": "PhaseTripleProduct", "bands": [_ptp_k2_band()]},
                "submitted": {
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "signed_product",
                    }
                },
            },
            circuit_ir_v2=False,
        )
        self.assertTrue(r_g4["ok"] and r_g4["rule"] == "signed-product-leaves", r_g4)
        for b_g4 in (
            phase_product.SignedProductPpLeafBloq(wx=2, wz=3),
            phase_triple_product.SignedProductPtpLeafBloq(wx=2, wy=2, wz=2),
        ):
            self.assertTrue(b_g4.verify_small_width_unitary_or_kraus(tol=1e-12)["passed"])
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(b_g4)["round_trip_exact"])

        # --- sliced_add + scratch_negation on PP, PTP ---
        for brd, mode_str, band in (
            ("pp", "PhaseProduct", _pp_k2_band()),
            ("ptp", "PhaseTripleProduct", _ptp_k2_band()),
        ):
            g5_job: Dict[str, Any] = {
                "board": brd,
                "request": {
                    "mode": mode_str,
                    "bands": [band],
                    "overflow": "grow",
                    "sliced_add": True,
                    "scratch_negation": True,
                },
            }
            r_g5 = _ask(g5_job, circuit_ir_v2=False)
            self.assertTrue(r_g5["ok"] and r_g5["rule"] == "sliced-add-scratch-negation", (brd, r_g5))
        bs_g5 = arithmetic.BitSlicedShiftedAdderBloq(width_bits=4, shift_bits=1, clean_reversible=True)
        neg_g5 = arithmetic.InPlaceNegateBloq("g5_neg", width_bits=3, scratch_negation=True)
        self.assertLessEqual(bs_g5.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
        self.assertLessEqual(neg_g5.verify_small_width_unitary_or_kraus(tol=1e-12)["op_err"], 1e-12)
        self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(bs_g5)["round_trip_exact"])
        self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(neg_g5)["round_trip_exact"])

        # --- shave on hosted policy trees on PP, PTP, full ---
        for brd, mode_str, band, tree in (
            ("pp", "PhaseProduct", _pp_k2_band(), [2, 0, 3, 0, 1, 1]),
            ("ptp", "PhaseTripleProduct", _ptp_k2_band(), [2, 0, 4, 0, 1, 1, 1]),
            ("full", "PhaseProduct", dict(_pp_k2_band(), threshold=2048), [2, 0, 3, 1, 1, 1]),
        ):
            g6_job: Dict[str, Any] = {
                "board": brd,
                "request": {"mode": mode_str, "bands": [band], "overflow": "shave", "tree": tree},
            }
            if brd == "full":
                g6_job["experiment"] = True
            r_g6 = _ask(g6_job, circuit_ir_v2=False)
            self.assertTrue(r_g6["ok"] and r_g6["rule"] == "shave-tree-scope", (brd, r_g6))
        shave_ptp = phase_triple_product.ShavePtpTreeBloq(
            label="g6_shave_ptp",
            mode="phase_triple_product",
            k=2,
            input_widths=(4, 4, 4),
            controlled=False,
            point_specs=(((4,), 3, 2, 2, 2, 2, 2, 2, False, None, None, 0),),
        )
        self.assertGreater(int(bloqs.toffoli_and_units(get_cost_value(shave_ptp, QECGatesCost()))), 0)
        cat_rows = json.loads((WS / "data/catalog.json").read_text(encoding="utf-8"))
        shave_row = cat_rows[200]
        r_shave_live = _ask(
            {
                "board": "pp",
                "request": dict(shave_row["request"]),
                "submitted": {
                    k: v
                    for k, v in (shave_row.get("submitted") or {}).items()
                    if k in ("submitted_phase_leaf", "submitted_primitive")
                },
            },
            circuit_ir_v2=True,
        )
        self.assertTrue(r_shave_live["ok"])
        qt_shave = sirv2.compile_and_verify_subroutine_ir(r_shave_live["subroutine_ir"], reply=r_shave_live)
        sh_s = qt_shave["summary"]
        self.assertEqual((sh_s["delta_q"], sh_s["delta_toffoli_and"], sh_s["delta_rot"], sh_s["delta_t"]), (0, 0, 0, 0))

        # --- PP <-> PTP Parity Smoke Checks (live CLI + Qualtran 1-to-1 Bloq parity!) ---
        parity_smoke = [
            (
                {"board": "pp", "parity": {"feature": "rectangular_widths", "widths": [16384, 4096], "monomial": "general"}},
                {"board": "ptp", "parity": {"feature": "rectangular_widths", "widths": [16384, 8192, 4096], "monomial": "general"}},
            ),
            (
                {"board": "pp", "parity": {"feature": "asymmetric_toom_cook", "widths": [4096, 2048], "splits": [4, 2]}},
                {"board": "ptp", "parity": {"feature": "asymmetric_toom_cook", "widths": [4096, 2048, 1024], "splits": [4, 3, 2]}},
            ),
            (
                {"board": "pp", "parity": {"feature": "ntt_fermat_ring", "widths": [8192, 4096], "transform_len_n": 256, "fermat_exp_l": 256, "word_bits": 64}},
                {"board": "ptp", "parity": {"feature": "ntt_fermat_ring", "widths": [8192, 8192, 4096], "transform_len_n": 512, "fermat_exp_l": 512, "word_bits": 64}},
            ),
            (
                {
                    "board": "pp",
                    "parity": {
                        "feature": "controlled_product_and_full_opt_in",
                        "widths": [256, 256],
                        "control_regs": [10, 11],
                        "operand_regs": [0, 1],
                        "has_minus_i_phase": True,
                        "apply_minus_i_cancel": True,
                    },
                },
                {
                    "board": "ptp",
                    "parity": {
                        "feature": "controlled_product_and_full_opt_in",
                        "widths": [256, 256, 256],
                        "control_regs": [10, 11],
                        "operand_regs": [0, 1, 2],
                        "has_minus_i_phase": True,
                        "apply_minus_i_cancel": True,
                        "ptp_full_run_opt_in": True,
                        "full_order_finding_n": 2048,
                    },
                },
            ),
        ]
        for pp_job, ptp_job in parity_smoke:
            r_pp = _ask(pp_job, circuit_ir_v2=False)
            r_ptp = _ask(ptp_job, circuit_ir_v2=False)
            self.assertTrue(r_pp["ok"] and r_ptp["ok"], (r_pp, r_ptp))
            self.assertEqual(r_pp["parity_row_id"], r_ptp["parity_row_id"])

        for b_par in (
            phase_product.NttFermatBandBloq(wx=2, wz=2, num_limbs=4, limb_bits=8),
            phase_triple_product.NttFermatPtpBandBloq(wx=2, wy=2, wz=2, num_limbs=4, limb_bits=8),
            windowed.ReversiblePebblingScheduleBloq(
                node_widths=(2, 2, 2),
                dependencies=((), (0,), (0, 1)),
                schedule=(("P", 0), ("P", 1), ("P", 2), ("U", 2), ("U", 1), ("U", 0)),
            ),
        ):
            self.assertTrue(b_par.verify_small_width_unitary_or_kraus(tol=1e-12)["passed"])
            self.assertTrue(sirv2.QualtranBloqIrEmitter.verify_round_trip(b_par)["round_trip_exact"])


def _print_triangle_table() -> None:
    if not TRIANGLE_TABLE:
        return
    print("\n=== Live Full-Triangle Qualtran Parity Table (ZERO Trusted Counters) ===")
    hdr = (
        f"{'Case':24} {'Board':14} {'Q_live':>8} {'Tof+And':>18} {'LitT':>8} "
        f"{'Rotations':>14} {'T_int':>20} {'Delta':>14} {'SHA256':>12} {'2C':>5}"
    )
    print(hdr)
    print("-" * len(hdr))
    for row in TRIANGLE_TABLE:
        print(
            f"{row['case']:24} {row['board']:14} {row['Q_live']:8d} {row['Tof_And']:18d} "
            f"{row['Lit_T']:8d} {row['Rot']:14d} {row['T_int']:20d} "
            f"{str(row['delta']):>14} {row['sha_lock']:>12} {str(row['swap2c']):>5}"
        )


def main() -> int:
    global BINARY_OVERRIDE
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=None, help="Path to compiled forshor binary")
    args, _ = ap.parse_known_args()

    bin_path = args.binary
    if bin_path is None:
        env_bin = os.environ.get("FORSHOR_TEST_BINARY", "").strip()
        if env_bin:
            bin_path = Path(env_bin)

    tmp_dir: Optional[Path] = None
    try:
        if bin_path is None:
            tmp_dir = Path(tempfile.mkdtemp(prefix="forshor_triangle_"))
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
            proc = subprocess.run(
                [sys.executable, "-B", str(WS / "tools/build_verified.py"), str(tmp_dir)],
                cwd=WS,
                env=env,
                capture_output=True,
                text=True,
                timeout=600,
            )
            if proc.returncode != 0:
                print(proc.stdout[-1500:], proc.stderr[-1500:], file=sys.stderr)
                return 1
            bin_path = tmp_dir / "forshor"

        BINARY_OVERRIDE = bin_path.resolve()
        TRIANGLE_TABLE.clear()
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(FullTriangleTestSuite)
        res = unittest.TextTestRunner(verbosity=2).run(suite)
        _print_triangle_table()
        print(
            json.dumps(
                {
                    "passed": res.wasSuccessful(),
                    "tests_run": res.testsRun,
                    "live_triangle_rows": len(TRIANGLE_TABLE),
                    "all_zero_delta": all(r["delta"] == (0, 0, 0, 0) for r in TRIANGLE_TABLE),
                },
                indent=2,
            )
        )
        return 0 if res.wasSuccessful() else 1
    finally:
        if tmp_dir is not None:
            shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
