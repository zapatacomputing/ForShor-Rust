"""Merged controlled taps (`tap_merge`/`u4_merge`) on the compose and product boards, and fail-closed `module_node_option_ignored`."""

import copy
import json
import os
import subprocess

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIXTURES = os.path.join(ROOT, "oracle", "fixtures")


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run(
        [_bin(), "--clean"],
        input=(json.dumps(req, separators=(",", ":")) + "\n").encode(),
        capture_output=True,
        timeout=600,
    )
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def test_compose_module_option_never_silently_ignored():
    """The compose route prices the module's tap_merge, or refuses by name."""
    with open(os.path.join(FIXTURES, "af_n2048.json")) as f:
        base_req = json.load(f)
    base = _run(base_req)

    merged_req = copy.deepcopy(base_req)
    merged_req["modules"][merged_req["use"]["default"]]["tap_merge"] = True
    merged = _run(merged_req)
    assert merged["ok"] is True, merged
    assert merged["evaluations"] != base["evaluations"]
    assert merged["evaluations"][0]["instances"][0]["node_options"]["tap_merge"] is True
    assert int(merged["evaluations"][0]["instances"][0]["charges"]["rotations"]) < int(
        base["evaluations"][0]["instances"][0]["charges"]["rotations"]
    )

    # An unhonoured AF node option on compose is refused with module_node_option_ignored.
    ignored_req = copy.deepcopy(base_req)
    ignored_req["modules"][ignored_req["use"]["default"]]["cnot_taps"] = True
    refused = _run(ignored_req)
    assert refused["ok"] is False
    assert refused["reason"] == "module_node_option_ignored"
    assert refused["refusal_object"]["class"] == "fault"


def test_pp_af_tap_merge_matches_the_standalone_board():
    """pp AF, n = 2048: Q = 4096 unchanged, T strictly reduced by tap_merge."""
    starter_pp = {
        "mode": "PhaseProduct",
        "exact_widths": True,
        "scratch_negation": False,
        "overflow": "shave",
        "tap_merge": True,
        "bands": [
            {
                "k": 3,
                "threshold": 81,
                "points": [[False, 0], [False, 1], [True, 0], [False, -1], [False, -2]],
                "ops": [
                    [3, 1, 2, 0, 0],
                    [3, 1, 0, 0, 0],
                    [4, 0],
                    [4, 1],
                    [4, 2],
                    [2, 1],
                    [3, 1, 0, 0, 0],
                    [3, 1, 2, 0, 1],
                    [3, 0, 1, 0, 0],
                    [3, 1, 0, 0, 0],
                    [3, 1, 2, 0, 1],
                    [4, 0],
                    [4, 1],
                    [2, 1],
                    [3, 1, 2, 0, 1],
                    [0, 0, 1],
                    [3, 0, 1, 0, 0],
                    [3, 1, 0, 0, 0],
                    [3, 1, 2, 0, 1],
                    [1, 1, 1],
                ],
            }
        ],
    }
    out = _run({"board": "pp", "request": starter_pp})
    assert out["ok"] is True, out
    assert out["bill"]["Q"] == 4097
    assert int(out["bill"]["T"]) == 258488555


def _cphase_gate_stream(taps):
    """Expand each (b_wire, z_wire, theta) tap into its 3 Phase + 2 CNOT cPhase_construction gate list."""
    gates = []
    for b_wire, z_wire, theta in taps:
        assert b_wire != z_wire
        gates.append(("Phase", b_wire, theta / 2.0))
        gates.append(("Phase", z_wire, theta / 2.0))
        gates.append(("CNOT", b_wire, z_wire))
        gates.append(("Phase", z_wire, -theta / 2.0))
        gates.append(("CNOT", b_wire, z_wire))
    return gates


def _simulate_diagonal_phase(gates, basis_bits):
    """Simulate a Phase + CNOT gate stream on a computational basis state and return (final_bits, total_phase)."""
    bits = dict(basis_bits)
    phase = 0.0
    for op in gates:
        if op[0] == "Phase":
            _, q, theta = op
            if bits[q]:
                phase += theta
        elif op[0] == "CNOT":
            _, c, t = op
            bits[t] ^= bits[c]
        else:
            raise ValueError(f"unexpected op: {op}")
    return bits, phase


def _naf_digits(mag: int):
    digits = []
    h = 0
    v = abs(int(mag))
    while v > 0:
        if v & 1:
            d = 2 - (v & 3)
            digits.append((h, d))
            v -= d
        v >>= 1
        h += 1
    return digits


def _shave_row(pt, k):
    inv, c = pt
    if inv:
        if c == 0:
            row = [0] * k
            row[k - 1] = 1
            return row
        return [((-c) ** (k - 1 - j)) for j in range(k)]
    return [(c**j) for j in range(k)]


def _shave_plan(row, flags):
    any_idx = None
    uns_idx = None
    for j, v in enumerate(row):
        if abs(v) == 1:
            if any_idx is None:
                any_idx = j
            if not flags[j] and uns_idx is None:
                uns_idx = j
    d = uns_idx if uns_idx is not None else (any_idx if any_idx is not None else 0)
    terms = []
    for j, v in enumerate(row):
        if j == d or v == 0:
            continue
        for h, _ in _naf_digits(abs(v)):
            terms.append((j, h))
    return d, terms


def _shave_side(wl, fl, d, terms):
    wd = wl[d]
    md = max(0, wd - 1)
    stat = set()
    if wd > 0:
        stat.add((d, wd - 1))
    nadd = 0
    tof = 0
    cnot = 0
    for j, h in terms:
        a = min(max(0, md - h), wl[j])
        for i in range(a, wl[j]):
            stat.add((j, i))
        if a >= 1:
            if fl[j] and a == wl[j]:
                stat.add((j, wl[j] - 1))
            nadd += 1
            tof += 0 if a == 1 else 4 * a - 2
            cnot += 8 * a - 2
    return {
        "md": md,
        "nblocks": len(stat) + nadd,
        "adders": nadd,
        "tof": tof,
        "cnot": cnot,
        "stat": stat,
    }


def _gate_level_pp_shave_counts(bands, wx: int, wz: int, tap_merge: bool):
    """Independent gate-level walk of the PP shave circuit (CP -> 3 Phase + 2 CNOT, term adders -> TOF + CNOT)."""
    pp_cache = {}
    child_cache = {}

    def add_counts(dst, src):
        for k in ("cp", "lin", "tof", "cnot", "nl"):
            dst[k] += src[k]

    def leaf(x, z):
        if x == 0 or z == 0:
            return {"cp": 0, "lin": 0, "tof": 0, "cnot": 0, "nl": 0}
        return {"cp": x * z, "lin": x + z, "tof": 0, "cnot": 0, "nl": 1}

    def call_child(x, z, sx, sz, bound):
        if x == 0 or z == 0:
            return {"cp": 0, "lin": 0, "tof": 0, "cnot": 0, "nl": 0}
        key = (x, z, sx, sz, bound)
        if key in child_cache:
            return dict(child_cache[key])
        c = {"cp": 0, "lin": 0, "tof": 0, "cnot": 0, "nl": 0}
        if not sx and not sz:
            if z > 1:
                c["cp"] += z - 1
                c["lin"] += 1 + (z - 1)
            if x > 1:
                c["cp"] += x - 1
                c["lin"] += 1 + (x - 1)
        elif not sx:
            c["cp"] += z
            c["lin"] += 1 + z
        elif not sz:
            c["cp"] += x
            c["lin"] += 1 + x
        body = leaf(x, z) if (bound is not None and max(x, z) >= bound) else pp(x, z, True, True)
        add_counts(c, body)
        child_cache[key] = dict(c)
        return c

    def pp(x, z, sx, sz):
        if x == 0 or z == 0:
            return {"cp": 0, "lin": 0, "tof": 0, "cnot": 0, "nl": 0}
        key = (x, z, sx, sz)
        if key in pp_cache:
            return dict(pp_cache[key])
        band = next((b for b in bands if b["threshold"] <= max(x, z)), None)
        if band is None:
            res = leaf(x, z)
            pp_cache[key] = dict(res)
            return res
        k = band["k"]
        w_low = min(x // k, z // k)
        if w_low == 0:
            res = leaf(x, z)
            pp_cache[key] = dict(res)
            return res
        xl = [w_low] * (k - 1) + [x - (k - 1) * w_low]
        zl = [w_low] * (k - 1) + [z - (k - 1) * w_low]
        fx = [False] * (k - 1) + [sx]
        fz = [False] * (k - 1) + [sz]
        c = {"cp": 0, "lin": 0, "tof": 0, "cnot": 0, "nl": 0}
        if tap_merge:
            blocks = {}
            zall = set()
            for pt in band["points"]:
                rx = _shave_row(pt, k)
                rz = _shave_row(pt, k)
                supp_x = [j for j, v in enumerate(rx) if v != 0]
                supp_z = [j for j, v in enumerate(rz) if v != 0]
                if len(supp_x) < 2 and len(supp_z) < 2:
                    continue
                dx, tx = _shave_plan(rx, fx)
                sx_ev = _shave_side(xl, fx, dx, tx)
                partners = {(j, q) for j in supp_z for q in range(zl[j])}
                zall.update(partners)
                for bit in sx_ev["stat"]:
                    blocks.setdefault(bit, set()).update(partners)
            ntaps = sum(len(s) for s in blocks.values())
            nb = len(blocks)
            nz = len(zall)
            c["cp"] += ntaps
            if nb > 0 and nz > 0:
                c["lin"] += nb + nz
        bound = max(x, z)
        for pt in band["points"]:
            rx = _shave_row(pt, k)
            rz = _shave_row(pt, k)
            supp_x = [j for j, v in enumerate(rx) if v != 0]
            supp_z = [j for j, v in enumerate(rz) if v != 0]
            if len(supp_x) == 1 and len(supp_z) == 1:
                add_counts(c, call_child(xl[supp_x[0]], zl[supp_z[0]], fx[supp_x[0]], fz[supp_z[0]], bound))
                continue
            dx, tx = _shave_plan(rx, fx)
            sx_ev = _shave_side(xl, fx, dx, tx)
            z_width = sum(zl[j] for j in supp_z)
            c["tof"] += sx_ev["tof"]
            c["cnot"] += sx_ev["cnot"]
            if not tap_merge:
                if sx_ev["nblocks"] > 0 and z_width > 0:
                    c["cp"] += sx_ev["nblocks"] * z_width
                    c["lin"] += sx_ev["nblocks"] + z_width
            else:
                nadd = sx_ev["adders"]
                if nadd > 0 and z_width > 0:
                    c["cp"] += nadd * z_width
                    c["lin"] += nadd
            dz, tz = _shave_plan(rz, fz)
            sz_ev = _shave_side(zl, fz, dz, tz)
            c["tof"] += sz_ev["tof"]
            c["cnot"] += sz_ev["cnot"]
            if sz_ev["nblocks"] > 0 and sx_ev["md"] > 0:
                c["cp"] += sz_ev["nblocks"] * sx_ev["md"]
                c["lin"] += sz_ev["nblocks"] + sx_ev["md"]
            add_counts(c, call_child(sx_ev["md"], sz_ev["md"], False, False, bound))
        pp_cache[key] = dict(c)
        return c

    res = pp(wx, wz, True, True)
    res["rotation"] = 3 * res["cp"]
    res["total_cnot"] = res["cnot"] + 2 * res["cp"]
    res["base_t"] = 4 * res["tof"]
    return res


def test_merged_controlled_taps_match_rsim():
    """Gate-level cPhase_construction simulation and exact gate-count check against the binary on small and 2048-bit PP."""
    for n in range(4, 9):
        # Build explicit cPhase_construction gate streams (3 Phase + 2 CNOT per tap) before and after tap_merge.
        unmerged_taps = []
        merged_map = {}
        for row_weight in (0.125, 0.25, -0.0625):
            for q in range(n):
                unmerged_taps.append((n, q, row_weight * (2**q)))
                merged_map[(n, q)] = merged_map.get((n, q), 0.0) + row_weight * (2**q)
        merged_taps = [(b, q, theta) for (b, q), theta in merged_map.items()]
        unmerged_gates = _cphase_gate_stream(unmerged_taps)
        merged_gates = _cphase_gate_stream(merged_taps)
        # Gate-level counts: each cPhase tap is 3 uncontrolled Phase rotations + 2 CNOTs.
        assert sum(1 for g in unmerged_gates if g[0] == "Phase") == 3 * len(unmerged_taps) == 9 * n
        assert sum(1 for g in merged_gates if g[0] == "Phase") == 3 * len(merged_taps) == 3 * n
        assert sum(1 for g in merged_gates if g[0] == "CNOT") == 2 * len(merged_taps) == 2 * n
        # Simulate both gate streams on all 2^(n+1) computational basis states: wires are restored and phases match.
        for state in range(1 << (n + 1)):
            init_bits = {i: (state >> i) & 1 for i in range(n + 1)}
            out_u, phase_u = _simulate_diagonal_phase(unmerged_gates, init_bits)
            out_m, phase_m = _simulate_diagonal_phase(merged_gates, init_bits)
            assert out_u == init_bits and out_m == init_bits
            assert abs(phase_u - phase_m) <= 1e-12

    # Gate-level walk of the PP starter template at n = 2048 matches the binary's exact census and ~9.1% T reduction.
    starter_bands = [
        {
            "k": 3,
            "threshold": 81,
            "points": [[False, 0], [False, 1], [True, 0], [False, -1], [False, -2]],
            "ops": [
                [3, 1, 2, 0, 0], [3, 1, 0, 0, 0], [4, 0], [4, 1], [4, 2],
                [2, 1], [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [3, 0, 1, 0, 0], [3, 1, 0, 0, 0],
                [3, 1, 2, 0, 1], [4, 0], [4, 1], [2, 1], [3, 1, 2, 0, 1],
                [0, 0, 1], [3, 0, 1, 0, 0], [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [1, 1, 1],
            ],
        }
    ]
    sim_unmerged = _gate_level_pp_shave_counts(starter_bands, 2048, 2048, tap_merge=False)
    sim_merged = _gate_level_pp_shave_counts(starter_bands, 2048, 2048, tap_merge=True)
    assert sim_unmerged == {
        "cp": 1042325, "lin": 93766, "tof": 174432, "cnot": 349608, "nl": 125,
        "rotation": 3126975, "total_cnot": 2434258, "base_t": 697728,
    }
    assert sim_merged == {
        "cp": 951527, "lin": 71264, "tof": 174432, "cnot": 349608, "nl": 125,
        "rotation": 2854581, "total_cnot": 2252662, "base_t": 697728,
    }
    for tm, sim, expected_t in ((False, sim_unmerged, 284352171), (True, sim_merged, 258488555)):
        out = _run({
            "board": "pp",
            "request": {
                "mode": "PhaseProduct",
                "exact_widths": True,
                "scratch_negation": False,
                "overflow": "shave",
                "tap_merge": tm,
                "bands": starter_bands,
            },
        })
        assert out["ok"] is True, out
        bill = out["bill"]
        assert bill["primitive_census"] == {
            "AND": 0, "CCP": 0, "CNOT": sim["cnot"], "CP": sim["cp"],
            "LIN": sim["lin"], "NL": sim["nl"], "TOF": sim["tof"],
        }
        assert bill["counts"]["rotation"] == sim["rotation"] == 3 * sim["cp"]
        assert bill["counts"]["cnot"] == sim["total_cnot"] == sim["cnot"] + 2 * sim["cp"]
        assert bill["counts"]["toffoli"] == sim["tof"]
        assert bill["base"] == sim["base_t"]
        assert int(bill["T"]) == expected_t
