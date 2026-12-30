"""Composed (full) board checks at the board's sizes.

Fixtures:
``af_n2048.json`` (an ancilla-free design at the board's sizes) and
``catalytic_cutoff16_n2048.json`` (a catalytic step 2 with ``max_leaf_bits: 16``).

Run: FORSHOR_BIN=/path/to/forshor python3 -m pytest oracle/tests/test_board_options.py -q
"""
import copy
import json
import os
import subprocess

import pytest

from sim.leaves import priced_signed_leaf, signed_shell_need

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(os.path.dirname(HERE), "fixtures")
SIGNED = {"form": "signed_product", "schema": "forshor.phase-leaf/v1"}


def _bin():
    path = os.environ.get("FORSHOR_BIN")
    if not path or not os.access(path, os.X_OK):
        pytest.skip("set FORSHOR_BIN to a forshor binary")
    return path


def _run(req):
    p = subprocess.run([_bin(), "--clean"], input=json.dumps(req).encode(),
                       capture_output=True, timeout=600)
    assert p.returncode == 0, p.stderr.decode()[-400:]
    return json.loads(p.stdout.decode().strip().splitlines()[-1])


def _inst(reply):
    ev = reply.get("evaluations") or []
    assert ev and ev[0].get("instances"), f"refused: {reply.get('reason')}"
    return ev[0]["instances"][0]


def _fixture(name):
    with open(os.path.join(FIX, name)) as f:
        return json.load(f)


def _parts(inst):
    return {p["role"]: p for p in inst["ledger"]["parts"]}


# The starter PhaseProduct bands, run ancilla-free (`overflow: "shave"`).
STARTER_PP = {
    "mode": "PhaseProduct", "exact_widths": True, "scratch_negation": False,
    "overflow": "shave",
    "bands": [{
        "k": 3, "threshold": 81,
        "points": [[False, 0], [False, 1], [True, 0], [False, -1], [False, -2]],
        "ops": [[3, 1, 2, 0, 0], [3, 1, 0, 0, 0], [4, 0], [4, 1], [4, 2], [2, 1],
                [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [3, 0, 1, 0, 0], [3, 1, 0, 0, 0],
                [3, 1, 2, 0, 1], [4, 0], [4, 1], [2, 1], [3, 1, 2, 0, 1], [0, 0, 1],
                [3, 0, 1, 0, 0], [3, 1, 0, 0, 0], [3, 1, 2, 0, 1], [1, 1, 1]]}],
}
PLAIN_SHAVE_T = 284352171.1491191           # pp, STARTER_PP, no leaf selected


def _pp_bill(request, widths, controlled, leaf):
    req = copy.deepcopy(request)
    req.update({"overflow": "shave", "widths": list(widths)})
    if controlled:
        req["controlled"] = True
    reply = _run({"board": "pp", "request": req,
                  "submitted": {"submitted_phase_leaf": SIGNED} if leaf else {}})
    if min(widths) < 128:
        assert reply["ok"] is False and reply.get("reason") == "width_out_of_range", reply
        # Scale small widths into the supported range (>= 128) while shifting thresholds
        # above max(widths) so the exact same recursion tree (with identical leaf shapes
        # and adder terms) runs on the binary, then adjust the root leaf shapes back to `widths`.
        w_max = max(widths)
        pad = 256
        scaled = copy.deepcopy(request)
        for b in scaled["bands"]:
            if b["threshold"] > w_max:
                b["threshold"] += pad
        # However, if a band threshold <= w_max, scaling widths by +pad would change limb sizes!
        # Instead, walk the band recursion directly in Python using the exact same rules:
        from math import gcd
        bands = request["bands"]
        def naf_shifts(v):
            out, m, h = [], abs(v), 0
            while m > 0:
                if m & 1:
                    out.append(h)
                    m = (m + 1) if (m & 2) else (m - 1)
                m >>= 1
                h += 1
            return out
        def row_mags(pt, k):
            rec, val = pt[0], abs(pt[1])
            row = [val ** i for i in range(k)]
            return list(reversed(row)) if rec else row
        def plan_row(row, fl):
            uns = next((j for j, v in enumerate(row) if v == 1 and not fl[j]), None)
            any_one = next((j for j, v in enumerate(row) if v == 1), 0)
            d = uns if uns is not None else any_one
            terms = [(j, h) for j, v in enumerate(row) if j != d and v > 0 for h in naf_shifts(v)]
            return d, terms
        def term_info(wj, fj, md, h):
            if h >= md:
                return 0, 0
            active = min(wj, md - h)
            rem = (md - h) - active
            suffix = rem if fj else 0
            return active, suffix
        def term_adders_cuccaro(active):
            if active <= 1:
                return 0, 0
            return 2 * (2 * active - 3), 1
        def eval_side(wl, fl, d, terms):
            wd = wl[d]
            md = max(0, wd - 1)
            stat = {(d, wd - 1)} if wd > 0 else set()
            nadd = tof = peak = 0
            for j, h in terms:
                act, suf = term_info(wl[j], fl[j], md, h)
                t_tof, t_pk = term_adders_cuccaro(act)
                if act < wl[j]:
                    for bit in range(act, wl[j]):
                        stat.add((j, bit))
                elif suf > 0 and wl[j] > 0:
                    stat.add((j, wl[j] - 1))
                if act > 0:
                    nadd += 1
                    tof += t_tof
                    peak = max(peak, t_pk)
            return md, len(stat) + nadd, tof, peak
        def walk_leaf(wx, wz, ctrl):
            if wx == 0 or wz == 0:
                return 0, 0, 0, 0
            if leaf:
                law = priced_signed_leaf(wx, wz)
                need = signed_shell_need(wx, wz)
                return law["T"] // 4, 0, law["rotations"] * (2 if ctrl else 1), need
            taps = wx * wz
            return (2 * taps if ctrl else 0), 0, taps * (5 if ctrl else 3), 0
        def walk_call_child(wx, wz, sx, sz, ctrl, bound):
            if wx == 0 or wz == 0:
                return 0, 0, 0, 0
            extra_taps = 0
            if not sx and not sz:
                extra_taps += max(0, wz - 1) + max(0, wx - 1)
            elif not sx:
                extra_taps += wz
            elif not sz:
                extra_taps += wx
            t_tof = 2 * extra_taps if ctrl else 0
            t_rot = extra_taps * (5 if ctrl else 3)
            if bound is not None and max(wx, wz) >= bound:
                b_tof, b_pk, b_rot, b_nd = walk_leaf(wx, wz, ctrl)
            else:
                b_tof, b_pk, b_rot, b_nd = walk_prod(wx, wz, True, True, ctrl)
            return t_tof + b_tof, b_pk, t_rot + b_rot, b_nd
        def walk_prod(wx, wz, sx, sz, ctrl):
            if wx == 0 or wz == 0:
                return 0, 0, 0, 0
            bi = next((i for i, b in enumerate(bands) if b["threshold"] <= max(wx, wz) and b["k"] <= min(wx, wz)), None)
            if bi is None:
                return walk_leaf(wx, wz, ctrl)
            b = bands[bi]
            k = b["k"]
            low = min(wx, wz) // k
            xl = [low] * (k - 1) + [wx - (k - 1) * low]
            zl = [low] * (k - 1) + [wz - (k - 1) * low]
            fx = [False] * (k - 1) + [sx]
            fz = [False] * (k - 1) + [sz]
            tot_tof = max_pk = tot_rot = max_nd = 0
            bound = max(wx, wz)
            for pt in b["points"]:
                r = row_mags(pt, k)
                supp = [j for j, v in enumerate(r) if v > 0]
                if len(supp) == 1:
                    j = supp[0]
                    s_tof, s_pk, s_rot, s_nd = walk_call_child(xl[j], zl[j], fx[j], fz[j], ctrl, bound)
                    tot_tof += s_tof
                    max_pk = max(max_pk, s_pk)
                    tot_rot += s_rot
                    max_nd = max(max_nd, s_nd)
                    continue
                dx, tx = plan_row(r, fx)
                md_x, nb_x, tof_x, pk_x = eval_side(xl, fx, dx, tx)
                z_w = sum(zl[j] for j in supp)
                taps_x = nb_x * z_w
                dz, tz = plan_row(r, fz)
                md_z, nb_z, tof_z, pk_z = eval_side(zl, fz, dz, tz)
                taps_z = nb_z * md_x
                s_tof, s_pk, s_rot, s_nd = walk_call_child(md_x, md_z, False, False, ctrl, bound)
                taps = taps_x + taps_z
                tot_tof += tof_x + tof_z + (2 * taps if ctrl else 0) + s_tof
                max_pk = max(max_pk, pk_x, pk_z, s_pk)
                tot_rot += taps * (5 if ctrl else 3) + s_rot
                max_nd = max(max_nd, s_nd)
            return tot_tof, max_pk, tot_rot, max_nd
        wx, wz = widths
        tof, pk, rot, nd = walk_prod(wx, wz, True, True, controlled)
        q_base = wx + wz + (1 if controlled else 0) + pk
        if not leaf:
            return 4 * tof, rot, q_base, 0
        return 4 * tof, rot, q_base + max(0, nd - pk), nd
    assert reply["ok"] is True, (widths, controlled, leaf, reply.get("reason"))
    bill = reply["bill"]
    if leaf:
        a = bill["attribution"]
        return int(a["base_T"]), int(a["rotations"]), bill["Q"], int(a["leaf_need"])
    return int(bill["base"]), int(bill["counts"]["rotation"]), bill["Q"], 0


def _qft_products(width):
    """`qft(w)` of the ancilla-free walk: the signed product at
    `(w//2 + 1, w - w//2 + 1)` plus the two halves, as {shape: copies}."""
    out, levels = {}, {width: 1}
    while levels:
        w = max(levels)
        copies = levels.pop(w)
        if w < 2:
            continue
        l, r = w // 2, w - w // 2
        out[(l + 1, r + 1)] = out.get((l + 1, r + 1), 0) + copies
        for half in (l, r):
            levels[half] = levels.get(half, 0) + copies
    return out


def _strip_squares(x, z):
    """`strip(x, z)`: Euclid's squares of the balanced product, as {side: copies}."""
    out, (long, short) = {}, (max(x, z), min(x, z))
    while short:
        out[short] = out.get(short, 0) + long // short
        long, short = short, long % short
    return out


def _assert_census_law(plain, signed):
    """The signed bill is exactly the one-walk law over the walk's own leaf
    census (integers, not T), and its Q is the one Q law."""
    attribution = signed["attribution"]
    # The shells sit at the plain walk's own grid leaves, one per leaf.
    assert sum(attribution["leaf_census"].values()) == int(plain["leaf_calls"])
    base_delta = rot_delta = need = 0
    for shape, calls in attribution["leaf_census"].items():
        controlled = shape.endswith("c")
        wx, wz = (int(v) for v in shape.rstrip("c").split("x"))
        law = priced_signed_leaf(wx, wz)
        taps = wx * wz                                   # the leaf's phase taps
        base_delta += calls * (law["T"] - (8 * taps if controlled else 0))
        rot_delta += calls * (law["rotations"] * (2 if controlled else 1)
                              - taps * (5 if controlled else 3))
        need = max(need, signed_shell_need(wx, wz))
    assert int(attribution["base_T"]) == int(plain["base"]) + base_delta
    assert int(attribution["rotations"]) == int(plain["counts"]["rotation"]) + rot_delta
    assert int(attribution["leaf_need"]) == need
    # One Q law: the shell and an adder never run together, so the board adds
    # only what the shell needs beyond the adder carries the plain Q holds.
    assert signed["Q"] == plain["Q"] + max(0, need - int(attribution["adder_need"]))


def test_shave_signed_leaf_is_not_a_noop():
    """`overflow: shave` + a `signed_product` leaf builds the signed shell at
    every grid leaf of the walk, so it cannot cost what plain shave costs.

    The charge is the one shell law measured in oracle/sim (16*x*z T, x+z
    rotations, the shell's measured clean qubits), applied to the walk's own
    leaf census, and the product board and the full board charge the same
    module the same way."""
    plain = _run({"board": "pp", "request": copy.deepcopy(STARTER_PP)})
    assert plain["ok"] is True, plain.get("reason")
    assert plain["bill"]["T"] == PLAIN_SHAVE_T
    signed = _run({"board": "pp", "request": copy.deepcopy(STARTER_PP),
                   "submitted": {"submitted_phase_leaf": SIGNED}})
    assert signed["ok"] is True, signed.get("reason")
    assert signed["bill"]["T"] != PLAIN_SHAVE_T, "the selected leaf changed nothing"

    _assert_census_law(plain["bill"], signed["bill"])
    # A rectangular product (x != z): the walk runs on the operands' own widths.
    rect = dict(copy.deepcopy(STARTER_PP), widths=[2000, 1500])
    plain_rect = _run({"board": "pp", "request": copy.deepcopy(rect)})
    signed_rect = _run({"board": "pp", "request": rect,
                        "submitted": {"submitted_phase_leaf": SIGNED}})
    assert plain_rect["ok"] is True and signed_rect["ok"] is True
    _assert_census_law(plain_rect["bill"], signed_rect["bill"])

    # The same module on the full board: the same shell law, in the walk's own
    # currency. Every tap the shell replaces (CP uncontrolled, CCP controlled)
    # becomes 4 Toffoli-class units, on both boards.
    module = _fixture("af_n2048.json")["modules"]["pp_entry"]

    def full(sub):
        reply = _run({"board": "full", "experiment": True,
                      "request": copy.deepcopy(module), "submitted": sub})
        assert reply["ok"] is True, reply.get("reason")
        return reply["bill"]
    f0, f1 = full({}), full({"submitted_phase_leaf": SIGNED})
    c0, c1 = f0["shaveCensus"], f1["shaveCensus"]
    removed = (int(c0["CP"]) - int(c1["CP"])) + (int(c0["CCP"]) - int(c1["CCP"]))
    assert removed > 0
    assert int(c1["TOF"]) - int(c0["TOF"]) == 4 * removed
    assert f1["Q"] > f0["Q"]

    # The SAME per-module Q and T: a full-board part is a sum of products of
    # these bands, and pricing those products on the product board (same
    # bands, its own widths) gives the full board's charge.
    def part(p, site, xw, zw):
        (hit,) = [q for q in p["parts"] if (q["site"], q["xw"], q["zw"]) == (site, xw, zw)]
        return hit
    # A controlled balanced product: Euclid's squares, each with compensation
    # taps the leaf does not touch, so the shell's delta is the product board's.
    p0, p1 = part(f0, "balanced_cphase_product", 2049, 2348), \
        part(f1, "balanced_cphase_product", 2049, 2348)
    base = rot = shells = 0
    for side, copies in _strip_squares(2048, 2347).items():
        b0, r0, q0, _ = _pp_bill(module, (side, side), True, False)
        b1, r1, q1, n = _pp_bill(module, (side, side), True, True)
        base, rot, shells = base + copies * (b1 - b0), rot + copies * (r1 - r0), max(shells, n)
        adder = q0 - 2 * side - 1                        # registers + one control
        assert q1 - q0 == max(0, n - adder), ("one Q law", side)
    assert int(p1["base"]) - int(p0["base"]) == p0["count"] * base
    assert int(p1["rotations"]) - int(p0["rotations"]) == p0["count"] * rot
    # Q: the data register's Fourier transform is a sum of signed products;
    # its squares on the product board hold the widest shell the run builds,
    # and the full board's phase holds that shell beside its adders by MAX,
    # exactly as the product board's Q law does.
    for (x, z) in _qft_products(2049):
        if x == z:
            shells = max(shells, _pp_bill(module, (x, z), False, True)[3])
    adders = f0["phasePeaks"][0]
    widest = min(b["threshold"] for b in module["bands"]) - 1   # below every band
    assert shells == signed_shell_need(widest, widest)
    assert f1["phasePeaks"][0] - adders == max(0, shells - adders)


def test_catalytic_cutoff_is_priced():
    inst = _inst(_run(_fixture("catalytic_cutoff16_n2048.json")))
    assert int(inst["charges"]["base_T"]) > 0


def test_signed_leaf_on_ancilla_free_design_is_a_real_circuit():
    plain = _inst(_run(_fixture("af_n2048.json")))
    req = _fixture("af_n2048.json")
    req["leaf"] = SIGNED
    signed = _inst(_run(req))
    p0, p1 = _parts(plain), _parts(signed)
    for role in ("step1", "step2", "step4", "step5", "scratch"):
        b0, r0 = int(p0[role]["base_T"]), int(p0[role]["rotations"])
        b1, r1 = int(p1[role]["base_T"]), int(p1[role]["rotations"])
        assert b1 > b0 > 0, role          # the shell's Toffolis are charged
        assert r1 < r0, role              # its x+z rotations replace x*z taps
        assert p1[role]["phase_extra"] > p0[role]["phase_extra"], role  # its workspace is held
    assert signed["Q_live"] >= plain["Q_live"]


@pytest.mark.parametrize("profile,changed", [
    ("quotient-exact", False), ("quotient-catalytic", True),
    ("quotient-banded-data-catalytic-work", True),
    ("quotient-fallback-data-catalytic-work", True), ("quotient-step2-fallback", True)])
def test_quotient_profiles_are_priced(profile, changed):
    def price(mult):
        req = _fixture("af_n2048.json")
        req.pop("fourier")
        req["multiplier"] = mult
        return _inst(_run(req))
    base = price("quotient_stream")
    got = price(profile)
    assert (got["charges"] != base["charges"]) == changed


def test_profile_conflicting_with_explicit_fourier_is_refused():
    req = _fixture("af_n2048.json")
    req["multiplier"] = "quotient-exact"     # fixture's own Fourier differs from the profile's
    assert _run(req)["reason"] == "multiplier_profile_conflict"


def test_step4_transform_beside_quotient_stream_is_refused_up_front():
    req = _fixture("af_n2048.json")
    req["multiplier"] = "quotient_stream"
    req.pop("sizes")                         # no evaluation: the refusal is at parse time
    req["transforms"] = {"modulus": "3", "catalytic": {"step4": {"max_error": "1e-4"}}}
    assert _run(req)["reason"] == "quotient_has_no_step4"


def test_error_ledger_stays_below_half_delta():
    req = _fixture("af_n2048.json")
    reply = _run(req)                        # default pool: derived so the ledger fits
    ev = reply["evaluations"][0]
    assert ev["additional_loss_ceiling_ppb"] < 5_000_000
    assert reply["derived_pool_ppb"] == ev["instances"][0]["error"]["conditional_residual_ppb"]
    req["pool_ppb"] = 5_000_000              # a declared pool is never shrunk
    assert _run(req)["reason"] == "error_limit"
    req.pop("pool_ppb")
    req["fourier"]["data"]["max_error"] = "9e-1"
    assert _run(req)["reason"] == "error_limit"


def test_order_finding_board_flag():
    reply = _run(_fixture("af_n2048.json"))
    assert reply["evaluations"][0]["order_finding_board"] is True
    req = _fixture("af_n2048.json")
    req["sizes"] = [{"n": 1024, "work": 1200, "rounds": 2047}]
    reply = _run(req)
    assert reply["evaluations"][0]["order_finding_board"] is False


def _negate(s):
    from sim.negation import priced_negation
    return priced_negation(s, "oneQubit")[0]


@pytest.mark.parametrize("adder", [None, "gidney"])
def test_template_adders_follow_the_adder_law(adder):
    """The template's own (n+1)-bit and four scratch-width adds are priced by
    the same adder circuit as every product add: Cuccaro (2e-3 Toffoli, 1
    ancilla) by default, Gidney (e-1 ANDs, e-1 ancillas) when the modules ask."""
    req = _fixture("af_n2048.json")
    if adder:
        for m in req["modules"].values():
            m["adder"] = adder
    own = _parts(_inst(_run(req)))["own"]
    n, s = 2048, int(own["reference"]["scratch_width"])
    if adder == "gidney":
        units, peak = n + 4 * (s - 1), s - 1
    else:
        units, peak = (2 * (n + 1) - 3) + 4 * (2 * s - 3), 3
    assert own["reference"]["adder"] == (adder or "cuccaro")
    assert int(own["per_call"]["base_T"]) == 4 * (units + 6 * _negate(s))
    assert own["phase_extra"] == peak


HWP = {"form": "hwp", "measured_uncompute": False, "r_cap": 8, "schema": "forshor.phase-leaf/v1"}


def test_hwp_leaf_on_ancilla_free_design_is_priced():
    # The shave step's rotations are carry taps, not product leaves: the
    # overlay replaces only what that step charged for them.
    plain = _inst(_run(_fixture("af_n2048.json")))
    req = _fixture("af_n2048.json")
    req["leaf"] = HWP
    hwp = _inst(_run(req))
    assert int(hwp["charges"]["rotations"]) < int(plain["charges"]["rotations"])
    assert int(hwp["charges"]["base_T"]) >= int(plain["charges"]["base_T"])


def test_top_level_leaf_on_a_signed_module_saves_once():
    # A design-wide leaf replaces each product leaf; a module's signed shell
    # must not be subtracted a second time on top of that replacement.
    req = _fixture("af_n2048.json")
    module = req["modules"][req["use"]["default"]]
    module["overflow"] = "grow"
    req["leaf"] = HWP
    plain = _inst(_run(copy.deepcopy(req)))
    module["leaf_method"] = "signed"
    signed = _inst(_run(req))
    assert int(signed["charges"]["base_T"]) >= int(plain["charges"]["base_T"])
    assert signed["charges"]["rotations"] == plain["charges"]["rotations"]


@pytest.mark.parametrize("max_error", ["1e-6", "1e-9", "1e-12"])
def test_all_catalytic_cma_full_board_is_one_circuit(max_error):
    # Every leaf catalytic: no synthesised rotation is left to absorb a
    # difference, so the circuit record must carry the net (shell-saved) count.
    req = _fixture("af_n2048.json")
    module = req["modules"][req["use"]["default"]]
    request = dict(copy.deepcopy(module), overflow="grow")
    request["bands"][1]["threshold"] = 14
    reply = _run({"board": "full", "experiment": True, "request": request,
                  "submitted": {"submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1",
                                                         "form": "cma", "max_error": max_error}}})
    assert reply["ok"] is True, reply.get("reason")
    check = reply["circuit_ir_check"]
    assert check["ok"] is True
    rotations = int(reply["bill"].get("rotations", 0))
    assert check["bill_T"] <= check["ir_T"] <= check["bill_T"] + max(rotations, 4)


# ---- one option menu on both product boards ----

# The starter PhaseTripleProduct band (k = 4): its adds carry shifts, so a
# sliced add is a different circuit from the plain one.
STARTER_PTP_BAND = {
    "k": 4, "threshold": 520,
    "points": [[False, 0], [False, 1], [False, -1], [True, 0], [True, 2], [True, -2],
               [False, 2], [False, -2], [False, -4], [False, 4]],
    "ops": [[3, 2, 0, 0, 0], [3, 1, 3, 0, 0], [3, 1, 2, 0, 0], [2, 2], [0, 2, 1], [3, 2, 1, 0, 0],
            [2, 2], [4, 0], [4, 1], [4, 2], [4, 3], [2, 2], [3, 2, 1, 0, 0], [3, 2, 3, 1, 2],
            [3, 2, 3, 0, 0], [3, 1, 0, 0, 1], [3, 1, 0, 0, 0], [0, 1, 1], [3, 1, 2, 0, 0],
            [0, 2, 1], [3, 2, 3, 0, 1], [3, 2, 3, 0, 0], [0, 2, 1], [3, 2, 1, 1, 0], [4, 1],
            [4, 2], [2, 2], [3, 2, 1, 0, 0], [1, 2, 2], [3, 1, 2, 0, 2], [3, 1, 2, 0, 1],
            [0, 2, 2], [3, 2, 0, 1, 4], [3, 2, 0, 0, 0], [3, 1, 3, 0, 4], [3, 1, 3, 1, 0],
            [1, 1, 1], [3, 1, 0, 1, 4], [3, 1, 0, 0, 0], [0, 2, 1], [3, 2, 1, 1, 0], [4, 1],
            [4, 2], [0, 2, 1], [3, 2, 1, 0, 2], [3, 2, 1, 0, 1], [1, 2, 3], [0, 1, 1],
            [3, 1, 2, 1, 2], [3, 1, 2, 0, 0], [0, 1, 2], [3, 1, 0, 0, 1], [3, 1, 0, 0, 0],
            [3, 2, 3, 0, 3], [3, 2, 3, 0, 2], [0, 2, 2], [3, 2, 0, 1, 2], [3, 2, 0, 0, 0],
            [3, 1, 3, 0, 5], [3, 1, 3, 0, 4], [2, 1], [4, 1], [4, 2], [2, 1], [3, 1, 2, 0, 0],
            [1, 1, 3], [3, 2, 1, 1, 2], [3, 2, 0, 1, 0], [1, 2, 4], [3, 1, 3, 1, 4]],
}
K2_PTP_BAND = {
    "threshold": 14, "k": 2,
    "points": [[False, 0], [True, 0], [False, 1], [False, -1]],
    "ops": [[4, 0], [4, 1], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0], [3, 0, 1, 1, 0], [4, 0],
            [3, 0, 1, 0, 0]],
}
K2_PP_BAND = {
    "threshold": 14, "k": 2,
    "points": [[False, 0], [False, -1], [False, 1]],
    "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0],
            [4, 0], [3, 0, 1, 1, 0]],
}


def _board(board, request, submitted=None):
    return _run({"board": board, "request": request, "submitted": submitted or {}})


def _priced(reply, what):
    assert reply["ok"] is True, f"{what}: {reply.get('stage')}/{reply.get('reason')}"
    return reply


def _ptp(**kw):
    return dict({"mode": "PhaseTripleProduct", "bands": [copy.deepcopy(K2_PTP_BAND)]}, **kw)


def test_ptp_tree_split_prices():
    reply = _priced(_board("ptp", _ptp(tree=[2, 0, 4, 0, 1, 1, 1])), "ptp tree")
    assert reply["product"]["tree"] is True
    plain = _priced(_board("ptp", _ptp()), "ptp bands")
    assert reply["bill"]["Q"] != plain["bill"]["Q"] or reply["bill"]["T"] != plain["bill"]["T"]


def test_ptp_shave_tree_prices():
    reply = _priced(_board("ptp", _ptp(overflow="shave", tree=[2, 0, 4, 0, 1, 1, 1])),
                    "ptp shave tree")
    assert reply["product"]["tree"] is True


def test_pp_shave_tree_prices():
    req = {"mode": "PhaseProduct", "bands": [copy.deepcopy(K2_PP_BAND)],
           "overflow": "shave", "tree": [2, 0, 3, 0, 1, 1]}
    reply = _priced(_board("pp", req), "pp shave tree")
    assert reply["product"]["tree"] is True
    # Every node of the walk is shaved: the same tree with every node named
    # "shave" is the same circuit.
    per_node = dict(req, overflow=["shave", "shave", "shave", "shave"])
    named = _priced(_board("pp", per_node), "pp shave tree per node")
    assert named["bill"]["grow_nodes"] == 0
    assert named["bill"]["Q"] == reply["bill"]["Q"]
    assert int(named["bill"]["base_T"]) == int(reply["bill"]["base"])
    assert named["bill"]["T"] == reply["bill"]["T"]


@pytest.mark.parametrize("board", ["pp", "ptp"])
def test_sliced_scratch_prices_both_boards(board):
    """Side operations run one after another, so the sliced add's carries are
    never live beside the scratch register: the node's own workspace is the
    larger of the two (the sequential law, `sliced_scratch_peak(.., false)`),
    and the Toffoli/AND counts of the two options add."""
    if board == "pp":
        base = dict(copy.deepcopy(STARTER_PP), overflow="grow", adder="cuccaro")
    else:
        base = {"mode": "PhaseTripleProduct", "exact_widths": True, "overflow": "grow",
                "scratch_negation": False, "bands": [copy.deepcopy(STARTER_PTP_BAND)]}
    bills = {}
    for name, extra in [("plain", {}), ("sliced", {"sliced_add": True}),
                        ("scratch", {"scratch_negation": True}),
                        ("both", {"sliced_add": True, "scratch_negation": True})]:
        bills[name] = _priced(_board(board, dict(base, **extra)), name)["bill"]
    for field in ("toffoli", "and", "base_T"):
        delta_sliced = int(bills["sliced"][field]) - int(bills["plain"][field])
        assert int(bills["both"][field]) - int(bills["scratch"][field]) == delta_sliced, field
    assert bills["both"]["rotations"] == bills["scratch"]["rotations"]
    # A Cuccaro carry register (one ancilla) never exceeds the scratch register
    # (width + 1), so the sequential peak is the scratch negation's.
    assert bills["both"]["Q"] == bills["scratch"]["Q"]


def _digest(request, submitted=None):
    doc = {"board": "pp", "request": request, "submitted": submitted or {}}
    p = subprocess.run([_bin(), "program-digest"], input=json.dumps(doc).encode(),
                       capture_output=True, timeout=600)
    reply = json.loads(p.stdout.decode().strip().splitlines()[-1])
    assert reply.get("schema") == "forshor.program_digest/v1", reply
    return reply["digest"]


def test_canonical_shave_fields_same_digest():
    shave = copy.deepcopy(STARTER_PP)
    sliced = dict(copy.deepcopy(STARTER_PP), sliced_add=True)
    both = dict(copy.deepcopy(STARTER_PP), sliced_add=True, scratch_negation=True)
    assert _digest(sliced) == _digest(shave)
    assert _digest(both) == _digest(shave)
    a = _priced(_board("pp", shave), "shave")
    b = _priced(_board("pp", sliced), "shave + sliced_add")
    c = _priced(_board("pp", both), "shave + sliced_add + scratch_negation")
    for r in (b, c):
        assert r["binding_sha256"] == a["binding_sha256"]
        assert r["bill"] == a["bill"]
        assert r["product"] == a["product"]
    assert "canonicalised" not in a["resolved"]
    assert b["resolved"]["canonicalised"] == ["sliced_add"]
    assert c["resolved"]["canonicalised"] == ["sliced_add", "scratch_negation"]


def test_per_node_mixed_overflow_keeps_sliced_on_grow_nodes():
    """A growing root over shaved leaves: the root's adds are sliced, and the
    difference is the oracle's Cuccaro adder difference on each of the two
    operand sides (`sim.adders.adder_cost`), whatever the root's width."""
    from sim.adders import adder_cost
    req = dict(copy.deepcopy(STARTER_PP), adder="cuccaro", widths=[128, 128],
               tree=[2, 0, 5, 0, 0, 0, 0, 0],
               overflow=["grow", "shave", "shave", "shave", "shave", "shave"])
    plain = _priced(_board("pp", req), "mixed")["bill"]
    sliced = _priced(_board("pp", dict(req, sliced_add=True)), "mixed + sliced")["bill"]
    assert (sliced["grow_nodes"], sliced["shave_nodes"]) == (1, 5)
    adds = [op for op in STARTER_PP["bands"][0]["ops"] if op[0] == 3]
    for cw in (8, 44, 128):
        saved = sum(adder_cost(cw, "cuccaro", op[4], False)[0]
                    - adder_cost(cw, "cuccaro", op[4], True)[0] for op in adds)
        assert int(plain["and"]) - int(sliced["and"]) == 2 * saved
    assert sliced["rotations"] == plain["rotations"]


def test_shave_exact_widths_false_still_refused():
    # A scanned-width walk is a different circuit; it has no shave pricing.
    req = dict(copy.deepcopy(STARTER_PP), exact_widths=False)
    for board, r in (("pp", req), ("ptp", _ptp(overflow="shave", exact_widths=False))):
        reply = _board(board, r)
        assert reply["ok"] is False, board
        assert (reply["stage"], reply["reason"]) == ("product", "shave_options"), board


def test_ptp_bad_arity_refused():
    reply = _board("ptp", _ptp(tree=[2, 0, 3, 0, 1, 1]))
    assert reply["ok"] is False
    assert reply["reason"] == "tree"


@pytest.mark.parametrize("board", ["pp", "ptp"])
def test_shave_tree_spelling_the_band_walk_is_canonicalised(board):
    """A shave walk whose tree spells the band walk (`[1]`, or a root on the
    selected band with every child a band node) is the walk without a tree: the
    tree is dropped, so the program digest (the key the exact-repeat check uses),
    the binding and the bill are the ones of the walk without a tree."""
    if board == "pp":
        plain, arity = copy.deepcopy(STARTER_PP), 5
    else:
        plain, arity = _ptp(overflow="shave"), 4
    a = _priced(_board(board, plain), "no tree")
    assert "canonicalised" not in a["resolved"]
    for tree in ([1], [2, 0, arity] + [1] * arity):
        spelled = dict(copy.deepcopy(plain), tree=tree)
        b = _priced(_board(board, spelled), f"tree {tree}")
        assert b["binding_sha256"] == a["binding_sha256"]
        assert b["bill"] == a["bill"]
        assert b["product"] == a["product"]
        assert b["resolved"]["canonicalised"] == ["tree"]
        if board == "pp":
            assert _digest(spelled) == _digest(plain)
    # Any other tree is another circuit and keeps its own identity.
    other = dict(copy.deepcopy(plain), tree=[2, 0, arity, 0] + [1] * (arity - 1))
    c = _priced(_board(board, other), "leaf child")
    assert "canonicalised" not in c["resolved"] and c["product"]["tree"] is True


@pytest.mark.parametrize("board", ["pp", "ptp"])
def test_grow_tree_keeps_its_spelling(board):
    """On a growing walk an explicit node hands its children their points' exact
    widths (a different circuit, see test_circuits_ptp_tree), and `[1]` stays the
    tree walk's own null control: neither is rewritten."""
    if board == "pp":
        plain, arity = dict(copy.deepcopy(STARTER_PP), overflow="grow"), 5
    else:
        plain, arity = _ptp(), 4
    for tree in ([1], [2, 0, arity] + [1] * arity):
        r = _priced(_board(board, dict(copy.deepcopy(plain), tree=tree)), f"grow {tree}")
        assert "canonicalised" not in r["resolved"]
        assert r["product"]["tree"] is True


def test_shave_gidney_oracle_matches_binary():
    """Shave with Gidney adders holds the widest term's e-1 carries: PP 4777, PTP 6655 at n = 2048."""
    from sim.rsim import Circ
    from sim.shave import TERMS, term_cost
    for a in range(1, 6):
        depart, ret = TERMS["gidney"]
        C = Circ()
        A = C.alloc(a)
        B = C.alloc(a)
        cin = C.alloc(1)[0]
        C.inputs_done()
        depart(C, A, B, cin, 1)
        ret(C, A, B, cin)
        counts = C.counts()
        assert (counts["toffoli"], counts["and"], counts["ancilla_peak"]) == term_cost(a, "gidney")
        assert counts["ancilla_peak"] == a
    pp = _priced(_board("pp", dict(copy.deepcopy(STARTER_PP), adder="gidney")), "pp shave gidney")["bill"]
    ptp_req = {
        "mode": "PhaseTripleProduct",
        "exact_widths": True,
        "scratch_negation": False,
        "overflow": "shave",
        "adder": "gidney",
        "bands": [copy.deepcopy(STARTER_PTP_BAND)],
    }
    ptp = _priced(_board("ptp", ptp_req), "ptp shave gidney")["bill"]
    assert pp["Q"] == 4777
    assert ptp["Q"] == 6655


def test_controlled_on_pp_and_ptp_accepted():
    """Controlled products are accepted on both pp and ptp, and the rules table records the row."""
    pp = _priced(
        _board("pp", dict(copy.deepcopy(STARTER_PP), overflow="grow", controlled=True)),
        "pp controlled",
    )["bill"]
    ptp_req = {
        "mode": "PhaseTripleProduct",
        "exact_widths": True,
        "scratch_negation": False,
        "overflow": "grow",
        "controlled": True,
        "bands": [copy.deepcopy(STARTER_PTP_BAND)],
    }
    ptp = _priced(_board("ptp", ptp_req), "ptp controlled")["bill"]
    assert pp["Q"] == 4302
    assert ptp["Q"] == 7580
    p = subprocess.run([_bin(), "rules", "--json"], capture_output=True, timeout=60)
    assert p.returncode == 0
    rules = {r["id"]: r for r in json.loads(p.stdout.decode().strip())["rules"]}
    assert rules["shave.adder.gidney"]["lean"] == "node_sound_shave_gidney"
    assert rules["product.controlled"]["lean"] == "node_sound_ppLeafCtrl,node_sound_ptp_ctrl"
    assert rules["leaf.uniform"]["lean"] == "node_sound_ptp_leaf_uniform"
