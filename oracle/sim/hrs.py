"""HRS comparator board: per-site circuit costs and the whole-comparator qubit count.

The binary's reply lists every site of one round in ``ledger.evidence.sites`` with its
template, operand widths, control flag and per-call ``base_T``/``rotations``.  For each
site this module says what a real circuit of that site costs, using the leaf and
Fourier circuits built (and function-checked) elsewhere in the package.

Site templates seen on the board:

``phase_product`` / ``cphase_product``  a PhaseProduct leaf of (xw, zw), controlled or not.
``qft`` / ``scaled_qft``                a Fourier transform of width xw (zw = 0).
``hrs_shell`` (role ``own``)            two Toffolis plus phase-gradient rotations.
"""

from __future__ import annotations

from .leaves import build_product_leaf, check_leaf, priced_product_leaf

LEAF_TEMPLATES = ("phase_product", "cphase_product")
QFT_TEMPLATES = ("qft", "scaled_qft")


def leaf_need_min_t(wx, wz):
    """Ancilla a real product leaf holds at the priced (minimum) T: measured law."""
    return (wx + wz) + 2 * max(wx, wz)


def leaf_need_floor(wx, wz):
    """Unavoidable: the register the leaf's wx+wz rotations act on."""
    return wx + wz


def site_need(site):
    """(floor, min_T_circuit) ancilla need of one site beyond the operand registers."""
    tpl = site.get("template")
    xw, zw = int(site.get("xw", 0)), int(site.get("zw", 0))
    if tpl in LEAF_TEMPLATES:
        return leaf_need_floor(xw, zw), leaf_need_min_t(xw, zw)
    if tpl in QFT_TEMPLATES:
        return 1, 1               # one reusable AND target for the controlled rotations
    return 1, 1


def registers(ledger):
    """Operand registers of the comparator round, from the ledger's half-open map."""
    half = ledger.get("disjoint_half_open", {})
    names = ("data", "work", "flag", "step4_helper", "quotient_bit", "exponent")
    total = 0
    for k in names:
        if k in half:
            lo, hi = half[k]
            total += hi - lo
    return total


def honest_q(reply):
    """(registers, binary Q_live, floor-based Q, min-T-circuit-based Q, worst site)."""
    led = reply["ledger"]
    sites = led["evidence"]["sites"]
    regs = registers(led)
    best_floor = best_circ = 0
    worst = None
    for s in sites:
        f, c = site_need(s)
        if c > best_circ:
            best_circ, worst = c, s
        best_floor = max(best_floor, f)
    return {
        "registers": regs,
        "binary_Q_live": int(led["Q_live"]),
        "Q_floor": regs + best_floor,
        "Q_min_t_circuit": regs + best_circ,
        "worst_site": worst,
    }


def check_leaf_sites(reply, max_width_product=4096):
    """Simulate every PhaseProduct site and compare T and rotations with the price.

    Sites whose operand space is too large to simulate are checked against the closed
    form only (itself verified against built circuits at small widths elsewhere).
    """
    out = []
    seen = {}
    for s in reply["ledger"]["evidence"]["sites"]:
        if s.get("template") not in LEAF_TEMPLATES:
            continue
        xw, zw = int(s["xw"]), int(s["zw"])
        ctrl = bool(s.get("controlled"))
        priced = priced_product_leaf(xw, zw, ctrl)
        key = (xw, zw, ctrl)
        if key not in seen and xw * zw <= 36:
            big, small = (xw, zw) if xw >= zw else (zw, xw)
            seen[key] = check_leaf(build_product_leaf, (big, small), controlled=ctrl,
                                   exhaustive_limit=max_width_product)
        out.append({
            "slot": s["slot"], "xw": xw, "zw": zw, "controlled": ctrl,
            "binary_base_T": int(s["per_call"]["base_T"]),
            "binary_rotations": int(s["per_call"]["rotations"]),
            "priced_T": priced["T"], "priced_rotations": priced["rotations"],
            "simulated": seen.get(key),
            "phase_extra": s.get("phase_extra"),
            "need_floor": leaf_need_floor(xw, zw),
            "need_min_t": leaf_need_min_t(xw, zw),
        })
    return out
