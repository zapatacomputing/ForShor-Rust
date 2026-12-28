#!/usr/bin/env python3
"""Print the Fermat-band vs Toom-band table (markdown).

Fermat rows: built and measured by ``sim/fermat.py`` (composition checked against the whole
built circuit in ``tests/test_circuits_fermat.py``).  Toom rows: the shipped binary's own bills,
frozen in ``fixtures/fermat_toom_reference.json`` and re-priced by the test suite.

    python3 oracle/fermat_table.py
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from sim import fermat as F  # noqa: E402

NS = (128, 2048, 16384)
L_CAP = 1100          # K | 2L forces L >= K/2; beyond this the pointwise products only grow
ADDERS = ("gidney", "cuccaro")


def fermat_rows(n):
    rows = []
    for i in range(1, 12):
        K = 1 << i
        l, b, L = F.band_params(n, K)
        if L > L_CAP or l > n or n - (l - 1) * b <= 0:
            continue
        for adder in ADDERS:
            bc = F.band_cost(n, K, adder)
            lb = F.band_lower_bound(n, K, adder)
            bc["LB_T"] = 4 * lb["N"]
            rows.append(bc)
    return rows


def main():
    ref = json.load(open(os.path.join(HERE, "fixtures", "fermat_toom_reference.json")))
    print(f"Toom: {ref['binary_profile']} (binary sha256 {ref['binary_sha256'][:16]}...)")
    print("T = 4 * (Toffoli + AND), exact; rotations counted separately.\n")
    print("| n | design | Q | T | rotations | note |")
    print("|---|---|---:|---:|---:|---|")
    for n in NS:
        toom = {r["role"]: r["expect"] for r in ref["rows"] if r["n"] == n}
        for role in ("recursive_min_T", "recursive_min_Q", "recursive_min_QxT", "one_band_min_T"):
            e = toom[role]
            print(f"| {n} | Toom {role} | {e['Q']} | {int(e['base_T'])} | {e['rotations']} | {e['leaves']} leaves |")
        rows = fermat_rows(n)
        best_t = min(rows, key=lambda r: (r["T"], r["Q"]))
        best_q = min(rows, key=lambda r: (r["Q"], r["T"]))
        best_qt = min(rows, key=lambda r: r["Q"] * r["T"])
        best_lb = min(rows, key=lambda r: r["LB_T"])
        for name, r in (("min T", best_t), ("min Q", best_q), ("min QxT", best_qt)):
            print(f"| {n} | Fermat {name} | {r['Q']} | {r['T']} | {r['rotations']} | "
                  f"K={r['K']} L={r['L']} {r['adder']} |")
        print(f"| {n} | Fermat, transforms as bare adders, pointwise schoolbook | - | {best_lb['LB_T']} | - | "
              f"K={best_lb['K']} L={best_lb['L']} {best_lb['adder']} |")
        tt = toom["recursive_min_T"]
        # measured sensitivity: pointwise stage priced at the binary's best Toom bill for an (L+1)-bit product
        pw = {r["w"]: r["expect"] for r in ref["pointwise_rows"]}[best_t["L"] + 1]
        leafN = int(pw["toffoli"]) + int(pw["and"])
        lbk0 = F.band_lower_bound(n, best_t["K"], best_t["adder"])
        sens_meas = 4 * (best_t["N_rest"] + best_t["K"] * leafN)
        sens_bare = 4 * (lbk0["N_transforms"] + best_t["K"] * leafN)
        print(f"| {n} | Fermat, pointwise priced at binary best Toom bill for a {best_t['L'] + 1}-bit product ({leafN} each), transforms measured | - | {sens_meas} | - | "
              f"{sens_meas / int(tt['base_T']):.2f}x Toom |")
        print(f"| {n} | same, transforms as bare adders | - | {sens_bare} | - | {sens_bare / int(tt['base_T']):.2f}x Toom |")
        ks = {r["K"] for r in rows if r["adder"] == best_t["adder"]}
        nbr = [min(r["T"] for r in rows if r["K"] == k and r["adder"] == best_t["adder"]) for k in (best_t["K"] // 2, best_t["K"] * 2) if k in ks]
        print(f"| {n} | min T interior to the sweep (L cap {L_CAP}) | - | neighbours K/2, 2K: {nbr} | - | {'yes' if all(t > best_t['T'] for t in nbr) and len(nbr) == 2 else 'NO: on the edge of the sweep'} |")
        print(f"| {n} | **ratio Fermat min T / Toom min T** | "
              f"{best_t['Q'] / tt['Q']:.2f}x | {best_t['T'] / int(tt['base_T']):.2f}x | | "
              f"bare-adder transforms + schoolbook pointwise / Toom {best_lb['LB_T'] / int(tt['base_T']):.2f}x |")
        need = (int(tt["base_T"]) // 4 - best_t["N_rest"]) / best_t["N_pointwise"]
        print(f"| {n} | pointwise stage must cost at most this fraction of the measured schoolbook one for Fermat (same K, adder) to tie Toom min T | | | | "
              f"{need:.2f} (the rest of the band alone is {best_t['N_rest'] / (int(tt['base_T']) // 4):.2f} of Toom) |")
        lbk = F.band_lower_bound(n, best_t["K"], best_t["adder"])
        need_lb = (int(tt["base_T"]) // 4 - lbk["N_transforms"]) / best_t["N_pointwise"]
        print(f"| {n} | same, with every ring add granted as one bare adder and conversions free | | | | {need_lb:.2f} |")
        drot = int(tt["rotations"]) - best_t["rotations"]
        dT = best_t["T"] - int(tt["base_T"])
        be = f"{dT / drot:.0f}" if drot > 0 else "never (Fermat has no fewer rotations)"
        print(f"| {n} | rotation cost at which Fermat min T ties Toom min T | | | | {be} T per rotation |")


if __name__ == "__main__":
    main()
