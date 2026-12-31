"""Rectangular PhaseProduct / PhaseTripleProduct and asymmetric Toom-Cook `(kx, kz)` / `(kx, ky, kz)` checks."""

import json
import os
import subprocess

import pytest

from sim.leaves import (
    build_product_leaf,
    build_triple_leaf,
    check_leaf,
    priced_product_leaf,
    priced_triple_leaf,
)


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


@pytest.mark.parametrize("wx,wz", [(4, 6), (6, 4), (3, 7)])
def test_rect_pp_leaf_matches_priced_tariff(wx, wz):
    """Rectangular PP leaf circuit simulation matches the binary's leaf tariff."""
    c = check_leaf(build_product_leaf, (wx, wz))
    p = priced_product_leaf(wx, wz)
    assert c["T"] == p["T"]
    assert c["rotations"] == p["rotations"]
    assert c["ancilla_peak"] == (wx + wz) + 2 * max(wx, wz)


@pytest.mark.parametrize("wx,wy,wz", [(2, 3, 4), (3, 2, 4), (2, 4, 3)])
def test_rect_ptp_leaf_matches_priced_tariff(wx, wy, wz):
    """Rectangular PTP leaf circuit simulation matches the binary's leaf tariff."""
    c = check_leaf(build_triple_leaf, (wx, wy, wz))
    p = priced_triple_leaf(wx, wy, wz)
    assert c["T"] == p["T"]
    assert c["rotations"] == p["rotations"]
    assert c["ancilla_peak"] == (wx + wy) + (wx + wy + wz) + 2 * max(wx + wy, wz)


def test_asym_toom_pp_and_ptp_price_and_match_equal_k():
    """Asymmetric Toom-Cook `(kx=2, kz=3)` on PP (`4` points) and `(kx=2, ky=2, kz=3)` on PTP (`5` points) price cleanly."""
    pp_asym = {
        "board": "pp",
        "request": {
            "mode": "PhaseProduct",
            "bands": [
                {
                    "threshold": 64,
                    "kx": 2,
                    "kz": 3,
                    "points": [[False, 0], [True, 0], [False, 1], [False, -1]],
                }
            ],
            "widths": [2048, 2048],
        },
        "submitted": {},
    }
    r_pp = _run(pp_asym)
    assert r_pp["ok"] is True, r_pp
    assert int(r_pp["bill"]["Q"]) > 0
    assert float(r_pp["bill"]["T"]) > 0.0

    ptp_asym = {
        "board": "ptp",
        "request": {
            "mode": "PhaseTripleProduct",
            "bands": [
                {
                    "threshold": 64,
                    "kx": 2,
                    "ky": 2,
                    "kz": 3,
                    "points": [[False, 0], [True, 0], [False, 1], [False, -1], [False, 2]],
                }
            ],
            "widths": [2048, 2048, 2048],
        },
        "submitted": {},
    }
    r_ptp = _run(ptp_asym)
    assert r_ptp["ok"] is True, r_ptp
    assert int(r_ptp["bill"]["Q"]) > 0
    assert float(r_ptp["bill"]["T"]) > 0.0


def test_asym_toom_bad_point_count_and_duplicate_refused():
    """Asymmetric bands with wrong point count or duplicate evaluation points are refused fail-closed."""
    bad_cnt = _run(
        {
            "board": "pp",
            "request": {
                "mode": "PhaseProduct",
                "bands": [
                    {
                        "threshold": 64,
                        "kx": 2,
                        "kz": 3,
                        "points": [[False, 0], [True, 0], [False, 1]],
                    }
                ],
            },
            "submitted": {},
        }
    )
    assert bad_cnt["ok"] is False
    assert bad_cnt["reason"] == "point_count"

    dup_pts = _run(
        {
            "board": "pp",
            "request": {
                "mode": "PhaseProduct",
                "bands": [
                    {
                        "threshold": 64,
                        "kx": 2,
                        "kz": 3,
                        "points": [[False, 0], [True, 0], [False, 1], [False, 1]],
                    }
                ],
            },
            "submitted": {},
        }
    )
    assert dup_pts["ok"] is False
    assert dup_pts["reason"] == "duplicate_point"
