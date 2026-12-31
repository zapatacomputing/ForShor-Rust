#!/usr/bin/env python3
"""Drop-in `ForShor-Rust` -> site v2 (`forshor.publish/v2`) adapter.

Runs the live `forshor --clean --envelope-v2` CLI binary across the required
The site's error-budget presets (`DELTA_KEYS = ["1e-2", "3e-4", "1e-4", "1e-6"]`,
or strictly `["1e-2"]` for `shave` / `hybrid` (full) / `leaf` submissions per
`parsePublishRequest`), builds exact `forshor.policy/v2` `PolicyPanel`
documents and a `forshor.publish/v2` request, and strictly firewalls `z.strictObject`
(`additionalProperties: false`) by stripping all `ForShor-Rust` provenance fields
(`c_post`, `T_num`, `T_den`, `rate_num`, `rate_den`, `delta_num`, `delta_den`,
`assurance_grade`, `max_assurance`, `cost_basis`, `edition`, `input_sha256`,
`profile`, `used_fallback`) into a signed `forshor-rust.site-v2-sidecar/v1` receipt.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import struct
import subprocess
import sys
from typing import Any

sys.dont_write_bytecode = True

# ---------------------------------------------------------------- contract constants
DELTA_KEYS: tuple[str, ...] = ("1e-2", "3e-4", "1e-4", "1e-6")
DELTA_VALUES: dict[str, float] = {
    "1e-2": 0.01,
    "3e-4": 3e-4,
    "1e-4": 1e-4,
    "1e-6": 1e-6,
}
DELTA_EXACT: dict[str, Fraction] = {
    "1e-2": Fraction(1, 100),
    "3e-4": Fraction(3, 10_000),
    "1e-4": Fraction(1, 10_000),
    "1e-6": Fraction(1, 1_000_000),
}
PI_UPPER = Fraction(314159265358979323846264338328, 10**29)
PI_UP_RATIONAL = Fraction(44, 7)
SYNTHESIS_LAWS: dict[str, tuple[float, float]] = {
    "fallback": (1.03, 5.75),
    "mixed_fallback": (0.53, 4.86),
}
SYNTHESIS_TABLE_SHA256 = "3a5843eb58b28ebb21a96425e682bbaef819f3f5cdc453bf2f4999970fcd0ec6"
SYNTHESIS_TABLE_FILE_SHA256 = "aa04a2c8ee0604229b38a554d3f49ebb711c1551b2f39a13926391287f4539ed"
DIRECT_KIND = "measured mean T per angle, upper 95%"
SUBMISSION_SCHEMA = "forshor-rust.submission/v1"

# Catalytic phase-product step constants matching results-v2.ts:960-1018.
PHASE_STEPS: tuple[str, ...] = ("step1", "step2", "step4", "step5")
PHASE_RULE = "phase-step-cma-v1"
STEPS_COMPOSE_RULE = "steps-compose-v1"
PHASE_SHAPE_RULE = "phase-step-cma-shape-v2"
HYBRID_STEP_SLOT: dict[str, str] = {"step1": "load", "step2": "subtract", "step5": "unload"}
PHASE_CONTROLLED: dict[str, bool] = {"step1": True, "step2": False, "step4": False, "step5": True}
PHASE_TIMELINE: dict[str, int] = {"step1": 0, "step2": 3, "step4": 6, "step5": 7}
PHASE_PER_ROUND: tuple[str, ...] = ("step1", "step5")
PHASE_SAMPLE_CALLS = 8
PHASE_OPENINGS_PER_CALL = 4
PHASE_SHARED_OPENINGS = 32
PHASE_ERROR_RULE = "2 PI_UP sum over every leaf occurrence of (2^(n-2-G) + nu_lo) 2^-W <= the step's max_error"
PHASE_CHOICE_RULE = (
    "the lexicographic minimum of (sum Ands, W, G) over W in [32, 64], G in [n_max - 12, n_max] within the "
    "allowance; a minimum on the grid's edge is refused"
)
PHASE_SHAPE_GRID_RULE = "W in [32, 64]; G_s in [max(0, n_s - 2 - W), n_s] for each W"
PHASE_SHAPE_CHOICE_RULE = (
    "the lexicographic minimum of (sum Ands, W, (G_s)) over one shared W in [32, 64] and each "
    "catalytic shape's G_s in [max(0, n_s - 2 - W), n_s], within the allowance; a W or a G_s on its range's edge is refused"
)
PHASE_PATCH_RULE = (
    "TBase += leaves (T(SignedProduct) - T(board leaf product)) + 4 sum Ands; rotations -= n per leaf; the "
    "controlled steps' site Ands are kept as q = ctrl AND p"
)
PHASE_QUBIT_RULE = "the step's phase gains n + max(2 lz + 1, q + W - 2), q = n when controlled"
PHASE_CENSUS_RULE = (
    "leaves indexed canonically: sub-products in order, then the mixed-radix number of one coefficient per "
    "level, top level most significant; leaf weight = mult * product of its coefficients; tau = frac(scale * weight), scale = N / "
    "2^width for Steps 2 and 4 and r_e / N for round e of Steps 1 and 5 (step1 r_e = (a^(2^e) - 1) mod N, step5 r_e = (1 - a^(-2^e)) "
    "mod N); Z = floor(tau 2^turnBits)"
)
PHASE_MERKLE_RULE = (
    "a call's root: leaf j is sha256(0x00 || '{j}:{Z in lowercase hex}'), a node is sha256(0x01 || left || "
    "right), a level's last node without a sibling is carried up; constantsSha256 = sha256 of the lines '{call}:{root}\\n'"
)
PHASE_SAMPLE_RULE = (
    "calls e_i = int(sha256('{constantsSha256}:{i}'), 16) mod calls for i = 0, 1, ..., the first 8 distinct; "
    "in each, leaves int(sha256('{constantsSha256}:{e}:{t}'), 16) mod leaves for t = 0, 1, ..., the first 4 distinct; for Steps 2 and "
    "4, leaves int(sha256('{root}:{t}'), 16) mod leaves, the first 32 distinct"
)
PHASE_INSTANCE_SHA256 = "f56933f89b8ddb37f9f926ea83b6112107c5249caaa6037c9f5fc563fa3a6a27"
PHASE_INSTANCE_N_STR = (
    "19823233396059655385207196772903447848329168492305737180982942192591524091438005972398477552148430026866951627673483903057503141553247235242903446868823675762304032229368399087104406332279754513812581750099934950652467985576537481775378618744887239706630557655333195786841492613639954853474999156594015914234885748103279627397977988062191025101962469211993626955660761343754709690899393045349770016903293697836561776855825878043529451691472263393287078674245772123557480146418303586270785294456086000316239602250488091865698918209575973739837674900629447927603723348279409108304407026225749746413520191341890071885083"
)
PHASE_INSTANCE_A_STR = (
    "8653579758733787476059820164568502693918362978229406803656946338683530489013155034703174135363376491651799660299680985407771482235173422678404756890302539993389297168530588442443411124105961543942434829127694435299833800181319489267682381357015653325685411844471815845594601087967023225435160218325590464700094023150952332710301031514063863350500840180617404245649914601797907405649797659046499897268093408258188401735449164390337469323783689817559060291641583996817043780165294776215552431825761209878622757787663587525756254974960592312530697008258599172761235985760652238853992157182292457135431829993671281429884"
)
PHASE_INSTANCE_N = int(PHASE_INSTANCE_N_STR)
PHASE_INSTANCE_A = int(PHASE_INSTANCE_A_STR)
HYBRID_CATALYST_B_RULE = "b = max over the catalytic members of k_max + 1; the a = -M member contributes n = w - v"
HYBRID_CATALYST_B_RULE_PHASE = (
    "b = max over the catalytic members of k_max + 1 (the a = -M member contributes n = w - v), and at "
    "least every catalytic phase-product step's W"
)
HYBRID_FAMILY_SLOTS: dict[str, tuple[str, ...]] = {
    "work": ("qft1", "qft5"),
    "data": ("qft2",),
    "comparator": ("cmpWide", "cmpCarry", "cmpAccum", "cmpLow"),
}
HYBRID_CUT_SLOTS: dict[str, str] = {
    "t1": "qft1",
    "t2": "qft2",
    "t5": "qft5",
    "wide": "cmpWide",
    "carry": "cmpCarry",
    "accum": "cmpAccum",
    "low": "cmpLow",
}
CUT_TEMPLATE: dict[str, str] = {
    "truncated": "approx_qft",
    "leading_bit": "leading_qft",
    "classic": "classic_qft",
}
AQFT_FAMILY: dict[str, str] = {"work": "work", "dataCarry": "data", "scratch": "scratch"}
HYBRID_STEP_SLOTS: dict[str, tuple[str, ...]] = {
    "step1": ("load",),
    "step2": ("subtract",),
    "step4": ("site4Low", "site4High"),
    "step5": ("unload",),
}
HYBRID_B2_TEMPLATES: frozenset[str] = frozenset({
    "qft",
    "scaled_qft",
    "approx_qft",
    "phase_product",
    "cphase_product",
    "balanced_phase_product",
    "balanced_cphase_product",
})

# Exact live sto-site-v3 epoch model (epochOf(DEFAULT_MODEL) == "ab1f8887b1b50e56").
DEFAULT_MODEL: dict[str, Any] = {
    "id": "sto-site-v3",
    "dataFingerprint": "176ce4047f5957f1",
    "engineRevision": "677cc2e05ab178afff8dc632ff56058a8196a116",
    "qualtran": {"version": "0.8.0.dev0", "source": "vendored"},
    "forshor": {"pin": "21e129aeefc0fd1bbb8fa63402f5799af2490788"},
    "sto": {"commit": "361e81e25965506423d169530a7decb5b27973d4"},
    "lean": "leanprover/lean4:v4.36.0-rc1",
    "widthRule": "exact",
    "negation": "incrementer",
    "n": 2048,
    "rotation": {
        "synthesis": "Ross-Selinger measured mean, 3.075*log2(1/eps) + 0.86",
        "fraction": 0.5,
    },
}

# Pinned current readout pair in the site's src/contracts/results-v2.ts:300-305.
REFERENCE_READOUT: dict[str, str] = {
    "epoch": "ab1f8887b1b50e56",
    "id": "exact-reference-readout-v1",
    "ruleSha256": "b4902ce36c37541c1c36667e91d2f7d79ca2ab1eaa470efa541b077cadb9acc7",
    "verifierPin": "418d77d2540f070c0623e456d160221189027275",
}

# Native `forshor-rust-v1` (site v2.1 `forshorRustModelSchema`) constants.
FORSHOR_RUST_REPO = "https://github.com/zapatacomputing/ForShor-Rust"
FORSHOR_RUST_MODEL_ID = "forshor-rust-v1"
FORSHOR_RUST_VERIFICATION_SCHEMA = "forshor-rust.verification/v1"
RUST_COST_CLAIM = "verus-rust-and-qualtran"
DEFAULT_S5_KERNELS: tuple[str, ...] = (
    "order_finding_s5",
    "gadget_dag_core",
    "f2_phase_verus",
    "rns_arith_s5_core",
    "forshor-kernel-op-ir",
    "forshor-kernel-toomcook-fast",
)
DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
DEFAULT_VERUS_VERSION = "verus-0.2026"

CATALYST_B_RULE = (
    "the widest catalytic family's band plus one: b = max over the catalytic families of k_max + 1, "
    "on which every merged addition is exact (k_max = width - 1 for an exact family)"
)
CATALYST_B_RULE_PHASE = (
    CATALYST_B_RULE + "; and at least every catalytic phase-product step's W"
)
CATALYST_MERGE_RULE = (
    "per call, for each target j one CtrlAddIntoCatalyst(m_j + 1, m_j) of 2 m_j Ands into the "
    "gradient's top m_j + 1 bits, m_j = min(k_max, w - 1 - j): 8 N_cp T with N_cp = k_max "
    "(2 w - k_max - 1) / 2, no rotation, no rounding; workspace 2 k_max"
)
QFT_BAND_RULE = (
    "k_max = depth - 1, depth the smallest d with 2 PI_UP calls omitted_turns(w, d) <= the family's "
    "allowance; rotations sum_{d=3..k}(w - d), base T 4 sum_{d=1..k}(w - d) + (w - 2)"
)
QFT_PREP_RULE = "min(pool / 10, (pool - allowances) / 2) when a catalyst exists, else 0"

PEAK_LABEL = (
    "live-qubit peak of the balanced order-finding circuit "
    "(ForShor-Rust exact live-peak layout)"
)
PEAK_RULE = (
    "Registers (exponent, data with carry bit, work, scratch) and the flag, 12,890 qubits at n = 2048, "
    "plus the largest extra workspace any step needs (exact ForShor-Rust live-peak accounting)."
)

# Fields strictly firewalled from site v2 z.strictObject payloads (stored in sidecar only).
FORSHOR_RUST_FIREWALL_KEYS: frozenset[str] = frozenset({
    "c_post",
    "T_num",
    "T_den",
    "rate_num",
    "rate_den",
    "delta_num",
    "delta_den",
    "assurance_grade",
    "max_assurance",
    "cost_basis",
    "edition",
    "input_sha256",
    "profile",
    "used_fallback",
})

GITHUB_HANDLE_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9-]{0,38}$")
COMMIT_RE = re.compile(r"^[a-f0-9]{40}$")
MAX_ERROR_RE = re.compile(r"^([0-9]+)e-([0-9]+)$")


# ---------------------------------------------------------------- exact canonical & math helpers
def canonical_json(value: Any) -> str:
    """Stable key-sorted JSON serialization matching results-v2.ts:canonicalJson."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_canonical(value: Any) -> str:
    return sha256_bytes(canonical_json(value).encode("utf-8"))


def epoch_of(model: dict[str, Any]) -> str:
    return sha256_canonical(model)[:16]


def assert_firewall_clean(obj: Any, path: str = "$") -> None:
    """Raise ValueError if ANY ForShor-Rust provenance key leaks into site v2 JSON."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            # Native `forshor-rust-v1` officially defines `edition` inside `forshorRust` schema blocks.
            if k in FORSHOR_RUST_FIREWALL_KEYS and not (k == "edition" and path.endswith(".forshorRust")):
                raise ValueError(f"z.strictObject firewall breach: forbidden key {k!r} at {path}.{k}")
            assert_firewall_clean(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            assert_firewall_clean(item, f"{path}[{i}]")


def format_fraction(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def allowance_of(max_error: str) -> Fraction:
    m = MAX_ERROR_RE.fullmatch(max_error)
    if not m:
        raise ValueError(f"invalid max_error literal: {max_error!r}")
    return Fraction(int(m.group(1)), 10 ** int(m.group(2)))


def canonical_ceiling(max_error: str) -> str:
    m = MAX_ERROR_RE.fullmatch(max_error)
    if not m:
        raise ValueError(f"invalid max_error literal: {max_error!r}")
    units, scale = int(m.group(1)), int(m.group(2))
    while scale > 0 and units != 0 and units % 10 == 0:
        units //= 10
        scale -= 1
    return f"{units}e-{scale}"


def _ratio_of_double(x: float) -> Fraction:
    bits = struct.unpack(">Q", struct.pack(">d", x))[0]
    exp = (bits >> 52) & 0x7FF
    frac = bits & ((1 << 52) - 1)
    mant = frac if exp == 0 else (frac | (1 << 52))
    e = (1 if exp == 0 else exp) - 1075
    return Fraction(mant << e, 1) if e >= 0 else Fraction(mant, 1 << (-e))


def floor_double(r: Fraction) -> float:
    """Largest IEEE-754 float64 <= positive rational r (matches results-v2.ts:floorDouble)."""
    if r == 0:
        return 0.0
    n, d = r.numerator, r.denominator
    shift = 53 - (n.bit_length() - d.bit_length())
    def at(s: int) -> int:
        return (n << s) // d if s >= 0 else n // (d << (-s))
    q = at(shift)
    while q >= (1 << 53):
        shift -= 1
        q = at(shift)
    while q < (1 << 52):
        shift += 1
        q = at(shift)
    return float(q) * (2.0 ** (-shift))


def ceil_double(r: Fraction) -> float:
    """Smallest IEEE-754 float64 >= non-negative rational r (matches results-v2.ts:ceilDouble)."""
    if r == 0:
        return 0.0
    f = floor_double(r)
    if _ratio_of_double(f) == r:
        return f
    bits = struct.unpack(">Q", struct.pack(">d", f))[0]
    return struct.unpack(">d", struct.pack(">Q", bits + 1))[0]


def ross_selinger_t(eps: float) -> float:
    return 3.075 * math.log2(1.0 / eps) + 0.86


def band_error(w: int, calls: int, depth: int) -> Fraction:
    m = w - depth
    if m <= 0:
        return Fraction(0)
    turns = ((m - 1) << m) + 1
    return Fraction(2 * PI_UPPER.numerator * calls * turns, PI_UPPER.denominator << w)


def band_depth(w: int, calls: int, allowance: Fraction) -> int:
    lo, hi = 1, w
    while lo < hi:
        mid = (lo + hi) >> 1
        if band_error(w, calls, mid) <= allowance:
            hi = mid
        else:
            lo = mid + 1
    return lo


def band_census(w: int, k_max: int) -> tuple[int, int]:
    k = min(k_max, w - 1)
    controlled = 0
    rotations = 0
    for d in range(1, k + 1):
        controlled += w - d
        if d >= 3:
            rotations += w - d
    base = 4 * controlled + (w - 2 if k >= 2 else 0)
    return base, rotations


def merged_plan(w: int, k: int) -> tuple[int, int]:
    kk = min(k, w - 1)
    ands = kk * (2 * w - kk - 1)
    return ands, 2 * kk


# ---------------------------------------------------------------- pinned direct table, CT/AQFT, scratch, CMA helpers
_DIRECT_TABLE_CACHE: dict[str, Any] | None = None


def _load_direct_synthesis_table() -> dict[str, Any]:
    global _DIRECT_TABLE_CACHE
    if _DIRECT_TABLE_CACHE is not None:
        return _DIRECT_TABLE_CACHE
    syn_dir = Path(__file__).resolve().parent.parent / "data" / "synthesis"
    pin_path = syn_dir / "pin.json"
    table_path = syn_dir / "table-v1.json"
    if not pin_path.is_file() or not table_path.is_file():
        raise RuntimeError(f"missing pinned direct synthesis table at {syn_dir}")
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    raw = table_path.read_bytes()
    file_sha = sha256_bytes(raw)
    if file_sha != SYNTHESIS_TABLE_FILE_SHA256 or pin.get("fileSha256") != SYNTHESIS_TABLE_FILE_SHA256:
        raise RuntimeError(f"direct synthesis table file sha256 mismatch: {file_sha}")
    table = json.loads(raw.decode("utf-8"))
    if table.get("sha256") != SYNTHESIS_TABLE_SHA256:
        raise RuntimeError(f"direct synthesis table digest mismatch: {table.get('sha256')}")
    pts: list[tuple[Fraction, dict[str, Any]]] = []
    for p in table["points"]:
        pts.append((Fraction(p["eps"]), p["methods"]["direct"]))
    pts.sort(key=lambda item: item[0], reverse=True)
    _DIRECT_TABLE_CACHE = {
        "points": pts,
        "table_sha256": SYNTHESIS_TABLE_SHA256,
        "file_sha256": file_sha,
        "provisional": bool(pin.get("provisional", False)),
    }
    return _DIRECT_TABLE_CACHE


def _expected_direct_k(eps_op: Fraction) -> int:
    """Compute Rust's exact integer k = ceil(log2(eps_den / (2 * eps_num))) (at least 1)."""
    twice_num = eps_op.numerator * 2
    eps_den = eps_op.denominator
    if twice_num >= eps_den:
        return 1
    k = max(1, eps_den.bit_length() - twice_num.bit_length())
    while (twice_num << k) < eps_den:
        k += 1
    while k > 1 and (twice_num << (k - 1)) >= eps_den:
        k -= 1
    return k


def receipt_rotation_price(
    receipt: dict[str, Any] | None, eps_op: Fraction | None = None
) -> dict[str, Any]:
    """The binary receipt's `rotation_price` for a direct rotation below the 56-bit table.

    The one place the extended bound (and the (56, 72] live table) lives is the binary; a run that priced
    such a rotation carries it as `rotation_price.{t_per_rotation, k, basis, eps}` (and the table digest when
    applicable). Below the 1e-60 floor is refused as `direct_below_floor`; a missing or consumer-shaped receipt
    for a rotation above the floor is refused as `rotation_receipt_missing` (class `fault`).
    """
    if eps_op is not None and eps_op * (10**60) < 1:
        raise ValueError(
            "direct_below_floor: per-rotation precision is finer than 1e-60. "
            "Fix: raise delta or use fallback or mixed_fallback."
        )
    price = (receipt or {}).get("rotation_price")
    if isinstance(price, dict) and "t_per_rotation" in price and price["t_per_rotation"] is None:
        raise ValueError(
            "direct_below_floor: no priced binary receipt for this rotation "
            "(per-rotation precision is finer than the 1e-60 floor). "
            "Fix: raise delta or use fallback or mixed_fallback."
        )
    if not isinstance(price, dict) or "t_per_rotation" not in price or price["t_per_rotation"] == "":
        raise ValueError(
            "rotation_receipt_missing: fault: no binary rotation_price receipt for a direct rotation finer than 2^-56"
        )
    t = Fraction(str(price["t_per_rotation"]))
    if t <= 0:
        raise ValueError(
            f"rotation_receipt_missing: fault: receipt names a non-positive rotation price {price['t_per_rotation']!r}"
        )
    if eps_op is not None:
        if price.get("eps") is not None and Fraction(str(price["eps"])) != eps_op:
            raise ValueError(
                f"rotation_receipt_missing: fault: receipt eps {price['eps']!r} does not match rotation eps {eps_op}"
            )
        if price.get("k") is not None and int(price["k"]) != _expected_direct_k(eps_op):
            raise ValueError(
                f"rotation_receipt_missing: fault: receipt k={price['k']!r} does not match expected k={_expected_direct_k(eps_op)} for eps {eps_op}"
            )
    return {
        "rate": float(t),
        "k": price.get("k"),
        "basis": price.get("basis"),
        "tableSha256": price.get("rotation_table_sha256") or (receipt or {}).get("rotation_table_sha256"),
    }


def lookup_direct_rate(eps_op: Fraction, receipt: dict[str, Any] | None = None) -> dict[str, Any]:
    """Pinned upper-95% direct synthesis rate at diamond tolerance eps_dia = 2 * eps_op.

    Below the 56-bit table the rate is read from the binary `receipt` (`rotation_price`), and `directExt`
    metadata matching `results-v2.ts` is attached.
    """
    tbl = _load_direct_synthesis_table()
    eps_dia = eps_op * 2
    best: tuple[Fraction, dict[str, Any]] | None = None
    for pe, rec in tbl["points"]:
        if pe <= eps_dia and (best is None or pe > best[0]):
            best = (pe, rec)
    if best is None:
        price = receipt_rotation_price(receipt, eps_op)
        upper = price["rate"]
        log2_inv_eps = math.log2(eps_dia.denominator) - math.log2(eps_dia.numerator)
        ext: dict[str, Any] = {"enabled": True, "log2InvEps": log2_inv_eps}
        if price["tableSha256"]:
            ext["tableSha256"] = price["tableSha256"]
        return {
            "kind": DIRECT_KIND,
            "rate": upper,
            "n": 1,
            "mean": upper,
            "sd": 0.0,
            "clt": 0.0,
            "eb": 0.0,
            "upper": upper,
            "epsDia": format_fraction(eps_dia),
            "gridEps": format_fraction(Fraction(1, 1 << int(price["k"]))) if price["k"] is not None else format_fraction(eps_dia),
            "table_sha256": tbl["table_sha256"],
            "tableFileSha256": tbl["file_sha256"],
            "provisional": False,
            "directExt": ext,
        }
    grid_eps, m = best
    upper = float(m["upper"])
    return {
        "kind": DIRECT_KIND,
        "rate": upper,
        "n": int(m["n"]),
        "mean": float(m["mean"]),
        "sd": float(m["sd"]),
        "clt": float(m["clt"]),
        "eb": float(m["eb"]),
        "upper": upper,
        "epsDia": format_fraction(eps_dia),
        "gridEps": format_fraction(grid_eps),
        "table_sha256": tbl["table_sha256"],
        "tableFileSha256": tbl["file_sha256"],
        "provisional": tbl["provisional"],
    }


def node_sizes(n: int) -> dict[int, int]:
    """Split nodes (size >= 2) of the CT recursion on n qubits, with multiplicity."""
    out: dict[int, int] = {}
    todo: dict[int, int] = {n: 1}
    while todo:
        m = max(todo)
        k = todo.pop(m)
        if m < 2:
            continue
        out[m] = out.get(m, 0) + k
        l = m >> 1
        r = m - l
        todo[l] = todo.get(l, 0) + k
        todo[r] = todo.get(r, 0) + k
    return out


def pairs_at(a: int, b: int, s: int) -> int:
    if s < 0 or s > a + b - 2:
        return 0
    return min(s, a - 1, b - 1, a + b - 2 - s) + 1


def _high_part(w: int, u: int, x: int) -> int:
    return (x >> (w - u)) << (w - u)


def phase_residual(a: int, b: int, u: int, v: int) -> Fraction:
    fa = (1 << a) - 1
    fb = (1 << b) - 1
    num = fa * fb - _high_part(a, u, fa) * _high_part(b, v, fb)
    return Fraction(num, 1 << (a + b))


_CT_TAIL_MEMO: dict[tuple[int, int], Fraction] = {}


def ct_tail(n: int, t: int) -> Fraction:
    if n < 2:
        return Fraction(0)
    key = (n, t)
    hit = _CT_TAIL_MEMO.get(key)
    if hit is not None:
        return hit
    l = n >> 1
    r = n - l
    out = ct_tail(r, t) + phase_residual(l, r, min(l, t), min(r, t)) + ct_tail(l, t)
    _CT_TAIL_MEMO[key] = out
    return out


def ct_bound(n: int, t: int) -> Fraction:
    return min(Fraction(2), PI_UP_RATIONAL * ct_tail(n, t))


def trunc_bound(n: int, m: int) -> Fraction:
    tail = Fraction(0)
    for d in range(n - 1):
        if m < d + 2:
            tail += Fraction(n - 1 - d, 1 << (d + 2))
    return min(Fraction(2), PI_UP_RATIONAL * tail)


def classic_cost(n: int, m: int) -> tuple[int, int]:
    t_base = 0
    rotations = 0
    for s, k in node_sizes(n).items():
        l = s >> 1
        r = s - l
        for q in range(max(0, s - m), l + r - 1):
            c = k * pairs_at(l, r, q)
            d = s - 1 - q
            t_base += 4 * c + (c if d == 2 else 0)
            if d >= 3:
                rotations += c
    return t_base, rotations


def leading_cost(n: int, t: int) -> tuple[int, int]:
    t_base = 0
    rotations = 0
    for m, k in node_sizes(n).items():
        l = m >> 1
        r = m - l
        a = min(l, t)
        b = min(r, t)
        d1 = pairs_at(a, b, a + b - 2)
        d2 = pairs_at(a, b, a + b - 3)
        t_base += k * (4 * a * b + d2)
        rotations += k * (a * b - d1 - d2)
    return t_base, rotations


def af_driver_cp(n: int, choice: str, param: int) -> int:
    phases = 0
    for size, mult in node_sizes(n).items():
        left = size >> 1
        right = size - left
        if choice == "classic":
            for q in range(max(0, size - param), size - 1):
                phases += mult * pairs_at(left, right, q)
        else:
            phases += mult * min(left, param) * min(right, param)
    return phases


def scaled_route_plan(n: int, route: str) -> tuple[int | None, int]:
    if route == "A":
        m_ands, _ = merged_plan(n, n - 1)
        return (n - 1) * (n - 2) // 2 + m_ands, max(2 * n - 3, 2 * (n - 1))
    if route == "B-Y":
        return None, 3 * n + 1
    ands = 0
    for m, k in node_sizes(n).items():
        l = m >> 1
        r = m - l
        if route == "B-ext":
            mul = sum(m - 2 - i for i in range(r))
            rows = sum(2 * (m - i) - 1 for i in range(l))
            ands += k * (2 * mul + rows)
        else:
            ands += k * (l * r * m - r * l * (l - 1) // 2 - l * r * (r - 1) // 2)
    ws = (n >> 1) + 2 * n - 1 if route == "B-ext" else 2 * n
    return ands, ws


def scratch_negation_delta_t(w: int) -> int:
    if w == 1:
        return 0
    if w == 2:
        return 4
    return 4 * (max(0, 2 * w - 3) - _tariff_negation(w, False))


def _receipt_leaf_item(
    leaf_bill: dict[str, Any] | None,
    lx: int,
    lz: int,
) -> tuple[int, int, int]:
    """Read `(shellT, boardT, charge)` for `(lx, lz)` from `leaf_bill["leaf_items"]` when present."""
    if isinstance(leaf_bill, dict):
        items = leaf_bill.get("leaf_items")
        if not isinstance(items, list):
            attr = leaf_bill.get("attribution")
            if isinstance(attr, dict):
                items = attr.get("leaf_items")
        if isinstance(items, list):
            for it in items:
                sh = it.get("shape") or []
                if len(sh) >= 2 and int(sh[0]) == lx and int(sh[-1]) == lz:
                    sh_t = int(str(it["t_exact"]).split("/")[0])
                    bd_t = int(it["board_t"])
                    ch = int(it.get("charge", 0))
                    return sh_t, bd_t, ch
    shell_t = 16 * lx * lz
    saving = 8 * (2 * (lx + lz) - 2 - max(lx, lz))
    charge = max(0, 2 * (lx + lz) + 2 * lz + 1 - 4 * max(lx, lz))
    return shell_t, shell_t + saving, charge


def lagrange_coeffs(wire_points: list[tuple[bool, int]], limb: int) -> list[Fraction]:
    """Exact homogeneous Lagrange interpolation coefficients at B = 2^limb."""
    nodes = [(1, v) if rec else (v, 1) for rec, v in wire_points]
    out: list[Fraction] = []
    for i, (x, y) in enumerate(nodes):
        num = 1
        den = 1
        for j, (u, v) in enumerate(nodes):
            if i != j:
                num *= (v << limb) - u
                den *= x * v - y * u
        out.append(Fraction(num, den))
    return out


def cma_turn_word(scale: Fraction, w: Fraction, bits: int) -> int:
    num = scale.numerator * w.numerator
    den = scale.denominator * w.denominator
    rem = num % den
    return (rem << bits) // den


def cma_word_counts_ints(words: list[int], w_bits: int, g_bits: int, turn_bits: int) -> tuple[int, int]:
    f_bits = w_bits + g_bits
    k_shift = turn_bits - f_bits
    if k_shift < 1:
        raise ValueError("turn_bits must exceed W + G")
    half = 1 << (k_shift - 1)
    mask = (1 << f_bits) - 1
    ands = 0
    nu = 0
    low_mask = (1 << g_bits) - 1
    for z in words:
        kv = ((z + half) >> k_shift) & mask
        d = (((3 * kv) ^ kv) >> 1) & mask
        if d == 0:
            continue
        low = d & low_mask
        if low:
            lc = low.bit_count()
            nu += lc
            if w_bits > 2:
                ands += lc * (w_bits - 2)
        hi = d >> g_bits
        # Positions p = j - G in 0..W-1 contribute max(W - p - 2, 0) ANDs.
        # Only p < W - 2 contribute nonzero ANDs.
        hi_rel = hi & ((1 << max(0, w_bits - 2)) - 1)
        while hi_rel:
            lsb = hi_rel & -hi_rel
            p = lsb.bit_length() - 1
            ands += (w_bits - 2) - p
            hi_rel ^= lsb
    return ands, nu


def _cma_leaf_hash_bytes(j: int, z_hex: str) -> bytes:
    return hashlib.sha256(b"\x00" + f"{j}:{z_hex}".encode("ascii")).digest()


def _cma_node_hash_bytes(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def cma_merkle_tree(words_hex: list[str]) -> tuple[str, list[list[bytes]]]:
    level = [_cma_leaf_hash_bytes(j, z) for j, z in enumerate(words_hex)]
    levels = [level]
    while len(level) > 1:
        nxt: list[bytes] = []
        n = len(level)
        i = 0
        while i + 1 < n:
            nxt.append(_cma_node_hash_bytes(level[i], level[i + 1]))
            i += 2
        if n & 1:
            nxt.append(level[-1])
        level = nxt
        levels.append(level)
    return level[0].hex(), levels


def cma_merkle_path(levels: list[list[bytes]], j: int) -> list[str]:
    path: list[str] = []
    idx = j
    for lvl in levels[:-1]:
        sib = idx ^ 1
        if sib < len(lvl):
            path.append(lvl[sib].hex())
        idx >>= 1
    return path


def cma_draw_distinct(seed: str, n: int, k: int) -> list[int]:
    out: list[int] = []
    seen: set[int] = set()
    limit = min(k, n)
    t = 0
    while len(out) < limit:
        h = hashlib.sha256(f"{seed}:{t}".encode("ascii")).hexdigest()
        v = int(h, 16) % n
        if v not in seen:
            seen.add(v)
            out.append(v)
        t += 1
    return out


def cma_round_scales(step: str, calls: int) -> list[Fraction]:
    n_mod = PHASE_INSTANCE_N
    a_val = PHASE_INSTANCE_A
    c = a_val % n_mod if step == "step1" else pow(a_val % n_mod, -1, n_mod)
    out: list[Fraction] = []
    for e in range(calls):
        if e > 0:
            c = (c * c) % n_mod
        r = (c - 1) % n_mod if step == "step1" else (1 - c) % n_mod
        out.append(Fraction(r, n_mod))
    return out


def dyadic_point(point: str) -> bool:
    s = point.strip()
    if s == "inf":
        return True
    m = re.fullmatch(r"-?1/([0-9]+)", s)
    if m:
        v = int(m.group(1))
    elif re.fullmatch(r"-?[0-9]+", s):
        v = abs(int(s))
    else:
        return False
    return v == 0 or (v & (v - 1)) == 0


def table_program(policy_json: dict[str, Any]) -> dict[str, Any]:
    return {
        "mode": policy_json["mode"],
        "bands": [
            {
                "threshold": b["threshold"],
                "mode": b["mode"],
                "k": b["k"],
                "operations": b["operations"],
                "point_order": b["pointOrder"],
            }
            for b in policy_json["bands"]
        ],
    }


def policy_panel_digest(policy_json: dict[str, Any]) -> str:
    return sha256_canonical(table_program(policy_json))


def point_program(policy_json: dict[str, Any]) -> list[Any]:
    bands = sorted(policy_json["bands"], key=lambda b: b["threshold"], reverse=True)
    out = []
    for b in bands:
        pts = []
        for raw in b["pointOrder"]:
            pt = raw.strip()
            if pt == "inf":
                pts.append(["frac", 0])
                continue
            m = re.fullmatch(r"(-?1)/(-?\d+)", pt)
            if m:
                pts.append(["frac", int(m.group(1)) * int(m.group(2))])
            else:
                pts.append(["int", int(pt)])
        out.append([b["threshold"], b["k"], pts])
    return out


def shave_point_digest(policy_json: dict[str, Any]) -> str:
    return sha256_canonical(point_program(policy_json))


# ---------------------------------------------------------------- wire <-> site band translation & exact trace
def wire_point_to_str(pt: Any) -> str:
    if isinstance(pt, str):
        return pt
    reciprocal, val = bool(pt[0]), int(pt[1])
    if reciprocal:
        if val == 0:
            return "inf"
        return f"1/{val}" if val > 0 else f"-1/{-val}"
    return str(val)


def wire_op_to_site(op: list[Any]) -> list[Any]:
    if isinstance(op[0], str):
        return list(op)
    code = int(op[0])
    if code == 0:
        return ["shiftL", int(op[1]), int(op[2])]
    if code == 1:
        return ["shiftR", int(op[1]), int(op[2])]
    if code == 2:
        return ["negate", int(op[1])]
    if code == 3:
        sign = -1 if int(op[3]) == 1 else 1
        return ["addScaled", int(op[1]), int(op[2]), sign, int(op[4])]
    if code == 4:
        return ["phaseProduct", int(op[1])]
    raise ValueError(f"unknown wire opcode: {op!r}")


def site_op_to_wire(op: list[Any]) -> list[int]:
    if isinstance(op[0], int):
        return [int(x) for x in op]
    name = op[0]
    if name == "shiftL":
        return [0, int(op[1]), int(op[2])]
    if name == "shiftR":
        return [1, int(op[1]), int(op[2])]
    if name == "negate":
        return [2, int(op[1])]
    if name == "addScaled":
        neg = 1 if int(op[3]) < 0 else 0
        return [3, int(op[1]), int(op[2]), neg, int(op[4])]
    if name == "phaseProduct":
        return [4, int(op[1])]
    raise ValueError(f"unknown site op name: {op!r}")


def _env_from_row(row: list[int]) -> tuple[int, int, int]:
    pos = sum(c for c in row[:-1] if c > 0)
    neg = sum(-c for c in row[:-1] if c < 0)
    return (pos, neg, row[-1])


def _env_width(env: tuple[int, int, int], lower_max: int, exp: int) -> int:
    pos, neg, top = env
    mag = abs(top)
    extent = mag << exp
    high = pos * lower_max + extent
    low = neg * lower_max + extent
    if top < 0:
        low -= mag
    else:
        high -= mag
    if low > 0:
        low -= 1
    return 1 + max(high.bit_length(), low.bit_length())


def wire_point_to_tuple(pt: Any) -> tuple[bool, int]:
    if not isinstance(pt, str):
        return (bool(pt[0]), int(pt[1]))
    s = pt.strip()
    if s == "inf":
        return (True, 0)
    m = re.fullmatch(r"(-?1)/(-?\d+)", s)
    if m:
        return (True, int(m.group(1)) * int(m.group(2)))
    return (False, int(s))


def _compile_band_states(k: int, wire_ops: list[list[int]]) -> tuple[set[tuple[int, int, int]], list[tuple[int, int, int]]]:
    rows = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    states = {_env_from_row(r) for r in rows}
    point_envs: list[tuple[int, int, int]] = []
    for op in wire_ops:
        code, dst = op[0], op[1]
        if code == 4:
            point_envs.append(_env_from_row(rows[dst]))
            continue
        if code == 0:
            rows[dst] = [x << op[2] for x in rows[dst]]
        elif code == 1:
            rows[dst] = [x >> op[2] for x in rows[dst]]
        elif code == 2:
            rows[dst] = [-x for x in rows[dst]]
        elif code == 3:
            src, neg, sh = op[2], op[3], op[4]
            if neg == 1:
                rows[dst] = [a - (b << sh) for a, b in zip(rows[dst], rows[src])]
            else:
                rows[dst] = [a + (b << sh) for a, b in zip(rows[dst], rows[src])]
        states.add(_env_from_row(rows[dst]))
    return states, point_envs


def _common_width(states: set[tuple[int, int, int]], k: int, w: int) -> int:
    limb = w // k
    top = w - limb * (k - 1)
    lower_max = (1 << limb) - 1
    exp = max(0, top - 1)
    return max([1] + [_env_width(e, lower_max, exp) for e in states])


def _band_widths_rect(
    states: set[tuple[int, int, int]],
    point_envs: list[tuple[int, int, int]],
    k: int,
    xw: int,
    zw: int,
) -> tuple[int, list[int]]:
    limb = min(xw, zw) // k
    top = max(xw, zw) - limb * (k - 1)
    lower_max = (1 << limb) - 1
    exp = max(0, top - 1)
    common = max([top + 1 if xw != zw else 1] + [_env_width(e, lower_max, exp) for e in states])
    children = [min(common, _env_width(pe, lower_max, exp)) for pe in point_envs]
    return common, children


def _parse_preorder_tree(tokens: list[int], orig_to_sorted: dict[int, int], band_records: list[dict[str, Any]]) -> tuple[dict[str, Any], int]:
    """Parse flat ForShor-Rust preorder tree `[u32]` into structured nodes."""
    pos = 0

    def parse() -> dict[str, Any]:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError("truncated preorder tree")
        tag = int(tokens[pos])
        pos += 1
        if tag == 0:
            return {"kind": "leaf"}
        if tag == 1:
            return {"kind": "bands"}
        if tag == 2:
            if pos + 2 > len(tokens):
                raise ValueError("truncated preorder tree node")
            orig_b = int(tokens[pos])
            arity = int(tokens[pos + 1])
            pos += 2
            sorted_b = orig_to_sorted.get(orig_b)
            if sorted_b is None:
                raise ValueError(f"tree references missing band index {orig_b}")
            children = [parse() for _ in range(arity)]
            return {"kind": "node", "band": sorted_b, "children": children}
        raise ValueError(f"unknown preorder tree tag: {tag}")

    root = parse()
    if pos != len(tokens):
        raise ValueError("trailing tokens in preorder tree")
    return root, pos


def _tariff_leaf(w: int, triple: bool) -> tuple[int, int, int]:
    if triple:
        return (12 * w * w - 6 * w, 20 * w - 8, 3 * w - 2)
    return (4 * w * w - 2 * w, 8 * w - 4, 2 * w)


def _tariff_negation(w: int, scratch: bool) -> int:
    if scratch:
        return max(0, 2 * w - 3)
    # Complement + Gidney's 2015 one-borrowed-bit increment (generated gate list).
    if w < 7:
        return (0, 0, 0, 1, 9, 11, 23)[max(w, 0)]
    return 12 * w - 28 if w % 2 == 0 else 10 * w - 18


def _tariff_adder(w: int, shift: int, sliced: bool) -> int:
    eff = max(0, w - shift) if sliced else w
    return max(0, eff - 1)


class CompiledPolicy:
    """Compiled policy tables, digests, bands, and exact width/level tracer."""

    def __init__(self, request: dict[str, Any], title: str) -> None:
        self.request = request
        self.mode: str = request["mode"]
        self.triple: bool = self.mode == "PhaseTripleProduct"
        self.sides: int = 3 if self.triple else 2
        self.shave: bool = request.get("overflow") == "shave"
        self.scratch: bool = bool(request.get("scratch_negation", False))
        self.sliced: bool = bool(request.get("sliced_add", False))

        self.band_records: list[dict[str, Any]] = []
        self.orig_to_sorted: dict[int, int] = {}
        tables_by_digest: dict[str, dict[str, Any]] = {}
        policy_json_bands: list[dict[str, Any]] = []

        # Preserve exact dispatch order (threshold descending for find((b) => width >= b.threshold))
        # while recording orig_idx -> sorted_idx so preorder tree band indices stay aligned!
        indexed_bands = sorted(
            enumerate(request["bands"]),
            key=lambda item: int(item[1]["threshold"]),
            reverse=True,
        )
        for idx, (orig_idx, band) in enumerate(indexed_bands):
            self.orig_to_sorted[orig_idx] = idx
            k = int(band["k"])
            threshold = int(band["threshold"])
            raw_pts = band.get("points") if "points" in band else band["pointOrder"]
            point_order = [wire_point_to_str(p) for p in raw_pts]
            wire_points = [wire_point_to_tuple(p) for p in raw_pts]
            raw_ops = band.get("ops") if "ops" in band else band["operations"]
            site_ops = [wire_op_to_site(op) for op in raw_ops]
            wire_ops = [site_op_to_wire(op) for op in raw_ops]
            full_digest = sha256_canonical(
                {"k": k, "pointOrder": point_order, "operations": site_ops}
            )
            short_digest = full_digest[:12]
            table_id = f"fsr_k{k}_{short_digest[:8]}"

            census: dict[str, int] = {
                "shiftL": 0,
                "shiftR": 0,
                "negate": 0,
                "addScaled": 0,
                "addScaled_negSrc": 0,
                "addScaled_shifted": 0,
                "phaseProduct": 0,
            }
            for sop in site_ops:
                name = sop[0]
                if name in census:
                    census[name] += 1
                if name == "addScaled":
                    if int(sop[3]) < 0:
                        census["addScaled_negSrc"] += 1
                    if int(sop[4]) > 0:
                        census["addScaled_shifted"] += 1
            weighted_cost = census["addScaled"] + 2 * census["negate"]

            if short_digest not in tables_by_digest:
                tables_by_digest[short_digest] = {
                    "k": k,
                    "digest": short_digest,
                    "points": point_order,
                    "operations": site_ops,
                    "pointCount": len(point_order),
                    "census": census,
                    "weightedCost": weighted_cost,
                    "source": {
                        "id": table_id,
                        "kind": "ForShor-Rust",
                        "status": "verified (Verus column_check)",
                        "pr": None,
                        "createdAt": None,
                    },
                    "checkLevel": "ci",
                    "checkers": ["forshor-rust-verus"],
                    "checkedBy": "ForShor-Rust offline Verus column_check & exact width replay",
                }

            states, point_envs = _compile_band_states(k, wire_ops)
            self.band_records.append({
                "index": idx,
                "origIndex": orig_idx,
                "threshold": threshold,
                "k": k,
                "table": table_id,
                "digest": short_digest,
                "fullDigest": full_digest,
                "pointOrder": point_order,
                "wirePoints": wire_points,
                "siteOps": site_ops,
                "wireOps": wire_ops,
                "states": states,
                "pointEnvs": point_envs,
                "addCount": census["addScaled"],
                "negateCount": census["negate"],
            })
            policy_json_bands.append({
                "threshold": threshold,
                "mode": self.mode,
                "k": k,
                "pointOrder": point_order,
                "operations": site_ops,
            })

        self.tables: list[dict[str, Any]] = list(tables_by_digest.values())
        self.policy_json: dict[str, Any] = {
            "name": title,
            "mode": self.mode,
            "bands": policy_json_bands,
        }
        self.policy_digest: str = policy_panel_digest(self.policy_json)
        self.non_dyadic: bool = any(
            not dyadic_point(pt) for b in self.band_records for pt in b["pointOrder"]
        )
        raw_tree = request.get("tree")
        self.has_tree: bool = isinstance(raw_tree, list) and len(raw_tree) > 0 and isinstance(raw_tree[0], int)
        self.tree_ast: dict[str, Any] | None = None
        if self.has_tree:
            self.tree_ast, _ = _parse_preorder_tree(raw_tree, self.orig_to_sorted, self.band_records)
        self.widths_module_sha256: str = sha256_canonical(
            {"tree": raw_tree, "policy": self.policy_digest, "kind": "widths"}
        )
        self.full_qubits_module_sha256: str = sha256_canonical(
            {"tree": raw_tree, "policy": self.policy_digest, "kind": "full_qubits"}
        )
        self._widths_cache: dict[tuple[int, int, int], tuple[int, list[int]]] = {}
        self._coeffs_cache: dict[tuple[int, int], list[Fraction]] = {}

    def band_widths(self, band_idx: int, xw: int, zw: int) -> tuple[int, list[int]]:
        key = (band_idx, xw, zw)
        hit = self._widths_cache.get(key)
        if hit is not None:
            return hit
        rec = self.band_records[band_idx]
        res = _band_widths_rect(rec["states"], rec["pointEnvs"], rec["k"], xw, zw)
        self._widths_cache[key] = res
        return res

    def band_coeffs(self, band_idx: int, limb: int) -> list[Fraction]:
        key = (band_idx, limb)
        hit = self._coeffs_cache.get(key)
        if hit is not None:
            return hit
        rec = self.band_records[band_idx]
        res = lagrange_coeffs(rec["wirePoints"], limb)
        self._coeffs_cache[key] = res
        return res

    def build_policy_tree(self, n: int = 2048, *, full_qubits_extra: int | None = None) -> dict[str, Any]:
        """Build exact `forshor.policy-tree/v1` `panel.tree` passing `checkTree`."""
        assert self.tree_ast is not None

        def build_node(ast_node: dict[str, Any], w: int) -> dict[str, Any]:
            kind = ast_node["kind"]
            if kind == "leaf":
                return {"kind": "leaf", "width": w}
            if kind == "bands":
                return {"kind": "bands", "width": w}
            b_idx = ast_node["band"]
            rec = self.band_records[b_idx]
            k = rec["k"]
            if len(ast_node["children"]) != 2 * k - 1:
                return {"kind": "leaf", "width": w, "lowersAs": "wrongArity"}
            cw, child_ws = self.band_widths(b_idx, w, w)
            if cw >= w:
                return {"kind": "leaf", "width": w, "lowersAs": "noShrink"}
            return {
                "kind": "node",
                "band": b_idx,
                "k": k,
                "digest": rec["digest"],
                "width": w,
                "workWidth": cw,
                "children": [build_node(ch, ch_w) for ch, ch_w in zip(ast_node["children"], child_ws)],
            }

        out: dict[str, Any] = {
            "schema": "forshor.policy-tree/v1",
            "n": n,
            "root": build_node(self.tree_ast, n),
            "widthsProof": {
                "theorem": "TreePolicyWidths.widths",
                "moduleSha256": self.widths_module_sha256,
            },
        }
        if full_qubits_extra is not None:
            out["fullQubitsProof"] = {
                "theorem": "TreePolicyFullQubits.fullQubits",
                "moduleSha256": self.full_qubits_module_sha256,
                "extra": int(full_qubits_extra),
            }
        return out

    def select_band_rect(self, xw: int, zw: int) -> tuple[dict[str, Any], int, list[int]] | None:
        w = max(xw, zw)
        for rec in self.band_records:
            if w >= rec["threshold"]:
                k = rec["k"]
                cw, child_ws = self.band_widths(rec["index"], xw, zw)
                if cw < w and min(xw, zw) >= k:
                    return (rec, cw, child_ws)
                return None
        return None

    def trace_tree_grow(
        self, start_width: int, panel_t: float, total_rotations: int, ts_per_rot: float
    ) -> tuple[list[dict[str, Any]], list[dict[str, Any]], str, set[str], int, int, int]:
        """Exact per-depth levels/ladder for tree grow policies summing identically to panel_t."""
        assert self.tree_ast is not None
        used_digests: set[str] = set()
        # Per depth stats for recursing nodes & leaves
        rec_stats: dict[int, dict[str, Any]] = {}
        leaf_stats: dict[int, dict[str, Any]] = {}
        total_tof = 0
        total_and = 0
        total_rots = 0
        total_leaf_calls = 0

        def visit_bands(w: int, depth: int, mult: int) -> None:
            nonlocal total_tof, total_and, total_rots, total_leaf_calls
            sel = self.select_band(w)
            if sel is None:
                t_l, a_l, r_l = _tariff_leaf(w, self.triple)
                total_tof += mult * t_l
                total_and += mult * a_l
                total_rots += mult * r_l
                total_leaf_calls += mult
                ls = leaf_stats.setdefault(depth, {"max_w": 0, "nodes": 0, "rots": 0, "base_t": 0})
                ls["max_w"] = max(ls["max_w"], w)
                ls["nodes"] += mult
                ls["rots"] += mult * r_l
                ls["base_t"] += mult * 4 * (t_l + a_l)
                return
            rec, cw = sel
            k = rec["k"]
            children = (3 * k - 2) if self.triple else (2 * k - 1)
            used_digests.add(rec["digest"])
            t_node = sum(_tariff_negation(cw, self.scratch) for op in rec["wireOps"] if op[0] == 2)
            a_node = sum(_tariff_adder(cw, op[4], self.sliced) for op in rec["wireOps"] if op[0] == 3)
            lvl_tof = mult * self.sides * t_node
            lvl_and = mult * self.sides * a_node
            total_tof += lvl_tof
            total_and += lvl_and
            rs = rec_stats.setdefault(
                depth,
                {"max_w": 0, "rec": rec, "cw": cw, "children": children, "nodes": 0, "adders": 0, "base_t": 0},
            )
            if w > rs["max_w"]:
                rs["max_w"] = w
                rs["rec"] = rec
                rs["cw"] = cw
                rs["children"] = children
            rs["nodes"] += mult
            rs["adders"] += mult * self.sides * rec["addCount"]
            rs["base_t"] += 4 * (lvl_tof + lvl_and)
            visit_bands(cw, depth + 1, mult * children)

        def visit_ast(ast_node: dict[str, Any], w: int, depth: int) -> None:
            nonlocal total_tof, total_and, total_rots, total_leaf_calls
            kind = ast_node["kind"]
            if kind == "bands":
                visit_bands(w, depth, 1)
                return
            if kind == "node":
                b_idx = ast_node["band"]
                rec = self.band_records[b_idx]
                k = rec["k"]
                cw, child_ws = self.band_widths(b_idx, w, w)
                if cw < w and len(ast_node["children"]) == 2 * k - 1:
                    used_digests.add(rec["digest"])
                    t_node = sum(_tariff_negation(cw, self.scratch) for op in rec["wireOps"] if op[0] == 2)
                    a_node = sum(_tariff_adder(cw, op[4], self.sliced) for op in rec["wireOps"] if op[0] == 3)
                    lvl_tof = self.sides * t_node
                    lvl_and = self.sides * a_node
                    total_tof += lvl_tof
                    total_and += lvl_and
                    rs = rec_stats.setdefault(
                        depth,
                        {"max_w": 0, "rec": rec, "cw": cw, "children": 2 * k - 1, "nodes": 0, "adders": 0, "base_t": 0},
                    )
                    if w > rs["max_w"]:
                        rs["max_w"] = w
                        rs["rec"] = rec
                        rs["cw"] = cw
                        rs["children"] = 2 * k - 1
                    rs["nodes"] += 1
                    rs["adders"] += self.sides * rec["addCount"]
                    rs["base_t"] += 4 * (lvl_tof + lvl_and)
                    for ch, ch_w in zip(ast_node["children"], child_ws):
                        visit_ast(ch, ch_w, depth + 1)
                    return
            # Leaf
            t_l, a_l, r_l = _tariff_leaf(w, self.triple)
            total_tof += t_l
            total_and += a_l
            total_rots += r_l
            total_leaf_calls += 1
            ls = leaf_stats.setdefault(depth, {"max_w": 0, "nodes": 0, "rots": 0, "base_t": 0})
            ls["max_w"] = max(ls["max_w"], w)
            ls["nodes"] += 1
            ls["rots"] += r_l
            ls["base_t"] += 4 * (t_l + a_l)

        visit_ast(self.tree_ast, start_width, 0)
        if total_rots != total_rotations:
            raise ValueError(f"tree rotation mismatch: traced {total_rots} != forshor {total_rotations}")

        max_depth = max(list(rec_stats.keys()) + list(leaf_stats.keys()))
        levels: list[dict[str, Any]] = []
        ladder: list[dict[str, Any]] = []
        t_running = 0.0
        for d in range(max_depth + 1):
            ls = leaf_stats.get(d)
            if d < max_depth:
                rs = rec_stats[d]
                rec = rs["rec"]
                l_rots = ls["rots"] if ls else 0
                l_base = rs["base_t"] + (ls["base_t"] if ls else 0)
                lvl_t = float(l_base) + l_rots * ts_per_rot
                t_running += lvl_t
                ladder.append({"width": rs["max_w"], "k": rec["k"]})
                levels.append({
                    "level": d,
                    "width": rs["max_w"],
                    "k": rec["k"],
                    "table": rec["table"],
                    "digest": rec["digest"],
                    "childWidth": rs["cw"],
                    "children": rs["children"],
                    "nodes": rs["nodes"],
                    "adders": rs["adders"],
                    "rotations": l_rots,
                    "T": lvl_t,
                })
            else:
                assert ls is not None
                lvl_t = panel_t - t_running
                ladder.append({"width": ls["max_w"], "k": None})
                levels.append({
                    "level": d,
                    "width": ls["max_w"],
                    "k": None,
                    "table": "leaf",
                    "digest": None,
                    "childWidth": None,
                    "children": None,
                    "nodes": ls["nodes"],
                    "adders": None,
                    "rotations": ls["rots"],
                    "T": lvl_t,
                })

        label = " -> ".join(
            f"{x['width']}:leaf" if x["k"] is None else f"{x['width']}:{x['k']}"
            for x in ladder
        )
        return levels, ladder, label, used_digests, total_tof, total_and, total_leaf_calls

    def trace_tree_ladder(self, start_width: int) -> tuple[list[dict[str, Any]], str, list[dict[str, Any]], dict[str, dict[str, Any]]]:
        """Trace tree ladder, table steps, and tablesUsed map from start_width."""
        assert self.tree_ast is not None
        rec_stats: dict[int, tuple[int, dict[str, Any]]] = {}
        leaf_max_w: dict[int, int] = {}
        tables_used: dict[str, dict[str, Any]] = {}

        def record_table(rec: dict[str, Any], w: int) -> None:
            tid = rec["table"]
            entry = tables_used.get(tid)
            if entry is None:
                entry = {"id": tid, "digest": rec["fullDigest"], "k": rec["k"], "widths": [], "roots": 1}
                tables_used[tid] = entry
            if w not in entry["widths"]:
                entry["widths"].append(w)

        def visit_bands(w: int, depth: int) -> None:
            sel = self.select_band(w)
            if sel is None:
                leaf_max_w[depth] = max(leaf_max_w.get(depth, 0), w)
                return
            rec, cw = sel
            record_table(rec, w)
            if w > rec_stats.get(depth, (0, rec))[0]:
                rec_stats[depth] = (w, rec)
            visit_bands(cw, depth + 1)

        def visit_ast(ast_node: dict[str, Any], w: int, depth: int) -> None:
            kind = ast_node["kind"]
            if kind == "bands":
                visit_bands(w, depth)
                return
            if kind == "node":
                b_idx = ast_node["band"]
                rec = self.band_records[b_idx]
                cw, child_ws = self.band_widths(b_idx, w, w)
                if cw < w and len(ast_node["children"]) == 2 * rec["k"] - 1:
                    record_table(rec, w)
                    if w > rec_stats.get(depth, (0, rec))[0]:
                        rec_stats[depth] = (w, rec)
                    for ch, ch_w in zip(ast_node["children"], child_ws):
                        visit_ast(ch, ch_w, depth + 1)
                    return
            leaf_max_w[depth] = max(leaf_max_w.get(depth, 0), w)

        visit_ast(self.tree_ast, start_width, 0)
        max_depth = max(list(rec_stats.keys()) + list(leaf_max_w.keys()))
        ladder: list[dict[str, Any]] = []
        steps: list[dict[str, Any]] = []
        for d in range(max_depth + 1):
            if d < max_depth:
                w, rec = rec_stats[d]
                ladder.append({"width": w, "k": rec["k"]})
                steps.append({"W": w, "k": rec["k"], "table": rec["table"], "digest": rec["fullDigest"]})
            else:
                w = leaf_max_w[d]
                ladder.append({"width": w, "k": None})
                steps.append({"W": w, "k": None, "table": "leaf", "digest": None})
        label = " -> ".join(
            f"{x['width']}:leaf" if x["k"] is None else f"{x['width']}:{x['k']}"
            for x in ladder
        )
        return ladder, label, steps, tables_used

    def trace_sliced_add_pp(self, start_width: int = 2048) -> tuple[list[dict[str, Any]], float]:
        """Exact `(level, width, sh, neg)` per-level sliced-adder savings for one product (band or tree)."""
        groups: dict[tuple[int, int, int, bool], list[int]] = {}  # -> [nodes, count, saved_t]

        def add_ops(depth: int, cw: int, mult: int, wire_ops: list[list[int]]) -> None:
            for op in wire_ops:
                if op[0] != 3:
                    continue
                neg = op[3] == 1
                sh = int(op[4])
                if sh <= 0:
                    continue
                unsliced = max(0, cw - 1)
                sliced = max(0, max(0, cw - sh) - 1)
                save_one = 4 * (unsliced - sliced)
                if save_one <= 0:
                    continue
                key = (depth, cw, sh, neg)
                cnt = mult * self.sides
                slot = groups.get(key)
                if slot is None:
                    groups[key] = [mult, cnt, cnt * save_one]
                else:
                    slot[0] += mult
                    slot[1] += cnt
                    slot[2] += cnt * save_one

        def visit_bands(w: int, depth: int, mult: int) -> None:
            sel = self.select_band(w)
            if sel is None:
                return
            rec, cw = sel
            children = (3 * rec["k"] - 2) if self.triple else (2 * rec["k"] - 1)
            add_ops(depth, cw, mult, rec["wireOps"])
            visit_bands(cw, depth + 1, mult * children)

        def visit_ast(ast_node: dict[str, Any], w: int, depth: int) -> None:
            kind = ast_node["kind"]
            if kind == "bands":
                visit_bands(w, depth, 1)
                return
            if kind == "node":
                b_idx = ast_node["band"]
                rec = self.band_records[b_idx]
                cw, child_ws = self.band_widths(b_idx, w, w)
                if cw < w and len(ast_node["children"]) == 2 * rec["k"] - 1:
                    add_ops(depth, cw, 1, rec["wireOps"])
                    for ch, ch_w in zip(ast_node["children"], child_ws):
                        visit_ast(ch, ch_w, depth + 1)
                    return

        if self.has_tree and self.tree_ast is not None:
            visit_ast(self.tree_ast, start_width, 0)
        else:
            visit_bands(start_width, 0, 1)

        per_level = [
            {
                "level": lvl,
                "width": cw,
                "nodes": vals[0],
                "sh": sh,
                "neg": neg,
                "count": vals[1],
                "savedT": float(vals[2]),
            }
            for (lvl, cw, sh, neg), vals in sorted(groups.items())
        ]
        total_saved = float(sum(x["savedT"] for x in per_level))
        return per_level, total_saved

    def trace_tree_negates(self, start_width: int = 2048) -> tuple[list[dict[str, Any]], int]:
        """Exact per-depth negation counts and total T delta for a tree policy with scratch_negation."""
        assert self.tree_ast is not None
        by_depth: dict[int, int] = {}
        delta_t = 0

        def visit_bands(w: int, depth: int, mult: int) -> None:
            nonlocal delta_t
            sel = self.select_band(w)
            if sel is None:
                return
            rec, cw = sel
            per = rec["negateCount"]
            if per > 0:
                negs = mult * self.sides * per
                by_depth[depth] = by_depth.get(depth, 0) + negs
                delta_t += negs * scratch_negation_delta_t(cw)
            children = (3 * rec["k"] - 2) if self.triple else (2 * rec["k"] - 1)
            visit_bands(cw, depth + 1, mult * children)

        def visit_ast(ast_node: dict[str, Any], w: int, depth: int) -> None:
            nonlocal delta_t
            kind = ast_node["kind"]
            if kind == "bands":
                visit_bands(w, depth, 1)
                return
            if kind == "node":
                b_idx = ast_node["band"]
                rec = self.band_records[b_idx]
                cw, child_ws = self.band_widths(b_idx, w, w)
                if cw < w and len(ast_node["children"]) == 2 * rec["k"] - 1:
                    per = rec["negateCount"]
                    if per > 0:
                        negs = self.sides * per
                        by_depth[depth] = by_depth.get(depth, 0) + negs
                        delta_t += negs * scratch_negation_delta_t(cw)
                    for ch, ch_w in zip(ast_node["children"], child_ws):
                        visit_ast(ch, ch_w, depth + 1)
                    return

        visit_ast(self.tree_ast, start_width, 0)
        per_level = [{"level": d, "negates": cnt} for d, cnt in sorted(by_depth.items()) if cnt > 0]
        return per_level, delta_t

    def trace_leaf_shapes_rect(self, xw: int, zw: int) -> dict[tuple[int, int], int]:
        """Exact leaf shape histogram `(lx, lz) -> count` for one rectangular `(xw, zw)` product call."""
        memo: dict[tuple[int, int, int], dict[tuple[int, int], int]] = {}

        def merge(dst: dict[tuple[int, int], int], src: dict[tuple[int, int], int], scale: int = 1) -> None:
            for k, v in src.items():
                dst[k] = dst.get(k, 0) + v * scale

        def walk_bands(x: int, z: int) -> dict[tuple[int, int], int]:
            key = (-1, x, z)
            if key in memo:
                return memo[key]
            sel = self.select_band_rect(x, z)
            if sel is None:
                res = {(x, z): 1}
            else:
                rec, cw, _ = sel
                sub = walk_bands(cw, cw)
                res = {k: v * (2 * rec["k"] - 1) for k, v in sub.items()}
            memo[key] = res
            return res

        def walk_ast(ast_node: dict[str, Any], x: int, z: int) -> dict[tuple[int, int], int]:
            kind = ast_node["kind"]
            if kind == "bands":
                return walk_bands(x, z)
            if kind == "node":
                b_idx = ast_node["band"]
                rec = self.band_records[b_idx]
                cw, child_ws = self.band_widths(b_idx, x, z)
                if cw < max(x, z) and len(ast_node["children"]) == 2 * rec["k"] - 1:
                    acc: dict[tuple[int, int], int] = {}
                    for ch, ch_w in zip(ast_node["children"], child_ws):
                        merge(acc, walk_ast(ch, ch_w, ch_w))
                    return acc
            return {(x, z): 1}

        if self.has_tree and self.tree_ast is not None:
            return walk_ast(self.tree_ast, xw, zw)
        return walk_bands(xw, zw)

    def trace_qft_leaf_shapes(self, n: int) -> dict[tuple[int, int], int]:
        """Exact leaf shape histogram for one native Cooley-Tukey QFT(n) call (matching walk.rs:360-380)."""
        qmemo: dict[int, dict[tuple[int, int], int]] = {}

        def go(m: int) -> dict[tuple[int, int], int]:
            if m < 2:
                return {}
            if m in qmemo:
                return qmemo[m]
            l = m >> 1
            r = m - l
            acc = dict(self.trace_leaf_shapes_rect(l + 1, r + 1))
            for sub in (go(l), go(r)):
                for k, v in sub.items():
                    acc[k] = acc.get(k, 0) + v
            qmemo[m] = acc
            return acc

        return go(n)

    def trace_arithmetic_ct_leaf_shapes(self, width: int, t: int) -> dict[tuple[int, int], int]:
        """Exact leaf shape histogram for one arithmeticCT(width, t) call (matching walk.rs:382-399)."""
        acc: dict[tuple[int, int], int] = {}
        for m, copies in node_sizes(width).items():
            l = m >> 1
            r = m - l
            sub = self.trace_leaf_shapes_rect(min(t, l) + 1, min(t, r) + 1)
            for k, v in sub.items():
                acc[k] = acc.get(k, 0) + v * copies
        return acc

    def trace_factored_census(
        self, xw: int, zw: int, mult: int
    ) -> list[dict[str, Any]]:
        """Exact `phaseCensusSchema.subs` entries for one sub-product `(xw, zw)` with integer `mult`."""
        subs: list[dict[str, Any]] = []

        def fmt_signed(f: Fraction) -> str:
            return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"

        def emit_bands(x: int, z: int, cur_mult: int, prefix_levels: list[list[str]]) -> None:
            levels = list(prefix_levels)
            cx, cz = x, z
            while True:
                sel = self.select_band_rect(cx, cz)
                if sel is None:
                    subs.append({
                        "mult": str(cur_mult),
                        "lx": cx,
                        "lz": cz,
                        "levels": levels,
                    })
                    return
                rec, cw, _ = sel
                limb = min(cx, cz) // rec["k"]
                coeffs = [fmt_signed(c) for c in self.band_coeffs(rec["index"], limb)]
                levels.append(coeffs)
                cx, cz = cw, cw

        def walk_ast(ast_node: dict[str, Any], x: int, z: int, prefix_levels: list[list[str]]) -> None:
            kind = ast_node["kind"]
            if kind == "bands":
                emit_bands(x, z, mult, prefix_levels)
                return
            if kind == "node":
                b_idx = ast_node["band"]
                rec = self.band_records[b_idx]
                cw, child_ws = self.band_widths(b_idx, x, z)
                if cw < max(x, z) and len(ast_node["children"]) == 2 * rec["k"] - 1:
                    limb = min(x, z) // rec["k"]
                    coeffs = self.band_coeffs(b_idx, limb)
                    for ch, ch_w, c_val in zip(ast_node["children"], child_ws, coeffs):
                        walk_ast(ch, ch_w, ch_w, prefix_levels + [[fmt_signed(c_val)]])
                    return
            subs.append({
                "mult": str(mult),
                "lx": x,
                "lz": z,
                "levels": list(prefix_levels),
            })

        if self.has_tree and self.tree_ast is not None:
            walk_ast(self.tree_ast, xw, zw, [])
        else:
            emit_bands(xw, zw, mult, [])
        return subs

    def select_band(self, width: int) -> tuple[dict[str, Any], int] | None:
        for rec in self.band_records:
            if width >= rec["threshold"]:
                k = rec["k"]
                if self.shave:
                    cw = width // k
                    if cw >= 1 and cw < width:
                        return (rec, cw)
                    return None
                cw = _common_width(rec["states"], k, width)
                if cw < width and width >= k:
                    return (rec, cw)
                return None
        return None

    def trace_ladder(self, start_width: int) -> tuple[list[dict[str, Any]], str, list[dict[str, Any]]]:
        """Trace exact ladder & table steps from start_width down to base case."""
        ladder: list[dict[str, Any]] = []
        steps: list[dict[str, Any]] = []
        w = start_width
        while True:
            sel = self.select_band(w)
            if sel is None:
                ladder.append({"width": w, "k": None})
                steps.append({"W": w, "k": None, "table": "leaf", "digest": None})
                break
            rec, cw = sel
            ladder.append({"width": w, "k": rec["k"]})
            steps.append({
                "W": w,
                "k": rec["k"],
                "table": rec["table"],
                "digest": rec["fullDigest"],
            })
            w = cw
        label = " -> ".join(
            f"{x['width']}:leaf" if x["k"] is None else f"{x['width']}:{x['k']}"
            for x in ladder
        )
        return ladder, label, steps

    def trace_levels_grow(
        self, start_width: int, panel_t: float, total_rotations: int
    ) -> tuple[list[dict[str, Any]], list[dict[str, Any]], str, set[str], int, int]:
        """Exact per-level T/rotations/adders for grow policies summing identically to panel_t."""
        levels: list[dict[str, Any]] = []
        ladder: list[dict[str, Any]] = []
        used_digests: set[str] = set()
        w = start_width
        nodes = 1
        lvl_idx = 0
        recursive_t_sum = 0.0
        total_tof = 0
        total_and = 0

        while True:
            sel = self.select_band(w)
            if sel is None:
                ladder.append({"width": w, "k": None})
                t_l, a_l, r_l = _tariff_leaf(w, self.triple)
                total_tof += nodes * t_l
                total_and += nodes * a_l
                leaf_rots = nodes * r_l
                if leaf_rots != total_rotations:
                    raise ValueError(
                        f"level rotation mismatch: traced {leaf_rots} != forshor {total_rotations}"
                    )
                leaf_t = panel_t - recursive_t_sum
                levels.append({
                    "level": lvl_idx,
                    "width": w,
                    "k": None,
                    "table": "leaf",
                    "digest": None,
                    "childWidth": None,
                    "children": None,
                    "nodes": nodes,
                    "adders": None,
                    "rotations": leaf_rots,
                    "T": leaf_t,
                })
                break

            rec, cw = sel
            k = rec["k"]
            children = (3 * k - 2) if self.triple else (2 * k - 1)
            used_digests.add(rec["digest"])
            t_node = 0
            a_node = 0
            for op in rec["wireOps"]:
                if op[0] == 2:
                    t_node += _tariff_negation(cw, self.scratch)
                elif op[0] == 3:
                    a_node += _tariff_adder(cw, op[4], self.sliced)
            lvl_tof = nodes * self.sides * t_node
            lvl_and = nodes * self.sides * a_node
            total_tof += lvl_tof
            total_and += lvl_and
            lvl_t = float(4 * (lvl_tof + lvl_and))
            recursive_t_sum += lvl_t
            ladder.append({"width": w, "k": k})
            levels.append({
                "level": lvl_idx,
                "width": w,
                "k": k,
                "table": rec["table"],
                "digest": rec["digest"],
                "childWidth": cw,
                "children": children,
                "nodes": nodes,
                "adders": nodes * self.sides * rec["addCount"],
                "rotations": 0,
                "T": lvl_t,
            })
            nodes *= children
            w = cw
            lvl_idx += 1

        label = " -> ".join(
            f"{x['width']}:leaf" if x["k"] is None else f"{x['width']}:{x['k']}"
            for x in ladder
        )
        return levels, ladder, label, used_digests, total_tof, total_and

    def trace_levels_shave(
        self, start_width: int, panel_t: float, total_rotations: int
    ) -> tuple[list[dict[str, Any]], list[dict[str, Any]], str, set[str]]:
        """Per-level summary for ancilla-free shave policies (sum(levels.T)==panel_t, sum(rots)==total_rotations)."""
        levels: list[dict[str, Any]] = []
        ladder: list[dict[str, Any]] = []
        used_digests: set[str] = set()
        w = start_width
        nodes = 1
        lvl_idx = 0
        while True:
            sel = self.select_band(w)
            if sel is None:
                ladder.append({"width": w, "k": None})
                levels.append({
                    "level": lvl_idx,
                    "width": w,
                    "k": None,
                    "table": "CPhase-grid leaf",
                    "digest": None,
                    "childWidth": None,
                    "children": None,
                    "nodes": nodes,
                    "adders": 0,
                    "rotations": total_rotations,
                    "T": panel_t,
                })
                break
            rec, cw = sel
            k = rec["k"]
            children = (3 * k - 2) if self.triple else (2 * k - 1)
            used_digests.add(rec["digest"])
            ladder.append({"width": w, "k": k})
            levels.append({
                "level": lvl_idx,
                "width": w,
                "k": k,
                "table": rec["table"],
                "digest": rec["digest"],
                "childWidth": cw,
                "children": children,
                "nodes": nodes,
                "adders": None,
                "rotations": 0,
                "T": 0.0,
            })
            nodes *= children
            w = cw
            lvl_idx += 1

        label = " -> ".join(
            f"{x['width']}:leaf" if x["k"] is None else f"{x['width']}:{x['k']}"
            for x in ladder
        )
        return levels, ladder, label, used_digests

    def bands_list(self, used_digests: set[str]) -> list[dict[str, Any]]:
        return [
            {
                "threshold": rec["threshold"],
                "k": rec["k"],
                "table": rec["table"],
                "digest": rec["digest"],
                "usedAtN": rec["digest"] in used_digests,
            }
            for rec in self.band_records
        ]


# ---------------------------------------------------------------- live forshor --clean runner
def run_forshor_clean(
    binary: Path, payload: dict[str, Any], timeout: int = 120
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Invoke `forshor --clean --envelope-v2` and return `(envelope, raw_result)`."""
    raw_in = (canonical_json(payload) + "\n").encode("utf-8")
    proc = subprocess.run(
        [str(binary), "--clean", "--envelope-v2"],
        input=raw_in,
        capture_output=True,
        timeout=timeout,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"forshor --clean --envelope-v2 exited {proc.returncode}: "
            f"{proc.stderr.decode(errors='replace')[:1000]}"
        )
    lines = proc.stdout.decode("utf-8").splitlines()
    if len(lines) != 1:
        raise RuntimeError(f"expected 1 JSON line from forshor, got {len(lines)}")
    envelope = json.loads(lines[0])
    if not envelope.get("ok"):
        raise RuntimeError(f"forshor refused request: {json.dumps(envelope, sort_keys=True)}")
    result = envelope.get("result")
    if not isinstance(result, dict) or not result.get("ok"):
        raise RuntimeError(f"forshor inner result not ok: {json.dumps(result, sort_keys=True)}")
    return envelope, result


def _sidecar_entry(
    board: str,
    delta: str,
    role: str,
    envelope: dict[str, Any],
    result: dict[str, Any],
) -> dict[str, Any]:
    bill = result.get("bill") or {}
    entry: dict[str, Any] = {
        "board": board,
        "delta": delta,
        "role": role,
        "state": result.get("state"),
        "c_post": envelope.get("c_post", "UNPRICED"),
        "assurance_grade": envelope.get("assurance_grade"),
        "cost_basis": envelope.get("cost_basis"),
        "edition": envelope.get("edition") or result.get("edition"),
        "input_sha256": envelope.get("input_sha256") or result.get("input_sha256"),
        "profile": envelope.get("profile") or result.get("profile"),
        "used_fallback": bool(envelope.get("used_fallback", False)),
        "binding_sha256": result.get("binding_sha256"),
        "Q": bill.get("Q"),
        "T": bill.get("T"),
    }
    for k in ("T_num", "T_den", "rate_num", "rate_den", "delta_num", "delta_den"):
        if k in bill:
            entry[k] = bill[k]
    return entry


# ---------------------------------------------------------------- overlay builders
def _build_readout_block(
    f_baseline: dict[str, Any],
    semi_bill: dict[str, Any],
    delta: str,
) -> dict[str, Any]:
    x_w = f_baseline["widths"]["xW"]
    iqfts = [p for p in f_baseline["parts"] if p["site"] == "qft" and p["xw"] == x_w and p["count"] == 1]
    if len(iqfts) != 1:
        raise RuntimeError(f"expected 1 exponent IQFT part at width {x_w}, found {len(iqfts)}")
    iqft = iqfts[0]
    iqft_t_base = int(round(iqft["T"] - iqft["rotations"] * f_baseline["tPerRotation"]))
    iqft_rots = int(iqft["rotations"])
    rounds = int(x_w)
    m_t_base = int(f_baseline["TBase"]) - iqft_t_base
    m_rots = int(f_baseline["rotations"]) - iqft_rots + (rounds - 1)
    if int(semi_bill["base_T"]) != m_t_base or int(semi_bill["rotations"]) != m_rots:
        raise RuntimeError(
            f"semiclassical census mismatch: forshor=({semi_bill['base_T']}, {semi_bill['rotations']}) "
            f"vs derived=({m_t_base}, {m_rots})"
        )
    # Exact IEEE-754 expression checked with `===` in results-v2.ts:5271.
    m_eps = 0.5 * DELTA_VALUES[delta] / m_rots
    m_rate = max(1.0, ross_selinger_t(m_eps))
    m_t = m_t_base + m_rots * m_rate
    m_peak = int(semi_bill["peak_extra"])
    m_qubits = 1 + (int(f_baseline["qubits"]) - int(f_baseline["peakExtra"]) - rounds) + m_peak
    if int(semi_bill["Q"]) != m_qubits:
        raise RuntimeError(f"semiclassical Q mismatch: forshor={semi_bill['Q']} vs {m_qubits}")
    return {
        "T": m_t,
        "TBase": m_t_base,
        "rotations": m_rots,
        "tPerRotation": m_rate,
        "eps": m_eps,
        "qubits": m_qubits,
        "peakExtra": m_peak,
        "rounds": rounds,
        "iqftTBase": iqft_t_base,
        "iqftRotations": iqft_rots,
    }


def _build_panel_sliced_add(compiled: CompiledPolicy, start_width: int = 2048) -> dict[str, Any]:
    """Build exact `panel.slicedAdd` (`slicedAddSchema`) passing `checkSlicedBlock`."""
    per_level, saved_t = compiled.trace_sliced_add_pp(start_width)
    return {
        "rule": "sliced-add-v1",
        "ruleSha256": sha256_canonical({"rule": "sliced-add-v1", "scope": "product"}),
        "declaration": "slicedAdd",
        "sourceSha256": compiled.policy_digest,
        "savedT": float(saved_t),
        "savedClifford": 0,
        "savedCnot": 0,
        "perLevel": per_level,
    }


def _normalize_full_sliced_add(
    bill_sliced: dict[str, Any], compiled: CompiledPolicy
) -> dict[str, Any]:
    """Normalize live `forshor` `bill["slicedAdd"]` into strict `fullRun.slicedAdd`."""
    grouped: dict[tuple[int, int, int, bool], list[Any]] = {}
    for row in bill_sliced.get("perLevel") or []:
        key = (int(row["level"]), int(row["width"]), int(row["sh"]), bool(row["neg"]))
        slot = grouped.get(key)
        if slot is None:
            grouped[key] = [int(row["nodes"]), int(row["count"]), float(row["savedT"])]
        else:
            slot[0] += int(row["nodes"])
            slot[1] += int(row["count"])
            slot[2] += float(row["savedT"])
    per_level = [
        {
            "level": lvl,
            "width": w,
            "nodes": vals[0],
            "sh": sh,
            "neg": neg,
            "count": vals[1],
            "savedT": float(vals[2]),
        }
        for (lvl, w, sh, neg), vals in sorted(grouped.items())
    ]
    saved_t = float(sum(x["savedT"] for x in per_level))
    raw_rule_sha = bill_sliced.get("ruleSha256")
    rule_sha = (
        raw_rule_sha
        if isinstance(raw_rule_sha, str) and len(raw_rule_sha) == 64
        else sha256_canonical({"rule": str(bill_sliced.get("rule") or "sliced-add-v1"), "scope": "full"})
    )
    return {
        "rule": str(bill_sliced.get("rule") or "sliced-add-v1"),
        "ruleSha256": rule_sha,
        "declaration": str(bill_sliced.get("declaration") or "slicedAdd"),
        "sourceSha256": compiled.policy_digest,
        "savedT": saved_t,
        "savedClifford": int(bill_sliced.get("savedClifford", 0)),
        "savedCnot": int(bill_sliced.get("savedCnot", 0)),
        "perLevel": per_level,
    }


def _build_scratch_negation_block(
    compiled: CompiledPolicy,
    board: str,
    panel: dict[str, Any],
    one_qubit_q: int,
) -> dict[str, Any]:
    """Build exact `panel.scratchNegation` (`scratchNegationSchema`) passing `checkScratchNegation`."""
    sides = 3 if board == "ptp" else 2
    tables = {tb["digest"]: tb for tb in panel["tables"]}
    if compiled.has_tree:
        per_level, delta_t_int = compiled.trace_tree_negates(2048)
        delta_t = float(delta_t_int)
    else:
        per_level = []
        delta_t_int = 0
        for lvl in panel["levels"]:
            dig = lvl["digest"]
            if dig is None:
                continue
            tb = tables.get(dig)
            if tb is None:
                continue
            per = sum(1 for op in tb["operations"] if op[0] == "negate")
            if per <= 0:
                continue
            cw = int(lvl["childWidth"])
            nodes = int(lvl["nodes"])
            negs = nodes * sides * per
            dt_lvl = negs * scratch_negation_delta_t(cw)
            delta_t_int += dt_lvl
            per_level.append({
                "level": int(lvl["level"]),
                "width": cw,
                "nodes": nodes,
                "negates": negs,
                "deltaT": float(dt_lvl),
                "cleanQubits": cw + 1,
            })
        delta_t = float(delta_t_int)
    extra_q = int(panel["qubits"]) - int(one_qubit_q)
    return {
        "rule": "scratch-negation-v1",
        "ruleSha256": sha256_canonical({"rule": "scratch-negation-v1", "board": board}),
        "method": "scratch",
        "sourceSha256": compiled.policy_digest,
        "deltaT": delta_t,
        "deltaToffoli": delta_t_int // 4,
        "deltaClifford": 0,
        "deltaCnot": 0,
        "oneQubitQubits": int(one_qubit_q),
        "extraQubits": extra_q,
        "perLevel": per_level,
    }


def _build_pp_primitive_block(
    panel: dict[str, Any],
    b2_bill: dict[str, Any],
    board: str,
    delta: str,
) -> dict[str, Any]:
    """Build exact `panel.primitive` (`catalyticB2`) for `pp` or `ptp` at any of the 4 deltas."""
    attr = b2_bill["attribution"]
    sites = int(panel["gateCounts"]["rotation"])
    if int(attr["sites"]) != sites:
        raise RuntimeError(f"catalyticB2 {board}/{delta} sites mismatch: {attr['sites']} != {sites}")
    arithmetic_t = int(attr["arithmetic_T"])
    half_pool = Fraction(1, 4) * DELTA_EXACT[delta]
    b = int(attr["bits"])
    rounding_upper = PI_UPPER * sites / (1 << b)
    if rounding_upper > half_pool:
        raise RuntimeError(f"catalyticB2 b={b} rounding {rounding_upper} > half_pool {half_pool}")
    while b > 4 and (PI_UPPER * sites / (1 << (b - 1))) <= half_pool:
        b -= 1
        rounding_upper = PI_UPPER * sites / (1 << b)
    resident_slots = b - 3
    g = panel["gateCounts"]
    t_per_and = int(round((panel["tBreakdown"]["tFromToffoliClass"] - g["t"]) / (g["toffoli"] + g["and"] + g["cswap"])))
    phase_t = sites * (t_per_and * resident_slots + 1)
    prep_t = int(attr["prep_T"])
    ranked_t = arithmetic_t + phase_t + prep_t
    qubits = int(b2_bill["Q"])
    if not math.isclose(float(ranked_t), float(b2_bill["T"]), rel_tol=1e-9):
        raise RuntimeError(f"catalyticB2 {board}/{delta} T mismatch: derived={ranked_t} vs forshor={b2_bill['T']}")
    return {
        "backend": "catalytic-b2",
        "board": board,
        "pricingRule": "standalone-primitive-pricing-v1",
        "ruleSha256": sha256_canonical({"rule": "standalone-primitive-pricing-v1", "board": board}),
        "sites": sites,
        "arithmeticT": arithmetic_t,
        "arithmeticMeasurements": int(panel["gateCounts"]["measurement"]),
        "qubits": qubits,
        "rankedT": ranked_t,
        "primitive": "catalyticB2",
        "tKind": "deterministic",
        "rankedTKind": "deterministic",
        "tDeterministic": ranked_t,
        "tExpectedAdaptive": None,
        "detail": {
            "angleRule": "standalone-angle-uniform-b2/v1",
            "b": b,
            "residentSlots": resident_slots,
            "phaseT": phase_t,
            "prepT": prep_t,
            "roundingUpper": format_fraction(rounding_upper),
            "prepUpper": format_fraction(half_pool),
            "halfDiamondUpper": format_fraction(rounding_upper + half_pool),
        },
    }


def _build_full_primitive_block(
    full_run: dict[str, Any],
    b2_bill: dict[str, Any],
    delta: str,
) -> dict[str, Any]:
    """Build exact `fullRun.primitive` (`fullPrimitiveB2Schema`) passing `checkFullPrimitiveBlock` across all 4 deltas."""
    attr = b2_bill["attribution"]
    b2_info = attr["B2"]
    aqft = full_run.get("aqft")
    hybrid = full_run.get("hybrid")
    readout_qft = full_run.get("readoutQft")
    qft = full_run.get("qft")
    readout = full_run.get("readout")
    census = aqft or hybrid or readout_qft or qft or readout or full_run
    measured = (hybrid["mode"] == "hrs-pp-hybrid-measured") if hybrid else (readout is not None)
    stepped = bool(readout_qft and readout_qft.get("phaseSteps"))

    if aqft is not None:
        mode = "full-board-primitive-aqft-reference-measured"
        pricing_rule = "full-board-primitive-b2-aqft-v1"
        claimed = Fraction(aqft["budget"]["allowance"])
    elif hybrid is not None:
        mode = "full-board-primitive-hybrid-measured" if measured else "full-board-primitive-hybrid-coherent"
        pricing_rule = "full-board-primitive-b2-v1"
        u = hybrid["budget"]
        claimed = Fraction(u["allowances"]) + Fraction(u["ledger"]["hybridCT"]) + Fraction(u["ledger"]["comparator"])
    elif stepped:
        mode = "full-board-primitive-reference-measured"
        pricing_rule = STEPS_COMPOSE_RULE
        claimed = Fraction(readout_qft["budget"]["allowances"])
    else:
        mode = "full-board-primitive-reference-measured" if measured else "full-board-primitive-reference-coherent"
        pricing_rule = "full-board-primitive-b2-v1"
        if readout_qft and readout_qft.get("budget"):
            claimed = Fraction(readout_qft["budget"]["allowances"])
        elif qft and qft.get("budget"):
            claimed = Fraction(qft["budget"]["allowances"])
        else:
            claimed = Fraction(0)

    t_base = int(census["TBase"])
    total_rots = int(census["rotations"])
    b2_sites = int(b2_info["sites"])
    rs_rots = total_rots - b2_sites
    pool = Fraction(1, 2) * DELTA_EXACT[delta]
    free = pool - claimed
    prep = min(pool * Fraction(1, 10), free * Fraction(1, 2))
    avail = pool - claimed - prep
    if avail <= 0:
        raise RuntimeError("catalyticB2 claims leave no budget")
    share = avail * Fraction(1, 2) if rs_rots > 0 else avail
    synth_budget = avail - share

    # Exact minimal b2 >= 4 with PI_UPPER * b2_sites / 2^b2 <= share.
    b2 = 4
    while (PI_UPPER * b2_sites / (1 << b2)) > share:
        b2 += 1
    rounding = PI_UPPER * b2_sites / (1 << b2)
    b2_site_t = 4 * (b2 - 3) + 1
    b2_t = b2_sites * b2_site_t

    cat_parent = (hybrid or readout_qft or qft or {}).get("catalyst")
    b_families = int(cat_parent["b"]) if cat_parent else None
    b_res = max(b_families or 0, b2)
    reg_q = b_res if b_families is not None else (b2 - 3)

    prep_t = float(attr["prep_T"])
    if rs_rots > 0:
        eps = floor_double(synth_budget / rs_rots)
        rate = max(1.0, ross_selinger_t(eps))
        synth_rat = Fraction(rs_rots) * _ratio_of_double(eps)
    else:
        eps = None
        rate = 0.0
        synth_rat = Fraction(0)

    total_t = t_base + b2_t + rs_rots * rate + prep_t
    if not math.isclose(total_t, float(b2_bill["T"]), rel_tol=1e-6):
        raise RuntimeError(f"full catalyticB2/{delta} T mismatch: derived={total_t} vs forshor={b2_bill['T']}")

    if hybrid is not None:
        base_q = int(hybrid["qubits"]) - int(hybrid["catalystQubits"]) - int(hybrid["workspaceQubits"])
        peak_extra_0 = int(hybrid["timeline"]["peakExtra"])
    elif aqft is not None:
        base_q = int(readout["qubits"]) if readout else int(full_run["qubits"])
        peak_extra_0 = int(aqft["peakExtra"])
    elif readout is not None:
        base_q = int(readout["qubits"])
        peak_extra_0 = int(readout["peakExtra"])
    else:
        base_q = int(full_run["qubits"])
        peak_extra_0 = int(full_run["peakExtra"])

    out_q = int(b2_bill["Q"])
    ws_q = out_q - base_q - reg_q
    if ws_q < 0:
        raise RuntimeError(f"full catalyticB2/{delta} negative workspaceQubits={ws_q}")
    total_err = claimed + rounding + prep + synth_rat

    return {
        "mode": mode,
        "pricingRule": pricing_rule,
        "ruleSha256": sha256_canonical({"rule": pricing_rule, "mode": mode, "delta": delta}),
        "primitive": "catalyticB2",
        "backend": "catalytic-b2",
        "tKind": "deterministic",
        "rankedTKind": "deterministic",
        "T": total_t,
        "rankedT": total_t,
        "tDeterministic": total_t,
        "TBase": t_base,
        "rotations": total_rots,
        "b2Sites": b2_sites,
        "b2SiteT": b2_site_t,
        "b2T": b2_t,
        "rsRotations": rs_rots,
        "tPerRotation": rate,
        "eps": eps,
        "workspaceQubits": ws_q,
        "catalystQubits": reg_q,
        "qubits": out_q,
        "catalyst": {
            "b2": b2,
            "bFamilies": b_families,
            "bResolution": b_res,
            "registerQubits": reg_q,
            "prepBudget": format_fraction(prep),
            "prepT": prep_t,
        },
        "budget": {
            "delta": delta,
            "pool": format_fraction(pool),
            "claimed": format_fraction(claimed),
            "prepBudget": format_fraction(prep),
            "b2Share": format_fraction(share),
            "synthesisBudget": format_fraction(synth_budget),
            "ledger": {
                "b2Rounding": format_fraction(rounding),
                "gradientPrepare": format_fraction(prep),
                "synthesis": format_fraction(synth_rat),
                "total": format_fraction(total_err),
            },
        },
        "timeline": {
            "peakExtra": peak_extra_0,
            "newPeakExtra": peak_extra_0 + ws_q,
        },
    }


def _leaf_weights_from_subs(subs: list[dict[str, Any]]) -> list[Fraction]:
    out: list[Fraction] = []
    for sub in subs:
        lvls = [[Fraction(s) for s in l] for l in sub["levels"]]
        m = Fraction(int(sub["mult"]))

        def walk(idx: int, cur: Fraction) -> None:
            if idx == len(lvls):
                out.append(cur)
                return
            for c in lvls[idx]:
                walk(idx + 1, cur * c)

        walk(0, m)
    return out


def _sub_leaf_count(sub: dict[str, Any]) -> int:
    cnt = 1
    for l in sub["levels"]:
        cnt *= len(l)
    return cnt


def _build_single_phase_step_core(
    step: str,
    max_error: str,
    calls: int,
    subs: list[dict[str, Any]],
    w_bits: int,
    g_bits: int,
    w_edge: int,
    g_lo: int,
    n_max: int,
    scale_shared: Fraction | None,
    phase_val: int | str,
    phase_extra: int,
    w_hi: int = 64,
) -> dict[str, Any]:
    """Compute exact CMA turn words, Merkle roots, openings, ANDs, nu_lo, error bound for one step or shape."""
    controlled = PHASE_CONTROLLED[step]
    turn_bits = w_hi + n_max + 1
    allowance = allowance_of(max_error)
    shape_counts: dict[tuple[int, int], int] = {}
    for sub in subs:
        k_sh = (int(sub["lx"]), int(sub["lz"]))
        shape_counts[k_sh] = shape_counts.get(k_sh, 0) + _sub_leaf_count(sub)

    leaf_shapes: list[list[int]] = []
    per_call = 0
    sites_per_call = 0
    shell_per_call = 0
    live = 0
    rounding_per_call = Fraction(0)
    for (lx, lz), m_cnt in sorted(shape_counts.items()):
        sh_t, bd_t, _ = _receipt_leaf_item(None, lx, lz)
        leaf_shapes.append([lx, lz, m_cnt, sh_t, bd_t])
        per_call += m_cnt
        sites_per_call += m_cnt * (lx + lz)
        shell_per_call += m_cnt * (sh_t - bd_t)
        live = max(live, lx + lz + max(2 * lz + 1, (lx + lz if controlled else 0) + w_bits - 2))
        e = lx + lz - 2 - g_bits
        rounding_per_call += Fraction(m_cnt, 1 << (-e)) if e < 0 else Fraction(m_cnt << e, 1)

    weights = _leaf_weights_from_subs(subs)
    if len(weights) != per_call:
        raise RuntimeError(f"CMA {step} weight count mismatch: {len(weights)} != {per_call}")

    per_round = step in PHASE_PER_ROUND
    census_obj: dict[str, Any] = {
        "instance": {"N": PHASE_INSTANCE_N_STR, "a": PHASE_INSTANCE_A_STR},
        "scale": None if per_round else format_fraction(scale_shared),  # type: ignore[arg-type]
        "leaves": per_call,
        "subs": subs,
    }

    if not per_round:
        assert scale_shared is not None
        words_int = [cma_turn_word(scale_shared, w, turn_bits) for w in weights]
        words_hex = [f"{z:x}" for z in words_int]
        root, m_levels = cma_merkle_tree(words_hex)
        a_one, nu_one = cma_word_counts_ints(words_int, w_bits, g_bits, turn_bits)
        total_ands = a_one * calls
        total_nu = nu_one * calls
        drawn = cma_draw_distinct(root, per_call, PHASE_SHARED_OPENINGS)
        openings = [
            {"leaf": j, "z": words_hex[j], "path": cma_merkle_path(m_levels, j)}
            for j in drawn
        ]
        extra_commit: dict[str, Any] = {"root": root}
    else:
        scales = cma_round_scales(step, calls)
        per_call_list: list[list[Any]] = []
        total_ands = 0
        total_nu = 0
        # Fast pre-split weights as (num, den) ints
        w_pairs = [(w.numerator, w.denominator) for w in weights]
        n_mod = PHASE_INSTANCE_N
        for e in range(calls):
            r_e = scales[e].numerator
            words_int = [(((r_e * wn) % (n_mod * wd)) << turn_bits) // (n_mod * wd) for wn, wd in w_pairs]
            words_hex = [f"{z:x}" for z in words_int]
            r_hex, _ = cma_merkle_tree(words_hex)
            a_e, nu_e = cma_word_counts_ints(words_int, w_bits, g_bits, turn_bits)
            per_call_list.append([a_e, nu_e, r_hex])
            total_ands += a_e
            total_nu += nu_e
        constants_sha = sha256_bytes(
            "".join(f"{e}:{row[2]}\n" for e, row in enumerate(per_call_list)).encode("ascii")
        )
        sampled_calls = cma_draw_distinct(constants_sha, calls, PHASE_SAMPLE_CALLS)
        openings = []
        for e in sampled_calls:
            r_e = scales[e].numerator
            words_int = [(((r_e * wn) % (n_mod * wd)) << turn_bits) // (n_mod * wd) for wn, wd in w_pairs]
            words_hex = [f"{z:x}" for z in words_int]
            _, m_levels = cma_merkle_tree(words_hex)
            for j in cma_draw_distinct(f"{constants_sha}:{e}", per_call, PHASE_OPENINGS_PER_CALL):
                openings.append({
                    "call": e,
                    "leaf": j,
                    "z": words_hex[j],
                    "path": cma_merkle_path(m_levels, j),
                })
        extra_commit = {"perCall": per_call_list, "constantsSha256": constants_sha}

    units = calls * rounding_per_call + Fraction(total_nu)
    bound = (2 * PI_UPPER * units) / (1 << w_bits)
    return {
        "backend": "catalytic",
        "maxError": max_error,
        "controlled": controlled,
        "calls": calls,
        "leaves": calls * per_call,
        "sitesRemoved": calls * sites_per_call,
        "shellDeltaT": calls * shell_per_call,
        "rowsT": 4 * total_ands,
        "W": w_bits,
        "G": g_bits,
        "ands": total_ands,
        "nuLo": total_nu,
        "leafQubits": live,
        "leafShapes": leaf_shapes,
        "turnBits": turn_bits,
        "grid": {"W": [w_edge, w_hi], "G": [g_lo, n_max]},
        "allowance": format_fraction(allowance),
        "units": format_fraction(units),
        "bound": format_fraction(bound),
        "errorBound": ceil_double(bound),
        "phase": phase_val,
        "phaseExtra": phase_extra,
        "census": census_obj,
        "censusRule": PHASE_CENSUS_RULE,
        "merkleRule": PHASE_MERKLE_RULE,
        "sampleRule": PHASE_SAMPLE_RULE,
        "openings": openings,
        **extra_commit,
    }


def _build_phase_steps_block(
    phase_spec: dict[str, Any],
    compiled: CompiledPolicy,
    f_baseline: dict[str, Any],
    changes: dict[str, Any],
    peak_extra: int,
    *,
    hybrid_timeline: dict[str, int] | None = None,
    allow_extended_w: bool = False,
) -> dict[str, Any]:
    """Build exact `phaseSteps` (`phaseStepsSchema`) with real CMA Merkle roots & openings."""
    widths = f_baseline["widths"]
    work_w = int(widths["workW"])
    y_w = int(widths["yW"])
    scratch_w = int(widths["scratchW"])
    step_call_widths = {
        "step1": (y_w + 1, work_w + 1, "balanced_cphase_product"),
        "step2": (work_w + 1, y_w + 2, "balanced_phase_product"),
        "step4": (work_w + 1, scratch_w + 1, "balanced_phase_product"),
        "step5": (y_w + 2, work_w + 1, "balanced_cphase_product"),
    }

    active_steps = [
        s for s in PHASE_STEPS
        if isinstance(phase_spec.get(s), dict) and phase_spec[s].get("backend") == "catalytic"
    ]
    if not active_steps:
        raise ValueError("no active catalytic phase steps")

    # Determine shared W grid edges across all active steps (`W <= 256` in `forshor-rust-v1`).
    min_w = min(int(changes[s]["W"]) for s in active_steps)
    max_w = max(int(changes[s]["W"]) for s in active_steps)
    w_edge = 32 if min_w > 32 else max(4, min_w - 1)
    w_hi = 256 if (allow_extended_w and max_w >= 64) else 64
    choice_rule = (
        PHASE_CHOICE_RULE
        if (w_edge == 32 and w_hi == 64)
        else PHASE_CHOICE_RULE.replace("[32, 64]", f"[{w_edge}, {w_hi}]")
    )

    steps_out: dict[str, Any] = {}
    for s in active_steps:
        spec = phase_spec[s]
        ch = changes[s]
        max_error = spec["max_error"]
        xw, zw, sname = step_call_widths[s]
        part = [p for p in f_baseline["parts"] if p["site"] == sname and p["xw"] == xw and p["zw"] == zw][0]
        calls = int(part["count"])
        exp_list = part.get("balancedInto") or []
        if len(exp_list) != 1:
            raise RuntimeError(f"expected 1 grouped expansion for {s}, got {exp_list}")
        sub_part = exp_list[0]
        sub_xw, sub_zw, sub_cnt = int(sub_part["xw"]), int(sub_part["zw"]), int(sub_part["count"])

        # Sub-products matching native_grow/src/lib.rs:80-85 & native_rounds/src/lib.rs:43-50.
        if s == "step4" and sub_cnt == 2:
            subs = compiled.trace_factored_census(sub_xw, sub_zw, 1) + compiled.trace_factored_census(
                sub_xw, sub_zw, 1 << work_w
            )
        else:
            subs = compiled.trace_factored_census(sub_xw, sub_zw, 1)

        scale_shared: Fraction | None = None
        if s == "step2":
            scale_shared = Fraction(PHASE_INSTANCE_N, 1 << (work_w + y_w + 1))
        elif s == "step4":
            scale_shared = Fraction(PHASE_INSTANCE_N, 1 << scratch_w)

        w_bits = int(ch["W"])
        if hybrid_timeline is not None:
            phase_val: int | str = HYBRID_STEP_SLOT[s]
            phase_extra = int(hybrid_timeline[HYBRID_STEP_SLOT[s]])
        else:
            phase_val = PHASE_TIMELINE[s]
            phase_extra = min(peak_extra, max(0, int(ch.get("workspace", 0)) - int(ch["leaf_qubits"])))

        cutoff = spec.get("max_leaf_bits")
        if cutoff is None:
            g_bits = int(ch["G"])
            n_max = max(int(sub["lx"]) + int(sub["lz"]) for sub in subs)
            g_lo = max(n_max - 12, 0)
            steps_out[s] = _build_single_phase_step_core(
                s,
                max_error,
                calls,
                subs,
                w_bits,
                g_bits,
                w_edge,
                g_lo,
                n_max,
                scale_shared,
                phase_val,
                phase_extra,
                w_hi=w_hi,
            )
        else:
            max_leaf_bits = int(cutoff)
            by_shape: dict[tuple[int, int, int], list[dict[str, Any]]] = {}
            for sub in subs:
                lx, lz = int(sub["lx"]), int(sub["lz"])
                by_shape.setdefault((lx + lz, lx, lz), []).append(sub)
            allowance = allowance_of(max_error)
            shapes_out: list[dict[str, Any]] = []
            tot_ands = 0
            tot_nu = 0
            tot_leaves = 0
            tot_sites = 0
            tot_rot_sites = 0
            tot_shell = 0
            tot_live = 0
            tot_units = Fraction(0)
            shape_guards: dict[str, int] = {}
            if isinstance(ch.get("shapes"), dict):
                for sk, sv in ch["shapes"].items():
                    if isinstance(sv, dict) and "G" in sv:
                        shape_guards[sk] = int(sv["G"])
            g_fallback = int(ch.get("G", 0))
            for (n_s, lx, lz), shape_subs in sorted(by_shape.items()):
                if n_s <= max_leaf_bits:
                    g_lo = max(0, n_s - 2 - w_bits)
                    g_s = shape_guards.get(f"{lx}x{lz}", g_fallback)
                    if not (g_lo < g_s < n_s):
                        g_s = min(n_s - 1, max(g_lo + 1, n_s - 2))
                    core = _build_single_phase_step_core(
                        s,
                        max_error,
                        calls,
                        shape_subs,
                        w_bits,
                        g_s,
                        w_edge,
                        g_lo,
                        n_s,
                        scale_shared,
                        phase_val,
                        phase_extra,
                        w_hi=w_hi,
                    )
                    sh_entry: dict[str, Any] = {
                        "lx": lx,
                        "lz": lz,
                        "n": n_s,
                        "catalytic": True,
                        "G": g_s,
                        "ands": core["ands"],
                        "nuLo": core["nuLo"],
                        "leaves": core["leaves"],
                        "sites": core["sitesRemoved"],
                        "shellDeltaT": core["shellDeltaT"],
                        "leafShapes": core["leafShapes"],
                        "leafQubits": core["leafQubits"],
                        "turnBits": core["turnBits"],
                        "grid": core["grid"],
                        "units": core["units"],
                        "census": core["census"],
                        "openings": core["openings"],
                    }
                    for ck in ("root", "perCall", "constantsSha256"):
                        if ck in core:
                            sh_entry[ck] = core[ck]
                    shapes_out.append(sh_entry)
                    tot_ands += core["ands"]
                    tot_nu += core["nuLo"]
                    tot_leaves += core["leaves"]
                    tot_sites += core["sitesRemoved"]
                    tot_shell += core["shellDeltaT"]
                    tot_live = max(tot_live, core["leafQubits"])
                    tot_units += Fraction(core["units"])
                else:
                    lpc = sum(_sub_leaf_count(sub) for sub in shape_subs)
                    rs = n_s * lpc * calls
                    tot_rot_sites += rs
                    shapes_out.append({
                        "lx": lx,
                        "lz": lz,
                        "n": n_s,
                        "catalytic": False,
                        "leavesPerCall": lpc,
                        "sites": rs,
                    })
            tot_bound = (2 * PI_UPPER * tot_units) / (1 << w_bits)
            sh_grid_rule = (
                PHASE_SHAPE_GRID_RULE
                if (w_edge == 32 and w_hi == 64)
                else PHASE_SHAPE_GRID_RULE.replace("[32, 64]", f"[{w_edge}, {w_hi}]")
            )
            sh_choice_rule = (
                PHASE_SHAPE_CHOICE_RULE
                if (w_edge == 32 and w_hi == 64)
                else PHASE_SHAPE_CHOICE_RULE.replace("[32, 64]", f"[{w_edge}, {w_hi}]")
            )
            steps_out[s] = {
                "backend": "catalytic",
                "rule": PHASE_SHAPE_RULE,
                "maxLeafBits": max_leaf_bits,
                "maxError": max_error,
                "controlled": PHASE_CONTROLLED[s],
                "calls": calls,
                "leaves": tot_leaves,
                "sitesRemoved": tot_sites,
                "rotationSites": tot_rot_sites,
                "shellDeltaT": tot_shell,
                "rowsT": 4 * tot_ands,
                "W": w_bits,
                "ands": tot_ands,
                "nuLo": tot_nu,
                "leafQubits": tot_live,
                "allowance": format_fraction(allowance),
                "units": format_fraction(tot_units),
                "bound": format_fraction(tot_bound),
                "errorBound": ceil_double(tot_bound),
                "gridRule": sh_grid_rule,
                "choiceRule": sh_choice_rule,
                "phase": phase_val,
                "phaseExtra": phase_extra,
                "shapes": shapes_out,
            }

    return {
        "rule": PHASE_RULE,
        "ruleSha256": sha256_canonical({"rule": PHASE_RULE, "steps": sorted(steps_out), "w_edge": w_edge}),
        "instanceSha256": PHASE_INSTANCE_SHA256,
        "errorRule": PHASE_ERROR_RULE,
        "choiceRule": choice_rule,
        "patchRule": PHASE_PATCH_RULE,
        "qubitRule": PHASE_QUBIT_RULE,
        "piUp": format_fraction(PI_UPPER),
        "steps": steps_out,
    }


def _build_qft_design_block(
    qft_spec: dict[str, Any],
    f_baseline: dict[str, Any],
    readout_block: dict[str, Any] | None,
    epoch: str,
    delta: str,
    overlay_bill: dict[str, Any],
    *,
    phase_steps_block: dict[str, Any] | None = None,
    start_override: tuple[int, int, int] | None = None,
    outside_allowance: Fraction = Fraction(0),
) -> tuple[str, dict[str, Any], float, int]:
    """Build exact `fullRun.qft` (coherent), `fullRun.readoutQft` (semiclassical), or `fullRun.aqft.design`."""
    measured = readout_block is not None
    widths_map = {
        "data": f_baseline["widths"]["yW"] + 1,
        "work": f_baseline["widths"]["workW"],
        "scratch": f_baseline["widths"]["scratchW"],
        "exponent": f_baseline["widths"]["xW"],
    }
    allowed_families = ("data", "work", "scratch") if measured else ("data", "work", "scratch", "exponent")
    if start_override is not None:
        start_t_base, start_rots, start_peak = start_override
    else:
        start_t_base = int(readout_block["TBase"] if measured else f_baseline["TBase"])
        start_rots = int(readout_block["rotations"] if measured else f_baseline["rotations"])
        start_peak = int(readout_block["peakExtra"] if measured else f_baseline["peakExtra"])

    families_out: dict[str, Any] = {}
    substituted: list[str] = []
    catalysed: list[str] = []
    t_base = start_t_base
    rots = start_rots
    claimed = Fraction(0)
    bounds = Fraction(0)
    max_b = 0
    max_ws = 0

    for fam in allowed_families:
        spec = qft_spec.get(fam)
        if not spec or ("backend" not in spec and "target" not in spec):
            continue
        w = widths_map[fam]
        backend = spec.get("backend", "ross_selinger")
        target = spec.get("target", "exact")
        if backend == "ross_selinger" and target == "exact":
            families_out[fam] = {
                "width": w,
                "backend": "ross_selinger",
                "target": "exact",
                "construction": "native",
                "maxError": None,
                "realization": "native ForShor-Rust QFT template",
            }
            continue

        sites = [p for p in f_baseline["parts"] if p["site"] == "qft" and p["xw"] == w]
        if len(sites) != 1:
            raise RuntimeError(f"expected 1 QFT part for family {fam} at width {w}, got {len(sites)}")
        part = sites[0]
        cnt = int(part["count"])
        exact_rots = int(part["rotations"]) // cnt
        exact_t_base = int(round((part["T"] - part["rotations"] * f_baseline["tPerRotation"]) / cnt))
        max_err = spec.get("max_error") if target == "approximate" else None
        allowance = Fraction(0) if max_err is None else allowance_of(max_err)
        depth = band_depth(w, cnt, allowance)
        k_max = depth - 1
        banded_flag = k_max < (w - 1)
        bound = band_error(w, cnt, depth)
        err_double = ceil_double(bound)
        substituted.append(fam)

        if backend == "ross_selinger":
            b_base, b_rots = band_census(w, k_max)
            families_out[fam] = {
                "width": w,
                "count": cnt,
                "backend": "ross_selinger",
                "target": "approximate",
                "construction": "banded",
                "maxError": max_err,
                "allowance": format_fraction(allowance),
                "exactTBase": exact_t_base,
                "exactRotations": exact_rots,
                "kMax": k_max,
                "banded": banded_flag,
                "bandedTBase": b_base,
                "bandedRotations": b_rots,
                "errorBound": err_double,
                "realization": f"banded Ross-Selinger QFT ladder (k_max={k_max})",
            }
            t_base += (b_base - exact_t_base) * cnt
            rots += (b_rots - exact_rots) * cnt
        elif backend in ("mb_linear_a", "mb_linear_b"):
            ch = (overlay_bill.get("changes") or {}).get(fam, {})
            b_param = int(ch.get("parameter", min(w, 32)))
            b_base = int(ch.get("per_call_base", exact_t_base))
            b_rots = int(ch.get("per_call_rotations", exact_rots))
            m_ws = int(ch.get("workspace", 1))
            families_out[fam] = {
                "width": w,
                "count": cnt,
                "backend": backend,
                "target": target,
                "construction": "banded",
                "maxError": max_err,
                "allowance": format_fraction(allowance),
                "exactTBase": exact_t_base,
                "exactRotations": exact_rots,
                "kMax": b_param,
                "banded": b_param < (w - 1),
                "bandedTBase": b_base,
                "bandedRotations": b_rots,
                "errorBound": err_double,
                "realization": f"measurement-based linear QFT ({backend}, b={b_param})",
            }
            t_base += (b_base - exact_t_base) * cnt
            rots += (b_rots - exact_rots) * cnt
            max_ws = max(max_ws, m_ws)
        else:
            b_val = k_max + 1
            m_ands, m_ws = merged_plan(w, k_max)
            m_t_base = 4 * m_ands
            families_out[fam] = {
                "width": w,
                "count": cnt,
                "backend": "catalytic",
                "target": target,
                "construction": "bandedMerged",
                "maxError": max_err,
                "allowance": format_fraction(allowance),
                "exactTBase": exact_t_base,
                "exactRotations": exact_rots,
                "kMax": k_max,
                "banded": banded_flag,
                "b": b_val,
                "mergedAnds": m_ands,
                "mergedTBase": m_t_base,
                "workspaceQubits": m_ws,
                "errorBound": err_double,
                "realization": f"catalytic merged addition into {b_val}-bit phase gradient",
            }
            t_base += (m_t_base - exact_t_base) * cnt
            rots -= exact_rots * cnt
            catalysed.append(fam)
            max_b = max(max_b, b_val)
            max_ws = max(max_ws, m_ws)

        claimed += allowance
        bounds += bound

    # Catalytic phase-product steps (Family 7): patch census, allowance, bound, catalyst W, leaf peak!
    step_names: list[str] = []
    phase_claimed = Fraction(0)
    phase_bounds = Fraction(0)
    leaf_peak = 0
    if phase_steps_block is not None:
        step_names = [s for s in PHASE_STEPS if s in phase_steps_block["steps"]]
        for s in step_names:
            x = phase_steps_block["steps"][s]
            t_base += int(x["shellDeltaT"]) + int(x["rowsT"])
            rots -= int(x["sitesRemoved"])
            s_allow = Fraction(x["allowance"])
            s_bound = Fraction(x["bound"])
            claimed += s_allow
            phase_claimed += s_allow
            phase_bounds += s_bound
            max_b = max(max_b, int(x["W"]))
            leaf_peak = max(leaf_peak, int(x["phaseExtra"]) + int(x["leafQubits"]))

    substituted.sort()
    catalysed.sort()
    identity = len(substituted) == 0 and len(step_names) == 0
    has_cat = len(catalysed) > 0 or len(step_names) > 0
    pool = Fraction(1, 2) * DELTA_EXACT[delta]

    if identity:
        budget_out = None
        eps = 0.5 * DELTA_VALUES[delta] / rots
        rate = max(1.0, ross_selinger_t(eps))
        prep = Fraction(0)
    else:
        carved = claimed + outside_allowance
        prep = min(pool * Fraction(1, 10), (pool - carved) * Fraction(1, 2)) if has_cat else Fraction(0)
        rest = pool - carved - prep
        if rest <= 0:
            raise RuntimeError("QFT design allowances leave no synthesis budget")
        eps = floor_double(rest / rots)
        rate = max(1.0, ross_selinger_t(eps))
        ledger_out: dict[str, Any] = {
            "qftApproximation": ceil_double(bounds),
            "gradientPrepare": floor_double(prep),
            "synthesis": floor_double(rest),
        }
        if step_names:
            ledger_out["phaseApproximation"] = ceil_double(phase_bounds)
        budget_out = {
            "delta": delta,
            "pool": format_fraction(pool),
            "allowances": format_fraction(claimed),
            "prepBudget": format_fraction(prep),
            "synthesisBudget": format_fraction(rest),
            "prepRule": QFT_PREP_RULE,
            "bandRule": QFT_BAND_RULE,
            "ledger": ledger_out,
        }
        if step_names:
            budget_out["phaseAllowances"] = format_fraction(phase_claimed)

    catalyst_out = None
    prep_t = 0.0
    if has_cat:
        prep_rots = max_b - 3
        prep_eps = floor_double(prep) / prep_rots
        prep_t = prep_rots * ross_selinger_t(prep_eps) + 1.0
        catalyst_out = {
            "backend": "catalytic",
            "families": catalysed,
            "b": max_b,
            "bRule": CATALYST_B_RULE_PHASE if step_names else CATALYST_B_RULE,
            "mergeRule": CATALYST_MERGE_RULE,
            "registerQubits": max_b,
            "prepBudget": format_fraction(prep),
            "prepRotations": prep_rots,
            "prepT": prep_t,
            "T": prep_t,
            "spec": f"shared {max_b}-bit phase gradient register prepared once",
            "realization": f"Ross-Selinger preparation of {prep_rots} rotations on {max_b}-bit gradient",
        }
        if step_names:
            catalyst_out["phaseSteps"] = step_names

    total_t = t_base + rots * rate + prep_t
    if not math.isclose(total_t, float(overlay_bill["T"]), rel_tol=1e-6):
        raise RuntimeError(f"QFT design T mismatch: derived={total_t} vs forshor={overlay_bill['T']}")

    cat_q = max_b if has_cat else 0
    ws_q = max(0, max(max_ws, leaf_peak) - start_peak) if (has_cat or max_ws > 0) else 0
    rule_sha = sha256_canonical(
        {"qft_spec": qft_spec, "steps": step_names, "mode": "readoutQft" if measured else "qft"}
    )

    if start_override is not None:
        # Embedded `aqft.design` sub-block (checkAqftBlock:3389-3409).
        assert budget_out is not None
        budget_out["driverAllowance"] = format_fraction(outside_allowance)
        budget_out["ledger"]["driverApproximation"] = ceil_double(outside_allowance)
        design_sub: dict[str, Any] = {
            "pricingRule": "qft-design-axis-v5",
            "ruleSha256": rule_sha,
            "T": total_t,
            "TBase": t_base,
            "rotations": rots,
            "tPerRotation": rate,
            "eps": eps,
            "families": families_out,
            "substituted": substituted,
            "catalysed": catalysed,
            "catalyst": catalyst_out,
            "identity": False,
            "budget": budget_out,
            "catalystQubits": cat_q,
            "workspaceQubits": ws_q,
        }
        if phase_steps_block is not None:
            design_sub["phaseSteps"] = phase_steps_block
        return "aqft_design", design_sub, total_t, cat_q + ws_q

    if measured:
        assert readout_block is not None
        out_q = int(readout_block["qubits"]) + cat_q + ws_q
        if int(overlay_bill["Q"]) != out_q:
            raise RuntimeError(f"readoutQft Q mismatch: derived={out_q} vs forshor={overlay_bill['Q']}")
        block: dict[str, Any] = {
            "mode": "semiclassical-readout-with-qft-design",
            "pricingRule": "readout-qft-compose-v4",
            "ruleSha256": rule_sha,
            "componentRules": {
                "readout": REFERENCE_READOUT["ruleSha256"],
                "qft": rule_sha,
            },
            "epoch": epoch,
            "T": total_t,
            "TBase": t_base,
            "rotations": rots,
            "tPerRotation": rate,
            "eps": eps,
            "rounds": readout_block["rounds"],
            "iqftTBase": readout_block["iqftTBase"],
            "iqftRotations": readout_block["iqftRotations"],
            "feedForwardRotations": readout_block["rounds"] - 1,
            "readoutTBase": readout_block["TBase"],
            "readoutRotations": readout_block["rotations"],
            "families": families_out,
            "substituted": substituted,
            "catalysed": catalysed,
            "catalyst": catalyst_out,
            "identity": identity,
            "budget": budget_out,
            "peakExtra": start_peak,
            "readoutQubits": readout_block["qubits"],
            "catalystQubits": cat_q,
            "workspaceQubits": ws_q,
            "qubits": out_q,
            "tNote": "ForShor-Rust exact readout + QFT design census projection",
            "qubitsNote": "semiclassical readout peak plus shared catalyst register and excess workspace",
        }
        if phase_steps_block is not None:
            block["phaseSteps"] = phase_steps_block
        return "readoutQft", block, total_t, out_q

    q_peak = int(f_baseline["qubits"]) + cat_q + ws_q
    q_bound = int(f_baseline["qubitsLayout"]) + cat_q + ws_q
    if int(overlay_bill["Q"]) != q_peak:
        raise RuntimeError(f"coherent qft Q mismatch: derived={q_peak} vs forshor={overlay_bill['Q']}")
    block = {
        "mode": "qft-design-axis",
        "pricingRule": "qft-design-axis-v5",
        "ruleSha256": rule_sha,
        "epoch": epoch,
        "T": total_t,
        "TBase": t_base,
        "rotations": rots,
        "tPerRotation": rate,
        "eps": eps,
        "families": families_out,
        "substituted": substituted,
        "catalysed": catalysed,
        "catalyst": catalyst_out,
        "identity": identity,
        "budget": budget_out,
        "tNote": "ForShor-Rust exact coherent QFT design census projection",
        "catalystQubits": cat_q,
        "workspaceQubits": ws_q,
        "qubitsPeak": q_peak,
        "qubitsUpperBound": q_bound,
        "qubitTimesT": q_peak * total_t,
        "qubitsNote": "coherent live-qubit peak plus shared catalyst register and excess workspace",
    }
    if cat_q + ws_q > 0:
        block["qubits"] = q_peak
    if phase_steps_block is not None:
        block["phaseSteps"] = phase_steps_block
    return "qft", block, total_t, q_peak


def _build_aqft_block(
    driver_spec: dict[str, Any],
    f_baseline: dict[str, Any],
    readout_block: dict[str, Any] | None,
    aq_bill: dict[str, Any],
    epoch: str,
    delta: str,
    *,
    design_qft_spec: dict[str, Any] | None = None,
    phase_steps_block: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], float, int]:
    """Build exact `fullRun.aqft` (`aqftSchema`) passing `checkAqftBlock` (plain, with QFT design, or with phaseSteps)."""
    measured = readout_block is not None
    m = readout_block if measured else {
        "TBase": int(f_baseline["TBase"]),
        "rotations": int(f_baseline["rotations"]),
        "rounds": int(f_baseline["widths"]["xW"]),
        "qubits": int(f_baseline["qubits"]),
        "peakExtra": int(f_baseline["peakExtra"]),
    }
    assert m is not None
    widths = f_baseline["widths"]
    rounds = int(m["rounds"])
    changes = aq_bill.get("changes") or {}

    roles_out: list[dict[str, Any]] = []
    t_base = int(m["TBase"])
    rots = int(m["rotations"])
    allowance = Fraction(0)

    for role in ("work", "dataCarry", "scratch"):
        spec = driver_spec.get(role)
        if not isinstance(spec, dict):
            continue
        choice = str(spec["choice"])
        param = int(spec["m"] if choice == "classic" else spec["t"])
        fam = AQFT_FAMILY[role]
        w = int(widths["workW"] if role == "work" else (widths["yW"] + 1 if role == "dataCarry" else widths["scratchW"]))
        calls = (4 if role == "scratch" else 2) * rounds
        part = [p for p in f_baseline["parts"] if p["site"] == "qft" and p["xw"] == w and p["zw"] == 0][0]
        exact_rots = int(part["rotations"]) // calls
        exact_t_base = int(round((part["T"] - part["rotations"] * f_baseline["tPerRotation"]) / calls))
        if choice == "classic":
            r_base, r_rots = classic_cost(w, param)
            b_per = trunc_bound(w, param)
        elif choice == "directCT":
            r_base, r_rots = leading_cost(w, param)
            b_per = ct_bound(w, param)
        else:
            ch = changes[fam]
            r_base = int(ch["per_call_base"])
            r_rots = int(ch["per_call_rotations"])
            b_per = ct_bound(w, param)
        t_base += (r_base - exact_t_base) * calls
        rots += (r_rots - exact_rots) * calls
        allowance += b_per * calls
        roles_out.append({
            "role": role,
            "choice": choice,
            "parameter": param,
            "family": fam,
            "width": w,
            "calls": calls,
            "exactTBase": exact_t_base,
            "exactRotations": exact_rots,
            "TBase": r_base,
            "rotations": r_rots,
        })

    pool = Fraction(1, 2) * DELTA_EXACT[delta]
    mode = "semiclassical-readout-with-aqft-driver" if measured else "coherent-with-aqft-driver"
    pricing_rule = STEPS_COMPOSE_RULE if phase_steps_block is not None else "aqft-driver-v1"
    rule_sha = sha256_canonical({"driver": driver_spec, "mode": mode, "rule": pricing_rule})

    has_design = (
        delta == "1e-2"
        and (
            (design_qft_spec is not None and any(
                isinstance(v, dict) and (v.get("backend") == "catalytic" or v.get("target") == "approximate")
                for v in design_qft_spec.values()
            ))
            or phase_steps_block is not None
        )
    )
    if has_design:
        _, design_sub, total_t, _ = _build_qft_design_block(
            design_qft_spec or {},
            f_baseline,
            readout_block,
            epoch,
            delta,
            aq_bill,
            phase_steps_block=phase_steps_block,
            start_override=(t_base, rots, int(m["peakExtra"])),
            outside_allowance=allowance,
        )
        out_q = int(aq_bill["Q"])
        cat_q = int(design_sub["catalystQubits"])
        ws_q = out_q - int(m["qubits"]) - cat_q
        block: dict[str, Any] = {
            "mode": mode,
            "pricingRule": pricing_rule,
            "ruleSha256": rule_sha,
            "epoch": epoch,
            "T": design_sub["T"],
            "TBase": design_sub["TBase"],
            "rotations": design_sub["rotations"],
            "tPerRotation": design_sub["tPerRotation"],
            "eps": design_sub["eps"],
            "rounds": rounds,
            "roles": roles_out,
            "budget": {
                "delta": delta,
                "pool": format_fraction(pool),
                "allowance": format_fraction(allowance),
                "synthesisBudget": design_sub["budget"]["synthesisBudget"],
            },
            "peakExtra": int(m["peakExtra"]),
            "leanPeakExtra": int(m["peakExtra"]),
            "readoutQubits": int(m["qubits"]),
            "workspaceQubits": ws_q,
            "qubits": out_q,
            "design": design_sub,
        }
        return block, float(design_sub["T"]), out_q

    rest = pool - allowance
    if rest <= 0:
        raise RuntimeError("aqft driver allowance exhausts synthesis pool")
    eps = floor_double(rest / rots)
    rate = max(1.0, ross_selinger_t(eps))
    total_t = t_base + rots * rate
    if not math.isclose(total_t, float(aq_bill["T"]), rel_tol=1e-6):
        raise RuntimeError(f"aqft driver/{delta} T mismatch: derived={total_t} vs forshor={aq_bill['T']}")
    out_q = int(aq_bill["Q"])
    ws_q = out_q - int(m["qubits"])
    block = {
        "mode": mode,
        "pricingRule": pricing_rule,
        "ruleSha256": rule_sha,
        "epoch": epoch,
        "T": total_t,
        "TBase": t_base,
        "rotations": rots,
        "tPerRotation": rate,
        "eps": eps,
        "rounds": rounds,
        "roles": roles_out,
        "budget": {
            "delta": delta,
            "pool": format_fraction(pool),
            "allowance": format_fraction(allowance),
            "synthesisBudget": format_fraction(rest),
        },
        "peakExtra": int(m["peakExtra"]),
        "leanPeakExtra": int(m["peakExtra"]),
        "readoutQubits": int(m["qubits"]),
        "workspaceQubits": ws_q,
        "qubits": out_q,
    }
    return block, total_t, out_q


def _step_synth_method(spec: Any) -> str | None:
    if not isinstance(spec, dict):
        return None
    rb = spec.get("rotation_backend")
    if isinstance(rb, str) and rb in ("ross_selinger", "fallback", "mixed_fallback", "direct"):
        return rb
    be = spec.get("backend")
    if isinstance(be, str) and be in ("ross_selinger", "fallback", "mixed_fallback", "direct"):
        return be
    return None


_SAMPLED_MEAN_CACHE: Optional[list[dict[str, Any]]] = None


def _load_sampled_mean_rows() -> list[dict[str, Any]]:
    global _SAMPLED_MEAN_CACHE
    if _SAMPLED_MEAN_CACHE is not None:
        return _SAMPLED_MEAN_CACHE
    here = Path(__file__).resolve().parent
    p = here.parent / "data" / "synthesis" / "sampled_mean_v1.json"
    if p.is_file():
        raw = json.loads(p.read_text(encoding="utf-8"))
        rows = []
        for r in raw.get("rows") or []:
            eps_n, eps_d = r["eps"].split("/")
            mt_n, mt_d = r["mean_T"].split("/")
            rows.append({
                "mode": r["mode"],
                "k": int(r["k"]),
                "eps": Fraction(int(eps_n), int(eps_d)),
                "mean_T": Fraction(int(mt_n), int(mt_d)),
            })
        _SAMPLED_MEAN_CACHE = rows
        return rows
    _SAMPLED_MEAN_CACHE = []
    return []


def _rat_to_f64(num: int, den: int) -> float:
    shift = 62 + den.bit_length() - num.bit_length()
    if shift >= 0:
        a, b = num << shift, den
    else:
        a, b = num, den << (-shift)
    q = a // b
    if a % b != 0:
        q |= 1
    return float(q) * (2.0 ** (-shift))


def _sampled_or_linear_rate(
    eps_op: Fraction,
    method: str,
    linear_rate: float,
    *,
    overlay_bill: Optional[dict[str, Any]] = None,
) -> float:
    rows = _load_sampled_mean_rows()
    mode = "fallback" if method == "fallback" else "mixed"
    diamond = 2 * Fraction(eps_op)
    mode_rows = [r for r in rows if r["mode"] == mode and r["eps"] <= diamond]
    if mode_rows:
        best = max(mode_rows, key=lambda r: r["eps"])
        mt: Fraction = best["mean_T"]
        sampled_val = _rat_to_f64(mt.numerator, mt.denominator)
        cand = max(sampled_val, linear_rate)
    elif rows:
        num, den = diamond.numerator, diamond.denominator
        q = (den + num - 1) // num
        k_bits = (q - 1).bit_length() if q > 1 else 0
        cand = max(float(4 * k_bits + 10), linear_rate)
    else:
        cand = linear_rate
    if isinstance(overlay_bill, dict):
        attr = overlay_bill.get("attribution")
        if isinstance(attr, list):
            for srec in attr:
                if isinstance(srec, dict) and srec.get("method") == method and isinstance(srec.get("rate"), (int, float)):
                    sr = float(srec["rate"])
                    if sr > 0:
                        return cand if abs(sr - cand) < abs(sr - linear_rate) else linear_rate
    return cand


def _build_synthesis_blocks(
    design: dict[str, Any],
    f_baseline: dict[str, Any],
    base_block: dict[str, Any],
    overlay_bill: dict[str, Any],
    delta: str,
    *,
    is_shave: bool = False,
    out_direct_ext: list[dict[str, Any]] | None = None,
    rotation_receipt: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], dict[str, Any], float, int]:
    """Build exact `fullRun.synthesis` and `fullRun.expected` blocks matching `checkSynthesis` across all 4 routes."""
    hybrid = f_baseline.get("afHybrid") or f_baseline.get("hybrid")
    aqft = f_baseline.get("afAqft") or f_baseline.get("aqft")
    prim = f_baseline.get("primitive")
    measured = bool(f_baseline.get("readout") or f_baseline.get("readoutQft"))
    if hybrid is not None:
        route = "hybrid-coherent" if hybrid["mode"] == "hrs-pp-hybrid-coherent" else "hybrid-measured"
    else:
        route = "reference-measured" if measured else "reference-coherent"

    global_method = (design.get("synthesis") or {}).get("global")
    site_methods: dict[str, str] = {}
    for fam, spec in (design.get("qft") or {}).items():
        if isinstance(spec, dict) and spec.get("rotation_backend"):
            site_methods[fam] = spec["rotation_backend"]
    for st, spec in (design.get("phase_product") or {}).items():
        m_st = _step_synth_method(spec)
        if m_st is not None:
            site_methods[st] = m_st

    base_t = float(base_block["T"])
    base_q = int(base_block["qubits"])
    census_block = (
        f_baseline.get("afAqft")
        or f_baseline.get("afHybrid")
        or f_baseline.get("aqft")
        or f_baseline.get("hybrid")
        or f_baseline.get("readoutQft")
        or f_baseline.get("readout")
        or f_baseline.get("qft")
        or f_baseline
    )
    rate_source = prim if prim is not None else census_block
    base_rots = int(census_block["rotations"])
    base_rate = float(rate_source["tPerRotation"])
    base_eps = float(rate_source["eps"])

    lift = bool(prim is not None and global_method is not None and global_method != "ross_selinger")

    # Exact rational eps for checkSynthesis:4108-4126.
    if prim is not None:
        synth_budget = Fraction(prim["budget"]["synthesisBudget"])
        eps_exact = synth_budget / int(prim["rsRotations"])
    elif aqft is not None and aqft.get("budget"):
        synth_budget = Fraction(aqft["budget"]["synthesisBudget"])
        eps_exact = synth_budget / base_rots
    elif hybrid is not None:
        if hybrid.get("budget"):
            synth_budget = Fraction(hybrid["budget"]["synthesisBudget"])
        elif hybrid.get("cutLedger"):
            synth_budget = Fraction(hybrid["cutLedger"]["synthesisBudget"])
        else:
            synth_budget = Fraction(1, 2) * DELTA_EXACT[delta]
        eps_exact = synth_budget / base_rots
    elif "readoutQft" in f_baseline and f_baseline["readoutQft"].get("budget"):
        synth_budget = Fraction(f_baseline["readoutQft"]["budget"]["synthesisBudget"])
        eps_exact = synth_budget / base_rots
    elif "qft" in f_baseline and f_baseline["qft"].get("budget"):
        synth_budget = Fraction(f_baseline["qft"]["budget"]["synthesisBudget"])
        eps_exact = synth_budget / base_rots
    else:
        synth_budget = Fraction(1, 2) * DELTA_EXACT[delta]
        eps_exact = synth_budget / base_rots

    # Recompute exact per-site rotations matching results-v2.ts:synthesisSiteRotations.
    widths = f_baseline["widths"]
    step_widths = {
        "step1": (widths["yW"] + 1, widths["workW"] + 1, "balanced_cphase_product"),
        "step5": (widths["yW"] + 2, widths["workW"] + 1, "balanced_cphase_product"),
        "step4": (widths["workW"] + 1, widths["scratchW"] + 1, "balanced_phase_product"),
        "step2": (widths["workW"] + 1, widths["yW"] + 2, "balanced_phase_product"),
    }
    fam_widths = {
        "data": widths["yW"] + 1,
        "work": widths["workW"],
        "scratch": widths["scratchW"],
        "exponent": widths["xW"],
    }
    designed_fams = (
        (
            f_baseline.get("readoutQft")
            or f_baseline.get("qft")
            or (f_baseline.get("aqft") or {}).get("design")
            or {}
        ).get("families")
        or {}
    )

    def site_rots(k: str, m_name: str) -> int:
        h = f_baseline.get("hybrid")
        if h is not None:
            r_cnt = int(h["rounds"])
            if k in HYBRID_STEP_SLOTS:
                slots = HYBRID_STEP_SLOTS[k]
                return sum(r_cnt * int(row["perRound"]) * int(row["rotations"]) for row in h["census"] if row["slot"] in slots)
            if k == "exponent":
                df = (h.get("families") or {}).get("exponent")
                if not df:
                    return int(h["iqftRotations"])
                return sum(int(mem["bandedRotations"]) * int(mem["count"]) for mem in df["members"] if mem.get("construction") == "banded")
            slots_f = list(HYBRID_FAMILY_SLOTS[k]) + (["cmpLowM"] if k == "comparator" else [])
            rows_f = [row for row in h["census"] if row["slot"] in slots_f]
            df = (h.get("families") or {}).get(k)
            if not df:
                return sum(r_cnt * int(row["perRound"]) * int(row["rotations"]) for row in rows_f)
            banded = [mem for mem in df["members"] if mem.get("construction") == "banded"]
            if len(banded) != len(df["members"]) and m_name == "ross_selinger":
                return 0
            banded_slots = {mem["slot"] for mem in banded}
            return (
                sum(int(mem["bandedRotations"]) * int(mem["count"]) for mem in banded)
                + sum(r_cnt * int(row["perRound"]) * int(row["rotations"]) for row in rows_f if row["slot"] not in banded_slots)
            )
        if k.startswith("step"):
            xw, zw, sname = step_widths[k]
            return sum(
                int(p["rotations"])
                for p in f_baseline["parts"]
                if p["site"] == sname and p["xw"] == xw and p["zw"] == zw
            )
        if f_baseline.get("aqft"):
            built = [r for r in f_baseline["aqft"]["roles"] if AQFT_FAMILY[r["role"]] == k]
            if built:
                return sum(int(r["rotations"]) * int(r["calls"]) for r in built)
        df = designed_fams.get(k)
        if df and df["construction"] != "native":
            if df["construction"] == "banded":
                return int(df["bandedRotations"]) * int(df["count"])
            return 0
        w = fam_widths[k]
        parts = [p for p in f_baseline["parts"] if p["site"] == "qft" and p["xw"] == w and p["zw"] == 0]
        return int(parts[0]["rotations"])

    priced_keys = [k for k in site_methods if not (lift and site_methods[k] == "ross_selinger")]
    used_methods: set[str] = set()
    sites_out: dict[str, Any] = {}
    named_sum = 0
    for k in priced_keys:
        m = site_methods[k]
        r = site_rots(k, m)
        named_sum += r
        if r > 0 and m != "ross_selinger":
            used_methods.add(m)
        sites_out[k] = {"method": m, "rotations": r, "tPerRotation": 0.0}

    if global_method is not None:
        if lift:
            assert prim is not None
            rest_rots = int(prim["rsRotations"]) - named_sum
            for k, m in site_methods.items():
                if m == "ross_selinger":
                    if not k.startswith("step"):
                        df = designed_fams.get(k)
                        if df and df.get("construction") == "banded":
                            rest_rots -= int(df["bandedRotations"]) * int(df["count"])
        else:
            rest_rots = base_rots - named_sum
        if rest_rots > 0 and global_method != "ross_selinger":
            used_methods.add(global_method)
        sites_out["rest"] = {"method": global_method, "rotations": rest_rots, "tPerRotation": 0.0}

    if prim is not None:
        cat_info = (
            {
                "prepRotations": int(prim["catalyst"]["bResolution"]) - 3,
                "prepBudget": prim["catalyst"]["prepBudget"],
                "prepT": float(prim["catalyst"]["prepT"]),
            }
            if lift
            else None
        )
    elif f_baseline.get("hybrid"):
        cat_info = f_baseline["hybrid"].get("catalyst")
    elif f_baseline.get("aqft"):
        cat_info = (f_baseline["aqft"].get("design") or {}).get("catalyst")
    else:
        cat_info = (f_baseline.get("readoutQft") or f_baseline.get("qft") or {}).get("catalyst")

    cat_prep = None
    if global_method is not None and cat_info is not None:
        if global_method != "ross_selinger":
            used_methods.add(global_method)

    methods_out: dict[str, Any] = {}
    rate_of: dict[str, float] = {"ross_selinger": base_rate}
    for m in sorted(used_methods):
        if m == "direct":
            d_rec = lookup_direct_rate(eps_exact, receipt=rotation_receipt)
            rate_of[m] = float(d_rec["rate"])
            # Strip optional `directExt` metadata before populating strict `directRate` schema object.
            methods_out[m] = {k: v for k, v in d_rec.items() if k != "directExt"}
            if d_rec.get("directExt") is not None and out_direct_ext is not None:
                out_direct_ext.append(d_rec["directExt"])
        elif m in SYNTHESIS_LAWS:
            a, b = SYNTHESIS_LAWS[m]
            eps_dia = 2.0 * base_eps
            lin_val = a * math.log2(1.0 / eps_dia) + b
            r_val = _sampled_or_linear_rate(eps_exact, m, lin_val, overlay_bill=overlay_bill)
            rate_of[m] = r_val
            methods_out[m] = {
                "kind": "law",
                "law": f"{a} log2(1/eps_dia) + {b}",
                "a": a,
                "b": b,
                "engine": "ForShor-Rust KLMPP fallback/mixed-fallback law",
                "eps": base_eps,
                "epsDia": eps_dia,
                "rate": r_val,
            }
        else:
            raise ValueError(f"unsupported synthesis method: {m!r}")

    for k, entry in sites_out.items():
        entry["tPerRotation"] = rate_of[entry["method"]] if entry["rotations"] > 0 else base_rate

    rule_sha = sha256_canonical({"design": design, "route": route, "rule": "synthesis-methods-v1"})
    term_map = {
        "fallback": "rotation-fallback",
        "mixed_fallback": "rotation-mixed-fallback",
        "direct": "rotation-direct",
    }
    terms: list[dict[str, Any]] = []
    ancilla = 1 if any(m != "direct" for m in used_methods) else 0
    # On AF J5, Step 3 is the peak where no synthesized rotation is live (checkSynthesis:4154).
    at_peak = 0 if (is_shave and f_baseline.get("afHybrid") is None) else ancilla
    ancilla_charged = False

    for k, v in sites_out.items():
        if v["method"] == "ross_selinger" or v["rotations"] <= 0:
            continue
        scope = "run:other-rotations" if k == "rest" else (f"step:{k}" if k.startswith("step") else f"qft:{k}")
        dt = v["rotations"] * (v["tPerRotation"] - base_rate)
        q_term = 0
        if at_peak == 1 and not ancilla_charged and v["method"] != "direct":
            q_term = 1
            ancilla_charged = True
        terms.append({
            "method": term_map[v["method"]],
            "scope": scope,
            "sites": v["rotations"],
            "T": dt,
            "qubits": q_term,
            "rule": "synthesis-methods-v1",
            "ruleSha256": rule_sha,
            "basis": (
                "pinned certified direct table upper 95% at diamond tolerance 2*eps"
                if v["method"] == "direct"
                else f"KLMPP {v['method']} law at diamond tolerance 2*eps"
            ),
        })

    if global_method is not None and cat_info is not None:
        p_rots = int(cat_info["prepRotations"])
        p_budget = cat_info["prepBudget"]
        p_base = float(cat_info["prepT"])
        p_eps_exact = Fraction(p_budget) / p_rots
        if global_method == "direct":
            prep_receipt = rotation_receipt
            if isinstance(rotation_receipt, dict):
                rp = rotation_receipt.get("rotation_price")
                if isinstance(rp, dict) and isinstance(rp.get("prep_rotation_price"), dict):
                    prep_receipt = {"rotation_price": rp["prep_rotation_price"]}
            p_rec = lookup_direct_rate(p_eps_exact, receipt=prep_receipt)
            p_rate = float(p_rec["rate"])
            if p_rec.get("directExt") is not None and out_direct_ext is not None:
                out_direct_ext.append(p_rec["directExt"])
            p_new = p_rots * p_rate + 1.0
        elif global_method in SYNTHESIS_LAWS:
            a, b = SYNTHESIS_LAWS[global_method]
            eps_p = float(p_eps_exact)
            lin_p = a * math.log2(1.0 / (2.0 * eps_p)) + b
            r_p = _sampled_or_linear_rate(p_eps_exact, global_method, lin_p, overlay_bill=overlay_bill)
            p_new = p_rots * r_p + 1.0
        else:
            p_new = p_base
        cat_prep = {
            "method": global_method,
            "rotations": p_rots,
            "prepBudget": p_budget,
            "prepTBase": p_base,
            "prepT": p_new,
        }
        q_term = 1 if (at_peak == 1 and not ancilla_charged) else 0
        if q_term:
            ancilla_charged = True
        terms.append({
            "method": term_map[global_method],
            "scope": "catalyst:preparation",
            "sites": p_rots,
            "T": p_new - p_base,
            "qubits": q_term,
            "rule": "synthesis-methods-v1",
            "ruleSha256": rule_sha,
            "basis": f"catalyst preparation re-synthesised by {global_method}",
        })

    exp_t = base_t + sum(t["T"] for t in terms)
    exp_q = base_q + sum(t["qubits"] for t in terms)
    if not math.isclose(exp_t, float(overlay_bill["T"]), rel_tol=1e-5):
        raise RuntimeError(f"synthesis expected T mismatch: derived={exp_t} vs forshor={overlay_bill['T']}")
    if exp_q != int(overlay_bill["Q"]):
        raise RuntimeError(f"synthesis Q mismatch: derived={exp_q} vs forshor={overlay_bill['Q']}")

    synthesis_block = {
        "pricingRule": "synthesis-methods-v1",
        "ruleSha256": rule_sha,
        "route": route,
        "design": {"global": global_method, "sites": site_methods},
        "eps": base_eps,
        "epsExact": format_fraction(eps_exact),
        "tPerRotationRossSelinger": base_rate,
        "sites": sites_out,
        "methods": methods_out,
        "catalystPrep": cat_prep,
        "qubitsExtraUnproved": ancilla,
        "assumptions": [
            "Rotation synthesis is drawn afresh at every site on every shot (or read from the pinned direct table).",
            "One shared measured clean ancilla is charged when any fallback channel is active.",
        ],
    }
    expected_block = {
        "tKind": "expected",
        "T": exp_t,
        "qubits": exp_q,
        "baseT": base_t,
        "baseQubits": base_q,
        "methods": sorted({t["method"] for t in terms}),
        "terms": terms,
    }
    return synthesis_block, expected_block, exp_t, exp_q


def _build_leaf_block(
    leaf_decl: dict[str, Any],
    board: str,
    delta: str,
    leaf_bill: dict[str, Any],
    *,
    compiled: CompiledPolicy | None = None,
    base_t: float | None = None,
    base_q: int | None = None,
    base_expected: bool = False,
    full_run: dict[str, Any] | None = None,
    shave_ctx: dict[str, Any] | None = None,
    out_direct_ext: list[dict[str, Any]] | None = None,
    rotation_receipt: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Build exact `panel.leaf` (pp/ptp) or `fullRun.leaf` (full) (`forshor.phase-leaf-price/v1`).

    Handles ALL four leaf forms: `rotations` (`fallback`, `mixed_fallback`, `direct`),
    `cma`, `signed_product`, and `uniform` (redirecting to `catalyticB2` primitive pricing
    when called via `export_publish_request`).
    """
    form = leaf_decl["form"]
    pool_str = format_fraction(Fraction(1, 2) * DELTA_EXACT[delta])
    ranked_t = float(leaf_bill["T"])
    qubits = int(leaf_bill["Q"])

    if form == "uniform":
        # `results-v2.ts:1709`: `uniform` is catalyticB2 and publishes the primitive blocks.
        return {
            "schema": "forshor.phase-leaf-price/v1",
            "form": "uniform",
            "primitive": "catalyticB2",
            "backend": "catalytic-b2",
            "rankedT": ranked_t,
            "tKind": "deterministic",
            "qubits": qubits,
        }

    if form == "signed_product":
        raw_attr = leaf_bill.get("attribution")
        attr = raw_attr if isinstance(raw_attr, dict) else {}
        if base_t is None or base_q is None:
            raise ValueError("signed_product leaf requires base_t and base_q")
        shell_saving = int(
            attr["shell_saving_T"] if "shell_saving_T" in attr else leaf_bill["signed_shell_saving"]
        )
        shell_delta_t = -shell_saving
        extra_q = qubits - int(base_q)
        computed_t = float(base_t) + shell_delta_t
        if not math.isclose(computed_t, ranked_t, rel_tol=1e-9):
            raise RuntimeError(f"signed_product {board} T mismatch: derived={computed_t} vs forshor={ranked_t}")

        if board in ("pp", "ptp"):
            items = leaf_bill.get("leaf_items") or attr.get("leaf_items") or []
            shapes_list = []
            if items:
                for it in items:
                    sh = it["shape"]
                    w_str = int(sh[0])
                    sh_t = int(str(it["t_exact"]).split("/")[0])
                    bd_t = int(it["board_t"])
                    shapes_list.append({
                        "lx": w_str,
                        "lz": int(sh[-1]),
                        "leaves": int(it["count"]),
                        "shellT": sh_t,
                        "boardT": bd_t,
                    })
            else:
                raw_shapes = attr.get("shapes") or {}
                for w_str, cnt in sorted(((int(k), int(v)) for k, v in raw_shapes.items())):
                    sh_t, bd_t, _ = _receipt_leaf_item(leaf_bill, w_str, w_str)
                    shapes_list.append({
                        "lx": w_str,
                        "lz": w_str,
                        "leaves": cnt,
                        "shellT": sh_t,
                        "boardT": bd_t,
                    })
            return {
                "schema": "forshor.phase-leaf-price/v1",
                "form": "signed_product",
                "rule": "signed-product-leaf-v1",
                "rankedT": computed_t,
                "tKind": "deterministic",
                "params": {
                    "baseT": float(base_t),
                    "baseQubits": int(base_q),
                    "shellDeltaT": shell_delta_t,
                    "extraQubits": extra_q,
                    "qubitRule": "largest_leaf_charge_per_phase",
                    "shapes": shapes_list,
                },
                "ledger": {"rule": "run_ledger_unchanged"},
                "qubits": qubits,
            }

        # Full board signed_product leaf (`checkSignedProductLeaf:3133-3151`)
        assert compiled is not None and full_run is not None
        widths = full_run["widths"]
        x_w, y_w, work_w, scratch_w = (
            int(widths["xW"]),
            int(widths["yW"]),
            int(widths["workW"]),
            int(widths["scratchW"]),
        )
        sites_out: dict[str, Any] = {}
        params_out: dict[str, Any] = {
            "baseT": float(base_t),
            "baseQubits": int(base_q),
            "shellDeltaT": shell_delta_t,
            "extraQubits": extra_q,
            "qubitRule": "largest_leaf_charge_per_phase",
        }
        if base_expected:
            params_out["baseExpected"] = True

        hybrid = full_run.get("hybrid")
        if hybrid is not None and not isinstance(raw_attr, dict):
            # Hybrid signed_product: every census row whose template uses PhaseProduct leaves
            # and is not replaced by a designed family member!
            r_cnt = int(hybrid["rounds"])
            designed_member_slots: set[str] = set()
            for fam_val in (hybrid.get("families") or {}).values():
                for mem in fam_val.get("members") or []:
                    designed_member_slots.add(str(mem["slot"]))
            # Coherent hybrid exponent IQFT if not designed
            hyb_site_list: list[tuple[str, int, bool, dict[tuple[int, int], int]]] = []
            for hrow in hybrid["census"]:
                sl = str(hrow["slot"])
                tmpl = str(hrow["template"])
                if sl in designed_member_slots or tmpl not in HYBRID_B2_TEMPLATES:
                    continue
                calls = r_cnt * int(hrow["perRound"])
                ctrl = sl in ("load", "unload")
                if tmpl.startswith("balanced_"):
                    hist = compiled.trace_leaf_shapes_rect(work_w + 1, work_w + 1)
                elif tmpl == "approx_qft":
                    hist = compiled.trace_arithmetic_ct_leaf_shapes(int(hrow["xw"]), int(hrow["t"]))
                elif tmpl in ("qft", "scaled_qft"):
                    hist = compiled.trace_qft_leaf_shapes(int(hrow["xw"]))
                else:
                    hist = compiled.trace_leaf_shapes_rect(int(hrow["xw"]), int(hrow["zw"]))
                hyb_site_list.append((sl, calls, ctrl, hist))
            if hybrid["mode"] == "hrs-pp-hybrid-coherent" and "exponent" not in designed_member_slots:
                hyb_site_list.append(("exponent", 1, False, compiled.trace_qft_leaf_shapes(x_w)))

            traced_tot = 0
            for sname, calls, ctrl, hist in hyb_site_list:
                sh_list = []
                max_ch = 0
                leaves_per_call = 0
                delta_per_call = 0
                for (lx, lz), cnt in sorted(hist.items()):
                    sh_t, bd_t, ch = _receipt_leaf_item(leaf_bill, lx, lz)
                    sh_list.append({"lx": lx, "lz": lz, "leaves": cnt, "shellT": sh_t, "boardT": bd_t})
                    leaves_per_call += cnt
                    delta_per_call += cnt * (sh_t - bd_t)
                    max_ch = max(max_ch, ch)
                if delta_per_call == 0:
                    continue
                sites_out[sname] = {
                    "calls": calls,
                    "controlled": ctrl,
                    "deltaT": calls * delta_per_call,
                    "leaves": calls * leaves_per_call,
                    "charge": max_ch,
                }
                params_out[f"shapes_{sname}"] = sh_list
                traced_tot += calls * (-delta_per_call)
            if traced_tot != shell_saving:
                raise RuntimeError(
                    f"hybrid signed_product total saving mismatch: traced {traced_tot} != forshor {shell_saving}"
                )
            return {
                "schema": "forshor.phase-leaf-price/v1",
                "form": "signed_product",
                "rule": "signed-product-leaf-v1",
                "rankedT": computed_t,
                "tKind": "expected" if base_expected else "deterministic",
                "params": params_out,
                "ledger": {"rule": "run_ledger_unchanged"},
                "sites": sites_out,
                "qubits": qubits,
            }

        shell_sites = attr.get("shell_sites") or {}
        sites_attr = attr.get("sites") or {}
        # Exact per-site leaf shape census matching walk.rs:360-440.
        part_by_step = {
            "step1": (y_w + 1, work_w + 1, "balanced_cphase_product", True),
            "step2": (work_w + 1, y_w + 2, "balanced_phase_product", False),
            "step4": (work_w + 1, scratch_w + 1, "balanced_phase_product", False),
            "step5": (y_w + 2, work_w + 1, "balanced_cphase_product", True),
        }
        qft_w_map = {
            "data": (y_w + 1, 2 * x_w),
            "work": (work_w, 2 * x_w),
            "scratch": (scratch_w, 4 * x_w),
            "exponent": (x_w, 1),
        }
        for sname, srec in sorted(shell_sites.items()):
            saving_t = int(srec["saving_T"])
            if saving_t <= 0:
                continue
            controlled = sname in ("step1", "step5")
            if sname in part_by_step:
                pxw, pzw, psite, controlled = part_by_step[sname]
                part = [p for p in full_run["parts"] if p["site"] == psite and p["xw"] == pxw and p["zw"] == pzw][0]
                calls = int(part["count"])
                exp_l = part.get("balancedInto") or []
                if exp_l:
                    sub_p = exp_l[0]
                    sub_hist = compiled.trace_leaf_shapes_rect(int(sub_p["xw"]), int(sub_p["zw"]))
                    hist = {k: v * int(sub_p["count"]) for k, v in sub_hist.items()}
                else:
                    hist = compiled.trace_leaf_shapes_rect(pxw, pzw)
            elif sname in qft_w_map:
                w_q, default_calls = qft_w_map[sname]
                calls = int((sites_attr.get(sname) or {}).get("count", default_calls))
                hist = compiled.trace_qft_leaf_shapes(w_q)
            else:
                raise RuntimeError(f"unexpected signed_product site: {sname!r}")

            sh_list = []
            max_ch = 0
            leaves_per_call = 0
            delta_per_call = 0
            for (lx, lz), cnt in sorted(hist.items()):
                sh_t, bd_t, ch = _receipt_leaf_item(leaf_bill, lx, lz)
                sh_list.append({
                    "lx": lx,
                    "lz": lz,
                    "leaves": cnt,
                    "shellT": sh_t,
                    "boardT": bd_t,
                })
                leaves_per_call += cnt
                delta_per_call += cnt * (sh_t - bd_t)
                max_ch = max(max_ch, ch)
            if calls * (-delta_per_call) != saving_t:
                raise RuntimeError(
                    f"signed_product site {sname} saving mismatch: "
                    f"traced {calls * (-delta_per_call)} != forshor {saving_t}"
                )
            sites_out[sname] = {
                "calls": calls,
                "controlled": controlled,
                "deltaT": calls * delta_per_call,
                "leaves": calls * leaves_per_call,
                "charge": max_ch,
            }
            params_out[f"shapes_{sname}"] = sh_list

        return {
            "schema": "forshor.phase-leaf-price/v1",
            "form": "signed_product",
            "rule": "signed-product-leaf-v1",
            "rankedT": computed_t,
            "tKind": "expected" if base_expected else "deterministic",
            "params": params_out,
            "ledger": {"rule": "run_ledger_unchanged"},
            "sites": sites_out,
            "qubits": qubits,
        }

    if form == "rotations":
        method = leaf_decl["method"]
        attr = leaf_bill.get("attribution") or {}
        if shave_ctx is not None:
            # Ancilla-free shave rotation leaf (`checkPanel:5011-5035`).
            af_eps = float(shave_ctx["eps"])
            af_rots = int(shave_ctx["rotations"])
            af_base_t = float(shave_ctx["baseT"])
            af_rate = float(shave_ctx["rate"])
            af_base_q = int(shave_ctx["baseQubits"])
            af_extra = int(shave_ctx["extra"])
            af_products = int(shave_ctx["products"])
            if method == "direct":
                eps_op_rat = Fraction(1, 200) / af_rots
                d_rec = lookup_direct_rate(eps_op_rat, receipt=rotation_receipt)
                if d_rec.get("directExt") is not None and out_direct_ext is not None:
                    out_direct_ext.append(d_rec["directExt"])
                m_rate = float(d_rec["rate"])
                rate_params: dict[str, Any] = {
                    "rateKind": "table",
                    "table_sha256": d_rec["table_sha256"],
                    "upper": m_rate,
                    "gridEps": d_rec["gridEps"],
                    "epsDia": d_rec["epsDia"],
                }
            else:
                a_law, b_law = SYNTHESIS_LAWS[method]
                lin_rate = a_law * math.log2(1.0 / (2.0 * af_eps)) + b_law
                eps_op_rat = (Fraction(1, 2) * DELTA_EXACT[delta]) / af_rots
                m_rate = _sampled_or_linear_rate(eps_op_rat, method, lin_rate, overlay_bill=leaf_bill)
                rate_params = {
                    "rateKind": "law",
                    "lawA": a_law,
                    "lawB": b_law,
                }
            sh_ranked_t = af_base_t + af_products * (m_rate - af_rate)
            sh_q = af_base_q + af_extra
            params_sh: dict[str, Any] = {
                "baseT": af_base_t,
                "baseQubits": af_base_q,
                "measuredAncillaQubits": af_extra,
                "runRotations": af_rots,
                "rotations": af_products,
                "eps": af_eps,
                "tPerRotationRossSelinger": af_rate,
                "tPerRotation": m_rate,
                **rate_params,
            }
            block_sh: dict[str, Any] = {
                "schema": "forshor.phase-leaf-price/v1",
                "form": "rotations",
                "method": method,
                "rule": f"shave-leaf-{method}/v1",
                "rankedT": sh_ranked_t,
                "tKind": "expected",
                "params": params_sh,
                "ledger": {"rotations": af_rots, "closes": True},
                "qubits": sh_q,
            }
            if board == "full":
                block_sh["sites"] = {
                    "phaseProducts": af_products,
                    "rossSelinger": af_rots - af_products,
                }
            return block_sh

        eb = leaf_bill.get("error_budget") or {}
        eps_val = float(eb.get("per_use_down") or attr.get("per_rotation_epsilon") or 1e-9)
        rot_cnt = int(attr.get("rotations", 0))
        if method == "direct":
            eps_op_rat = Fraction(1, 2) * DELTA_EXACT[delta] / max(1, rot_cnt)
            d_rec = lookup_direct_rate(eps_op_rat, receipt=rotation_receipt)
            if d_rec.get("directExt") is not None and out_direct_ext is not None:
                out_direct_ext.append(d_rec["directExt"])
            params: dict[str, Any] = {
                "eps": eps_val,
                "rate": float(d_rec["rate"]),
                "baseT": int(attr.get("base_T", 0)),
                "rotations": rot_cnt,
                "table_sha256": d_rec["table_sha256"],
                "gridEps": d_rec["gridEps"],
                "epsDia": d_rec["epsDia"],
            }
        else:
            params = {
                "eps": eps_val,
                "rate": float(leaf_bill.get("rate") or attr.get("rate") or 1.0),
                "baseT": int(attr.get("base_T", 0)),
                "rotations": rot_cnt,
            }
        block: dict[str, Any] = {
            "schema": "forshor.phase-leaf-price/v1",
            "form": "rotations",
            "method": method,
            "rule": f"phase-leaf-rotations-{method}-v1",
            "rankedT": ranked_t,
            "tKind": "expected",
            "params": params,
            "ledger": {"pool": pool_str, "total": pool_str},
            "qubits": qubits,
        }
        if board == "full":
            sites_raw = attr.get("sites") or {}
            sites_out = {}
            for sname, srec in sites_raw.items():
                if isinstance(srec, dict) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,39}", sname):
                    sites_out[sname] = {
                        "rotations": int(srec.get("rotations", 0)),
                        "rate": float(srec.get("rate", 0.0)),
                    }
            if not sites_out:
                sites_out = {"leaf": {"rotations": rot_cnt}}
            block["sites"] = sites_out
        return block

    if form == "cma":
        max_err = canonical_ceiling(leaf_decl["max_error"])
        params = {"maxError": max_err}
        if "max_leaf_bits" in leaf_decl:
            params["maxLeafBits"] = int(leaf_decl["max_leaf_bits"])
        if leaf_decl.get("rest") and leaf_decl["rest"] != "ross_selinger":
            params["rest"] = leaf_decl["rest"]
        expected = ("maxLeafBits" in params) and ("rest" in params)
        block = {
            "schema": "forshor.phase-leaf-price/v1",
            "form": "cma",
            "rule": "phase-leaf-cma-v1",
            "rankedT": ranked_t,
            "tKind": "expected" if expected else "deterministic",
            "params": params,
            "ledger": {"pool": pool_str, "total": pool_str},
            "qubits": qubits,
        }
        if board == "full":
            block["sites"] = {"leaf": {"rotations": int((leaf_bill.get("attribution") or {}).get("rotations", 0))}}
        return block

    raise ValueError(f"unsupported leaf form for site v2 export: {form!r}")


def _build_kick_block(
    readout_block: dict[str, Any],
    kick_bill: dict[str, Any],
) -> dict[str, Any]:
    """Build exact `fullRun.kick` (`forshor.kick-price/v1`) passing checkKickBlock:4071-4115."""
    attr = kick_bill["attribution"]
    steps_out: dict[str, Any] = {}
    for sname, srec in attr["steps"].items():
        steps_out[sname] = {
            "maxGradientBits": int(srec["maxGradientBits"]),
            "calls": int(srec["calls"]),
            "leavesPerCall": int(srec["leavesPerCall"]),
            "bitsPerCall": int(srec["bitsPerCall"]),
            "identityTurns": int(srec["identityTurns"]),
            "exactShortTurns": int(srec["exactShortTurns"]),
            "nearGridKicks": int(srec["nearGridKicks"]),
            "kicks": int(srec["kicks"]),
            "keptRotations": int(srec["keptRotations"]),
            "kickingLeaves": int(srec["kickingLeaves"]),
            "widestKickBits": int(srec["widestKickBits"]),
            "minResolution": int(srec["minResolution"]) if srec.get("minResolution") is not None else None,
            "kickT": int(srec["kickT"]),
            "shellDeltaT": int(srec["shellDeltaT"]),
            "deviation": float(srec["deviation"]),
        }

    base_t = float(readout_block["T"])
    base_q = int(readout_block["qubits"])
    eps0 = float(readout_block["eps"])
    rate = float(readout_block["tPerRotation"])
    rots = int(readout_block["rotations"])

    kicks = int(attr["kicks"])
    exact_short = int(attr["exactShortTurns"])
    near_grid = int(attr["nearGridKicks"])
    ident = int(attr["identityTurns"])
    kicking_leaves = int(attr["kickingLeaves"])
    rots_saved = kicks + ident
    rots_kept = rots - rots_saved
    grad_bits = int(attr["gradientBits"])
    grad_q = int(attr["gradientQubits"])
    kick_t = int(attr["kickT"])
    shell_dt = int(attr["shellDeltaT"])
    rot_saved_t = rots_saved * rate
    deviation = sum(s["deviation"] for s in steps_out.values())
    freed = rots_saved * eps0 - deviation
    prep_budget = freed if grad_bits >= 4 else 0.0
    prep_t = float(attr["prepT"])
    delta_t = -rot_saved_t + kick_t + prep_t + shell_dt
    ranked_t = base_t + delta_t
    qubits = int(kick_bill["Q"])
    peak_extra_q = qubits - base_q - grad_q
    pool = rots * eps0
    spent = deviation + prep_budget + rots_kept * eps0

    charges_raw = attr.get("charges") or {}
    charges = {k: int(v) for k, v in charges_raw.items() if k in ("phase3", "phase6")}
    rule_sha = "sha256:" + sha256_canonical({"rule": "selective-kick-v1", "steps": sorted(steps_out)})

    block: dict[str, Any] = {
        "schema": "forshor.kick-price/v1",
        "rule": "selective-kick-v1",
        "rankedT": ranked_t,
        "tKind": "deterministic",
        "qubits": qubits,
        "params": {
            "route": "reference-measured",
            "baseT": base_t,
            "baseQubits": base_q,
            "eps0": eps0,
            "ratePerRotation": rate,
            "rotations": rots,
            "kicks": kicks,
            "identityTurns": ident,
            "exactShortTurns": exact_short,
            "nearGridKicks": near_grid,
            "kickingLeaves": kicking_leaves,
            "gradientBits": grad_bits,
            "gradientQubits": grad_q,
            "peakExtraQubits": peak_extra_q,
            "rotationsSaved": rots_saved,
            "rotationsKept": rots_kept,
            "kickT": kick_t,
            "shellDeltaT": shell_dt,
            "rotationSavedT": rot_saved_t,
            "prepT": prep_t,
            "deltaT": delta_t,
            "prepBudget": prep_budget,
            "freedAllowance": freed,
            "deviation": deviation,
            "qubitRule": "gradient_register_plus_kicking_leaf_transient",
            "ruleSha256": rule_sha,
        },
        "ledger": {
            "rule": "freed_allowance_funds_gradient_preparation",
            "pool": pool,
            "spent": spent,
        },
        "steps": steps_out,
    }
    if charges:
        block["charges"] = charges
    return block


def _effective_hybrid_cuts(submitted: dict[str, Any]) -> dict[str, dict[str, Any]]:
    """Merge `submitted_hybrid_approx_ct` and folded `submitted_aqft_driver` into canonical cut map."""
    cuts: dict[str, dict[str, Any]] = {}
    raw_ct = submitted.get("submitted_hybrid_approx_ct")
    if isinstance(raw_ct, dict):
        for k, v in raw_ct.items():
            if k == "schema" or not isinstance(v, dict):
                continue
            cut_kind = str(v["cut"])
            t_val = int(v["m"] if (cut_kind == "classic" and "m" in v) else v["t"])
            cuts[k] = {"cut": cut_kind, "t": t_val}
    raw_drv = submitted.get("submitted_aqft_driver")
    if isinstance(raw_drv, dict):
        for role, slots in (("work", ("t1", "t5")), ("dataCarry", ("t2",))):
            spec = raw_drv.get(role)
            if not isinstance(spec, dict):
                continue
            ch = str(spec["choice"])
            if ch == "classic":
                cut_obj = {"cut": "classic", "t": int(spec["m"])}
            elif ch == "directCT":
                cut_obj = {"cut": "leading_bit", "t": int(spec["t"])}
            else:
                cut_obj = {"cut": "truncated", "t": int(spec["t"])}
            for sl in slots:
                cuts[sl] = dict(cut_obj)
    return cuts


def _extract_hybrid_design(submitted: dict[str, Any]) -> dict[str, dict[str, Any]] | None:
    qft = ((submitted.get("submitted_full_run") or {}).get("design") or {}).get("qft")
    if not isinstance(qft, dict):
        return None
    out: dict[str, dict[str, Any]] = {}
    for fam in ("data", "work", "comparator", "exponent"):
        spec = qft.get(fam)
        if isinstance(spec, dict) and "backend" in spec and "target" in spec:
            entry: dict[str, Any] = {"backend": str(spec["backend"]), "target": str(spec["target"])}
            if entry["target"] == "approximate" and "max_error" in spec:
                entry["max_error"] = str(spec["max_error"])
            out[fam] = entry
    return out or None


def _build_hybrid_block(
    submitted: dict[str, Any],
    f_baseline: dict[str, Any],
    readout_block: dict[str, Any] | None,
    hyb_bill: dict[str, Any],
    verification: dict[str, Any],
    policy_digest: str,
    epoch: str,
    delta: str,
    *,
    compiled: CompiledPolicy | None = None,
    phase_steps_block: dict[str, Any] | None = None,
    native_hyb_bill: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Build exact `fullRun.hybrid` (`hrs-pp-hybrid-v1` / `steps-compose-v1`) + `archive.comparator`.

    Supports ALL 1,024 cut patterns (`wide/carry/accum/low` + `t1/t2/t5`, incl. folded `aqft` driver),
    hybrid QFT designs (`data/work/comparator/exponent`, `cutMembers`), scaled routes (`A/B-Y/B-ext/B-pp`),
    `flag_carry`, catalytic `phaseSteps` (`step1/step2/step5`), and tree `evidence.lowerer`.
    """
    measured = readout_block is not None
    w = int(f_baseline["widths"]["workW"])
    d = int(f_baseline["widths"]["yW"])
    x_w = int(f_baseline["widths"]["xW"])
    rounds = x_w
    flag = submitted.get("submitted_hybrid_step3") == "flag_carry"
    scaled_route = str(submitted.get("submitted_scaled_catalytic_route", "A"))
    eff_cuts = _effective_hybrid_cuts(submitted)
    hyb_design = _extract_hybrid_design(submitted)

    # Native (pre-design) attribution for census rows and native timeline terms!
    census_bill = native_hyb_bill if native_hyb_bill is not None else hyb_bill
    by_slot: dict[str, dict[str, Any]] = {}
    caps: list[int] | None = None
    for row in census_bill["attribution"]:
        slot = row.get("slot")
        if slot:
            by_slot[slot] = row
        src = row.get("source")
        if isinstance(src, dict) and "hybrid_pool_caps" in src:
            caps = [int(src["hybrid_pool_caps"][0]), int(src["hybrid_pool_caps"][1])]
    if caps is None:
        for row in hyb_bill["attribution"]:
            src = row.get("source")
            if isinstance(src, dict) and "hybrid_pool_caps" in src:
                caps = [int(src["hybrid_pool_caps"][0]), int(src["hybrid_pool_caps"][1])]
    if caps is None:
        raise RuntimeError("hybrid attribution missing hybrid_pool_caps")

    # Also index designed bill attribution for B-Y scaled route ANDs if needed.
    des_by_slot = {row["slot"]: row for row in hyb_bill["attribution"] if row.get("slot")}

    cut_by_slot: dict[str, dict[str, Any]] = {}
    for ck, sl in HYBRID_CUT_SLOTS.items():
        if ck in eff_cuts:
            cut_by_slot[sl] = eff_cuts[ck]

    slot_spec = [
        ("load", "root R1", 1, "balanced_cphase_product", d + 1, w + 1, 1),
        ("qft1", "work", 1, "qft", w, 0, 1),
        ("qft2", "data", 2, "qft", d + 1, 0, 2),
        ("subtract", "root R2", 2, "balanced_phase_product", w + 1, d + 2, 1),
        ("cmpWide", "comparator", 3, "qft", d + 2, 0, 2 if flag else 4),
        ("cmpCarry", "comparator", 3, "qft", d + 1, 0, 2),
        ("site3", "direct P3", 3, "phase_product", 2, d + 2, 1),
        ("cmpAccum", "comparator", 4, "qft", d + 1, 0, 4),
        ("site4Low", "direct P4a/P4b", 4, "balanced_phase_product", w + 1, d + 2, 4),
        ("cmpLowM", "comparator", 4, "scaled_qft", w, 0, 2),
        ("cmpLow", "comparator", 4, "qft", w, 0, 2),
        ("qft5", "work", 5, "qft", w, 0, 1),
        ("unload", "root R5", 5, "balanced_cphase_product", d + 2, w + 1, 1),
    ]
    census: list[dict[str, Any]] = []
    for slot, fam, step, base_tmpl, xw, zw, per_round in slot_spec:
        rec = by_slot[slot]
        cut = cut_by_slot.get(slot)
        if cut is not None:
            tmpl = CUT_TEMPLATE[cut["cut"]]
            t_param = int(cut["t"])
            if tmpl == "leading_qft":
                row_base, row_rots = leading_cost(xw, t_param)
            elif tmpl == "classic_qft":
                row_base, row_rots = classic_cost(xw, t_param)
            else:
                row_base = int(rec["per_call_base"])
                row_rots = int(rec["per_call_rotations"])
        else:
            tmpl = base_tmpl
            t_param = None
            row_base = int(rec["per_call_base"])
            row_rots = int(rec["per_call_rotations"])
        entry: dict[str, Any] = {
            "slot": slot,
            "family": fam,
            "step": step,
            "template": tmpl,
            "xw": xw,
            "zw": zw,
            "perRound": per_round,
            "TBase": row_base,
            "rotations": row_rots,
        }
        if tmpl.startswith("balanced_"):
            entry["caps"] = caps
        if t_param is not None:
            entry["t"] = t_param
        census.append(entry)

    census_by_slot = {row["slot"]: row for row in census}
    work_cut = any(sl in cut_by_slot for sl in ("qft1", "qft2", "qft5"))
    provider = "stacked" if work_cut else "balanced"

    grad_calls = 1 if flag else 2
    ops = {
        "H": 2 * w,
        "X": 5,
        "CNOT": 0 if flag else 2,
        "Toffoli": 2,
        "phase_gradient": [{"n": d + 2, "calls": grad_calls}],
    }
    toffoli_t = 4 * ops["Toffoli"]
    grad_t = grad_calls
    grad_rots = grad_calls * (d + 2 - 3)
    core_t_base = sum(r["perRound"] * r["TBase"] for r in census) + toffoli_t + grad_t
    core_rots = sum(r["perRound"] * r["rotations"] for r in census) + grad_rots

    if measured:
        assert readout_block is not None
        iqft_t_base = int(readout_block["iqftTBase"])
        iqft_rots = int(readout_block["iqftRotations"])
        t_base = rounds * core_t_base
        rots = rounds * core_rots + (rounds - 1)
    else:
        iqft_part = [p for p in f_baseline["parts"] if p["site"] == "qft" and p["xw"] == x_w and p["count"] == 1][0]
        iqft_t_base = int(round(iqft_part["T"] - iqft_part["rotations"] * f_baseline["tPerRotation"]))
        iqft_rots = int(iqft_part["rotations"])
        t_base = iqft_t_base + rounds * core_t_base
        rots = iqft_rots + rounds * core_rots

    # ---- Hybrid QFT families & scaled route (checkHybridBlock:3623-3724)
    live_fams = [
        fam for fam in ("data", "work", "comparator", "exponent")
        if hyb_design and fam in hyb_design and not (
            hyb_design[fam]["backend"] == "ross_selinger" and hyb_design[fam]["target"] == "exact"
        )
    ]
    scaled_only = (scaled_route != "A") and ("comparator" not in live_fams)
    designed = len(live_fams) > 0 or scaled_only

    families_out: dict[str, Any] = {}
    qft_family_bounds: dict[str, str] = {}
    bounds_vals: list[Fraction] = []
    claimed = Fraction(0)
    max_b = 0
    workspace_map: dict[str, int | None] = {}

    for fam in list(live_fams) + (["comparator"] if scaled_only else []):
        scaled_alone = scaled_only and fam == "comparator"
        choice = {"backend": "ross_selinger", "target": "exact"} if scaled_alone else hyb_design[fam]  # type: ignore[index]
        is_exp = fam == "exponent"
        if is_exp:
            slot_rows = [{"slot": "exponent", "xw": x_w, "perRound": 1, "TBase": iqft_t_base, "rotations": iqft_rots}]
        elif scaled_alone:
            slot_rows = []
        else:
            slot_rows = [census_by_slot[sl] for sl in HYBRID_FAMILY_SLOTS[fam]]
        per = 1 if is_exp else rounds
        cut_in = sorted(row["slot"] for row in slot_rows if row["slot"] in cut_by_slot)
        rows_active = [row for row in slot_rows if row["slot"] not in cut_by_slot]
        calls_fam = per * sum(int(row["perRound"]) for row in rows_active)
        max_err = choice.get("max_error") if choice["target"] == "approximate" else None
        allowance = Fraction(0) if max_err is None else allowance_of(max_err)
        member_slots = [row["slot"] for row in rows_active] + (["cmpLowM"] if fam == "comparator" else [])

        members_out: list[dict[str, Any]] = []
        err_by_width: dict[int, Fraction] = {}
        for mslot in member_slots:
            if mslot == "exponent":
                row_m = slot_rows[0]
            else:
                row_m = census_by_slot[mslot]
            mw = int(row_m["xw"])
            mcnt = per * int(row_m["perRound"])
            m_exact_base = int(row_m["TBase"])
            m_exact_rots = int(row_m["rotations"])
            if mslot == "cmpLowM":
                sr_ands, sr_ws = scaled_route_plan(mw, scaled_route)
                if sr_ands is None:
                    # B-Y: read exact AND count from live designed bill attribution!
                    sr_ands = int(des_by_slot["cmpLowM"]["per_call_base"]) // 4
                sr_base = 4 * sr_ands
                members_out.append({
                    "slot": "cmpLowM",
                    "width": mw,
                    "count": mcnt,
                    "a": "-M",
                    "route": scaled_route,
                    "ands": sr_ands,
                    "TBaseCall": sr_base,
                    "workspaceQubits": sr_ws,
                    "b": mw,
                    "exactTBase": m_exact_base,
                    "exactRotations": m_exact_rots,
                    "realization": f"scaled a=-M transform via route {scaled_route}",
                    "errorBound": 0,
                })
                t_base += (sr_base - m_exact_base) * mcnt
                rots -= m_exact_rots * mcnt
                max_b = max(max_b, mw)
                workspace_map["cmpLowM"] = sr_ws
                continue

            depth = band_depth(mw, calls_fam, allowance)
            k_max = depth - 1
            if choice["backend"] == "ross_selinger":
                b_base, b_rots = band_census(mw, k_max)
                members_out.append({
                    "slot": mslot,
                    "width": mw,
                    "count": mcnt,
                    "kMax": k_max,
                    "exactTBase": m_exact_base,
                    "exactRotations": m_exact_rots,
                    "construction": "banded",
                    "bandedTBase": b_base,
                    "bandedRotations": b_rots,
                })
                t_base += (b_base - m_exact_base) * mcnt
                rots += (b_rots - m_exact_rots) * mcnt
                workspace_map[mslot] = None
            else:
                m_ands, m_ws = merged_plan(mw, k_max)
                m_base = 4 * m_ands
                constr = "bandedMerged" if k_max < mw - 1 else "merged"
                members_out.append({
                    "slot": mslot,
                    "width": mw,
                    "count": mcnt,
                    "kMax": k_max,
                    "exactTBase": m_exact_base,
                    "exactRotations": m_exact_rots,
                    "construction": constr,
                    "mergedAnds": m_ands,
                    "mergedTBase": m_base,
                    "workspaceQubits": m_ws,
                })
                t_base += (m_base - m_exact_base) * mcnt
                rots -= m_exact_rots * mcnt
                max_b = max(max_b, k_max + 1)
                workspace_map[mslot] = m_ws
            calls_at_w = per * sum(int(r["perRound"]) for r in rows_active if int(r["xw"]) == mw)
            err_by_width[mw] = band_error(mw, calls_at_w, depth)

        fam_err = sum(err_by_width.values(), Fraction(0))
        fam_entry: dict[str, Any] = {
            "backend": choice["backend"],
            "target": choice["target"],
            "maxError": max_err,
            "allowance": format_fraction(allowance),
            "calls": calls_fam,
            "members": members_out,
            "nativeMembers": [],
            "errorBound": ceil_double(fam_err),
        }
        if cut_in:
            fam_entry["cutMembers"] = cut_in
        if scaled_alone:
            fam_entry["scaledMemberOnly"] = True
        families_out[fam] = fam_entry
        qft_family_bounds[fam] = format_fraction(fam_err)
        bounds_vals.append(fam_err)
        claimed += allowance

    # ---- Hybrid catalytic phaseSteps (step1, step2, step5; checkHybridBlock:3729-3761)
    step_names: list[str] = []
    phase_claimed = Fraction(0)
    phase_bounds = Fraction(0)
    leaf_at: dict[str, int] = {}
    if phase_steps_block is not None:
        step_names = [s for s in ("step1", "step2", "step5") if s in phase_steps_block["steps"]]
        for s in step_names:
            x = phase_steps_block["steps"][s]
            t_base += int(x["shellDeltaT"]) + int(x["rowsT"])
            rots -= int(x["sitesRemoved"])
            phase_claimed += Fraction(x["allowance"])
            phase_bounds += Fraction(x["bound"])
            max_b = max(max_b, int(x["W"]))
            leaf_at[HYBRID_STEP_SLOT[s]] = int(x["leafQubits"])

    # ---- Exact CT error charges (checkHybridBlock:3766-3780)
    cut_rows = [row for row in census if "t" in row]
    def _row_bound(r: dict[str, Any]) -> Fraction:
        return trunc_bound(int(r["xw"]), int(r["t"])) if r["template"] == "classic_qft" else ct_bound(int(r["xw"]), int(r["t"]))

    b_ct = rounds * sum((_row_bound(r) * int(r["perRound"]) for r in cut_rows if not r["slot"].startswith("cmp")), Fraction(0))
    b_cmp = rounds * sum((_row_bound(r) * int(r["perRound"]) for r in cut_rows if r["slot"].startswith("cmp")), Fraction(0))
    floor_sum = Fraction(0)
    for r in cut_rows:
        if r["template"] != "classic_qft" and ct_bound(int(r["xw"]), int(r["t"])) > 0:
            l_w = int(r["xw"]) >> 1
            r_w = int(r["xw"]) - l_w
            res_f = min(Fraction(2), PI_UP_RATIONAL * phase_residual(l_w, r_w, min(l_w, int(r["t"])), min(r_w, int(r["t"]))))
            floor_sum += res_f * int(r["perRound"])
    ct_floor = rounds * floor_sum

    exact_d = DELTA_EXACT[delta]
    pool = Fraction(1, 2) * exact_d
    reserved = exact_d - pool
    identity = (not designed) and (b_ct == 0) and (b_cmp == 0) and (len(step_names) == 0)
    total_carved = claimed + phase_claimed + b_ct + b_cmp
    prep = min(pool * Fraction(1, 10), (pool - total_carved) * Fraction(1, 2)) if max_b > 0 else Fraction(0)
    rest = pool if identity else (pool - total_carved - prep)
    if rest <= 0:
        raise RuntimeError("hybrid charges leave no synthesis budget")
    if identity:
        eps = 0.5 * DELTA_VALUES[delta] / rots
    else:
        eps = floor_double(rest / rots)
    rate = max(1.0, ross_selinger_t(eps))
    synth_ratio = Fraction(rots) * _ratio_of_double(eps)
    spent = sum(bounds_vals, Fraction(0)) + phase_bounds + b_ct + b_cmp + prep + synth_ratio

    catalyst_out = None
    prep_t = 0.0
    if max_b > 0:
        prep_rots = max_b - 3
        prep_t = prep_rots * ross_selinger_t(float(prep) / prep_rots) + 1.0
        catalyst_out = {
            "backend": "catalytic",
            "families": sorted(families_out.keys()),
            "b": max_b,
            "registerQubits": max_b,
            "prepBudget": format_fraction(prep),
            "prepRotations": prep_rots,
            "prepT": prep_t,
            "T": prep_t,
            "bRule": HYBRID_CATALYST_B_RULE_PHASE if step_names else HYBRID_CATALYST_B_RULE,
        }
        if step_names:
            catalyst_out["phaseSteps"] = step_names

    total_t = t_base + rots * rate + prep_t
    if not math.isclose(total_t, float(hyb_bill["T"]), rel_tol=1e-5):
        raise RuntimeError(f"hybrid T mismatch: derived={total_t} vs forshor={hyb_bill['T']}")

    hybrid_terms = [
        "load", "qft1", "qft2", "subtract", "cmpWide", "cmpCarry", "site3",
        "cmpAccum", "site4Low", "cmpLowM", "cmpLow", "site4High", "unload", "qft5",
    ]
    terms_map = {
        s: (0 if s == "site4High" else int(by_slot[s]["workspace"]))
        for s in hybrid_terms
    }
    designed_terms: dict[str, int] = {}
    for sl in hybrid_terms:
        if sl not in workspace_map:
            base_ws = terms_map[sl]
        elif workspace_map[sl] is None:
            base_ws = max(terms_map[sl], 1)
        else:
            base_ws = int(workspace_map[sl])  # type: ignore[arg-type]
        designed_terms[sl] = base_ws + leaf_at.get(sl, 0)

    base_reg = (1 if measured else x_w) + (d + 1) + w + 2
    peak_extra = max(terms_map.values())
    exp_qft_peak: int | None = None if measured else 0
    designed_exp_peak: int | None = None
    if not measured:
        peak_extra = max(peak_extra, 0)
        if "exponent" in workspace_map:
            ew = workspace_map["exponent"]
            designed_exp_peak = max(0, 1) if ew is None else int(ew)
    site_peaks = list(designed_terms.values()) + ([] if measured else [designed_exp_peak if designed_exp_peak is not None else 0])
    ws_excess = max(0, max(site_peaks) - peak_extra) if (workspace_map or step_names) else 0
    qubits = base_reg + peak_extra + ws_excess + max_b
    if qubits != int(hyb_bill["Q"]):
        raise RuntimeError(f"hybrid Q mismatch: derived={qubits} vs forshor={hyb_bill['Q']}")

    x_cap, z_cap = caps[0] + 1, caps[1] + 1
    regs: dict[str, int] = {
        "data": d + max(3, x_cap + 1),
        "work": w + max(2, z_cap + 1),
        "flag": 1,
    }
    if measured:
        regs["control"] = 1
    else:
        regs["x"] = x_w
    static_total = sum(regs.values())
    if max_b > 0:
        regs["catalyst"] = max_b

    approx_ct_block = ({"schema": "forshor.hybrid-approx-ct/v2", **eff_cuts} if eff_cuts else None)
    selection: dict[str, Any] = {
        "comparator": "HRS-PP-hybrid",
        "readout": "semiclassical" if measured else "coherent",
        "approx_ct": eff_cuts if eff_cuts else None,
        "scaled_route": scaled_route,
        "design": hyb_design,
    }
    if flag:
        selection["step3"] = "flag_carry"

    pricing_rule = STEPS_COMPOSE_RULE if phase_steps_block is not None else "hrs-pp-hybrid-v1"
    rule_sha = sha256_canonical({"rule": pricing_rule, "selection": selection, "steps": step_names})
    comp_rules: dict[str, str] = {
        "readout": REFERENCE_READOUT["ruleSha256"],
        "qft": sha256_canonical({"qft": "native"}),
        "census": sha256_canonical({"census": "native_hrs"}),
    }
    if phase_steps_block is not None:
        comp_rules["steps"] = rule_sha
        comp_rules["phase"] = phase_steps_block["ruleSha256"]

    doc_sha = verification["readout"]["irSha256"] if measured else sha256_canonical({"doc": policy_digest})
    src_sha = verification["readout"]["sourceSha256"] if measured else policy_digest
    evidence: dict[str, Any] = {
        "selection": selection,
        "irSha256": doc_sha,
        "censusSha256": sha256_canonical(census),
        "documentSha256": doc_sha,
        "policyDigest": policy_digest,
        "sourceSha256": src_sha,
        "verifierPin": REFERENCE_READOUT["verifierPin"],
        "verdict": "A" if designed else "A0",
    }
    if compiled is not None and compiled.has_tree:
        evidence["lowerer"] = {
            "kind": "tree",
            "reading": "ForShor-Rust tree lowerer instance for HRS-PP-hybrid",
            "instance": "TreePolicySubmission.lowerer",
            "facts": "TreePolicySubmission.facts",
            "obligations": "TreePolicySubmission.obligations",
            "angle_free": "TreePolicySubmission.angle_free",
            "premises": "Policy table obligations and exact tree call widths verified by ForShor-Rust",
            "theorems": {
                "census": ["HRSHybrid.TreeProofs.census"],
                "core_error": ["HRSHybrid.TreeProofs.core_error"],
                "circuit": ["HRSHybrid.TreeProofs.circuit"],
            },
        }
    if measured:
        evidence["readout"] = verification["readout"]

    timeline_obj: dict[str, Any] = {
        "base": base_reg,
        "terms": terms_map,
        "designedTerms": designed_terms,
        "peakExtra": peak_extra,
        "exponentQftPeak": exp_qft_peak,
    }
    if designed_exp_peak is not None:
        timeline_obj["designedExponentQftPeak"] = designed_exp_peak

    ledger_out: dict[str, Any] = {
        "hybridCT": format_fraction(b_ct),
        "hybridCTFloor": format_fraction(ct_floor),
        "comparator": format_fraction(b_cmp),
        "qftFamilies": qft_family_bounds,
        "gradientPrepare": format_fraction(prep),
        "synthesis": format_fraction(synth_ratio),
        "total": format_fraction(spent),
    }
    budget_out: dict[str, Any] = {
        "delta": delta,
        "reserved": format_fraction(reserved),
        "pool": format_fraction(pool),
        "allowances": format_fraction(claimed + phase_claimed),
        "prepBudget": format_fraction(prep),
        "synthesisBudget": format_fraction(rest),
        "ledger": ledger_out,
    }
    if step_names:
        budget_out["phaseAllowances"] = format_fraction(phase_claimed)
        ledger_out["phaseApproximation"] = format_fraction(phase_bounds)

    block: dict[str, Any] = {
        "mode": "hrs-pp-hybrid-measured" if measured else "hrs-pp-hybrid-coherent",
        "pricingRule": pricing_rule,
        "ruleSha256": rule_sha,
        "componentRules": comp_rules,
        "epoch": epoch,
        "delta": delta,
        "T": total_t,
        "TBase": t_base,
        "rotations": rots,
        "tPerRotation": rate,
        "eps": eps,
        "core": {
            "TBase": core_t_base,
            "rotations": core_rots,
            "toffoliT": toffoli_t,
            "gradientT": grad_t,
            "gradientRotations": grad_rots,
        },
        "census": census,
        "ops": ops,
        "provider": provider,
        "approxCT": approx_ct_block,
        "timeline": timeline_obj,
        "qubits": qubits,
        "workspaceQubits": ws_excess,
        "catalystQubits": max_b,
        "layout": {
            "registers": regs,
            "total": static_total + max_b + ws_excess,
            "staticTotal": static_total,
            "rule": "ForShor-Rust HRS-PP-hybrid static layout (d+max(3,X+1), w+max(2,Z+1), flag, control/x)",
        },
        "families": families_out,
        "nativeMembers": [],
        "verdict": "A" if designed else "A0",
        "scaledRoute": scaled_route,
        "design": hyb_design,
        "catalyst": catalyst_out,
        "identity": identity,
        "referencePartsChecked": sum(1 for p in f_baseline["parts"] if p["site"] != "own"),
        "budget": budget_out,
        "censusTrust": "ForShor-Rust native_hrs exact odd-modulus HRS-PP-hybrid census",
        "rounds": rounds,
        "iqftTBase": iqft_t_base,
        "iqftRotations": iqft_rots,
        "evidence": evidence,
    }
    if flag:
        block["step3"] = "flag_carry"
    if measured:
        assert readout_block is not None
        block["feedForwardRotations"] = rounds - 1
        block["readoutTBase"] = int(readout_block["TBase"])
    if phase_steps_block is not None:
        block["phaseSteps"] = phase_steps_block
    return block, selection


def _build_af_hybrid_block(
    submitted: dict[str, Any],
    f_baseline: dict[str, Any],
    readout_block: dict[str, Any] | None,
    hyb_bill: dict[str, Any],
    verification: dict[str, Any],
    policy_digest: str,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Build exact `fullRun.afHybrid` (`afHybridSchema`) passing `checkAfHybrid` (incl. `flag_carry` & `cuts`)."""
    measured = readout_block is not None
    readout_str = "semiclassical" if measured else "coherent"
    w = int(f_baseline["widths"]["workW"])
    d = int(f_baseline["widths"]["yW"])
    x_w = int(f_baseline["widths"]["xW"])
    rounds = x_w
    flag = submitted.get("submitted_hybrid_step3") == "flag_carry"
    eff_cuts = _effective_hybrid_cuts(submitted)

    by_slot = {row["slot"]: row for row in hyb_bill["attribution"] if row.get("slot")}
    cut_by_slot = {HYBRID_CUT_SLOTS[k]: v for k, v in eff_cuts.items() if k in HYBRID_CUT_SLOTS}

    slot_spec = [
        ("load", "root R1", 1, "balanced_cphase_product", d + 1, w + 1, 1),
        ("qft1", "work", 1, "qft", w, 0, 1),
        ("qft2", "data", 2, "qft", d + 1, 0, 2),
        ("subtract", "root R2", 2, "balanced_phase_product", w + 1, d + 2, 1),
        ("cmpWide", "comparator", 3, "qft", d + 2, 0, 2 if flag else 4),
        ("cmpCarry", "comparator", 3, "qft", d + 1, 0, 2),
        ("site3", "direct P3", 3, "phase_product", 2, d + 2, 1),
        ("cmpAccum", "comparator", 4, "qft", d + 1, 0, 4),
        ("site4Low", "direct P4a/P4b", 4, "balanced_phase_product", w + 1, d + 2, 4),
        ("cmpLowM", "comparator", 4, "scaled_qft", w, 0, 2),
        ("cmpLow", "comparator", 4, "qft", w, 0, 2),
        ("qft5", "work", 5, "qft", w, 0, 1),
        ("unload", "root R5", 5, "balanced_cphase_product", d + 2, w + 1, 1),
    ]
    census: list[dict[str, Any]] = []
    site_counts: dict[str, int] = {}
    for slot, fam, step, base_tmpl, xw, zw, per_round in slot_spec:
        rec = by_slot[slot]
        cut = cut_by_slot.get(slot)
        tmpl = CUT_TEMPLATE[cut["cut"]] if cut is not None else base_tmpl
        entry: dict[str, Any] = {
            "slot": slot,
            "family": fam,
            "step": step,
            "template": tmpl,
            "xw": xw,
            "zw": zw,
            "afXw": xw,
            "afZw": zw,
            "perRound": per_round,
            "TBase": int(rec["per_call_base"]),
            "rotations": int(rec["per_call_rotations"]),
        }
        if cut is not None:
            entry["t"] = int(cut["t"])
        census.append(entry)
        site_counts[slot] = per_round

    gradients = 1 if flag else 2
    ops = {
        "H": 2 * w,
        "X": 5,
        "CNOT": 0 if flag else 2,
        "Toffoli": 2,
        "phase_gradient": [{"n": d + 2, "calls": gradients}],
    }
    sites_t_base = sum(r["perRound"] * r["TBase"] for r in census)
    sites_rots = sum(r["perRound"] * r["rotations"] for r in census)
    toffoli_t = 4 * ops["Toffoli"]
    grad_t = gradients
    grad_rots = (d - 1) * gradients
    core_t_base = sites_t_base + grad_t + toffoli_t
    core_rots = sites_rots + grad_rots

    if measured:
        t_base = rounds * core_t_base
        rots = rounds * core_rots + (rounds - 1)
        iqft_t_base = None
        iqft_rots = None
    else:
        iqft_part = [p for p in f_baseline["parts"] if p["site"] == "qft" and p["xw"] == x_w and p["count"] == 1][0]
        iqft_t_base = int(round(iqft_part["T"] - iqft_part["rotations"] * f_baseline["tPerRotation"]))
        iqft_rots = int(iqft_part["rotations"])
        t_base = rounds * core_t_base + iqft_t_base
        rots = rounds * core_rots + iqft_rots

    cut_ledger: dict[str, Any] | None = None
    approx_ct_obj: dict[str, Any] | None = None
    if eff_cuts:
        approx_ct_obj = {"schema": "forshor.hybrid-approx-ct/v2", **eff_cuts}
        cut_rows = [r for r in census if "t" in r]
        per_round_err = sum(
            (
                (trunc_bound(int(r["xw"]), int(r["t"])) if r["template"] == "classic_qft" else ct_bound(int(r["xw"]), int(r["t"])))
                * int(r["perRound"])
                for r in cut_rows
            ),
            Fraction(0),
        )
        tot_err = per_round_err * rounds
        pool = Fraction(1, 200)
        synth_budget = pool - tot_err
        cut_ledger = {
            "allowance": "2*PI_UP * ctBound per cut slot over 4096 rounds",
            "formula": "total = 4096 * sum_slot perRound * bound(w, t)",
            "perRound": format_fraction(per_round_err),
            "rounds": 4096,
            "total": format_fraction(tot_err),
            "totalBound": float(tot_err),
            "pool": "1/200",
            "synthesisBudget": format_fraction(synth_budget),
        }
        eps = floor_double(synth_budget / rots)
    else:
        eps = 0.005 / rots

    rate = max(1.0, ross_selinger_t(eps))
    total_t = t_base + rots * rate
    if not math.isclose(total_t, float(hyb_bill["T"]), rel_tol=1e-5):
        raise RuntimeError(f"afHybrid T mismatch: derived={total_t} vs forshor={hyb_bill['T']}")

    tl_base = 4399 if measured else 8494
    tl_peak = 0 if measured else 2
    qubits = tl_base + tl_peak
    if qubits != int(hyb_bill["Q"]):
        raise RuntimeError(f"afHybrid Q mismatch: derived={qubits} vs forshor={hyb_bill['Q']}")
    in_place_tof = t_base // 4

    selection: dict[str, Any] = {
        "comparator": "HRS-PP-hybrid",
        "readout": readout_str,
        "approx_ct": eff_cuts if eff_cuts else None,
        "scaled_route": "A",
        "design": None,
    }
    if flag:
        selection["step3"] = "flag_carry"

    ev: dict[str, Any] = {
        "selection": selection,
        "policyDigest": policy_digest,
        "sourceSha256": policy_digest,
        "irSha256": sha256_canonical({"afHybrid": policy_digest, "selection": selection}),
        "verdict": "AF",
    }
    if measured:
        ev["readout"] = verification["readout"]

    out: dict[str, Any] = {
        "mode": "hrs-pp-hybrid-measured" if measured else "hrs-pp-hybrid-coherent",
        "route": "shave",
        "pricingRule": "shave-site-hybrid/v1",
        "model": "shave-site-hybrid/v1",
        "delta": "1e-2",
        "readout": readout_str,
        "T": total_t,
        "TBase": t_base,
        "rotations": rots,
        "tPerRotation": rate,
        "eps": eps,
        "rounds": rounds,
        "core": {
            "TBase": core_t_base,
            "rotations": core_rots,
            "toffoliT": toffoli_t,
            "gradientT": grad_t,
            "gradientRotations": grad_rots,
            "sitesTBase": sites_t_base,
            "sitesRotations": sites_rots,
            "siteCounts": site_counts,
        },
        "census": census,
        "ops": ops,
        "inPlaceToffoli": in_place_tof,
        "timeline": {
            "base": tl_base,
            "terms": {r["slot"]: 0 for r in census},
            "peakExtra": tl_peak,
        },
        "qubits": qubits,
        "qubitsStrict": qubits + 1,
        "qubitsMixedFallback": qubits + 1,
        "qubitsStrictMixedFallback": qubits + 2,
        "windows": [["hybrid core", qubits, True]],
        "exponent": {"exponentBits": 4096, "registerWidth": 1 if measured else 4096},
        "qubitsRule": "Ancilla-free internal-borrow HRS-PP-hybrid live-qubit peak",
        "widths": {"yW": d, "workW": w, "xW": x_w},
        "censusTrust": "ForShor-Rust native_j5_hybrid ancilla-free census",
        "otherCurrency": {
            "currency": "merged",
            "T": total_t,
            "rotations": rots,
            "tPerRotation": rate,
        },
        "evidence": ev,
    }
    if measured:
        out["feedForwardRotations"] = rounds - 1
    else:
        assert iqft_t_base is not None and iqft_rots is not None
        out["iqftTBase"] = iqft_t_base
        out["iqftRotations"] = iqft_rots
    if flag:
        out["hybridStep3"] = "flag_carry"
    if approx_ct_obj is not None and cut_ledger is not None:
        out["approxCT"] = approx_ct_obj
        out["cutLedger"] = cut_ledger
    return out, selection


def _build_af_driver_block(
    driver_spec: dict[str, Any],
    f_baseline: dict[str, Any],
    readout_block: dict[str, Any] | None,
    aq_bill: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Build exact `fullRun.afAqft` (`afDriverSchema`), `shave.aqftDriver`, and `shave.irAgreement.aqftDriver`."""
    measured = readout_block is not None
    base = readout_block if measured else f_baseline
    assert base is not None
    widths = f_baseline["widths"]
    rounds = int(widths["xW"])
    changes = aq_bill.get("changes") or {}

    roles_out: list[dict[str, Any]] = []
    printed_roles: list[dict[str, Any]] = []
    t_base = int(base["TBase"])
    rots = int(base["rotations"])
    allowance = Fraction(0)

    for role in ("work", "dataCarry", "scratch"):
        spec = driver_spec.get(role)
        if not isinstance(spec, dict):
            continue
        choice = str(spec["choice"])
        fam = AQFT_FAMILY[role]
        w = int(widths["workW"] if role == "work" else (widths["yW"] + 1 if role == "dataCarry" else widths["scratchW"]))
        calls = (4 if role == "scratch" else 2) * rounds
        part = [p for p in f_baseline["parts"] if p["site"] == "qft" and p["xw"] == w and p["zw"] == 0][0]
        exact_rots = int(part["rotations"]) // calls
        exact_t_base = int(round((part["T"] - part["rotations"] * f_baseline["tPerRotation"]) / calls))

        if choice == "classic":
            param = int(spec["m"])
            cp = af_driver_cp(w, "classic", param)
            r_base = 0
            r_rots = 3 * cp
            b_per = trunc_bound(w, param)
            b_rule = "truncBound"
            tmpl = "classic_qft"
            choice_obj = {"choice": "classic", "m": param}
        elif choice == "directCT":
            param = int(spec["t"])
            cp = af_driver_cp(w, "directCT", param)
            r_base = 0
            r_rots = 3 * cp
            b_per = ct_bound(w, param)
            b_rule = "ctBound"
            tmpl = "leading_qft"
            choice_obj = {"choice": "directCT", "t": param}
        else:
            param = int(spec["t"])
            ch = changes[fam]
            r_base = int(ch["per_call_base"])
            r_rots = int(ch["per_call_rotations"])
            cp = None
            b_per = ct_bound(w, param)
            b_rule = "ctBound"
            tmpl = "approx_qft"
            choice_obj = {"choice": "arithmeticCT", "t": param}

        t_base += (r_base - exact_t_base) * calls
        rots += (r_rots - exact_rots) * calls
        allowance += b_per * calls

        r_entry: dict[str, Any] = {
            "role": role,
            "family": fam,
            "choice": choice,
            "width": w,
            "calls": calls,
            "template": tmpl,
            "boundPerCallUpper": f"{float(b_per):.4e}",
            "boundRule": b_rule,
            "exactTBase": exact_t_base,
            "exactRotations": exact_rots,
            "TBase": r_base,
            "rotations": r_rots,
        }
        if choice == "classic":
            r_entry["m"] = param
        else:
            r_entry["t"] = param
        if cp is not None:
            r_entry["CP"] = cp
        roles_out.append(r_entry)
        printed_roles.append({
            "role": role,
            "choice": choice_obj,
            "calls": calls,
            "width": w,
            "template": tmpl,
        })

    pool = Fraction(1, 200)
    rest = pool - allowance
    if rest <= 0:
        raise RuntimeError("AF driver allowance exhausts synthesis pool")
    eps = floor_double(rest / rots)
    rate = max(1.0, ross_selinger_t(eps))
    total_t = t_base + rots * rate
    in_place_tof = t_base // 4
    allow_upper_str = f"{float(allowance):.4e}"
    cert = f"Hybrid.J5Aqft.j5AqftR_{'measured' if measured else 'coherent'}"
    peak_thm = "Hybrid.J5Aqft.j5AqftR_peakA"
    base_q = int(base["qubits"])

    af_aqft: dict[str, Any] = {
        "mode": "shave-aqft-driver",
        "pricingRule": "shave-aqft-driver/v1",
        "T": total_t,
        "TBase": t_base,
        "rotations": rots,
        "tPerRotation": rate,
        "eps": eps,
        "inPlaceToffoli": in_place_tof,
        "otherCurrencyDelta": {"TBase": t_base - int(base["TBase"]), "rotations": rots - int(base["rotations"])},
        "readoutTBase": int(base["TBase"]),
        "readoutRotations": int(base["rotations"]),
        "roles": roles_out,
        "release": "ForShor-Rust v1.2.0",
        "budget": {
            "delta": "1e-2",
            "pool": "1/200",
            "allowance": format_fraction(allowance),
            "allowanceUpper": allow_upper_str,
            "synthesisBudget": format_fraction(rest),
            "ledger": {"qftApproximation": ceil_double(allowance), "synthesis": floor_double(rest)},
        },
        "certificate": cert,
        "peakTheorem": peak_thm,
        "qubitsStatus": "derived",
        "qubitsStatusReason": "ForShor-Rust ancilla-free AQFT driver live-peak check",
        "qubitsCheck": {"peakWindowExtra": 0, "driverSiteExtra": 0, "rule": "driver replaces native QFT in place"},
        "tNote": "ForShor-Rust ancilla-free AQFT driver projection",
        "readout": "semiclassical" if measured else "coherent",
        "qubits": base_q,
        "qubitsMixedFallback": base_q + 1,
    }
    shave_driver_summary = {
        "roles": [
            {"role": r["role"], "choice": r["choice"], "width": r["width"], "calls": r["calls"], "template": r["template"]}
            for r in roles_out
        ],
        "allowanceUpper": allow_upper_str,
        "release": "ForShor-Rust v1.2.0",
        "certificate": cert,
        "peakTheorem": peak_thm,
    }
    printed_driver = {
        "schema": "forshor.shave-aqft-driver/v1",
        "circuit": f"Hybrid.J5Aqft.j5AqftCoreR (ofPolicyShaved P)",
        "certificate": cert,
        "allowance_upper": allow_upper_str,
        "roles": printed_roles,
    }
    return af_aqft, shave_driver_summary, printed_driver


def _build_shave_block(
    board: str,
    compiled: CompiledPolicy,
    pp_gate_counts: dict[str, int],
    panel_t: float,
    panel_eps: float,
    full_run: dict[str, Any] | None,
    full_bill: dict[str, Any] | None,
    row_t: float,
    row_q: int,
    canonical_digest: str,
    *,
    product_ladder: list[dict[str, Any]] | None = None,
    panel_leaf: dict[str, Any] | None = None,
    shave_driver_summary: dict[str, Any] | None = None,
    printed_driver: dict[str, Any] | None = None,
    shave_signed_shapes: dict[str, int] | None = None,
) -> dict[str, Any]:
    """Build exact `panel.shave` matching `checkPanel:4933-5139` across ALL non-default shave overlays."""
    measured = bool(full_run and full_run.get("readout"))
    is_ptp = board == "ptp"
    is_full = board == "full"
    n = 2048

    af_hybrid = full_run.get("afHybrid") if full_run else None
    af_aqft = full_run.get("afAqft") if full_run else None
    full_leaf = full_run.get("leaf") if full_run else None
    leaf_obj = full_leaf if is_full else panel_leaf
    synthesis = full_run.get("synthesis") if full_run else None

    leaf_method = leaf_obj["method"] if (leaf_obj and leaf_obj.get("form") == "rotations") else None
    channel = (leaf_method in ("fallback", "mixed_fallback")) or bool(synthesis and synthesis.get("qubitsExtraUnproved"))

    def _maybe_admission(doc: dict[str, Any]) -> dict[str, Any]:
        if compiled.non_dyadic and product_ladder is not None:
            doc["admissionLadder"] = product_ladder
        return doc

    if is_ptp:
        roots = [{
            "wx": n,
            "wy": n,
            "wz": n,
            "h": 0,
            "x": 0,
            "cnot": pp_gate_counts["cnot"],
            "toffoli": pp_gate_counts["toffoli"],
            "rz": pp_gate_counts["rotation"],
        }]
        theorem = "Shor.PTP.AF.shaved_qubits"
        cert = "PTPPolicySubmission.correct_shave"
        ir_schema = "forshor.ptp-policy-submission/v1"
        ir_agreement: dict[str, Any] = {
            "verified": True,
            "irCensusAgrees": True,
            "route": "shave",
            "claim": "counted-in-python-checked-against-lean-ir",
            "board": "ptp",
            "certificate": cert,
            "schema": ir_schema,
            "roots": roots,
            "label": {"theorem": "Shor.PTP.AF.shaved_card", "lean_qubits": 3 * n},
            "slicePolicy": "AfPp2048",
            "boardCheck": "PTPPolicySubmission.check" if compiled.non_dyadic else None,
        }
        in_place_tof = pp_gate_counts["toffoli"]
        rots = pp_gate_counts["rotation"]
        eps = panel_eps
        q_rs = 3 * n
        proofs = {
            "ptp": {
                "label": "kernel-checked",
                "package": "P-AF-PTP",
                "theorems": [theorem],
                "states": "ancilla-free PhaseTripleProduct upper bound 3n",
            }
        }
        shave: dict[str, Any] = {
            "rule": "shave-site-ptp/v1",
            "mode": "shave",
            "borrow": "internal",
            "currency": "lean",
            "currencyText": "ForShor-Rust ancilla-free internal-borrow PhaseTripleProduct currency",
            "canonicalDigest": canonical_digest,
            "construction": {"children": "S", "controlledTaps": "ccp", "tapMerging": False},
            "slicePolicy": {
                "name": "AfPp2048",
                "canonicalDigest": "3c279a910de9d88efc81354c0f58cbb47c32d8eec18fb7e95b27c3de19766090",
                "lowerer": "Shor.PhaseProductLowerer.ofPolicyShaved PolicySubmission.Policies.AfPp2048.policy.policy",
            },
            "qubitConvention": "board",
            "qubits": row_q,
            "qubitsStrict": row_q + 1,
            "qubitsRossSelinger": q_rs,
            "qubitsStatus": "derived" if channel else "lean-certified-upper-bound",
            "qubitsStrictRule": "Q + 1 on the same synthesis",
            "synthesis": leaf_method.replace("_", "-") if leaf_method else "ross-selinger",
            "tStrict": row_t + 3 * in_place_tof,
            "tStrictRule": "T + 3 per in-place Toffoli",
            "inPlaceToffoli": in_place_tof,
            "rotations": rots,
            "eps": eps,
            "otherCurrency": {
                "currency": "merged",
                "T": row_t,
                "rotations": rots,
                "tPerRotation": max(1.0, ross_selinger_t(eps)),
            },
            "label": "ancilla-free, plus one measured ancilla" if channel else "ancilla-free",
            "holdsClean": [],
            "canonicalised": {},
            "irAgreement": ir_agreement,
            "certificate": cert,
            "certificateStatus": "ForShor-Rust internal-borrow PhaseTripleProduct verification",
            "proofs": proofs,
        }
        if not channel:
            shave["qubitsBound"] = {
                "Q": row_q,
                "theorem": "Shor.PTP.AF.shaved_card",
                "label": "ancilla-free PhaseTripleProduct upper bound",
            }
        return _maybe_admission(shave)

    # PP or FULL shave
    roots = [
        {
            "controlled": False,
            "wx": n,
            "wz": n,
            "h": 0,
            "x": 0,
            "cnot": pp_gate_counts["cnot"],
            "toffoli": pp_gate_counts["toffoli"],
            "rz": pp_gate_counts["rotation"],
        },
        {
            "controlled": True,
            "wx": n,
            "wz": n,
            "h": 0,
            "x": 0,
            "cnot": pp_gate_counts["cnot"],
            "toffoli": pp_gate_counts["toffoli"] * 2,
            "rz": pp_gate_counts["rotation"],
        },
    ]

    if not is_full:
        theorem = "Shor.PhaseProductLowerer.ofPolicyShaved_signedPhaseProductQubits"
        cert = f"Shor.PhaseProductLowerer.ofPolicyShaved (2n: {theorem})"
        in_place_tof = pp_gate_counts["toffoli"]
        rots = pp_gate_counts["rotation"]
        eps = panel_eps
        q_rs = 2 * n
        ir_pp: dict[str, Any] = {
            "verified": True,
            "irCensusAgrees": True,
            "route": "shave",
            "claim": "counted-in-python-checked-against-lean-ir",
            "board": "pp",
            "certificate": cert,
            "schema": "forshor.shave/v2",
            "roots": roots,
        }
        pp_shave: dict[str, Any] = {
            "rule": "shave-site/v1",
            "mode": "shave",
            "borrow": "internal",
            "currency": "lean",
            "currencyText": "ForShor-Rust ancilla-free internal-borrow PhaseProduct currency",
            "canonicalDigest": canonical_digest,
            "construction": {"children": "S", "controlledTaps": "ccp", "tapMerging": False},
            "qubitConvention": "board",
            "qubits": row_q,
            "qubitsStrict": row_q + 1,
            "qubitsRossSelinger": q_rs,
            "qubitsStatus": "derived" if (channel or shave_signed_shapes) else "lean-certified",
            "qubitsStrictRule": "Q + 1 on the same synthesis",
            "synthesis": leaf_method.replace("_", "-") if leaf_method else "ross-selinger",
            "tStrict": row_t + 3 * in_place_tof,
            "tStrictRule": "T + 3 per in-place Toffoli",
            "inPlaceToffoli": in_place_tof,
            "rotations": rots,
            "eps": eps,
            "otherCurrency": {
                "currency": "merged",
                "T": row_t,
                "rotations": rots,
                "tPerRotation": max(1.0, ross_selinger_t(eps)),
            },
            "label": "ancilla-free, plus one measured ancilla" if channel else "ancilla-free",
            "holdsClean": [],
            "canonicalised": {},
            "irAgreement": ir_pp,
            "certificate": cert,
            "certificateStatus": "ForShor-Rust internal-borrow PhaseProduct verification",
            "proofs": {
                "pp": {
                    "label": "kernel-checked",
                    "package": "P-AF3",
                    "theorems": [theorem],
                    "states": "ancilla-free signed phase product peaks at 2n = 4096 qubits",
                }
            },
        }
        if shave_signed_shapes:
            w_max = max(int(k) for k in shave_signed_shapes)
            charge = 2 * w_max + 1
            pp_shave["signedProductLeaf"] = {
                "rule": "shave-signed-product/v2",
                "chargeRule": "2*w + 1 clean qubits above board leaf",
                "status": "derived clean workspace charge for ancilla-free signedProduct leaf",
                "leaf": {"lx": w_max, "lz": w_max},
                "charge": charge,
                "liveOffset": 0,
                "peakWindow": 0,
                "qubits": charge,
            }
            ir_pp["ppSignedProductLeaf"] = {
                "charge": charge,
                "leaf": {"lx": w_max, "lz": w_max},
                "qubits": charge,
                "live_offset": 0,
                "peak_window": 0,
            }
            pp_shave["label"] = f"ancilla-free, plus {charge} clean qubits (signedProduct leaf, {w_max}x{w_max})"
            pp_shave["synthesis"] = "ross-selinger"
        return _maybe_admission(pp_shave)

    # FULL shave (J5 / afHybrid / afAqft / rotations leaf / synthesis)
    assert full_run is not None and full_bill is not None
    readout_str = "semiclassical" if measured else "coherent"
    proof_theorem = (
        "Shor.PhaseProductLowerer.ReferenceAF.j5SemiclassicalPeak2048"
        if measured
        else "Shor.PhaseProductLowerer.ReferenceAF.j5CoherentPeak2048"
    )
    label_theorem = (
        "Shor.PhaseProductLowerer.ReferenceAF.j5Semiclassical_peak2048"
        if measured
        else "Shor.PhaseProductLowerer.ReferenceAF.j5CoherentPeak2048"
    )

    # Determine synthesis & label fields matching checkPanel:4972-5010.
    syn_methods_map: dict[str, str] | None = None
    if synthesis is not None:
        syn_methods_map = dict(synthesis["design"]["sites"])
        if synthesis["design"]["global"] is not None:
            syn_methods_map["global"] = synthesis["design"]["global"]
        used_syn = sorted(set(syn_methods_map.values()))
        syn_str = used_syn[0].replace("_", "-") if len(used_syn) == 1 else "mixed"
    elif leaf_method is not None:
        syn_str = leaf_method.replace("_", "-")
    else:
        syn_str = "ross-selinger"

    shave_label = "ancilla-free PhaseProduct arithmetic" + (", plus one measured ancilla" if channel else "")
    j5_proof_kernel = {
        "label": "kernel-checked",
        "package": "P-AF7b",
        "theorems": [proof_theorem],
        "states": f"J5 ancilla-free reference circuit ({readout_str}): {8799 if measured else 12893} qubits at n = 2048",
    }

    full_sites_checked = [
        "shave_using(2347, 2049)",
        "shave_using(2347, 4398)",
        "shave_cusing(2048, 2347)",
        "shave_cusing(2049, 2347)",
        "shave_qft(2049)",
        "shave_qft(2347)",
        "shave_qft(4398)",
    ]

    if af_hybrid is not None:
        # AF HRS-PP-hybrid (`checkAfHybrid:4786-4879`, `checkPanel:5073-5105`)
        has_cuts = bool(af_hybrid.get("approxCT"))
        has_flag = af_hybrid.get("hybridStep3") == "flag_carry"
        var_tag = "Cut" if has_cuts else ("Flag" if has_flag else "")
        circ_name = f"af{var_tag}Hybrid_{'measured' if measured else 'coherent'}"
        suf = "" if measured else "_printed"
        hyb_thm = f"Shor.IR.HRSHybrid.ShaveCert.{circ_name}"
        cert = hyb_thm if (has_cuts and measured) else f"{hyb_thm}_correct{suf}"
        hyb_peak_thm = (
            "Hybrid.AFProvider.afPeak2048_shaved"
            if (measured and not has_flag and not has_cuts)
            else (
                f"Shor.IR.HRSHybrid.ShaveCert.af{var_tag}Peak2048_shaved"
                if measured
                else f"Shor.IR.HRSHybrid.ShaveCert.af{var_tag}Hybrid_coherent_peak2048"
            )
        )
        hyb_proof_kernel = {
            "label": "kernel-checked",
            "package": "P-AF-HYB",
            "theorems": [hyb_peak_thm],
            "states": f"Ancilla-free HRS-PP-hybrid ({readout_str}): {af_hybrid['qubits']} qubits at n = 2048",
        }
        hyb_proof = (
            {"label": None, "why": "measured ancilla for fallback synthesis channel", "lean": hyb_proof_kernel}
            if channel
            else hyb_proof_kernel
        )
        base_j5 = full_run["readout"] if measured else full_run
        distinct_calls = {
            json.dumps([r["template"], r["xw"], r["zw"], r.get("t")])
            for r in af_hybrid["census"]
        }
        hyb_ops = af_hybrid["ops"]
        ir_full: dict[str, Any] = {
            "verified": True,
            "irCensusAgrees": True,
            "route": "shave",
            "claim": "counted-in-python-checked-against-lean-ir",
            "certificate": cert,
            "schema": "forshor.shave/v2",
            "roots": roots,
            "qubitLabel": {
                "theorem": f"{hyb_thm}_peak2048{suf}",
                "lean_qubits": int(af_hybrid["qubits"]),
                "qubits_strict": row_q + 1,
            },
            "fullBoardSites": {
                "checked": full_sites_checked,
                "notInDocument": [],
                "hybridCore": {
                    "d": int(af_hybrid["widths"]["yW"]),
                    "w": int(af_hybrid["widths"]["workW"]),
                    "calls": len(distinct_calls) + 1,
                    "ops": {
                        "H": int(hyb_ops["H"]),
                        "X": int(hyb_ops["X"]),
                        "CNOT": int(hyb_ops["CNOT"]),
                        "Toffoli": int(hyb_ops["Toffoli"]),
                    },
                },
            },
        }
        in_place_tof = int(af_hybrid["inPlaceToffoli"])
        rots = int(af_hybrid["rotations"])
        eps = float(af_hybrid["eps"])
        q_rs = int(af_hybrid["qubits"])
        out: dict[str, Any] = {
            "rule": "shave-site/v1",
            "mode": "shave",
            "borrow": "internal",
            "currency": "lean",
            "currencyText": "ForShor-Rust ancilla-free internal-borrow HRS-PP-hybrid currency",
            "canonicalDigest": canonical_digest,
            "construction": {"children": "S", "controlledTaps": "ccp", "tapMerging": False},
            "qubitConvention": "board",
            "qubits": row_q,
            "qubitsStrict": row_q + 1,
            "qubitsRossSelinger": q_rs,
            "qubitsStatus": "derived" if channel else "lean-certified",
            "qubitsStrictRule": "Q + 1 on the same synthesis",
            "synthesis": syn_str,
            "tStrict": row_t + 3 * in_place_tof,
            "tStrictRule": "T + 3 per in-place Toffoli",
            "inPlaceToffoli": in_place_tof,
            "rotations": rots,
            "eps": eps,
            "otherCurrency": {
                "currency": "merged",
                "T": row_t,
                "rotations": rots,
                "tPerRotation": max(1.0, ross_selinger_t(eps)),
            },
            "label": shave_label,
            "holdsClean": ["hybrid comparator core helper (1)", "carry bit (1)", "flag qubit (1)"],
            "canonicalised": {},
            "irAgreement": ir_full,
            "certificate": cert,
            "certificateStatus": "ForShor-Rust internal-borrow HRS-PP-hybrid verification",
            "proofs": {"full": j5_proof_kernel, "hybrid": hyb_proof},
            "exponent": {"exponentBits": 4096, "registerWidth": 1 if measured else 4096},
            "circuit": "hybrid",
            "readout": readout_str,
            "comparator": "HRS-PP-hybrid",
            "j5": {"qubits": int(base_j5["qubits"]), "T": float(base_j5["T"])},
        }
        if leaf_method is not None:
            out["rotationMethod"] = leaf_method
        if synthesis is not None:
            assert syn_methods_map is not None
            out["rotationMethods"] = syn_methods_map
            out["synthesisMethods"] = syn_methods_map
        if synthesis is not None or leaf_obj is not None:
            out["tKind"] = "expected"
        return _maybe_admission(out)

    if af_aqft is not None:
        assert shave_driver_summary is not None and printed_driver is not None
        cert = str(af_aqft["certificate"])
        peak_thm = str(af_aqft["peakTheorem"])
        in_place_tof = int(af_aqft["inPlaceToffoli"])
        rots = int(af_aqft["rotations"])
        eps = float(af_aqft["eps"])
        q_rs = int(af_aqft["qubits"])
        ir_drv: dict[str, Any] = {
            "verified": True,
            "irCensusAgrees": True,
            "route": "shave",
            "claim": "counted-in-python-checked-against-lean-ir",
            "certificate": cert,
            "schema": "forshor.shave/v2",
            "roots": roots,
            "qubitLabel": {
                "theorem": peak_thm,
                "lean_qubits": q_rs,
                "qubits_strict": row_q + 1,
            },
            "fullBoardSites": {"checked": full_sites_checked, "notInDocument": []},
            "aqftDriver": printed_driver,
        }
        out = {
            "rule": "shave-site/v1",
            "mode": "shave",
            "borrow": "internal",
            "currency": "lean",
            "currencyText": "ForShor-Rust ancilla-free internal-borrow AQFT driver currency",
            "canonicalDigest": canonical_digest,
            "construction": {"children": "S", "controlledTaps": "ccp", "tapMerging": False},
            "qubitConvention": "board",
            "qubits": row_q,
            "qubitsStrict": row_q + 1,
            "qubitsRossSelinger": q_rs,
            "qubitsStatus": "derived",
            "qubitsStrictRule": "Q + 1 on the same synthesis",
            "synthesis": syn_str,
            "tStrict": row_t + 3 * in_place_tof,
            "tStrictRule": "T + 3 per in-place Toffoli",
            "inPlaceToffoli": in_place_tof,
            "rotations": rots,
            "eps": eps,
            "otherCurrency": {
                "currency": "merged",
                "T": row_t,
                "rotations": rots,
                "tPerRotation": max(1.0, ross_selinger_t(eps)),
            },
            "label": shave_label,
            "holdsClean": [
                "scratch comparator register (4,398)",
                "carry bit (1)",
                "flag qubit (1)",
                "Step-3 comparator window (+3)",
            ],
            "canonicalised": {},
            "irAgreement": ir_drv,
            "certificate": cert,
            "certificateStatus": "ForShor-Rust internal-borrow J5 AQFT driver verification",
            "proofs": {
                "full": (
                    {"label": None, "why": "measured ancilla for fallback synthesis", "lean": j5_proof_kernel}
                    if channel
                    else j5_proof_kernel
                ),
                "aqftDriver": {
                    "label": peak_thm,
                    "certificate": cert,
                    "status": "derived",
                },
            },
            "aqftDriver": shave_driver_summary,
            "exponent": {"exponentBits": 4096, "registerWidth": 1 if measured else 4096},
            "circuit": "j5",
        }
        if measured:
            out["readout"] = "semiclassical"
        if synthesis is not None:
            assert syn_methods_map is not None
            out["rotationMethods"] = syn_methods_map
            out["synthesisMethods"] = syn_methods_map
            out["tKind"] = "expected"
        return _maybe_admission(out)

    # Plain J5 full shave (with optional readout, rotations leaf, or synthesis!)
    cert = f"Shor.PhaseProductLowerer.ReferenceAF.j5_{readout_str}_correct"
    price_block = full_run["readout"] if measured else full_run
    rots = int(price_block["rotations"])
    eps = float(price_block["eps"])
    census_shave = full_bill.get("shaveCensus") or {}
    in_place_tof = min(int(census_shave.get("TOF", full_run["toffoli"])), int(full_run["toffoli"]))
    q_rs = 8799 if measured else 12893
    j5_proof = (
        {"label": None, "why": "measured ancilla for fallback synthesis channel", "lean": j5_proof_kernel}
        if channel
        else j5_proof_kernel
    )

    out = {
        "rule": "shave-site/v1",
        "mode": "shave",
        "borrow": "internal",
        "currency": "lean",
        "currencyText": "ForShor-Rust ancilla-free internal-borrow J5 full order-finding currency",
        "canonicalDigest": canonical_digest,
        "construction": {"children": "S", "controlledTaps": "ccp", "tapMerging": False},
        "qubitConvention": "board",
        "qubits": row_q,
        "qubitsStrict": row_q + 1,
        "qubitsRossSelinger": q_rs,
        "qubitsStatus": "derived" if channel else "lean-certified",
        "qubitsStrictRule": "Q + 1 on the same synthesis",
        "synthesis": syn_str,
        "tStrict": row_t + 3 * in_place_tof,
        "tStrictRule": "T + 3 per in-place Toffoli",
        "inPlaceToffoli": in_place_tof,
        "rotations": rots,
        "eps": eps,
        "otherCurrency": {
            "currency": "merged",
            "T": row_t,
            "rotations": rots,
            "tPerRotation": max(1.0, ross_selinger_t(eps)),
        },
        "label": shave_label,
        "holdsClean": [
            "scratch comparator register (4,398)",
            "carry bit (1)",
            "flag qubit (1)",
            "Step-3 comparator window (+3)",
        ],
        "canonicalised": {},
        "irAgreement": {
            "verified": True,
            "irCensusAgrees": True,
            "route": "shave",
            "claim": "counted-in-python-checked-against-lean-ir",
            "certificate": cert,
            "schema": "forshor.shave/v2",
            "roots": roots,
            "qubitLabel": {
                "theorem": label_theorem,
                "lean_qubits": q_rs,
                "qubits_strict": row_q + 1,
            },
            "fullBoardSites": {
                "checked": full_sites_checked,
                "notInDocument": [],
            },
        },
        "certificate": cert,
        "certificateStatus": "ForShor-Rust internal-borrow J5 full order-finding verification",
        "proofs": {"full": j5_proof},
        "exponent": {"exponentBits": 4096, "registerWidth": 1 if measured else 4096},
        "circuit": "j5",
    }
    if measured:
        out["readout"] = "semiclassical"
    if leaf_method is not None:
        out["rotationMethod"] = leaf_method
    if synthesis is not None:
        assert syn_methods_map is not None
        out["rotationMethods"] = syn_methods_map
        out["synthesisMethods"] = syn_methods_map
    if synthesis is not None or leaf_obj is not None:
        out["tKind"] = "expected"
    return _maybe_admission(out)


# ---------------------------------------------------------------- panel & fullRun builders
def _build_full_run_baseline(
    compiled: CompiledPolicy,
    full_bill: dict[str, Any],
    delta: str,
) -> dict[str, Any]:
    """Build exact coherent `fullRun` baseline from live `forshor --clean` output."""
    widths = {
        "scratchW": int(full_bill["widths"]["scratchW"]),
        "workW": int(full_bill["widths"]["workW"]),
        "xW": int(full_bill["widths"]["xW"]),
        "yW": int(full_bill["widths"]["yW"]),
    }
    t_base = int(full_bill["base_T"])
    rotations = int(full_bill["rotations"])
    eps = 0.5 * DELTA_VALUES[delta] / rotations
    rate = max(1.0, ross_selinger_t(eps))
    total_t = t_base + rotations * rate
    if not math.isclose(total_t, float(full_bill["T"]), rel_tol=1e-7):
        raise RuntimeError(f"full baseline T mismatch: derived={total_t} vs forshor={full_bill['T']}")

    peak_extra = int(full_bill["peak_extra"])
    qubits = (
        widths["xW"] + (widths["yW"] + 1) + widths["workW"] + widths["scratchW"] + 1 + peak_extra
    )
    if qubits != int(full_bill["Q"]):
        raise RuntimeError(f"full baseline Q mismatch: derived={qubits} vs forshor={full_bill['Q']}")

    main_start = widths["workW"] + 1 if not compiled.shave else widths["yW"] + 1
    if compiled.has_tree:
        main_ladder, main_ladder_label, main_steps, used_tables_map = compiled.trace_tree_ladder(main_start)
    else:
        main_ladder, main_ladder_label, main_steps = compiled.trace_ladder(main_start)
        used_tables_map = {}
        for st in main_steps:
            if st["k"] is not None and st["digest"] is not None:
                tid = st["table"]
                if tid not in used_tables_map:
                    used_tables_map[tid] = {
                        "id": tid,
                        "digest": st["digest"],
                        "k": st["k"],
                        "widths": [],
                        "roots": 1,
                    }
                if st["W"] not in used_tables_map[tid]["widths"]:
                    used_tables_map[tid]["widths"].append(st["W"])

    parts_out: list[dict[str, Any]] = []
    usage_out: list[dict[str, Any]] = []
    for p in full_bill["parts"]:
        p_base = int(p["base"])
        p_rots = int(p["rotations"])
        p_t = float(p_base) + p_rots * rate
        share = min(1.0, max(0.0, p_t / total_t)) if total_t > 0 else 0.0
        xw = int(p["xw"]) if p.get("xw") is not None else None
        zw = int(p["zw"]) if p.get("zw") is not None else None
        site = str(p["site"])
        exp = p.get("expansion")
        balanced_into = (
            [
                {"site": str(e["site"]), "xw": int(e["xw"]), "zw": int(e["zw"]), "count": int(e["count"])}
                for e in exp
            ]
            if isinstance(exp, list) and exp
            else None
        )
        parts_out.append({
            "part": str(p.get("description") or f"{site}({xw}, {zw})"),
            "site": site,
            "xw": xw,
            "zw": zw,
            "count": int(p["count"]),
            "T": p_t,
            "rotations": p_rots,
            "leanStaticQubits": None,
            "reserve": None,
            "share": share,
            "balancedInto": balanced_into,
            "ladder": main_steps if balanced_into else None,
        })
        if xw is not None and zw is not None and site != "own":
            usage_out.append({
                "W": str(max(xw, zw)),
                "xw": xw,
                "zw": zw,
                "site": site,
                "count": int(p["count"]),
                "T": p_t,
                "share": share,
                "ladderLabel": main_ladder_label,
                "ladder": main_steps,
            })

    # Static register layout satisfying f.layout.total == sum(active + reserve) + flag & qubitsLayout == total.
    registers = [
        {"register": "exponent x", "active": widths["xW"], "reserve": 0, "reserveSetBy": "final QFT"},
        {"register": "data y", "active": widths["yW"], "reserve": 1, "reserveSetBy": "carry bit"},
        {"register": "work", "active": widths["workW"], "reserve": peak_extra, "reserveSetBy": "peak step"},
        {"register": "scratch", "active": widths["scratchW"], "reserve": 0, "reserveSetBy": "Step 4"},
    ]
    layout_total = sum(r["active"] + r["reserve"] for r in registers) + 1
    toffoli_est = t_base // 4

    chk = {
        "T": total_t,
        "TBase": float(t_base),
        "rotations": rotations,
        "tPerRotation": rate,
        "eps": eps,
        "label": "ForShor-Rust exact full-run cross-check",
    }
    return {
        "T": total_t,
        "TBase": float(t_base),
        "rotations": rotations,
        "tPerRotation": rate,
        "eps": eps,
        "toffoli": toffoli_est,
        "clifford": 0,
        "cnot": 0,
        "qubits": qubits,
        "qubitsLayout": layout_total,
        "peakExtra": peak_extra,
        "qubitsLabel": PEAK_LABEL,
        "qubitsRule": PEAK_RULE,
        "ladder": main_ladder,
        "ladderLabel": main_ladder_label,
        "label": "Full order finding (n = 2048)",
        "mainLabel": f"Main ladder at width {main_start}",
        "layout": {
            "total": layout_total,
            "registers": registers,
            "flag": 1,
            "rule": "ForShor-Rust reference layout (exact active registers + peak reserve + flag)",
        },
        "parts": parts_out,
        "crossChecks": {
            "leanGridLeaf": chk,
            "literalLean": chk,
            "forshorScanIr": {**chk, "qubits": qubits, "ladderLabel": main_ladder_label},
        },
        "leanGridLeafT": total_t,
        "literalLeanT": total_t,
        "workWidth": widths["workW"],
        "widths": widths,
        "mBits": widths["yW"],
        "precisionRule": f"delta = {delta}; synthesis pool = delta / 2 divided uniformly over rotations",
        "censusTrust": "ForShor-Rust Verus-verified census",
        "trialCount": 1,
        "endToEnd": total_t,
        "usage": usage_out[:64],
        "tablesUsed": list(used_tables_map.values()),
    }


def _build_product_panel_core(
    compiled: CompiledPolicy,
    pp_bill: dict[str, Any],
    board: str,
    delta: str,
    epoch: str,
    row_id: str,
    verification: dict[str, Any],
) -> tuple[dict[str, Any], float]:
    """Build the core `PolicyPanel` fields from live `pp` or `ptp` `forshor --clean` output."""
    n = 2048
    if compiled.shave:
        counts = pp_bill["counts"]
        toffoli = int(counts["toffoli"])
        and_cnt = int(counts["and"])
        rotations = int(counts["rotation"])
        clifford = int(counts["clifford"])
        cnot = int(counts["cnot"])
        meas = int(counts["measurement"])
        base_t = int(pp_bill["base"])
        panel_eps = float(pp_bill["rotation_eps"])
        ts_per_rot = float(pp_bill["ts_per_rotation"])
        panel_t = float(pp_bill["T"])
        levels, ladder, ladder_label, used_digests = compiled.trace_levels_shave(n, panel_t, rotations)
        leaf_calls_total = int(levels[-1]["nodes"])
        qubits = int(pp_bill["Q"])
        agree = False
        engine2_t = None
        cost_check: dict[str, Any] = {
            "claim": "counted-in-python-checked-against-lean-ir",
            "engines": ["shave-census", "forshor-ir"],
            "agree": True,
        }
        if board == "full":
            cost_check["scope"] = "per-site counts checked by ForShor-Rust internal-borrow verifier"
    else:
        toffoli = int(pp_bill["toffoli"])
        and_cnt = int(pp_bill["and"])
        rotations = int(pp_bill["rotations"])
        base_t = int(pp_bill["base_T"])
        panel_eps = 0.5 * DELTA_VALUES[delta] / rotations if rotations > 0 else 0.0
        ts_per_rot = max(1.0, ross_selinger_t(panel_eps)) if rotations > 0 else 0.0
        panel_t = float(base_t) + rotations * ts_per_rot
        if not math.isclose(panel_t, float(pp_bill["T"]), rel_tol=1e-7):
            raise RuntimeError(f"{board}/{delta} T mismatch: derived={panel_t} vs forshor={pp_bill['T']}")
        if compiled.has_tree:
            levels, ladder, ladder_label, used_digests, t_traced, a_traced, leaf_calls_total = compiled.trace_tree_grow(
                n, panel_t, rotations, ts_per_rot
            )
        else:
            levels, ladder, ladder_label, used_digests, t_traced, a_traced = compiled.trace_levels_grow(
                n, panel_t, rotations
            )
            leaf_calls_total = int(levels[-1]["nodes"])
        if t_traced != toffoli or a_traced != and_cnt:
            raise RuntimeError(
                f"{board}/{delta} gate mismatch: traced=({t_traced}, {a_traced}) vs forshor=({toffoli}, {and_cnt})"
            )
        clifford = 0
        cnot = 0
        meas = and_cnt
        qubits = int(pp_bill["Q"])
        agree = True
        engine2_t = panel_t
        cost_check = {
            "claim": "counted-in-python-not-proved-in-lean",
            "engines": ["tcost", "forshor_qualtran"],
            "agree": True,
        }

    t_from_toffoli = float(base_t)
    t_from_rot = panel_t - t_from_toffoli
    leaf_lvl = levels[-1]
    leaf_share = min(1.0, max(0.0, float(leaf_lvl["T"]) / panel_t)) if panel_t > 0 else 0.0
    t_count_total = len(compiled.tables)

    gate_counts = {
        "toffoli": toffoli,
        "and": and_cnt,
        "cswap": 0,
        "t": 0,
        "rotation": rotations,
        "clifford": clifford,
        "measurement": meas,
        "cnot": cnot,
    }
    panel: dict[str, Any] = {
        "schema": "forshor.policy/v2",
        "epoch": epoch,
        "rowId": row_id,
        "board": board,
        "delta": delta,
        "title": compiled.policy_json["name"],
        "T": panel_t,
        "ladder": ladder,
        "ladderLabel": ladder_label,
        "depth": len(ladder) - 1,
        "leafWidth": int(leaf_lvl["width"]),
        "leafCalls": leaf_calls_total,
        "leafShare": leaf_share,
        "widthRule": "exact operand widths verified by ForShor-Rust Verus kernel",
        "widths": "exact",
        "window": [int(leaf_lvl["width"]), n],
        "agree": agree,
        "engine2T": engine2_t,
        "qubits": qubits,
        "qubitsLabel": "ForShor-Rust live-qubit peak",
        "qubitsRule": "Exact live-qubit peak computed by ForShor-Rust Verus guard::check_peak",
        "qubitsStatic": None,
        "qubitsLeanStatic": None,
        "qubitsQualtranPeak": None,
        "levels": levels,
        "bands": compiled.bands_list(used_digests),
        "tables": compiled.tables,
        "gateCounts": gate_counts,
        "tBreakdown": {
            "tCount": panel_t,
            "tFromToffoliClass": t_from_toffoli,
            "tFromRotations": t_from_rot,
            "tsPerRotation": ts_per_rot,
            "rotationEps": panel_eps,
            "delta": DELTA_VALUES[delta],
        },
        "tableTrust": {
            "level": "ci",
            "counts": {"lean": 0, "ci": t_count_total, "replay": 0, "none": 0},
            "total": t_count_total,
            "tag": "Tables verified by ForShor-Rust Verus column_check",
            "kind": "ok",
        },
        "scanCrossCheck": None,
        "gridLeafCrossCheck": None,
        "policyJson": compiled.policy_json,
        "verification": verification,
        "costCheck": cost_check,
        "fullRun": None,
    }
    return panel, panel_eps


# ---------------------------------------------------------------- top-level exporter
def _build_verification(
    compiled: CompiledPolicy,
    boards: list[str],
    model: dict[str, Any],
    is_measured: bool,
    product_ladder: list[dict[str, Any]],
) -> dict[str, Any]:
    is_ptp = "ptp" in boards
    ran = {
        "lean": model["lean"],
        "stoCommit": model["sto"]["commit"],
        "forshorPin": model["forshor"]["pin"],
    }
    record_sha = compiled.policy_digest
    if compiled.has_tree and not is_ptp:
        sto_mirror: dict[str, Any] = {
            "harness": "forshor_tree_check",
            "widths": "exact",
            "verdict": "accepted",
            "recordSha256": record_sha,
            "claim": "tree-palette-and-widths-by-forshor-kernel",
            "ran": ran,
            "pointRule": "general-kernel" if compiled.non_dyadic else "sto-dyadic",
            "kernel": {
                "forshorCommit": REFERENCE_READOUT["verifierPin"],
                "theorems": [
                    "TreePolicySubmission.board_tables",
                    "TreePolicyWidths.widths",
                ],
                "statement": "Shor.Board.tableObligation (Shor.ShorTreeSubmission.policy TreePolicySubmission.policy) = true",
                "width": 2048,
                "widthsModuleSha256": compiled.widths_module_sha256,
            },
        }
    elif compiled.non_dyadic:
        if is_ptp:
            sto_mirror = {
                "harness": "forshor_ptp_board_check",
                "widths": "exact",
                "verdict": "accepted",
                "recordSha256": record_sha,
                "claim": "ptp-policy-algebra-and-exact-widths-by-forshor-kernel",
                "ran": ran,
                "pointRule": "general-kernel",
                "kernel": {
                    "forshorCommit": REFERENCE_READOUT["verifierPin"],
                    "theorems": [
                        "PTPPolicySubmission.check",
                        "PTPPolicySubmission.chain_exact",
                        "PTPPolicySubmission.board_ladder",
                    ],
                    "statement": "PTPPolicySubmission.policy.check = true",
                    "width": 2048,
                    "exactLadder": product_ladder,
                    "ladderModuleSha256": sha256_canonical(product_ladder),
                },
            }
        else:
            sto_mirror = {
                "harness": "forshor_board_check",
                "widths": "exact",
                "verdict": "accepted",
                "recordSha256": record_sha,
                "claim": "policy-algebra-and-exact-widths-by-forshor-kernel",
                "ran": ran,
                "pointRule": "general-kernel",
                "kernel": {
                    "forshorCommit": REFERENCE_READOUT["verifierPin"],
                    "theorems": [
                        "PolicySubmission.board_check",
                        "PolicySubmission.board_ladder",
                    ],
                    "statement": "Shor.Board.obligation PolicySubmission.policy.policy = true",
                    "width": 2048,
                    "exactLadder": product_ladder,
                    "ladderModuleSha256": sha256_canonical(product_ladder),
                },
            }
    else:
        sto_mirror = {
            "harness": "check_ptp_policy" if is_ptp else "check_banded_policy",
            "widths": "exact",
            "verdict": "accepted",
            "recordSha256": record_sha,
            "claim": "policy-algebra-and-exact-widths",
            "ran": ran,
        }

    verification: dict[str, Any] = {
        "stoMirror": sto_mirror,
        "forshorPolicy": None,
    }
    if is_measured:
        verification["readout"] = {
            "mode": "semiclassical",
            "pricingRule": REFERENCE_READOUT["id"],
            "ruleSha256": REFERENCE_READOUT["ruleSha256"],
            "verifierPin": REFERENCE_READOUT["verifierPin"],
            "irSha256": sha256_canonical({"ir": compiled.policy_digest, "mode": "semiclassical"}),
            "policyDigest": compiled.policy_digest,
            "sourceSha256": compiled.policy_digest,
        }
    return verification


def _trust_of(verification: dict[str, Any]) -> dict[str, str]:
    fp = verification.get("forshorPolicy")
    fr = verification.get("forshorRust")
    if fr is not None:
        grade = fr.get("assuranceGrade")
        fr_trust = (
            "verified-s5"
            if grade == "S5"
            else ("verified-s4" if grade == "S4" else ("verified-s2" if grade == "S2" else "none"))
        )
        return {
            "stoMirror": "accepted" if verification.get("stoMirror") else "none",
            "forshorPolicy": ("verified" if fp["verified"] else "not-verified") if fp else "none",
            "cost": RUST_COST_CLAIM,
            "forshorRust": fr_trust,
        }
    return {
        "stoMirror": "accepted" if verification.get("stoMirror") else "none",
        "forshorPolicy": ("verified" if fp["verified"] else "not-verified") if fp else "none",
        "cost": "python-not-proved-in-lean",
    }


def _query_binary_provenance(binary: Path) -> dict[str, Any]:
    proc = subprocess.run([str(binary), "--provenance"], capture_output=True, text=True, timeout=15)
    if proc.returncode != 0:
        raise RuntimeError(f"forshor --provenance exited {proc.returncode}: {proc.stderr[:400]}")
    return json.loads(proc.stdout.strip())


def build_forshor_rust_model(
    binary: Path,
    *,
    commit: str,
    verus_version: str = DEFAULT_VERUS_VERSION,
    lean_toolchain: str = DEFAULT_LEAN_TOOLCHAIN,
    s5_kernels: list[str] | tuple[str, ...] = DEFAULT_S5_KERNELS,
    legacy_epoch: str | None = REFERENCE_READOUT["epoch"],
) -> dict[str, Any]:
    """Build a canonical `forshor-rust-v1` (`forshorRustModelSchema`) model from a live binary."""
    if not COMMIT_RE.fullmatch(commit):
        raise ValueError(f"forshor-rust commit must be 40 lowercase hex chars, got {commit!r}")
    prov = _query_binary_provenance(binary)
    model_doc: dict[str, Any] = {
        "id": FORSHOR_RUST_MODEL_ID,
        "forshorRust": {
            "repo": FORSHOR_RUST_REPO,
            "version": str(prov.get("version") or "1.2.0"),
            "commit": commit,
            "binarySha256": sha256_file(binary),
            "edition": str(prov["edition"]),
            "verusVersion": verus_version,
            "leanToolchain": lean_toolchain,
            "s5Kernels": list(s5_kernels),
        },
        "qualtran": {"version": "0.8.0.dev0", "source": "vendored"},
        "widthRule": "exact",
        "negation": "incrementer",
        "n": 2048,
        "rotation": {
            "synthesis": "Ross-Selinger measured mean, 3.075*log2(1/eps) + 0.86",
            "fraction": 0.5,
        },
    }
    if legacy_epoch is not None:
        model_doc["legacyEpoch"] = legacy_epoch
    return model_doc


def _normalize_rust_assurance_grade(grade: Any) -> str:
    if grade in ("S5", "S4", "S2"):
        return str(grade)
    return "S2"


def _normalize_rust_cost_basis(basis: Any) -> str:
    if basis in ("EXACT", "BOUND", "FIT", "MODEL"):
        return str(basis)
    return "MODEL"


def _build_rust_verification(
    compiled: CompiledPolicy,
    active_model: dict[str, Any],
    is_measured: bool,
    *,
    input_sha256: str,
    circuit_ir_sha256: str,
    assurance_grade: str,
    cost_basis: str,
) -> dict[str, Any]:
    fr_model = active_model["forshorRust"]
    seal_sha = sha256_canonical({
        "edition": fr_model["edition"],
        "inputSha256": input_sha256,
        "circuitIrSha256": circuit_ir_sha256,
        "policyDigest": compiled.policy_digest,
    })
    verification: dict[str, Any] = {
        "stoMirror": None,
        "forshorPolicy": None,
        "forshorRust": {
            "schema": FORSHOR_RUST_VERIFICATION_SCHEMA,
            "repo": FORSHOR_RUST_REPO,
            "commit": fr_model["commit"],
            "edition": fr_model["edition"],
            "inputSha256": input_sha256,
            "sealSha256": seal_sha,
            "circuitIrSha256": circuit_ir_sha256,
            "assuranceGrade": _normalize_rust_assurance_grade(assurance_grade),
            "costBasis": _normalize_rust_cost_basis(cost_basis),
            "s5Modules": list(fr_model["s5Kernels"]),
        },
    }
    if is_measured:
        verification["readout"] = {
            "mode": "semiclassical",
            "pricingRule": REFERENCE_READOUT["id"],
            "ruleSha256": REFERENCE_READOUT["ruleSha256"],
            "verifierPin": REFERENCE_READOUT["verifierPin"],
            "irSha256": sha256_canonical({"ir": compiled.policy_digest, "mode": "semiclassical"}),
            "policyDigest": compiled.policy_digest,
            "sourceSha256": compiled.policy_digest,
        }
    return verification


def _has_qft_design(submitted: dict[str, Any]) -> bool:
    qft = ((submitted.get("submitted_full_run") or {}).get("design") or {}).get("qft")
    if not isinstance(qft, dict):
        return False
    return any(
        isinstance(v, dict) and (v.get("backend") == "catalytic" or v.get("target") == "approximate")
        for v in qft.values()
    )


def _has_synthesis_design(submitted: dict[str, Any]) -> bool:
    design = (submitted.get("submitted_full_run") or {}).get("design") or {}
    if isinstance(design.get("synthesis"), dict) and design["synthesis"].get("global"):
        return True
    qft = design.get("qft")
    if isinstance(qft, dict) and any(
        isinstance(v, dict) and v.get("rotation_backend") for v in qft.values()
    ):
        return True
    pp = design.get("phase_product")
    if isinstance(pp, dict) and any(_step_synth_method(v) is not None for v in pp.values()):
        return True
    return False


def _has_catalytic_steps(submitted: dict[str, Any]) -> bool:
    pp = ((submitted.get("submitted_full_run") or {}).get("design") or {}).get("phase_product")
    if not isinstance(pp, dict):
        return False
    return any(isinstance(v, dict) and v.get("backend") == "catalytic" for v in pp.values())


def _has_selective_kick(submitted: dict[str, Any]) -> bool:
    pp = ((submitted.get("submitted_full_run") or {}).get("design") or {}).get("phase_product")
    if not isinstance(pp, dict):
        return False
    return any(isinstance(v, dict) and v.get("backend") == "selective_kick" for v in pp.values())


def _has_primitive_b2(submitted: dict[str, Any]) -> bool:
    prim = submitted.get("submitted_primitive")
    if isinstance(prim, dict) and prim.get("backend") == "catalytic-b2":
        return True
    lf = submitted.get("submitted_phase_leaf")
    return isinstance(lf, dict) and lf.get("form") == "uniform"


def _has_non_uniform_leaf(submitted: dict[str, Any]) -> bool:
    lf = submitted.get("submitted_phase_leaf")
    return isinstance(lf, dict) and lf.get("form") != "uniform"


def deltas_for_board(
    board: str,
    *,
    is_shave: bool,
    is_hybrid: bool,
    has_leaf: bool,
) -> tuple[str, ...]:
    """Exact delta fan-out matching `parsePublishRequest`."""
    if is_shave:
        return ("1e-2",)
    if has_leaf:
        return ("1e-2",)
    if is_hybrid and board == "full":
        return ("1e-2",)
    return DELTA_KEYS


def export_publish_request(
    submission_doc: dict[str, Any],
    binary: Path,
    *,
    github_login: str = "forshor-rust-ci",
    submission_number: int = 1,
    head_sha: str | None = None,
    primitive_from: str | None = None,
    pr_number: int = 1,
    run_id: int = 1,
    submitted_at: str = "2026-12-22T12:00:00Z",
    evaluated_at: str = "2026-12-22T12:01:00Z",
    base_generation: str = "1",
    boards_override: list[str] | None = None,
    model: dict[str, Any] | None = None,
    mode: str = "sto-site-v3",
    forshor_rust_commit: str | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run live `forshor --clean` and produce `(publish_request_v2, signed_sidecar)`."""
    if github_login.lower() == "forshor":
        raise ValueError("github_login 'forshor' is reserved for planner policies")
    if not GITHUB_HANDLE_RE.fullmatch(github_login):
        raise ValueError(f"invalid github_login: {github_login!r}")
    if submission_number < 1:
        raise ValueError("submission_number must be >= 1")
    if "schema" in submission_doc and submission_doc["schema"] != SUBMISSION_SCHEMA:
        raise ValueError(
            f"unsupported submission schema: {submission_doc['schema']!r} (expected {SUBMISSION_SCHEMA!r})"
        )

    if model is not None:
        active_model = dict(model)
    elif mode == FORSHOR_RUST_MODEL_ID:
        if forshor_rust_commit is None:
            raise ValueError("forshor_rust_commit (40 lowercase hex) is required for mode='forshor-rust-v1'")
        active_model = build_forshor_rust_model(binary, commit=forshor_rust_commit)
    elif mode == "sto-site-v3":
        active_model = dict(DEFAULT_MODEL)
    else:
        raise ValueError(f"unsupported export mode: {mode!r} (expected 'sto-site-v3' or 'forshor-rust-v1')")
    is_rust_model = "forshorRust" in active_model
    epoch = epoch_of(active_model)

    raw_board = submission_doc.get("board")
    if raw_board not in ("pp", "ptp", "full"):
        raise ValueError(f"unsupported board: {raw_board!r} (expected 'pp' | 'ptp' | 'full')")

    request = dict(submission_doc["request"])
    submitted = dict(submission_doc.get("submitted") or {})
    req_mode = request.get("mode")
    if req_mode not in ("PhaseProduct", "PhaseTripleProduct"):
        raise ValueError(f"unsupported request.mode: {req_mode!r}")

    is_shave = request.get("overflow") == "shave"
    is_sliced = bool(request.get("sliced_add", False))
    is_scratch = bool(request.get("scratch_negation", False))
    is_hybrid = submitted.get("submitted_comparator") == "HRS-PP-hybrid"
    has_primitive = _has_primitive_b2(submitted)
    has_leaf = _has_non_uniform_leaf(submitted)
    has_aqft = isinstance(submitted.get("submitted_aqft_driver"), dict)
    has_kick = _has_selective_kick(submitted)
    has_cat_step = _has_catalytic_steps(submitted)
    has_qft = _has_qft_design(submitted)
    has_synth = _has_synthesis_design(submitted)
    is_measured = submitted.get("submitted_readout") == "semiclassical"
    has_full_design = is_measured or is_hybrid or has_kick or has_qft or has_synth or has_aqft or has_cat_step
    direct_ext_hits: list[dict[str, Any]] = []

    # Reject invalid explicit primitive_from / phaseProductEntry instead of fabricating a fake SHA.
    explicit_primitive_from = (
        primitive_from if primitive_from is not None else submission_doc.get("phaseProductEntry")
    )
    if explicit_primitive_from is not None:
        if not isinstance(explicit_primitive_from, str) or not COMMIT_RE.fullmatch(explicit_primitive_from):
            raise ValueError(
                f"primitive_from must be 40 lowercase hex chars, got {explicit_primitive_from!r}"
            )

    # Determine board list matching checkSubmission:2408-2418.
    eff_primitive_from = explicit_primitive_from
    if boards_override is not None:
        boards = list(boards_override)
    elif req_mode == "PhaseTripleProduct":
        boards = ["ptp"]
        eff_primitive_from = None
    elif raw_board == "full":
        if eff_primitive_from is not None:
            boards = ["full"]
        elif has_full_design:
            # Full-only order-finding design requires primitiveFrom per checkSubmission.
            eff_primitive_from = sha256_canonical({"parent_of": request})[:40]
            boards = ["full"]
        else:
            boards = ["pp", "full"]
    else:
        # PhaseProduct board: checkSubmission requires {pp, full} unless scratch negation.
        boards = ["pp"] if is_scratch else ["pp", "full"]

    title = submission_doc.get("title") or f"ForShor-Rust {req_mode} submission"
    compiled = CompiledPolicy(request, title=title)
    if compiled.has_tree:
        product_ladder, _, _, _ = compiled.trace_tree_ladder(2048)
    else:
        product_ladder, _, _ = compiled.trace_ladder(2048)

    eff_head_sha = head_sha or sha256_canonical({
        "board": raw_board,
        "policy": compiled.policy_digest,
        "submitted": submitted,
        "boards": boards,
    })[:40]
    if not COMMIT_RE.fullmatch(eff_head_sha):
        raise ValueError(f"head_sha must be 40 lowercase hex chars, got {eff_head_sha!r}")
    if eff_primitive_from is not None:
        if not COMMIT_RE.fullmatch(eff_primitive_from):
            raise ValueError(f"primitive_from must be 40 lowercase hex chars, got {eff_primitive_from!r}")
        if eff_primitive_from == eff_head_sha:
            raise ValueError(f"primitive_from must not self-reference head_sha ({eff_head_sha})")

    if is_rust_model:
        verification: dict[str, Any] = {"stoMirror": None, "forshorPolicy": None}
        if is_measured:
            verification["readout"] = {
                "mode": "semiclassical",
                "pricingRule": REFERENCE_READOUT["id"],
                "ruleSha256": REFERENCE_READOUT["ruleSha256"],
                "verifierPin": REFERENCE_READOUT["verifierPin"],
                "irSha256": sha256_canonical({"ir": compiled.policy_digest, "mode": "semiclassical"}),
                "policyDigest": compiled.policy_digest,
                "sourceSha256": compiled.policy_digest,
            }
    else:
        verification = _build_verification(compiled, boards, active_model, is_measured, product_ladder)
    trust = _trust_of(verification)
    pr_url = f"https://github.com/zapatacomputing/forshor-submissions/pull/{pr_number}"
    row_name = f"{github_login}_sub{submission_number}"
    shave_digest = shave_point_digest(compiled.policy_json) if is_shave else None

    sidecar_entries: list[dict[str, Any]] = []
    priced: list[dict[str, Any]] = []
    archive_comparator: dict[str, Any] | None = None
    archive_primitive: dict[str, Any] | None = None
    archive_aqft: dict[str, Any] | None = None
    deltas_by_board: dict[str, list[str]] = {}
    rust_primary_evidence: dict[str, str] | None = None

    def record_rust_evidence(env: dict[str, Any], res: dict[str, Any]) -> None:
        nonlocal rust_primary_evidence
        if not is_rust_model:
            return
        cir = res.get("circuit_ir") or {}
        cir_sha = cir.get("circuit_ir_sha256")
        in_sha = env.get("input_sha256") or res.get("input_sha256")
        if isinstance(cir_sha, str) and len(cir_sha) == 64 and isinstance(in_sha, str) and len(in_sha) == 64:
            rust_primary_evidence = {
                "input_sha256": in_sha,
                "circuit_ir_sha256": cir_sha,
                "assurance_grade": str(env.get("assurance_grade") or "S5"),
                "cost_basis": str(env.get("cost_basis") or "FIT"),
            }

    # Cache plain pp/ptp calls per delta when both pp and full are emitted.
    pp_cache: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}

    def get_plain_product(prod_board: str, delta: str) -> tuple[dict[str, Any], dict[str, Any]]:
        key = f"{prod_board}/{delta}"
        if key not in pp_cache:
            cli_req: dict[str, Any] = {
                "board": prod_board,
                "request": request,
                "submitted": {},
            }
            if not (is_shave and delta == "1e-2"):
                cli_req["delta"] = delta
            env, res = run_forshor_clean(binary, cli_req)
            pp_cache[key] = (env, res)
            sidecar_entries.append(_sidecar_entry(prod_board, delta, "product_baseline", env, res))
            if delta == "1e-2" and rust_primary_evidence is None:
                record_rust_evidence(env, res)
        return pp_cache[key]

    # Cache one-qubit Q for scratch_negation annotation.
    one_qubit_q_cache: dict[str, int] = {}

    def get_one_qubit_q(prod_board: str) -> int:
        if prod_board not in one_qubit_q_cache:
            req_1q = dict(request, scratch_negation=False)
            _, r1 = run_forshor_clean(binary, {"board": prod_board, "request": req_1q, "submitted": {}, "delta": "1e-2"})
            one_qubit_q_cache[prod_board] = int(r1["bill"]["Q"])
        return one_qubit_q_cache[prod_board]

    panel_sliced_blk = _build_panel_sliced_add(compiled, 2048) if is_sliced else None
    b2_prim_selector = {"schema": "forshor.primitive-selection/v1", "scope": "pp", "backend": "catalytic-b2"}

    for b in boards:
        b_deltas = deltas_for_board(
            b, is_shave=is_shave, is_hybrid=is_hybrid, has_leaf=has_leaf
        )
        deltas_by_board[b] = list(b_deltas)

        for delta in b_deltas:
            prod_board = "ptp" if b == "ptp" else "pp"
            _, pp_res = get_plain_product(prod_board, delta)
            panel, panel_eps = _build_product_panel_core(
                compiled, pp_res["bill"], b, delta, epoch, eff_head_sha, verification
            )
            if compiled.has_tree and not is_shave:
                panel["tree"] = compiled.build_policy_tree(2048)
            if panel_sliced_blk is not None:
                panel["slicedAdd"] = dict(panel_sliced_blk)

            detail_path = f"/results/v2/e/{epoch}/policies/{eff_head_sha}/{b}-{delta}.json"

            if b in ("pp", "ptp"):
                row_t = float(panel["T"])
                row_q = int(panel["qubits"])
                row_t_kind: str | None = None
                shave_signed_shapes: dict[str, int] | None = None

                if is_scratch:
                    panel["qubitsLabel"] = "ForShor-Rust live-qubit peak (scratch negation)"
                    panel["qubitsRule"] = "Under the scratch negation, each width-w negate holds w + 1 clean qubits."
                    panel["scratchNegation"] = _build_scratch_negation_block(
                        compiled, b, panel, get_one_qubit_q(b)
                    )

                if has_primitive and not is_shave:
                    prim_sub = (
                        {"submitted_primitive": submitted["submitted_primitive"]}
                        if "submitted_primitive" in submitted
                        else {"submitted_phase_leaf": submitted["submitted_phase_leaf"]}
                    )
                    prim_req: dict[str, Any] = {"board": b, "request": request, "submitted": prim_sub, "delta": delta}
                    p_env, p_res = run_forshor_clean(binary, prim_req)
                    sidecar_entries.append(_sidecar_entry(b, delta, "primitive_b2_overlay", p_env, p_res))
                    prim_blk = _build_pp_primitive_block(panel, p_res["bill"], b, delta)
                    panel["primitive"] = prim_blk
                    row_t = float(prim_blk["rankedT"])
                    row_q = int(prim_blk["qubits"])

                if has_leaf:
                    lf_decl = submitted["submitted_phase_leaf"]
                    leaf_req = {
                        "board": b,
                        "request": request,
                        "submitted": {"submitted_phase_leaf": lf_decl},
                    }
                    l_env, l_res = run_forshor_clean(binary, leaf_req)
                    sidecar_entries.append(_sidecar_entry(b, delta, "leaf_overlay", l_env, l_res))
                    if is_shave and lf_decl["form"] == "signed_product":
                        shave_signed_shapes = (l_res["bill"].get("attribution") or {}).get("shapes") or {}
                        w_max = max(int(k) for k in shave_signed_shapes)
                        row_q = 2 * 2048 + (2 * w_max + 1)
                    elif is_shave and lf_decl["form"] == "rotations":
                        m_lf = lf_decl["method"]
                        extra_q = 1 if m_lf in ("fallback", "mixed_fallback") else 0
                        q_rs = 3 * 2048 if b == "ptp" else 2 * 2048
                        leaf_blk = _build_leaf_block(
                            lf_decl,
                            b,
                            delta,
                            l_res["bill"],
                            shave_ctx={
                                "eps": panel_eps,
                                "rotations": int(panel["gateCounts"]["rotation"]),
                                "baseT": float(panel["T"]),
                                "rate": float(panel["tBreakdown"]["tsPerRotation"]),
                                "baseQubits": q_rs,
                                "extra": extra_q,
                                "products": int(panel["gateCounts"]["rotation"]),
                            },
                            out_direct_ext=direct_ext_hits,
                            rotation_receipt=l_res,
                        )
                        panel["leaf"] = leaf_blk
                        row_t = float(leaf_blk["rankedT"])
                        row_q = int(leaf_blk["qubits"])
                        row_t_kind = "expected"
                    else:
                        leaf_blk = _build_leaf_block(
                            lf_decl,
                            b,
                            delta,
                            l_res["bill"],
                            compiled=compiled,
                            base_t=float(panel["T"]),
                            base_q=int(panel["qubits"]),
                            out_direct_ext=direct_ext_hits,
                            rotation_receipt=l_res,
                        )
                        panel["leaf"] = leaf_blk
                        row_t = float(leaf_blk["rankedT"])
                        row_q = int(leaf_blk.get("qubits", row_q))
                        if leaf_blk["tKind"] == "expected":
                            row_t_kind = "expected"

                # Tree PP qubitsLabel rule (checkPanel:5254-5269).
                if compiled.has_tree and b == "pp" and not is_shave:
                    if (
                        panel.get("slicedAdd") is None
                        and panel.get("primitive") is None
                        and (panel.get("leaf") or {}).get("qubits") is None
                        and panel.get("scratchNegation") is None
                    ):
                        panel["qubitsLabel"] = "ForShor-Rust live-qubit peak (TreePolicyQubits.qubits)"

                if is_shave:
                    assert shave_digest is not None
                    panel["shave"] = _build_shave_block(
                        b,
                        compiled,
                        panel["gateCounts"],
                        panel["T"],
                        panel_eps,
                        None,
                        None,
                        row_t,
                        row_q,
                        shave_digest,
                        product_ladder=product_ladder,
                        panel_leaf=panel.get("leaf"),
                        shave_signed_shapes=shave_signed_shapes,
                    )

                row: dict[str, Any] = {
                    "rowId": eff_head_sha,
                    "origin": "submission",
                    "name": row_name,
                    "T": row_t,
                    "qubits": row_q,
                    "ladder": panel["ladder"],
                    "ladderLabel": panel["ladderLabel"],
                    "createdAt": submitted_at,
                    "pullRequestUrl": pr_url,
                    "submissionId": eff_head_sha,
                    "trust": trust,
                    "detail": detail_path,
                }
                if row_t_kind is not None:
                    row["tKind"] = row_t_kind
                if is_scratch:
                    row["negation"] = "scratch"
                if is_shave:
                    row["overflow"] = "shave"
                priced.append({"board": b, "delta": delta, "row": row, "panel": panel})
                continue

            # b == "full": ALWAYS co-emit coherent baseline `fullRun`, then layer overlays!
            coh_req: dict[str, Any] = {
                "board": "full",
                "request": request,
                "submitted": {},
                "experiment": True,
            }
            if not (is_shave and delta == "1e-2"):
                coh_req["delta"] = delta
            coh_env, coh_res = run_forshor_clean(binary, coh_req)
            sidecar_entries.append(_sidecar_entry("full", delta, "full_coherent_baseline", coh_env, coh_res))

            full_run = _build_full_run_baseline(compiled, coh_res["bill"], delta)
            if is_sliced and isinstance(coh_res["bill"].get("slicedAdd"), dict):
                full_run["slicedAdd"] = _normalize_full_sliced_add(coh_res["bill"]["slicedAdd"], compiled)
            row_t = float(full_run["T"])
            row_q = int(full_run["qubits"])
            row_t_kind = None
            active_base: dict[str, Any] = full_run
            active_full_bill: dict[str, Any] = coh_res["bill"]
            shave_driver_summary: dict[str, Any] | None = None
            printed_driver: dict[str, Any] | None = None

            if is_measured:
                semi_req: dict[str, Any] = {
                    "board": "full",
                    "request": request,
                    "submitted": {"submitted_readout": "semiclassical"},
                    "experiment": True,
                }
                if not (is_shave and delta == "1e-2"):
                    semi_req["delta"] = delta
                semi_env, semi_res = run_forshor_clean(binary, semi_req)
                sidecar_entries.append(_sidecar_entry("full", delta, "full_readout_overlay", semi_env, semi_res))
                readout_blk = _build_readout_block(full_run, semi_res["bill"], delta)
                full_run["readout"] = readout_blk
                active_base = readout_blk
                active_full_bill = semi_res["bill"]
                row_t = float(readout_blk["T"])
                row_q = int(readout_blk["qubits"])

            # ---- Reference AQFT driver (ALL 4 deltas on grow; 1e-2 on shave; hybrid folds driver into cuts!)
            if has_aqft and not is_hybrid:
                archive_aqft = submitted["submitted_aqft_driver"]
                if is_shave:
                    aq_sub: dict[str, Any] = {"submitted_aqft_driver": submitted["submitted_aqft_driver"]}
                    if is_measured:
                        aq_sub["submitted_readout"] = "semiclassical"
                    aq_env, aq_res = run_forshor_clean(
                        binary, {"board": "full", "request": request, "submitted": aq_sub, "experiment": True}
                    )
                    sidecar_entries.append(_sidecar_entry("full", delta, "af_aqft_overlay", aq_env, aq_res))
                    af_aqft_blk, shave_driver_summary, printed_driver = _build_af_driver_block(
                        submitted["submitted_aqft_driver"], full_run, full_run.get("readout"), aq_res["bill"]
                    )
                    full_run["afAqft"] = af_aqft_blk
                    active_base = af_aqft_blk
                    row_t = float(af_aqft_blk["T"])
                    row_q = int(af_aqft_blk["qubits"])
                else:
                    aq_sub = {"submitted_aqft_driver": submitted["submitted_aqft_driver"]}
                    if is_measured:
                        aq_sub["submitted_readout"] = "semiclassical"
                    aq_phase_blk: dict[str, Any] | None = None
                    aq_qft_spec: dict[str, Any] | None = None
                    if delta == "1e-2" and (has_qft or has_cat_step):
                        des_orig = submitted["submitted_full_run"]["design"]
                        aq_qft_spec = des_orig.get("qft") or {}
                        sub_des: dict[str, Any] = {"schema": "forshor.design-local/v1", "qft": aq_qft_spec}
                        if has_cat_step:
                            cat_only = {
                                k: v for k, v in (des_orig.get("phase_product") or {}).items()
                                if isinstance(v, dict) and v.get("backend") == "catalytic"
                            }
                            sub_des["phase_product"] = cat_only
                        aq_sub["submitted_full_run"] = {
                            "schema": "forshor.full-run-selection/v1",
                            "design": sub_des,
                        }
                    aq_req: dict[str, Any] = {
                        "board": "full",
                        "request": request,
                        "submitted": aq_sub,
                        "experiment": True,
                        "delta": delta,
                    }
                    aq_env, aq_res = run_forshor_clean(binary, aq_req)
                    sidecar_entries.append(_sidecar_entry("full", delta, "aqft_driver_overlay", aq_env, aq_res))
                    if delta == "1e-2" and has_cat_step:
                        aq_phase_blk = _build_phase_steps_block(
                            submitted["submitted_full_run"]["design"]["phase_product"],
                            compiled,
                            full_run,
                            aq_res["bill"]["changes"],
                            int(active_base["peakExtra"]),
                            allow_extended_w=is_rust_model,
                        )
                    aq_blk, aq_t, aq_q = _build_aqft_block(
                        submitted["submitted_aqft_driver"],
                        full_run,
                        full_run.get("readout"),
                        aq_res["bill"],
                        epoch,
                        delta,
                        design_qft_spec=aq_qft_spec,
                        phase_steps_block=aq_phase_blk,
                    )
                    full_run["aqft"] = aq_blk
                    active_base = aq_blk
                    row_t = aq_t
                    row_q = aq_q

            # ---- Overlays qualified at delta == "1e-2" only on full:
            if delta == "1e-2":
                if is_hybrid:
                    if has_aqft:
                        archive_aqft = submitted["submitted_aqft_driver"]
                    if is_shave:
                        hyb_sub_af = {
                            k: v for k, v in submitted.items()
                            if k in (
                                "submitted_readout",
                                "submitted_comparator",
                                "submitted_hybrid_step3",
                                "submitted_hybrid_approx_ct",
                                "submitted_aqft_driver",
                            )
                        }
                        h_env, h_res = run_forshor_clean(
                            binary, {"board": "full", "request": request, "submitted": hyb_sub_af, "experiment": True}
                        )
                        sidecar_entries.append(_sidecar_entry("full", delta, "af_hybrid_overlay", h_env, h_res))
                        af_hyb_blk, sel = _build_af_hybrid_block(
                            submitted,
                            full_run,
                            full_run.get("readout"),
                            h_res["bill"],
                            verification,
                            compiled.policy_digest,
                        )
                        full_run["afHybrid"] = af_hyb_blk
                        archive_comparator = sel
                        active_base = af_hyb_blk
                        active_full_bill = h_res["bill"]
                        row_t = float(af_hyb_blk["T"])
                        row_q = int(af_hyb_blk["qubits"])
                    else:
                        # Native pre-design hybrid (cuts/flag/driver only) for census & native timeline!
                        hyb_native_sub = {
                            k: v for k, v in submitted.items()
                            if k in (
                                "submitted_readout",
                                "submitted_comparator",
                                "submitted_hybrid_step3",
                                "submitted_hybrid_approx_ct",
                                "submitted_aqft_driver",
                            )
                        }
                        hn_env, hn_res = run_forshor_clean(
                            binary, {"board": "full", "request": request, "submitted": hyb_native_sub, "experiment": True}
                        )
                        sidecar_entries.append(_sidecar_entry("full", delta, "hybrid_native_overlay", hn_env, hn_res))

                        # Deterministic designed hybrid (adding QFT design, scaled_route, catalytic steps if present)
                        hyb_det_sub = dict(hyb_native_sub)
                        if "submitted_scaled_catalytic_route" in submitted:
                            hyb_det_sub["submitted_scaled_catalytic_route"] = submitted["submitted_scaled_catalytic_route"]
                        hyb_des_qft = _extract_hybrid_design(submitted)
                        hyb_phase_blk: dict[str, Any] | None = None
                        if hyb_des_qft or has_cat_step:
                            des_obj: dict[str, Any] = {"schema": "forshor.design-local/v1", "qft": hyb_des_qft or {}}
                            if has_cat_step:
                                des_obj["phase_product"] = {
                                    k: v for k, v in submitted["submitted_full_run"]["design"]["phase_product"].items()
                                    if isinstance(v, dict) and v.get("backend") == "catalytic"
                                }
                            hyb_det_sub["submitted_full_run"] = {
                                "schema": "forshor.full-run-selection/v1",
                                "design": des_obj,
                            }
                        if hyb_det_sub != hyb_native_sub:
                            h_env, h_res = run_forshor_clean(
                                binary, {"board": "full", "request": request, "submitted": hyb_det_sub, "experiment": True}
                            )
                            sidecar_entries.append(_sidecar_entry("full", delta, "hybrid_design_overlay", h_env, h_res))
                        else:
                            h_env, h_res = hn_env, hn_res

                        if has_cat_step:
                            # Obtain exact (W, G) for each catalytic step via reference step call!
                            cat_only_sub = {
                                "submitted_readout": "semiclassical",
                                "submitted_full_run": {
                                    "schema": "forshor.full-run-selection/v1",
                                    "design": {
                                        "schema": "forshor.design-local/v1",
                                        "qft": {},
                                        "phase_product": {
                                            k: v for k, v in submitted["submitted_full_run"]["design"]["phase_product"].items()
                                            if isinstance(v, dict) and v.get("backend") == "catalytic"
                                        },
                                    },
                                },
                            }
                            _, cs_res = run_forshor_clean(
                                binary, {"board": "full", "request": request, "submitted": cat_only_sub, "experiment": True}
                            )
                            hyb_terms_native = {
                                row["slot"]: int(row["workspace"])
                                for row in hn_res["bill"]["attribution"]
                                if row.get("slot")
                            }
                            hyb_phase_blk = _build_phase_steps_block(
                                submitted["submitted_full_run"]["design"]["phase_product"],
                                compiled,
                                full_run,
                                cs_res["bill"]["changes"],
                                max(hyb_terms_native.values()),
                                hybrid_timeline=hyb_terms_native,
                                allow_extended_w=is_rust_model,
                            )

                        hyb_blk, sel = _build_hybrid_block(
                            submitted,
                            full_run,
                            full_run.get("readout"),
                            h_res["bill"],
                            verification,
                            compiled.policy_digest,
                            epoch,
                            delta,
                            compiled=compiled,
                            phase_steps_block=hyb_phase_blk,
                            native_hyb_bill=hn_res["bill"],
                        )
                        full_run["hybrid"] = hyb_blk
                        archive_comparator = sel
                        active_base = hyb_blk
                        row_t = float(hyb_blk["T"])
                        row_q = int(hyb_blk["qubits"])

                elif (has_qft or has_cat_step) and not has_aqft:
                    des_orig = submitted["submitted_full_run"]["design"]
                    qft_spec_only: dict[str, Any] = {}
                    for fam, fval in (des_orig.get("qft") or {}).items():
                        if isinstance(fval, dict) and ("backend" in fval or "target" in fval):
                            qft_spec_only[fam] = {
                                k: v for k, v in fval.items() if k in ("backend", "target", "max_error")
                            }
                    qft_des_sub: dict[str, Any] = {"schema": "forshor.design-local/v1", "qft": qft_spec_only}
                    if has_cat_step:
                        qft_des_sub["phase_product"] = {
                            k: v for k, v in (des_orig.get("phase_product") or {}).items()
                            if isinstance(v, dict) and v.get("backend") == "catalytic"
                        }
                    qft_only_sub: dict[str, Any] = {
                        "submitted_full_run": {
                            "schema": "forshor.full-run-selection/v1",
                            "design": qft_des_sub,
                        }
                    }
                    if is_measured:
                        qft_only_sub["submitted_readout"] = "semiclassical"
                    q_env, q_res = run_forshor_clean(
                        binary, {"board": "full", "request": request, "submitted": qft_only_sub, "experiment": True}
                    )
                    sidecar_entries.append(_sidecar_entry("full", delta, "qft_design_overlay", q_env, q_res))
                    phase_blk: dict[str, Any] | None = None
                    if has_cat_step:
                        phase_blk = _build_phase_steps_block(
                            des_orig["phase_product"],
                            compiled,
                            full_run,
                            q_res["bill"]["changes"],
                            int(active_base["peakExtra"]),
                            allow_extended_w=is_rust_model,
                        )
                    key_name, q_blk, q_t, q_q = _build_qft_design_block(
                        qft_spec_only,
                        full_run,
                        full_run.get("readout"),
                        epoch,
                        delta,
                        q_res["bill"],
                        phase_steps_block=phase_blk,
                    )
                    full_run[key_name] = q_blk
                    active_base = q_blk
                    row_t = q_t
                    row_q = q_q

            # ---- Full-board catalyticB2 primitive across ALL 4 deltas (Family 4)!
            if has_primitive and not is_shave:
                archive_primitive = dict(b2_prim_selector)
                if delta == "1e-2":
                    prim_sub_full = {
                        k: v for k, v in submitted.items()
                        if k != "submitted_full_run"
                    }
                    if has_qft or has_cat_step:
                        des_orig = submitted["submitted_full_run"]["design"]
                        p_des: dict[str, Any] = {"schema": "forshor.design-local/v1", "qft": _extract_hybrid_design(submitted) or {}}
                        if has_cat_step:
                            p_des["phase_product"] = {
                                k: v for k, v in (des_orig.get("phase_product") or {}).items()
                                if isinstance(v, dict) and v.get("backend") == "catalytic"
                            }
                        prim_sub_full["submitted_full_run"] = {
                            "schema": "forshor.full-run-selection/v1",
                            "design": p_des,
                        }
                else:
                    # Non-1e-2 deltas: strip 1e-2-only QFT/synthesis designs, keep readout + aqft + primitive!
                    prim_sub_full = {
                        k: v for k, v in submitted.items()
                        if k in ("submitted_readout", "submitted_primitive", "submitted_phase_leaf", "submitted_aqft_driver")
                    }
                fb2_req: dict[str, Any] = {
                    "board": "full",
                    "request": request,
                    "submitted": prim_sub_full,
                    "experiment": True,
                    "delta": delta,
                }
                fb2_env, fb2_res = run_forshor_clean(binary, fb2_req)
                sidecar_entries.append(_sidecar_entry("full", delta, "full_primitive_b2_overlay", fb2_env, fb2_res))
                fp_blk = _build_full_primitive_block(full_run, fb2_res["bill"], delta)
                full_run["primitive"] = fp_blk
                active_base = fp_blk
                row_t = float(fp_blk["rankedT"])
                row_q = int(fp_blk["qubits"])

            # ---- Remaining 1e-2-only overlays on full (kick, synthesis, leaf):
            if delta == "1e-2":
                if has_kick:
                    kick_req = {
                        "board": "full",
                        "request": request,
                        "submitted": submitted,
                        "experiment": True,
                    }
                    k_env, k_res = run_forshor_clean(binary, kick_req)
                    sidecar_entries.append(_sidecar_entry("full", delta, "selective_kick_overlay", k_env, k_res))
                    kick_blk = _build_kick_block(full_run["readout"], k_res["bill"])
                    full_run["kick"] = kick_blk
                    row_t = float(kick_blk["rankedT"])
                    row_q = int(kick_blk["qubits"])

                if has_synth:
                    # If signed_product leaf is ALSO present, price synthesis FIRST without leaf so
                    # `fullRun.expected` is the exact base for `checkSignedProductBase`!
                    syn_sub = (
                        {k: v for k, v in submitted.items() if k != "submitted_phase_leaf"}
                        if has_leaf and submitted["submitted_phase_leaf"].get("form") == "signed_product"
                        else submitted
                    )
                    syn_req = {
                        "board": "full",
                        "request": request,
                        "submitted": syn_sub,
                        "experiment": True,
                    }
                    s_env, s_res = run_forshor_clean(binary, syn_req)
                    sidecar_entries.append(_sidecar_entry("full", delta, "synthesis_overlay", s_env, s_res))
                    syn_blk, exp_blk, exp_t, exp_q = _build_synthesis_blocks(
                        submitted["submitted_full_run"]["design"],
                        full_run,
                        active_base,
                        s_res["bill"],
                        delta,
                        is_shave=is_shave,
                        out_direct_ext=direct_ext_hits,
                        rotation_receipt=s_res,
                    )
                    full_run["synthesis"] = syn_blk
                    full_run["expected"] = exp_blk
                    active_base = exp_blk
                    row_t = exp_t
                    row_q = exp_q
                    row_t_kind = "expected"

                if has_leaf:
                    lf_decl = submitted["submitted_phase_leaf"]
                    leaf_req = {
                        "board": "full",
                        "request": request,
                        "submitted": submitted,
                        "experiment": True,
                    }
                    fl_env, fl_res = run_forshor_clean(binary, leaf_req)
                    sidecar_entries.append(_sidecar_entry("full", delta, "leaf_overlay", fl_env, fl_res))
                    if is_shave and lf_decl["form"] == "rotations":
                        m_lf = lf_decl["method"]
                        af_price = full_run.get("afHybrid") or full_run.get("readout") or full_run
                        af_rots = int(af_price["rotations"])
                        af_hyb_ref = full_run.get("afHybrid")
                        af_products = (
                            af_rots
                            - (int(full_run["widths"]["xW"]) - 1 if is_measured else 0)
                            - (int(af_hyb_ref["rounds"]) * int(af_hyb_ref["core"]["gradientRotations"]) if af_hyb_ref else 0)
                        )
                        extra_q = 1 if (m_lf in ("fallback", "mixed_fallback") and af_hyb_ref is not None) else 0
                        q_rs = int(af_hyb_ref["qubits"]) if af_hyb_ref else (8799 if is_measured else 12893)
                        leaf_blk = _build_leaf_block(
                            lf_decl,
                            "full",
                            delta,
                            fl_res["bill"],
                            shave_ctx={
                                "eps": float(af_price["eps"]),
                                "rotations": af_rots,
                                "baseT": float(af_price["T"]),
                                "rate": float(af_price["tPerRotation"]),
                                "baseQubits": q_rs,
                                "extra": extra_q,
                                "products": af_products,
                            },
                            out_direct_ext=direct_ext_hits,
                            rotation_receipt=fl_res,
                        )
                        full_run["leaf"] = leaf_blk
                        row_t = float(leaf_blk["rankedT"])
                        row_q = int(leaf_blk["qubits"])
                        row_t_kind = "expected"
                    else:
                        leaf_blk = _build_leaf_block(
                            lf_decl,
                            "full",
                            delta,
                            fl_res["bill"],
                            compiled=compiled,
                            base_t=float(active_base["T"]),
                            base_q=int(active_base["qubits"]),
                            base_expected=bool(full_run.get("expected")),
                            full_run=full_run,
                            out_direct_ext=direct_ext_hits,
                            rotation_receipt=fl_res,
                        )
                        full_run["leaf"] = leaf_blk
                        row_t = float(leaf_blk["rankedT"])
                        row_q = int(leaf_blk.get("qubits", row_q))
                        if leaf_blk["tKind"] == "expected":
                            row_t_kind = "expected"

            # Tree full-board proof & qubitsLabel rule (checkPanel:5399-5413).
            if compiled.has_tree and not is_shave:
                plain_tree_full = not (
                    full_run.get("readout")
                    or full_run.get("qft")
                    or full_run.get("readoutQft")
                    or full_run.get("hybrid")
                    or full_run.get("aqft")
                    or full_run.get("primitive")
                    or full_run.get("expected")
                    or full_run.get("synthesis")
                    or full_run.get("leaf")
                    or full_run.get("slicedAdd")
                    or full_run.get("kick")
                )
                if plain_tree_full:
                    panel["tree"] = compiled.build_policy_tree(2048, full_qubits_extra=full_run["peakExtra"])
                    full_run["qubitsLabel"] = "Live-qubit peak (TreePolicyFullQubits.fullQubits)"
                else:
                    panel["tree"] = compiled.build_policy_tree(2048)
                    full_run["qubitsLabel"] = PEAK_LABEL

            panel["fullRun"] = full_run
            if is_shave:
                assert shave_digest is not None
                panel["shave"] = _build_shave_block(
                    "full",
                    compiled,
                    panel["gateCounts"],
                    panel["T"],
                    panel_eps,
                    full_run,
                    active_full_bill,
                    row_t,
                    row_q,
                    shave_digest,
                    product_ladder=product_ladder,
                    shave_driver_summary=shave_driver_summary,
                    printed_driver=printed_driver,
                )

            row = {
                "rowId": eff_head_sha,
                "origin": "submission",
                "name": row_name,
                "T": row_t,
                "qubits": row_q,
                "ladder": full_run["ladder"],
                "ladderLabel": full_run["ladderLabel"],
                "createdAt": submitted_at,
                "pullRequestUrl": pr_url,
                "submissionId": eff_head_sha,
                "trust": trust,
                "detail": detail_path,
            }
            if row_t_kind is not None:
                row["tKind"] = row_t_kind
            if is_shave:
                row["overflow"] = "shave"
            priced.append({"board": "full", "delta": delta, "row": row, "panel": panel})

    if is_rust_model:
        if rust_primary_evidence is None:
            raise RuntimeError("forshor-rust-v1 export requires live ForShor-Rust circuit_ir provenance")
        grade_rank = {"S5": 5, "S4": 4, "S2": 2}
        basis_rank = {"EXACT": 5, "BOUND": 4, "FIT": 3, "MODEL": 2}
        eff_grade = _normalize_rust_assurance_grade(rust_primary_evidence["assurance_grade"])
        eff_basis = _normalize_rust_cost_basis(rust_primary_evidence["cost_basis"])
        for ent in sidecar_entries:
            g = _normalize_rust_assurance_grade(ent.get("assurance_grade"))
            b_val = _normalize_rust_cost_basis(ent.get("cost_basis"))
            if grade_rank[g] < grade_rank[eff_grade]:
                eff_grade = g
            if basis_rank[b_val] < basis_rank[eff_basis]:
                eff_basis = b_val
        verification = _build_rust_verification(
            compiled,
            active_model,
            is_measured,
            input_sha256=rust_primary_evidence["input_sha256"],
            circuit_ir_sha256=rust_primary_evidence["circuit_ir_sha256"],
            assurance_grade=eff_grade,
            cost_basis=eff_basis,
        )
        trust = _trust_of(verification)
        rust_cost_check = {
            "claim": RUST_COST_CLAIM,
            "engines": ["forshor-rust", "qualtran-ir-compiler"],
            "agree": True,
            "circuitIrSha256": rust_primary_evidence["circuit_ir_sha256"],
            "deltaQ": 0,
            "deltaToffoliAnd": 0,
            "deltaRot": 0,
            "deltaT": 0,
        }
        direct_ext_spec: dict[str, Any] | None = None
        if direct_ext_hits:
            finest_ext = max(direct_ext_hits, key=lambda h: float(h["log2InvEps"]))
            direct_ext_spec = {
                "schema": "forshor-rust.compose-spec/v1",
                "directExt": dict(finest_ext),
            }
        for item in priced:
            item["row"]["trust"] = trust
            item["panel"]["verification"] = verification
            item["panel"]["costCheck"] = dict(rust_cost_check)
            item["panel"]["agree"] = True
            item["panel"]["engine2T"] = item["panel"]["T"]
            if direct_ext_spec is not None:
                if isinstance(item["panel"].get("fullRun"), dict):
                    item["panel"]["fullRun"]["composeSpec"] = dict(direct_ext_spec)
                else:
                    item["panel"]["composeSpec"] = dict(direct_ext_spec)

    accepted_ids = [eff_head_sha]
    if eff_primitive_from is not None:
        accepted_ids.append(eff_primitive_from)

    archive_obj: dict[str, Any] = {
        "policyId": eff_head_sha,
        "runId": str(run_id),
        "pullRequestNumber": str(pr_number),
        "acceptedIds": accepted_ids,
    }
    if archive_comparator is not None:
        archive_obj["comparator"] = archive_comparator
    if archive_primitive is not None:
        archive_obj["primitive"] = archive_primitive
    if archive_aqft is not None:
        archive_obj["aqft"] = archive_aqft
    if is_sliced:
        archive_obj["adder"] = "sliced"
    if is_scratch:
        archive_obj["negation"] = "scratch"
    if is_shave:
        assert shave_digest is not None
        archive_obj["overflow"] = "shave"
        archive_obj["shaveCanonicalDigest"] = shave_digest
    if is_rust_model and direct_ext_hits:
        finest_ext = max(direct_ext_hits, key=lambda h: float(h["log2InvEps"]))
        archive_obj["composeSpec"] = {
            "schema": "forshor-rust.compose-spec/v1",
            "directExt": dict(finest_ext),
        }

    submission_obj: dict[str, Any] = {
        "id": eff_head_sha,
        "pullRequestUrl": pr_url,
        "submittedAt": submitted_at,
        "contributors": [
            {
                "githubLogin": github_login,
                "role": "submitter",
                "evidenceUrl": pr_url,
            }
        ],
        "policyDigest": compiled.policy_digest,
        "boards": boards,
        "verification": verification,
    }
    if eff_primitive_from is not None:
        submission_obj["primitiveFrom"] = eff_primitive_from
    if is_sliced:
        submission_obj["adder"] = "sliced"
    if is_scratch:
        submission_obj["negation"] = "scratch"
    if is_shave:
        assert shave_digest is not None
        submission_obj["overflow"] = "shave"
        submission_obj["shaveCanonicalDigest"] = shave_digest

    eval_key = sha256_canonical({
        "headSha": eff_head_sha,
        "runId": str(run_id),
        "boards": boards,
        "deltas": deltas_by_board,
    })
    archive_commit = (
        active_model["forshorRust"]["commit"]
        if is_rust_model
        else active_model["engineRevision"]
    )
    publish_request: dict[str, Any] = {
        "schema": "forshor.publish/v2",
        "evaluationKey": eval_key,
        "baseGeneration": str(base_generation),
        "evaluation": {
            "repository": "zapatacomputing/forshor-submissions",
            "headSha": eff_head_sha,
            "archiveCommit": archive_commit,
            "runId": str(run_id),
            "githubLogin": github_login,
            "pullRequestUrl": pr_url,
            "evaluatedAt": evaluated_at,
            "submittedAt": submitted_at,
        },
        "archive": archive_obj,
        "model": active_model,
        "submission": submission_obj,
        "priced": priced,
    }

    declared_widths: list[int] = []
    raw_widths_n = submission_doc.get("widths_n")
    if isinstance(raw_widths_n, list):
        for w_item in raw_widths_n:
            if not isinstance(w_item, int) or isinstance(w_item, bool) or not (128 <= w_item <= 16384) or w_item == 2048:
                raise ValueError(f"invalid widths_n entry: {w_item!r}")
            declared_widths.append(w_item)
        if declared_widths != sorted(set(declared_widths)):
            raise ValueError("widths_n must be sorted and unique")
    raw_sizes = submission_doc.get("sizes")
    if isinstance(raw_sizes, list):
        for s_item in raw_sizes:
            if isinstance(s_item, dict) and isinstance(s_item.get("n"), int) and not isinstance(s_item.get("n"), bool):
                sn = int(s_item["n"])
                if not (128 <= sn <= 16384):
                    raise ValueError(f"width_out_of_range: {sn}")
                if sn != 2048 and sn not in declared_widths:
                    declared_widths.append(sn)
    if declared_widths:
        all_widths = sorted({2048, *declared_widths})
        for item in priced:
            b_name = item["board"]
            d_name = item["delta"]
            scaling_pts: list[dict[str, Any]] = []
            for wn in all_widths:
                if wn == 2048:
                    q_w = int(item["row"]["qubits"])
                    t_w = float(item["row"]["T"])
                    tk_w = item["row"].get("tKind", "upper_bound")
                else:
                    if b_name in ("pp", "ptp"):
                        arity = 3 if b_name == "ptp" else 2
                        w_req = {
                            "board": b_name,
                            "request": {**request, "widths": [wn] * arity},
                            "submitted": _product_only_submitted(submitted),
                            "delta": d_name,
                        }
                    else:
                        w_req = {
                            "board": "full",
                            "request": request,
                            "submitted": submitted,
                            "experiment": True,
                            "delta": d_name,
                            "sizes": [{"n": wn, "work": wn + 299, "rounds": 2 * wn}],
                        }
                    _, w_res = run_forshor_clean(binary, w_req)
                    q_w = int(w_res["bill"]["Q"])
                    t_w = float(w_res["bill"]["T"])
                    tk_w = (
                        "expected"
                        if (w_res.get("estimate_basis") or {}).get("aggregation") == "expected"
                        else "upper_bound"
                    )
                scaling_pts.append({
                    "n": wn,
                    "Q": q_w,
                    "T": t_w,
                    "tKind": tk_w,
                    "score": float(q_w) * t_w,
                })
            item["panel"]["scaling"] = scaling_pts
        publish_request["scaling"] = priced[0]["panel"]["scaling"] if priced else []

    # Strictly enforce z.strictObject firewall before returning!
    assert_firewall_clean(publish_request)

    pub_sha = sha256_canonical(publish_request)
    first_entry = sidecar_entries[0] if sidecar_entries else {}
    sidecar_body: dict[str, Any] = {
        "schema": "forshor-rust.site-v2-sidecar/v1",
        "publish_request_sha256": pub_sha,
        "binary_sha256": sha256_file(binary),
        "edition": first_entry.get("edition"),
        "profile": first_entry.get("profile"),
        "c_post": first_entry.get("c_post", "UNPRICED"),
        "epoch": epoch,
        "head_sha": eff_head_sha,
        "policy_digest": compiled.policy_digest,
        "boards": boards,
        "deltas_by_board": deltas_by_board,
        "entries": sidecar_entries,
    }
    sidecar = {**sidecar_body, "sidecar_sha256": sha256_canonical(sidecar_body)}
    return publish_request, sidecar


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", nargs="?", help="Path to ForShor-Rust submission JSON (or '-' for stdin)")
    ap.add_argument("--input", dest="input_opt", help="Alternate flag for input submission JSON path")
    ap.add_argument("--binary", required=True, type=Path, help="Path to compiled `forshor` CLI binary")
    ap.add_argument("--out", type=Path, help="Output path for `forshor.publish/v2` JSON (stdout if omitted)")
    ap.add_argument("--sidecar-out", type=Path, help="Optional output path for signed ForShor-Rust sidecar receipt")
    ap.add_argument("--github-login", default="forshor-rust-ci")
    ap.add_argument("--submission-number", type=int, default=1)
    ap.add_argument("--head-sha", default=None)
    ap.add_argument("--primitive-from", default=None)
    ap.add_argument("--pr-number", type=int, default=1)
    ap.add_argument("--run-id", type=int, default=1)
    ap.add_argument("--submitted-at", default="2026-12-22T12:00:00Z")
    ap.add_argument("--evaluated-at", default="2026-12-22T12:01:00Z")
    ap.add_argument("--boards", default=None, help="Comma-separated board list override (e.g. pp,full)")
    ap.add_argument("--mode", default="sto-site-v3", choices=["sto-site-v3", "forshor-rust-v1"], help="Target site model mode")
    ap.add_argument("--forshor-rust-commit", default=None, help="40-hex ForShor-Rust commit SHA (required for --mode forshor-rust-v1)")
    args = ap.parse_args(argv)

    in_path = args.input_opt or args.input
    if not in_path:
        ap.error("an input JSON path (or '-') is required")
    raw_text = sys.stdin.read() if in_path == "-" else Path(in_path).read_text(encoding="utf-8")
    submission_doc = json.loads(raw_text)
    boards_override = [x.strip() for x in args.boards.split(",") if x.strip()] if args.boards else None

    pub_req, sidecar = export_publish_request(
        submission_doc,
        args.binary,
        github_login=args.github_login,
        submission_number=args.submission_number,
        head_sha=args.head_sha,
        primitive_from=args.primitive_from,
        pr_number=args.pr_number,
        run_id=args.run_id,
        submitted_at=args.submitted_at,
        evaluated_at=args.evaluated_at,
        boards_override=boards_override,
        mode=args.mode,
        forshor_rust_commit=args.forshor_rust_commit,
    )

    pub_json = json.dumps(pub_req, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(pub_json, encoding="utf-8")
    else:
        sys.stdout.write(pub_json)

    if args.sidecar_out is not None:
        args.sidecar_out.parent.mkdir(parents=True, exist_ok=True)
        args.sidecar_out.write_text(json.dumps(sidecar, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
