#!/usr/bin/env python3
"""Live end-to-end test suite for `tools/export_site_v2.py` against the REAL
the site's v2 JSON Schemas AND TypeScript Zod `parsePublishRequest` / `checkPanel`.

Builds a temporary `forshor` binary inside a `tempfile.TemporaryDirectory()`
(unless `--binary` is provided), runs live `forshor --clean --envelope-v2` across ALL 3
ForShor.ai challenges (`pp`, `ptp`, `full`) and overlays (`readout`, `hybrid`, `leaf`,
`shave`, `readoutQft`, `synthesis`, `kick`), validates EVERY payload against:
  1. `$SITE_REPO/contracts/v2/publish-request.schema.json` + `policy-panel.schema.json`
     (both Python `jsonschema` Draft 2020-12 AND the site's `Ajv2020`), AND
  2. The REAL TypeScript `parsePublishRequest`, `checkPanel`, and `verifyEpoch` in
     `$SITE_REPO/src/contracts/results-v2.ts` executed strictly read-only via
     `$SITE_REPO/node_modules/.bin/tsx` using a temporary script outside the site checkout.
Also runs adversarial negative controls (smuggled `c_post`/`T_num`/`T_den`, non-`1e-2`
deltas on `shave`/`hybrid`/`leaf`, tampered level sums, and sidecar signature checks),
and cleans up the temporary binary directory afterward.
"""
from __future__ import annotations

import argparse
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
WS = HERE.parent
sys.path.insert(0, str(HERE))
import export_site_v2 as exp  # noqa: E402

OPERATIONAL_PIN = "418d77d2540f070c0623e456d160221189027275"
MODEL_PIN = "21e129aeefc0fd1bbb8fa63402f5799af2490788"


def test_readout_verifier_pin_is_the_operational_pin_and_the_model_pin_is_frozen():
    """The exporter's reference readout names the operational ForShor pin (the literal forshor-submissions reads from
    `evaluation/policy-trees.json`; this tool has no such import, so this test pins it) and the frozen model pin is
    unchanged."""
    assert exp.REFERENCE_READOUT["verifierPin"] == OPERATIONAL_PIN
    assert exp.DEFAULT_MODEL["forshor"]["pin"] == MODEL_PIN != OPERATIONAL_PIN


def resolve_site_repo(override: Path | None = None) -> Path:
    if override is not None:
        p = override.expanduser().resolve()
    else:
        raw = os.environ.get("SITE_REPO", "").strip()
        if not raw:
            raise RuntimeError("set SITE_REPO to the site checkout or pass --site-repo <path>")
        p = Path(raw).expanduser().resolve()
    if not p.is_dir():
        raise RuntimeError(f"site repo not found at {p}")
    return p


def _find_site_node_modules(site_repo: Path) -> Path:
    direct = site_repo / "node_modules"
    if (direct / ".bin/tsx").is_file():
        return direct
    # Read-only lookup of the main repository's node_modules when site_repo is a git worktree.
    proc = subprocess.run(
        ["git", "-C", str(site_repo), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        timeout=15,
    )
    if proc.returncode == 0:
        common = Path(proc.stdout.strip())
        if not common.is_absolute():
            common = (site_repo / common).resolve()
        cand = common.parent / "node_modules"
        if (cand / ".bin/tsx").is_file():
            return cand
    raise RuntimeError(f"tsx binary not found under {site_repo}/node_modules")


def prepare_readonly_v21_site_view(site_repo: Path, td_path: Path) -> Path:
    """Return a strictly read-only directory containing the v2.1 site contract + `node_modules`.

    Never modifies `site_repo`. If `site_repo`'s checked-out branch predates `forshorRustModelSchema`
    but the repo has `refs/remotes/vm/feat/forshor-rust-v21-epoch` or `feat/forshor-rust-v21-epoch-v2`,
    extracts that commit via `git archive` into `td_path` and symlinks `node_modules` inside `td_path`.
    """
    nm = _find_site_node_modules(site_repo)
    rv2 = site_repo / "src/contracts/results-v2.ts"
    has_v21 = rv2.is_file() and ("forshorRustModelSchema" in rv2.read_text(encoding="utf-8"))
    if has_v21 and (site_repo / "node_modules/.bin/tsx").is_file():
        return site_repo

    view = td_path / "site_v21_view"
    view.mkdir(parents=True, exist_ok=True)
    if has_v21:
        for sub in ("src", "contracts", "scripts", "package.json", "tsconfig.json"):
            src = site_repo / sub
            if src.exists():
                if src.is_dir():
                    shutil.copytree(src, view / sub)
                else:
                    shutil.copy2(src, view / sub)
        os.symlink(nm, view / "node_modules")
        return view

    # Read-only git archive from the v2.1 ref inside site_repo (zero mutations to site_repo!).
    ref_chosen: str | None = None
    for cand_ref in (
        "refs/remotes/vm/feat/forshor-rust-v21-epoch",
        "refs/heads/feat/forshor-rust-v21-epoch-v2",
        "refs/heads/feat/forshor-rust-v21-epoch",
    ):
        chk = subprocess.run(
            ["git", "-C", str(site_repo), "rev-parse", "--verify", "--quiet", cand_ref],
            capture_output=True,
            text=True,
            timeout=15,
        )
        if chk.returncode == 0:
            ref_chosen = cand_ref
            break
    if ref_chosen is None:
        raise RuntimeError(
            f"{site_repo} does not have v2.1 forshorRustModelSchema checked out or in v2.1 refs"
        )
    arch = subprocess.run(
        ["git", "-C", str(site_repo), "archive", ref_chosen, "src", "contracts", "scripts", "package.json", "tsconfig.json"],
        capture_output=True,
        timeout=30,
    )
    if arch.returncode != 0:
        raise RuntimeError(f"git archive {ref_chosen} failed: {arch.stderr.decode(errors='replace')}")
    import io as _io
    import tarfile as _tarfile
    with _tarfile.open(fileobj=_io.BytesIO(arch.stdout), mode="r:") as tf:
        tf.extractall(path=view)
    os.symlink(nm, view / "node_modules")
    return view


def build_temp_forshor_binary(out_dir: Path) -> Path:
    """Build verified `forshor` CLI binary into `out_dir` using `tools/build_verified.py`."""
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    cmd = [sys.executable, "-B", str(HERE / "build_verified.py"), str(out_dir)]
    proc = subprocess.run(cmd, cwd=WS, env=env, capture_output=True, text=True, timeout=360)
    if proc.returncode != 0:
        raise RuntimeError(
            f"build_verified.py failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
        )
    binary = out_dir / "forshor"
    if not binary.is_file():
        raise RuntimeError(f"built binary missing at {binary}")
    return binary


def validate_json_schema_python(pub_req: dict[str, Any], site_repo: Path) -> tuple[bool, str]:
    """Validate against contracts/v2 JSON Schemas using Python `jsonschema` Draft 2020-12."""
    try:
        import jsonschema  # type: ignore
    except ImportError:
        return True, "jsonschema not installed (covered by Ajv2020 in tsx harness)"

    contracts_v2_dir = site_repo / "contracts/v2"
    pub_schema = json.loads((contracts_v2_dir / "publish-request.schema.json").read_text(encoding="utf-8"))
    pan_schema = json.loads((contracts_v2_dir / "policy-panel.schema.json").read_text(encoding="utf-8"))

    v_pub = jsonschema.Draft202012Validator(pub_schema, format_checker=jsonschema.FormatChecker())
    errs = list(v_pub.iter_errors(pub_req))
    if errs:
        return False, f"publish-request.schema.json: {errs[0].message} at {list(errs[0].absolute_path)}"

    v_pan = jsonschema.Draft202012Validator(pan_schema, format_checker=jsonschema.FormatChecker())
    for i, item in enumerate(pub_req.get("priced", [])):
        perrs = list(v_pan.iter_errors(item["panel"]))
        if perrs:
            return False, f"policy-panel.schema.json[{i}]: {perrs[0].message} at {list(perrs[0].absolute_path)}"
    return True, "ok"


TSX_HARNESS_SOURCE = r"""
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const siteRoot = process.argv[2];
const batchPath = process.argv[3];

const resultsV2 = await import(pathToFileURL(`${siteRoot}/src/contracts/results-v2.ts`).href);
const snapV2 = await import(pathToFileURL(`${siteRoot}/scripts/publisher/snapshot-v2.ts`).href);
const ajvMod = await import(pathToFileURL(`${siteRoot}/node_modules/ajv/dist/2020.js`).href);
const formatsMod = await import(pathToFileURL(`${siteRoot}/node_modules/ajv-formats/dist/index.js`).href);
const Ajv2020 = ajvMod.default ?? ajvMod;
const addFormats = formatsMod.default ?? formatsMod;

const ajv = new Ajv2020({ strict: false, allErrors: false });
addFormats(ajv);
const pubSchema = JSON.parse(readFileSync(`${siteRoot}/contracts/v2/publish-request.schema.json`, "utf8"));
const panelSchema = JSON.parse(readFileSync(`${siteRoot}/contracts/v2/policy-panel.schema.json`, "utf8"));
const dashboardSchema = JSON.parse(readFileSync(`${siteRoot}/contracts/v2/dashboard.schema.json`, "utf8"));
const boardSchema = JSON.parse(readFileSync(`${siteRoot}/contracts/v2/board.schema.json`, "utf8"));
const chartSchema = JSON.parse(readFileSync(`${siteRoot}/contracts/v2/chart.schema.json`, "utf8"));
const submissionsSchema = JSON.parse(readFileSync(`${siteRoot}/contracts/v2/submissions.schema.json`, "utf8"));
const validatePub = ajv.compile(pubSchema);
const validatePanel = ajv.compile(panelSchema);
const validateDashboard = ajv.compile(dashboardSchema);
const validateBoard = ajv.compile(boardSchema);
const validateChart = ajv.compile(chartSchema);
const validateSubmissions = ajv.compile(submissionsSchema);

const inputDoc = JSON.parse(readFileSync(batchPath, "utf8")) as {
  cases: Array<{
    name: string;
    expectPass: boolean;
    expectErrorRegex?: string;
    payload: any;
  }>;
  bundleRequests: any[];
};
const batch = inputDoc.cases;

const results: Array<{
  name: string;
  expectPass: boolean;
  ajvPubOk: boolean;
  ajvPubError: string | null;
  ajvPanelsOk: boolean;
  ajvPanelsError: string | null;
  zodOk: boolean;
  zodError: string | null;
  panelsChecked: number;
  epochVerified: boolean;
}> = [];

for (const item of batch) {
  const ajvPubOk = Boolean(validatePub(item.payload));
  const ajvPubError = ajvPubOk ? null : JSON.stringify(validatePub.errors?.[0] ?? "ajv_error");

  let ajvPanelsOk = true;
  let ajvPanelsError: string | null = null;
  const pricedList = Array.isArray(item.payload?.priced) ? item.payload.priced : [];
  for (let i = 0; i < pricedList.length; i++) {
    const ok = Boolean(validatePanel(pricedList[i]?.panel));
    if (!ok) {
      ajvPanelsOk = false;
      ajvPanelsError = `panel[${i}]: ${JSON.stringify(validatePanel.errors?.[0] ?? "ajv_panel_error")}`;
      break;
    }
  }

  let zodOk = false;
  let zodError: string | null = null;
  let panelsChecked = 0;
  let epochVerified = false;
  try {
    const parsed = resultsV2.parsePublishRequest(item.payload);
    await resultsV2.verifyEpoch(parsed.model, parsed.priced[0].panel.epoch);
    epochVerified = true;
    for (const entry of parsed.priced) {
      const panel = resultsV2.policyPanelSchema.parse(entry.panel);
      resultsV2.checkPanel(panel, entry.row, entry.board, entry.delta, {
        epoch: panel.epoch,
        n: parsed.model.n,
        model: parsed.model,
        deep: true,
        incoming: true,
      });
      panelsChecked += 1;
    }
    zodOk = true;
  } catch (err: any) {
    zodError = String(err?.message ?? err);
  }

  results.push({
    name: item.name,
    expectPass: item.expectPass,
    ajvPubOk,
    ajvPubError,
    ajvPanelsOk,
    ajvPanelsError,
    zodOk,
    zodError,
    panelsChecked,
    epochVerified,
  });
}

// Assemble a full BundleV2 snapshot across pp, ptp, full from live publish requests
// and validate against parseBundleV2 + ALL 6 contracts/v2/*.schema.json!
const bundleCheck = { ok: false, error: null as string | null, boards: 0, charts: 0, panels: 0, schemasValidated: 0 };
try {
  const reqs = inputDoc.bundleRequests.map((r) => resultsV2.parsePublishRequest(r));
  const model = reqs[0].model;
  const epoch = await resultsV2.epochOf(model);
  const rows: Record<string, any[]> = {};
  const benchmarks: Record<string, any[]> = {};
  const panels: Record<string, any> = {};
  const submissions: any[] = [];
  for (const r of reqs) {
    submissions.push(r.submission);
    for (const p of r.priced) {
      (rows[`${p.board}/${p.delta}`] ??= []).push(p.row);
      panels[p.row.detail] = p.panel;
    }
  }
  const charts: Record<string, any> = {};
  for (const b of resultsV2.BOARD_IDS) {
    for (const d of resultsV2.DELTA_KEYS) {
      benchmarks[`${b}/${d}`] = [];
      charts[resultsV2.paths.chart(epoch, b, d)] = {
        schema: "forshor.chart/v2",
        epoch,
        board: b,
        delta: d,
        series: { reference: [], kmy: [], champions: [], all_sto: [] },
      };
    }
  }
  const snap = snapV2.assembleSnapshot({
    model,
    epoch,
    rows,
    benchmarks,
    submissions,
    updatedAt: "2026-12-22T12:05:00Z",
    archiveCommit: model.engineRevision,
    publisherCommit: "a".repeat(40),
    sourceDigest: "b".repeat(64),
  });
  const bundle = {
    dashboard: snap.dashboard,
    submissions: snap.submissions,
    boards: snap.boards,
    charts,
    panels,
  };
  const parsedBundle = resultsV2.parseBundleV2(bundle);
  if (!validateDashboard(bundle.dashboard)) throw new Error(`dashboard.schema.json: ${JSON.stringify(validateDashboard.errors?.[0])}`);
  if (!validateSubmissions(bundle.submissions)) throw new Error(`submissions.schema.json: ${JSON.stringify(validateSubmissions.errors?.[0])}`);
  for (const doc of Object.values(bundle.boards)) {
    if (!validateBoard(doc)) throw new Error(`board.schema.json: ${JSON.stringify(validateBoard.errors?.[0])}`);
  }
  for (const doc of Object.values(bundle.charts)) {
    if (!validateChart(doc)) throw new Error(`chart.schema.json: ${JSON.stringify(validateChart.errors?.[0])}`);
  }
  for (const doc of Object.values(bundle.panels)) {
    if (!validatePanel(doc)) throw new Error(`policy-panel.schema.json: ${JSON.stringify(validatePanel.errors?.[0])}`);
  }
  bundleCheck.ok = true;
  bundleCheck.boards = Object.keys(parsedBundle.boards).length;
  bundleCheck.charts = Object.keys(parsedBundle.charts).length;
  bundleCheck.panels = Object.keys(parsedBundle.panels).length;
  bundleCheck.schemasValidated = 6;
} catch (err: any) {
  bundleCheck.error = String(err?.message ?? err);
}

process.stdout.write(JSON.stringify({ results, bundleCheck }, null, 2) + "\n");
"""


def run_live_site_tsx_validator(
    cases: list[dict[str, Any]], bundle_requests: list[dict[str, Any]], site_repo: Path
) -> dict[str, Any]:
    """Run the REAL site TypeScript validator read-only via `tempfile.TemporaryDirectory()`."""
    with tempfile.TemporaryDirectory(prefix="forshor_rust_site_v2_tsx_") as td:
        td_path = Path(td)
        site_view = prepare_readonly_v21_site_view(site_repo, td_path)
        tsx_bin = site_view / "node_modules/.bin/tsx"
        results_v2_ts = site_view / "src/contracts/results-v2.ts"
        if not tsx_bin.is_file():
            raise RuntimeError(f"tsx binary not found at {tsx_bin}")
        if not results_v2_ts.is_file():
            raise RuntimeError(f"results-v2.ts not found at {results_v2_ts}")

        script_path = td_path / "validate_v2_live.mts"
        batch_path = td_path / "batch.json"
        script_path.write_text(TSX_HARNESS_SOURCE, encoding="utf-8")
        batch_path.write_text(
            json.dumps({"cases": cases, "bundleRequests": bundle_requests}), encoding="utf-8"
        )

        proc = subprocess.run(
            [str(tsx_bin), str(script_path), str(site_view), str(batch_path)],
            cwd=str(td_path),
            capture_output=True,
            text=True,
            timeout=240,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"tsx validator crashed (rc={proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
            )
        return json.loads(proc.stdout)


def verify_sidecar(
    name: str,
    pub_req: dict[str, Any],
    sidecar: dict[str, Any],
    *,
    expect_rational_t: bool = True,
) -> None:
    """Verify signed ForShor-Rust sidecar preserves exact provenance and SHA-256 integrity bindings."""
    assert sidecar["schema"] == "forshor-rust.site-v2-sidecar/v1", name
    assert sidecar["c_post"] == "UNPRICED", (name, sidecar.get("c_post"))
    assert sidecar["publish_request_sha256"] == exp.sha256_canonical(pub_req), name
    body = {k: v for k, v in sidecar.items() if k != "sidecar_sha256"}
    assert sidecar["sidecar_sha256"] == exp.sha256_canonical(body), name
    assert isinstance(sidecar["edition"], str) and len(sidecar["edition"]) == 64, name
    assert len(sidecar["entries"]) >= len(pub_req["priced"]), name
    found_rational = False
    for ent in sidecar["entries"]:
        assert ent["c_post"] == "UNPRICED", (name, ent)
        assert ent["assurance_grade"] in ("S0", "S1", "S2", "S3", "S4", "S5"), (name, ent)
        assert ent["cost_basis"] in ("EXACT", "BOUND", "FIT", "MODEL", "UNPRICED"), (name, ent)
        assert isinstance(ent["edition"], str) and len(ent["edition"]) == 64, (name, ent)
        assert isinstance(ent["input_sha256"], str) and len(ent["input_sha256"]) == 64, (name, ent)
        if "T_num" in ent and "T_den" in ent:
            found_rational = True
            tn = int(ent["T_num"])
            td = int(ent["T_den"])
            assert td > 0 and tn > 0, (name, ent)
            ratio_f = tn / td
            t_disp = float(ent["T"])
            assert abs(ratio_f - t_disp) <= 1e-6 * max(1.0, abs(t_disp)), (name, ratio_f, t_disp)
    if expect_rational_t:
        assert found_rational, f"{name}: expected T_num/T_den in sidecar entries"
    # Confirm strict firewall holds on the v2 publish_request itself.
    exp.assert_firewall_clean(pub_req)


def verify_panel_invariants(name: str, pub_req: dict[str, Any]) -> None:
    """Verify exact local invariants on every generated panel."""
    for entry in pub_req["priced"]:
        p = entry["panel"]
        lvl_t = sum(float(l["T"]) for l in p["levels"])
        assert abs(lvl_t - float(p["T"])) <= 1e-9 * max(1.0, abs(float(p["T"]))), (name, lvl_t, p["T"])
        lvl_rots = sum(int(l["rotations"]) for l in p["levels"])
        assert lvl_rots == int(p["gateCounts"]["rotation"]), (name, lvl_rots, p["gateCounts"]["rotation"])
        tb = p["tBreakdown"]
        assert abs((tb["tFromToffoliClass"] + tb["tFromRotations"]) - tb["tCount"]) <= 1e-9 * max(1.0, tb["tCount"]), name
        assert tb["delta"] == exp.DELTA_VALUES[entry["delta"]], name


def _build_k9_inv_cert_request(*, scratch_negation: bool = True) -> dict[str, Any]:
    """Build a valid non-dyadic `k = 9` (17x17) band request with `inv_cert` for unbounded-k tests."""
    from fractions import Fraction
    import math

    pts_k9 = [
        (False, 0), (True, 0), (False, 1), (False, -1), (False, 2), (False, -2),
        (True, 2), (True, -2), (False, 3), (False, -3), (True, 3), (True, -3),
        (False, 4), (False, -4), (True, 4), (True, -4), (False, 5),
    ]
    k, d_dim = 9, 17
    mat = []
    for recip, z in pts_k9:
        row = [z**j for j in range(d_dim)]
        if recip:
            row.reverse()
        mat.append([Fraction(x) for x in row])
    aug = [mat[i] + [Fraction(1 if i == j else 0) for j in range(d_dim)] for i in range(d_dim)]
    for col in range(d_dim):
        piv = next(r for r in range(col, d_dim) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(d_dim):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * d_dim)]
    inv = [row[d_dim:] for row in aug]
    scale_d = 1
    for row in inv:
        for x in row:
            scale_d = math.lcm(scale_d, x.denominator)
    inv_t_flat = [int(inv[j][i] * scale_d) for i in range(d_dim) for j in range(d_dim)]
    ops_k9 = []
    for recip, z in pts_k9:
        row = [z**i for i in range(k)]
        if recip:
            row.reverse()
        dest = k - 1 if recip else 0
        undo = []
        for j, c in enumerate(row):
            if j == dest or c == 0:
                continue
            mag, neg = abs(c), c < 0
            sh = 0
            while mag:
                if mag & 1:
                    naf_neg = bool(mag & 2)
                    mag = mag + 1 if naf_neg else mag - 1
                    is_sub = naf_neg ^ neg
                    ops_k9.append([3, dest, j, 1 if is_sub else 0, sh])
                    undo.append([3, dest, j, 0 if is_sub else 1, sh])
                mag >>= 1
                sh += 1
        ops_k9.append([4, dest])
        while undo:
            ops_k9.append(undo.pop())
    return {
        "mode": "PhaseProduct",
        "exact_widths": True,
        "overflow": "grow",
        "scratch_negation": scratch_negation,
        "bands": [{
            "threshold": 64,
            "k": 9,
            "points": [[r, v] for r, v in pts_k9],
            "ops": ops_k9,
            "inv_cert": {"inv_t_flat": inv_t_flat, "scale_d": scale_d},
        }],
    }


def _build_native_k12_request() -> dict[str, Any]:
    """Build a valid native `k = 12` (23-point) non-dyadic band request WITHOUT `inv_cert` (full i64 column_check!)."""
    k = 12
    pts = [
        (False, 0), (True, 0), (False, 1), (False, -1),
        (False, 2), (False, -2), (True, 2), (True, -2),
        (False, 3), (False, -3), (True, 3), (True, -3),
        (False, 4), (False, -4), (True, 4), (True, -4),
        (False, 5), (False, -5), (True, 5), (True, -5),
        (False, 6), (False, -6), (True, 6),
    ]
    ops: list[list[int]] = []
    for recip, z in pts:
        row = [z**i for i in range(k)]
        if recip:
            row.reverse()
        dest = k - 1 if recip else 0
        undo: list[list[int]] = []
        for j, c in enumerate(row):
            if j == dest or c == 0:
                continue
            mag, neg = abs(c), c < 0
            sh = 0
            while mag:
                if mag & 1:
                    naf_neg = bool(mag & 2)
                    mag = mag + 1 if naf_neg else mag - 1
                    is_sub = naf_neg ^ neg
                    ops.append([3, dest, j, 1 if is_sub else 0, sh])
                    undo.append([3, dest, j, 0 if is_sub else 1, sh])
                mag >>= 1
                sh += 1
        ops.append([4, dest])
        while undo:
            ops.append(undo.pop())
    return {
        "mode": "PhaseProduct",
        "exact_widths": True,
        "overflow": "grow",
        "scratch_negation": False,
        "bands": [{
            "threshold": 128,
            "k": k,
            "points": [[r, v] for r, v in pts],
            "ops": ops,
        }],
    }


def _build_native_k24_request(*, scratch_negation: bool = True) -> dict[str, Any]:
    """Build a valid native `k = 24` (47-point) dyadic band request WITHOUT `inv_cert` (tests k <= 64 lift!)."""
    k = 24
    needed = 2 * k - 1
    pts: list[tuple[bool, int]] = [(False, 0), (True, 0), (False, 1), (False, -1)]
    e = 1
    while len(pts) < needed:
        p = 1 << e
        for cand in ((False, p), (False, -p), (True, p), (True, -p)):
            if len(pts) < needed:
                pts.append(cand)
        e += 1
    ops: list[list[int]] = []
    for recip, z in pts:
        dest = k - 1 if recip else 0
        undo: list[list[int]] = []
        if z != 0:
            sh_step = (abs(z) & -abs(z)).bit_length() - 1
            neg_base = z < 0
            for i in range(k):
                col = (k - 1 - i) if recip else i
                if col == dest:
                    continue
                sh = i * sh_step
                is_sub = neg_base and (i % 2 == 1)
                ops.append([3, dest, col, 1 if is_sub else 0, sh])
                undo.append([3, dest, col, 0 if is_sub else 1, sh])
        ops.append([4, dest])
        while undo:
            ops.append(undo.pop())
    return {
        "mode": "PhaseProduct",
        "exact_widths": True,
        "overflow": "grow",
        "scratch_negation": scratch_negation,
        "bands": [{
            "threshold": 512,
            "k": k,
            "points": [[r, v] for r, v in pts],
            "ops": ops,
        }],
    }


def check_direct_receipt_reads() -> dict[str, Any]:
    from fractions import Fraction as _Frac
    # Below the 56-bit table a direct rotation is priced from the binary's receipt, never from a table of our own.
    receipt64 = {
        "rotation_price": {
            "basis": "LIVE_TABLE",
            "k": 64,
            "t_per_rotation": "266/1",
            "eps": f"1/{1 << 65}",
            "rotation_table_sha256": exp.SYNTHESIS_TABLE_FILE_SHA256,
        }
    }
    receipt80 = {
        "rotation_price": {
            "basis": "BOUND",
            "k": 80,
            "t_per_rotation": "330/1",
            "eps": f"1/{1 << 81}",
        }
    }
    receipt150 = {
        "rotation_price": {
            "basis": "BOUND",
            "k": 150,
            "t_per_rotation": "610/1",
            "eps": f"1/{1 << 151}",
        }
    }
    ext64 = exp.lookup_direct_rate(_Frac(1, 1 << 65), receipt=receipt64)
    assert ext64["rate"] == 266.0 and ext64["upper"] == 266.0, ext64
    assert ext64["directExt"]["enabled"] is True, ext64
    assert abs(ext64["directExt"]["log2InvEps"] - 64.0) < 1e-12, ext64
    assert ext64["directExt"]["tableSha256"] == exp.SYNTHESIS_TABLE_FILE_SHA256, ext64

    ext80 = exp.lookup_direct_rate(_Frac(1, 1 << 81), receipt=receipt80)
    assert ext80["rate"] == 330.0 and ext80["upper"] == 330.0, ext80
    assert ext80["directExt"]["enabled"] is True, ext80
    assert abs(ext80["directExt"]["log2InvEps"] - 80.0) < 1e-12, ext80
    assert "tableSha256" not in ext80["directExt"], ext80

    ext150 = exp.lookup_direct_rate(_Frac(1, 1 << 151), receipt=receipt150)
    assert ext150["rate"] == 610.0 and ext150["directExt"]["log2InvEps"] == 150.0, ext150

    # Missing receipt or consumer-shaped receipt above the floor is refused as rotation_receipt_missing (fault).
    for missing in (None, {}, {"rotation_price": {"mode": "ross_selinger_fit", "rotations": "10"}}):
        try:
            exp.lookup_direct_rate(_Frac(1, 1 << 81), receipt=missing)
            raise AssertionError("a rotation below the table with no receipt was not refused")
        except ValueError as err:
            assert "rotation_receipt_missing" in str(err), err

    # Mismatched receipt (e.g. k=79 for eps_op=2^-81 where k=80) is refused as rotation_receipt_missing.
    bad_mismatch = {"rotation_price": {"basis": "BOUND", "k": 79, "t_per_rotation": "326/1"}}
    try:
        exp.lookup_direct_rate(_Frac(1, 1 << 81), receipt=bad_mismatch)
        raise AssertionError("a mismatched receipt k was not refused")
    except ValueError as err:
        assert "rotation_receipt_missing" in str(err), err

    # Below the 1e-60 floor (or explicit null price) is refused as direct_below_floor.
    for below in (
        (_Frac(1, 10**61), None),
        (_Frac(1, 1 << 81), {"rotation_price": {"basis": "BOUND", "k": None, "t_per_rotation": None}}),
    ):
        try:
            exp.lookup_direct_rate(below[0], receipt=below[1])
            raise AssertionError("a rotation below the floor was not refused as direct_below_floor")
        except ValueError as err:
            assert "direct_below_floor" in str(err), err

    assert not hasattr(exp, "DIRECT_EXT_72_CERTIFIED")
    assert str(1 << 72) not in Path(exp.__file__).read_text()
    # A rate inside the live table needs no receipt and carries no extension metadata.
    assert "directExt" not in exp.lookup_direct_rate(_Frac(1, 1 << 40))
    return ext80


def run_suite(binary: Path, site_repo: Path) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="forshor_rust_site_v2_schema_") as td_s:
        schema_site_view = prepare_readonly_v21_site_view(site_repo, Path(td_s))
        return _run_suite_with_view(binary, site_repo, schema_site_view)


def _run_suite_with_view(binary: Path, site_repo: Path, schema_site_view: Path) -> dict[str, Any]:
    cat = json.loads((WS / "data/catalog.json").read_text(encoding="utf-8"))
    pp_req = cat[2]["request"]
    ptp_req = cat[0]["request"]
    pp_nondyadic_req = cat[62]["request"]
    ptp_nondyadic_req = cat[129]["request"]
    tree_req = cat[77]["request"]
    tree_hyb_signed_row = cat[162]
    kick_row = cat[142]
    k9_scratch_req = _build_k9_inv_cert_request(scratch_negation=True)
    k12_native_req = _build_native_k12_request()
    k24_native_req = _build_native_k24_request(scratch_negation=True)
    parent_sha = "1111111111111111111111111111111111111111"

    positive_specs: list[tuple[str, dict[str, Any], dict[str, Any], list[str], dict[str, list[str]], bool]] = [
        # 1. pp plain 4-delta (PhaseProduct enters {pp, full} across all 4 deltas = 8 panels)
        (
            "pp_plain_4delta",
            {"board": "pp", "request": pp_req, "submitted": {}},
            {"pr_number": 101, "submission_number": 1},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        # 2. ptp plain 4-delta (PhaseTripleProduct enters {ptp} across all 4 deltas = 4 panels)
        (
            "ptp_plain_4delta",
            {"board": "ptp", "request": ptp_req, "submitted": {}},
            {"pr_number": 102, "submission_number": 2},
            ["ptp"],
            {"ptp": list(exp.DELTA_KEYS)},
            True,
        ),
        # 3. full plain coherent 4-delta ({full} behind primitiveFrom = 4 panels)
        (
            "full_coherent_4delta",
            {"board": "full", "request": pp_req, "submitted": {}, "phaseProductEntry": parent_sha},
            {"pr_number": 103, "submission_number": 3},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # 4. full semiclassical readout 4-delta (baseline + fullRun.readout + pinned readout pair = 4 panels)
        (
            "full_semiclassical_4delta",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {"submitted_readout": "semiclassical"},
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 104, "submission_number": 4},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # 5. full 1e-2-only HRS-PP-hybrid overlay ({full} strictly ["1e-2"] = 1 panel)
        (
            "full_hybrid_1e2_only",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 105, "submission_number": 5},
            ["full"],
            {"full": ["1e-2"]},
            True,
        ),
        # 6. pp + full 1e-2-only rotations leaf overlay (mixed_fallback, expected T, strictly ["1e-2"] = 2 panels)
        (
            "pp_full_leaf_mixed_fallback_1e2_only",
            {
                "board": "pp",
                "request": pp_req,
                "submitted": {
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "rotations",
                        "method": "mixed_fallback",
                    }
                },
            },
            {"pr_number": 106, "submission_number": 6},
            ["pp", "full"],
            {"pp": ["1e-2"], "full": ["1e-2"]},
            True,
        ),
        # 7. pp + full 1e-2-only ancilla-free shave overlay (overflow="shave", strictly ["1e-2"] = 2 panels)
        (
            "pp_full_shave_1e2_only",
            {
                "board": "pp",
                "request": {**pp_req, "overflow": "shave"},
                "submitted": {},
            },
            {"pr_number": 107, "submission_number": 7},
            ["pp", "full"],
            {"pp": ["1e-2"], "full": ["1e-2"]},
            False,
        ),
        # 8. full semiclassical + shave 1e-2-only (tests j5SemiclassicalPeak2048 vs j5Semiclassical_peak2048!)
        (
            "full_shave_semiclassical_1e2_only",
            {
                "board": "full",
                "request": {**pp_req, "overflow": "shave"},
                "submitted": {"submitted_readout": "semiclassical"},
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 108, "submission_number": 8},
            ["full"],
            {"full": ["1e-2"]},
            False,
        ),
        # 9. full semiclassical + QFT design (work catalytic + data banded, 4 deltas w/ readoutQft on 1e-2)
        (
            "full_readout_qft_design",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {
                                "work": {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"},
                                "data": {"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"},
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 109, "submission_number": 9},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # 10. full coherent + QFT design (catalytic approximate work + banded data, 4 deltas w/ fullRun.qft on 1e-2)
        (
            "full_coherent_qft_design",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {
                                "work": {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"},
                                "data": {"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"},
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 110, "submission_number": 10},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # 11. full semiclassical + synthesis design (global mixed_fallback, expected T on 1e-2)
        (
            "full_synthesis_expected_t",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "synthesis": {"global": "mixed_fallback"},
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 111, "submission_number": 11},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # 12. full semiclassical + selective kick on step4 (fullRun.kick on 1e-2, readout on other deltas)
        (
            "full_selective_kick_step4",
            {
                "board": "full",
                "request": kick_row["request"],
                "submitted": kick_row["submitted"],
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 112, "submission_number": 12},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # 13. pp non-dyadic general-kernel 4-delta ({pp, full} = 8 panels, forshor_board_check)
        (
            "pp_nondyadic_general_kernel_4delta",
            {"board": "pp", "request": pp_nondyadic_req, "submitted": {}},
            {"pr_number": 113, "submission_number": 13},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        # 14. ptp non-dyadic general-kernel 4-delta ({ptp} = 4 panels, forshor_ptp_board_check)
        (
            "ptp_nondyadic_general_kernel_4delta",
            {"board": "ptp", "request": ptp_nondyadic_req, "submitted": {}},
            {"pr_number": 114, "submission_number": 14},
            ["ptp"],
            {"ptp": list(exp.DELTA_KEYS)},
            True,
        ),
        # ---- Overlay Family 1: panel.tree (plain, slicedAdd, readout+hybrid+cuts+synth+signed_product) ----
        (
            "fam_1_tree_pp_full_4delta",
            {"board": "pp", "request": tree_req, "submitted": {}},
            {"pr_number": 201, "submission_number": 21},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_1_tree_sliced_4delta",
            {"board": "pp", "request": {**tree_req, "sliced_add": True}, "submitted": {}},
            {"pr_number": 202, "submission_number": 22},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_1_tree_readout_hybrid_cuts_synth_signed",
            {
                "board": "full",
                "request": tree_hyb_signed_row["request"],
                "submitted": tree_hyb_signed_row["submitted"],
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 203, "submission_number": 23},
            ["full"],
            {"full": ["1e-2"]},
            False,
        ),
        # ---- Overlay Family 2: slicedAdd (pp, ptp, full with perLevel[]) ----
        (
            "fam_2_sliced_pp_full_4delta",
            {"board": "pp", "request": {**pp_req, "sliced_add": True}, "submitted": {}},
            {"pr_number": 204, "submission_number": 24},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_2_sliced_ptp_4delta",
            {"board": "ptp", "request": {**ptp_req, "sliced_add": True}, "submitted": {}},
            {"pr_number": 205, "submission_number": 25},
            ["ptp"],
            {"ptp": list(exp.DELTA_KEYS)},
            True,
        ),
        # ---- Overlay Family 3: scratchNegation (pp & ptp) ----
        (
            "fam_3_scratch_pp_4delta",
            {"board": "pp", "request": {**pp_req, "scratch_negation": True}, "submitted": {}},
            {"pr_number": 206, "submission_number": 26},
            ["pp"],
            {"pp": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_3_scratch_ptp_4delta",
            {"board": "ptp", "request": {**ptp_req, "scratch_negation": True}, "submitted": {}},
            {"pr_number": 207, "submission_number": 27},
            ["ptp"],
            {"ptp": list(exp.DELTA_KEYS)},
            True,
        ),
        # ---- Overlay Family 4: primitive / catalyticB2 across ALL 4 deltas ----
        (
            "fam_4_catalytic_b2_pp_full_4delta",
            {
                "board": "pp",
                "request": pp_req,
                "submitted": {
                    "submitted_primitive": {
                        "schema": "forshor.primitive-selection/v1",
                        "scope": "pp",
                        "backend": "catalytic-b2",
                    }
                },
            },
            {"pr_number": 208, "submission_number": 28},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_4_catalytic_b2_semi_4delta",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_primitive": {
                        "schema": "forshor.primitive-selection/v1",
                        "scope": "pp",
                        "backend": "catalytic-b2",
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 209, "submission_number": 29},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # ---- Overlay Family 5: aqft drivers (classic, directCT, arithmeticCT + with QFT design) ----
        (
            "fam_5_aqft_all_three_choices_4delta",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_aqft_driver": {
                        "schema": "forshor.aqft-driver/v1",
                        "work": {"choice": "classic", "m": 60},
                        "dataCarry": {"choice": "directCT", "t": 85},
                        "scratch": {"choice": "arithmeticCT", "t": 85},
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 210, "submission_number": 30},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_5_aqft_with_qft_design",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_aqft_driver": {
                        "schema": "forshor.aqft-driver/v1",
                        "work": {"choice": "directCT", "t": 85},
                    },
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {
                                "data": {
                                    "backend": "catalytic",
                                    "target": "approximate",
                                    "max_error": "25e-5",
                                }
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 211, "submission_number": 31},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # ---- Overlay Family 6: direct synthesis (global + per-step backend) ----
        (
            "fam_6_direct_global_synth",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "synthesis": {"global": "direct"},
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 212, "submission_number": 32},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_6_step_backend_direct_and_mf",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {
                                "step2": {"backend": "direct"},
                                "step4": {"backend": "mixed_fallback"},
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 213, "submission_number": 33},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        # ---- Overlay Family 7: catalytic steps (step1/step2/step4/step5 + CMA Merkle openings + cutoff + hybrid) ----
        (
            "fam_7_catalytic_step2_step4_merkle",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {
                                "step2": {"backend": "catalytic", "max_error": "25e-5"},
                                "step4": {"backend": "catalytic", "max_error": "25e-5"},
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 214, "submission_number": 34},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_7_catalytic_step1_per_round_merkle",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {
                                "step1": {"backend": "catalytic", "max_error": "25e-5"},
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 215, "submission_number": 35},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_7_catalytic_step5_per_round_merkle",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {
                                "step5": {"backend": "catalytic", "max_error": "25e-5"},
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 216, "submission_number": 36},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_7_catalytic_step4_cutoff_shape_v2",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {
                                "step4": {"backend": "catalytic", "max_error": "25e-5", "max_leaf_bits": 70},
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 217, "submission_number": 37},
            ["full"],
            {"full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_7_catalytic_step2_on_hybrid",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "phase_product": {
                                "step2": {"backend": "catalytic", "max_error": "25e-5"},
                            },
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 218, "submission_number": 38},
            ["full"],
            {"full": ["1e-2"]},
            True,
        ),
        # ---- Overlay Family 8: HRS hybrid cuts (all 7 slots + folded aqft driver + scaled route) ----
        (
            "fam_8_hybrid_all_7_cuts_flag",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_hybrid_step3": "flag_carry",
                    "submitted_hybrid_approx_ct": {
                        "schema": "forshor.hybrid-approx-ct/v2",
                        "wide": {"cut": "truncated", "t": 85},
                        "carry": {"cut": "truncated", "t": 85},
                        "accum": {"cut": "truncated", "t": 85},
                        "low": {"cut": "truncated", "t": 85},
                        "t1": {"cut": "leading_bit", "t": 85},
                        "t2": {"cut": "classic", "t": 60},
                        "t5": {"cut": "truncated", "t": 85},
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 219, "submission_number": 39},
            ["full"],
            {"full": ["1e-2"]},
            True,
        ),
        (
            "fam_8_hybrid_folded_aqft_driver",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_aqft_driver": {
                        "schema": "forshor.aqft-driver/v1",
                        "work": {"choice": "directCT", "t": 85},
                        "dataCarry": {"choice": "classic", "m": 60},
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 220, "submission_number": 40},
            ["full"],
            {"full": ["1e-2"]},
            True,
        ),
        (
            "fam_8_hybrid_scaled_route_b_ext",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_scaled_catalytic_route": "B-ext",
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 221, "submission_number": 41},
            ["full"],
            {"full": ["1e-2"]},
            True,
        ),
        # ---- Overlay Family 9: signed_product & uniform phase leaves ----
        (
            "fam_9_leaf_signed_product_pp_full",
            {
                "board": "pp",
                "request": pp_req,
                "submitted": {
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "signed_product",
                    }
                },
            },
            {"pr_number": 222, "submission_number": 42},
            ["pp", "full"],
            {"pp": ["1e-2"], "full": ["1e-2"]},
            True,
        ),
        (
            "fam_9_leaf_signed_product_with_expected",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "signed_product",
                    },
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "synthesis": {"global": "mixed_fallback"},
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 223, "submission_number": 43},
            ["full"],
            {"full": ["1e-2"]},
            True,
        ),
        (
            "fam_9_leaf_uniform_4delta",
            {
                "board": "pp",
                "request": pp_req,
                "submitted": {
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "uniform",
                    }
                },
            },
            {"pr_number": 224, "submission_number": 44},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        # ---- Overlay Family 10: non-default shave overlays, plain full without entry, schema wrapper, unbounded k=9 ----
        (
            "fam_10_shave_hybrid_flag_cuts",
            {
                "board": "full",
                "request": {**pp_req, "overflow": "shave"},
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_hybrid_step3": "flag_carry",
                    "submitted_hybrid_approx_ct": {
                        "schema": "forshor.hybrid-approx-ct/v2",
                        "wide": {"cut": "truncated", "t": 85},
                        "carry": {"cut": "truncated", "t": 85},
                        "accum": {"cut": "truncated", "t": 85},
                        "low": {"cut": "truncated", "t": 85},
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 225, "submission_number": 45},
            ["full"],
            {"full": ["1e-2"]},
            False,
        ),
        (
            "fam_10_shave_leaf_direct_pp_full",
            {
                "board": "pp",
                "request": {**pp_req, "overflow": "shave"},
                "submitted": {
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "rotations",
                        "method": "direct",
                    }
                },
            },
            {"pr_number": 226, "submission_number": 46},
            ["pp", "full"],
            {"pp": ["1e-2"], "full": ["1e-2"]},
            False,
        ),
        (
            "fam_10_shave_leaf_fallback_full",
            {
                "board": "full",
                "request": {**pp_req, "overflow": "shave"},
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_phase_leaf": {
                        "schema": "forshor.phase-leaf/v1",
                        "form": "rotations",
                        "method": "fallback",
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 227, "submission_number": 47},
            ["full"],
            {"full": ["1e-2"]},
            False,
        ),
        (
            "fam_10_shave_synth_mixed_fallback",
            {
                "board": "full",
                "request": {**pp_req, "overflow": "shave"},
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "synthesis": {"global": "mixed_fallback"},
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 228, "submission_number": 48},
            ["full"],
            {"full": ["1e-2"]},
            False,
        ),
        (
            "fam_10_shave_aqft_driver",
            {
                "board": "full",
                "request": {**pp_req, "overflow": "shave"},
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_aqft_driver": {
                        "schema": "forshor.aqft-driver/v1",
                        "work": {"choice": "classic", "m": 60},
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            {"pr_number": 229, "submission_number": 49},
            ["full"],
            {"full": ["1e-2"]},
            False,
        ),
        (
            "fam_10_plain_full_no_entry_with_schema",
            {
                "schema": "forshor-rust.submission/v1",
                "board": "full",
                "request": pp_req,
                "submitted": {},
            },
            {"pr_number": 230, "submission_number": 50},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_10_unbounded_band_k9",
            {
                "schema": "forshor-rust.submission/v1",
                "board": "pp",
                "request": k9_scratch_req,
                "submitted": {},
            },
            {"pr_number": 231, "submission_number": 51, "mode": "forshor-rust-v1", "forshor_rust_commit": "0" * 40},
            ["pp"],
            {"pp": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_10_native_k12_pp_full_4delta",
            {
                "schema": "forshor-rust.submission/v1",
                "board": "pp",
                "request": k12_native_req,
                "submitted": {},
            },
            {"pr_number": 232, "submission_number": 52, "mode": "forshor-rust-v1", "forshor_rust_commit": "0" * 40},
            ["pp", "full"],
            {"pp": list(exp.DELTA_KEYS), "full": list(exp.DELTA_KEYS)},
            True,
        ),
        (
            "fam_10_native_k24_pp_4delta",
            {
                "schema": "forshor-rust.submission/v1",
                "board": "pp",
                "request": k24_native_req,
                "submitted": {},
            },
            {"pr_number": 233, "submission_number": 53, "mode": "forshor-rust-v1", "forshor_rust_commit": "0" * 40},
            ["pp"],
            {"pp": list(exp.DELTA_KEYS)},
            True,
        ),
    ]

    generated: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}
    tsx_batch: list[dict[str, Any]] = []
    python_schema_passes = 0

    for name, sub_doc, kwargs, exp_boards, exp_deltas, exp_rat in positive_specs:
        pub_req, sidecar = exp.export_publish_request(sub_doc, binary, **kwargs)
        assert pub_req["submission"]["boards"] == exp_boards, (name, pub_req["submission"]["boards"], exp_boards)
        got_deltas: dict[str, list[str]] = {}
        for item in pub_req["priced"]:
            got_deltas.setdefault(item["board"], []).append(item["delta"])
        assert got_deltas == exp_deltas, (name, got_deltas, exp_deltas)
        verify_panel_invariants(name, pub_req)
        verify_sidecar(name, pub_req, sidecar, expect_rational_t=exp_rat)

        # Spot-check expected T markings on leaf & synthesis cases
        if name == "pp_full_leaf_mixed_fallback_1e2_only":
            for item in pub_req["priced"]:
                assert item["row"].get("tKind") == "expected", name
        if name == "full_synthesis_expected_t":
            assert pub_req["priced"][0]["row"].get("tKind") == "expected", name
            for item in pub_req["priced"][1:]:
                assert "tKind" not in item["row"], name

        ok_py, err_py = validate_json_schema_python(pub_req, schema_site_view)
        assert ok_py, f"Python jsonschema failed on {name}: {err_py}"
        python_schema_passes += 1

        generated[name] = (pub_req, sidecar)
        tsx_batch.append({"name": name, "expectPass": True, "payload": pub_req})

    # 11. End-to-end CLI subprocess test (--input / --binary / --out / --sidecar-out)
    with tempfile.TemporaryDirectory(prefix="forshor_rust_site_v2_cli_") as td:
        td_p = Path(td)
        in_file = td_p / "sub.json"
        out_file = td_p / "publish.json"
        sc_file = td_p / "sidecar.json"
        in_file.write_text(
            json.dumps({"schema": "forshor-rust.submission/v1", "board": "ptp", "request": ptp_req, "submitted": {}}),
            encoding="utf-8",
        )
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                str(HERE / "export_site_v2.py"),
                str(in_file),
                "--binary",
                str(binary),
                "--out",
                str(out_file),
                "--sidecar-out",
                str(sc_file),
                "--pr-number",
                "111",
            ],
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert proc.returncode == 0, f"CLI failed: {proc.stderr}"
        cli_pub = json.loads(out_file.read_text(encoding="utf-8"))
        cli_sc = json.loads(sc_file.read_text(encoding="utf-8"))
        verify_sidecar("cli_ptp_subprocess", cli_pub, cli_sc, expect_rational_t=True)
        ok_py, err_py = validate_json_schema_python(cli_pub, schema_site_view)
        assert ok_py, f"CLI jsonschema failed: {err_py}"
        python_schema_passes += 1
        tsx_batch.append({"name": "cli_ptp_subprocess", "expectPass": True, "payload": cli_pub})

    # 12. Native `forshor-rust-v1` (`forshorRustModelSchema`) live validation across overlay families.
    rust_v1_commit = "a" * 40
    rust_v1_specs: list[tuple[str, dict[str, Any], int, int, bool]] = [
        ("rust_v1_pp_full", {"board": "pp", "request": pp_req, "submitted": {}}, 115, 15, True),
        ("rust_v1_tree_sliced", {"board": "pp", "request": {**tree_req, "sliced_add": True}, "submitted": {}}, 301, 61, True),
        (
            "rust_v1_catalytic_b2_4delta",
            {
                "schema": "forshor-rust.submission/v1",
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_phase_leaf": {"schema": "forshor.phase-leaf/v1", "form": "uniform"},
                },
                "phaseProductEntry": parent_sha,
            },
            302,
            62,
            True,
        ),
        (
            "rust_v1_hybrid_cuts_aqft",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                    "submitted_hybrid_approx_ct": {
                        "schema": "forshor.hybrid-approx-ct/v2",
                        "wide": {"cut": "truncated", "t": 85},
                        "carry": {"cut": "truncated", "t": 85},
                        "accum": {"cut": "truncated", "t": 85},
                        "low": {"cut": "truncated", "t": 85},
                    },
                    "submitted_aqft_driver": {
                        "schema": "forshor.aqft-driver/v1",
                        "work": {"choice": "directCT", "t": 85},
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            303,
            63,
            True,
        ),
        (
            "rust_v1_cat_step4_direct",
            {
                "board": "full",
                "request": pp_req,
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_full_run": {
                        "schema": "forshor.full-run-selection/v1",
                        "design": {
                            "schema": "forshor.design-local/v1",
                            "qft": {},
                            "synthesis": {"global": "direct"},
                            "phase_product": {"step4": {"backend": "catalytic", "max_error": "25e-5"}},
                        },
                    },
                },
                "phaseProductEntry": parent_sha,
            },
            304,
            64,
            True,
        ),
        (
            "rust_v1_shave_hybrid",
            {
                "board": "full",
                "request": {**pp_req, "overflow": "shave"},
                "submitted": {
                    "submitted_readout": "semiclassical",
                    "submitted_comparator": "HRS-PP-hybrid",
                },
                "phaseProductEntry": parent_sha,
            },
            305,
            65,
            False,
        ),
        (
            "rust_v1_scratch_signed_k9",
            {"schema": "forshor-rust.submission/v1", "board": "pp", "request": k9_scratch_req, "submitted": {}},
            306,
            66,
            True,
        ),
    ]
    for rv_name, rv_doc, rv_pr, rv_subno, rv_rat in rust_v1_specs:
        rust_v1_pub, rust_v1_sc = exp.export_publish_request(
            rv_doc,
            binary,
            pr_number=rv_pr,
            submission_number=rv_subno,
            mode="forshor-rust-v1",
            forshor_rust_commit=rust_v1_commit,
        )
        assert rust_v1_pub["model"]["id"] == "forshor-rust-v1", rv_name
        assert rust_v1_pub["submission"]["verification"]["forshorRust"]["schema"] == "forshor-rust.verification/v1", rv_name
        assert rust_v1_pub["priced"][0]["row"]["trust"]["forshorRust"] in ("verified-s5", "verified-s4", "verified-s2"), rv_name
        verify_panel_invariants(rv_name, rust_v1_pub)
        verify_sidecar(rv_name, rust_v1_pub, rust_v1_sc, expect_rational_t=rv_rat)
        ok_py, err_py = validate_json_schema_python(rust_v1_pub, schema_site_view)
        assert ok_py, f"forshor-rust-v1 jsonschema failed on {rv_name}: {err_py}"
        python_schema_passes += 1
        tsx_batch.append({"name": rv_name, "expectPass": True, "payload": rust_v1_pub})

    ext80 = check_direct_receipt_reads()
    from fractions import Fraction as _Frac  # noqa: F401
    # Verify forshor-rust-v1 panel carrying composeSpec.directExt passes both Python JSON Schema and live Zod.
    rust_v1_ext = copy.deepcopy(tsx_batch[-1]["payload"])
    ext_spec = {
        "schema": "forshor-rust.compose-spec/v1",
        "directExt": dict(ext80["directExt"]),
    }
    rust_v1_ext["archive"]["composeSpec"] = dict(ext_spec)
    for item in rust_v1_ext["priced"]:
        if isinstance(item["panel"].get("fullRun"), dict):
            item["panel"]["fullRun"]["composeSpec"] = dict(ext_spec)
        else:
            item["panel"]["composeSpec"] = dict(ext_spec)
    ok_ext_py, err_ext_py = validate_json_schema_python(rust_v1_ext, schema_site_view)
    assert ok_ext_py, f"forshor-rust-v1 directExt jsonschema failed: {err_ext_py}"
    python_schema_passes += 1
    tsx_batch.append({"name": "rust_v1_direct_ext_80bit", "expectPass": True, "payload": rust_v1_ext})

    # Negative controls: invalid or self-referencing primitive_from MUST raise ValueError.
    try:
        exp.export_publish_request(
            {"board": "full", "request": pp_req, "submitted": {}, "phaseProductEntry": "NOT_A_40_HEX_SHA"},
            binary,
            pr_number=116,
            submission_number=16,
        )
        raise AssertionError("invalid primitive_from was silently accepted!")
    except ValueError:
        pass
    try:
        self_sha = "2" * 40
        exp.export_publish_request(
            {"board": "full", "request": pp_req, "submitted": {}},
            binary,
            head_sha=self_sha,
            primitive_from=self_sha,
            pr_number=117,
            submission_number=17,
        )
        raise AssertionError("self-referencing primitive_from == head_sha was silently accepted!")
    except ValueError:
        pass

    # ---- Adversarial Negative Controls ----
    # Neg 1: Smuggle `c_post: "UNPRICED"` into publish_request root
    neg_cpost_root = copy.deepcopy(generated["pp_plain_4delta"][0])
    neg_cpost_root["c_post"] = "UNPRICED"
    try:
        exp.assert_firewall_clean(neg_cpost_root)
        raise AssertionError("assert_firewall_clean failed to catch smuggled c_post")
    except ValueError:
        pass
    ok_py, _ = validate_json_schema_python(neg_cpost_root, schema_site_view)
    assert not ok_py, "JSON Schema must reject smuggled c_post"
    tsx_batch.append({
        "name": "neg_smuggle_c_post_root",
        "expectPass": False,
        "expectErrorRegex": "unrecognized_keys|Unrecognized key",
        "payload": neg_cpost_root,
    })

    # Neg 2: Smuggle `c_post` + `T_num`/`T_den` + `assurance_grade` into panel
    neg_cpost_panel = copy.deepcopy(generated["pp_plain_4delta"][0])
    neg_cpost_panel["priced"][0]["panel"]["c_post"] = "UNPRICED"
    neg_cpost_panel["priced"][0]["panel"]["T_num"] = "12345"
    neg_cpost_panel["priced"][0]["panel"]["T_den"] = "1"
    neg_cpost_panel["priced"][0]["panel"]["assurance_grade"] = "S5"
    ok_py, _ = validate_json_schema_python(neg_cpost_panel, schema_site_view)
    assert not ok_py, "JSON Schema must reject smuggled panel provenance fields"
    tsx_batch.append({
        "name": "neg_smuggle_provenance_panel",
        "expectPass": False,
        "expectErrorRegex": "unrecognized_keys|Unrecognized key",
        "payload": neg_cpost_panel,
    })

    # Neg 3: Non-1e-2 delta on `shave`
    neg_shave_delta = copy.deepcopy(generated["pp_full_shave_1e2_only"][0])
    extra_shave = copy.deepcopy(neg_shave_delta["priced"][0])
    extra_shave["delta"] = "3e-4"
    extra_shave["panel"]["delta"] = "3e-4"
    extra_shave["panel"]["tBreakdown"]["delta"] = 3e-4
    extra_shave["row"]["detail"] = extra_shave["row"]["detail"].replace("-1e-2.json", "-3e-4.json")
    neg_shave_delta["priced"].append(extra_shave)
    tsx_batch.append({
        "name": "neg_shave_non_1e2",
        "expectPass": False,
        "expectErrorRegex": "every board x delta|priced only at 1e-2",
        "payload": neg_shave_delta,
    })

    # Neg 4: Non-1e-2 delta on `hybrid` full
    neg_hybrid_delta = copy.deepcopy(generated["full_hybrid_1e2_only"][0])
    extra_hyb = copy.deepcopy(neg_hybrid_delta["priced"][0])
    extra_hyb["delta"] = "3e-4"
    extra_hyb["panel"]["delta"] = "3e-4"
    extra_hyb["panel"]["tBreakdown"]["delta"] = 3e-4
    extra_hyb["row"]["detail"] = extra_hyb["row"]["detail"].replace("-1e-2.json", "-3e-4.json")
    neg_hybrid_delta["priced"].append(extra_hyb)
    tsx_batch.append({
        "name": "neg_hybrid_non_1e2",
        "expectPass": False,
        "expectErrorRegex": "hybrid's full board is priced at delta 1e-2 only",
        "payload": neg_hybrid_delta,
    })

    # Neg 5: Non-1e-2 delta on `leaf`
    neg_leaf_delta = copy.deepcopy(generated["pp_full_leaf_mixed_fallback_1e2_only"][0])
    extra_leaf = copy.deepcopy(neg_leaf_delta["priced"][0])
    extra_leaf["delta"] = "3e-4"
    extra_leaf["panel"]["delta"] = "3e-4"
    extra_leaf["panel"]["tBreakdown"]["delta"] = 3e-4
    extra_leaf["row"]["detail"] = extra_leaf["row"]["detail"].replace("-1e-2.json", "-3e-4.json")
    neg_leaf_delta["priced"].append(extra_leaf)
    tsx_batch.append({
        "name": "neg_leaf_non_1e2",
        "expectPass": False,
        "expectErrorRegex": "PhaseProduct leaf submission is priced at delta 1e-2 only",
        "payload": neg_leaf_delta,
    })

    # Neg 6: Tamper `levels[0].T` -> fails sum(levels.T) == panel.T
    neg_level_t = copy.deepcopy(generated["pp_plain_4delta"][0])
    neg_level_t["priced"][0]["panel"]["levels"][0]["T"] += 1000.0
    tsx_batch.append({
        "name": "neg_tamper_level_t_sum",
        "expectPass": False,
        "expectErrorRegex": "level T does not sum to the policy T",
        "payload": neg_level_t,
    })

    # Neg 7: Tamper `levels[-1].rotations` -> fails sum(levels.rotations) == gateCounts.rotation
    neg_level_rot = copy.deepcopy(generated["ptp_plain_4delta"][0])
    neg_level_rot["priced"][0]["panel"]["levels"][-1]["rotations"] += 1
    tsx_batch.append({
        "name": "neg_tamper_level_rotations",
        "expectPass": False,
        "expectErrorRegex": "level rotations do not sum to the gate count",
        "payload": neg_level_rot,
    })

    # Neg 8: Placing `fullRun.kick` on non-1e-2 delta (`3e-4`) -> fails checkKickBlock:4073!
    neg_kick_delta = copy.deepcopy(generated["full_selective_kick_step4"][0])
    neg_kick_delta["priced"][1]["panel"]["fullRun"]["kick"] = copy.deepcopy(
        neg_kick_delta["priced"][0]["panel"]["fullRun"]["kick"]
    )
    tsx_batch.append({
        "name": "neg_kick_non_1e2",
        "expectPass": False,
        "expectErrorRegex": "selective kick is priced on the full board at delta 1e-2 only",
        "payload": neg_kick_delta,
    })

    # Assemble a multi-board BundleV2 across pp, ptp, and full (including semiclassical full)
    # and validate it LIVE against parseBundleV2 + ALL 6 contracts/v2/*.schema.json!
    bundle_requests = [
        generated["pp_plain_4delta"][0],
        generated["ptp_plain_4delta"][0],
        generated["full_semiclassical_4delta"][0],
    ]

    # Run ALL positive, negative & full-bundle cases LIVE through the site's REAL tsx validator!
    tsx_out = run_live_site_tsx_validator(tsx_batch, bundle_requests, schema_site_view)
    tsx_results = tsx_out["results"]
    bundle_check = tsx_out["bundleCheck"]
    assert bundle_check["ok"], f"parseBundleV2 / 6-schema check failed: {bundle_check['error']}"
    assert bundle_check["boards"] == 12, bundle_check
    assert bundle_check["charts"] == 12, bundle_check
    assert bundle_check["panels"] == 16, bundle_check
    assert bundle_check["schemasValidated"] == 6, bundle_check

    import re as _re
    pos_passed = 0
    pos_panels_passed = 0
    neg_rejected = 0
    for spec, res in zip(tsx_batch, tsx_results):
        name = spec["name"]
        if spec["expectPass"]:
            assert res["ajvPubOk"], f"{name}: Ajv2020 publish-request failed: {res['ajvPubError']}"
            assert res["ajvPanelsOk"], f"{name}: Ajv2020 policy-panel failed: {res['ajvPanelsError']}"
            assert res["zodOk"], f"{name}: REAL results-v2.ts parsePublishRequest/checkPanel failed: {res['zodError']}"
            assert res["epochVerified"], f"{name}: epoch verification failed"
            pos_passed += 1
            pos_panels_passed += int(res["panelsChecked"])
        else:
            assert not res["zodOk"], f"{name}: negative control unexpectedly PASSED results-v2.ts!"
            if spec.get("expectErrorRegex"):
                assert _re.search(spec["expectErrorRegex"], res["zodError"] or ""), (
                    f"{name}: unexpected error message: {res['zodError']}"
                )
            if name.startswith("neg_smuggle_"):
                assert (not res["ajvPubOk"]) or (not res["ajvPanelsOk"]), (
                    f"{name}: Ajv2020 unexpectedly accepted smuggled provenance field!"
                )
            neg_rejected += 1

    return {
        "positive_publish_requests_passed": pos_passed,
        "positive_panels_checkPanel_passed": pos_panels_passed,
        "python_jsonschema_passed": python_schema_passes,
        "negative_controls_rejected": neg_rejected,
        "bundle_v2_check": bundle_check,
        "cases": [
            {
                "name": r["name"],
                "expectPass": r["expectPass"],
                "ajvPubOk": r["ajvPubOk"],
                "ajvPanelsOk": r["ajvPanelsOk"],
                "zodOk": r["zodOk"],
                "panelsChecked": r["panelsChecked"],
                "error": r["zodError"],
            }
            for r in tsx_results
        ],
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=None, help="Existing `forshor` binary (if omitted, builds in a temp dir and cleans up)")
    ap.add_argument("--site-repo", type=Path, default=None, help="Path to local read-only site checkout (defaults to $SITE_REPO)")
    args = ap.parse_args(argv)

    site_repo = resolve_site_repo(args.site_repo)
    with tempfile.TemporaryDirectory(prefix="forshor_rust_site_v2_bin_") as tmp_bin:
        binary = args.binary if args.binary is not None else build_temp_forshor_binary(Path(tmp_bin))
        summary = run_suite(binary, site_repo)
        print(json.dumps(summary, indent=2))
        print(
            f"PASS: {summary['positive_publish_requests_passed']} live forshor.publish/v2 requests "
            f"({summary['positive_panels_checkPanel_passed']} PolicyPanels) + full BundleV2 "
            f"({summary['bundle_v2_check']['boards']} boards, {summary['bundle_v2_check']['charts']} charts, "
            f"{summary['bundle_v2_check']['panels']} panels, {summary['bundle_v2_check']['schemasValidated']}/6 JSON Schemas) "
            f"passed REAL site Ajv2020 + jsonschema + TypeScript parsePublishRequest/checkPanel/parseBundleV2; "
            f"{summary['negative_controls_rejected']}/{summary['negative_controls_rejected']} negative controls rejected."
        )
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
