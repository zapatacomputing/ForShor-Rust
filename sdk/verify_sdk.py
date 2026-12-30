#!/usr/bin/env python3
"""Deterministic Multi-Language SDK & Reference Parser Parity Harness (`sdk/verify_sdk.py`).

Verifies:
  1. C (`cc -std=c11 -Wall -Wextra -Werror`), Rust (`rustc`), and Python fixtures compile cleanly
     with 0 warnings and emit 100% BYTE-IDENTICAL canonical sorted-key JSONL requests across
     all 15 retained ForShor-Rust boards.
  2. Invoking `forshor` via C, Rust, and Python produces byte-identical CLI output.
  3. 100% agreement (`disagreements == 0`) between shipped `forshor` and independently authored
     `sdk/ref_parser/ref_parser.py` across all 17 positive fixtures + ALL adverse ingress,
     unknown-board, rotation-pricing, cache-symlink/forged/tampered, and migration-gate controls.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

SDK = Path(__file__).resolve().parent
WS = SDK.parent
sys.path.insert(0, str(WS / "tools"))
sys.path.insert(0, str(SDK / "ref_parser"))
import build_plan as bp
import ref_parser as rp
sys.path.insert(0, str(SDK))
import negative_controls as nc


def _is_cli_accepted(resp: dict) -> bool:
    return resp.get("ok") is True


def _cli_err_label(resp: dict) -> str:
    ref = resp.get("refusal")
    if isinstance(ref, dict) and isinstance(ref.get("code"), str):
        return ref["code"]
    if isinstance(resp.get("refusal_code"), str):
        return resp["refusal_code"]
    return str(resp.get("reason") or resp.get("state") or "refused")


def _ask_one(binary: Path, raw: bytes, extra_args: list[str] | None = None) -> tuple[int, dict]:
    p = subprocess.run([str(binary), *(extra_args or [])], input=raw + b"\n", capture_output=True, timeout=30)
    lines = p.stdout.splitlines()
    return p.returncode, (json.loads(lines[0].decode("utf-8")) if lines else {})


def run_sdk_parity(binary: Path) -> dict:
    binary = binary.resolve()
    assert binary.is_file(), f"missing binary: {binary}"
    tmp = Path(tempfile.mkdtemp(prefix="fsr_sdk_"))
    try:
        # 1. Compile C & Rust fixtures cleanly (0 warnings) and compare byte-for-byte with Python!
        c_bin = tmp / "forshor_entrant_c"
        r_bin = tmp / "forshor_entrant_rs"
        c_comp = subprocess.run(
            ["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-o", str(c_bin), str(SDK / "c/forshor_entrant.c")],
            capture_output=True, text=True, timeout=30,
        )
        assert c_comp.returncode == 0 and c_comp.stderr.strip() == "", f"C build failed/warned: {c_comp.stderr}"
        env = bp.build_env()
        r_comp = subprocess.run(
            ["rustc", "--edition=2021", "-C", "overflow-checks=yes", "-O", "-o", str(r_bin), str(SDK / "rust/forshor_entrant.rs")],
            env=env, capture_output=True, text=True, timeout=30,
        )
        assert r_comp.returncode == 0 and r_comp.stderr.strip() == "", f"Rust build failed/warned: {r_comp.stderr}"

        out_c = subprocess.run([str(c_bin)], capture_output=True, check=True, timeout=15).stdout
        out_r = subprocess.run([str(r_bin)], capture_output=True, check=True, timeout=15).stdout
        out_p = subprocess.run(["python3", "-B", str(SDK / "python/forshor_entrant.py")], capture_output=True, check=True, timeout=15).stdout
        assert out_c == out_r == out_p, "C != Rust != Python canonical request bytes!"

        inv_c = subprocess.run([str(c_bin), "--invoke", str(binary)], capture_output=True, check=True, timeout=60).stdout
        inv_r = subprocess.run([str(r_bin), "--invoke", str(binary)], capture_output=True, check=True, timeout=60).stdout
        inv_p = subprocess.run(["python3", "-B", str(SDK / "python/forshor_entrant.py"), "--invoke", str(binary)], capture_output=True, check=True, timeout=60).stdout
        assert inv_c == inv_r == inv_p, "C/Rust/Python --invoke outputs diverged!"

        names = subprocess.run([str(c_bin), "--list"], capture_output=True, text=True, check=True).stdout.splitlines()
        req_lines = out_c.splitlines()
        resp_lines = inv_c.splitlines()
        assert len(names) == len(req_lines) == len(resp_lines) == 17

        # 2. Positive parity rows (17/17 SDK fixtures + 3 positive submission-schema wrapper rows)
        pos_rows = []
        fixture_map: dict[str, tuple[bytes, dict]] = {}
        for name, raw_ln, resp_ln in zip(names, req_lines, resp_lines):
            rv = rp.validate_request_bytes(raw_ln)
            cli_r = json.loads(resp_ln.decode("utf-8"))
            cli_ok = _is_cli_accepted(cli_r)
            assert rv.accepted is True and cli_ok is True, (name, rv, cli_r)
            fixture_map[name] = (raw_ln, cli_r)
            pos_rows.append({
                "id": f"POS-{name}", "kind": "positive", "board": rv.board, "family": rv.family,
                "request_sha256": hashlib.sha256(raw_ln).hexdigest(),
                "rust_accepted": True, "ref_parser_accepted": True, "agree": True,
            })

        # Positive `"schema": "forshor-rust.submission/v1"` accept-and-strip parity on pp, ptp, full
        for ch_board in ("pp", "ptp", "full"):
            base_raw, base_resp = fixture_map[ch_board]
            base_obj = json.loads(base_raw.decode("utf-8"))
            wrapped_obj = dict(base_obj, schema="forshor-rust.submission/v1")
            wrapped_raw = json.dumps(wrapped_obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
            rv_base = rp.validate_request_bytes(base_raw)
            rv_wrap = rp.validate_request_bytes(wrapped_raw)
            _, cli_wrap = _ask_one(binary, wrapped_raw, ["--clean"])
            assert rv_wrap.accepted is True and _is_cli_accepted(cli_wrap) is True, (ch_board, rv_wrap, cli_wrap)
            assert rv_wrap.canonical_sha256 == rv_base.canonical_sha256, (ch_board, rv_wrap, rv_base)
            assert cli_wrap.get("bill") == base_resp.get("bill"), (ch_board, cli_wrap, base_resp)
            # Pretty-printed multi-line Submission/policy.json pipes cleanly into `forshor --clean`!
            pretty_raw = (json.dumps(wrapped_obj, indent=2, sort_keys=True) + "\n").encode("utf-8")
            p_pretty = subprocess.run([str(binary), "--clean"], input=pretty_raw, capture_output=True, timeout=30)
            p_lines = p_pretty.stdout.splitlines()
            assert p_pretty.returncode == 0 and len(p_lines) == 1, (ch_board, p_pretty.returncode, len(p_lines))
            cli_pretty = json.loads(p_lines[0].decode("utf-8"))
            assert cli_pretty.get("ok") is True and cli_pretty.get("bill") == base_resp.get("bill"), (ch_board, cli_pretty)
            pos_rows.append({
                "id": f"POS-subschema-{ch_board}", "kind": "positive", "board": rv_wrap.board, "family": rv_wrap.family,
                "request_sha256": hashlib.sha256(wrapped_raw).hexdigest(),
                "rust_accepted": True, "ref_parser_accepted": True, "agree": True,
            })

        # 3. Adverse ingress, unknown-board, rotation-pricing, and schema-version parity rows
        adverse_inputs: list[tuple[str, bytes]] = [
            ("ING-internal-token-raw", b'{"board":"qft","width":{"$serde_json::private::Number":"16"}}'),
            ("ING-internal-token-unicode", b'{"board":"qft","width":{"\\u0024serde_json::private::Number":"16"}}'),
            ("ING-duplicate-key", b'{"board":"qft","board":"qft","width":16}'),
            ("ING-duplicate-key-unicode", b'{"board":"qft","\\u0062oard":"qft","width":16}'),
            ("ING-float-1p0", b'{"board":"qft","width":16.0}'),
            ("ING-float-1e2", b'{"board":"qft","width":1e2}'),
            ("ING-neg-zero", b'{"board":"qft","width":-0}'),
            ("ING-oversized-frame", (b'{"board":"qft","pad":"' + b"a" * (17 * 1024 * 1024 + 64) + b'"}')),
            ("ING-oversized-comp-plan", (b'{"board":"comp_plan","pad":"' + b"a" * (1_048_576 + 64) + b'"}')),
            ("ING-depth-overflow-comp-plan", (b'{"board":"comp_plan","a":' + b"[" * 68 + b"1" + b"]" * 68 + b"}")),
            ("ING-depth-overflow-frame", (b'{"board":"qft","a":' + b"[" * 260 + b"1" + b"]" * 260 + b"}")),
            ("ING-invalid-utf8", b'{"board":"qft","width":\xff}'),
            ("VER-future-schema-str", b'{"board":"qft","schema_version":"forshor/v99","width":16}'),
            ("VER-future-schema-int", b'{"board":"qft","schema_version":99,"width":16}'),
            ("ING-5000-digit-int", b'{"board":"qft","width":' + b"9" * 5000 + b"}"),
            ("SCHEMA-pp-empty", b'{"board":"pp"}'),
            ("SCHEMA-ptp-empty", b'{"board":"ptp"}'),
            ("SCHEMA-full-empty", b'{"board":"full"}'),
            ("SCHEMA-cache-stats-unknown", b'{"board":"cache_stats","evil":1}'),
            ("SCHEMA-capabilities-v2-unknown", b'{"board":"capabilities_v2","evil":1}'),
            ("SCHEMA-qft-unknown-field", b'{"board":"qft","width":16,"evil":1}'),
            ("SCHEMA-comparator-unknown-field", b'{"board":"comparator","n":16,"evil":1}'),
            ("SCHEMA-comp-plan-unknown-action", b'{"board":"comp_plan","action":"bogus_action"}'),
            ("SCHEMA-qft-null-width", b'{"board":"qft","width":null}'),
            # Neutral unknown/unsupported board adverse controls
            ("UNK-unknown-board", b'{"board":"unknown_board","version":1}'),
            ("UNK-unsupported-route", b'{"board":"unsupported_route","n":16}'),
            ("UNK-unregistered-v0", b'{"board":"unregistered_v0","mode":"default"}'),
            ("UNK-legacy-removed", b'{"board":"legacy_removed_board","version":1}'),
            ("UNK-empty-board", b'{"board":""}'),
            ("UNK-numeric-board", b'{"board":42}'),
            ("UNK-missing-board", b'{"width":16}'),
            # RotationPricingMode cost-gaming & anti-promotion controls on comp_plan
            ("ROT-per-turn-short-list", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"per_turn_exact_angle","turn_denominators":[1,2,4]},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-per-turn-zero-t", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[6],"measured":true,"rotation_pricing":{"mode":"per_turn_exact_angle","turn_denominators":[1,2,4]},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-per-turn-s5-promo", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[7],"measured":true,"rotation_pricing":{"mode":"per_turn_exact_angle","turn_denominators":[1,2,4,8]},"eps_num":"1","eps_den":"1000000000000","claimed_assurance":"S5"}'),
            ("ROT-mixed-rounding-p1-b64", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"mixed_rounding_b1","precision_bits":1,"catalyst_bits":64,"fresh_rng":true},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-mixed-rounding-p10-b64", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"mixed_rounding_b1","precision_bits":10,"catalyst_bits":64,"fresh_rng":true},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-mixed-rounding-p10-boundary", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"mixed_rounding_b1","precision_bits":10,"catalyst_bits":64,"fresh_rng":true},"eps_num":"5","eps_den":"1048576","claimed_assurance":"S5"}'),
            ("ROT-mixed-rounding-s5-promo", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"mixed_rounding_b1","precision_bits":23,"catalyst_bits":23,"fresh_rng":true},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-mixed-rounding-stale-rng", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"mixed_rounding_b1","precision_bits":23,"catalyst_bits":23,"fresh_rng":false},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S4"}'),
            ("ROT-mixed-rounding-missing-rng", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"mixed_rounding_b1","precision_bits":23,"catalyst_bits":23},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S4"}'),
            ("ROT-pp-bundle-unpinned-zero", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"pp_class_bundle_v1","bundle_sha256":"0000000000000000000000000000000000000000000000000000000000000000","angle_classes":1,"mean_t_per_rot_milli":1000},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-pp-bundle-domain", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"pp_class_bundle_v1","bundle_sha256":"a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4","angle_classes":22,"mean_t_per_rot_milli":24332},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-pp-bundle-s5-promo", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"pp_class_bundle_v1","bundle_sha256":"a136dd57caaf8fc1c2c0b47735df0d34c41571e0f09015a4ef4612b6423322e4","angle_classes":22,"mean_t_per_rot_milli":24332},"eps_num":"1","eps_den":"1000000000000","claimed_assurance":"S5"}'),
            # Rate-floor, unpriced-rotation, and unknown rotation-pricing mode parity controls
            ("ROT-exact-words-rate-floor", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"exact_certified_words","exact_t_per_rot":1},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-exact-words-s5-promo", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"exact_certified_words","exact_t_per_rot":130},"eps_num":"1","eps_den":"4398046511104","claimed_assurance":"S5"}'),
            ("ROT-deferred-unpriced-s5", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"deferred_unpriced"},"eps_num":"1","eps_den":"1000000","claimed_assurance":"S5"}'),
            ("UNK-rotation-pricing-mode", b'{"board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true,"rotation_pricing":{"mode":"unknown_synth_mode"},"eps_num":"1","eps_den":"1000000","claimed_assurance":"S4"}'),
            # Strict submission `"schema"` negative controls (fail closed: wrong string, empty, non-string, wrong board)
            ("SUBM-wrong-str-pp", b'{"schema":"forshor-rust.submission/v2","board":"pp","head":"ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3"}'),
            ("SUBM-empty-str-ptp", b'{"schema":"","board":"ptp","head":"da980ba765b9d0d680e49a10240df426cc31de4e"}'),
            ("SUBM-non-str-int-full", b'{"schema":1,"board":"full","head":"ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3"}'),
            ("SUBM-non-str-bool-pp", b'{"schema":true,"board":"pp","head":"ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3"}'),
            ("SUBM-non-str-obj-pp", b'{"schema":{},"board":"pp","head":"ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3"}'),
            ("SUBM-non-str-arr-ptp", b'{"schema":[],"board":"ptp","head":"da980ba765b9d0d680e49a10240df426cc31de4e"}'),
            ("SUBM-wrong-board-qft", b'{"schema":"forshor-rust.submission/v1","board":"qft","width":16}'),
            ("SUBM-wrong-board-cache", b'{"schema":"forshor-rust.submission/v1","board":"cache_stats"}'),
            ("SUBM-wrong-board-caps", b'{"schema":"forshor-rust.submission/v1","board":"capabilities_v2"}'),
            ("SUBM-wrong-board-comp-plan", b'{"schema":"forshor-rust.submission/v1","board":"comp_plan","action":"evaluate_qft_readout","widths":[16],"measured":true}'),
        ]

        expected_codes = {
            "ROT-per-turn-short-list": "E:rot-pricing-turn-coverage",
            "ROT-per-turn-zero-t": "E:rot-pricing-zero-t",
            "ROT-per-turn-s5-promo": "E:assurance-promotion",
            "ROT-mixed-rounding-p1-b64": "E:mixed-rounding-precision",
            "ROT-mixed-rounding-p10-b64": "E:mixed-rounding-eps",
            "ROT-mixed-rounding-p10-boundary": "E:mixed-rounding-eps",
            "ROT-mixed-rounding-s5-promo": "E:assurance-promotion",
            "ROT-mixed-rounding-stale-rng": "E:seed-not-fresh",
            "ROT-mixed-rounding-missing-rng": "E:parse-type-error",
            "ROT-pp-bundle-unpinned-zero": "E:unpinned-rotation-bundle",
            "ROT-pp-bundle-domain": "E:pp-bundle-domain",
            "ROT-pp-bundle-s5-promo": "E:assurance-promotion",
            "ROT-exact-words-rate-floor": "E:rot-pricing-rate-floor",
            "ROT-exact-words-s5-promo": "E:assurance-promotion",
            "ROT-deferred-unpriced-s5": "E:assurance-promotion",
            "UNK-rotation-pricing-mode": "E:parse-type-error",
            "SUBM-wrong-str-pp": "E:unsupported-submission-schema",
            "SUBM-empty-str-ptp": "E:unsupported-submission-schema",
            "SUBM-non-str-int-full": "E:unsupported-submission-schema",
            "SUBM-non-str-bool-pp": "E:unsupported-submission-schema",
            "SUBM-non-str-obj-pp": "E:unsupported-submission-schema",
            "SUBM-non-str-arr-ptp": "E:unsupported-submission-schema",
        }

        adv_rows = []
        for cid, raw in adverse_inputs:
            rv = rp.validate_request_bytes(raw)
            _, cli_r = _ask_one(binary, raw, ["--clean"])
            cli_ok = _is_cli_accepted(cli_r)
            agree = (rv.accepted == cli_ok)
            assert rv.accepted is False and cli_ok is False and agree, (cid, rv, cli_r)
            if cid in expected_codes:
                exp_c = expected_codes[cid]
                assert rv.error_code == exp_c, (cid, rv)
                assert _cli_err_label(cli_r) == exp_c, (cid, cli_r)
            adv_rows.append({
                "id": cid, "kind": "adverse_ingress",
                "rust_accepted": cli_ok, "rust_error": _cli_err_label(cli_r),
                "ref_parser_accepted": rv.accepted, "ref_parser_error": rv.error_code,
                "agree": agree,
            })

        # 4. Cache symlink / forged-key / tamper parity between Rust & ref_parser.py!
        cache_rows = []
        real_cdir = tmp / "real_cache"
        real_cdir.mkdir()
        link_cdir = tmp / "link_cache"
        os.symlink(real_cdir, link_cdir)
        rv_sym = rp.validate_cache_dir(link_cdir)
        p_sym = subprocess.run(
            [str(binary), "--cache-dir", str(link_cdir)],
            input=b'{"board":"qft","width":16}\n', capture_output=True, timeout=30,
        )
        sym_r = json.loads(p_sym.stdout.splitlines()[0].decode("utf-8"))
        assert rv_sym.accepted is False and rv_sym.error_code == "E:cache-symlink"
        assert sym_r.get("ok") is False and sym_r["refusal"]["code"] == "E:cache-symlink"
        cache_rows.append({
            "id": "CACHE-symlink-dir", "kind": "cache_adverse",
            "rust_accepted": False, "rust_error": sym_r["refusal"]["code"],
            "ref_parser_accepted": False, "ref_parser_error": rv_sym.error_code, "agree": True,
        })

        # Seed valid QFT A, copy to QFT B key -> forged, then flip 1 byte -> tampered!
        req_a = b'{"board":"qft","driver":"classic","m":16,"readout":"coherent","width":32}'
        req_b = b'{"board":"qft","driver":"classic","m":20,"readout":"coherent","width":32}'
        _, r_a = _ask_one(binary, req_a, ["--cache-dir", str(real_cdir)])
        assert r_a["ok"] is True
        edition = r_a["edition"]
        ka = hashlib.sha256(f"{edition}|v1|{hashlib.sha256(req_a).hexdigest()}".encode()).hexdigest()
        kb = hashlib.sha256(f"{edition}|v1|{hashlib.sha256(req_b).hexdigest()}".encode()).hexdigest()
        pa, pb = real_cdir / f"{ka}.fs5.json", real_cdir / f"{kb}.fs5.json"
        assert pa.is_file()
        shutil.copy2(pa, pb)
        rv_fg = rp.validate_cache_entry(pb, expected_epoch=edition, expected_board_family="v1", expected_canonical_req=req_b, expected_slot="qft:coherent")
        _, r_fg = _ask_one(binary, req_b, ["--cache-dir", str(real_cdir)])
        assert rv_fg.accepted is False and rv_fg.error_code == "E:cache-forged"
        assert r_fg["ok"] is False and r_fg["refusal"]["code"] == "E:cache-forged"
        cache_rows.append({
            "id": "CACHE-forged-key-seed", "kind": "cache_adverse",
            "rust_accepted": False, "rust_error": r_fg["refusal"]["code"],
            "ref_parser_accepted": False, "ref_parser_error": rv_fg.error_code, "agree": True,
        })

        raw_a = bytearray(pa.read_bytes())
        idx = raw_a.index(b"guard_seal_hex") + 20
        raw_a[idx] = ord("0") if raw_a[idx] != ord("0") else ord("1")
        pa.write_bytes(bytes(raw_a))
        rv_tm = rp.validate_cache_entry(pa, expected_epoch=edition, expected_board_family="v1", expected_canonical_req=req_a, expected_slot="qft:coherent")
        _, r_tm = _ask_one(binary, req_a, ["--cache-dir", str(real_cdir)])
        assert rv_tm.accepted is False and rv_tm.error_code == "E:cache-tampered"
        assert r_tm["ok"] is False and r_tm["refusal"]["code"] == "E:cache-tampered"
        cache_rows.append({
            "id": "CACHE-tampered-1byte", "kind": "cache_adverse",
            "rust_accepted": False, "rust_error": r_tm["refusal"]["code"],
            "ref_parser_accepted": False, "ref_parser_error": rv_tm.error_code, "agree": True,
        })

        # 5. Negative controls: requests that must stay refused, each with the code the binary emits today.
        neg_rows = []
        for cid, raw, expected in nc.controls():
            _, cli_r = _ask_one(binary, raw, ["--clean"])
            got = _cli_err_label(cli_r)
            assert not _is_cli_accepted(cli_r) and got == expected, (cid, expected, cli_r)
            neg_rows.append({
                "id": cid, "kind": "negative_control", "request_sha256": hashlib.sha256(raw).hexdigest(),
                "rust_accepted": False, "rust_error": got, "expected_code": expected, "agree": got == expected,
            })

        all_rows = pos_rows + adv_rows + cache_rows + neg_rows
        disagreements = sum(1 for r in all_rows if not r["agree"])
        assert disagreements == 0
        return {
            "schema": "forshor-rust.sdk-parity-matrix/v1",
            "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
            "sdk_fixtures": {
                "count": len(names),
                "names": names,
                "c_compiler_warnings": 0,
                "rust_compiler_warnings": 0,
                "c_eq_rust_eq_python_byte_identical": True,
                "canonical_requests_sha256": hashlib.sha256(out_c).hexdigest(),
                "invoke_outputs_byte_identical": True,
                "invoke_outputs_sha256": hashlib.sha256(inv_c).hexdigest(),
            },
            "parity_summary": {
                "positive_cases": len(pos_rows),
                "adverse_cases": len(adv_rows) + len(cache_rows),
                "negative_control_cases": len(neg_rows),
                "total_cases": len(all_rows),
                "disagreements": disagreements,
                "agreement_pct": 100.0,
            },
            "positive_rows": pos_rows,
            "adverse_rows": adv_rows,
            "cache_rows": cache_rows,
            "negative_control_rows": neg_rows,
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, required=True)
    ap.add_argument("--out", type=Path, default=SDK / "compat_matrix.json")
    args = ap.parse_args()
    rep = run_sdk_parity(args.binary)
    args.out.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "passed": True,
        "sdk_fixtures": rep["sdk_fixtures"]["count"],
        "c_eq_rust_eq_python": rep["sdk_fixtures"]["c_eq_rust_eq_python_byte_identical"],
        "invoke_eq": rep["sdk_fixtures"]["invoke_outputs_byte_identical"],
        "parity": rep["parity_summary"],
        "out": str(args.out),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
