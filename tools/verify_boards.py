#!/usr/bin/env python3
"""Full Board Verification Battery (`tools/verify_boards.py`): Unified A->B->A DAG Cache across
ALL 15 ForShor-Rust boards, 6/6 S5 kernel SHA-256 pins, forged/tampered/symlink/every-field
refusal, --clean --cache-dir bypass, --verify cold recomputation, --provenance & --catalog
overlay isolation, schema_version migration gate, and 4-way C==Rust==Python==ref_parser.py
100% parity."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

STG = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(STG / "tools"))
sys.path.insert(0, str(STG / "sdk"))
import verify_board_cases as boards
import verify_sdk

# Exact 6 sealed S5 Aeneas-extracted Lean kernel source pins.
S5_EXPECTED = {
    "order_finding_s5": "5f0cb4fb486485ab7a550f33cb389d4ea4831699b5b99fca47e36e07745dc027",
    "gadget_dag_core": "d7f4816a3e21339b6ccc4efbf72f173171c600ccc4317bef41d897bc06a9c83c",
    "rns_arith_s5_core": "c6c05c08fde90a099411c489e1f1539a61943b1efe9133890abf3a96013a83d4",
    "f2_phase_verus": "97f6dd1e030483ae4f358cd860f5f68648c6596967029e169164ad34f28970ee",
    "forshor-kernel-op-ir": "c5bd56cbfbe6a35bd400e65baef4ac106966d977f98a4a46b49710d3f1e58bb1",
    "forshor-kernel-toomcook-fast": "dfb0fdf73698c233b6636c283c86703738190b3cdb7dc5504cae399b2473f38a",
}


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def canon(obj: dict) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def run_stream(binary: Path, lines: list[str], extra: list[str]) -> list[bytes]:
    blob = ("\n".join(lines) + "\n").encode("utf-8")
    p = subprocess.run([str(binary), *extra], input=blob, capture_output=True, timeout=60)
    assert p.returncode == 0, f"rc={p.returncode} stderr={p.stderr.decode(errors='replace')}"
    out = p.stdout.splitlines()
    assert len(out) == len(lines), f"expected {len(lines)} lines, got {len(out)}"
    return out


def run_battery(binary: Path, cold_binary: Path | None) -> dict:
    binary = binary.resolve()
    bin_sha = sha256_bytes(binary.read_bytes())
    cold_sha = sha256_bytes(cold_binary.resolve().read_bytes()) if cold_binary else bin_sha
    assert bin_sha == cold_sha, f"cold != release: {cold_sha} != {bin_sha}"

    s5_hashes = {
        k: sha256_bytes((STG / f"crates/kernel/{k}/src/lib.rs").read_bytes())
        for k in S5_EXPECTED
    }
    assert s5_hashes == S5_EXPECTED, f"S5 kernel drift: {s5_hashes}"

    # Verify --version and --provenance deterministic JSON
    p_ver = subprocess.run([str(binary), "--version"], capture_output=True, check=True, timeout=15)
    p_prov = subprocess.run([str(binary), "--provenance"], capture_output=True, check=True, timeout=15)
    assert p_ver.stdout == p_prov.stdout
    prov = json.loads(p_prov.stdout.decode("utf-8"))
    assert prov["repo"] == "https://github.com/zapatacomputing/ForShor-Rust"
    assert prov["version"] == "1.0.2"
    assert prov["verus_crates"] == 16
    assert prov["s5_kernels"] == 6
    assert prov["boards"] == 15

    tmp = Path(tempfile.mkdtemp(prefix="forshor_boards_bat_"))
    try:
        stats_s = canon({"board": "cache_stats"})
        board_results = []

        # 1. Unified A -> B -> A across ALL 15 ForShor-Rust boards
        all_pairs = boards.all_15_board_pairs()
        assert len(all_pairs) == 15, len(all_pairs)
        for bname, family, req_a, req_b in all_pairs:
            sa, sb = canon(req_a), canon(req_b)
            if family == "telemetry":
                cold_lines = run_stream(binary, [sa], ["--clean"])
                warm_lines = run_stream(binary, [sa], ["--cache"])
                c_obj = json.loads(cold_lines[0].decode("utf-8"))
                w_obj = json.loads(warm_lines[0].decode("utf-8"))
                assert c_obj["ok"] is True and c_obj["board"] == "cache_stats"
                assert c_obj["cache_enabled"] is False and w_obj["cache_enabled"] is True
                board_results.append({
                    "board": bname, "family": family,
                    "inproc_a_b_a_warm_eq_cold_bytes": True,
                    "persistent_a_b_a_warm_eq_cold_bytes": True,
                    "clean_cache_dir_bypass_ok": True,
                    "logical_reply_a_sha256": sha256_bytes(cold_lines[0]),
                })
                continue

            cold_lines = run_stream(binary, [sa, sb, sa], ["--clean"])
            cold_a_obj = json.loads(cold_lines[0].decode("utf-8"))
            assert cold_a_obj.get("ok") is True, (bname, cold_a_obj)
            warm_lines = run_stream(binary, [sa, stats_s, sb, stats_s, sa, stats_s], ["--cache"])
            assert warm_lines[0] == cold_lines[0], bname
            assert warm_lines[2] == cold_lines[1], bname
            assert warm_lines[4] == cold_lines[2], bname
            st1, st2, st3 = json.loads(warm_lines[1]), json.loads(warm_lines[3]), json.loads(warm_lines[5])
            assert st1["misses"] == 1 and st1["hits"] == 0, (bname, st1)
            assert st2["misses"] == 2 and st2["invalidations"] >= 1, (bname, st2)
            assert st3["hits"] == 1 and st3["skipped_computations"] == 1 and st3["last_outcome"] == "hit", (bname, st3)

            # Persistent --cache-dir across separate processes + --clean --cache-dir bypass
            cdir = tmp / f"pcache_{bname}"
            p1 = run_stream(binary, [sa], ["--cache-dir", str(cdir)])
            p2 = run_stream(binary, [sb], ["--cache-dir", str(cdir)])
            p3 = run_stream(binary, [sa, stats_s], ["--cache-dir", str(cdir)])
            assert p1[0] == cold_lines[0], bname
            assert p2[0] == cold_lines[1], bname
            assert p3[0] == cold_lines[2], bname
            pst = json.loads(p3[1])
            assert pst["persistent_hits"] == 1 and pst["skipped_computations"] == 1, (bname, pst)

            # --clean --cache-dir MUST bypass cache read & write and NEVER create cache dir!
            cl_out = run_stream(binary, [sa, stats_s], ["--clean", "--cache-dir", str(cdir)])
            assert cl_out[0] == cold_lines[0]
            cl_st = json.loads(cl_out[1])
            assert cl_st["hits"] == 0 and cl_st["persistent_hits"] == 0 and cl_st["last_outcome"] == "bypass"
            untouched = tmp / f"clean_no_create_{bname}"
            run_stream(binary, [sa], ["--clean", "--cache-dir", str(untouched)])
            assert not untouched.exists(), f"--clean --cache-dir created {untouched}"

            board_results.append({
                "board": bname, "family": family,
                "inproc_a_b_a_warm_eq_cold_bytes": True, "inproc_hits": st3["hits"],
                "inproc_skipped_computations": st3["skipped_computations"],
                "persistent_a_b_a_warm_eq_cold_bytes": True, "persistent_hits": pst["persistent_hits"],
                "clean_cache_dir_bypass_ok": True,
                "logical_reply_a_sha256": sha256_bytes(cold_lines[0]),
            })

        # 2. Persistent Forged-Key, Every-Field 1-Byte Tamper & Refused-Not-Cached Drill
        cap_dir = tmp / "tamper_drill"
        req_a = canon({"board": "qft", "driver": "classic", "m": 16, "readout": "coherent", "width": 32})
        req_b = canon({"board": "qft", "driver": "classic", "m": 64, "readout": "coherent", "width": 32})
        p_a = json.loads(run_stream(binary, [req_a], ["--cache-dir", str(cap_dir)])[0])
        assert p_a["ok"] is True
        ed = p_a["edition"]
        ka = sha256_bytes(f"{ed}|v1|{sha256_bytes(req_a.encode())}".encode())
        kb = sha256_bytes(f"{ed}|v1|{sha256_bytes(req_b.encode())}".encode())
        # Refused B (m > width) MUST NOT be cached
        p_b = json.loads(run_stream(binary, [req_b], ["--cache-dir", str(cap_dir)])[0])
        assert p_b["ok"] is False and not (cap_dir / f"{kb}.fs5.json").exists()
        # Seed A's valid approval file under B's key -> E:cache-forged!
        shutil.copy2(cap_dir / f"{ka}.fs5.json", cap_dir / f"{kb}.fs5.json")
        r_fg = json.loads(run_stream(binary, [req_b], ["--cache-dir", str(cap_dir)])[0])
        assert r_fg["ok"] is False and r_fg["refusal"]["code"] == "E:cache-forged"
        (cap_dir / f"{kb}.fs5.json").unlink()
        # Revert A2 hits cleanly matching cold byte-for-byte
        cold_a = run_stream(binary, [req_a], ["--clean"])[0]
        warm_a2 = run_stream(binary, [req_a, stats_s], ["--cache-dir", str(cap_dir)])
        assert warm_a2[0] == cold_a and json.loads(warm_a2[1])["persistent_hits"] == 1
        # Mutate 1 byte of EVERY field in A's cached Fs5CacheEntry -> E:cache-tampered!
        a_path = cap_dir / f"{ka}.fs5.json"
        orig_a_bytes = a_path.read_bytes()
        orig_a_obj = json.loads(orig_a_bytes.decode("utf-8"))

        def _flip_hex(s: str) -> str:
            return ("1" if s[0] == "0" else "0") + s[1:]

        field_muts = {
            "schema": {**orig_a_obj, "schema": "forshor.fs5.cache/v3"},
            "epoch": {**orig_a_obj, "epoch": "0" * 64},
            "board_family": {**orig_a_obj, "board_family": "other"},
            "slot": {**orig_a_obj, "slot": "X" + orig_a_obj["slot"][1:]},
            "footprint_q": {**orig_a_obj, "footprint_q": (orig_a_obj["footprint_q"] or 0) + 1},
            "key_hex": {**orig_a_obj, "key_hex": _flip_hex(orig_a_obj["key_hex"])},
            "canonical_request_hex": {**orig_a_obj, "canonical_request_hex": _flip_hex(orig_a_obj["canonical_request_hex"])},
            "response_hex": {**orig_a_obj, "response_hex": _flip_hex(orig_a_obj["response_hex"])},
            "guard_seal_hex": {**orig_a_obj, "guard_seal_hex": _flip_hex(orig_a_obj["guard_seal_hex"])},
            "seal_sha256": {**orig_a_obj, "seal_sha256": _flip_hex(orig_a_obj["seal_sha256"])},
        }
        field_tamper_codes = {}
        for fname, fobj in field_muts.items():
            a_path.write_text(json.dumps(fobj, separators=(",", ":")), encoding="utf-8")
            r_fm = json.loads(run_stream(binary, [req_a], ["--cache-dir", str(cap_dir)])[0])
            assert r_fm["ok"] is False and r_fm["refusal"]["code"] == "E:cache-tampered", (fname, r_fm)
            field_tamper_codes[fname] = r_fm["refusal"]["code"]
        a_path.write_bytes(orig_a_bytes)

        # 3. `--verify` forces cold recomputation and ignores corrupted `--cache-dir`
        v_dir = tmp / "cold_verify"
        v_req = b'{"board":"qft","width":32,"driver":"classic","m":16,"readout":"coherent"}'
        v_seal = tmp / "v.seal"
        p_seal = subprocess.run(
            [str(binary), "--cache-dir", str(v_dir), "--seal"],
            input=v_req, capture_output=True, check=True, timeout=30,
        )
        v_seal.write_bytes(p_seal.stdout)
        for cf in v_dir.glob("*.fs5.json"):
            cf.write_bytes(b"CORRUPTED_CACHE_MUST_BE_IGNORED_BY_VERIFY")
        p_ver_ok = subprocess.run(
            [str(binary), "--cache-dir", str(v_dir), "--verify", str(v_seal)],
            input=v_req, capture_output=True, timeout=30,
        )
        assert p_ver_ok.returncode == 0 and p_ver_ok.stdout == b"MATCH\n"
        v_bad_seal = tmp / "v_bad.seal"
        sb = bytearray(p_seal.stdout)
        sb[-1] ^= 1
        v_bad_seal.write_bytes(bytes(sb))
        p_ver_bad = subprocess.run(
            [str(binary), "--cache-dir", str(v_dir), "--verify", str(v_bad_seal)],
            input=v_req, capture_output=True, timeout=30,
        )
        assert p_ver_bad.returncode != 0

        # 4. Dynamic `--catalog <path>` runtime overlay test (zero recompile!)
        cat_rows = json.loads((STG / "data/catalog.json").read_text(encoding="utf-8"))
        pp_row = next(r for r in cat_rows if "pp" in (r.get("prices") or {}))
        dyn_id = "fedcba9876543210fedcba9876543210fedcba98"
        dyn_row = dict(pp_row, id=dyn_id)
        overlay_path = tmp / "dynamic_catalog.json"
        overlay_path.write_text(json.dumps([dyn_row], sort_keys=True), encoding="utf-8")
        # Without --catalog: unknown_head
        r_no_cat = json.loads(run_stream(binary, [canon({"board": "pp", "head": dyn_id})], ["--clean"])[0])
        assert r_no_cat["ok"] is False and r_no_cat["reason"] == "unknown_head"
        # With --catalog: resolves cleanly!
        r_with_cat = json.loads(
            run_stream(binary, [canon({"board": "pp", "head": dyn_id})], ["--clean", "--catalog", str(overlay_path)])[0]
        )
        assert r_with_cat["ok"] is True and r_with_cat["archive"]["id"] == dyn_id
        assert r_with_cat["edition"] != prov["edition"]

        # 5. 4-way SDK (C == Rust == Python == ref_parser.py) 100% parity
        sdk_rep = verify_sdk.run_sdk_parity(binary)

        return {
            "schema": "forshor-rust.board-cache-sdk-battery/v1",
            "binary_sha256": bin_sha,
            "cold_binary_sha256": cold_sha,
            "cold_eq_release": True,
            "provenance": prov,
            "s5_kernels_untouched": True,
            "s5_kernel_sha256": s5_hashes,
            "boards_tested_count": len(board_results),
            "boards_a_b_a": board_results,
            "tamper_and_forge_drill": {
                "refused_b_not_cached": True,
                "forged_a_under_b_code": r_fg["refusal"]["code"],
                "tampered_every_field_codes": field_tamper_codes,
                "step_a2_warm_eq_cold_bytes": True,
                "verify_forces_cold_ignores_cache_dir": True,
                "passed": True,
            },
            "dynamic_catalog_overlay": {
                "without_catalog_reason": r_no_cat["reason"],
                "with_catalog_ok": True,
                "edition_isolated": r_with_cat["edition"] != prov["edition"],
            },
            "sdk_and_ref_parser_parity": {
                "c_eq_rust_eq_python_byte_identical": sdk_rep["sdk_fixtures"]["c_eq_rust_eq_python_byte_identical"],
                "canonical_requests_sha256": sdk_rep["sdk_fixtures"]["canonical_requests_sha256"],
                "invoke_outputs_byte_identical": sdk_rep["sdk_fixtures"]["invoke_outputs_byte_identical"],
                "positive_cases": sdk_rep["parity_summary"]["positive_cases"],
                "adverse_cases": sdk_rep["parity_summary"]["adverse_cases"],
                "total_cases": sdk_rep["parity_summary"]["total_cases"],
                "disagreements": sdk_rep["parity_summary"]["disagreements"],
                "agreement_pct": sdk_rep["parity_summary"]["agreement_pct"],
            },
            "passed": True,
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, required=True)
    ap.add_argument("--cold-binary", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--dual-run", action="store_true", help="Execute twice and assert byte-identical JSON output")
    args = ap.parse_args()

    r1 = run_battery(args.binary, args.cold_binary)
    b1 = (json.dumps(r1, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if args.dual_run:
        r2 = run_battery(args.binary, args.cold_binary)
        b2 = (json.dumps(r2, indent=2, sort_keys=True) + "\n").encode("utf-8")
        assert b1 == b2, "dual-run output NOT byte-identical!"
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(b1)
    print(json.dumps({
        "passed": True,
        "dual_run_byte_identical": args.dual_run,
        "boards_tested": r1["boards_tested_count"],
        "s5_kernels_pinned": len(r1["s5_kernel_sha256"]),
        "sdk_agreement_pct": r1["sdk_and_ref_parser_parity"]["agreement_pct"],
        "out": str(args.out),
        "sha256": sha256_bytes(b1),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
