# Lean evidence for the S5 kernels

This folder holds the Lean side of `provenance/PROVENANCE.json`
(`s5_aeneas_lean_kernels`), so every pin there can be checked from this
repository alone.

| Path | What it is |
|---|---|
| `sources/*.lean` | The Aeneas extractions (`*Core.lean`) of the kernels' public Rust source, their bridge theorems (`*Bridge.lean`) and non-vacuity witnesses. |
| `extractions_shipped/*.lean` | Aeneas extractions of the shipped source of kernels proved on earlier bytes, awaiting their bridge re-proof (not on the Lake source path). |
| `sfcheck/SFCheck_*.lean` | The four check modules that import every extraction and bridge and `#print axioms` each public theorem. |
| `sfcheck/SFCheck_*.log` | Their compiler output (`-DwarningAsError=true`): every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. |
| `lean-toolchain`, `lake-manifest.json` | Lean 4 v4.36.0 and the Mathlib revision the modules were checked with. |
| `reports/` | Extraction receipts (Charon/Aeneas versions, LLBC hashes, double-extraction identity) and per-wave reports. Machine-local paths are replaced by placeholders. |
| `PUBLIC_PROVENANCE_PATCH_13.json` | The RFC 6902 patch that re-pointed `PROVENANCE.json` at these checks; it is applied. |

## Re-checking

1. Install the toolchain in `lean-toolchain` and fetch the packages in
   `lake-manifest.json` into a Lake project.
2. Put `sources/` and `sfcheck/` on that project's source path.
3. Compile the non-`SFCheck` modules in dependency order, then each
   `SFCheck_*.lean` with `lean -DwarningAsError=true`, and compare the log's
   SHA-256 with `sfcheck_log_sha256` in `PROVENANCE.json`.
4. For each kernel, compare `sha256sum <source_path>` with its
   `source_sha256`, and `core_lean_sha256` / `bridge_lean_sha256` with the files here.

A kernel whose `status` is `SEALED_BYTE_PINNED` has its extraction proved on
exactly the shipped bytes. A kernel whose `lean_proved_source_sha256` differs
from `source_sha256` was proved on earlier bytes; its shipped bytes are
checked by Verus (`verus_verification`), and its Lean evidence here is the
proof of the earlier source.

`sources/` is the set the listed proofs were checked against, including the
earlier-bytes Cores of kernels proved on earlier bytes. `extractions_shipped/`
(outside the Lake source path) holds Aeneas extractions of the shipped bytes
whose bridges have not been re-proved yet. Line 1 of each is
`-- Extracted from <source_path> with SHA-256 <hex>`; the receipt is
`shipped_reextract` in `reports/EXTRACTION_RECEIPTS.json`, and
`tools/test_provenance_consistency.py` checks both against the shipped
source. Moving such a file into `sources/` is one atomic change together with
its ported bridge, a new `SFCheck_*` module and log, the kernel's
`PROVENANCE.json` entry becoming `SEALED_BYTE_PINNED`, and the removal of the
test's expected failure. The `guard` extraction (`GuardCore.lean`) embeds its
own copy of `tariffs.negation`; it must be re-extracted when the `tariffs`
bridge moves to the shipped bytes.
