# ForShor-Rust

**Formally Verified Zero-Lean Rust/Verus Backend for [ForShor.ai](https://forshor.ai)**  
Repository: [`https://github.com/zapatacomputing/ForShor-Rust`](https://github.com/zapatacomputing/ForShor-Rust)  
License: `Apache-2.0` · Version: `1.1.0`

`ForShor-Rust` verifies and prices submissions for the three [ForShor.ai](https://forshor.ai) quantum circuit challenges: order finding in $(\mathbb{Z}/N\mathbb{Z})^\times$, PhaseProduct, and PhaseTripleProduct. The binary runs with zero Lean runtime dependencies. All workspace crates enforce `#![forbid(unsafe_code)]`.

---

## Retained Boards (`15` Total)

### The 3 ForShor.ai Challenges
1. **`full`** — Full Shor Order-Finding with PhaseProduct (`4`-$\delta$ exact `DeltaSpec`, coherent & semiclassical readouts, catalytic B2/CMA/kicks, HRS `7×3` cuts, `(56, 72]` `DIRECT` synthesis, `pp_class_bundle_v1` / `mixed_rounding_b1` / `per_turn_exact_angle`, `mlowgate/v1`, `quotient*`/`splitStep*`, `hwp`/`load_free_leaf_p`, `adaptiveB3`, Verus-checked `forshor.circuit_ir/v1` emission).
2. **`pp`** — PhaseProduct Circuit (`forshor_product`, STO & KMY tables `k ≤ 64`, exact & scanned widths, additive PP modmul score, `ToomCookFastCheck` witnessed integer matrix-inverse C2 `goodPointsByInv`, `CircuitIr` emission).
3. **`ptp`** — PhaseTripleProduct Circuit (`3k-2` trees, forests, mixed `grow`+`shave`, AF node opts, unequal/controlled PTP, scratch negation, ordered two-control `CircuitIr` emission).

### 12 Modular Composition & Standalone Sub-Boards
`compose`, `comp_plan`, `substitute`, `capabilities`, `capabilities_v2`, `qft`, `iqft`, `comparator`, `reference`, `refine`, `word`, `cache_stats`.

---

## Pricing Model

Every `(Q, T)` the binary prints is the count of one circuit:

- **Leaves.** A PhaseProduct leaf's T and its qubits come from the same leaf circuit (`tariffs::leaf_need`): the digital product leaf holds its `wx+wz` product register, row and carries; the `signed_product` shell holds `min(wx+3wz, wz+3wx)+1`; the PhaseTripleProduct leaf holds `p1 = x·y` while `p2 = p1·z` is formed.
- **Adders.** Every addition (Toom bands, sliced adds, the template's own adds) is one adder circuit, chosen per request with `"adder"`: `"cuccaro"` (default; `2e−3` Toffoli, `1` ancilla) or `"gidney"` (`e−1` ANDs, `e−1` ancillas held during the add).
- **Peaks.** A node holds its growth bits while its own largest single operation and its children run one at a time; a leaf holds what its circuit holds.
- **Oracle.** [`oracle/`](oracle/README.md) builds each priced component as an explicit gate list, checks its function, counts it by execution and asserts the binary's price equals that count (CI: `.github/workflows/oracle.yml`).

## Verification Boundary

`ForShor-Rust` separates formal proofs from runtime pricing across four explicit tiers.

### Tier 1 — Verus Layer-1 Kernels (`16` Crates)
- Verus proves `16` Layer-1 Rust kernel crates with `--no-cheating`.
- The proof suite passes `637` verification checks with `0` errors.
- The proof-mutation suite kills `185/185` injected mutants (`100.0%`), including mutants of the v1.1.0 adder and leaf circuits.
- All workspace crates enforce `#![forbid(unsafe_code)]`.
- Layer-0 ingress and admissibility paths use integer and rational arithmetic only.

### Tier 2 — Charon and Aeneas Lean 4 Extraction (`13` Kernels)
- Charon and Aeneas extract `13` of the `16` Layer-1 kernels from this repository's public source into Lean `v4.36.0`; Lean checks every extracted module and its bridge theorems with `0` `sorry` placeholders and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `12` of them are byte-pinned: [`provenance/PROVENANCE.json`](provenance/PROVENANCE.json) records the SHA-256 of the shipped source each was proved on. `tariffs` gained the v1.1.0 adder and leaf circuits after its extraction; its shipped bytes are verified by Verus and its record keeps the hash of the source its Lean proof covers.
- The Lean sources, the four check modules and their logs are in [`provenance/lean/`](provenance/lean/README.md).

### Tier 3 — Non-Extracted Layer-2 and Layer-3 Rust Code
- Charon and Aeneas do not extract Layer-2 and Layer-3 Rust code to Lean 4.
- Non-extracted crates include `forshor_product` (beyond `fast_check.rs`), `native_synthesis`, `accounting.rs`, and `compose`.
- Runtime submissions emit summary `CircuitIr` records (`forshor.circuit_ir/v1`) carrying the bill's Toffoli-class count, rotations and qubits.
- Qualtran `CompiledCircuitIrBloq` compiles each summary record and compares it with the bill; this checks the record against the bill, not the circuit behind the bill (that is the oracle's job, Pricing Model above).

### Tier 4 — Planned Gate-Level Qualtran Decomposition
- Current Qualtran cross-checks verify summary `CircuitIr` records against emitted bill totals.
- Follow-up work plans fine-grained subroutine and gate-level `CircuitIr` decomposition in Qualtran.
- That follow-up work removes trust in Layer-2 and Layer-3 bill counters.

---

## Workspace & Formal Verification Footprint

| Metric | Verified Result |
|---|---:|
| Workspace crates (acyclic DAG) | **`69`** (`59` product/kernel/legacy + `10` build-graph fixtures) |
| Internal workspace edges | **`183`** (`0` cycles, `0` sibling-provider edges, `0` violations) |
| Verus `--no-cheating` crates | **`18/18`** (`750` verified checks, `0` errors) |
| Verus proof-mutation suite | **`185/185` killed (`100.0%`, `0` survivors)** |
| Charon→Aeneas→Lean `v4.36.0` kernels | **`13`** extracted and proved, **`12`** byte-pinned to the shipped source (`[propext, Classical.choice, Quot.sound]` only, `0` `sorry`) |
| Circuit oracle (`oracle/`) | **`750`** checks pass (`1` skipped) |
| Compiler warnings | **`0`** (`release == cold` bit-for-bit identical binary) |
| Dual-run DAG cache & Darwin zero-Lean sandbox | **`15/15`** boards byte-identical (`7/7` active sandbox denials) |
| 4-way SDK parity (`C == Rust == Python == ref_parser.py`) | **`100.0%`** (`79/79` cases, `0` disagreements) |
| Qualtran `CompiledCircuitIrBloq` record cross-check (`pp`, `ptp`, `full`, `compose`) | **``4/4` boards: `ΔQ = ΔToffoli+And = ΔRot = ΔT = 0` (record against bill)`** |
| Live `forshor-site` v2/v2.1 Zod & JSON-Schema (`Ajv2020`) suite | **`56/56`** publish requests (`218` panels, `6/6` schemas, `8/8` negative controls) |

### Sealed S5 Aeneas → Lean `v4.36.0` Kernels
The six S5 kernels below are byte-pinned in [`provenance/PROVENANCE.json`](provenance/PROVENANCE.json) (the seven Layer-1 kernels of Waves A/B are listed there too):
- `order_finding_s5` (`5f0cb4fb...`) — `OrderFindingS5.lean` + `OrderFindingS5Bridge.lean` (`49` Lean theorems)
- `gadget_dag_core` (`d7f4816a...`) — `GadgetDagCore.lean` + `GadgetDagS5Bridge.lean`; the binary calls its `dag_op_context_admissible`
- `f2_phase_verus` (`97f6dd1e...`) — `F2PhaseVerusBridge.lean` + `F2PhaseComposition.lean` (the trace provider's admissibility, dimension and work-budget guards)
- `rns_arith_s5_core` (`c6c05c08...`) — `RnsArithS5V2Core.lean` + `RnsArithS5V2Bridge.lean` (`93` Lean theorems; generic coercion & unified S0–S5 assurance ceiling firewall)
- `forshor-kernel-op-ir` (`c5bd56cb...`) — `OpIrCore.lean` + `OpIrSemanticsBridge.lean` (`40` Lean theorems; all `11/11` `pub fn`s invoked live by `forshor-cost::circuit_ir`)
- `forshor-kernel-toomcook-fast` (`dfb0fdf7...`) — `ToomCookFastCore.lean` + `ToomCookFastBridge.lean` (`29` Lean theorems; witnessed `goodPointsByInv` + flat C3/C4 + $O(1)$ peak width)

---

## CLI Usage

```bash
# Deterministic version & provenance metadata
forshor --version
forshor --provenance

# Cold strict JSONL evaluation (zero cache, canonical Envelope v2)
echo '{"board":"capabilities_v2"}' | forshor --clean --envelope-v2

# Direct Circuit Builder submission evaluation (`"schema": "forshor-rust.submission/v1"`)
forshor --clean < Submission/policy.json

# Dynamic runtime phaseProductEntry catalog overlay (zero recompilation)
echo '{"board":"pp","head":"<40-hex-id>"}' | forshor --clean --catalog /path/to/catalog_overlay.json

# Persistent atomic FS5 DAG cache + cold seal/verify
echo '{"board":"qft","width":32,"driver":"classic","m":16,"readout":"coherent"}' | forshor --cache-dir ./cache
echo '{"board":"qft","width":32,"driver":"classic","m":16,"readout":"coherent"}' | forshor --seal > receipt.fs5
echo '{"board":"qft","width":32,"driver":"classic","m":16,"readout":"coherent"}' | forshor --verify receipt.fs5
```

---

## Reproducible Build & Verification

Configure toolchain paths if using non-default locations (`FORSHOR_VERUS_DIR`, `FORSHOR_RUSTUP_HOME`, `FORSHOR_CARGO_HOME`):

```bash
# 1. Verified offline build (16/16 Verus --no-cheating + 158/158 mutant kills)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/build_verified.py --adverse ./out_build

# 2. Dual-run DAG cache & S5 kernel pin battery (15/15 boards)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/verify_boards.py --binary ./out_build/forshor --out ./out_build/boards_report.json --dual-run

# 3. Darwin sandbox-exec zero-Lean runtime isolation probe (15/15 boards)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/verify_sandbox_zero_lean.py --binary ./out_build/forshor

# 4. 4-way C == Rust == Python == ref_parser.py SDK parity (79/79 cases)
PYTHONDONTWRITEBYTECODE=1 python3 -B sdk/verify_sdk.py --binary ./out_build/forshor

# 5. Qualtran CompiledCircuitIrBloq record cross-check (pp, ptp, full, compose)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/qualtran_fit/test_submit_pipeline.py --binary ./out_build/forshor

# 6. Circuit oracle: every priced component against its own gate-level circuit
FORSHOR_BIN=./out_build/forshor python3 -m pytest oracle/tests -q

# 7. Live forshor-site v2/v2.1 contract & Zod validation (56/56 publish requests, 218 panels)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/test_export_site_v2.py --binary ./out_build/forshor --site-repo /path/to/forshor-site
```

---

## Legacy Epoch Provenance

Historical ForShor.ai submissions prior to `ForShor-Rust` remain immutably archived under frozen Lean 4 epoch **`ab1f8887b1b50e56`** ([`VerifiedQC/ForShor`](https://github.com/VerifiedQC/ForShor), `forshor-submissions` `submission-results` branch). `ForShor-Rust` keeps their archived scores and replaces the Lean/Mathlib runtime and combinatorial `Policy.lean` routing.
