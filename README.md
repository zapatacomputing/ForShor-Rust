# ForShor-Rust

**Formally Verified Zero-Lean Rust/Verus Backend for [ForShor.ai](https://forshor.ai)**  
Repository: [`https://github.com/zapatacomputing/ForShor-Rust`](https://github.com/zapatacomputing/ForShor-Rust)  
License: `Apache-2.0` · Version: `1.0.0`

`ForShor-Rust` verifies and prices submissions for the three [ForShor.ai](https://forshor.ai) quantum circuit challenges: order finding in $(\mathbb{Z}/N\mathbb{Z})^\times$, PhaseProduct, and PhaseTripleProduct. The binary runs with zero Lean runtime dependencies. All workspace crates enforce `#![forbid(unsafe_code)]`.

---

## Retained Boards (`15` Total)

### The 3 ForShor.ai Challenges
1. **`full`** — Full Shor Order-Finding with PhaseProduct (`4`-$\delta$ exact `DeltaSpec`, coherent & semiclassical readouts, catalytic B2/CMA/kicks, HRS `7×3` cuts, `(56, 72]` `DIRECT` synthesis, `pp_class_bundle_v1` / `mixed_rounding_b1` / `per_turn_exact_angle`, `mlowgate/v1`, `quotient*`/`splitStep*`, `hwp`/`load_free_leaf_p`, `adaptiveB3`, Verus-checked `forshor.circuit_ir/v1` emission).
2. **`pp`** — PhaseProduct Circuit (`forshor_product`, STO & KMY tables `k ≤ 64`, exact & scanned widths, additive PP modmul score, `ToomCookFastCheck` witnessed integer matrix-inverse C2 `goodPointsByInv`, `CircuitIr` emission).
3. **`ptp`** — PhaseTripleProduct Circuit (`3k-2` trees, forests, mixed `grow`+`shave`, AF node opts, unequal/controlled PTP, scratch negation, symmetric PTP squarer `A²Z`, ordered two-control `CircuitIr` emission).

### 12 Modular Composition & Standalone Sub-Boards
`compose`, `comp_plan`, `substitute`, `capabilities`, `capabilities_v2`, `qft`, `iqft`, `comparator`, `reference`, `refine`, `word`, `cache_stats`.

---

## Verification Boundary

`ForShor-Rust` separates formal proofs from runtime pricing across four explicit tiers.

### Tier 1 — Verus Layer-1 Kernels (`16` Crates)
- Verus proves `16` Layer-1 Rust kernel crates with `--no-cheating`.
- The proof suite passes `634` verification checks with `0` errors.
- The proof-mutation suite kills `147/147` injected mutants (`100.0%`).
- All workspace crates enforce `#![forbid(unsafe_code)]`.
- Layer-0 ingress and admissibility paths use integer and rational arithmetic only.

### Tier 2 — Charon and Aeneas Lean 4 Extraction (`6` Kernels)
- Charon and Aeneas extract `6` of the `16` Layer-1 kernels into Lean `v4.36.0`.
- Lean checks those `6` extracted modules with `0` `sorry` placeholders.
- Every Lean proof uses standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- [`provenance/PROVENANCE.json`](provenance/PROVENANCE.json) pins the SHA-256 hash of all `6` kernel source files.

### Tier 3 — Non-Extracted Layer-2 and Layer-3 Rust Code
- Charon and Aeneas do not extract Layer-2 and Layer-3 Rust code to Lean 4.
- Non-extracted crates include `forshor_product` (beyond `fast_check.rs`), `native_synthesis`, `accounting.rs`, and `compose`.
- Runtime submissions emit summary `CircuitIr` records (`forshor.circuit_ir/v1`).
- Qualtran `CompiledCircuitIrBloq` checks each summary `CircuitIr` record with `ΔQ = ΔToffoli+And = ΔRot = ΔT = 0`.
- Archive replay validates `207/207` archived legacy submissions across `935/935` four-$\delta$ panels with `0` rank swaps.

### Tier 4 — Planned Gate-Level Qualtran Decomposition
- Current Qualtran cross-checks verify summary `CircuitIr` records against emitted bill totals.
- Follow-up work plans fine-grained subroutine and gate-level `CircuitIr` decomposition in Qualtran.
- That follow-up work removes trust in Layer-2 and Layer-3 bill counters.

---

## Workspace & Formal Verification Footprint

| Metric | Verified Result |
|---|---:|
| Workspace crates (acyclic DAG) | **`65`** (`55` product/kernel/legacy + `10` build-graph fixtures) |
| Internal workspace edges | **`175`** (`0` cycles, `0` sibling-provider edges, `0` violations) |
| Verus `--no-cheating` crates | **`16/16`** (`634` verified checks, `0` errors) |
| Verus proof-mutation suite | **`147/147` killed (`100.0%`, `0` survivors)** |
| S5 Charon→Aeneas→Lean `v4.36.0` kernels | **`6/6`** byte-pinned (`[propext, Classical.choice, Quot.sound]` only, `0` `sorry`) |
| Compiler warnings | **`0`** (`release == cold` bit-for-bit identical binary) |
| Dual-run DAG cache & Darwin zero-Lean sandbox | **`15/15`** boards byte-identical (`7/7` active sandbox denials) |
| 4-way SDK parity (`C == Rust == Python == ref_parser.py`) | **`100.0%`** (`79/79` cases, `0` disagreements) |
| Historical archive parity (`origin/submission-results`, 4-$\delta$) | **`207/207`** accepted, **`935/935`** panels (`ΔQ = 0`, `|ΔT|/T ≤ 3.57e-16`, `0` rank swaps) |
| Qualtran `CompiledCircuitIrBloq` cross-check (`pp`, `ptp`, `full`, `compose`) | **`ΔQ = ΔToffoli+And = ΔRot = ΔT = 0`** (+ ordered two-control swap sensitivity) |
| Live `forshor-site` v2/v2.1 Zod & JSON-Schema (`Ajv2020`) suite | **`56/56`** publish requests (`218` panels, `6/6` schemas, `8/8` negative controls) |

### Sealed S5 Aeneas → Lean `v4.36.0` Kernels (`6/6`)
[`provenance/PROVENANCE.json`](provenance/PROVENANCE.json) pins the SHA-256 hash of all six S5 kernel source files:
- `order_finding_s5` (`5f0cb4fb...`) — `OrderFindingS5.lean` + `OrderFindingS5Bridge.lean` (`49` Lean theorems)
- `gadget_dag_core` (`d7f4816a...`) — `GadgetDagCore.lean` + `GadgetDagBridge.lean`
- `f2_phase_verus` (`97f6dd1e...`) — `F2PhaseVerusBridge.lean` + `F2PhaseComposition.lean` (symbolic all-$2^M$ $\mathbb{F}_2$ phase cancellation)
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
# 1. Verified offline build (16/16 Verus --no-cheating + 147/147 mutant kills)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/build_verified.py --adverse ./out_build

# 2. Dual-run DAG cache & 6/6 S5 kernel pin battery (15/15 boards)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/verify_boards.py --binary ./out_build/forshor --out ./out_build/boards_report.json --dual-run

# 3. Darwin sandbox-exec zero-Lean runtime isolation probe (15/15 boards)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/verify_sandbox_zero_lean.py --binary ./out_build/forshor

# 4. 4-way C == Rust == Python == ref_parser.py SDK parity (79/79 cases)
PYTHONDONTWRITEBYTECODE=1 python3 -B sdk/verify_sdk.py --binary ./out_build/forshor

# 5. Independent Qualtran CompiledCircuitIrBloq verification (pp, ptp, full, compose: Δ = 0)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/qualtran_fit/test_submit_pipeline.py --binary ./out_build/forshor

# 6. Live forshor-site v2/v2.1 contract & Zod validation (56/56 publish requests, 218 panels)
PYTHONDONTWRITEBYTECODE=1 python3 -B tools/test_export_site_v2.py --binary ./out_build/forshor --site-repo /path/to/forshor-site
```

---

## Legacy Epoch Provenance

Historical ForShor.ai submissions prior to `ForShor-Rust` remain immutably archived under frozen Lean 4 epoch **`ab1f8887b1b50e56`** ([`VerifiedQC/ForShor`](https://github.com/VerifiedQC/ForShor), `forshor-submissions` `submission-results` branch). `ForShor-Rust` preserves 100% score parity with archived policies while eliminating Lean/Mathlib runtime overhead and combinatorial `Policy.lean` routing.
