# `forshor-provider-phase-ext`

Standalone Layer-2 quantum subroutine provider implementing `forshor_components::QuantumSubroutineProvider` against the published ForShor-Rust provider API contract.

## Identity
- **Provider Key:** `ext_phase_arith`
- **Provider ID:** `forshor/provider-phase-ext@1.0.0`
- **Implementation Revision:** `ext_factored_v1`
- **Supported Kinds:** `SubroutineKind::QftPhaseBlock` and `SubroutineKind::ControlledModMulStep` (both `Forward` / `Adjoint` and `Uncontrolled` / `CoherentControl`).

## Decomposition Strategy
- **Exact Dyadic Folding (Pure Integer, Zero Floats):** Every single-qubit phase gate reduces `num / 2^d` to lowest terms in `[0, 1)` strictly AFTER any halving or quartering (no premature mod-$2^d$ reduction; preserves `9/4` and arbitrary dyadic denominators up to $2^{62}$). Reduced denominators $\le 8$ fold directly to exact Clifford+T (`T`, `S`, `S+T`, `Z`, `Z+T`, `Sdg`, `Tdg`).
- **`QftPhaseBlock`:** Uncontrolled phases emit folded Clifford+T or `PhaseDyadic`. Coherently controlled phases use the reversed-order parity decomposition `CX(c,t), P(-theta/2, t), CX(c,t), P(+theta/2, t), P(+theta/2, c)` with exact $+1$ global phase.
- **`ControlledModMulStep`:** Computes the exact signed bilinear phase-product unitary on `target_wires` ($x$) and `work_wires` ($z$) in MSB-to-LSB order:
  - **Coherent Control with Ancilla (`!ancilla_wires.is_empty()`):** Ancilla-factored compute-phase-uncompute ladder on `anc = ancilla_wires[0]`, computing `Ccx(c, x_i, anc)` once per active $x_i$, applying controlled-phase parity blocks across active $z_j$, and uncomputing `Ccx(c, x_i, anc)` cleanly to $|0\rangle$ ($\le 2 n_x$ Toffolis, `ancilla_used <= 1`).
  - **Coherent Control without Ancilla:** Ancilla-free 3-qubit parity decomposition using 2 `Ccx` per active $(i, j)$ pair plus exact half/quarter-angle phases (`ancilla_used = 0`).
  - **Uncontrolled:** Exact 2-qubit reversed-order parity decomposition per active $(i, j)$ pair (`ancilla_used = 0`, `toffoli_count = 0`).

## Hygiene & Safety
- `#![forbid(unsafe_code)]`, zero floating-point types (`f32`/`f64`), zero external dependencies beyond `forshor-components`.
- Panic-trap support via `--features trap-forbidden-paths` (`trap_unselected_provider` and `ExtPhaseArithProvider::disabled_trap()`).
