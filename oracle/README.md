# oracle — an independent circuit oracle for the ForShor-Rust pricing binary

The release rule for v1.1.0 is that **every (Q, T) the binary prints must be the counts
of one real circuit**.  This directory is the gate that proves it, component by
component, without reusing a line of the binary's own code.

For each priced component the suite

1. **builds** an explicit gate-level circuit (X, CNOT, Toffoli, Gidney AND/AND†,
   single-qubit rotations) from the published construction,
2. **checks its function** on every input at small sizes (or on the state vector, for
   Fourier kernels),
3. **counts it by execution** — Toffoli = AND = 4 T, measured AND† = 0 T, rotations
   separately, peak live qubits measured while walking the op list, and
4. **asserts the binary's price equals that circuit's** (or is ≥ it, where the price is
   an explicitly documented upper bound).

| file | what it is |
|---|---|
| `CIRCUITS.md` | the closed forms, the Pareto-relevant circuits, and the circuit behind each price |
| `sim/rsim.py` | the reversible simulator (gates, ancilla rules, peak by execution) |
| `sim/adders.py` | Gidney 2018 and Cuccaro 2004 adders, sliced and subtract forms |
| `sim/dirty.py` | dirty-ancilla primitives: Barenco MCX, HRS carry/constant-add, Takahashi adder |
| `sim/negation.py` | the two `NegationMethod`s |
| `sim/leaves.py` | PhaseProduct / PhaseTripleProduct leaves: product, signed shell, triple, cphase |
| `sim/fourier.py` | QFT kernels (state-vector), phase gradient, Hamming-weight phasing |
| `sim/hrs.py` | HRS comparator sites and the whole-comparator qubit count |
| `sim/quotient.py` | the quotient-stream round (ForShor `Shor.AF.Quotient`), re-verified |
| `sim/cma.py` | the catalytic multiply-accumulate leaf: NAF rows into a shared phase gradient, on two or three operands |
| `sim/kickform.py` | the ancilla-free tap emission, plain (three rotations a pair) and in AF-B2u kick form; the PhaseTripleProduct's leaf and controlled slices in both forms |
| `sim/binary.py` | the only channel to the binary: one JSON request, one price |
| `tests/` | pytest; `test_circuits_*` need no binary, `test_binary_*` and `test_component_probe` do |

## Running

```sh
python3 -m pip install pytest numpy          # the only dependencies; no network
FORSHOR_BIN=/path/to/out/forshor python3 -m pytest oracle/tests -q
```

Without `FORSHOR_BIN` the binary-facing tests skip with a message and the circuit
checks still run:

```sh
python3 -m pytest oracle/tests -q -m "not component"
```

A full run is a few seconds.

## The component probe board

End-to-end boards cannot reach every component at a small size (the pp board is pinned
to 2048-bit operands, and several leaves are priced only there).  The suite therefore
also drives a `component` board that prices one component in isolation:

```json
{"board":"component","component":"adder","width":16,"shift":4,"sliced":true,
 "adder":"gidney","subtract":false}
{"board":"component","component":"negation","width":64,"method":"scratch"}
{"board":"component","component":"leaf","form":"product","wx":12,"wz":20,
 "controlled":false,"adder":"gidney"}
```

replying

```json
{"ok":true,"component":"adder","toffoli":0,"and":11,"rotations":0,
 "ancilla_peak":11,"circuit":"gidney2018-add"}
```

with `T = 4·(toffoli + and)`.  A missing board or field is reported as a failed check
with a clear message, never as a crash.
