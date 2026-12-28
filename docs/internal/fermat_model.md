# Fermat-ring (NTT) band: cost model and decision

Status: internal. Not shipped; do not add `docs/internal/` to any pack or export.

## Question

Could a band step that multiplies two n-bit registers through a length-K transform over
`Z/(2^L+1)` (Schonhage-Strassen style, twiddles are powers of two) beat the best Toom-Cook
band for the PhaseProduct multiplication, at n in {128, 2048, 16384}? Decided by measured
circuits, before any provider is built.

## Result

**No, at every n tested, in both Q and T.** The best Fermat band found costs 6.0x / 4.0x / 4.5x the T and
6.1x / 9.5x / 15.9x the qubits of the best Toom design (n = 128 / 2048 / 16384).

The Q ratio comes from the 2K(L+1) transform registers plus the K live 2L-bit products; it does not depend on how the
pointwise multiplier is built, so no cheaper multiplier changes it.

The T argument is the break-even: holding the rest of the band at its measured cost, the pointwise stage would have to
cost at most **0.06x** (n = 2048; 0.03x at 16384) of the measured schoolbook one for Fermat to tie Toom, and still at most
**0.27x** (0.23x at 16384) if the transforms are granted as bare single adders. Measured sensitivity: pricing the pointwise
stage at the shipped binary's *best Toom bill* for a (L+1)-bit product (a self-uncomputing phase product, cheaper than
the register product it stands in for; rows `pointwise_rows` of the fixture) still leaves Fermat at 4.5x / 2.5x / 2.3x the
Toom T with measured transforms, and 2.9x / 1.8x / 1.6x with bare-adder transforms. The "transforms as bare adders,
pointwise schoolbook" row is only a bound on the transforms, not on a cheaper pointwise multiplier.

Toom: ForShor-Rust/v1.1.0@2ed81b01:183ae1ce:1e-2 (binary sha256 f9135fb05fb8fdcf...)
T = 4 * (Toffoli + AND), exact; rotations counted separately.

| n | design | Q | T | rotations | note |
|---|---|---:|---:|---:|---|
| 128 | Toom recursive_min_T | 444 | 169656 | 518 | 7 leaves |
| 128 | Toom recursive_min_Q | 318 | 260232 | 3402 | 243 leaves |
| 128 | Toom recursive_min_QxT | 354 | 178152 | 1026 | 27 leaves |
| 128 | Toom one_band_min_T | 444 | 169656 | 518 | 7 leaves |
| 128 | Fermat min T | 2712 | 1010936 | 511 | K=16 L=40 gidney |
| 128 | Fermat min Q | 2234 | 2081128 | 385 | K=4 L=130 cuccaro |
| 128 | Fermat min QxT | 2352 | 1034264 | 456 | K=8 L=68 gidney |
| 128 | Fermat, transforms as bare adders, pointwise schoolbook | - | 497024 | - | K=16 L=40 gidney |
| 128 | Fermat, pointwise priced at binary best Toom bill for a 41-bit product (6766 each), transforms measured | - | 770680 | - | 4.54x Toom |
| 128 | same, transforms as bare adders | - | 484224 | - | 2.85x Toom |
| 128 | min T interior to the sweep (L cap 1100) | - | neighbours K/2, 2K: [1034264, 1608248] | - | yes |
| 128 | **ratio Fermat min T / Toom min T** | 6.11x | 5.96x | | bare-adder transforms + schoolbook pointwise / Toom 2.93x |
| 128 | pointwise stage must cost at most this fraction of the measured schoolbook one for Fermat (same K, adder) to tie Toom min T | | | | -0.25 (the rest of the band alone is 1.99 of Toom) |
| 128 | same, with every ring add granted as one bare adder and conversions free | | | | 0.18 |
| 128 | rotation cost at which Fermat min T ties Toom min T | | | | 120183 T per rotation |
| 2048 | Toom recursive_min_T | 4374 | 9607592 | 26754 | 343 leaves |
| 2048 | Toom recursive_min_Q | 4182 | 21349512 | 275562 | 19683 leaves |
| 2048 | Toom recursive_min_QxT | 4374 | 9607592 | 26754 | 343 leaves |
| 2048 | Toom one_band_min_T | 5440 | 18303952 | 8160 | 15 leaves |
| 2048 | Fermat min T | 41544 | 38290232 | 8317 | K=64 L=160 gidney |
| 2048 | Fermat min Q | 33872 | 115307512 | 7711 | K=16 L=520 cuccaro |
| 2048 | Fermat min QxT | 41544 | 38290232 | 8317 | K=64 L=160 gidney |
| 2048 | Fermat, transforms as bare adders, pointwise schoolbook | - | 28100096 | - | K=64 L=160 gidney |
| 2048 | Fermat, pointwise priced at binary best Toom bill for a 161-bit product (61466 each), transforms measured | - | 23561528 | - | 2.45x Toom |
| 2048 | same, transforms as bare adders | - | 17046016 | - | 1.77x Toom |
| 2048 | min T interior to the sweep (L cap 1100) | - | neighbours K/2, 2K: [47114168, 54700088] | - | yes |
| 2048 | **ratio Fermat min T / Toom min T** | 9.50x | 3.99x | | bare-adder transforms + schoolbook pointwise / Toom 2.92x |
| 2048 | pointwise stage must cost at most this fraction of the measured schoolbook one for Fermat (same K, adder) to tie Toom min T | | | | 0.06 (the rest of the band alone is 0.81 of Toom) |
| 2048 | same, with every ring add granted as one bare adder and conversions free | | | | 0.27 |
| 2048 | rotation cost at which Fermat min T ties Toom min T | | | | 1556 T per rotation |
| 16384 | Toom recursive_min_T | 33232 | 164282304 | 472392 | 6561 leaves |
| 16384 | Toom recursive_min_Q | 32872 | 577683464 | 7440174 | 531441 leaves |
| 16384 | Toom recursive_min_QxT | 33232 | 164282304 | 472392 | 6561 leaves |
| 16384 | Toom one_band_min_T | 34376 | 281983200 | 123300 | 225 leaves |
| 16384 | Fermat min T | 526856 | 737278008 | 68986 | K=512 L=256 gidney |
| 16384 | Fermat min Q | 271656 | 1838723896 | 64765 | K=64 L=1056 cuccaro |
| 16384 | Fermat min QxT | 296584 | 775360056 | 65660 | K=128 L=576 gidney |
| 16384 | Fermat, transforms as bare adders, pointwise schoolbook | - | 570437632 | - | K=512 L=256 gidney |
| 16384 | Fermat, pointwise priced at binary best Toom bill for a 257-bit product (116328 each), transforms measured | - | 384202808 | - | 2.34x Toom |
| 16384 | same, transforms as bare adders | - | 264454144 | - | 1.61x Toom |
| 16384 | min T interior to the sweep (L cap 1100) | - | neighbours K/2, 2K: [742908984, 5150535736] | - | yes |
| 16384 | **ratio Fermat min T / Toom min T** | 15.85x | 4.49x | | bare-adder transforms + schoolbook pointwise / Toom 3.47x |
| 16384 | pointwise stage must cost at most this fraction of the measured schoolbook one for Fermat (same K, adder) to tie Toom min T | | | | 0.03 (the rest of the band alone is 0.89 of Toom) |
| 16384 | same, with every ring add granted as one bare adder and conversions free | | | | 0.23 |
| 16384 | rotation cost at which Fermat min T ties Toom min T | | | | 1420 T per rotation |

How to read it.

* `T = 4 * (Toffoli + AND)`, exact integers (the repository's convention; AND-dagger is 0 T;
  see `oracle/sim/rsim.py` and `oracle/CIRCUITS.md`). Rotations are counted separately, never
  priced at a placeholder. `Q = 2n operands + ancilla peak`, the binary's `live_circuit_peak`
  convention (n = 2048 Toom: 4096 + 278).
* **Toom rows** are bills from the shipped v1.1.0 binary (`--clean`, pp board, `widths = [n, n]`,
  one table per request, threshold swept, both adders). 96 distinct valid tables from
  `data/catalog.json` and the starter templates (k = 2..8) were tried; "min T / min Q / min QxT" are
  the best found, not proven optimal. `one_band_min_T` is one band step with phase-leaf children,
  the like-for-like shape of a single Fermat band. Frozen with their requests in
  `oracle/fixtures/fermat_toom_reference.json`; `test_toom_reference_reprices_on_the_binary`
  re-prices every row (skipped without `FORSHOR_BIN`).
* **Fermat rows** are `oracle/sim/fermat.py`: the whole band is built as one circuit, run on every
  input pair at n <= 4 (K = 2, 4, 8) and on random pairs at larger sizes, and counted by execution.
  Large-n rows are the same units (modular add, embedding, conversion, pointwise product) measured
  once and scheduled; `test_band_cost_composition_equals_the_built_circuit` shows the schedule equals
  the full built circuit's count, ancilla peak and rotations on 20 (n, K, adder) cases.
  K runs over powers of two with `L` the smallest multiple of K/2 holding `2b + ceil(log2 l)` bits
  (`K | 2L` is what gives a K-th root of unity `2^(2L/K)` with `w^(K/2) = -1`).
* "Transforms as bare adders, pointwise schoolbook": each ring add is one bare (L+1)-bit adder, no reduction, no
  flag uncompute, no embedding or conversion, and the K pointwise products are the binary's schoolbook PhaseProduct
  *phase* leaf (no product register, no reduction, no uncompute doubling). The pointwise part is ~95% of it at
  n = 2048, so it bounds the transforms only, not a cheaper multiplier. The "best Toom bill" rows replace the schoolbook
  leaf by the binary's best bill for an (L+1)-bit PhaseProduct (v1.1.0, same scan as the Toom rows, frozen in the fixture).
* `min T interior` row: K/2 and 2K both cost more at every n, including 16384 (K = 512; K = 1024, 2048 are inside the
  L cap of 1100 and are worse).
* Break-even rotation cost: Fermat has fewer rotations (8,317 vs 26,754 at n = 2048). The binary's own
  fit (`bill.T` = `T_fit` 11,469,411.39 in the 2048 min-T Toom row, minus `base_T` 9,607,592, over 26,754 rotations)
  prices a Toom rotation at about 70 T. Fermat would tie only at
  ~1,556 T per rotation.

## Why the band is a register computation

A Toom band is linear over the integers, so interpolation is a classical rescaling of child
rotation angles: no interpolation circuit exists, and the children are phase products. The Fermat
transform is only linear modulo `2^L + 1`. The pointwise products `X_j * Z_j` must be reduced
mod `2^L + 1` as *numbers*, the inverse transform must run on registers, and only then can the phase
`sum_m B^m C_m` be applied (one rotation per coefficient bit). Everything is then undone:
`compute ; phases ; inverse(compute)`. So the pointwise stage is an arithmetic multiplication with a
product register, not a PhaseProduct leaf, and it runs twice.

## The brief's hypotheses, measured

* **Twiddle T is zero.** True in diminished-1 form (residue `v` stored as `Y = v - 1`, one extra
  wire `z` marks `v = 0`): negation is `d_i ^= not z` per bit, doubling is a left rotation of the L data
  bits with the wrapped bit `not (top xor z)`. Every power-of-two twiddle is a relabelling plus X/CNOT:
  0 Toffoli, 0 AND, 0 ancilla (e.g. 74 Clifford gates for `2^37` at L = 160). The inverse scale
  `K^-1 = 2^(2L - log K)` is the same, free. Measured in `test_twiddle_t_is_zero_q_adds_guard_limb`
  and `test_inverse_scale_is_free`.
* **Q adds a guard limb.** Exactly one wire per element (the zero flag); the ring has `2^L + 1` elements so
  L wires cannot hold them. The guard is cheap; the real Q cost is the K transform registers of L+1 wires
  (about 2L per input bit instead of 1), plus the K live 2L-bit products.
* **Canonical form is not free.** Keeping `v` in plain binary instead, negation mod `2^L + 1` is an
  incrementer pair plus NOTs: measured 3,506 AND/Toffoli and 159 ancilla at L = 160
  (`test_canonical_negation_would_cost_an_incrementer_pair`). Diminished-1 form moves that cost to
  the conversions (`ytov`/`vtoy`, 1,753 each at L = 160) used only around the product.
* **The butterfly is the cost.** `(a, b) -> (a + 2^s b, a - 2^s b)` is two modular adds and free
  twiddles. A modular add in this form (a + b + 1 mod 2^L+1, reduce, uncompute the compare flag) is five
  carry-propagate adders: 808 AND at L = 160 (Gidney) against 160 for one bare adder, with 327 clean
  ancilla. Exact on all residue pairs and all twiddles at L <= 4.

## Where the T goes (n = 2048, K = 64, L = 160, Gidney)

Total 9,572,558 AND/Toffoli = 38,290,232 T. Pointwise products and their reduction 79.6%
(59,500 each, 128 times: 64 products, each computed and undone), forward transforms 10.8%, inverse transform
6.5%, conversions 2.3%, embedding 0.8%. Cuccaro adders: 58,386,232 T, Q 41,384.

Qubits: `2K(L+1) - 2n` for the two transforms, `K(2L+2)` for the K live products (the high half stays as garbage
until the whole block is inverted), plus one borrowed bit and the modular-add workspace.

## What would change the answer

The product stage dominates, so only a cheaper pointwise product could. Holding the rest of the band
at its measured cost, the pointwise stage would have to cost at most 0.06x (n = 2048) of the measured
schoolbook one for Fermat to tie Toom; granting the transforms as bare adders it is still 0.27x. That is
a register multiplier roughly 4x cheaper than schoolbook at 161 bits, plus a modular add at one adder, to
reach parity, not to win. Neither exists in the oracle.

## Not modelled

* Sub-quadratic register multipliers for the pointwise stage (the break-even fractions above say how much they must save).
* Non-power-of-two K, sqrt(2) roots, truncated or negacyclic variants, mixed-radix transforms.
* Measurement-based uncompute of the product garbage (only AND-structure is measured away here).
* Operand sign: the binary's PhaseProduct leaf takes two's-complement operands; the Fermat band is built for
  unsigned operands, which slightly favours Fermat.
* Controlled and triple (PhaseTripleProduct) forms.

## Decision

Do not build a Fermat band provider. If the question is reopened, the only lead is a modular-multiply
stage that costs a small fraction of schoolbook; reproduce with `python3 oracle/fermat_table.py`.
