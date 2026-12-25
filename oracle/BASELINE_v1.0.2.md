# Baseline: the oracle suite against ForShor-Rust v1.0.2

Binary: `scratchpad/w3/out_base/forshor` (v1.0.2, edition
`38cd635fed632ee2b06bbac18c4614a8ef08c1d5afa417dfa8ad37f0fe4badb6`).
Command: `FORSHOR_BIN=.../out_base/forshor python3 -m pytest oracle/tests -q`.
Result: **238 passed, 64 failed, 4.8 s.**

* **56 failures** are the `component` probe board, which does not exist in v1.0.2
  (`{"reason":"board"}`).  They are not findings; run
  `pytest oracle/tests -q -m "not component"` to exclude them (195 passed, 51 skipped
  without `FORSHOR_BIN`).
* **8 failures** are real: each is a price that no single circuit produces.  They
  reproduce, from circuits alone, ledger items A2/A3/A4 (= G2/G27–G30) and G5/P7.

---

## 1. HRS comparator: Q does not hold the register its own T price assumes (A2/A4)

`test_whole_comparator_q_covers_one_real_circuit[4,6,8,12]`

| n | registers | binary `Q_live` | floor (registers + `wx+wz` of the worst site) | short by | registers + min-T circuit | short by |
|---|---|---|---|---|---|---|
| 4 | 14 | 16 | 27 | **11** | 41 | 25 |
| 6 | 18 | 20 | 35 | **15** | 53 | 33 |
| 8 | 22 | 24 | 43 | **19** | 65 | 41 |
| 12 | 30 | 32 | 59 | **27** | 89 | 57 |

Worst site at each n is `subtract` = PP(n+3, n+2); the binary charges `phase_extra = 2`
at every site.  The gap grows like `2n`, so at n = 2048 the deciding site (P3 =
PP(2, 2050), one unsplittable leaf) is short by ≈ 2052 qubits.

**Everything else about the comparator passes**: every PhaseProduct site's `base_T` and
`rotations` equal the built circuit's to the unit at n = 4, 6, 8, 12 (16 site checks),
the simulated sites reproduce the ancilla law exactly, the Fourier sites over-charge T
relative to an honest banded QFT (so they satisfy "≥ one real circuit"), and the
`hrs_shell` row is honest.

## 2. pp board: the leaf's product register is not charged (A2)

`test_pp_q_covers_the_leaf_product_register[160]`

| band threshold | leaves | leaf width w | `Q` | extra over the 2×2048 operands | product register `2w` | short by |
|---|---|---|---|---|---|---|
| 41 | 625 | 30 | 4181 | 85 | 60 | 0 (growth happens to cover it) |
| 160 | 125 | 81 | 4163 | 67 | 162 | **95** |
| 300 | 25 | 232 | 4141 | 45 | 464 | **419** |
| 1500 | 5 | 687 | 4123 | 27 | 1374 | **1347** |

(The suite asserts thresholds 41 and 160; 300 and 1500 are recorded here to show the
trend.  Leaf width is read from the bill: `rotations = leaves · 2w`.)

**The leaf T is honest**: `base_T ≥ leaves · (16w²+24w−16)` holds at every threshold, and
the `signed_product` saving is *exactly* `leaves · (board leaf T − 16w²)`.

## 3. pp board: the signed shell charge vanishes on small leaves (A3)

`test_signed_leaf_charges_its_shell`

| threshold | leaf width | board-leaf `Q` | signed `Q` | delta | shell needs over the board leaf |
|---|---|---|---|---|---|
| 41 | 30 | 4181 | 4181 | **0** | 61 |
| 160 | 81 | 4163 | 4163 | **0** | 163 |
| 300 | 232 | 4141 | 4606 | 465 | 465 ✔ |
| 1500 | 687 | 4123 | 5498 | 1375 | 1375 ✔ |

So the shell delta is right at wide leaves and silently 0 at narrow ones — the
`single.rs` Gidney-`table_peak` difference the audit named.  (It is a delta *over a board
leaf that is itself uncharged*, so even the ✔ rows are short by `2w`.)

## 4. qft board: `arithmeticCT` takes `directCT`'s T with a different Q (G5/P7)

`test_arithmetic_ct_takes_direct_ct_t_with_a_different_q[6-3, 8-4]`

| w | t | directCT `base_T` / `rotations` / `live_q` | arithmeticCT |
|---|---|---|---|
| 6 | 3 | 64 / 6 / 7 | 64 / 6 / **10** |
| 8 | 4 | 118 / 15 / 9 | 118 / 15 / **13** |
| 16 | 8 | 494 / 91 / 17 | 494 / 91 / **25** |

Identical T to the unit, `t+1` more qubits: at most one of the two rows is the count of
one circuit.  (My CT construction reproduces `directCT`'s numbers exactly and is
state-vector-checked, so the T belongs to the `directCT` circuit.)

---

## What passes on v1.0.2 (independently confirmed, not assumed)

| check | result |
|---|---|
| every HRS PhaseProduct site's T and rotations | **exact**, n = 4, 6, 8, 12 |
| `signed_product` shell T = 16·wx·wz | **exact**, on the board and in the circuit |
| pp leaf T, and the signed saving per leaf | **exact** |
| pp `sliced_add` removes only ANDs; `scratch_negation` raises Q and lowers T | **honest** |
| `qft` exact/classic/directCT rotations | **exactly** the non-Clifford controlled phases |
| `qft` exact/classic/directCT `base_T` | ≥ the honest circuit (conservative) |
| banded / CT omission error vs the declared tail bound | **inside the bound** at every (w, band/t) checked |
| `catalytic` driver declares a resident catalyst of m bits | yes |
| compose reference topology prices every role | yes |
| `quotient_stream` `own` row vs the verified `Shor.AF.Quotient` census | **equal to the unit**: 15 364 T/round at (n=8, work=9), 73 092 at (16, 17); peak 6 and 7 = `2 + indexWidth(work)` — **A1 is fixed** |
| `quotient_stream` no longer keeps a Step-4 product pair | confirmed |

## Not covered against v1.0.2, and why

* **`hwp`, `load_free_leaf_p`, `uniform`, `cma`, catalytic-B2 end to end** — v1.0.2
  prices these leaves on pp only at width 2048, so there is no small-size end-to-end
  path.  The suite checks them through the component probe board instead (which is why
  those four tests fail here as "board not available").
* **`split_step_compare`, `mlowgate`, AF shave routes** — refused at intake today;
  listed in `CIRCUITS.md` §7 with status, no test.
* **`arithmeticCT`'s own circuit** — the oracle shows the pair is inconsistent but does
  not say which of the two Q values is right; that needs the arithmetic-driver
  construction, which is not built here.
* **The catalytic Fourier's T** is an upper bound on a phase-gradient implementation
  (about 2× a `b−2`-Toffoli kick per pair), so it passes "≥ a circuit" trivially; the
  missing *preparation* charge on the standalone board is recorded, not asserted.

---

## Addendum: the in-progress dev binary (`scratchpad/w3/out_dev/forshor`, 15:04, edition `684c77e8…`)

Run at the end of this task, for information only:

* **the `component` probe board is not in it yet** — `{"reason":"board","stage":"methods"}` —
  so all 56 probe checks still fail as "board not available";
* the comparator, pp and qft results are **identical to v1.0.2** (the same 8 real failures);
* **new**: the `compose` board now refuses the v1.0.2-shaped request
  (`{"board":"compose","contract_version":1,"modules":{"A":"leaf"},"use":{"default":"A"},
  "readout":"semiclassical","leaf":{…},"sizes":[{"n":16,"work":17,"rounds":31}]}`) with
  `{"reason":"request_object","stage":"component_contract"}`, so all 8 compose checks
  fail — including the three that confirm the A1 quotient_stream fix.  If that is a
  deliberate interface change, `oracle/tests/test_binary_compose.py::_request` needs the
  new shape; if not, it is a regression this suite caught.

Totals on the dev binary: **230 passed, 72 failed**.
