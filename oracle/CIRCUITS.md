# Oracle circuits: what each priced ForShor-Rust component actually costs

Independent reference for the v1.1.0 honesty rule — *every (Q, T) the binary prints
must be the counts of one real circuit*.

Everything below was **built gate by gate** in `oracle/sim/`, **checked on every input**
(or on the state vector, for Fourier kernels) at small sizes, and then **counted by
walking the op list**: Toffoli = AND = 4 T, measured AND† = 0 T, rotations separately,
peak live qubits measured during execution.  No ForShor-Rust code is reused; the binary
is only ever asked for a price.  `ancilla_peak` always means *beyond the operand
registers*, which are live anyway.

Reproduce: `FORSHOR_BIN=<binary> python3 -m pytest oracle/tests -q` (pytest + numpy only).

---

## 0. Summary table

`w` = square width; `mx = max(wx,wz)`, `mn = min(wx,wz)`.

| component | v1.0.2 price (T-side) | v1.0.2 price (Q-side) | circuit that attains the T | its ancilla peak | attainable? |
|---|---|---|---|---|---|
| adder, width W | `W-1` ANDs (Gidney 2018) | 1 | Gidney | **W-1** | T yes, Q **no** (the 1 is Cuccaro's) |
| adder, Cuccaro alternative | `2W-3` Toffoli | 1 | Cuccaro 2004 mod-2^W | **1** | yes, exactly |
| sliced add `dst += ±(src<<s)` | `W-s-1` ANDs | 1 | Gidney on bits `[s,W)` | **W-s-1** | T yes, Q no |
| negation `scratch` | `2w-3` Toffoli | `w+1` | complement + Cuccaro vs a const-1 register | **w+1** | **yes, exactly** |
| negation `oneQubit` | `12w-28` / `10w-18` Toffoli | 1 | best built here: HRS Fig.-5 1-ancilla increment | 1, but **12.2–12.7·w** Toffoli | **not attained** (price is 8–26 % below) |
| PP leaf `product` (wx,wz) | `2(2·wx·wz − mx)` Tof + `4(wx+wz)−4` ANDs; `wx+wz` rot | 0 (pp) / `2` (HRS site) / `2w+1` (signed delta) | unsigned schoolbook product + 2 sign folds + inverse | **(wx+wz) + 2·mx** | T **yes, exactly**; Q **no** |
| PP leaf, min-Q at any T | — | — | same, Cuccaro row/fold adds | **(wx+wz) + mx + 2** (T +18–24 %) | — |
| PP leaf `signed_product` | `16·wx·wz` T; `wx+wz` rot | `2w+1` (compose), often 0 (pp) | row-AND + sliding (wz+1)-bit window | **wx + 3·wz + 1** (orient: `min(wx+3wz, wz+3wx)+1`) | T **yes, exactly**; Q no |
| PP leaf, controlled | `+4 T` per rotation | `+0` | one AND per rotation, target reused | **+0** (fits under the compute peak) | **yes, exactly** |
| PTP leaf `triple` | `2(prod(wx,wy)+prod(wx+wy,wz))` Tof, `2(fold wx+fold wy+fold wxy+fold wz)` ANDs, `wx+wy+wz−2` rot | `2` | two chained product leaves | **(wx+wy) + (wx+wy+wz) + 2·max(wx+wy, wz)** | T **yes, exactly**; Q no |
| PP leaf `cphase` (Lean naive) | not priced (reference) | 0 | 3 Rz per pair, merged | **0** | yes; `wx·wz + wx + wz` rotations |
| QFT `exact`/`classic`, band `k` | `4·pairs + (w−2)` T, `pairs − (w−1) − (w−2)` rot | `w + 1` | banded QFT, one reusable AND target | **1** | rot **exact**; T is an **upper bound** (CZ/CS pairs are Clifford) |
| QFT `directCT`, truncation `p` | CT tree sum | `w + 1` | recursive CT, truncated twiddle block | **1** | rot exact, T upper bound |
| QFT `arithmeticCT` | **identical to directCT** | `w + t + 1` | — | — | **no**: same T, different Q |
| QFT `catalytic`, depth `m` | `4k(2w−k−1)` T, 0 rot, `k=m−1` | `w + 2k + m` | phase-gradient kicks | `m` catalyst + workspace | T is an upper bound; **catalyst preparation is not charged on this board** |
| Hamming-weight phasing | per chunk `m − popcount(m)` ANDs | `peak_scratch` | full-adder tree | **`m − popcount(m)` carries + `⌈log2 m⌉` weight bits** | consistent (see §6) |
| phase-gradient kick add, width b | `b−2` Toffoli | `b−2` + `b` | constant add into the gradient | b-bit gradient **live** | T plausible; Q only if the gradient is charged |
| quotient-stream round | `4(step3UB + step4UB)` | `2 + indexWidth(w)` | ForShor `Shor.AF.Quotient` (re-verified here) | `2 + indexWidth(w)` | **yes** (v1.0.2; v1.0.1 was 190 000× low — A1) |

---

## 1. Adders — `dst += src mod 2^W`, in place

Both built in `oracle/sim/adders.py`, checked on **every pair of inputs** for W = 1..7
(`test_circuits_adders.py`).

### (a) Cuccaro, Draper, Kutin, Moulton 2004 (quant-ph/0410184), modulo 2^W

MAJ/UMA ripple; the carries live in `src` itself, so the only ancilla is the carry-in.
The modulo form drops the carry-out MAJ/UMA pair, and the **top carry is folded straight
into the top sum bit** instead of being materialised and uncomputed, which saves the
last Toffoli:

| W | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| Toffoli (measured) | 1 | 3 | 5 | 7 | 9 | 11 | 13 |
| `2W−3` | 1 | 3 | 5 | 7 | 9 | 11 | 13 |
| ancilla peak | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

So **Lean's `ResourceModel` claim (2W−3 Toffoli, 1 clean ancilla) is attained exactly**.

### (b) Gidney 2018 (Quantum 2, 74)

`W−1` temporary ANDs (4 T each) + `W−1` measured uncomputes (0 T), with **`W−1` clean
ancillas held across the whole adder** (the carries are only released in the uncompute
sweep, and each `a_i` is consumed in both sweeps, so nothing can be released early).

| W | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| ANDs = T/4 (measured) | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| ancilla peak | 1 | 2 | 3 | 4 | 5 | 6 | 7 |

### (c) The v1.0.2 tariff is not either circuit

`kernel/tariffs::adder` charges `W − [sliced]·s − 1` ANDs — **Gidney's T** — while
`guard::units` / `plan.rs` / `extended.rs::side_ops_cost` charge **1 qubit** —
**Cuccaro's Q**.  `test_priced_tariff_is_gidney_t_with_cuccaro_q` states this as a
property of the two built circuits.  Two honest repairs:

* keep Q = 1 and price `2W−3` Toffoli (Cuccaro): **+~4.6–10 % T** on pp rows;
* keep T and charge `W−1` qubits at the node's add (Gidney): hundreds of qubits at 2048.

### (d) Sliced and subtract

`dst += ±(src << s)` is the same adder on `dst[s:]` against `src[:W−s]`: effective width
`W−s`, so `W−s−1` ANDs / `2(W−s)−3` Toffoli.  Subtraction is `~(~dst + src)` — identical
Toffoli/AND count, only X gates added.  Checked on every input for W = 3..6, every shift,
both signs, both adders.

---

## 2. Negations — `x → −x mod 2^w`

### `NegationMethod.scratch` — attained exactly

Complement, then add the constant 1 held in a clean w-bit register with a Cuccaro
modulo adder: **2w−3 Toffoli, w+1 clean qubits**, exactly as priced.  Checked on every
input for w = 3..8.  T and Q come from one circuit: **honest**.

### `NegationMethod.oneQubit` — priced below any circuit built here

Lean charges `12w−28` (even) / `10w−18` (odd) Toffoli with one clean qubit, and the Lean
file itself says the circuit "is not built in Lean … the counts are a stated convention,
not a proved decomposition" (`ResourceModel.lean:230-246`, citing Gidney's 2015
*Constructing Large Increment Gates*).

The cheapest single-ancilla increment this package can build is the HRS Fig.-5
divide-and-conquer constant addition with the split chosen so the low half can always
lend the high half its borrowed bits (`dirty.increment_1anc`), verified on every input
and every state of the borrowed bit for w = 2..14:

| w | 4 | 6 | 8 | 10 | 12 | 14 |
|---|---|---|---|---|---|---|
| built (Toffoli) | 26 | 58 | 82 | 122 | 146 | 178 |
| priced `12w−28` | 20 | 44 | 68 | 92 | 116 | 140 |
| ratio | 1.30 | 1.32 | 1.21 | 1.33 | 1.26 | 1.27 |

**Status: not attained.**  The price is 21–33 % below the best 1-ancilla negation built
here; both are Θ(w) at these sizes with the same leading behaviour, so the charge is
*plausible* for Gidney's exact scheme but is not backed by a circuit in this repository
or in the Lean library.  The oracle therefore only asserts `ancilla = 1` and
`T ≥ 4(2w−3)` (a negation cannot beat the scratch one in T while also using one qubit),
and records the gap.

---

## 3. PhaseProduct leaves — `exp(i φ x z)`, x, z two's complement

All checked **exhaustively** (every basis state of both operands, and of the control)
at `wx·wz ≤ 12`, and on 400 random + 3 extremal inputs above that, asserting
`phase = φ·x·z` exactly as an integer multiple of φ, operands restored, no ancilla leaked.

### (a) The board / default `product` leaf — the priced T is attained exactly

Construction (`leaves.build_product_leaf`): unsigned schoolbook product into a
(wx+wz)-bit register `p`, **rows along the shorter operand with the row register the
longer one**, then two controlled sign folds `p −= x_s·2^wx·z_u` and `p −= z_s·2^wz·x_u`,
one rotation per bit of `p` (top bit negative), then the whole compute inverted.

Counts (measured) against `tariffs::leaf` / `extended::leaf_tariff_rect`:

| wx×wz | 2×2 | 3×3 | 4×4 | 2×5 | 3×5 | 4×6 |
|---|---|---|---|---|---|---|
| measured T | 96 | 200 | 336 | 216 | 312 | 480 |
| priced T | 96 | 200 | 336 | 216 | 312 | 480 |
| rotations (both) | 4 | 6 | 8 | 7 | 8 | 10 |
| **ancilla peak** | 8 | 12 | 16 | 17 | 18 | 22 |

Closed forms:

```
toffoli-class units = 2(2·wx·wz − max(wx,wz)) + 4(wx+wz) − 4      T = 4 × that
rotations           = wx + wz
ancilla peak        = (wx + wz) + 2·max(wx, wz)        # product register + row + carries
floor (unavoidable) = wx + wz                          # the register the rotations act on
```

*Why 2·max and not less, at this T.*  The priced Toffoli term `2(2·wx·wz − max)` forces
the orientation with `min` rows of width `max` (the other orientation gives
`2(2·wx·wz − min)`, strictly more).  Each row is `max` partial-product bits, every one of
which is read in both the forward and the uncompute sweep of its Gidney add, so the whole
row register stays live; the add of width `max+1` holds `max` Gidney carries at the same
time.  Fusing the AND into the carry chain would need each partial product recomputed —
a second AND per bit — which changes T.  **No circuit with exactly this T and a smaller
peak was found; `wx+wz` is the proven floor.**

*Pareto (measured, same leaf, other adders/orientations):*

| wx×wz | Gidney / rows=min (priced) | Gidney / rows=max | Cuccaro / rows=min | Cuccaro / rows=max |
|---|---|---|---|---|
| 3×3 | **T 200, Q 12** | T 200, Q 12 | T 248, Q 11 | T 248, Q 11 |
| 2×5 | **T 216, Q 17** | T 240, Q 16 | T 272, Q 14 | T 296, Q 13 |
| 3×5 | **T 312, Q 18** | T 328, Q 17 | T 408, Q 15 | T 424, Q 14 |
| 4×6 | **T 480, Q 22** | T 496, Q 21 | T 648, Q 18 | T 664, Q 17 |

With Cuccaro row and fold adds the peak is `(wx+wz) + max(wx,wz) + 2` at +18–24 % T.
(One of those 2 is a padding zero my short-operand Cuccaro allocates; a short-src Cuccaro
would give `+1`.)  **Min-T and min-Q are different circuits** — the binary must pick one
and print both of *its* numbers.

*Product register width: `wx+wz`, not Qualtran's `2·max(wx,wz)`.*
`x·z ∈ [−2^{wx+wz−2}, +2^{wx+wz−2}]`, and the upper end is attained
(`(−2^{wx−1})(−2^{wz−1})`), so a two's-complement register of exactly `wx+wz` bits is
necessary and sufficient — verified exhaustively at `wx ≠ wz` (2×5, 5×2, 3×5, 4×6, 2×6).
Qualtran's `Product.signature` uses `QUInt(2·max(a,b))` only because it pads both
operands to a common width; for `wx = wz` the two agree, and for `wx ≠ wz` `2·max` is
strictly wasteful (e.g. 2×2050: 4100 vs 2052).
**Recommendation: charge `wx + wz`.**  It matches the binary's own rotation count
(`wx+wz` rotations = `wx+wz` register bits), it is the minimum that holds the signed
product, and it keeps the HRS P3 site honest at the smallest Q that is still a circuit.

### (b) `signed_product` shell — the priced T is attained exactly

`16·wx·wz` T and `wx+wz` rotations, measured exactly at 2×2, 3×3, 4×4, 3×5, 2×6:
rows `AND(x_i, z)` into a sliding `(wz+1)`-bit window with sign extension, the top (sign)
row **subtracted**.

```
T            = 16 · wx · wz                 (4·wx·wz Toffoli-class units)
rotations    = wx + wz
ancilla peak = wx + 3·wz + 1     -> orient to min(wx + 3wz, wz + 3wx) + 1
             = 4w + 1 for wx = wz = w       # product 2w, row wz+1, carries wz
floor        = wx + wz
```

### (c) Controlled leaves — **honest in both Q and T**

One control gating the whole phase: one AND per rotation, its target reused, so
`T += 4·rotations` (exactly what the binary charges) and `ancilla_peak` is **unchanged**:
the control AND lives during the rotations, when the row/carry registers are already
free, so the peak stays at the compute peak.  Verified at 3×3 and 4×4 (plain 12 → 12,
16 → 16).

### (d) PTP `triple` leaf — the priced T is attained exactly

`p1 = x·y` (product leaf of (wx,wy)), then `p2 = p1·z` (product leaf of (wx+wy, wz)),
`wx+wy+wz−2` rotations on `p2`:

| wx×wy×wz | 2×2×2 | 3×3×3 | 2×3×4 |
|---|---|---|---|
| measured T / priced T | 272 / 272 | 568 / 568 | 544 / 544 |
| rotations (both) | 4 | 7 | 7 |
| ancilla peak | 18 | 27 | 24 |

```
ancilla peak = (wx+wy) + (wx+wy+wz) + 2·max(wx+wy, wz)     # ~5w + 2w = 7w for a cube
floor        = (wx+wy) + (wx+wy+wz)                        # ~5w
```

`rotations = wx+wy+wz−2` is exactly right: `|x·y·z| ≤ 2^{W−3}` with `W = wx+wy+wz`, so
`W−2` two's-complement bits suffice and `W−2` rotations cover the product.  v1.0.2
charges **2** qubits for a leaf that holds ~5w.

### (e) The naive `cphase` leaf (Lean `naiveSignedPhaseGates`) — reference

`a·b = (a + b − (a⊕b))/2`, so each bit pair costs three Rz and **no ancilla**; rotations
on the same wire merge:

```
rotations = wx·wz + wx + wz     (Lean charges 3 Rz per pair unmerged: 3·wx·wz)
toffoli/and = 0                 ancilla = 0 (uncontrolled), 1 (controlled: wx ANDs)
```

This is the circuit whose Q = 0 the binary charges — but whose T it does **not** charge.
It is the only honest reading of "a leaf adds nothing".

---

## 4. HRS comparator sites

Board `{"board":"comparator","kind":"hrs","n":n,"work":n+2}` at n = 4, 6, 8, 12.
Each round's sites come from `ledger.evidence.sites`.

**T: exact at every PhaseProduct site, at every n tested.**  `load` (controlled),
`subtract`, `site4Low`, `unload` (controlled) and `site3` all match the built leaf's
`base_T` and `rotations` to the unit — e.g. n = 8: load PP(9,11) ctrl 1880/20,
subtract PP(11,10) 1992/21, unload PP(10,11) ctrl 2076/21, site3 PP(2,10) 416/12.
Simulated sites (PP(5,7), PP(2,6), PP(2,8), PP(2,10), PP(2,14)) also reproduce the
measured ancilla law `(wx+wz)+2·max` exactly (26, 20, 26, 32, 44).

**Q: short, and the gap grows like 2n.**

| n | registers | binary `Q_live` | floor (registers + `wx+wz` of the worst site) | registers + min-T circuit |
|---|---|---|---|---|
| 4 | 14 | 16 | **27** | 41 |
| 6 | 18 | 20 | **35** | 53 |
| 8 | 22 | 24 | **43** | 65 |
| 12 | 30 | 32 | **59** | 89 |

The binary adds a flat 2 (`phase_extra`) at every site.  This is ledger A2/A4 at its
largest instance: at n = 2048 the deciding site is `site3` = PP(2, 2050), one leaf that
the band tree cannot split, priced for 2052 rotations (so a 2052-bit register) and
charged 7 qubits.

**Fourier sites** (`qft`, `scaled_qft`, `zw = 0`) are *over*-charged in T relative to an
honest banded QFT of the same width (e.g. w = 10: 1872 T vs 188 for the exact QFT with
the AND-ancilla trick), so they pass the "≥ one real circuit" rule.  `phase_extra = 2`
covers the one reusable AND target.

**`hrs_shell`** (role `own`): 2 Toffoli + `gradients·(w−3)` gradient rotations, charged
`4·2 + 2` T and 1 qubit.  The gradient rotations act on wires that are already live, and
one clean ancilla covers the in-place Toffolis (Jones' 4-T construction).  **Honest.**

---

## 5. quotient_stream round

`oracle/sim/quotient.py` re-implements ForShor's `Shor.AF.Quotient` from the
specification and the Lean *statements* (`Ops/Census/Statement.lean`).  Steps 3 and 4
reproduce `step3Spec` / `step4Spec` **on every basis state** for d ∈ {3,4,5}, m ∈ {2,3,4}
with d ≤ m+2 and every odd modulus in range, with `valid`, `greater` and the index
register returned clean; measured Toffoli counts equal the independently derived census
in every cell; and the modulus-free bounds reproduce the Lean 2048 numerals exactly
(`step3UB 2049 = 178 276`, `step4UB 2049 2347 = 836 740 653`, `indexWidth 2347 = 12`).

v1.0.2 prices the `own` row at `4·(step3UB + step4UB)` with peak `2 + indexWidth(work)` —
**the construction's own numbers**, and the Step-4 product pair is gone.  The suite's
compose checks pass on v1.0.2 at n = 8 and n = 16: **A1 is fixed, independently
confirmed**.

---

## 6. Fourier

State-vector checks at w ≤ 8 (`test_circuits_fourier.py`):

* the full-band circuit **is** the QFT (max |ΔU| < 1e-12 for w = 2..6);
* the banded QFT's worst-case column distance is **under the binary's declared tail
  bound** `44/7·((dropped−1)·2^dropped + 1)/2^w` at every (w, band) tested;
* the recursive CT construction is exact once no twiddle block is truncated
  (`p ≥ ⌈w/2⌉`) and otherwise inside the CT tail bound the binary declares;
* `ct_pairs_tree` reproduces the binary's `directCT` numbers exactly (w = 8, t = 4:
  base 118, rot 15).

**Honest counts vs the price.**  In a banded QFT the `w−1` distance-1 pairs are
controlled-Z and the `w−2` distance-2 pairs controlled-S — both Clifford.  The binary's
`rotations` is exactly `pairs − (w−1) − (w−2)`, i.e. exactly the non-Clifford pairs:
**exact**.  Its `base_T = 4·pairs + (w−2)` charges one AND for *every* pair including the
Clifford ones, so it is an **upper bound** on `4·(pairs − (w−1))`, the AND-trick cost
with one reusable ancilla.  `live_q = w + 1` matches that ancilla.

**`arithmeticCT` is not one circuit**: at (w,t) = (6,3) and (8,4) it reports *exactly*
`directCT`'s `base_T`/`rotations` with `live_q` 10 vs 7 and 13 vs 9 (ledger G5/P7).

**`catalytic`**: `4k(2w−k−1)` T, 0 rotations, catalyst `m`, workspace `2k`.  Per kept
pair that is 2 Toffoli, about twice a phase-gradient addition (`b−2` Toffoli per add,
Sanders et al. 2020), so the T is conservative.  The gradient-kick identity itself is
verified exactly here: adding `v` into a b-bit gradient register multiplies the state by
`exp(2πi v/2^b)` (max deviation < 1e-12 for b = 3..6, every v).  **The catalyst
preparation is not charged on the standalone board** (compose charges `fourier_prep`:
1 T + m−3 rotations).

**Hamming-weight phasing** (Gidney 2018; Kivlichan et al. 2020): the full-adder tree is
built and checked on every input for m = 2..8; it costs exactly `m − popcount(m)` ANDs
and produces `⌈log2(m+1)⌉` weight bits, holding the carries live.  So the `hwp` leaf's
`cell_ands = w²` plus `peak_scratch` is consistent in T; its Q must still include the
weight register and the carries, and — like every other leaf — whatever register the
rotations act on.

---

## 7. Other priced components — status

| component | status here |
|---|---|
| `shave` / grid leaf (3·wx·wz rotations, no register) | consistent: no product register exists in that circuit; not re-simulated |
| `cma` | charges product register `n` + shift `n+W−2`; formula-consistent, not simulated |
| `uniform`, catalytic-B2 | gradient width grows with δ; not simulated (needs the synthesis tables) |
| AF route parts (`shave_quotient`) | the W1 census is the construction verified in §5 |
| `split_step_compare`'s final compare | `4(split_hi+2)` T with **no Q**: a Gidney compare holds ~`split_hi+1` ANDs live (ledger G6/P8); refused at intake today |
| `mlowgate` AddScaled | prices adds as Cuccaro (`2W−3`) — the *other* convention from `tariffs::adder`; both appear in one binary |
| template Step 3/4 adders (`own_scratch_unit`) | `n + 4(s−1)` ANDs with peak 3: Gidney T, Cuccaro-ish Q (ledger G3/P3) |
| `load_free_leaf_p` | `b−2` Toffoli per kick is the literature figure; the b-bit gradient must be live (Q), and the rounding pool is charged |

---

## 8. What the component probe board must return

`{"board":"component","component":...}` → `{"ok":true,"toffoli":…,"and":…,
"rotations":…,"ancilla_peak":…,"circuit":"<id/citation>"}`, `T = 4·(toffoli+and)`.

The suite asserts, per component, the closed forms of §1–§3 **and** that
`ancilla_peak` is the peak of *the same* circuit whose T is returned.  The `circuit`
string should name the construction (e.g. `"gidney2018-add"`, `"cuccaro2004-modadd"`,
`"product-leaf/gidney-rows-min"`, `"signed-shell"`, `"quotient-stream/W1"`), so a reader
can tell which of the two Pareto points was chosen.
