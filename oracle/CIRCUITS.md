# Oracle circuits: the circuit behind every ForShor-Rust price

Independent reference for the honesty rule: *every (Q, T) the binary prints is the
count of one real circuit*.

Everything below was **built gate by gate** in `oracle/sim/`, **checked on every input**
(or on the state vector, for Fourier kernels) at small sizes, and then **counted by
walking the op list**: Toffoli = AND = 4 T, measured AND† = 0 T, rotations separately,
peak live qubits measured during execution.  No ForShor-Rust code is reused; the binary
is only ever asked for a price.  `ancilla_peak` always means *beyond the operand
registers*, which are live anyway.

Reproduce: `FORSHOR_BIN=<binary> python3 -m pytest oracle/tests -q` (pytest + numpy only).

---

## 0. Summary: what each component costs

`w` = square width; `mx = max(wx,wz)`, `mn = min(wx,wz)`; `e` = effective adder width
(`W − s` for a sliced add, else `W`).  Each row is one circuit; T, rotations and the
ancilla peak in a row all belong to that circuit, and the binary charges that row.

| component | circuit (probe id) | T | rotations | ancilla peak |
|---|---|---|---|---|
| adder, Cuccaro (default) | Cuccaro 2004 mod-2^e (`cuccaro2004-modadd`) | `4(2e−3)` | 0 | **1** |
| adder, Gidney | Gidney 2018 (`gidney2018-add`) | `4(e−1)` | 0 | **e−1** |
| sliced add `dst += ±(src<<s)` | either adder on bits `[s,W)` | as above with `e = W−s` | 0 | as above |
| ancilla-free (shave) term, Cuccaro (default) | MAJ/UMA on a borrowed carry bit, carry out tapped, undone after the child (`shave-term/cuccaro`) | `4(4a−2)` | 1 tap | **0** |
| ancilla-free (shave) term, Gidney | temporary ANDs from the borrowed carry bit, carry out tapped, undone after the child (`shave-term/gidney`) | `4(2a−1)` | 1 tap | **a** (while the term runs) |
| negation `scratch` | complement + Cuccaro vs a const-1 register (`complement+cuccaro2004-const1`) | `4(2w−3)` | 0 | **w+1** |
| negation `oneQubit` | complement + Gidney 2015 one-borrowed-bit increment (`complement+gidney2015-increment`) | `4(12w−28)` (w even) / `4(10w−18)` (w odd) from w = 7; `4·{0,0,1,9,11,23}` at w = 1..6 | 0 | **1** from w = 4, 0 below |
| PP leaf `product`, Gidney rows | unsigned schoolbook product + 2 sign folds + inverse (`product-leaf/gidney-rows-min`) | `4[2(2·wx·wz − mx) + 4(wx+wz) − 4]` | `wx+wz` | **(wx+wz) + 2·mx** |
| PP leaf `product`, Cuccaro rows (default) | same, Cuccaro row and fold adds (`product-leaf/cuccaro-min-q`) | +18–24 % over the Gidney row (§3a table) | `wx+wz` | **(wx+wz) + mx + 2** |
| PP leaf `signed_product` | row-AND + sliding (wz+1)-bit window (`signed-shell/gidney`) | `16·wx·wz` | `wx+wz` | **min(wx+3wz, wz+3wx) + 1** |
| PP leaf, controlled | one AND per rotation, target reused | `+4` per rotation | same | **+0** (fits under the compute peak) |
| PTP leaf `triple` | two chained product leaves (`ptp-leaf/gidney`) | `4[2(prod(wx,wy)+prod(wx+wy,wz)) + 2(fold wx+fold wy+fold wxy+fold wz)]` | `wx+wy+wz−2` | **(wx+wy) + (wx+wy+wz) + 2·max(wx+wy, wz)** |
| PP leaf `cphase` (Lean naive) | 3 Rz per pair, merged (reference, not priced) | 0 | `wx·wz + wx + wz` | **0** |
| QFT `exact`/`classic`, band `k` | banded QFT, one reusable AND target | `4·pairs + (w−2)` (upper bound: CZ/CS pairs are Clifford) | `pairs − (w−1) − (w−2)` (exact) | **1** (`live_q = w+1`) |
| QFT `directCT`, truncation `t` | recursive CT, truncated twiddle block | CT tree sum (upper bound) | exact | **1** (`live_q = w+1`) |
| QFT `arithmeticCT`, truncation `t` | CT recursion, every twiddle a product leaf of `(min(t,l)+1, min(t,r)+1)` | sum of the twiddle leaves' T | sum of their rotations | **2 + the widest twiddle leaf's `(wx+wz)+2·mx`** |
| QFT `catalytic`, depth `m` | phase-gradient kicks against an `m`-bit gradient, `k = m−1` | `4k(2w−k−1) + 1` (the `+1` prepares the gradient) | `m−3` (gradient preparation) | `m` catalyst + `2k` workspace (`live_q = w + 2k + m`) |
| Hamming-weight phasing, chunk `m` | full-adder tree (Gidney 2018; Kivlichan et al. 2020) | `4(m − popcount(m))` | on the weight register | `m − popcount(m)` carries + `⌈log2(m+1)⌉` weight bits |
| phase-gradient kick add, width b | constant add into the gradient (Sanders et al. 2020) | `4(b−2)` | 0 | the b-bit gradient, live and charged |
| quotient-stream round | ForShor `Shor.AF.Quotient` (re-verified here) | `4(step3UB + step4UB)` | 0 | **2 + indexWidth(w)** |
| HRS shell (`own`) | 2 in-place Toffolis (Jones' 4-T) + gradient rotations | `4·2 + 2` | `gradients·(gradient_width − 3)` | **1** |

Here `prod(a,b) = 2ab − max(a,b)` and `fold(v) = 2v − 1`.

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

### (c) The adder law the binary charges

The two adders are distinct Pareto points: Cuccaro is min-Q (1 ancilla, `2e−3`
Toffoli), Gidney is min-T (`e−1` ANDs, `e−1` ancillas).  `kernel/tariffs::add_circuit`
charges each choice as one circuit — its own T **and** its own Q:

```
Cuccaro (default):  2e − 3 Toffoli,  1 clean ancilla
Gidney  (opt-in):   e − 1 ANDs,      e − 1 clean ancillas
e = W − s when sliced, else W;  e < 2 costs nothing
```

The same law prices every add in the binary: the product-leaf row and fold adds, the
template's own Step 3/4 adders (§7) and the `mlowgate` `AddScaled` op.
`test_gidney_and_cuccaro_adders_are_distinct_pareto_points` states the two pairs as
properties of the built circuits, and the component probe checks the binary returns
exactly one of them per request.

### (d) Sliced and subtract

`dst += ±(src << s)` is the same adder on `dst[s:]` against `src[:W−s]`: effective width
`W−s`, so `W−s−1` ANDs / `2(W−s)−3` Toffoli.  Subtraction is `~(~dst + src)` — identical
Toffoli/AND count, only X gates added.  Checked on every input for W = 3..6, every shift,
both signs, both adders.

### (e) The ancilla-free (shave) term

An ancilla-free PhaseProduct node adds an `a`-bit source window `A` into an `a`-bit
destination window `B`, carrying in a **borrowed** bit `cin` of the destination limb
(dirty: any value), taps the carry out while it is live, and undoes the add after the
child with no carry out:

* departure `B += A + cin (mod 2^a)`, phase on the carry out of `A + B + cin`;
* return `B −= A + cin (mod 2^a)`, as `~(~B + A + cin)`.

| adder | departure | return | term total | clean qubits |
|---|---|---|---|---|
| Cuccaro (default) | `2a` Toffoli: every MAJ/UMA pair, the first on the borrowed bit (it is not a known 0, so the clean-carry `2e−3` saving is not available) | `2(a−1)` Toffoli (top pair collapses to CNOTs) | `4a−2` Toffoli | **0**: the carries ride in `A` |
| Gidney | `a` ANDs from `c₀ = cin`; the last AND is the tapped carry out; measured uncompute | `a−1` ANDs | `2a−1` ANDs | **a**, live only while the term runs |

`oracle/sim/shave.py` builds both; `test_circuits_shave.py` checks them on every input and
both borrowed-bit values for `a = 1..5`, counts them by walking the op list, and checks
that the binary's `pp`, `full` and composed ancilla-free routes charge each term by its
adder: Cuccaro's Toffolis are exactly twice Gidney's ANDs on the same design, and the
board's qubit count grows by the widest Gidney term.

---

## 2. Negations — `x → −x mod 2^w`

Both built in `oracle/sim/negation.py` and checked on every input
(`test_circuits_negation.py`).

### `NegationMethod.scratch`

Complement, then add the constant 1 held in a clean w-bit register with a Cuccaro
modulo adder: **2w−3 Toffoli, w+1 clean qubits**.  Checked on every input for w = 3..8;
the binary charges exactly these two numbers.

### `NegationMethod.oneQubit` (the default)

Complement (w X gates), then Gidney's increment on **one borrowed bit**
(Gidney 2015, *Constructing Large Increment Gates*; multi-controlled NOTs on borrowed
bits from Barenco et al. 1995, Lemmas 7.2 and 7.3), generated as an explicit
X / CNOT / Toffoli list in `oracle/sim/increment.py`:

* a k-controlled NOT uses Barenco's ladder (`4(k−2)` Toffoli) when `k−2` borrowed bits
  are available, and otherwise splits its controls around one borrowed bit;
* an m-bit increment with m borrowed bits is two Cuccaro subtractions with the borrowed
  register complemented in between, which adds exactly 1 for either value of the
  borrowed carry and returns every borrowed bit unchanged;
* with fewer borrowed bits the target splits into a low half L and a high half H: H is
  conditionally incremented exactly when L is all ones (using one borrowed bit), then
  L is incremented with H lent to it as borrowed bits.

Every wire other than the one ancilla is a register bit, so the circuit uses `w + 1`
qubits, and the ancilla may hold any state (a clean qubit is a special case).  Counts
read off the generated list:

| w | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Toffoli (built = charged) | 0 | 0 | 1 | 9 | 11 | 23 | 52 | 68 | 72 | 92 | 92 | 116 | 112 | 140 |
| extra qubit | 0 | 0 | 0 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

```
from w = 7:  Toffoli = 12w − 28 (w even) / 10w − 18 (w odd)
             CNOT    = 17w − 22         / 17w − 5
             X       = 5w − 3           / 5w + 1
ancilla:     1 from w = 4, 0 below
```

Checks: exhaustive over the register **and both values of the borrowed bit** for
w = 1..12; at board widths (64, 65, 512, 2048, 2049) on long-carry edge values and
random values under a random borrowed bit; the closed form against the generated list
at every w < 64 and at 64, 127, 128, 255, 256, 1024, 2047, 2048, 2049.  These are the
counts ForShor's `ResourceModel.lean` states for `oneQubit` (citing Gidney 2015) from
w = 7; below w = 7 the generated circuit is smaller, and the binary charges the
generated count.

For comparison, the HRS Fig.-5 divide-and-conquer 1-ancilla increment
(`dirty.increment_1anc`, split chosen so the low half can always lend the high half its
borrowed bits, also verified on every input and both borrowed-bit values) costs more at
every width from 4:

| w | 4 | 6 | 8 | 10 | 12 | 14 |
|---|---|---|---|---|---|---|
| Gidney 2015 (Toffoli) | 9 | 23 | 68 | 92 | 116 | 140 |
| HRS Fig.-5 (Toffoli) | 26 | 58 | 82 | 122 | 146 | 178 |

---

## 3. PhaseProduct leaves — `exp(i φ x z)`, x, z two's complement

All checked **exhaustively** (every basis state of both operands, and of the control)
at `wx·wz ≤ 12`, and on 400 random + 3 extremal inputs above that, asserting
`phase = φ·x·z` exactly as an integer multiple of φ, operands restored, no ancilla leaked.

### (a) The `product` leaf

Construction (`leaves.build_product_leaf`): unsigned schoolbook product into a
(wx+wz)-bit register `p`, **rows along the shorter operand with the row register the
longer one**, then two controlled sign folds `p −= x_s·2^wx·z_u` and `p −= z_s·2^wz·x_u`,
one rotation per bit of `p` (top bit negative), then the whole compute inverted.

Counts with Gidney row adds (measured) against `tariffs::leaf` /
`extended::leaf_tariff_rect`:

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

The binary charges this peak with the Gidney leaf (`tariffs::product_need`).

*Why 2·max at this T.*  The Toffoli term `2(2·wx·wz − max)` forces the orientation with
`min` rows of width `max` (the other orientation gives `2(2·wx·wz − min)`, strictly
more).  Each row is `max` partial-product bits, every one of which is read in both the
forward and the uncompute sweep of its Gidney add, so the whole row register stays live;
the add of width `max+1` holds `max` Gidney carries at the same time.  Fusing the AND
into the carry chain would need each partial product recomputed — a second AND per
bit — which changes T.  No circuit with exactly this T and a smaller peak was found;
`wx+wz` is the proven floor.

*Pareto (measured, same leaf, other adders/orientations):*

| wx×wz | Gidney / rows=min | Gidney / rows=max | Cuccaro / rows=min | Cuccaro / rows=max |
|---|---|---|---|---|
| 3×3 | **T 200, Q 12** | T 200, Q 12 | **T 248, Q 11** | T 248, Q 11 |
| 2×5 | **T 216, Q 17** | T 240, Q 16 | **T 272, Q 14** | T 296, Q 13 |
| 3×5 | **T 312, Q 18** | T 328, Q 17 | **T 408, Q 15** | T 424, Q 14 |
| 4×6 | **T 480, Q 22** | T 496, Q 21 | **T 648, Q 18** | T 664, Q 17 |

With Cuccaro row and fold adds the peak is `(wx+wz) + max(wx,wz) + 2` at +18–24 % T.
(One of those 2 is a padding zero the short-operand Cuccaro here allocates; a short-src
Cuccaro would give `+1`.)  **Min-T and min-Q are different circuits**, and the binary
offers both, each with its own pair: `adder: "gidney"` selects the min-T leaf
(`product-leaf/gidney-rows-min`), the default Cuccaro leaf is the min-Q one
(`product-leaf/cuccaro-min-q`).  The component probe at 3×3, 2×5, 3×5, 4×6 returns
exactly the measured (T, Q) of the bold columns.

*Product register width: `wx+wz`, not Qualtran's `2·max(wx,wz)`.*
`x·z ∈ [−2^{wx+wz−2}, +2^{wx+wz−2}]`, and the upper end is attained
(`(−2^{wx−1})(−2^{wz−1})`), so a two's-complement register of exactly `wx+wz` bits is
necessary and sufficient — verified exhaustively at `wx ≠ wz` (2×5, 5×2, 3×5, 4×6, 2×6).
Qualtran's `Product.signature` uses `QUInt(2·max(a,b))` only because it pads both
operands to a common width; for `wx = wz` the two agree, and for `wx ≠ wz` `2·max` is
strictly wasteful (e.g. 2×2050: 4100 vs 2052).  The binary charges `wx + wz`: it
matches the leaf's own rotation count (`wx+wz` rotations = `wx+wz` register bits) and
is the minimum that holds the signed product.

### (b) `signed_product` shell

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

The binary charges `min(wx + 3wz, wz + 3wx) + 1` (`tariffs::signed_need`).

### (c) Controlled leaves

One control gating the whole phase: one AND per rotation, its target reused, so
`T += 4·rotations` and `ancilla_peak` is **unchanged**: the control AND lives during
the rotations, when the row/carry registers are already free, so the peak stays at the
compute peak.  Verified at 3×3 and 4×4 (plain 12 → 12, 16 → 16); the binary charges
the same.

### (d) PTP `triple` leaf

`p1 = x·y` (product leaf of (wx,wy)), then `p2 = p1·z` (product leaf of (wx+wy, wz)),
`wx+wy+wz−2` rotations on `p2`:

| wx×wy×wz | 2×2×2 | 3×3×3 | 2×3×4 |
|---|---|---|---|
| measured T / priced T | 272 / 272 | 568 / 568 | 544 / 544 |
| rotations (both) | 4 | 7 | 7 |
| ancilla peak (measured = charged) | 18 | 27 | 24 |

```
ancilla peak = (wx+wy) + (wx+wy+wz) + 2·max(wx+wy, wz)     # ~5w + 2w = 7w for a cube
floor        = (wx+wy) + (wx+wy+wz)                        # ~5w
```

`rotations = wx+wy+wz−2` is exactly right: `|x·y·z| ≤ 2^{W−3}` with `W = wx+wy+wz`, so
`W−2` two's-complement bits suffice and `W−2` rotations cover the product.  The binary
charges the peak above (`tariffs::triple_need`).

### (e) The naive `cphase` leaf (Lean `naiveSignedPhaseGates`) — reference

`a·b = (a + b − (a⊕b))/2`, so each bit pair costs three Rz and **no ancilla**; rotations
on the same wire merge:

```
rotations = wx·wz + wx + wz     (Lean charges 3 Rz per pair unmerged: 3·wx·wz)
toffoli/and = 0                 ancilla = 0 (uncontrolled), 1 (controlled: wx ANDs)
```

This is the reference circuit for a leaf that adds no qubits: Q = 0, and its whole cost
is rotations.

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

**Q: every site holds its leaf.**  Each PhaseProduct site charges its min-T leaf's
`(wx+wz)+2·max` plus 2 (n = 8: load 44, subtract 45, site3 34, unload 45), so the
comparator's `Q_live` is the registers plus the deciding site's leaf plus 2:

| n | registers | floor (registers + `wx+wz` of the worst site) | registers + min-T circuit | binary `Q_live` |
|---|---|---|---|---|
| 4 | 14 | 27 | 41 | **43** |
| 6 | 18 | 35 | 53 | **55** |
| 8 | 22 | 43 | 65 | **67** |
| 12 | 30 | 59 | 89 | **91** |

The deciding site at these sizes is `subtract`, PP(n+3, n+2).

**Fourier sites** (`qft`, `scaled_qft`, `zw = 0`) are priced at or above a banded QFT
of the same width with the AND-ancilla trick (e.g. w = 10: 1872 T against 188), so each
covers a real circuit, and each site's `phase_extra` covers the one reusable AND target.

**`hrs_shell`** (role `own`): 2 Toffoli + `gradients·(w−3)` gradient rotations, charged
`4·2 + 2` T and 1 qubit.  The gradient rotations act on wires that are already live, and
one clean ancilla covers the in-place Toffolis (Jones' 4-T construction).

---

## 5. quotient_stream round

`oracle/sim/quotient.py` re-implements ForShor's `Shor.AF.Quotient` from the
specification and the Lean *statements* (`Ops/Census/Statement.lean`).  Steps 3 and 4
reproduce `step3Spec` / `step4Spec` **on every basis state** for d ∈ {3,4,5}, m ∈ {2,3,4}
with d ≤ m+2 and every odd modulus in range, with `valid`, `greater` and the index
register returned clean; measured Toffoli counts equal the independently derived census
in every cell; and the modulus-free bounds reproduce the Lean 2048 numerals exactly
(`step3UB 2049 = 178 276`, `step4UB 2049 2347 = 836 740 653`, `indexWidth 2347 = 12`).

The binary prices the `own` row at `4·(step3UB + step4UB)` with peak
`2 + indexWidth(work)` — the construction's own numbers — and drops the Step-4 product
pair that the quotient stream replaces.  The compose checks confirm both at n = 8 and
n = 16.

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

**Counts against the price.**  In a banded QFT the `w−1` distance-1 pairs are
controlled-Z and the `w−2` distance-2 pairs controlled-S — both Clifford.  The binary's
`rotations` is exactly `pairs − (w−1) − (w−2)`, i.e. exactly the non-Clifford pairs:
**exact**.  Its `base_T = 4·pairs + (w−2)` charges one AND for *every* pair including the
Clifford ones, so it is an **upper bound** on `4·(pairs − (w−1))`, the AND-trick cost
with one reusable ancilla.  `live_q = w + 1` matches that ancilla.

**`arithmeticCT`** is the Cooley–Tukey recursion with every twiddle realised as a
product leaf: at each split `n → (l, r)` the twiddle is a PhaseProduct of the high
`min(t, ·)` bits plus sign of each half, i.e. a leaf of `(min(t,l)+1, min(t,r)+1)`.
Its T and rotations are the sum of those leaves' (§3a closed forms), and its workspace
is the two split bits plus the widest twiddle leaf's `(wx+wz)+2·max`.  E.g. (w,t) = (6,3):
800 T, 26 rotations, `live_q` 24 = 6 + 2 + 16; (8,4): 1288 T, 38 rotations, `live_q` 30.

**`catalytic`**: `4k(2w−k−1)` T for the kicks, 0 rotations, catalyst `m`, workspace
`2k`, `k = m−1`.  Per kept pair that is 2 Toffoli, about twice a phase-gradient addition
(`b−2` Toffoli per add, Sanders et al. 2020), so the T is conservative.  The
gradient-kick identity itself is verified exactly here: adding `v` into a b-bit gradient
register multiplies the state by `exp(2πi v/2^b)` (max deviation < 1e-12 for b = 3..6,
every v).  The catalyst preparation is charged on the standalone board as in compose's
`fourier_prep`: `+1` T and `m−3` rotations, so the board reports
`4k(2w−k−1) + 1` T, `m−3` rotations, `catalyst_q = m` and `live_q ≥ w + m`.

**Hamming-weight phasing** (Gidney 2018; Kivlichan et al. 2020): the full-adder tree is
built and checked on every input for m = 2..8; it costs exactly `m − popcount(m)` ANDs
and produces `⌈log2(m+1)⌉` weight bits, holding the carries live.  The `hwp` leaf's
whole site (`sim/hwp.py`) is built too: per antidiagonal chunk of `m` cells it computes
the `m` cells (`m` ANDs), the tree, one rotation per weight bit, then undoes all of it,
run on every operand value for small `(lx, lz)` with the phase and clean ancillas
checked.  A measured site (`measured_uncompute: true`) undoes each AND by measurement:
`ANDs` gates, 4 T per AND.  A coherent site cannot measure and undoes each AND with a
Toffoli: `2·ANDs` gates, 8 T per AND at the board's 4 T per Toffoli.  The binary bills
both exactly that (`test_circuits_hwp.py`, against the component probe), and the
measured site's rule row `leaf.hwp.measured_uncompute` has class `wait`: priced, not
ranked until the measured kick leaf is proved in Lean.

---

## 7. Other priced components

| component | circuit and charge |
|---|---|
| `shave` / grid leaf (3·wx·wz rotations, no register) | no product register exists in that circuit; formula-consistent, not re-simulated |
| `cma` | the signed shell into the product register, then rows against the shared `W`-qubit gradient instead of rotations (`sim/cma.py`): row `(j, d)` adds `d·⌊P·2^(j−G)⌋` into `cat[max(j−G,0)..W)` with a Gidney ripple adder whose top wire is the gradient's `|−⟩`, so its last carry is a `CZ` and the row costs `max(L−2,0)` ANDs at `L = W − max(j−G,0)`. The non-adjacent form of the turn bounds the worst case by `tariffs::cma_rows(W, G)`, checked against the maximum over **every** turn at small `(W, G)`. The two- and three-operand leaves (equal widths `w = 1..3`, pairs, rectangles `(2,3,4)` and `(4,2,3)`, and a gradient with `W − 2 > 2·wz + 1`) are built and run on every basis state of the operands and of the gradient's lower `W − 1` wires, at a worst-case turn: operands restored, nothing leaked, the gradient advanced by exactly the rows' value (so the gradient *state* is restored and the phase is the leaf's), T `4·(signed shell ANDs) + 4·cma_rows(W,G)` and workspace `tariffs::cma_leaf_need = (product registers) + max(2·wz+1, W−2)` beside the disjoint gradient — all measured; a leaf above `max_leaf_bits` is the board's own triple leaf and keeps its `triple_need` (9w, the Gidney circuit's measured peak), in `tests/test_cma_width_and_run_delta.py` |
| `uniform`, catalytic-B2 | gradient width grows with δ; not simulated (needs the synthesis tables). On a grow tree it kicks every signed-product leaf rotation. On an ancilla-free walk it is that walk's `kick_form: b2u` (ForShor `KickForm.formOf .catalyticB2 = formOf .rossSelinger .uniform = .b2u`): on the PhaseProduct walk the plain walk spends three rotations on each controlled phase (`3·CP`), the kick form the same phases with one kick per pair parity and one per qubit's merged phase (`CP + LIN`); on the PhaseTripleProduct walk see the kick-form row below. Merging rotations on a wire is exact, so the two emissions are the same diagonal unitary; checked phase by phase on every basis state in `tests/test_circuits_kick_form.py` |
| ancilla-free kick forms (`b2u`, `b2r`) | catalyst sized at the run's δ: rounding `π·sites/2^W ≤ δ/4`, preparation rotations sharing δ/4 (`1/400` each at δ = 1e-2) |
| catalytic phase step on the ancilla-free full run | that step's products become AF-B2r register kicks at its `max_leaf_bits` (automatic threshold when absent) on the run's one gradient; every other part keeps the run's form (plain, or B2u read on the B2r gradient), so exactly that step's rotations leave the synthesis count. The step's ceiling bounds the gradient's rounding claim, and the claim, the preparation and the surviving rotations close at δ/2 |
| catalytic B2 on an ancilla-free run | the B2u kick form at every tap site, the circuit the uniform leaf selects there: on the PhaseProduct and PhaseTripleProduct boards the walk's own kick, on the full board the J5 run's and the HRS-PP-hybrid's |
| kick forms on the ancilla-free PhaseTripleProduct | the phase is `a·X·Y·Z`, so the walk reaches the pairwise identity two ways (ForShor `PTPKick`): the leaf turns each bit pair into its parity with a CNOT and kicks it against `Z`, then kicks the `X × Z` and `Y × Z` grids; every slice is a pairwise product under an overflow bit `c`, carried by the `and` form, `t = c ∧ b` on one clean transient, two Toffolis per block (`kick_ands`, 8 T). Both are `a·X·Y·Z` on every basis state of small signed and unsigned registers, every wire and the transient restored, with the binary's census law (`tests/test_circuits_kick_form_triple.py`). The transient is a fresh qubit on the PTP board: `Q = 3n + 1 + catalyst + carries` under every kick form (ForShor `ptpKick_peak`; at n = 2048 on the k = 2 band, ForShor's `ptpCensus` gives the binary's 224,613,504 sites, 7,820,916 `and` blocks and Q 6217) |
| adaptive B3 | one repeat-until-success probe per phase site against the pinned word atlas: expected T `114001/100` per site (rounded up once), one probe qubit measured and reset, certified loss `1/225000000000` per site. Grow trees probe every signed-product leaf rotation; ancilla-free product walks every kick site. On the full board's ancilla-free run the primitive kicks no scope (ForShor `KScopes.ofDecl false`): the run is the plain walk with the design's own forms. The sites' union bound must fit δ/2, so at most `⌊225000000000·δ/2⌋` sites; above it no circuit from this atlas meets the budget and the refusal states, in its own sentence, the design's sites, that bound and the budget it would need (`kick_sites=`, `atlas_max_sites=`, `required_ppb=`) |
| AF route parts (`shave_quotient`) | the W1 census is the construction verified in §5 |
| `split_step_compare`'s final compare | `4(split_hi+2)` T on the template's `own` row; its `split_hi+1` Gidney ANDs fall under the board's `Q_live`, the maximum over rows (n = 16: 19 against 41) |
| `mlowgate` AddScaled | the adder law's Cuccaro circuit: `2e−3` Toffoli, 1 scratch qubit (`e = W − s` when sliced) |
| template Step 3/4 adders (`own`) | the adder law on the template's `(n+1)`-bit add and four scratch-width adds: Cuccaro by default (`(2(n+1)−3) + 4(2s−3)` Toffoli, peak 3), Gidney when the modules ask (`n + 4(s−1)` ANDs, peak `s−1`); plus six scratch-width `oneQubit` negations |
| `load_free_leaf_p` | the product leaf with one site kick per product bit, charged by the package statement for the leaf form: `b` ANDs and `4b` T per site with mixed rounding, `b−2` ANDs and `4(b−2)` T with deterministic rounding (the bottom two bits are Clifford), `b` catalyst wires resident, `b−2` carries transient; the probe charges deterministic rounding. Evidence: the site kick built gate by gate in `sim/loadfree.py` from ForShor `AF.Kick.siteKickOps` measures `b−3` ANDs, `4(b−3)+2` T, `b−3` catalyst wires and `b−3` carries per site, exhaustive at `b = 4..7` on every constant, control and catalyst value and on whole PP and PTP leaves (`tests/test_load_free_leaf_circuit.py`); the charge bounds it, and the measured law is a candidate until a Lean theorem proves the built circuit's exact counts. The rounding pool is charged |

---

## 8. The component probe board

`{"board":"component","component":...}` → `{"ok":true,"toffoli":…,"and":…,
"rotations":…,"ancilla_peak":…,"circuit":"<id/citation>"}`, `T = 4·(toffoli+and)`.

The suite asserts, per component, the closed forms of §1–§3 **and** that
`ancilla_peak` is the peak of *the same* circuit whose T is returned.  The `circuit`
string names the construction, so a reader can tell which Pareto point was chosen:

| component | `circuit` |
|---|---|
| adder | `cuccaro2004-modadd`, `gidney2018-add` |
| negation | `complement+cuccaro2004-const1` (scratch), `complement+gidney2015-increment` (oneQubit) |
| product leaf | `product-leaf/cuccaro-min-q`, `product-leaf/gidney-rows-min` |
| signed leaf | `signed-shell/gidney` |
| triple leaf | `ptp-leaf/gidney` |
| Hamming-weight phasing | `hwp/gidney2018-kivlichan2020` |
| load-free leaf | `load-free-leaf/site-kick` |
