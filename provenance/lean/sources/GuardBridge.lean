import GuardCore
import TariffsBridge
import Mathlib.Tactic

/-!
# ForShor-Rust Layer-1 S5 Bridge: `guard` (`GuardBridge.lean`)

Proves FULL totality + exact bidirectional (`↔`) mathematical specifications directly over
ALL `14` Charon/Aeneas-extracted kernels in `GuardCore.lean` (`ForShor-Rust@3e03270`:
`crates/kernel/guard/src/*.rs`, `src/lib.rs` SHA-256
`0b1523e39103e80b5fb68c713df56e48d61b129288a0b9bbd5b0e279714290c8`):

**Extracted & S5-Proved `pub fn`s (`8 / 18`):**
  1. `compatible`          — exact `0..4` compatibility status partition (`WB-17a`)
  2. `identical`           — exact byte-slice equality (`↔`, `WB-17a`)
  3. `seal`                — exact `FS5\0` framing + `0#u8 ∉ input` guard + `fs5Frame_injective` (`WB-17a/b`, closes R-08)
  4. `decimal::threshold`  — exact leading-zero exclusion + `min (decVal text) 2049` saturation (`WB-17c`, closes R-09)
  5. `units::working_width`— exact `max(1, max demands)` (`WB-18`)
  6. `units::local_terms`  — exact per-node `(sides*t, sides*a, q)` delegating to `tariffs::{negation, adder}` (`WB-18`)
  7. `units::check_peak`   — overflow-free exact peak check `proposal = growth + max(scratch, max children)` (`WB-18`)
  8. `graph::rooted`       — exact parent-tree check + strong-induction reachability from root `0` (`WB-19`)

**Extracted & S5-Proved Pure Private Helpers (`6 / 6`):**
  9.  `decimal::extend`      — exact base-10/radix-256 carry step `val256 out = 10 * val256 x + digit` (`WB-17c`, R-09)
  10. `sum::add`             — exact arbitrary-precision radix-`2^32` addition `val32 out = val32 x + val32 y` (`WB-18`, R-10)
  11. `sum::equal_nat`       — exact zero-extended radix-`2^32` equality `b = true ↔ val32 x = val32 y` (`WB-18`, R-10)
  12. `layout::check_segment`— exact preorder half-open tree segment partition (`WB-19`)
  13. `cache::same_ops`      — exact operation-schedule slice equality (`↔`, `WB-20`, R-11)
  14. `cache::same_points`   — exact projective-point slice equality (`↔`, `WB-20`, R-11)

**Plus Headline Structural Theorems:**
  - `fs5Frame_injective` (closes R-08: zero-free prefix makes `FS5\0` framing collision-free!)
  - `rooted_reachable_from_zero` (every node `i < g.len` has a parent path to root `0`)
  - `guard_strict_width_reconciles_unique` (closes R-10: strict width decrease along edges implies
    any two solutions to the `val32` local reconciliation recurrence agree identically at every node
    and equal `unfoldedSum g units i`!)

**Honest Pinned-Aeneas `ab0f217` Boundary (`10 / 18` `pub fn`s remain Verus `S4`, 69 checks, 0 errors):**
  - `matches`, `decimal::point`, `sum::reconciles`, `sum::borrow_bill`, `sum::slice_triplet`,
    `cache::Certificate::authorizes`: call `alloc::vec::Vec::as_slice` (absent from pinned Aeneas
    `ab0f217` `ExtractBuiltinLean.ml`; emits `axiom alloc.vec.Vec.as_slice`).
  - `graph::graph_valid`: Aeneas `ab0f217` emits untyped `core.option.Option.is_none none` in
    `graph::selected` (`src/graph.rs:65`) and `graph::node_valid` (`src/graph.rs:142`), rejected by
    Lean 4 v4.36.0 (`don't know how to synthesize implicit argument T`); non-optimized MIR fails
    earlier at `PrePasses.ml:607`.
  - `layout::layout_valid`: hits `PrePasses.ml:607`/`670` (early returns across 2 sequential loops)
    and transitive `layout::check_order` hits `InterpExpansion.ml:293` (`Not allowed to expand
    enumerations with several variants`).
  - `cache::Certificate::new`: calls `Vec::as_slice` + `wide_check::certify` (blocked in Wave A).
  - `accept::accept`: calls `Vec::as_slice` + `Certificate::authorizes` + `graph_valid` + `layout_valid`.
  None of these 10 functions are promoted to `S5` or hand-patched.

Compiled with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`,
`[propext, Classical.choice, Quot.sound]` ONLY.
-/

open Aeneas Aeneas.Std Result ControlFlow guard_core
open ForShor2.TariffsBridge (cuccaroModAddToffoli negateToffoliGates onequbitUnits)

namespace ForShor2.GuardBridge

private theorem wp_to_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r := by
  cases m using Result.cases with
  | ret x =>
    rw [WP.spec_ok] at h
    exact ⟨x, rfl, h⟩
  | vis => simp at h
  | div => simp at h

private theorem u64_max_val : U64.max = 2 ^ 64 - 1 := by scalar_tac
private theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by scalar_tac
private theorem u16_max_val : U16.max = 2 ^ 16 - 1 := by scalar_tac
private theorem usize_max_ge_u32 : 4294967295 ≤ Usize.max := Usize.cMax_bound_concrete.1

private theorem u64_sat_sub_val (x y : Std.U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  change (BitVec.ofNat 64 (x.val - y.val)).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_sat_sub_val (x y : Std.U32) :
    (core.num.U32.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 32 := by scalar_tac
  change (BitVec.ofNat 32 (x.val - y.val)).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

-- ============================================================================
-- 0. Mathematical Specifications
-- ============================================================================

/-- Canonical `FS5\0` framing (`guard/src/lib.rs:58-60`). -/
def fs5Frame (input reply : List Std.U8) : List Std.U8 :=
  [70#u8, 83#u8, 53#u8, 0#u8] ++ input ++ [0#u8] ++ reply

/-- Little-endian radix-256 natural value (`guard/src/decimal.rs:7-18`). -/
def val256 (bytes : List Std.U8) : ℕ :=
  bytes.foldr (fun b acc => b.val + 256 * acc) 0

/-- Big-endian ASCII decimal value (`guard/src/decimal.rs:82-87`). -/
def decVal (bytes : List Std.U8) : ℕ :=
  bytes.foldl (fun acc b => 10 * acc + (b.val - 48)) 0

/-- Little-endian radix-`2^32` natural value (`guard/src/sum.rs:7-23`). -/
def val32 (limbs : List Std.U32) : ℕ :=
  limbs.foldr (fun d acc => d.val + 2 ^ 32 * acc) 0

/-- Zero-extended `u32` limb lookup at position `i`. -/
def limb32At (limbs : List Std.U32) (i : ℕ) : ℕ :=
  if h : i < limbs.length then (limbs[i]'h).val else 0

/-- Little-endian radix-`2^32` prefix value over `[0, n)` (`guard/src/sum.rs:14-21`). -/
def prefix32 (limbs : List Std.U32) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefix32 limbs n + limb32At limbs n * (2 ^ 32) ^ n

/-- Zero-extended `u8` byte lookup at position `i`. -/
def byteAt (bytes : List Std.U8) (i : ℕ) : ℕ :=
  if h : i < bytes.length then (bytes[i]'h).val else 0

/-- Little-endian radix-256 prefix value over `[0, n)`. -/
def prefix256 (bytes : List Std.U8) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefix256 bytes n + byteAt bytes n * 256 ^ n

private theorem val256_append_singleton (l : List Std.U8) (b : Std.U8) :
    val256 (l ++ [b]) = val256 l + b.val * 256 ^ l.length := by
  induction l with
  | nil => simp [val256]
  | cons x xs ih =>
    simp only [val256, List.cons_append, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    rw [ih]; ring

private theorem prefix256_eq_val256 (l : List Std.U8) :
    prefix256 l l.length = val256 l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, prefix256, val256_append_singleton]
    have hpre : ∀ k, k ≤ xs.length → prefix256 (xs ++ [x]) k = prefix256 xs k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ihm =>
        simp only [prefix256]
        rw [ihm (by omega)]
        congr 2
        unfold byteAt
        rw [dite_eq_left (by simp; omega), dite_eq_left (by omega)]
        simp [List.getElem_append_left (by omega : m < xs.length)]
    have hlast : byteAt (xs ++ [x]) xs.length = x.val := by
      unfold byteAt
      rw [dite_eq_left (by simp)]
      simp
    rw [hpre xs.length (le_refl _), ih, hlast]

private theorem val32_append_singleton (l : List Std.U32) (d : Std.U32) :
    val32 (l ++ [d]) = val32 l + d.val * (2 ^ 32) ^ l.length := by
  induction l with
  | nil => simp [val32]
  | cons x xs ih =>
    simp only [val32, List.cons_append, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    rw [ih]; ring

private theorem prefix32_eq_val32 (l : List Std.U32) :
    prefix32 l l.length = val32 l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, prefix32, val32_append_singleton]
    have hpre : ∀ k, k ≤ xs.length → prefix32 (xs ++ [x]) k = prefix32 xs k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ihm =>
        simp only [prefix32]
        rw [ihm (by omega)]
        congr 2
        unfold limb32At
        rw [dite_eq_left (by simp; omega), dite_eq_left (by omega)]
        simp [List.getElem_append_left (by omega : m < xs.length)]
    have hlast : limb32At (xs ++ [x]) xs.length = x.val := by
      unfold limb32At
      rw [dite_eq_left (by simp)]
      simp
    rw [hpre xs.length (le_refl _), ih, hlast]

private theorem prefix32_zero_extend (l : List Std.U32) (n : ℕ) (hn : l.length ≤ n) :
    prefix32 l n = val32 l := by
  induction n with
  | zero =>
    have h0 : l.length = 0 := by omega
    rw [← h0, prefix32_eq_val32]
  | succ k ih =>
    by_cases hle : l.length ≤ k
    · rw [prefix32, ih hle]
      have hz : limb32At l k = 0 := by unfold limb32At; exact dite_eq_right (by omega)
      rw [hz, zero_mul, add_zero]
    · have heq : l.length = k + 1 := by omega
      rw [← heq, prefix32_eq_val32]

private theorem prefix32_lt_radix (l : List Std.U32) (n : ℕ) :
    prefix32 l n < (2 ^ 32) ^ n := by
  induction n with
  | zero => simp [prefix32]
  | succ k ih =>
    rw [prefix32]
    have hd : limb32At l k < 2 ^ 32 := by
      unfold limb32At
      split_ifs with h
      · have : (l[k]'h).val ≤ U32.max := by scalar_tac
        have := u32_max_val; omega
      · omega
    set B : ℕ := 2 ^ 32
    have hpow : B ^ (k + 1) = B * B ^ k := by rw [Nat.pow_succ, mul_comm]
    have hmul : (limb32At l k + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    rw [hpow]
    omega

private theorem prefix32_eq_iff_limbs (x y : List Std.U32) (n : ℕ) :
    prefix32 x n = prefix32 y n ↔ ∀ j, j < n → limb32At x j = limb32At y j := by
  induction n with
  | zero => simp [prefix32]
  | succ k ih =>
    rw [prefix32, prefix32]
    have hxlt := prefix32_lt_radix x k
    have hylt := prefix32_lt_radix y k
    have hpow : 0 < (2 ^ 32) ^ k := by positivity
    constructor
    · intro heq
      have htop : limb32At x k = limb32At y k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have hlo : prefix32 x k = prefix32 y k := by rw [htop] at heq; omega
      intro j hj
      by_cases hjk : j < k
      · exact ih.mp hlo j hjk
      · have : j = k := by omega
        subst this; exact htop
    · intro hall
      rw [ih.mpr (fun j hj => hall j (by omega)), hall k (by omega)]

-- ============================================================================
-- 1. `guard::compatible` (`WB-17a`)
-- ============================================================================

/-- **WB-17a₁ (`guard::compatible`):** Exact `0..4` mode compatibility status partition. -/
theorem s5_guard_compatible_spec
    (exact triple tree scratch sliced shave : Bool) :
    ∃ st : Std.U8,
      guard_core.compatible exact triple tree scratch sliced shave = ok st ∧
      st.val ≤ 4 ∧
      (st.val = 0 ↔ exact = true ∧ ¬(triple ∧ tree) ∧ ¬(scratch ∧ sliced) ∧ ¬(shave ∧ (scratch ∨ sliced))) ∧
      (st.val = 1 ↔ exact = false) ∧
      (st.val = 2 ↔ exact = true ∧ triple = true ∧ tree = true) ∧
      (st.val = 3 ↔ exact = true ∧ ¬(triple ∧ tree) ∧ scratch = true ∧ sliced = true) :=
  wp_to_exists (by
    unfold guard_core.compatible
    cases exact <;> cases triple <;> cases tree <;> cases scratch <;> cases sliced <;> cases shave <;>
      simp [WP.spec_ok])

-- ============================================================================
-- 2. `guard::identical` (`WB-17a`)
-- ============================================================================

private theorem identical_loop_wp
    (left right : Slice Std.U8) (i : Std.Usize)
    (hlen : left.val.length = right.val.length)
    (hi : i.val ≤ left.val.length)
    (hprev : ∀ j (hj : j < i.val), left.val[j]'(by omega) = right.val[j]'(by omega)) :
    identical_loop left right i ⦃ b => b = true ↔ left.val = right.val ⦄ := by
  unfold identical_loop
  rw [loop]
  by_cases hlt : i < Slice.len left
  · have hilt : i.val < left.val.length := by scalar_tac
    have hbody : identical_loop.body left right i ⦃ cf =>
        (cf = done false ∧ left.val[i.val]'hilt ≠ right.val[i.val]'(by omega)) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧ left.val[i.val]'hilt = right.val[i.val]'(by omega)) ⦄ := by
      unfold identical_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec left i hilt); intro a ha
      apply WP.spec_bind (Slice.index_usize_spec right i (by rw [Slice.length]; omega)); intro b hb
      by_cases hne : a != b
      · rw [ite_eq_left hne, WP.spec_ok]
        have hne' : a ≠ b := by
          intro heq; subst heq; simp at hne
        left; exact ⟨rfl, by rw [← ha, ← hb]; exact hne'⟩
      · rw [ite_eq_right hne]
        have heq : a = b := by
          by_contra hne'
          have : (a != b) = true := bne_iff_ne.mpr hne'
          exact hne this
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        have hlen_le : left.val.length ≤ Usize.max := by scalar_tac
        apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
        rw [WP.spec_ok]
        right; exact ⟨i1, rfl, by omega, by rw [← ha, ← hb]; exact heq⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hne⟩ | ⟨i1, rfl, hi1_val, heq⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hlist => False.elim (hne (by simp [hlist]))⟩
    · have hprev1 : ∀ j (hj : j < i1.val), left.val[j]'(by omega) = right.val[j]'(by omega) := by
        intro j hj
        by_cases hji : j < i.val
        · exact hprev j hji
        · have : j = i.val := by omega
          subst this; exact heq
      have hdec : left.val.length - i1.val < left.val.length - i.val := by omega
      have ih := identical_loop_wp left right i1 hlen (by omega) hprev1
      unfold identical_loop at ih
      exact ih
  · have hieq : i.val = left.val.length := by scalar_tac
    have hdone : identical_loop.body left right i = ok (done true) := by
      unfold identical_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    exact List.ext_getElem hlen (fun j hj1 _ => hprev j (by omega))
termination_by left.val.length - i.val

/-- **WB-17a₂ (`guard::identical`):** Exact bidirectional slice equality (`↔`). -/
theorem s5_guard_identical_iff (left right : Slice Std.U8) :
    ∃ eqb : Bool,
      guard_core.identical left right = ok eqb ∧
      (eqb = true ↔ left.val = right.val) :=
  wp_to_exists (by
    unfold guard_core.identical
    by_cases hne : Slice.len left != Slice.len right
    · rw [ite_eq_left hne, WP.spec_ok]
      have hlen_ne : left.val.length ≠ right.val.length := by scalar_tac
      exact ⟨by simp, fun h => False.elim (hlen_ne (congrArg List.length h))⟩
    · rw [ite_eq_right hne]
      have hlen_eq : left.val.length = right.val.length := by scalar_tac
      have h0 : (0#usize : Std.Usize).val = 0 := by decide
      exact identical_loop_wp left right 0#usize hlen_eq (by omega) (fun j hj => by omega))

-- ============================================================================
-- 3. `guard::seal` + `fs5Frame_injective` (`WB-17a/b`, closes Refuter R-08)
-- ============================================================================

private theorem seal_reply_loop_wp
    (reply : Slice Std.U8) (prefixBytes : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (j : Std.Usize)
    (hj : j.val ≤ reply.val.length)
    (hcap : prefixBytes.length + reply.val.length ≤ 134217728)
    (hout : out.val = prefixBytes ++ reply.val.take j.val) :
    seal_loop0_loop0 reply out j ⦃ res => res.val = prefixBytes ++ reply.val ⦄ := by
  unfold seal_loop0_loop0
  rw [loop]
  dsimp only
  by_cases hlt : j < Slice.len reply
  · have hjlt : j.val < reply.val.length := by scalar_tac
    have hus := usize_max_ge_u32
    have hbody : seal_loop0_loop0.body reply out j ⦃ cf =>
        ∃ out1 j1, cf = cont (out1, j1) ∧ j1.val = j.val + 1 ∧
          out1.val = prefixBytes ++ reply.val.take j1.val ⦄ := by
      unfold seal_loop0_loop0.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec reply j hjlt); intro b hb
      have hout_len : out.val.length < Usize.max := by
        rw [hout, List.length_append, List.length_take]; omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec out b hout_len); intro out1 hout1
      have h1u : (1#usize : Std.Usize).val = 1 := by decide
      apply WP.spec_bind (Usize.add_spec (by omega)); intro j1 hj1
      rw [WP.spec_ok]
      have hj1_val : j1.val = j.val + 1 := by omega
      refine ⟨out1, j1, rfl, hj1_val, ?_⟩
      rw [hout1, hout, List.append_assoc, hj1_val, List.take_succ_eq_append_getElem hjlt, hb]
    apply WP.spec_bind hbody; intro cf ⟨out1, j1, hcf, hj1_val, hout1⟩
    subst hcf
    have hdec : reply.val.length - j1.val < reply.val.length - j.val := by omega
    have ih := seal_reply_loop_wp reply prefixBytes out1 j1 (by omega) hcap hout1
    unfold seal_loop0_loop0 at ih
    exact ih
  · have hjeq : j.val = reply.val.length := by scalar_tac
    have hdone : seal_loop0_loop0.body reply out j = ok (done out) := by
      unfold seal_loop0_loop0.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok, hout, hjeq, List.take_length]
termination_by reply.val.length - j.val

private theorem seal_input_loop_wp
    (input reply : Slice Std.U8) (out : alloc.vec.Vec Std.U8) (i : Std.Usize)
    (hi : i.val ≤ input.val.length)
    (hcap : input.val.length + reply.val.length + 5 ≤ 134217728)
    (hout : out.val = [70#u8, 83#u8, 53#u8, 0#u8] ++ input.val.take i.val)
    (hno0 : ∀ k (hk : k < i.val), input.val[k]'(by omega) ≠ 0#u8) :
    seal_loop0 input reply out i ⦃ res =>
      (res.isSome ↔ 0#u8 ∉ input.val) ∧
      (∀ v, res = some v → v.val = fs5Frame input.val reply.val) ⦄ := by
  unfold seal_loop0
  rw [loop]
  have hus := usize_max_ge_u32
  by_cases hlt : i < Slice.len input
  · have hilt : i.val < input.val.length := by scalar_tac
    have hbody : seal_loop0.body input reply out i ⦃ cf =>
        (cf = done none ∧ input.val[i.val]'hilt = 0#u8) ∨
        (∃ out1 i1, cf = cont (out1, i1) ∧ i1.val = i.val + 1 ∧
          out1.val = [70#u8, 83#u8, 53#u8, 0#u8] ++ input.val.take i1.val ∧
          input.val[i.val]'hilt ≠ 0#u8) ⦄ := by
      unfold seal_loop0.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec input i hilt); intro b hb
      by_cases hb0 : b = 0#u8
      · rw [ite_eq_left hb0, WP.spec_ok]
        left; exact ⟨rfl, by rw [← hb, hb0]⟩
      · rw [ite_eq_right hb0]
        have hout_len : out.val.length < Usize.max := by
          rw [hout, List.length_append, List.length_take]; simp; omega
        apply WP.spec_bind (alloc.vec.Vec.push_spec out b hout_len); intro out1 hout1
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
        rw [WP.spec_ok]
        have hi1_val : i1.val = i.val + 1 := by omega
        right
        refine ⟨out1, i1, rfl, hi1_val, ?_, by rw [← hb]; exact hb0⟩
        rw [hout1, hout, List.append_assoc, hi1_val, List.take_succ_eq_append_getElem hilt, hb]
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hzero⟩ | ⟨out1, i1, rfl, hi1_val, hout1, hnz⟩
    · rw [WP.spec_ok]
      refine ⟨⟨by simp, fun hnot => False.elim (hnot ?_)⟩, by simp⟩
      rw [← hzero]; exact List.getElem_mem hilt
    · have hno0' : ∀ k (hk : k < i1.val), input.val[k]'(by omega) ≠ 0#u8 := by
        intro k hk
        by_cases hki : k < i.val
        · exact hno0 k hki
        · have : k = i.val := by omega
          subst this; exact hnz
      have hdec : input.val.length - i1.val < input.val.length - i.val := by omega
      have ih := seal_input_loop_wp input reply out1 i1 (by omega) hcap hout1 hno0'
      unfold seal_loop0 at ih
      exact ih
  · have hieq : i.val = input.val.length := by scalar_tac
    have hbody_done : seal_loop0.body input reply out i ⦃ cf =>
        ∃ v, cf = done (some v) ∧ v.val = fs5Frame input.val reply.val ⦄ := by
      unfold seal_loop0.body
      rw [ite_eq_right hlt]
      have hout_len : out.val.length < Usize.max := by
        rw [hout, List.length_append, List.length_take]; simp; omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec out 0#u8 hout_len); intro out1 hout1
      have h0u : (0#usize : Std.Usize).val = 0 := by decide
      have hpre_eq : out1.val = ([70#u8, 83#u8, 53#u8, 0#u8] ++ input.val ++ [0#u8]) ++ reply.val.take 0 := by
        rw [hout1, hout, hieq, List.take_length]; simp
      have hcap' : ([70#u8, 83#u8, 53#u8, 0#u8] ++ input.val ++ [0#u8]).length + reply.val.length ≤ 134217728 := by
        simp; omega
      apply WP.spec_bind (seal_reply_loop_wp reply ([70#u8, 83#u8, 53#u8, 0#u8] ++ input.val ++ [0#u8])
        out1 0#usize (by omega) hcap' (by rw [h0u]; exact hpre_eq))
      intro out2 hout2
      rw [WP.spec_ok]
      exact ⟨out2, rfl, hout2⟩
    apply WP.spec_bind hbody_done; intro cf ⟨v, hcf, hv⟩
    subst hcf
    rw [WP.spec_ok]
    have hnot0 : 0#u8 ∉ input.val := by
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨k, hk, hkeq⟩
      exact hno0 k (by omega) hkeq
    refine ⟨⟨fun _ => hnot0, fun _ => rfl⟩, fun w hw => ?_⟩
    cases hw; exact hv
termination_by input.val.length - i.val

/-- **WB-17a₃ (`guard::seal`, closes Refuter R-08):**
Totality + exact bidirectional framing specification with `0#u8 ∉ input.val`. -/
theorem s5_guard_seal_spec (input reply : Slice Std.U8) :
    ∃ out : Option (alloc.vec.Vec Std.U8),
      guard_core.«seal» input reply = ok out ∧
      (out.isSome ↔ input.val.length + reply.val.length + 5 ≤ 134217728 ∧ 0#u8 ∉ input.val) ∧
      (∀ v, out = some v → v.val = fs5Frame input.val reply.val) :=
  wp_to_exists (by
    unfold guard_core.«seal»
    have hus := usize_max_ge_u32
    have h134 : (134217723#usize : Std.Usize).val = 134217723 := by scalar_tac
    by_cases h1 : Slice.len input > 134217723#usize
    · rw [ite_eq_left h1, WP.spec_ok]
      have : 134217723 < input.val.length := by
        have : (134217723#usize : Std.Usize).val < (Slice.len input).val := by scalar_tac
        have hlen : (Slice.len input).val = input.val.length := by scalar_tac
        omega
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right h1]
      have hin_le : input.val.length ≤ 134217723 := by
        have : (Slice.len input).val ≤ (134217723#usize : Std.Usize).val := by scalar_tac
        have hlen : (Slice.len input).val = input.val.length := by scalar_tac
        omega
      have hlen_in : (Slice.len input).val = input.val.length := by scalar_tac
      apply WP.spec_bind (Usize.sub_spec (by omega)); intro rem hrem
      by_cases h2 : Slice.len reply > rem
      · rw [ite_eq_left h2, WP.spec_ok]
        have : rem.val < reply.val.length := by
          have : rem.val < (Slice.len reply).val := by scalar_tac
          have hlen_r : (Slice.len reply).val = reply.val.length := by scalar_tac
          omega
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right h2]
        have hrep_le : reply.val.length ≤ 134217723 - input.val.length := by
          have : (Slice.len reply).val ≤ rem.val := by scalar_tac
          have hlen_r : (Slice.len reply).val = reply.val.length := by scalar_tac
          omega
        have hcap : input.val.length + reply.val.length + 5 ≤ 134217728 := by omega
        have hnew : (alloc.vec.Vec.new Std.U8).val = [] := rfl
        apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U8) 70#u8 (by simp [hnew]; omega)); intro o0 ho0
        apply WP.spec_bind (alloc.vec.Vec.push_spec o0 83#u8 (by simp [ho0, hnew]; omega)); intro o1 ho1
        apply WP.spec_bind (alloc.vec.Vec.push_spec o1 53#u8 (by simp [ho1, ho0, hnew]; omega)); intro o2 ho2
        apply WP.spec_bind (alloc.vec.Vec.push_spec o2 0#u8 (by simp [ho2, ho1, ho0, hnew]; omega)); intro o3 ho3
        have ho3_val : o3.val = [70#u8, 83#u8, 53#u8, 0#u8] ++ input.val.take 0 := by
          simp [ho3, ho2, ho1, ho0, hnew]
        have h0u : (0#usize : Std.Usize).val = 0 := by decide
        refine WP.spec_mono (seal_input_loop_wp input reply o3 0#usize (by omega) hcap
          (by rw [h0u]; exact ho3_val) (fun k hk => by omega)) fun res ⟨hiff, hval⟩ => ?_
        exact ⟨⟨fun hs => ⟨hcap, hiff.mp hs⟩, fun ⟨_, hn0⟩ => hiff.mpr hn0⟩, hval⟩)

/-- **WB-17b (Closes Refuter R-08):** Zero-free `input` guarantees `FS5\0` framing is injective! -/
theorem fs5Frame_injective {in1 in2 rep1 rep2 : List Std.U8}
    (h1 : 0#u8 ∉ in1) (h2 : 0#u8 ∉ in2)
    (heq : fs5Frame in1 rep1 = fs5Frame in2 rep2) :
    in1 = in2 ∧ rep1 = rep2 := by
  unfold fs5Frame at heq
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
  have haux : ∀ (a b c d : List Std.U8), 0#u8 ∉ a → 0#u8 ∉ b →
      a ++ (0#u8 :: c) = b ++ (0#u8 :: d) → a = b ∧ c = d := by
    intro a
    induction a with
    | nil =>
      intro b c d _ hb h
      cases b with
      | nil => simpa using h
      | cons x xs =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact False.elim (hb (by rw [← h.1]; simp))
    | cons x xs ih =>
      intro b c d ha hb h
      cases b with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact False.elim (ha (by rw [h.1]; simp))
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨hxy, htail⟩ := h
        have ha' : 0#u8 ∉ xs := fun hm => ha (List.mem_cons_of_mem x hm)
        have hb' : 0#u8 ∉ ys := fun hm => hb (List.mem_cons_of_mem y hm)
        obtain ⟨hxs, hcd⟩ := ih ys c d ha' hb' htail
        exact ⟨by rw [hxy, hxs], hcd⟩
  exact haux in1 in2 rep1 rep2 h1 h2 heq

-- ============================================================================
-- 4. `guard::decimal::extend` & `guard::decimal::threshold` (`WB-17c`, R-09)
-- ============================================================================

private theorem extend_loop_wp
    (x : Slice Std.U8) (digit : Std.U8) (out : alloc.vec.Vec Std.U8) (carry : Std.U16) (i : Std.Usize)
    (hxlen : x.val.length ≤ 128)
    (hdig : digit.val < 10)
    (hi : i.val ≤ x.val.length)
    (hout_len : out.val.length = i.val)
    (hcarry : carry.val < 10)
    (hinv : val256 out.val + carry.val * 256 ^ i.val = 10 * prefix256 x.val i.val + digit.val) :
    decimal.extend_loop x out carry i ⦃ res =>
      res.1.val.length = x.val.length ∧ res.2.val < 10 ∧
      val256 res.1.val + res.2.val * 256 ^ x.val.length = 10 * val256 x.val + digit.val ⦄ := by
  unfold decimal.extend_loop
  rw [loop]
  dsimp only
  have hu16 := u16_max_val
  have hus := usize_max_ge_u32
  by_cases hlt : i < Slice.len x
  · have hilt : i.val < x.val.length := by scalar_tac
    have hbody : decimal.extend_loop.body x out carry i ⦃ cf =>
        ∃ out1 c1 i1, cf = cont (out1, c1, i1) ∧ i1.val = i.val + 1 ∧
          out1.val.length = i1.val ∧ c1.val < 10 ∧
          val256 out1.val + c1.val * 256 ^ i1.val = 10 * prefix256 x.val i1.val + digit.val ⦄ := by
      unfold decimal.extend_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec x i hilt); intro xi hxi
      simp only [lift, bind_ok]
      have hxicast : (UScalar.cast .U16 xi).val = xi.val := by scalar_tac
      have hxi_le : xi.val ≤ 255 := by scalar_tac
      have h10 : (10#u16 : Std.U16).val = 10 := by decide
      have h256 : (256#u16 : Std.U16).val = 256 := by decide
      have h256_nz : (256#u16 : Std.U16).val ≠ 0 := by decide
      apply WP.spec_bind (U16.mul_spec (by rw [h10, hxicast]; omega)); intro i4 hi4
      apply WP.spec_bind (U16.add_spec (by rw [hi4, h10, hxicast]; omega)); intro v hv
      have hv_eq : v.val = 10 * xi.val + carry.val := by rw [hv, hi4, h10, hxicast]
      apply WP.spec_bind (U16.rem_spec v h256_nz); intro rem hrem
      have hrem_lt : rem.val < 256 := by rw [hrem, h256]; exact Nat.mod_lt _ (by omega)
      have hlow_cast : (UScalar.cast .U8 rem).val = rem.val := by
        have h := UScalar.cast_inBounds_spec .U8 rem (by scalar_tac)
        simpa [lift, WP.spec_ok] using h
      apply WP.spec_bind (U16.div_spec v h256_nz); intro high hhigh
      have hhigh_lt : high.val < 10 := by rw [hhigh, h256, hv_eq]; omega
      have hdivmod : rem.val + 256 * high.val = 10 * xi.val + carry.val := by
        rw [hrem, hhigh, h256, ← hv_eq]
        have := Nat.div_add_mod v.val 256
        omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec out (UScalar.cast .U8 rem) (by omega)); intro out1 hout1
      have h1u : (1#usize : Std.Usize).val = 1 := by decide
      apply WP.spec_bind (Usize.add_spec (by omega)); intro i6 hi6
      rw [WP.spec_ok]
      have hi6_val : i6.val = i.val + 1 := by omega
      have hout1_len : out1.val.length = i6.val := by rw [hout1, List.length_append]; simp [hout_len, hi6_val]
      refine ⟨out1, high, i6, rfl, hi6_val, hout1_len, hhigh_lt, ?_⟩
      rw [hout1, val256_append_singleton, hout_len, hlow_cast, hi6_val, prefix256, pow_succ]
      have hbyte : byteAt x.val i.val = xi.val := by
        unfold byteAt; rw [dite_eq_left hilt, hxi]
      rw [hbyte]
      have hmul := congrArg (· * 256 ^ i.val) hdivmod
      linarith
    apply WP.spec_bind hbody; intro cf ⟨out1, c1, i1, hcf, hi1_val, hout1_len, hc1, hinv1⟩
    subst hcf
    have hdec : x.val.length - i1.val < x.val.length - i.val := by omega
    have ih := extend_loop_wp x digit out1 c1 i1 hxlen hdig (by omega) hout1_len hc1 hinv1
    unfold decimal.extend_loop at ih
    exact ih
  · have hieq : i.val = x.val.length := by scalar_tac
    have hdone : decimal.extend_loop.body x out carry i = ok (done (out, carry)) := by
      unfold decimal.extend_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    dsimp only
    rw [hieq, prefix256_eq_val256] at hinv
    exact ⟨by omega, hcarry, hinv⟩
termination_by x.val.length - i.val

/-- **WB-17c₁ (`guard::decimal::extend`, pure helper supporting R-09):**
Exact base-10 to little-endian radix-256 carry extension (`val256 out = 10 * val256 x + digit`). -/
theorem s5_guard_decimal_extend_spec (x : Slice Std.U8) (digit : Std.U8)
    (hxlen : x.val.length ≤ 128) (hdig : digit.val < 10) :
    ∃ out : alloc.vec.Vec Std.U8,
      guard_core.decimal.extend x digit = ok out ∧
      out.val.length ≤ x.val.length + 1 ∧
      val256 out.val = 10 * val256 x.val + digit.val :=
  wp_to_exists (by
    unfold guard_core.decimal.extend
    have hus := usize_max_ge_u32
    simp only [lift, bind_ok]
    have hcast : (UScalar.cast .U16 digit).val = digit.val := by scalar_tac
    have h0u : (0#usize : Std.Usize).val = 0 := by decide
    have hnew : (alloc.vec.Vec.new Std.U8).val = [] := rfl
    apply WP.spec_bind (extend_loop_wp x digit (alloc.vec.Vec.new Std.U8) (UScalar.cast .U16 digit) 0#usize
      hxlen hdig (by omega) (by simp [hnew, h0u]) (by omega) (by simp [hnew, val256, prefix256, h0u, hcast]))
    intro res ⟨hrlen, hrc, hreq⟩
    rcases res with ⟨out, carry1⟩
    dsimp only at hrlen hrc hreq ⊢
    change (if (carry1 != 0#u16) = true then out.push (UScalar.cast .U8 carry1) else ok out) ⦃ _ ⦄
    by_cases hc0 : carry1 != 0#u16
    · rw [ite_eq_left hc0]
      have hccast : (UScalar.cast .U8 carry1).val = carry1.val := by
        have h := UScalar.cast_inBounds_spec .U8 carry1 (by scalar_tac)
        simpa [lift, WP.spec_ok] using h
      refine WP.spec_mono (alloc.vec.Vec.push_spec out (UScalar.cast .U8 carry1) (by omega)) fun out1 hout1 => ?_
      refine ⟨by rw [hout1, List.length_append]; simp; omega, ?_⟩
      rw [hout1, val256_append_singleton, hrlen, hccast, hreq]
    · rw [ite_eq_right hc0, WP.spec_ok]
      have hcz : carry1.val = 0 := by scalar_tac
      rw [hcz, zero_mul, add_zero] at hreq
      exact ⟨by omega, hreq⟩)

private theorem decVal_take_succ (l : List Std.U8) (i : ℕ) (hi : i < l.length) :
    decVal (l.take (i + 1)) = 10 * decVal (l.take i) + ((l[i]'hi).val - 48) := by
  unfold decVal
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem threshold_loop_wp_gen
    (text : Slice Std.U8) (x : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ text.val.length)
    (hx : x.val = min (decVal (text.val.take i.val)) 2049)
    (hprev : ∀ k (hk : k < i.val), 48 ≤ (text.val[k]'(by omega)).val ∧ (text.val[k]'(by omega)).val ≤ 57) :
    decimal.threshold_loop0 text x i ⦃ out =>
      (out.isSome ↔ ∀ b ∈ text.val, 48 ≤ b.val ∧ b.val ≤ 57) ∧
      (∀ t, out = some t → t.val = min (decVal text.val) 2049) ⦄ := by
  unfold decimal.threshold_loop0
  rw [loop]
  dsimp only
  have hu64 := u64_max_val
  by_cases hlt : i < Slice.len text
  · have hilt : i.val < text.val.length := by scalar_tac
    have hbody : decimal.threshold_loop0.body text x i ⦃ cf =>
        (cf = done none ∧ ¬ (48 ≤ (text.val[i.val]'hilt).val ∧ (text.val[i.val]'hilt).val ≤ 57)) ∨
        (∃ x1 i1, cf = cont (x1, i1) ∧ i1.val = i.val + 1 ∧
          48 ≤ (text.val[i.val]'hilt).val ∧ (text.val[i.val]'hilt).val ≤ 57 ∧
          x1.val = min (decVal (text.val.take i1.val)) 2049) ⦄ := by
      unfold decimal.threshold_loop0.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec text i hilt); intro ch hch
      by_cases hlo : ch < 48#u8
      · rw [ite_eq_left hlo, WP.spec_ok]
        have : ch.val < 48 := by scalar_tac
        left; exact ⟨rfl, by rw [← hch]; omega⟩
      · rw [ite_eq_right hlo]
        have hge48 : 48 ≤ ch.val := by scalar_tac
        by_cases hhi : ch > 57#u8
        · rw [ite_eq_left hhi, WP.spec_ok]
          have : 57 < ch.val := by scalar_tac
          left; exact ⟨rfl, by rw [← hch]; omega⟩
        · rw [ite_eq_right hhi]
          have hle57 : ch.val ≤ 57 := by scalar_tac
          have hx_le : x.val ≤ 2049 := by omega
          have h10 : (10#u64 : Std.U64).val = 10 := by decide
          have h48 : (48#u8 : Std.U8).val = 48 := by decide
          apply WP.spec_bind (U64.mul_spec (by rw [h10]; omega)); intro i3 hi3
          apply WP.spec_bind (U8.sub_spec (by omega)); intro i4 hi4
          simp only [lift, bind_ok]
          have hi4cast : (UScalar.cast .U64 i4).val = i4.val := by scalar_tac
          apply WP.spec_bind (U64.add_spec (by rw [hi3, h10, hi4cast, hi4.1, h48]; omega)); intro v hv
          have hv_val : v.val = 10 * x.val + (ch.val - 48) := by
            rw [hv, hi3, h10, hi4cast, hi4.1, h48]
          have hx1_wp : (if v > 2048#u64 then ok 2049#u64 else ok v) ⦃ x1 => x1.val = min v.val 2049 ⦄ := by
            by_cases hgt : v > 2048#u64
            · rw [ite_eq_left hgt, WP.spec_ok]
              have : 2048 < v.val := by scalar_tac
              have h2049 : (2049#u64 : Std.U64).val = 2049 := by decide
              omega
            · rw [ite_eq_right hgt, WP.spec_ok]
              have : v.val ≤ 2048 := by scalar_tac
              omega
          apply WP.spec_bind hx1_wp; intro x1 hx1
          have h1u : (1#usize : Std.Usize).val = 1 := by decide
          have hlen_le : text.val.length ≤ Usize.max := by scalar_tac
          apply WP.spec_bind (Usize.add_spec (by omega)); intro i6 hi6
          rw [WP.spec_ok]
          have hi6_val : i6.val = i.val + 1 := by omega
          right
          refine ⟨x1, i6, rfl, hi6_val, by rw [← hch]; exact hge48, by rw [← hch]; exact hle57, ?_⟩
          rw [hi6_val, decVal_take_succ text.val i.val hilt, ← hch, hx1, hv_val, hx]
          omega
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hbad⟩ | ⟨x1, i1, rfl, hi1_val, hge48, hle57, hx1⟩
    · rw [WP.spec_ok]
      refine ⟨⟨by simp, fun hall => False.elim (hbad (hall _ (List.getElem_mem hilt)))⟩, by simp⟩
    · have hprev1 : ∀ k (hk : k < i1.val), 48 ≤ (text.val[k]'(by omega)).val ∧ (text.val[k]'(by omega)).val ≤ 57 := by
        intro k hk
        by_cases hki : k < i.val
        · exact hprev k hki
        · have : k = i.val := by omega
          subst this; exact ⟨hge48, hle57⟩
      have hdec : text.val.length - i1.val < text.val.length - i.val := by omega
      have ih := threshold_loop_wp_gen text x1 i1 (by omega) hx1 hprev1
      unfold decimal.threshold_loop0 at ih
      exact ih
  · have hieq : i.val = text.val.length := by scalar_tac
    have hdone : decimal.threshold_loop0.body text x i = ok (done (some x)) := by
      unfold decimal.threshold_loop0.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    have hall : ∀ b ∈ text.val, 48 ≤ b.val ∧ b.val ≤ 57 := by
      intro b hb
      rw [List.mem_iff_getElem] at hb
      rcases hb with ⟨k, hk, rfl⟩
      exact hprev k (by omega)
    refine ⟨⟨fun _ => hall, fun _ => rfl⟩, fun t ht => ?_⟩
    cases ht
    rw [hx, hieq, List.take_length]
termination_by text.val.length - i.val

private theorem threshold_loop1_eq_loop0 (text : Slice Std.U8) (x : Std.U64) (i : Std.Usize) :
    decimal.threshold_loop1 text x i = decimal.threshold_loop0 text x i := rfl

/-- **WB-17c₂ (`guard::decimal::threshold`, closes Refuter R-09):**
Totality + exact bidirectional spec including leading-zero exclusion (`"00"` refused!) and
saturation at `2049`. -/
theorem s5_guard_decimal_threshold_spec (text : Slice Std.U8) :
    ∃ out : Option Std.U64,
      guard_core.decimal.threshold text = ok out ∧
      (out.isSome ↔
        0 < text.val.length ∧
        ¬(text.val[0]? = some 48#u8 ∧ 1 < text.val.length) ∧
        (∀ b ∈ text.val, 48 ≤ b.val ∧ b.val ≤ 57)) ∧
      (∀ t, out = some t → t.val = min (decVal text.val) 2049) :=
  wp_to_exists (by
    unfold guard_core.decimal.threshold
    have h0u64 : (0#u64 : Std.U64).val = 0 := by decide
    have h0u : (0#usize : Std.Usize).val = 0 := by decide
    by_cases h0 : Slice.len text = 0#usize
    · rw [ite_eq_left h0, WP.spec_ok]
      have hz : text.val.length = 0 := by scalar_tac
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right h0]
      have hpos : 0 < text.val.length := by
        have : text.val.length ≠ 0 := by scalar_tac
        omega
      by_cases hgt1 : Slice.len text > 1#usize
      · rw [ite_eq_left hgt1]
        have hlen_gt1 : 1 < text.val.length := by scalar_tac
        apply WP.spec_bind (Slice.index_usize_spec text 0#usize (by rw [Slice.length]; omega)); intro c0 hc0
        have hget0 : text.val[0]? = some c0 := by
          rw [List.getElem?_eq_getElem hpos, hc0]; simp [h0u]
        by_cases hz0 : c0 = 48#u8
        · rw [ite_eq_left hz0, WP.spec_ok]
          refine ⟨⟨by simp, fun ⟨_, hnlz, _⟩ => False.elim (hnlz ⟨by rw [hget0, hz0], hlen_gt1⟩)⟩, by simp⟩
        · rw [ite_eq_right hz0]
          refine WP.spec_mono (threshold_loop_wp_gen text 0#u64 0#usize (by omega)
            (by simp [h0u64, h0u, decVal]) (fun k hk => by omega)) fun out ⟨hiff, hval⟩ => ?_
          refine ⟨⟨fun hs => ⟨hpos, ?_, hiff.mp hs⟩, fun ⟨_, _, hd⟩ => hiff.mpr hd⟩, hval⟩
          rintro ⟨heq0, _⟩
          rw [hget0] at heq0; injection heq0 with hc0'; exact hz0 hc0'
      · rw [ite_eq_right hgt1, threshold_loop1_eq_loop0]
        have hlen_le1 : text.val.length ≤ 1 := by scalar_tac
        refine WP.spec_mono (threshold_loop_wp_gen text 0#u64 0#usize (by omega)
          (by simp [h0u64, h0u, decVal]) (fun k hk => by omega)) fun out ⟨hiff, hval⟩ => ?_
        exact ⟨⟨fun hs => ⟨hpos, fun ⟨_, hgt⟩ => by omega, hiff.mp hs⟩, fun ⟨_, _, hd⟩ => hiff.mpr hd⟩, hval⟩)

-- ============================================================================
-- 5. `guard::units::{working_width, local_terms, check_peak}` (`WB-18`)
-- ============================================================================

private theorem working_width_loop_wp
    (demands : Slice Std.U32) (i : Std.Usize) (res : Std.U32)
    (hi : i.val ≤ demands.val.length)
    (hres : res.val = (demands.val.take i.val).foldl (fun acc d => max acc d.val) 1) :
    units.working_width_loop demands i res ⦃ w =>
      w.val = demands.val.foldl (fun acc d => max acc d.val) 1 ⦄ := by
  unfold units.working_width_loop
  rw [loop]
  dsimp only
  by_cases hlt : i < Slice.len demands
  · have hilt : i.val < demands.val.length := by scalar_tac
    have hbody : units.working_width_loop.body demands i res ⦃ cf =>
        ∃ i1 r1, cf = cont (i1, r1) ∧ i1.val = i.val + 1 ∧
          r1.val = (demands.val.take i1.val).foldl (fun acc d => max acc d.val) 1 ⦄ := by
      unfold units.working_width_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec demands i hilt); intro d hd
      have hr1_wp : (if d > res then ok d else ok res) ⦃ r1 => r1.val = max res.val d.val ⦄ := by
        by_cases hgt : d > res
        · rw [ite_eq_left hgt, WP.spec_ok]; have hlt' : res.val < d.val := by scalar_tac
          exact (Nat.max_eq_right (le_of_lt hlt')).symm
        · rw [ite_eq_right hgt, WP.spec_ok]; have hle' : d.val ≤ res.val := by scalar_tac
          exact (Nat.max_eq_left hle').symm
      apply WP.spec_bind hr1_wp; intro r1 hr1
      have h1u : (1#usize : Std.Usize).val = 1 := by decide
      have hlen_le : demands.val.length ≤ Usize.max := by scalar_tac
      apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
      rw [WP.spec_ok]
      have hi1_val : i1.val = i.val + 1 := by omega
      refine ⟨i1, r1, rfl, hi1_val, ?_⟩
      rw [hi1_val, List.take_succ_eq_append_getElem hilt, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ← hres, hr1, hd]
    apply WP.spec_bind hbody; intro cf ⟨i1, r1, hcf, hi1_val, hr1⟩
    subst hcf
    have hdec : demands.val.length - i1.val < demands.val.length - i.val := by omega
    have ih := working_width_loop_wp demands i1 r1 (by omega) hr1
    unfold units.working_width_loop at ih
    exact ih
  · have hieq : i.val = demands.val.length := by scalar_tac
    have hdone : units.working_width_loop.body demands i res = ok (done res) := by
      unfold units.working_width_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok, hres, hieq, List.take_length]
termination_by demands.val.length - i.val

/-- **WB-18a (`guard::units::working_width`):** Exact `max(1, max demands)`. -/
theorem s5_guard_working_width_spec (demands : Slice Std.U32) :
    ∃ w : Std.U32,
      guard_core.units.working_width demands = ok w ∧
      w.val = demands.val.foldl (fun acc d => max acc d.val) 1 ∧
      1 ≤ w.val ∧
      (∀ d ∈ demands.val, d.val ≤ w.val) ∧
      (w.val = 1 ∨ ∃ d ∈ demands.val, d.val = w.val) := by
  have h0u : (0#usize : Std.Usize).val = 0 := by decide
  have h1u : (1#u32 : Std.U32).val = 1 := by decide
  obtain ⟨w, hw, hfold⟩ := wp_to_exists
    (working_width_loop_wp demands 0#usize 1#u32 (by omega) (by simp [h0u, h1u]))
  have hgen : ∀ (l : List Std.U32) (init : ℕ),
      let m := l.foldl (fun acc d => max acc d.val) init
      init ≤ m ∧ (∀ d ∈ l, d.val ≤ m) ∧ (m = init ∨ ∃ d ∈ l, d.val = m) := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_refl _, by simp, Or.inl rfl⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ := ih (max init x.val)
      refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hmem
        · exact le_trans (le_max_right _ _) h1
        · exact h2 d hmem
      · rcases h3 with hmax | ⟨d, hd, hdeq⟩
        · by_cases hle : x.val ≤ init
          · left; rw [hmax, Nat.max_eq_left hle]
          · right; exact ⟨x, List.mem_cons_self, by rw [hmax, Nat.max_eq_right (by omega)]⟩
        · right; exact ⟨d, List.mem_cons_of_mem x hd, hdeq⟩
  obtain ⟨h1, h2, h3⟩ := hgen demands.val 1
  exact ⟨w, hw, hfold, by omega, fun d hd => by rw [hfold]; exact h2 d hd,
    by rw [hfold]; exact h3⟩

/-- Per-operation work specification mirroring Verus `guard::units::work` (`src/units.rs:31-48`). -/
def localWorkStep (w : ℕ) (scratch sliced gidney : Bool) (acc : ℕ × ℕ × ℕ) (op : alloc.vec.Vec Std.U32) : ℕ × ℕ × ℕ :=
  let (t, a, q) := acc
  if h0 : 0 < op.val.length then
    if (op.val[0]'h0).val = 2 then
      let nq := if scratch then w + 1 else if 4 ≤ w then 1 else 0
      (t + (if scratch then cuccaroModAddToffoli w else onequbitUnits w),
       a,
       if nq > q then nq else q)
    else if h5 : op.val.length = 5 ∧ (op.val[0]'h0).val = 3 then
      let e := if sliced then w - (op.val[4]'(by omega)).val else w
      let units := if e < 2 then 0 else if gidney then e - 1 else 2 * e - 3
      let anc := if e < 2 then 0 else if gidney then e - 1 else 1
      (t,
       a + units,
       if anc > q then anc else q)
    else (t, a, q)
  else (t, a, q)

/-- Well-formedness predicate checked by `guard::units::local_terms` on each op. -/
def localOpShapeOk (op : alloc.vec.Vec Std.U32) : Prop :=
  ∃ (h0 : 0 < op.val.length), (op.val[0]'h0).val = 3 → op.val.length = 5

private theorem guard_tariffs_negation_wp (width : Std.U32) (scratch : Bool) :
    guard_core.tariffs.negation width scratch ⦃ t =>
      t.val = if scratch then cuccaroModAddToffoli width.val else onequbitUnits width.val ⦄ := by
  unfold guard_core.tariffs.negation
  have hu64 := u64_max_val
  have hu32 := u32_max_val
  have hw_le : width.val ≤ U32.max := by scalar_tac
  have hwcast : (UScalar.cast .U64 width).val = width.val := by scalar_tac
  simp only [lift, bind_ok]
  cases scratch with
  | true =>
    simp only [ite_true]
    have h2 : (2#u64 : Std.U64).val = 2 := by decide
    have h3 : (3#u64 : Std.U64).val = 3 := by decide
    apply WP.spec_bind (U64.mul_spec (by rw [h2, hwcast]; omega)); intro i hi
    rw [WP.spec_ok, u64_sat_sub_val, hi, h2, h3, hwcast]; rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases hw2 : UScalar.cast .U64 width <= 2#u64
    · rw [ite_eq_left hw2, WP.spec_ok]
      have : width.val ≤ 2 := by scalar_tac
      unfold onequbitUnits; rw [ite_eq_left this]; decide
    · rw [ite_eq_right hw2]
      have hgt2 : ¬ width.val ≤ 2 := by scalar_tac
      by_cases hw3 : UScalar.cast .U64 width = 3#u64
      · rw [ite_eq_left hw3, WP.spec_ok]
        have h3 : width.val = 3 := by scalar_tac
        unfold onequbitUnits; simp [h3]
      · rw [ite_eq_right hw3]
        have hne3 : width.val ≠ 3 := by scalar_tac
        by_cases hw4 : UScalar.cast .U64 width = 4#u64
        · rw [ite_eq_left hw4, WP.spec_ok]
          have h4 : width.val = 4 := by scalar_tac
          unfold onequbitUnits; simp [h4]
        · rw [ite_eq_right hw4]
          have hne4 : width.val ≠ 4 := by scalar_tac
          by_cases hw5 : UScalar.cast .U64 width = 5#u64
          · rw [ite_eq_left hw5, WP.spec_ok]
            have h5 : width.val = 5 := by scalar_tac
            unfold onequbitUnits; simp [h5]
          · rw [ite_eq_right hw5]
            have hne5 : width.val ≠ 5 := by scalar_tac
            by_cases hw6 : UScalar.cast .U64 width = 6#u64
            · rw [ite_eq_left hw6, WP.spec_ok]
              have h6 : width.val = 6 := by scalar_tac
              unfold onequbitUnits; simp [h6]
            · rw [ite_eq_right hw6]
              have hne6 : width.val ≠ 6 := by scalar_tac
              have hge7 : 7 ≤ width.val := by omega
              have h2u32 : (2#u32 : Std.U32).val = 2 := by decide
              have h2ne0 : (2#u32 : Std.U32).val ≠ 0 := by decide
              apply WP.spec_bind (U32.rem_spec width h2ne0); intro rem hrem
              have hrem_eq : rem.val = width.val % 2 := by rw [hrem, h2u32]
              by_cases heven : rem = 0#u32
              · rw [ite_eq_left heven]
                have hmod0 : width.val % 2 = 0 := by
                  have : rem.val = 0 := by rw [heven]; decide
                  omega
                have h12 : (12#u64 : Std.U64).val = 12 := by decide
                have h28 : (28#u64 : Std.U64).val = 28 := by decide
                apply WP.spec_bind (U64.mul_spec (by rw [h12, hwcast]; omega)); intro i1 hi1
                refine WP.spec_mono (U64.sub_spec (y := 28#u64) (by rw [hi1, h12, h28, hwcast]; omega)) ?_
                intro res ⟨hres, _⟩
                unfold onequbitUnits negateToffoliGates
                simp [hgt2, hne3, hne4, hne5, hne6, hmod0, hres, hi1, h12, h28, hwcast]
              · rw [ite_eq_right heven]
                have hmod_ne0 : width.val % 2 ≠ 0 := fun hz =>
                  heven (UScalar.eq_of_val_eq (by rw [hrem_eq, hz]; decide))
                have h10 : (10#u64 : Std.U64).val = 10 := by decide
                have h18 : (18#u64 : Std.U64).val = 18 := by decide
                apply WP.spec_bind (U64.mul_spec (by rw [h10, hwcast]; omega)); intro i1 hi1
                refine WP.spec_mono (U64.sub_spec (y := 18#u64) (by rw [hi1, h10, h18, hwcast]; omega)) ?_
                intro res ⟨hres, _⟩
                unfold onequbitUnits negateToffoliGates
                simp [hgt2, hne3, hne4, hne5, hne6, hmod_ne0, hres, hi1, h10, h18, hwcast]

private theorem guard_tariffs_negation_ancilla_wp (width : Std.U32) (scratch : Bool) :
    guard_core.tariffs.negation_ancilla width scratch ⦃ q =>
      q.val = (if scratch then width.val + 1 else if 4 ≤ width.val then 1 else 0) ⦄ := by
  unfold guard_core.tariffs.negation_ancilla
  have hu64 := u64_max_val
  have hw_ub : width.val < 2 ^ 32 := by scalar_tac
  cases scratch with
  | true =>
    simp only [ite_true, lift, bind_ok]
    have hwcast : (UScalar.cast .U64 width).val = width.val := by scalar_tac
    have h1 : (1#u64 : Std.U64).val = 1 := by decide
    refine WP.spec_mono (U64.add_spec (by rw [hwcast, h1]; omega)) fun q hq => by rw [hq, hwcast, h1]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases hge : width >= 4#u32
    · rw [ite_eq_left hge, WP.spec_ok]
      have hw4 : 4 ≤ width.val := by scalar_tac
      simp [hw4]
    · rw [ite_eq_right hge, WP.spec_ok]
      have hw4 : ¬ 4 ≤ width.val := by scalar_tac
      simp [hw4]

private theorem guard_tariffs_add_circuit_wp (width shift : Std.U32) (sliced gidney : Bool) :
    guard_core.tariffs.add_circuit width shift sliced gidney ⦃ res =>
      let e := if sliced then width.val - shift.val else width.val
      res.1.val = (if e < 2 then 0 else if gidney then e - 1 else 2 * e - 3) ∧
      res.2.val = (if e < 2 then 0 else if gidney then e - 1 else 1) ⦄ := by
  unfold guard_core.tariffs.add_circuit
  have hu64 := u64_max_val
  have hw_ub : width.val < 2 ^ 32 := by scalar_tac
  have hw1 : ∃ w1 : Std.U32,
      (if sliced then ok (core.num.U32.saturating_sub width shift) else ok width) = ok w1 ∧
      w1.val = (if sliced then width.val - shift.val else width.val) := by
    cases sliced <;> refine ⟨_, rfl, ?_⟩
    · rfl
    · simp [u32_sat_sub_val]
  obtain ⟨w1, hw1ok, hw1v⟩ := hw1
  rw [hw1ok, bind_ok]
  simp only [lift, bind_ok]
  have hecast : (UScalar.cast .U64 w1).val = w1.val := by scalar_tac
  have hw1_ub : w1.val < 2 ^ 32 := by scalar_tac
  by_cases hlt : UScalar.cast .U64 w1 < 2#u64
  · rw [ite_eq_left hlt, WP.spec_ok]
    have he2 : w1.val < 2 := by scalar_tac
    rw [← hw1v]
    simp [he2]
  · rw [ite_eq_right hlt]
    have hge : 2 ≤ w1.val := by scalar_tac
    have hne2 : ¬ w1.val < 2 := by omega
    rw [← hw1v]
    cases gidney with
    | true =>
      change (do let i ← UScalar.cast .U64 w1 - 1#u64; ok (i, i)) ⦃ res => _ ⦄
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      apply WP.spec_bind (U64.sub_spec (y := 1#u64) (by rw [hecast, h1]; omega)); intro i ⟨hi, _⟩
      rw [WP.spec_ok]
      simp [hne2, hi, hecast, h1]
    | false =>
      change (do let i ← 2#u64 * UScalar.cast .U64 w1; let i1 ← i - 3#u64; ok (i1, 1#u64)) ⦃ res => _ ⦄
      have h1 : (1#u64 : Std.U64).val = 1 := by decide
      have h2 : (2#u64 : Std.U64).val = 2 := by decide
      have h3 : (3#u64 : Std.U64).val = 3 := by decide
      apply WP.spec_bind (U64.mul_spec (by rw [h2, hecast]; omega)); intro i hi
      apply WP.spec_bind (U64.sub_spec (y := 3#u64) (by rw [hi, h2, hecast, h3]; omega)); intro i1 ⟨hi1, _⟩
      rw [WP.spec_ok]
      simp [hne2, hi1, hi, hecast, h1, h2, h3]

private theorem local_terms_loop_wp
    (ops : Slice (alloc.vec.Vec Std.U32)) (width : Std.U32) (triple scratch sliced gidney : Bool)
    (i : Std.Usize) (t a q : Std.U64)
    (hlen : ops.val.length ≤ 65536)
    (hw1 : 1 ≤ width.val) (hw2 : width.val ≤ 2048)
    (hi : i.val ≤ ops.val.length)
    (ht : t.val ≤ 24576 * i.val) (ha : a.val ≤ 4096 * i.val)
    (hacc : (t.val, a.val, q.val) = (ops.val.take i.val).foldl (localWorkStep width.val scratch sliced gidney) (0, 0, 0))
    (hprev : ∀ k (hk : k < i.val), localOpShapeOk (ops.val[k]'(by omega))) :
    units.local_terms_loop ops width triple scratch sliced gidney i t a q ⦃ res =>
      (res.isSome ↔ ∀ op ∈ ops.val, localOpShapeOk op) ∧
      (∀ r, res = some r →
        let w := ops.val.foldl (localWorkStep width.val scratch sliced gidney) (0, 0, 0)
        let sides := if triple then 3 else 2
        r.1.val = sides * w.1 ∧ r.2.1.val = sides * w.2.1 ∧ r.2.2.val = w.2.2) ⦄ := by
  unfold units.local_terms_loop
  rw [loop]
  have hu64 := u64_max_val
  have hus := usize_max_ge_u32
  by_cases hlt : i < Slice.len ops
  · have hilt : i.val < ops.val.length := by scalar_tac
    have hbody : units.local_terms_loop.body ops width triple scratch sliced gidney i t a q ⦃ cf =>
        (cf = done none ∧ ¬ localOpShapeOk (ops.val[i.val]'hilt)) ∨
        (∃ i1 t1 a1 q1, cf = cont (i1, t1, a1, q1) ∧ i1.val = i.val + 1 ∧
          t1.val ≤ 24576 * i1.val ∧ a1.val ≤ 4096 * i1.val ∧
          localOpShapeOk (ops.val[i.val]'hilt) ∧
          (t1.val, a1.val, q1.val) =
            (ops.val.take i1.val).foldl (localWorkStep width.val scratch sliced gidney) (0, 0, 0)) ⦄ := by
      unfold units.local_terms_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec ops i hilt); intro op hop
      subst hop
      by_cases hop0 : alloc.vec.Vec.len (ops.val[i.val]'hilt) = 0#usize
      · rw [ite_eq_left hop0, WP.spec_ok]
        have hlen0 : (ops.val[i.val]'hilt).val.length = 0 := by scalar_tac
        left; exact ⟨rfl, fun ⟨hpos, _⟩ => by omega⟩
      · rw [ite_eq_right hop0]
        have hop_pos : 0 < (ops.val[i.val]'hilt).val.length := by
          have : (ops.val[i.val]'hilt).val.length ≠ 0 := by scalar_tac
          omega
        have h0u : (0#usize : Std.Usize).val = 0 := by decide
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        have h4u : (4#usize : Std.Usize).val = 4 := by decide
        rw [alloc.vec.Vec.index_slice_index]
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec (ops.val[i.val]'hilt) 0#usize
          (by rw [alloc.vec.Vec.length]; omega)); intro op0 hop0_eq
        have hop0_val : op0.val = ((ops.val[i.val]'hilt).val[0]'hop_pos).val := by
          have := congrArg UScalar.val hop0_eq; simpa [h0u] using this
        by_cases htag2 : op0 = 2#u32
        · rw [ite_eq_left htag2]
          have htag2_v : ((ops.val[i.val]'hilt).val[0]'hop_pos).val = 2 := by
            have : op0.val = 2 := by rw [htag2]; decide
            omega
          apply WP.spec_bind (guard_tariffs_negation_wp width scratch); intro neg hneg
          have hneg_le : neg.val ≤ 24576 := by
            rw [hneg]
            cases scratch with
            | true => simp only [ite_true, cuccaroModAddToffoli]; omega
            | false => simp only [Bool.false_eq_true, ite_false, onequbitUnits, negateToffoliGates]; split_ifs <;> omega
          apply WP.spec_bind (U64.add_spec (by omega)); intro t1 ht1
          apply WP.spec_bind (guard_tariffs_negation_ancilla_wp width scratch); intro nq hnq
          have hq1_wp : (if nq > q then ok nq else ok q)
              ⦃ q1 => q1.val = if nq.val > q.val then nq.val else q.val ⦄ := by
            by_cases hnqgt : nq > q
            · rw [ite_eq_left hnqgt, WP.spec_ok]
              have : nq.val > q.val := by scalar_tac
              simp [this]
            · rw [ite_eq_right hnqgt, WP.spec_ok]
              have : ¬ nq.val > q.val := by scalar_tac
              simp [this]
          apply WP.spec_bind hq1_wp; intro q1 hq1
          apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
          rw [WP.spec_ok]
          have hi1_val : i1.val = i.val + 1 := by omega
          right
          refine ⟨i1, t1, a, q1, rfl, hi1_val, by omega, by omega,
            ⟨hop_pos, fun h3 => by omega⟩, ?_⟩
          rw [hi1_val, List.take_succ_eq_append_getElem hilt, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hacc]
          unfold localWorkStep
          dsimp only
          rw [dite_eq_left hop_pos, ite_eq_left htag2_v]
          simp only [Prod.mk.injEq]
          exact ⟨by rw [ht1, hneg], trivial, by rw [hq1, hnq]⟩
        · rw [ite_eq_right htag2]
          have hne2 : ((ops.val[i.val]'hilt).val[0]'hop_pos).val ≠ 2 := fun h =>
            htag2 (UScalar.eq_of_val_eq (by rw [hop0_val, h]; decide))
          by_cases htag3 : op0 = 3#u32
          · rw [ite_eq_left htag3]
            have htag3_v : ((ops.val[i.val]'hilt).val[0]'hop_pos).val = 3 := by
              have : op0.val = 3 := by rw [htag3]; decide
              omega
            by_cases hlen5 : alloc.vec.Vec.len (ops.val[i.val]'hilt) != 5#usize
            · rw [ite_eq_left hlen5, WP.spec_ok]
              have hne5 : (ops.val[i.val]'hilt).val.length ≠ 5 := by scalar_tac
              left; exact ⟨rfl, fun ⟨_, h5⟩ => hne5 (h5 htag3_v)⟩
            · rw [ite_eq_right hlen5]
              have heq5 : (ops.val[i.val]'hilt).val.length = 5 := by scalar_tac
              rw [alloc.vec.Vec.index_slice_index]
              apply WP.spec_bind (alloc.vec.Vec.index_usize_spec (ops.val[i.val]'hilt) 4#usize
                (by rw [alloc.vec.Vec.length]; omega)); intro op4 hop4
              have hop4_val : op4.val = ((ops.val[i.val]'hilt).val[4]'(by omega)).val := by
                have := congrArg UScalar.val hop4; simpa [h4u] using this
              obtain ⟨ac, hac_ok, hac1, hac2⟩ := wp_to_exists (guard_tariffs_add_circuit_wp width op4 sliced gidney)
              rw [hac_ok, bind_ok]
              have hadd_le : ac.1.val ≤ 4096 := by
                rw [hac1]; split_ifs <;> omega
              apply WP.spec_bind (U64.add_spec (by omega)); intro a1 ha1
              have hq1_wp : (if ac.2 > q then ok ac.2 else ok q)
                  ⦃ q1 => q1.val = if ac.2.val > q.val then ac.2.val else q.val ⦄ := by
                by_cases hgtq : ac.2 > q
                · rw [ite_eq_left hgtq, WP.spec_ok]
                  have : ac.2.val > q.val := by scalar_tac
                  simp [this]
                · rw [ite_eq_right hgtq, WP.spec_ok]
                  have : ¬ ac.2.val > q.val := by scalar_tac
                  simp [this]
              apply WP.spec_bind hq1_wp; intro q1 hq1
              apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
              rw [WP.spec_ok]
              have hi1_val : i1.val = i.val + 1 := by omega
              right
              refine ⟨i1, t, a1, q1, rfl, hi1_val, by omega, by omega,
                ⟨hop_pos, fun _ => heq5⟩, ?_⟩
              rw [hi1_val, List.take_succ_eq_append_getElem hilt, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hacc]
              unfold localWorkStep
              dsimp only
              rw [dite_eq_left hop_pos, ite_eq_right hne2, dite_eq_left ⟨heq5, htag3_v⟩]
              simp only [Prod.mk.injEq]
              exact ⟨trivial, by rw [ha1, hac1, hop4_val], by rw [hq1, hac2, hop4_val]⟩
          · rw [ite_eq_right htag3]
            have hne3 : ((ops.val[i.val]'hilt).val[0]'hop_pos).val ≠ 3 := fun h =>
              htag3 (UScalar.eq_of_val_eq (by rw [hop0_val, h]; decide))
            apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
            rw [WP.spec_ok]
            have hi1_val : i1.val = i.val + 1 := by omega
            right
            refine ⟨i1, t, a, q, rfl, hi1_val, by omega, by omega,
              ⟨hop_pos, fun h3 => absurd h3 hne3⟩, ?_⟩
            rw [hi1_val, List.take_succ_eq_append_getElem hilt, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hacc]
            unfold localWorkStep
            dsimp only
            rw [dite_eq_left hop_pos, ite_eq_right hne2, dite_eq_right (by tauto)]
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hbad⟩ | ⟨i1, t1, a1, q1, rfl, hi1_val, ht1, ha1, hok_i, hacc1⟩
    · rw [WP.spec_ok]
      exact ⟨⟨by simp, fun hall => absurd (hall _ (List.getElem_mem hilt)) hbad⟩, by simp⟩
    · have hprev1 : ∀ k (hk : k < i1.val), localOpShapeOk (ops.val[k]'(by omega)) := by
        intro k hk
        by_cases hki : k < i.val
        · exact hprev k hki
        · have : k = i.val := by omega
          subst this; exact hok_i
      have hdec : ops.val.length - i1.val < ops.val.length - i.val := by omega
      have ih := local_terms_loop_wp ops width triple scratch sliced gidney i1 t1 a1 q1
        hlen hw1 hw2 (by omega) ht1 ha1 hacc1 hprev1
      unfold units.local_terms_loop at ih
      exact ih
  · have hieq : i.val = ops.val.length := by scalar_tac
    have hbody_done : units.local_terms_loop.body ops width triple scratch sliced gidney i t a q ⦃ cf =>
        ∃ r, cf = done (some r) ∧
          let sides := if triple then 3 else 2
          r.1.val = sides * t.val ∧ r.2.1.val = sides * a.val ∧ r.2.2.val = q.val ⦄ := by
      unfold units.local_terms_loop.body
      rw [ite_eq_right hlt]
      have hs_wp : (if triple = true then ok 3#u64 else ok 2#u64) ⦃ s => s.val = if triple then 3 else 2 ⦄ := by
        cases triple <;> simp [WP.spec_ok]
      apply WP.spec_bind hs_wp; intro sides hsides
      have hs_le : sides.val ≤ 3 := by rw [hsides]; split_ifs <;> omega
      have hst_le : sides.val * t.val ≤ U64.max := by
        have h1 : sides.val * t.val ≤ 3 * (24576 * 65536) := Nat.mul_le_mul hs_le (by omega)
        omega
      have hsa_le : sides.val * a.val ≤ U64.max := by
        have h1 : sides.val * a.val ≤ 3 * (4096 * 65536) := Nat.mul_le_mul hs_le (by omega)
        omega
      apply WP.spec_bind (U64.mul_spec hst_le); intro rt hrt
      apply WP.spec_bind (U64.mul_spec hsa_le); intro ra hra
      rw [WP.spec_ok]
      exact ⟨(rt, ra, q), rfl, by rw [hrt, hsides], by rw [hra, hsides], rfl⟩
    apply WP.spec_bind hbody_done; intro cf ⟨r, hcf, hr1, hr2, hr3⟩
    subst hcf
    rw [WP.spec_ok]
    have hall : ∀ op ∈ ops.val, localOpShapeOk op := by
      intro op hop
      rw [List.mem_iff_getElem] at hop
      rcases hop with ⟨k, hk, rfl⟩
      exact hprev k (by omega)
    refine ⟨⟨fun _ => hall, fun _ => rfl⟩, fun r' hr' => ?_⟩
    cases hr'
    rw [hieq, List.take_length] at hacc
    dsimp only
    have h1 : (ops.val.foldl (localWorkStep width.val scratch sliced gidney) (0, 0, 0)).1 = t.val := by rw [← hacc]
    have h2 : (ops.val.foldl (localWorkStep width.val scratch sliced gidney) (0, 0, 0)).2.1 = a.val := by rw [← hacc]
    have h3 : (ops.val.foldl (localWorkStep width.val scratch sliced gidney) (0, 0, 0)).2.2 = q.val := by rw [← hacc]
    exact ⟨by rw [h1]; exact hr1, by rw [h2]; exact hr2, by rw [h3]; exact hr3⟩
termination_by ops.val.length - i.val

/-- **WB-18b (`guard::units::local_terms`):**
Totality + exact bidirectional spec delegating to `tariffs::{negation, negation_ancilla, add_circuit}`. -/
theorem s5_guard_local_terms_spec
    (ops : Slice (alloc.vec.Vec Std.U32)) (width : Std.U32) (triple scratch sliced gidney : Bool) :
    ∃ out : Option (Std.U64 × Std.U64 × Std.U64),
      guard_core.units.local_terms ops width triple scratch sliced gidney = ok out ∧
      (out.isSome ↔ ops.val.length ≤ 65536 ∧ 1 ≤ width.val ∧ width.val ≤ 2048 ∧
        ∀ op ∈ ops.val, localOpShapeOk op) ∧
      (∀ r, out = some r →
        let w := ops.val.foldl (localWorkStep width.val scratch sliced gidney) (0, 0, 0)
        let sides := if triple then 3 else 2
        r.1.val = sides * w.1 ∧ r.2.1.val = sides * w.2.1 ∧ r.2.2.val = w.2.2) :=
  wp_to_exists (by
    unfold guard_core.units.local_terms
    have h65536 : (65536#usize : Std.Usize).val = 65536 := by scalar_tac
    by_cases hgt : Slice.len ops > 65536#usize
    · rw [ite_eq_left hgt, WP.spec_ok]
      have : 65536 < ops.val.length := by
        have : (65536#usize : Std.Usize).val < (Slice.len ops).val := by scalar_tac
        have hlen : (Slice.len ops).val = ops.val.length := by scalar_tac
        omega
      exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
    · rw [ite_eq_right hgt]
      have hlen : ops.val.length ≤ 65536 := by
        have : (Slice.len ops).val ≤ (65536#usize : Std.Usize).val := by scalar_tac
        have hl : (Slice.len ops).val = ops.val.length := by scalar_tac
        omega
      by_cases hw0 : width = 0#u32
      · rw [ite_eq_left hw0, WP.spec_ok]
        have : width.val = 0 := by rw [hw0]; decide
        exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
      · rw [ite_eq_right hw0]
        have hw1 : 1 ≤ width.val := by
          have : width.val ≠ 0 := fun h => hw0 (UScalar.eq_of_val_eq (by simpa using h))
          omega
        by_cases hwgt : width > 2048#u32
        · rw [ite_eq_left hwgt, WP.spec_ok]
          have : 2048 < width.val := by scalar_tac
          exact ⟨⟨by simp, fun h => by omega⟩, by simp⟩
        · rw [ite_eq_right hwgt]
          have hw2 : width.val ≤ 2048 := by scalar_tac
          have h0u : (0#usize : Std.Usize).val = 0 := by decide
          have h0u64 : (0#u64 : Std.U64).val = 0 := by decide
          refine WP.spec_mono (local_terms_loop_wp ops width triple scratch sliced gidney 0#usize 0#u64 0#u64 0#u64
            hlen hw1 hw2 (by omega) (by omega) (by omega) (by simp [h0u, h0u64])
            (fun k hk => by omega)) fun out ⟨hiff, hval⟩ => ?_
          exact ⟨⟨fun hs => ⟨hlen, hw1, hw2, hiff.mp hs⟩, fun ⟨_, _, _, hall⟩ => hiff.mpr hall⟩, hval⟩)

private theorem check_peak_loop_wp
    (children : Slice Std.U64) (scratch remaining : Std.U64) (attained : Bool) (i : Std.Usize)
    (hi : i.val ≤ children.val.length)
    (hscr : scratch.val ≤ remaining.val)
    (hprev : ∀ k (hk : k < i.val), (children.val[k]'(by omega)).val ≤ remaining.val)
    (hatt : attained = true ↔ remaining.val = scratch.val ∨
      ∃ k, ∃ (hk : k < i.val), (children.val[k]'(by omega)).val = remaining.val) :
    units.check_peak_loop children remaining attained i ⦃ okb =>
      okb = true ↔ remaining.val = children.val.foldl (fun acc c => max acc c.val) scratch.val ⦄ := by
  unfold units.check_peak_loop
  rw [loop]
  dsimp only
  have hfold_iff : ∀ (l : List Std.U64) (s r : ℕ),
      r = l.foldl (fun acc c => max acc c.val) s ↔
        s ≤ r ∧ (∀ c ∈ l, c.val ≤ r) ∧ (r = s ∨ ∃ c ∈ l, c.val = r) := by
    intro l
    induction l with
    | nil =>
      intro s r; simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
      exact ⟨fun h => ⟨by omega, fun _ hc => False.elim hc, h⟩, fun ⟨_, _, h⟩ => h⟩
    | cons x xs ih =>
      intro s r
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih (max s x.val) r]
      constructor
      · rintro ⟨hm, hrest, heq⟩
        refine ⟨le_trans (le_max_left _ _) hm, ?_, ?_⟩
        · rintro c (rfl | hc)
          · exact le_trans (le_max_right _ _) hm
          · exact hrest c hc
        · rcases heq with hr | ⟨c, hc, hcr⟩
          · by_cases hle : x.val ≤ s
            · left; rw [hr, Nat.max_eq_left hle]
            · right; exact ⟨x, Or.inl rfl, by rw [hr, Nat.max_eq_right (by omega)]⟩
          · right; exact ⟨c, Or.inr hc, hcr⟩
      · rintro ⟨hs, hall, hor⟩
        refine ⟨max_le hs (hall x (Or.inl rfl)), fun c hc => hall c (Or.inr hc), ?_⟩
        rcases hor with hrs | ⟨c, (rfl | hc), hcr⟩
        · left; have := hall x (Or.inl rfl); omega
        · left; omega
        · right; exact ⟨c, hc, hcr⟩
  by_cases hlt : i < Slice.len children
  · have hilt : i.val < children.val.length := by scalar_tac
    have hbody : units.check_peak_loop.body children remaining attained i ⦃ cf =>
        (cf = done false ∧ remaining.val < (children.val[i.val]'hilt).val) ∨
        (∃ att1 i1, cf = cont (att1, i1) ∧ i1.val = i.val + 1 ∧
          (children.val[i.val]'hilt).val ≤ remaining.val ∧
          (att1 = true ↔ attained = true ∨ (children.val[i.val]'hilt).val = remaining.val)) ⦄ := by
      unfold units.check_peak_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec children i hilt); intro c hc
      by_cases hgt : c > remaining
      · rw [ite_eq_left hgt, WP.spec_ok]
        have : remaining.val < c.val := by scalar_tac
        left; exact ⟨rfl, by rw [← hc]; exact this⟩
      · rw [ite_eq_right hgt]
        have hle : c.val ≤ remaining.val := by scalar_tac
        have hatt1_wp : (if c = remaining then ok true else ok attained) ⦃ att1 =>
            att1 = true ↔ attained = true ∨ c.val = remaining.val ⦄ := by
          by_cases heq : c = remaining
          · rw [ite_eq_left heq, WP.spec_ok]
            have : c.val = remaining.val := congrArg UScalar.val heq
            simp [this]
          · rw [ite_eq_right heq, WP.spec_ok]
            have : c.val ≠ remaining.val := fun h => heq (UScalar.eq_of_val_eq h)
            simp [this]
        apply WP.spec_bind hatt1_wp; intro att1 hatt1
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        have hlen_le : children.val.length ≤ Usize.max := by scalar_tac
        apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
        rw [WP.spec_ok]
        right; exact ⟨att1, i1, rfl, by omega, by rw [← hc]; exact hle, by rw [← hc]; exact hatt1⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hgt⟩ | ⟨att1, i1, rfl, hi1_val, hle, hatt1⟩
    · rw [WP.spec_ok, hfold_iff]
      refine ⟨by simp, fun ⟨_, hall, _⟩ => ?_⟩
      have := hall _ (List.getElem_mem hilt)
      omega
    · have hprev1 : ∀ k (hk : k < i1.val), (children.val[k]'(by omega)).val ≤ remaining.val := by
        intro k hk
        by_cases hki : k < i.val
        · exact hprev k hki
        · have : k = i.val := by omega
          subst this; exact hle
      have hatt1' : att1 = true ↔ remaining.val = scratch.val ∨
          ∃ k, ∃ (hk : k < i1.val), (children.val[k]'(by omega)).val = remaining.val := by
        rw [hatt1, hatt]
        constructor
        · rintro ((hrs | ⟨k, hk, hkeq⟩) | hcur)
          · exact Or.inl hrs
          · exact Or.inr ⟨k, by omega, hkeq⟩
          · exact Or.inr ⟨i.val, by omega, hcur⟩
        · rintro (hrs | ⟨k, hk, hkeq⟩)
          · exact Or.inl (Or.inl hrs)
          · by_cases hki : k < i.val
            · exact Or.inl (Or.inr ⟨k, hki, hkeq⟩)
            · have : k = i.val := by omega
              subst this; exact Or.inr hkeq
      have hdec : children.val.length - i1.val < children.val.length - i.val := by omega
      have ih := check_peak_loop_wp children scratch remaining att1 i1 (by omega) hscr hprev1 hatt1'
      unfold units.check_peak_loop at ih
      exact ih
  · have hieq : i.val = children.val.length := by scalar_tac
    have hdone : units.check_peak_loop.body children remaining attained i = ok (done attained) := by
      unfold units.check_peak_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok, hfold_iff, hatt]
    have hall : ∀ c ∈ children.val, c.val ≤ remaining.val := by
      intro c hc; rw [List.mem_iff_getElem] at hc; rcases hc with ⟨k, hk, rfl⟩
      exact hprev k (by omega)
    constructor
    · intro hor
      refine ⟨hscr, hall, ?_⟩
      rcases hor with hrs | ⟨k, hk, hkeq⟩
      · exact Or.inl hrs
      · exact Or.inr ⟨children.val[k]'(by omega), List.getElem_mem _, hkeq⟩
    · rintro ⟨_, _, hrs | ⟨c, hc, hcr⟩⟩
      · exact Or.inl hrs
      · rw [List.mem_iff_getElem] at hc; rcases hc with ⟨k, hk, rfl⟩
        exact Or.inr ⟨k, by omega, hcr⟩
termination_by children.val.length - i.val

/-- **WB-18c (`guard::units::check_peak`):** Overflow-free exact peak check (`↔`). -/
theorem s5_guard_check_peak_iff
    (growth scr : Std.U64) (children : Slice Std.U64) (proposal : Std.U64) :
    ∃ okb : Bool,
      guard_core.units.check_peak growth scr children proposal = ok okb ∧
      (okb = true ↔ proposal.val = growth.val + children.val.foldl (fun acc c => max acc c.val) scr.val) :=
  wp_to_exists (by
    unfold guard_core.units.check_peak
    by_cases hlt : proposal < growth
    · rw [ite_eq_left hlt, WP.spec_ok]
      have : proposal.val < growth.val := by scalar_tac
      exact ⟨by simp, fun h => by omega⟩
    · rw [ite_eq_right hlt]
      have hge : growth.val ≤ proposal.val := by scalar_tac
      apply WP.spec_bind (U64.sub_spec hge); intro rem hrem
      by_cases hlt_s : rem < scr
      · rw [ite_eq_left hlt_s, WP.spec_ok]
        have : rem.val < scr.val := by scalar_tac
        have hge_scr : ∀ (l : List Std.U64) (init : ℕ), init ≤ l.foldl (fun acc c => max acc c.val) init := by
          intro l; induction l with
          | nil => intro init; exact le_refl _
          | cons x xs ih => intro init; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)
        have := hge_scr children.val scr.val
        exact ⟨by simp, fun h => by omega⟩
      · rw [ite_eq_right hlt_s]
        have hscr_le : scr.val ≤ rem.val := by scalar_tac
        have h0u : (0#usize : Std.Usize).val = 0 := by decide
        have hatt0 : decide (rem = scr) = true ↔ rem.val = scr.val ∨
            ∃ k, ∃ (hk : k < (0#usize : Std.Usize).val), (children.val[k]'(by omega)).val = rem.val := by
          simp only [h0u, decide_eq_true_eq]
          constructor
          · intro h; exact Or.inl (congrArg UScalar.val h)
          · rintro (h | ⟨k, hk, _⟩)
            · exact UScalar.eq_of_val_eq h
            · omega
        refine WP.spec_mono (check_peak_loop_wp children scr rem (decide (rem = scr)) 0#usize
          (by omega) hscr_le (fun k hk => by omega) hatt0) fun okb hok => ?_
        clear hatt0
        have hrem_eq : rem.val = proposal.val - growth.val := hrem.1
        rw [hok]
        omega)

-- ============================================================================
-- 6. `guard::sum::{add, equal_nat}` (`WB-18`, R-10 helpers)
-- ============================================================================

private theorem sum_add_loop_wp
    (x y : Slice Std.U32) (n : Std.Usize) (res : alloc.vec.Vec Std.U32) (i : Std.Usize) (carry : Std.U64)
    (hn : n.val = max x.val.length y.val.length)
    (hn_max : n.val < Usize.max)
    (hi : i.val ≤ n.val)
    (hrlen : res.val.length = i.val)
    (hcarry : carry.val ≤ 1)
    (hinv : val32 res.val + carry.val * (2 ^ 32) ^ i.val = prefix32 x.val i.val + prefix32 y.val i.val) :
    sum.add_loop x y n res i carry ⦃ out =>
      out.1.val.length = n.val ∧ out.2.val ≤ 1 ∧
      val32 out.1.val + out.2.val * (2 ^ 32) ^ n.val = val32 x.val + val32 y.val ⦄ := by
  unfold sum.add_loop
  rw [loop]
  dsimp only
  have hu64 := u64_max_val
  have hu32 := u32_max_val
  by_cases hlt : i < n
  · have hilt : i.val < n.val := by scalar_tac
    have hbody : sum.add_loop.body x y n res i carry ⦃ cf =>
        ∃ res1 i1 c1, cf = cont (res1, i1, c1) ∧ i1.val = i.val + 1 ∧
          res1.val.length = i1.val ∧ c1.val ≤ 1 ∧
          val32 res1.val + c1.val * (2 ^ 32) ^ i1.val = prefix32 x.val i1.val + prefix32 y.val i1.val ⦄ := by
      unfold sum.add_loop.body
      rw [ite_eq_left hlt]
      have ha_wp : (if i < Slice.len x then do let i2 ← Slice.index_usize x i; ok (UScalar.cast .U64 i2) else ok 0#u64)
          ⦃ a => a.val = limb32At x.val i.val ∧ a.val ≤ U32.max ⦄ := by
        by_cases hx : i < Slice.len x
        · rw [ite_eq_left hx]
          have hxlt : i.val < x.val.length := by scalar_tac
          apply WP.spec_bind (Slice.index_usize_spec x i hxlt); intro v hv
          rw [WP.spec_ok]
          have hcast : (UScalar.cast .U64 v).val = v.val := by scalar_tac
          have hvle : v.val ≤ U32.max := by scalar_tac
          unfold limb32At; rw [dite_eq_left hxlt, hcast, hv]
          exact ⟨rfl, by rw [← hv]; exact hvle⟩
        · rw [ite_eq_right hx, WP.spec_ok]
          have hxge : x.val.length ≤ i.val := by scalar_tac
          have h0 : (0#u64 : Std.U64).val = 0 := by decide
          unfold limb32At; rw [dite_eq_right (by omega), h0]; exact ⟨rfl, Nat.zero_le _⟩
      apply WP.spec_bind ha_wp; intro a ⟨ha_eq, ha_le⟩
      have hb_wp : (if i < Slice.len y then do let i3 ← Slice.index_usize y i; ok (UScalar.cast .U64 i3) else ok 0#u64)
          ⦃ b => b.val = limb32At y.val i.val ∧ b.val ≤ U32.max ⦄ := by
        by_cases hy : i < Slice.len y
        · rw [ite_eq_left hy]
          have hylt : i.val < y.val.length := by scalar_tac
          apply WP.spec_bind (Slice.index_usize_spec y i hylt); intro v hv
          rw [WP.spec_ok]
          have hcast : (UScalar.cast .U64 v).val = v.val := by scalar_tac
          have hvle : v.val ≤ U32.max := by scalar_tac
          unfold limb32At; rw [dite_eq_left hylt, hcast, hv]
          exact ⟨rfl, by rw [← hv]; exact hvle⟩
        · rw [ite_eq_right hy, WP.spec_ok]
          have hyge : y.val.length ≤ i.val := by scalar_tac
          have h0 : (0#u64 : Std.U64).val = 0 := by decide
          unfold limb32At; rw [dite_eq_right (by omega), h0]; exact ⟨rfl, Nat.zero_le _⟩
      apply WP.spec_bind hb_wp; intro b ⟨hb_eq, hb_le⟩
      apply WP.spec_bind (U64.add_spec (by omega)); intro ab hab
      apply WP.spec_bind (U64.add_spec (by omega)); intro tot htot
      have htot_val : tot.val = a.val + b.val + carry.val := by omega
      have hrad : (4294967296#u64 : Std.U64).val = 2 ^ 32 := by decide
      have hrad_nz : (4294967296#u64 : Std.U64).val ≠ 0 := by decide
      apply WP.spec_bind (U64.rem_spec tot hrad_nz); intro rem hrem
      simp only [lift, bind_ok]
      have hrem_lt : rem.val < 2 ^ 32 := by rw [hrem, hrad]; exact Nat.mod_lt _ (by positivity)
      have hdig_cast : (UScalar.cast .U32 rem).val = rem.val := by
        have h := UScalar.cast_inBounds_spec .U32 rem (by scalar_tac)
        simpa [lift, WP.spec_ok] using h
      apply WP.spec_bind (U64.div_spec tot hrad_nz); intro next hnext
      have hnext_le : next.val ≤ 1 := by rw [hnext, hrad, htot_val]; omega
      have hdivmod : rem.val + 2 ^ 32 * next.val = a.val + b.val + carry.val := by
        rw [hrem, hnext, hrad, ← htot_val]
        have := Nat.div_add_mod tot.val (2 ^ 32)
        omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec res (UScalar.cast .U32 rem) (by omega)); intro res1 hres1
      have h1u : (1#usize : Std.Usize).val = 1 := by decide
      apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
      rw [WP.spec_ok]
      have hi1_val : i1.val = i.val + 1 := by omega
      have hres1_len : res1.val.length = i1.val := by rw [hres1, List.length_append]; simp [hrlen, hi1_val]
      refine ⟨res1, i1, next, rfl, hi1_val, hres1_len, hnext_le, ?_⟩
      rw [hres1, val32_append_singleton, hrlen, hdig_cast, hi1_val, prefix32, prefix32, ← ha_eq, ← hb_eq]
      set B : ℕ := 2 ^ 32
      set P : ℕ := B ^ i.val
      have hpow : B ^ (i.val + 1) = P * B := Nat.pow_succ B i.val
      rw [hpow]
      have hmul : (rem.val + B * next.val) * P = (a.val + b.val + carry.val) * P :=
        congrArg (· * P) hdivmod
      have hstep_eq : val32 res.val + rem.val * P + next.val * (P * B) =
          val32 res.val + (rem.val + B * next.val) * P := by ring
      have hrhs_eq : prefix32 x.val i.val + a.val * P + (prefix32 y.val i.val + b.val * P) =
          (prefix32 x.val i.val + prefix32 y.val i.val) + (a.val + b.val) * P := by ring
      rw [hstep_eq, hmul, hrhs_eq, ← hinv]
      ring
    apply WP.spec_bind hbody; intro cf ⟨res1, i1, c1, hcf, hi1_val, hres1_len, hc1, hinv1⟩
    subst hcf
    have hdec : n.val - i1.val < n.val - i.val := by omega
    have ih := sum_add_loop_wp x y n res1 i1 c1 hn hn_max (by omega) hres1_len hc1 hinv1
    unfold sum.add_loop at ih
    exact ih
  · have hieq : i.val = n.val := by scalar_tac
    have hdone : sum.add_loop.body x y n res i carry = ok (done (res, carry)) := by
      unfold sum.add_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    dsimp only
    rw [hieq, prefix32_zero_extend x.val n.val (by omega), prefix32_zero_extend y.val n.val (by omega)] at hinv
    exact ⟨by omega, hcarry, hinv⟩
termination_by n.val - i.val

/-- **WB-18d (`guard::sum::add`, pure helper supporting R-10):**
Exact arbitrary-precision little-endian base-`2^32` addition (`val32 out = val32 x + val32 y`). -/
theorem s5_guard_sum_add_spec (x y : Slice Std.U32)
    (hlen : max x.val.length y.val.length < Usize.max) :
    ∃ out : alloc.vec.Vec Std.U32,
      guard_core.sum.add x y = ok out ∧
      val32 out.val = val32 x.val + val32 y.val :=
  wp_to_exists (by
    unfold guard_core.sum.add
    have hn_wp : (if Slice.len x > Slice.len y then ok (Slice.len x) else ok (Slice.len y))
        ⦃ n => n.val = max x.val.length y.val.length ⦄ := by
      by_cases hgt : Slice.len x > Slice.len y
      · rw [ite_eq_left hgt, WP.spec_ok]; have hlt : y.val.length < x.val.length := by scalar_tac
        have hx : (Slice.len x).val = x.val.length := by scalar_tac
        rw [hx]; exact (Nat.max_eq_left (le_of_lt hlt)).symm
      · rw [ite_eq_right hgt, WP.spec_ok]; have hle : x.val.length ≤ y.val.length := by scalar_tac
        have hy : (Slice.len y).val = y.val.length := by scalar_tac
        rw [hy]; exact (Nat.max_eq_right hle).symm
    apply WP.spec_bind hn_wp; intro n hn
    have h0u : (0#usize : Std.Usize).val = 0 := by decide
    have h0u64 : (0#u64 : Std.U64).val = 0 := by decide
    have hnew : (alloc.vec.Vec.new Std.U32).val = [] := rfl
    apply WP.spec_bind (sum_add_loop_wp x y n (alloc.vec.Vec.new Std.U32) 0#usize 0#u64
      hn (by omega) (by omega) (by simp [hnew, h0u]) (by omega)
      (by simp [hnew, val32, prefix32, h0u, h0u64]))
    intro out ⟨holen, hc, hval⟩
    rcases out with ⟨result, carry⟩
    dsimp only at holen hc hval ⊢
    change (if (carry != 0#u64) = true then result.push 1#u32 else ok result) ⦃ _ ⦄
    by_cases hc0 : carry != 0#u64
    · rw [ite_eq_left hc0]
      have hc1 : carry.val = 1 := by
        have : carry.val ≠ 0 := by scalar_tac
        omega
      refine WP.spec_mono (alloc.vec.Vec.push_spec result 1#u32 (by omega)) fun out1 hout1 => ?_
      rw [hout1, val32_append_singleton, holen]
      have h1u32 : (1#u32 : Std.U32).val = 1 := by decide
      rw [h1u32, ← hc1]; exact hval
    · rw [ite_eq_right hc0, WP.spec_ok]
      have hcz : carry.val = 0 := by scalar_tac
      rw [hcz, zero_mul, add_zero] at hval
      exact hval)

private theorem equal_nat_loop_wp
    (x y : Slice Std.U32) (i : Std.Usize)
    (hi : i.val ≤ max x.val.length y.val.length)
    (hprev : ∀ j, j < i.val → limb32At x.val j = limb32At y.val j) :
    sum.equal_nat_loop x y i ⦃ b => b = true ↔ val32 x.val = val32 y.val ⦄ := by
  unfold sum.equal_nat_loop
  rw [loop]
  set m := max x.val.length y.val.length
  have hm_le : m ≤ Usize.max := by
    have hx : x.val.length ≤ Usize.max := by scalar_tac
    have hy : y.val.length ≤ Usize.max := by scalar_tac
    omega
  have hstep_wp : i.val < m →
      (do
        let a ← if i < Slice.len x then Slice.index_usize x i else ok 0#u32
        let b ← if i < Slice.len y then Slice.index_usize y i else ok 0#u32
        if a != b then ok (done false) else do let i4 ← i + 1#usize; ok (cont i4))
      ⦃ cf =>
        (cf = done false ∧ limb32At x.val i.val ≠ limb32At y.val i.val) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧ limb32At x.val i.val = limb32At y.val i.val) ⦄ := by
    intro him
    have ha_wp : (if i < Slice.len x then Slice.index_usize x i else ok 0#u32) ⦃ a => a.val = limb32At x.val i.val ⦄ := by
      by_cases hx : i < Slice.len x
      · rw [ite_eq_left hx]; have hxlt : i.val < x.val.length := by scalar_tac
        refine WP.spec_mono (Slice.index_usize_spec x i hxlt) fun a ha => by
          unfold limb32At; rw [dite_eq_left hxlt, ha]
      · rw [ite_eq_right hx, WP.spec_ok]; have hxge : x.val.length ≤ i.val := by scalar_tac
        unfold limb32At; rw [dite_eq_right (by omega)]; decide
    apply WP.spec_bind ha_wp; intro a ha
    have hb_wp : (if i < Slice.len y then Slice.index_usize y i else ok 0#u32) ⦃ b => b.val = limb32At y.val i.val ⦄ := by
      by_cases hy : i < Slice.len y
      · rw [ite_eq_left hy]; have hylt : i.val < y.val.length := by scalar_tac
        refine WP.spec_mono (Slice.index_usize_spec y i hylt) fun b hb => by
          unfold limb32At; rw [dite_eq_left hylt, hb]
      · rw [ite_eq_right hy, WP.spec_ok]; have hyge : y.val.length ≤ i.val := by scalar_tac
        unfold limb32At; rw [dite_eq_right (by omega)]; decide
    apply WP.spec_bind hb_wp; intro b hb
    by_cases hne : a != b
    · rw [ite_eq_left hne, WP.spec_ok]
      have : a.val ≠ b.val := by scalar_tac
      left; exact ⟨rfl, by omega⟩
    · rw [ite_eq_right hne]
      have heq : a.val = b.val := by scalar_tac
      have h1u : (1#usize : Std.Usize).val = 1 := by decide
      apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
      rw [WP.spec_ok]
      right; exact ⟨i1, rfl, by omega, by omega⟩
  by_cases hx : i < Slice.len x
  · have hxlt : i.val < x.val.length := by scalar_tac
    have hbody : sum.equal_nat_loop.body x y i ⦃ cf =>
        (cf = done false ∧ limb32At x.val i.val ≠ limb32At y.val i.val) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧ limb32At x.val i.val = limb32At y.val i.val) ⦄ := by
      unfold sum.equal_nat_loop.body
      rw [ite_eq_left hx]
      exact hstep_wp (by omega)
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hne⟩ | ⟨i1, rfl, hi1_val, heq⟩
    · rw [WP.spec_ok]
      refine ⟨by simp, fun hval => False.elim (hne ?_)⟩
      have hpm : prefix32 x.val m = prefix32 y.val m := by
        rw [prefix32_zero_extend x.val m (by omega), prefix32_zero_extend y.val m (by omega)]; exact hval
      exact (prefix32_eq_iff_limbs x.val y.val m).mp hpm i.val (by omega)
    · have hprev1 : ∀ j, j < i1.val → limb32At x.val j = limb32At y.val j := by
        intro j hj; by_cases hji : j < i.val
        · exact hprev j hji
        · have : j = i.val := by omega
          subst this; exact heq
      have hdec : m - i1.val < m - i.val := by omega
      have ih := equal_nat_loop_wp x y i1 (by omega) hprev1
      unfold sum.equal_nat_loop at ih
      exact ih
  · by_cases hy : i < Slice.len y
    · have hylt : i.val < y.val.length := by scalar_tac
      have hbody : sum.equal_nat_loop.body x y i ⦃ cf =>
          (cf = done false ∧ limb32At x.val i.val ≠ limb32At y.val i.val) ∨
          (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧ limb32At x.val i.val = limb32At y.val i.val) ⦄ := by
        unfold sum.equal_nat_loop.body
        rw [ite_eq_right hx, ite_eq_left hy]
        exact hstep_wp (by omega)
      apply WP.spec_bind hbody; intro cf hcf
      rcases hcf with ⟨rfl, hne⟩ | ⟨i1, rfl, hi1_val, heq⟩
      · rw [WP.spec_ok]
        refine ⟨by simp, fun hval => False.elim (hne ?_)⟩
        have hpm : prefix32 x.val m = prefix32 y.val m := by
          rw [prefix32_zero_extend x.val m (by omega), prefix32_zero_extend y.val m (by omega)]; exact hval
        exact (prefix32_eq_iff_limbs x.val y.val m).mp hpm i.val (by omega)
      · have hprev1 : ∀ j, j < i1.val → limb32At x.val j = limb32At y.val j := by
          intro j hj; by_cases hji : j < i.val
          · exact hprev j hji
          · have : j = i.val := by omega
            subst this; exact heq
        have hdec : m - i1.val < m - i.val := by omega
        have ih := equal_nat_loop_wp x y i1 (by omega) hprev1
        unfold sum.equal_nat_loop at ih
        exact ih
    · have hxge : x.val.length ≤ i.val := by scalar_tac
      have hyge : y.val.length ≤ i.val := by scalar_tac
      have hieq : i.val = m := by omega
      have hdone : sum.equal_nat_loop.body x y i = ok (done true) := by
        unfold sum.equal_nat_loop.body; rw [ite_eq_right hx, ite_eq_right hy]
      rw [hdone, bind_ok, WP.spec_ok]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      rw [← prefix32_zero_extend x.val m (by omega), ← prefix32_zero_extend y.val m (by omega)]
      exact (prefix32_eq_iff_limbs x.val y.val m).mpr (fun j hj => hprev j (by omega))
termination_by max x.val.length y.val.length - i.val

/-- **WB-18e (`guard::sum::equal_nat`, pure helper supporting R-10):**
Totality + exact zero-extended radix-`2^32` equality (`b = true ↔ val32 x = val32 y`). -/
theorem s5_guard_sum_equal_nat_iff (x y : Slice Std.U32) :
    ∃ b : Bool,
      guard_core.sum.equal_nat x y = ok b ∧
      (b = true ↔ val32 x.val = val32 y.val) :=
  wp_to_exists (by
    unfold guard_core.sum.equal_nat
    have h0u : (0#usize : Std.Usize).val = 0 := by decide
    exact equal_nat_loop_wp x y 0#usize (by omega) (fun j hj => by omega))

-- ============================================================================
-- 7. `guard::graph::rooted` & `guard::layout::check_segment` (`WB-19`)
-- ============================================================================

/-- Parent-tree specification mirroring Verus `guard::graph::rooted` (`src/graph.rs:150-156`). -/
def rootedSpec (g : List graph.Node) (parents : List (Std.Usize × Std.Usize)) : Prop :=
  ∃ (hlen : parents.length = g.length), 0 < g.length ∧
  ∀ i (hi1 : 1 ≤ i) (hi : i < g.length),
    let p := (parents[i]'(by omega)).1
    let j := (parents[i]'(by omega)).2
    ∃ (hp : p.val < i) (hj : j.val < (g[p.val]'(by omega)).children.val.length),
      ((g[p.val]'(by omega)).children.val[j.val]'hj).map (·.val) = some i

private theorem option_usize_ne_wp (o : Option Std.Usize) (i : Std.Usize) :
    core.cmp.PartialEq.ne.trait_default
      (guard_core.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize)
      o (some i) ⦃ b => b = true ↔ o ≠ some i ⦄ := by
  have heq_wp :
      (guard_core.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize).eq o (some i)
        ⦃ b => b = true ↔ o = some i ⦄ := by
    change guard_core.core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize o (some i) ⦃ _ ⦄
    unfold guard_core.core.option.Option.Insts.CoreCmpPartialEqOption.eq
    cases o with
    | none => simp [WP.spec_ok]
    | some x =>
      change ok (decide (x = i)) ⦃ _ ⦄
      simp [WP.spec_ok]
  exact core.cmp.PartialEq.ne.trait_default.spec _ o (some i) heq_wp

private theorem rooted_loop_wp
    (g : Slice graph.Node) (parents : Slice (Std.Usize × Std.Usize)) (i : Std.Usize)
    (hlen : parents.val.length = g.val.length)
    (hi1 : 1 ≤ i.val) (hi : i.val ≤ g.val.length)
    (hprev : ∀ a (_ha1 : 1 ≤ a) (ha : a < i.val),
      let p := (parents.val[a]'(by omega)).1
      let j := (parents.val[a]'(by omega)).2
      ∃ (hp : p.val < a) (hj : j.val < (g.val[p.val]'(by omega)).children.val.length),
        ((g.val[p.val]'(by omega)).children.val[j.val]'hj).map (·.val) = some a) :
    graph.rooted_loop g parents i ⦃ okb =>
      okb = true ↔
        ∀ a (_ha1 : 1 ≤ a) (ha : a < g.val.length),
          let p := (parents.val[a]'(by omega)).1
          let j := (parents.val[a]'(by omega)).2
          ∃ (hp : p.val < a) (hj : j.val < (g.val[p.val]'(by omega)).children.val.length),
            ((g.val[p.val]'(by omega)).children.val[j.val]'hj).map (·.val) = some a ⦄ := by
  unfold graph.rooted_loop
  rw [loop]
  by_cases hlt : i < Slice.len g
  · have hilt : i.val < g.val.length := by scalar_tac
    have hbody : graph.rooted_loop.body g parents i ⦃ cf =>
        (cf = done false ∧ ¬ (
          let p := (parents.val[i.val]'(by omega)).1
          let j := (parents.val[i.val]'(by omega)).2
          ∃ (hp : p.val < i.val) (hj : j.val < (g.val[p.val]'(by omega)).children.val.length),
            ((g.val[p.val]'(by omega)).children.val[j.val]'hj).map (·.val) = some i.val)) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧
          let p := (parents.val[i.val]'(by omega)).1
          let j := (parents.val[i.val]'(by omega)).2
          ∃ (hp : p.val < i.val) (hj : j.val < (g.val[p.val]'(by omega)).children.val.length),
            ((g.val[p.val]'(by omega)).children.val[j.val]'hj).map (·.val) = some i.val) ⦄ := by
      unfold graph.rooted_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec parents i (by rw [Slice.length]; omega)); intro pj hpj
      rcases pj with ⟨p1, j⟩
      have hp1_eq : p1 = (parents.val[i.val]'(by omega)).1 := by rw [← hpj]
      have hj_eq : j = (parents.val[i.val]'(by omega)).2 := by rw [← hpj]
      change (if p1 ≥ i then ok (done false)
              else do
                let n ← g.index_usize p1
                if j ≥ n.children.len then ok (done false)
                else do
                  let o ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Std.Usize)) n.children j
                  let b ← core.cmp.PartialEq.ne.trait_default
                    (guard_core.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize) o (some i)
                  if b = true then ok (done false) else do let i3 ← i + 1#usize; ok (cont i3)) ⦃ _ ⦄
      by_cases hpge : p1 ≥ i
      · rw [ite_eq_left hpge, WP.spec_ok]
        have : i.val ≤ p1.val := by scalar_tac
        left; refine ⟨rfl, ?_⟩
        rintro ⟨hp, _, _⟩; rw [← hp1_eq] at hp; omega
      · rw [ite_eq_right hpge]
        have hplt : p1.val < i.val := by scalar_tac
        apply WP.spec_bind (Slice.index_usize_spec g p1 (by rw [Slice.length]; omega)); intro node hnode
        by_cases hjge : j ≥ alloc.vec.Vec.len node.children
        · rw [ite_eq_left hjge, WP.spec_ok]
          have hlen_le_j : node.children.val.length ≤ j.val := by scalar_tac
          left; refine ⟨rfl, ?_⟩
          rintro ⟨_, hj, _⟩
          subst hnode
          simp only [← hp1_eq, ← hj_eq] at hj
          omega
        · rw [ite_eq_right hjge]
          have hjlt : j.val < node.children.val.length := by scalar_tac
          rw [alloc.vec.Vec.index_slice_index]
          apply WP.spec_bind (alloc.vec.Vec.index_usize_spec node.children j (by rw [alloc.vec.Vec.length]; exact hjlt))
          intro o ho
          apply WP.spec_bind (option_usize_ne_wp o i); intro b hb
          cases b with
          | true =>
            rw [ite_eq_left rfl, WP.spec_ok]
            have hne : o ≠ some i := hb.mp rfl
            left; refine ⟨rfl, ?_⟩
            rintro ⟨_, hj', hmap⟩
            apply hne
            have ho_eq : o = (g.val[p1.val]'(by omega)).children.val[j.val]'(by rw [← hnode]; exact hjlt) := by
              simpa [hnode] using ho
            have hmap' : o.map (·.val) = some i.val := by
              simpa [← hp1_eq, ← hj_eq, ho_eq] using hmap
            cases o with
            | none => simp at hmap'
            | some x =>
              simp only [Option.map_some, Option.some.injEq] at hmap'
              exact congrArg some (UScalar.eq_of_val_eq hmap')
          | false =>
            rw [ite_eq_right (by decide : ¬ false = true)]
            have heq : o = some i := by
              by_contra hne
              have := hb.mpr hne; cases this
            have h1u : (1#usize : Std.Usize).val = 1 := by decide
            have hlen_le : g.val.length ≤ Usize.max := by scalar_tac
            apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
            rw [WP.spec_ok]
            right
            refine ⟨i1, rfl, by omega, by rw [← hp1_eq]; exact hplt, ?_, ?_⟩
            · simp only [← hp1_eq, ← hj_eq, ← hnode]; exact hjlt
            · simp only [← hp1_eq, ← hj_eq]
              have ho_eq : (g.val[p1.val]'(by omega)).children.val[j.val]'(by rw [← hnode]; exact hjlt) = o := by
                simpa [hnode] using ho.symm
              rw [ho_eq, heq]; rfl
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hbad⟩ | ⟨i1, rfl, hi1_val, hok_i⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => False.elim (hbad (hall i.val hi1 hilt))⟩
    · have hprev1 : ∀ a (ha1 : 1 ≤ a) (ha : a < i1.val),
          let p := (parents.val[a]'(by omega)).1
          let j := (parents.val[a]'(by omega)).2
          ∃ (hp : p.val < a) (hj : j.val < (g.val[p.val]'(by omega)).children.val.length),
            ((g.val[p.val]'(by omega)).children.val[j.val]'hj).map (·.val) = some a := by
        intro a ha1 ha
        by_cases hai : a < i.val
        · exact hprev a ha1 hai
        · have : a = i.val := by omega
          subst this; exact hok_i
      have hdec : g.val.length - i1.val < g.val.length - i.val := by omega
      have ih := rooted_loop_wp g parents i1 hlen (by omega) (by omega) hprev1
      unfold graph.rooted_loop at ih
      exact ih
  · have hieq : i.val = g.val.length := by scalar_tac
    have hdone : graph.rooted_loop.body g parents i = ok (done true) := by
      unfold graph.rooted_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    exact ⟨fun _ a ha1 ha => hprev a ha1 (by omega), fun _ => rfl⟩
termination_by g.val.length - i.val

/-- **WB-19a (`guard::graph::rooted`):** Totality + exact parent-tree characterization (`↔`). -/
theorem s5_guard_rooted_iff (g : Slice graph.Node) (parents : Slice (Std.Usize × Std.Usize)) :
    ∃ okb : Bool,
      guard_core.graph.rooted g parents = ok okb ∧
      (okb = true ↔ rootedSpec g.val parents.val) :=
  wp_to_exists (by
    unfold guard_core.graph.rooted
    by_cases hne : Slice.len parents != Slice.len g
    · rw [ite_eq_left hne, WP.spec_ok]
      have : parents.val.length ≠ g.val.length := by scalar_tac
      exact ⟨by simp, fun hr => False.elim (this hr.1)⟩
    · rw [ite_eq_right hne]
      have hlen : parents.val.length = g.val.length := by scalar_tac
      by_cases hg0 : Slice.len g = 0#usize
      · rw [ite_eq_left hg0, WP.spec_ok]
        have : g.val.length = 0 := by scalar_tac
        exact ⟨by simp, fun hr => by have := hr.2.1; omega⟩
      · rw [ite_eq_right hg0]
        have hgpos : 0 < g.val.length := by
          have : g.val.length ≠ 0 := by scalar_tac
          omega
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        refine WP.spec_mono (rooted_loop_wp g parents 1#usize hlen (by omega) (by omega)
          (fun a ha1 ha => by omega)) fun okb hok => ?_
        rw [hok]; unfold rootedSpec
        exact ⟨fun h => ⟨hlen, hgpos, h⟩, fun ⟨_, _, h⟩ => h⟩)

/-- Reachability relation along child edges in `guard_core.graph.Node`. -/
inductive GraphReach (g : List graph.Node) : ℕ → ℕ → Prop where
  | refl (i : ℕ) (hi : i < g.length) : GraphReach g i i
  | step {a b c : ℕ} (hab : GraphReach g a b) (hb : b < g.length)
      (j : ℕ) (hj : j < (g[b]'hb).children.val.length)
      (hedge : ((g[b]'hb).children.val[j]'hj).map (·.val) = some c) :
      GraphReach g a c

/-- **WB-19b (`guard::graph::rooted` reachability corollary):**
Every node `i < g.length` is reachable from root `0` along child edges! -/
theorem rooted_reachable_from_zero
    (g : Slice graph.Node) (parents : Slice (Std.Usize × Std.Usize))
    (hr : guard_core.graph.rooted g parents = ok true) :
    ∀ i, i < g.val.length → GraphReach g.val 0 i := by
  obtain ⟨okb, hok, hiff⟩ := s5_guard_rooted_iff g parents
  have hbt : okb = true := by
    have h1 : (ok okb : Result Bool) ⦃ x => x = okb ⦄ := by rw [WP.spec_ok]
    rw [← hok, hr, WP.spec_ok] at h1
    exact h1.symm
  obtain ⟨hlen, hgpos, hpar⟩ := hiff.mp hbt
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hi0 : i = 0
    · subst hi0; exact GraphReach.refl 0 hgpos
    · obtain ⟨hp, hj, hedge⟩ := hpar i (by omega) hi
      have hreach_p := ih (parents.val[i]'(by omega)).1.val hp (by omega)
      exact GraphReach.step hreach_p (by omega) (parents.val[i]'(by omega)).2.val hj hedge

/-- Preorder tree segment specification mirroring Verus `guard::layout::segment` (`src/layout.rs:7-20`). -/
def segmentSpec (t : List Std.U32) (ends : List Std.Usize) (starts : List (alloc.vec.Vec Std.Usize))
    (p : ℕ) (hp : p < t.length) (he : ends.length = t.length) (hs : starts.length = t.length) : Prop :=
  let xs := (starts[p]'(by omega)).val
  let ep := (ends[p]'(by omega)).val
  p < ep ∧ ep ≤ t.length ∧
  if (t[p]'hp).val ≤ 1 then
    ep = p + 1 ∧ xs.length = 0
  else
    (t[p]'hp).val = 2 ∧
    ∃ (hp2 : p + 2 < t.length) (hxs_eq : xs.length = (t[p + 2]'hp2).val) (hxs_pos : 0 < xs.length),
      (xs[0]'hxs_pos).val = p + 3 ∧
      ∀ i (hi : i < xs.length),
        let ch := (xs[i]'hi).val
        let lim := if h1 : i + 1 < xs.length then (xs[i + 1]'h1).val else ep
        ∃ (hch : ch < t.length), ch < lim ∧ (ends[ch]'(by omega)).val = lim

private theorem check_segment_loop_wp
    (t : Slice Std.U32) (ends : Slice Std.Usize) (p : Std.Usize) (xs : alloc.vec.Vec Std.Usize) (i : Std.Usize)
    (he : ends.val.length = t.val.length) (hp : p.val < t.val.length) (hi : i.val ≤ xs.val.length)
    (hprev : ∀ k (hk : k < i.val),
      let ch := (xs.val[k]'(by omega)).val
      let lim := if h1 : k + 1 < xs.val.length then (xs.val[k + 1]'h1).val else (ends.val[p.val]'(by omega)).val
      ∃ (hch : ch < t.val.length), ch < lim ∧ (ends.val[ch]'(by omega)).val = lim) :
    layout.check_segment_loop t ends p xs i ⦃ okb =>
      okb = true ↔
        ∀ k (hk : k < xs.val.length),
          let ch := (xs.val[k]'hk).val
          let lim := if h1 : k + 1 < xs.val.length then (xs.val[k + 1]'h1).val else (ends.val[p.val]'(by omega)).val
          ∃ (hch : ch < t.val.length), ch < lim ∧ (ends.val[ch]'(by omega)).val = lim ⦄ := by
  unfold layout.check_segment_loop
  rw [loop]
  by_cases hlt : i < alloc.vec.Vec.len xs
  · have hilt : i.val < xs.val.length := by scalar_tac
    have hbody : layout.check_segment_loop.body t ends p xs i ⦃ cf =>
        (cf = done false ∧ ¬ (
          let ch := (xs.val[i.val]'hilt).val
          let lim := if h1 : i.val + 1 < xs.val.length then (xs.val[i.val + 1]'h1).val else (ends.val[p.val]'(by omega)).val
          ∃ (hch : ch < t.val.length), ch < lim ∧ (ends.val[ch]'(by omega)).val = lim)) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧
          let ch := (xs.val[i.val]'hilt).val
          let lim := if h1 : i.val + 1 < xs.val.length then (xs.val[i.val + 1]'h1).val else (ends.val[p.val]'(by omega)).val
          ∃ (hch : ch < t.val.length), ch < lim ∧ (ends.val[ch]'(by omega)).val = lim) ⦄ := by
      unfold layout.check_segment_loop.body
      rw [ite_eq_left hlt, alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec xs i (by rw [alloc.vec.Vec.length]; exact hilt)); intro child hchild
      have h1u : (1#usize : Std.Usize).val = 1 := by decide
      have hxs_max : xs.val.length ≤ Usize.max := by scalar_tac
      apply WP.spec_bind (Usize.add_spec (by omega)); intro i2 hi2
      have hi2_val : i2.val = i.val + 1 := by omega
      have hlim_wp :
          (if i2 < alloc.vec.Vec.len xs then
             alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) xs i2
           else Slice.index_usize ends p)
          ⦃ lim =>
            lim.val = if h1 : i.val + 1 < xs.val.length then (xs.val[i.val + 1]'h1).val else (ends.val[p.val]'(by omega)).val ⦄ := by
        by_cases h2 : i2 < alloc.vec.Vec.len xs
        · rw [ite_eq_left h2, alloc.vec.Vec.index_slice_index]
          have h2lt : i2.val < xs.val.length := by scalar_tac
          refine WP.spec_mono (alloc.vec.Vec.index_usize_spec xs i2 (by rw [alloc.vec.Vec.length]; exact h2lt)) fun lim hlim => ?_
          rw [dite_eq_left (by omega : i.val + 1 < xs.val.length)]
          simpa [hi2_val] using congrArg UScalar.val hlim
        · rw [ite_eq_right h2]
          have h2ge : xs.val.length ≤ i2.val := by scalar_tac
          refine WP.spec_mono (Slice.index_usize_spec ends p (by rw [Slice.length]; omega)) fun lim hlim => ?_
          rw [dite_eq_right (by omega : ¬ i.val + 1 < xs.val.length)]
          exact congrArg UScalar.val hlim
      apply WP.spec_bind hlim_wp; intro lim hlim
      have hch_eq : child.val = (xs.val[i.val]'hilt).val := congrArg UScalar.val hchild
      by_cases hge_t : child ≥ Slice.len t
      · rw [ite_eq_left hge_t, WP.spec_ok]
        have : t.val.length ≤ child.val := by scalar_tac
        left; refine ⟨rfl, ?_⟩; rintro ⟨hch, _, _⟩; omega
      · rw [ite_eq_right hge_t]
        have hch_lt : child.val < t.val.length := by scalar_tac
        by_cases hge_l : child ≥ lim
        · rw [ite_eq_left hge_l, WP.spec_ok]
          have : lim.val ≤ child.val := by scalar_tac
          left; refine ⟨rfl, ?_⟩; rintro ⟨_, hlt', _⟩; rw [← hch_eq, ← hlim] at hlt'; omega
        · rw [ite_eq_right hge_l]
          have hch_lim : child.val < lim.val := by scalar_tac
          apply WP.spec_bind (Slice.index_usize_spec ends child (by rw [Slice.length]; omega)); intro ech hech
          by_cases hne_l : ech != lim
          · rw [ite_eq_left hne_l, WP.spec_ok]
            have hne : ech.val ≠ lim.val := by scalar_tac
            left; refine ⟨rfl, ?_⟩; rintro ⟨_, _, heq'⟩
            apply hne; rw [hlim]
            have hech_eq : ech.val = (ends.val[(xs.val[i.val]'hilt).val]'(by omega)).val := by
              simpa [hch_eq] using congrArg UScalar.val hech
            rw [hech_eq]; exact heq'
          · rw [ite_eq_right hne_l, WP.spec_ok]
            have heq : ech.val = lim.val := by scalar_tac
            right
            refine ⟨i2, rfl, hi2_val, by rw [← hch_eq]; exact hch_lt, by rw [← hch_eq, ← hlim]; exact hch_lim, ?_⟩
            rw [← hlim, ← heq]
            simpa [hch_eq] using congrArg UScalar.val hech.symm
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hbad⟩ | ⟨i1, rfl, hi1_val, hok_i⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hall => False.elim (hbad (hall i.val hilt))⟩
    · have hprev1 : ∀ k (hk : k < i1.val),
          let ch := (xs.val[k]'(by omega)).val
          let lim := if h1 : k + 1 < xs.val.length then (xs.val[k + 1]'h1).val else (ends.val[p.val]'(by omega)).val
          ∃ (hch : ch < t.val.length), ch < lim ∧ (ends.val[ch]'(by omega)).val = lim := by
        intro k hk
        by_cases hki : k < i.val
        · exact hprev k hki
        · have : k = i.val := by omega
          subst this; exact hok_i
      have hdec : xs.val.length - i1.val < xs.val.length - i.val := by omega
      have ih := check_segment_loop_wp t ends p xs i1 he hp (by omega) hprev1
      unfold layout.check_segment_loop at ih
      exact ih
  · have hieq : i.val = xs.val.length := by scalar_tac
    have hdone : layout.check_segment_loop.body t ends p xs i = ok (done true) := by
      unfold layout.check_segment_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    exact ⟨fun _ k hk => hprev k (by omega), fun _ => rfl⟩
termination_by xs.val.length - i.val

/-- **WB-19c (`guard::layout::check_segment`, pure helper):**
Totality + exact bidirectional characterization of preorder tree segments (`↔ segmentSpec`). -/
theorem s5_guard_layout_check_segment_iff
    (t : Slice Std.U32) (ends : Slice Std.Usize) (starts : Slice (alloc.vec.Vec Std.Usize)) (p : Std.Usize)
    (he : ends.val.length = t.val.length) (hs : starts.val.length = t.val.length) (hp : p.val < t.val.length) :
    ∃ okb : Bool,
      guard_core.layout.check_segment t ends starts p = ok okb ∧
      (okb = true ↔ segmentSpec t.val ends.val starts.val p.val hp he hs) :=
  wp_to_exists (by
    unfold guard_core.layout.check_segment
    have htmax : t.val.length ≤ Usize.max := by scalar_tac
    apply WP.spec_bind (Slice.index_usize_spec starts p (by rw [Slice.length]; omega)); intro xs hxs
    subst hxs
    apply WP.spec_bind (Slice.index_usize_spec ends p (by rw [Slice.length]; omega)); intro ep hep
    have hep_eq : ep.val = (ends.val[p.val]'(by omega)).val := congrArg UScalar.val hep
    by_cases hle_p : ep ≤ p
    · rw [ite_eq_left hle_p, WP.spec_ok]
      have : ep.val ≤ p.val := by scalar_tac
      exact ⟨by simp, fun hseg => by have := hseg.1; omega⟩
    · rw [ite_eq_right hle_p]
      have hp_lt_ep : p.val < ep.val := by scalar_tac
      by_cases hgt_t : ep > Slice.len t
      · rw [ite_eq_left hgt_t, WP.spec_ok]
        have : t.val.length < ep.val := by scalar_tac
        exact ⟨by simp, fun hseg => by have := hseg.2.1; omega⟩
      · rw [ite_eq_right hgt_t]
        have hep_le : ep.val ≤ t.val.length := by scalar_tac
        apply WP.spec_bind (Slice.index_usize_spec t p (by rw [Slice.length]; exact hp)); intro tp htp
        have htp_eq : tp.val = (t.val[p.val]'hp).val := congrArg UScalar.val htp
        by_cases htp1 : tp ≤ 1#u32
        · rw [ite_eq_left htp1]
          have htp_le1 : (t.val[p.val]'hp).val ≤ 1 := by
            have : tp.val ≤ 1 := by scalar_tac
            omega
          have h1u : (1#usize : Std.Usize).val = 1 := by decide
          apply WP.spec_bind (Usize.add_spec (by omega)); intro p1 hp1
          by_cases hep_p1 : ep = p1
          · rw [ite_eq_left hep_p1, WP.spec_ok]
            have hep_val : ep.val = p.val + 1 := by rw [hep_p1]; omega
            unfold segmentSpec; dsimp only
            rw [ite_eq_left htp_le1, ← hep_eq]
            constructor
            · intro h0
              have hlen0 : (starts.val[p.val]'(by omega)).val.length = 0 := by scalar_tac
              exact ⟨hp_lt_ep, hep_le, hep_val, hlen0⟩
            · intro ⟨_, _, _, hlen0⟩
              scalar_tac
          · rw [ite_eq_right hep_p1, WP.spec_ok]
            have hep_ne : ep.val ≠ p.val + 1 := fun h => hep_p1 (UScalar.eq_of_val_eq (by omega))
            unfold segmentSpec; dsimp only
            rw [ite_eq_left htp_le1, ← hep_eq]
            exact ⟨by simp, fun ⟨_, _, heq, _⟩ => False.elim (hep_ne heq)⟩
        · rw [ite_eq_right htp1]
          have htp_gt1 : ¬ (t.val[p.val]'hp).val ≤ 1 := by
            have : 1 < tp.val := by scalar_tac
            omega
          by_cases htp2 : tp != 2#u32
          · rw [ite_eq_left htp2, WP.spec_ok]
            have hne2 : (t.val[p.val]'hp).val ≠ 2 := by
              have : tp.val ≠ 2 := by scalar_tac
              omega
            unfold segmentSpec; dsimp only
            rw [ite_eq_right htp_gt1]
            exact ⟨by simp, fun h => False.elim (hne2 h.2.2.1)⟩
          · rw [ite_eq_right htp2]
            have htp_is2 : (t.val[p.val]'hp).val = 2 := by
              have : tp.val = 2 := by scalar_tac
              omega
            have htlen_val : (Slice.len t).val = t.val.length := by scalar_tac
            apply WP.spec_bind (Usize.sub_spec (by omega)); intro rem hrem
            by_cases hrem3 : rem < 3#usize
            · rw [ite_eq_left hrem3, WP.spec_ok]
              have hlt3 : t.val.length - p.val < 3 := by
                have : rem.val < 3 := by scalar_tac
                omega
              unfold segmentSpec; dsimp only
              rw [ite_eq_right htp_gt1]
              exact ⟨by simp, fun h => by rcases h.2.2.2 with ⟨hp2, _⟩; omega⟩
            · rw [ite_eq_right hrem3]
              have hp2_lt : p.val + 2 < t.val.length := by
                have : 3 ≤ rem.val := by scalar_tac
                omega
              have h2u : (2#usize : Std.Usize).val = 2 := by decide
              have h3u : (3#usize : Std.Usize).val = 3 := by decide
              apply WP.spec_bind (Usize.add_spec (by omega)); intro p2 hp2
              have hp2_val : p2.val = p.val + 2 := by omega
              apply WP.spec_bind (Slice.index_usize_spec t p2 (by rw [Slice.length]; omega)); intro ar har
              simp only [lift, bind_ok]
              have har_cast : (UScalar.cast .Usize ar).val = ar.val := by scalar_tac
              have har_eq : ar.val = (t.val[p.val + 2]'hp2_lt).val := by
                simpa [hp2_val] using congrArg UScalar.val har
              by_cases hlen_ar : alloc.vec.Vec.len (starts.val[p.val]'(by omega)) != UScalar.cast .Usize ar
              · rw [ite_eq_left hlen_ar, WP.spec_ok]
                have hne : (starts.val[p.val]'(by omega)).val.length ≠ (t.val[p.val + 2]'hp2_lt).val := by
                  have : (starts.val[p.val]'(by omega)).val.length ≠ (UScalar.cast .Usize ar).val := by scalar_tac
                  omega
                unfold segmentSpec; dsimp only
                rw [ite_eq_right htp_gt1]
                exact ⟨by simp, fun h => by rcases h.2.2.2 with ⟨_, hlen_eq', _⟩; exact False.elim (hne hlen_eq')⟩
              · rw [ite_eq_right hlen_ar]
                have hlen_eq : (starts.val[p.val]'(by omega)).val.length = (t.val[p.val + 2]'hp2_lt).val := by
                  have : (starts.val[p.val]'(by omega)).val.length = (UScalar.cast .Usize ar).val := by scalar_tac
                  omega
                by_cases hxs0 : alloc.vec.Vec.len (starts.val[p.val]'(by omega)) = 0#usize
                · rw [ite_eq_left hxs0, WP.spec_ok]
                  have hz : (starts.val[p.val]'(by omega)).val.length = 0 := by scalar_tac
                  unfold segmentSpec; dsimp only
                  rw [ite_eq_right htp_gt1]
                  exact ⟨by simp, fun h => by rcases h.2.2.2 with ⟨_, _, hpos', _⟩; omega⟩
                · rw [ite_eq_right hxs0]
                  have hxs_pos : 0 < (starts.val[p.val]'(by omega)).val.length := by
                    have : (starts.val[p.val]'(by omega)).val.length ≠ 0 := by scalar_tac
                    omega
                  have h0u : (0#usize : Std.Usize).val = 0 := by decide
                  rw [alloc.vec.Vec.index_slice_index]
                  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec (starts.val[p.val]'(by omega)) 0#usize
                    (by rw [alloc.vec.Vec.length]; omega)); intro x0 hx0
                  apply WP.spec_bind (Usize.add_spec (by omega)); intro p3 hp3
                  have hx0_eq : x0.val = ((starts.val[p.val]'(by omega)).val[0]'hxs_pos).val := by
                    simpa [h0u] using congrArg UScalar.val hx0
                  by_cases hx0_ne : x0 != p3
                  · rw [ite_eq_left hx0_ne, WP.spec_ok]
                    have hne : ((starts.val[p.val]'(by omega)).val[0]'hxs_pos).val ≠ p.val + 3 := by
                      have : x0.val ≠ p3.val := by scalar_tac
                      omega
                    unfold segmentSpec; dsimp only
                    rw [ite_eq_right htp_gt1]
                    exact ⟨by simp, fun h => by rcases h.2.2.2 with ⟨_, _, _, hx0', _⟩; exact False.elim (hne hx0')⟩
                  · rw [ite_eq_right hx0_ne]
                    have hx0_val : ((starts.val[p.val]'(by omega)).val[0]'hxs_pos).val = p.val + 3 := by
                      have : x0.val = p3.val := by scalar_tac
                      omega
                    refine WP.spec_mono (check_segment_loop_wp t ends p (starts.val[p.val]'(by omega)) 0#usize he hp (by omega)
                      (fun k hk => by omega)) fun okb hok => ?_
                    rw [hok]; unfold segmentSpec; dsimp only
                    rw [ite_eq_right htp_gt1, ← hep_eq]
                    exact ⟨fun hall => ⟨hp_lt_ep, hep_le, htp_is2, hp2_lt, hlen_eq, hxs_pos, hx0_val,
                        by simpa [← hep_eq] using hall⟩,
                      fun h => by rcases h.2.2.2 with ⟨_, _, _, _, hall⟩; simpa [hep_eq] using hall⟩)

-- ============================================================================
-- 8. `guard::cache::{same_ops, same_points}` (`WB-20`, R-11 helpers)
-- ============================================================================

private theorem list_anyM_ne_wp {α : Type} [DecidableEq α]
    (inst : core.cmp.PartialEq α α)
    (hne_spec : ∀ a b : α, inst.ne a b = ok (decide (a ≠ b))) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      List.anyM (fun (x0, x1) => inst.ne x0 x1) (List.zip l1 l2) ⦃ r => r = true ↔ l1 ≠ l2 ⦄ := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hl
    cases l2 with
    | nil =>
      change ok false ⦃ r => r = true ↔ ([] : List α) ≠ [] ⦄
      simp [WP.spec_ok]
    | cons _ _ => simp at hl
  | cons a xs ih =>
    intro l2 hl
    cases l2 with
    | nil => simp at hl
    | cons b bs =>
      have hstep :
          List.anyM (fun (x0, x1) => inst.ne x0 x1) (List.zip (a :: xs) (b :: bs)) =
          (do let r ← inst.ne a b; match r with
              | true => ok true
              | false => List.anyM (fun (x0, x1) => inst.ne x0 x1) (List.zip xs bs)) := rfl
      rw [hstep, hne_spec, bind_ok]
      by_cases hab : a = b
      · subst hab
        have hd : decide (a ≠ a) = false := decide_eq_false (not_not.mpr rfl)
        rw [hd]
        dsimp only
        refine WP.spec_mono (ih bs (by simpa using hl)) fun r hr => ?_
        rw [hr]; simp
      · have hd : decide (a ≠ b) = true := decide_eq_true hab
        rw [hd]
        dsimp only
        rw [WP.spec_ok]
        simp [hab]

private theorem partialEqVec_u32_ne_wp (v0 v1 : alloc.vec.Vec Std.U32) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v0 v1 ⦃ b => b = true ↔ v0.val ≠ v1.val ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  by_cases hlen : v0.length = v1.length
  · rw [ite_eq_left hlen]
    exact list_anyM_ne_wp core.cmp.PartialEqU32 (fun _ _ => rfl) v0.val v1.val hlen
  · rw [ite_eq_right hlen, WP.spec_ok]
    exact ⟨fun _ heq => hlen (congrArg List.length heq), fun _ => rfl⟩

private theorem partialEqVec_u8_ne_wp (v0 v1 : alloc.vec.Vec Std.U8) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v0 v1 ⦃ b => b = true ↔ v0.val ≠ v1.val ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  by_cases hlen : v0.length = v1.length
  · rw [ite_eq_left hlen]
    exact list_anyM_ne_wp core.cmp.PartialEqU8 (fun _ _ => rfl) v0.val v1.val hlen
  · rw [ite_eq_right hlen, WP.spec_ok]
    exact ⟨fun _ heq => hlen (congrArg List.length heq), fun _ => rfl⟩

/-- Operation-schedule slice equivalence (`guard/src/cache.rs:17-19`). -/
def opsEquiv (x y : List (alloc.vec.Vec Std.U32)) : Prop :=
  ∃ (hlen : x.length = y.length), ∀ i (hi : i < x.length), (x[i]'hi).val = (y[i]'(by omega)).val

/-- Projective-point slice equivalence (`guard/src/cache.rs:21-24`). -/
def pointsEquiv (x y : List (Bool × Bool × alloc.vec.Vec Std.U8)) : Prop :=
  ∃ (hlen : x.length = y.length), ∀ i (hi : i < x.length),
    (x[i]'hi).1 = (y[i]'(by omega)).1 ∧
    (x[i]'hi).2.1 = (y[i]'(by omega)).2.1 ∧
    (x[i]'hi).2.2.val = (y[i]'(by omega)).2.2.val

private theorem same_ops_loop_wp
    (x y : Slice (alloc.vec.Vec Std.U32)) (i : Std.Usize)
    (hlen : x.val.length = y.val.length) (hi : i.val ≤ x.val.length)
    (hprev : ∀ j (hj : j < i.val), (x.val[j]'(by omega)).val = (y.val[j]'(by omega)).val) :
    cache.same_ops_loop x y i ⦃ eqb => eqb = true ↔ opsEquiv x.val y.val ⦄ := by
  unfold cache.same_ops_loop
  rw [loop]
  by_cases hlt : i < Slice.len x
  · have hilt : i.val < x.val.length := by scalar_tac
    have hbody : cache.same_ops_loop.body x y i ⦃ cf =>
        (cf = done false ∧ (x.val[i.val]'hilt).val ≠ (y.val[i.val]'(by omega)).val) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧ (x.val[i.val]'hilt).val = (y.val[i.val]'(by omega)).val) ⦄ := by
      unfold cache.same_ops_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec x i hilt); intro vx hvx
      apply WP.spec_bind (Slice.index_usize_spec y i (by rw [Slice.length]; omega)); intro vy hvy
      apply WP.spec_bind (partialEqVec_u32_ne_wp vx vy); intro b hb
      cases b with
      | true =>
        rw [ite_eq_left rfl, WP.spec_ok]
        left; exact ⟨rfl, by rw [← hvx, ← hvy]; exact hb.mp rfl⟩
      | false =>
        rw [ite_eq_right (by decide : ¬ false = true)]
        have heq : vx.val = vy.val := by
          by_contra hne; have := hb.mpr hne; cases this
        have h1u : (1#usize : Std.Usize).val = 1 := by decide
        have hxmax : x.val.length ≤ Usize.max := by scalar_tac
        apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
        rw [WP.spec_ok]
        right; exact ⟨i1, rfl, by omega, by rw [← hvx, ← hvy]; exact heq⟩
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hne⟩ | ⟨i1, rfl, hi1_val, heq⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun ho => False.elim (hne (ho.2 i.val hilt))⟩
    · have hprev1 : ∀ j (hj : j < i1.val), (x.val[j]'(by omega)).val = (y.val[j]'(by omega)).val := by
        intro j hj; by_cases hji : j < i.val
        · exact hprev j hji
        · have : j = i.val := by omega
          subst this; exact heq
      have hdec : x.val.length - i1.val < x.val.length - i.val := by omega
      have ih := same_ops_loop_wp x y i1 hlen (by omega) hprev1
      unfold cache.same_ops_loop at ih
      exact ih
  · have hieq : i.val = x.val.length := by scalar_tac
    have hdone : cache.same_ops_loop.body x y i = ok (done true) := by
      unfold cache.same_ops_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    exact ⟨fun _ => ⟨hlen, fun j hj => hprev j (by omega)⟩, fun _ => rfl⟩
termination_by x.val.length - i.val

/-- **WB-20a (`guard::cache::same_ops`, pure helper supporting R-11):** Exact `opsEquiv` (`↔`). -/
theorem s5_guard_cache_same_ops_iff
    (x y : Slice (alloc.vec.Vec Std.U32)) :
    ∃ eqb : Bool,
      guard_core.cache.same_ops x y = ok eqb ∧
      (eqb = true ↔ opsEquiv x.val y.val) :=
  wp_to_exists (by
    unfold guard_core.cache.same_ops
    by_cases hne : Slice.len x != Slice.len y
    · rw [ite_eq_left hne, WP.spec_ok]
      have : x.val.length ≠ y.val.length := by scalar_tac
      exact ⟨by simp, fun ho => False.elim (this ho.1)⟩
    · rw [ite_eq_right hne]
      have hlen : x.val.length = y.val.length := by scalar_tac
      have h0u : (0#usize : Std.Usize).val = 0 := by decide
      exact same_ops_loop_wp x y 0#usize hlen (by omega) (fun j hj => by omega))

private theorem same_points_loop_wp
    (x y : Slice (Bool × Bool × alloc.vec.Vec Std.U8)) (i : Std.Usize)
    (hlen : x.val.length = y.val.length) (hi : i.val ≤ x.val.length)
    (hprev : ∀ j (hj : j < i.val),
      (x.val[j]'(by omega)).1 = (y.val[j]'(by omega)).1 ∧
      (x.val[j]'(by omega)).2.1 = (y.val[j]'(by omega)).2.1 ∧
      (x.val[j]'(by omega)).2.2.val = (y.val[j]'(by omega)).2.2.val) :
    cache.same_points_loop x y i ⦃ eqb => eqb = true ↔ pointsEquiv x.val y.val ⦄ := by
  unfold cache.same_points_loop
  rw [loop]
  by_cases hlt : i < Slice.len x
  · have hilt : i.val < x.val.length := by scalar_tac
    have hbody : cache.same_points_loop.body x y i ⦃ cf =>
        (cf = done false ∧ ¬ (
          (x.val[i.val]'hilt).1 = (y.val[i.val]'(by omega)).1 ∧
          (x.val[i.val]'hilt).2.1 = (y.val[i.val]'(by omega)).2.1 ∧
          (x.val[i.val]'hilt).2.2.val = (y.val[i.val]'(by omega)).2.2.val)) ∨
        (∃ i1, cf = cont i1 ∧ i1.val = i.val + 1 ∧
          (x.val[i.val]'hilt).1 = (y.val[i.val]'(by omega)).1 ∧
          (x.val[i.val]'hilt).2.1 = (y.val[i.val]'(by omega)).2.1 ∧
          (x.val[i.val]'hilt).2.2.val = (y.val[i.val]'(by omega)).2.2.val) ⦄ := by
      unfold cache.same_points_loop.body
      rw [ite_eq_left hlt]
      apply WP.spec_bind (Slice.index_usize_spec x i hilt); intro px hpx
      apply WP.spec_bind (Slice.index_usize_spec y i (by rw [Slice.length]; omega)); intro py hpy
      rcases px with ⟨b, b1, v⟩
      rcases py with ⟨b2, b3, v1⟩
      change (if (b != b2) = true then ok (done false)
              else if (b1 != b3) = true then ok (done false)
              else do
                let b4 ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
                if b4 = true then ok (done false)
                else do let i2 ← i + 1#usize; ok (cont i2)) ⦃ _ ⦄
      by_cases hne1 : b != b2
      · rw [ite_eq_left hne1, WP.spec_ok]
        have hne : b ≠ b2 := bne_iff_ne.mp hne1
        left; refine ⟨rfl, fun h => hne ?_⟩
        simpa [← hpx, ← hpy] using h.1
      · rw [ite_eq_right hne1]
        have heq1 : b = b2 := by
          by_contra hne; exact hne1 (bne_iff_ne.mpr hne)
        by_cases hne2 : b1 != b3
        · rw [ite_eq_left hne2, WP.spec_ok]
          have hne : b1 ≠ b3 := bne_iff_ne.mp hne2
          left; refine ⟨rfl, fun h => hne ?_⟩
          simpa [← hpx, ← hpy] using h.2.1
        · rw [ite_eq_right hne2]
          have heq2 : b1 = b3 := by
            by_contra hne; exact hne2 (bne_iff_ne.mpr hne)
          apply WP.spec_bind (partialEqVec_u8_ne_wp v v1); intro b4 hb4
          cases b4 with
          | true =>
            rw [ite_eq_left rfl, WP.spec_ok]
            have hne : v.val ≠ v1.val := hb4.mp rfl
            left; refine ⟨rfl, fun h => hne ?_⟩
            simpa [← hpx, ← hpy] using h.2.2
          | false =>
            rw [ite_eq_right (by decide : ¬ false = true)]
            have heq3 : v.val = v1.val := by
              by_contra hne; have := hb4.mpr hne; cases this
            have h1u : (1#usize : Std.Usize).val = 1 := by decide
            have hxmax : x.val.length ≤ Usize.max := by scalar_tac
            apply WP.spec_bind (Usize.add_spec (by omega)); intro i1 hi1
            rw [WP.spec_ok]
            right
            refine ⟨i1, rfl, by omega, ?_, ?_, ?_⟩
            · simpa [← hpx, ← hpy] using heq1
            · simpa [← hpx, ← hpy] using heq2
            · simpa [← hpx, ← hpy] using heq3
    apply WP.spec_bind hbody; intro cf hcf
    rcases hcf with ⟨rfl, hbad⟩ | ⟨i1, rfl, hi1_val, hok_i⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun hp => False.elim (hbad (hp.2 i.val hilt))⟩
    · have hprev1 : ∀ j (hj : j < i1.val),
          (x.val[j]'(by omega)).1 = (y.val[j]'(by omega)).1 ∧
          (x.val[j]'(by omega)).2.1 = (y.val[j]'(by omega)).2.1 ∧
          (x.val[j]'(by omega)).2.2.val = (y.val[j]'(by omega)).2.2.val := by
        intro j hj; by_cases hji : j < i.val
        · exact hprev j hji
        · have : j = i.val := by omega
          subst this; exact hok_i
      have hdec : x.val.length - i1.val < x.val.length - i.val := by omega
      have ih := same_points_loop_wp x y i1 hlen (by omega) hprev1
      unfold cache.same_points_loop at ih
      exact ih
  · have hieq : i.val = x.val.length := by scalar_tac
    have hdone : cache.same_points_loop.body x y i = ok (done true) := by
      unfold cache.same_points_loop.body; rw [ite_eq_right hlt]
    rw [hdone, bind_ok, WP.spec_ok]
    exact ⟨fun _ => ⟨hlen, fun j hj => hprev j (by omega)⟩, fun _ => rfl⟩
termination_by x.val.length - i.val

/-- **WB-20b (`guard::cache::same_points`, pure helper supporting R-11):** Exact `pointsEquiv` (`↔`). -/
theorem s5_guard_cache_same_points_iff
    (x y : Slice (Bool × Bool × alloc.vec.Vec Std.U8)) :
    ∃ eqb : Bool,
      guard_core.cache.same_points x y = ok eqb ∧
      (eqb = true ↔ pointsEquiv x.val y.val) :=
  wp_to_exists (by
    unfold guard_core.cache.same_points
    by_cases hne : Slice.len x != Slice.len y
    · rw [ite_eq_left hne, WP.spec_ok]
      have : x.val.length ≠ y.val.length := by scalar_tac
      exact ⟨by simp, fun hp => False.elim (this hp.1)⟩
    · rw [ite_eq_right hne]
      have hlen : x.val.length = y.val.length := by scalar_tac
      have h0u : (0#usize : Std.Usize).val = 0 := by decide
      exact same_points_loop_wp x y 0#usize hlen (by omega) (fun j hj => by omega))

-- ============================================================================
-- 9. Joint DAG Acyclicity & Reconciliation Uniqueness (`WB-19`, closes Refuter R-10)
-- ============================================================================

/-- Strict width-decrease edge invariant established by `guard::graph::graph_valid`. -/
def StrictWidthDag (g : List graph.Node) : Prop :=
  ∀ i (hi : i < g.length), ∀ oc ∈ (g[i]'hi).children.val,
    match oc with
    | none => True
    | some c => ∃ (hc : c.val < g.length), (g[c.val]'hc).width.val < (g[i]'hi).width.val

/-- Local base-`2^32` reconciliation recurrence mirroring Verus `guard::sum::reconciles`. -/
def ReconcilesSpec (g : List graph.Node) (units : List Std.U64) (amounts : List (alloc.vec.Vec Std.U32)) : Prop :=
  ∃ (h1 : g.length = units.length) (h2 : units.length = amounts.length),
  ∀ i (hi : i < g.length),
    val32 (amounts[i]'(by omega)).val =
      (units[i]'(by omega)).val +
      ((g[i]'hi).children.val.map fun oc =>
        match oc with
        | none => 0
        | some c => if hc : c.val < amounts.length then val32 (amounts[c.val]'hc).val else 0).sum

/-- **WB-19d (Closes Refuter R-10):**
Strict width decrease (`StrictWidthDag`) guarantees DAG acyclicity; combining it with
`ReconcilesSpec` uniquely pins EVERY node's `val32 (amounts[i])` (including the root `amounts[0]`)!
(Without `StrictWidthDag`, a 1-node self-loop satisfies `ReconcilesSpec` for EVERY `amounts[0]`.) -/
theorem guard_strict_width_reconciles_unique
    (g : List graph.Node) (units : List Std.U64)
    (amounts₁ amounts₂ : List (alloc.vec.Vec Std.U32))
    (hdag : StrictWidthDag g)
    (hr₁ : ReconcilesSpec g units amounts₁)
    (hr₂ : ReconcilesSpec g units amounts₂) :
    ∀ i (hi : i < g.length),
      val32 (amounts₁[i]'(by rcases hr₁ with ⟨h1, h2, _⟩; omega)).val =
      val32 (amounts₂[i]'(by rcases hr₂ with ⟨h1, h2, _⟩; omega)).val := by
  rcases hr₁ with ⟨h1a, h2a, hrec₁⟩
  rcases hr₂ with ⟨h1b, h2b, hrec₂⟩
  have hlen1 : g.length = amounts₁.length := by omega
  have hlen2 : g.length = amounts₂.length := by omega
  have hby_w : ∀ (w : ℕ) (i : ℕ) (hi : i < g.length), (g[i]'hi).width.val = w →
      val32 (amounts₁[i]'(by omega)).val = val32 (amounts₂[i]'(by omega)).val := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro i hi hw
      rw [hrec₁ i hi, hrec₂ i hi]
      congr 1
      congr 1
      apply List.map_congr_left
      intro oc hoc
      cases oc with
      | none => rfl
      | some c =>
        dsimp only
        obtain ⟨hc, hlt⟩ := hdag i hi (some c) hoc
        rw [dite_eq_left (by omega : c.val < amounts₁.length),
            dite_eq_left (by omega : c.val < amounts₂.length)]
        exact ih (g[c.val]'hc).width.val (by omega) c.val hc rfl
  intro i hi
  exact hby_w (g[i]'hi).width.val i hi rfl

end ForShor2.GuardBridge

