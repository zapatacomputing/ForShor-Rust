"""Adversarial Verus proof-mutation battery across ALL 34 ForShor-Rust Verus kernels."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import time

LEGACY_RULES_MUTANTS = [
    ("precedence", "if site!=0 {site}", "if site!=0 {global}"),
    ("wrong-family", "4=>!measured", "4=>measured"),
    ("unbound-parent", "&& same(requested,registered)", "&& true"),
    ("kick-window", "bits>=4 && bits<=32", "bits>=4 && bits<=33"),
    ("unbounded-scale", "scale>60", "scale>61"),
    ("readout-rounds", "r-rotations[iqft]+(rounds-1)", "r-rotations[iqft]+(rounds-2)"),
    ("omit-terms", "total+=xs[i]", "total+=0"),
    ("twiddle-leaf", "if leaf==9 && site<=1 {9} else {resolve(site,leaf,global)}", "resolve(site,0,global)"),
    ("replace-once", "Some(kept+added as u64)", "Some(kept)"),
    ("lost-gradient", "Some(high+catalyst)", "Some(high)"),
    ("reuse-live-borrow", "restored && (!measured || (!has_exponent_choice && !uses_other_exponents && feedback_ready))", "!measured || !has_exponent_choice"),
    ("override-lost", "Some(resolve(site,shell,global))", "Some(resolve(0,shell,global))"),
    ("scope-leak", "let shell=if leaf>=5 {leaf}else{0u8};", "let shell=leaf;"),
    ("lose-parity", "let removed=3*taps", "let removed=2*taps"),
    ("double-allowance", "17600*(rotations as u128)", "8800*(rotations as u128)"),
    ("lost-kick-carry", "4*((bits-1) as u64)", "3*((bits-1) as u64)"),
    ("ignore-usage", "if uses>0 && bits>current", "if bits>current"),
    ("duplicate-exponent", "if measured {1u64}else{rounds}", "rounds"),
    ("omit-high-bit", "Some(rounds-1-position)", "Some(position)"),
    ("drop-control-word", "let shift=n+(gradient as u64)-1", "let shift=gradient as u64-1"),
    ("accept-whole", "d>1 && d<n && n%d==0", "d>1 && d<=n && n%d==0"),
    ("skip-minimality", "(!strict || minimal) && proper_divisor(n,d)", "proper_divisor(n,d)"),
    ("drop-probability", "Some(sum+next)", "Some(sum)"),
    # The product options price on both product boards: re-inserting any
    # lifted refusal, or dropping the arity or the shave spelling rule, fails.
    ("board-refuses-triple-tree", "if board>2 || triple != (board==1) {return false;}",
     "if board>2 || triple != (board==1) || triple && tree {return false;}"),
    ("board-refuses-shave-tree", "    !(board==2 && scratch_negation)\n}",
     "    !(board==2 && scratch_negation) && !(shave && tree)\n}"),
    ("board-refuses-scratch-sliced", "    !(board==2 && scratch_negation)\n}",
     "    !(board==2 && scratch_negation) && !(scratch_negation && sliced)\n}"),
    ("board-drops-arity", "if board>2 || triple != (board==1) {return false;}",
     "if board>2 {return false;}"),
    ("shave-fields-kept", "if all_shave {(false, false)} else {(scratch, sliced)}", "(scratch, sliced)"),
    ("shave-tree-dropped-on-grow", "    !(all_shave && spells_band_walk)\n}", "    !spells_band_walk\n}"),
]

U1_RULES_MUTANTS = [
    ("multi-board-overflow", "if board>5 || triple != (board==1)", "if board>6 || triple != (board==1)"),
    ("multi-live-coherent-wires", "if !measured && control_wires!=total_rounds", "if !measured && control_wires>total_rounds"),
    ("multi-power-causal", "if measured && !descending {return None;}", "if false && measured && !descending {return None;}"),
    ("multi-power-offset", "let offset=prefix+local;", "let offset=local;"),
    ("multi-feedback-cross-reg", "let fb=if measured {total-(widths.len() as u64)} else {0u64};", "let fb=if measured {total-1u64} else {0u64};"),
    ("multi-interleave-causal", "if measured && pos != widths[r] - 1 - seen[r]", "if measured && pos >= widths[r]"),
    ("multi-interleave-dup", "if used[flat] {return false;}", "if false && used[flat] {return false;}"),
    ("multi-assemble-reclaim", "let saved=total_rounds-control_wires;", "let saved=total_rounds;"),
    ("v01-controlled-extra-zero",
     "if width == 0 || right == 0 || right > width || gradient == 0 || gradient > 32 {\n        return 0;\n    }",
     "if width == 0 || right == 0 || right > width || gradient == 0 || gradient > 32 {\n        return 1;\n    }"),
    ("multi-board-refuses-triple-tree", "if board>5 || triple != (board==1) {return false;}",
     "if board>5 || triple != (board==1) || triple && tree {return false;}"),
    ("multi-board-refuses-shave-tree", "    !(board>=2 && scratch_negation)\n}",
     "    !(board>=2 && scratch_negation) && !(shave && tree)\n}"),
    ("multi-board-refuses-scratch-sliced", "    !(board>=2 && scratch_negation)\n}",
     "    !(board>=2 && scratch_negation) && !(scratch_negation && sliced)\n}"),
    ("multi-board-drops-arity", "if board>5 || triple != (board==1) {return false;}",
     "if board>5 {return false;}"),
]

DISPATCH_MUTANTS = [
    ("dispatch-select-lt", "if thresholds[i] <= width {", "if thresholds[i] < width {"),
    ("dispatch-desc-strict", "if thresholds[i - 1] <= thresholds[i] {", "if thresholds[i - 1] < thresholds[i] {"),
]

PRODUCT_KERNEL_MUTANTS = [
    ("pk-checkpoints-triple", "if triple { 3 * k as usize - 2 } else { 2 * k as usize - 1 }",
     "if triple { 3 * k as usize - 1 } else { 2 * k as usize - 1 }"),
    ("pk-plan-step-swap", "if tree { 0 } else { 2 }", "if tree { 1 } else { 2 }"),
    # A table instruction's shift is admitted up to the shift bound, no further.
    ("pk-shift-cap", "op[2] as u64 <= ARITH_SHIFT_BOUND,", "op[2] as u64 <= ARITH_SHIFT_BOUND + 1,"),
    ("pk-add-shift-cap", "op[4] as u64 <= ARITH_SHIFT_BOUND,", "op[4] as u64 <= ARITH_SHIFT_BOUND + 1,"),
]

TARIFFS_MUTANTS = [
    ("tariffs-leaf-pair", "(4*square-2*w,8*w-4,2*w)", "(4*square-w,8*w-4,2*w)"),
    ("tariffs-negation-even", "else if width % 2 == 0 { 12*w - 28 }",
     "else if width % 2 == 0 { 12*w - 26 }"),
    ("tariffs-negation-small", "else if w == 6 { 23 }\n", "else if w == 6 { 21 }\n"),
    ("tariffs-negation-qubit", "else if width >= 4 { 1 } else { 0 }", "else { 1 }"),
    # v1.1.0: one adder circuit and one leaf circuit per price.
    ("tariffs-cuccaro-toffoli", "else { (2*e - 3, 1) }", "else { (2*e - 4, 1) }"),
    ("tariffs-gidney-ancilla", "else if gidney { (e - 1, e - 1) }", "else if gidney { (e - 1, 1) }"),
    ("tariffs-signed-orientation", "(if a < b { a } else { b }) + 1", "(if a < b { b } else { a }) + 1"),
    ("tariffs-product-need-row", "x + z + 2*(if x > z { x } else { z })", "x + z + (if x > z { x } else { z })"),
    ("tariffs-triple-holds-p1", "xy + xy + z + 2*(if xy > z { xy } else { z })", "xy + z + 2*(if xy > z { xy } else { z })"),
    ("tariffs-triple-signed-branch-swap", "xy + (if a < b { a + 1 } else { b + 1 })",
     "xy + xy + z + 2*(if xy > z { xy } else { z })"),
    ("tariffs-triple-xy-max", "let xy = x + y;", "let xy = if x > y { x } else { y };"),
    # The leaf is priced for every width up to the bound and refused above it.
    ("tariffs-width-cap-off-by-one", "width as u64 > ARITH_WIDTH_BOUND", "width as u64 > ARITH_WIDTH_BOUND + 1"),
]

# The row law: each mutant is an off-by-one in one of its four places.
CMA_ROWS_MUTANTS = [
    ("cma-rows-whole-off-by-one", "(guards / 2 + 1) * clipped(width - 2)",
     "(guards / 2 + 2) * clipped(width - 2)"),
    ("cma-rows-slice-off-by-one", "clipped(width - 2)\n", "clipped(width - 1)\n"),
    ("cma-rows-tail-off-by-one", "clipped(width - 4 + guards % 2)", "clipped(width - 3 + guards % 2)"),
    ("cma-rows-len-off-by-one", "let len = (tail + 1) / 2;", "let len = (tail + 2) / 2;"),
    ("cma-rows-span-off-by-one", "let span = width.saturating_sub(2);", "let span = width.saturating_sub(1);"),
    ("cma-rows-whole-exec-off-by-one", "let whole = guards / 2 + 1;", "let whole = guards / 2 + 2;"),
    ("cma-need-window-off-by-one", "let window = 2*z + 1;", "let window = 2*z;"),
    ("cma-need-triple-drops-p1", "let products = if triple { (x + y) + (x + y + z) } else { x + z };",
     "let products = if triple { x + y + z } else { x + z };"),
    ("cma-need-carries-off-by-one", "let carries = gradient.saturating_sub(2);", "let carries = gradient.saturating_sub(3);"),
]

# The load-free site law: one mutant per count it returns, the range, and the spec.
LOAD_FREE_SITE_MUTANTS = [
    ("load-free-site-det-keeps-clifford-bits", "let ands = if mixed_rounding { b } else { b - 2 };",
     "let ands = if mixed_rounding { b } else { b };"),
    ("load-free-site-mixed-drops-two", "let ands = if mixed_rounding { b } else { b - 2 };",
     "let ands = if mixed_rounding { b - 2 } else { b - 2 };"),
    ("load-free-site-t-one-short", "Some((ands, 4*ands, b, b - 2))",
     "Some((ands, 4*ands - 1, b, b - 2))"),
    ("load-free-site-resident-low-wires", "Some((ands, 4*ands, b, b - 2))",
     "Some((ands, 4*ands, b - 3, b - 2))"),
    ("load-free-site-transient-low-wires", "Some((ands, 4*ands, b, b - 2))",
     "Some((ands, 4*ands, b, b - 3))"),
    ("load-free-site-range-admits-three", "if catalyst_bits < 4 || catalyst_bits > 64 { return None; }",
     "if catalyst_bits < 3 || catalyst_bits > 64 { return None; }"),
    ("load-free-site-spec-measured-t", "pub open spec fn site_t(b: int, mixed_rounding: bool) -> int { 4*site_ands(b, mixed_rounding) }",
     "pub open spec fn site_t(b: int, mixed_rounding: bool) -> int { 4*site_ands(b, mixed_rounding) + 2 }"),
]

SLICED_SCRATCH_MUTANTS = [
    ("sliced-scratch-sum-dropped", "{ sliced_carry_peak + width + 1 }", "{ sliced_carry_peak + width }"),
    ("sliced-scratch-max-as-min", "max2(sliced_carry_peak, width + 1)", "min2(sliced_carry_peak, width + 1)"),
    ("sliced-scratch-exec-sum-dropped", "sliced_carry_peak + width as u64 + 1\n", "sliced_carry_peak + width as u64\n"),
    ("sliced-scratch-exec-max-as-min", "} else if sliced_carry_peak > negation {", "} else if sliced_carry_peak < negation {"),
]

WIDE_CHECK_MUTANTS = [
    ("wide-certify-count", "let count = if triple { 3*size-2 } else { 2*size-1 };",
     "let count = if triple { 3*size-1 } else { 2*size-1 };"),
    ("wide-shift-cap", "op[2] as u64 <= ARITH_SHIFT_BOUND,", "op[2] as u64 <= ARITH_SHIFT_BOUND + 1,"),
    ("wide-add-shift-cap", "op[4] as u64 <= ARITH_SHIFT_BOUND,", "op[4] as u64 <= ARITH_SHIFT_BOUND + 1,"),
    # The shift helpers must accept every admitted shift.
    ("wide-bits-requires", "fn left(a: &[i8], bits: u32) -> (out: Option<Vec<i8>>)\n    requires bits <= ARITH_SHIFT_BOUND,",
     "fn left(a: &[i8], bits: u32) -> (out: Option<Vec<i8>>)\n    requires bits < ARITH_SHIFT_BOUND,"),
]

COLUMN_CHECK_MUTANTS = [
    ("col-certify-bounds",
     "if k < 2 || k > 64 || pts.len() != checkpoints(k,triple) || !unique(pts) { return false; }",
     "if k < 2 || k > 64 || pts.len() != checkpoints(k,triple) { return false; }"),
]

GUARD_MUTANTS = [
    # v1.1.0 (units.rs): a node's own scratch is its largest single operation.
    ("guard-units-negation-q", "let nq = tariffs::negation_ancilla(width,scratch);",
     "let nq = tariffs::negation_ancilla(width,!scratch);", "units.rs"),
    ("guard-compatible-shave", "else if shave && (scratch || sliced) { 4 }",
     "else if shave && (scratch && sliced) { 4 }"),
    ("guard-seal-nul", "if input[i] == 0 { return None; }", "if false && input[i] == 0 { return None; }"),
    ("guard-compat-drop-exact", "if !exact { 1 }", "if false && !exact { 1 }"),
    ("guard-identical-drop-len", "if left.len() != right.len() { return false; }", "if false && left.len() != right.len() { return false; }"),
    ("guard-reserve-active-only", "            if active[a] == reserve[b] {\n                return false;\n            }", "            if false && active[a] == reserve[b] {\n                return false;\n            }"),
    ("guard-reserve-dup-ignored", "            if reserve[m] == reserve[r] {\n                return false;\n            }", "            if false && reserve[m] == reserve[r] {\n                return false;\n            }"),
    # The root width is the request's, never a fixed literal.
    ("guard-root-pin-2048", "g[0].width as u64 != root", "g[0].width as u64 != 2048", "graph.rs"),
    ("guard-decimal-saturation", "{ root + 1 }", "{ root }", "decimal.rs"),
    ("guard-units-cap", "q <= root + 1", "q <= root + 2", "units.rs"),
]

DIRTY_ADDER_MUTANTS = [
    ("dirty-adder-chain-off-by-one", "2 * (if i > 1 { i - 1 } else { 0int }) + b2i(k0)",
     "2 * (if i > 2 { i - 2 } else { 0int }) + b2i(k0)"),
    ("dirty-adder-ctrl-dropped", "if c { mcx_s(3) } else { 1 }", "1"),
    ("dirty-adder-two-to-one", "2 * ctrl_tof_s(c) + 2 * chain_s(n - 2, true)", "ctrl_tof_s(c) + 2 * chain_s(n - 2, true)"),
    ("dirty-adder-exec-ctrl-tof", "if c { 4 } else { 1 }", "if c { 4 } else { 2 }"),
    ("dirty-adder-exec-two-to-one", "let t2 = 2 * ctrl_tof(ctrl);", "let t2 = ctrl_tof(ctrl);"),
    ("dirty-adder-exec-chain", "let m = if i > 1 { i - 1 } else { 0 };", "let m = if i > 2 { i - 2 } else { 0 };"),
    ("dirty-adder-split-floor", "let l = m / 2 + m % 2;", "let l = m / 2;"),
    ("dirty-adder-fuel-decrement", "stack.push((fuel - 1, l));", "stack.push((fuel, l));"),
    ("dirty-adder-ctrl-mod-add", "2 * carry_s(n, true) + 2 * offset_s(n, true)", "carry_s(n, true) + 2 * offset_s(n, true)"),
]

BORROW_PRIMITIVE_MUTANTS = [
    ("borrow-residue-carry", "else { (width - 1, false, 1) }", "else { (width, false, 0) }"),
    ("borrow-triple-grid", "(sq*w + 2*sq, 2*sq)", "(sq*w + sq, 2*sq)"),
    ("borrow-gidney-peak", "else if gidney { (0, 2*(a as u64) - 1, a) }", "else if gidney { (0, 2*(a as u64) - 1, a - 1) }"),
    ("borrow-gidney-return", "else if gidney { (0, 2*(a as u64) - 1, a) }", "else if gidney { (0, a as u64, a) }"),
    ("borrow-cuccaro-adders", "else { (4*(a as u64) - 2, 0, 1) }", "else { (4*(a as u64) - 4, 0, 0) }"),
    ("borrow-cap", "if width > 65536 { return (0, 0); }", "if width >= 65536 { return (0, 0); }"),
]

NATIVE_GUARDS_MUTANTS = [
    ("ng-iqft-layer", "Some((m + 1 - d, d + 1))", "Some((m - d, d + 1))"),
    ("ng-owner-fits", "pad < cap && need < cap - pad", "pad <= cap && need <= cap - pad"),
]

BUDGET_MUTANTS = [
    ("budget-pool-zero", "if !nonzero { return false; }", "if false && !nonzero { return false; }"),
    ("budget-pool-invalid-guard", "if !check_pool(pool_digits) { return None; }", "if false && !check_pool(pool_digits) { return None; }"),
]

B3_ATLAS_MUTANTS = [
    ("b3-ceil-to-floor", "    q + 1\n}", "    q\n}"),
    ("b3-expected-t-swap", '        t_num: 120_101,\n        t_den: 100,\n    },\n    Atlas {\n        id: AtlasId::Pow2Neg41,\n        rule: "full-run-b3-certified-digits/v1",\n        sha256: "a58a5ebf24fd8a6bb2054ee50452cc6755454667e28ff5223895b5430937f93d",\n        allowance_den: 2_199_023_255_552,\n        t_num: 138_401,', '        t_num: 138_401,\n        t_den: 100,\n    },\n    Atlas {\n        id: AtlasId::Pow2Neg41,\n        rule: "full-run-b3-certified-digits/v1",\n        sha256: "a58a5ebf24fd8a6bb2054ee50452cc6755454667e28ff5223895b5430937f93d",\n        allowance_den: 2_199_023_255_552,\n        t_num: 120_101,'),
    ("b3-drop-ceiling-offset", "let mut v: u128 = den - 1;", "let mut v: u128 = 0;"),
    ("b3-allowance-shrink", "allowance_den: 35_184_372_088_832,", "allowance_den: 17_592_186_044_416,"),
]

GADGET_DAG_MUTANTS = [
    ("dag-measure-under-ctrl", "if under_control && (op_code == 9 || op_code == 2) {\n        return false;\n    }", "if false && under_control && (op_code == 9 || op_code == 2) {\n        return false;\n    }"),
    ("dag-and-dagger-under-ctrl", "if under_control && (op_code == 9 || op_code == 2) {\n        return false;\n    }", "if under_control && op_code == 9 {\n        return false;\n    }"),
    ("dag-ctx-mx-gp-under-ctrl", "if under_control && (uses_mx || !global_phase_exact) {\n        return false;\n    }", "if under_control && uses_mx {\n        return false;\n    }"),
    ("dag-ctx-drop-mx", "if under_control && (uses_mx || !global_phase_exact) {\n        return false;\n    }", "if under_control && !global_phase_exact {\n        return false;\n    }"),
    ("dag-two-ctrl-distinct", "{\n    c0 != c1 && c0 != target && c1 != target\n}", "{\n    c0 != target && c1 != target\n}"),
    ("dag-wire-disjoint-ct", "if !check_pair_disjoint(controls, targets) {\n        return false;\n    }", "if false && !check_pair_disjoint(controls, targets) {\n        return false;\n    }"),
    ("dag-ancilla-balance", "{\n    and_allocs == and_uncomputes && clean_alloc_wires == clean_freed_wires\n}", "{\n    and_allocs == and_uncomputes\n}"),
    ("dag-edge-topo", "{\n    src_pos < dst_pos\n}", "{\n    src_pos <= dst_pos\n}"),
    ("dag-live-t-arith", "let t_arith: u128 = 4u128 * ((toffoli_count as u128) + (and_count as u128));", "let t_arith: u128 = 2u128 * ((toffoli_count as u128) + (and_count as u128));"),
    ("dag-cswap-arity", "if op_code == 3 {\n        return num_controls == 1 && num_targets == 2;\n    }", "if op_code == 3 {\n        return num_controls == 1 && num_targets >= 1;\n    }"),
    ("dag-and-arity", "if op_code == 0 || op_code == 1 || op_code == 2 {\n        return num_controls == 2 && num_targets == 1;\n    }", "if op_code == 0 || op_code == 1 || op_code == 2 {\n        return num_controls >= 1 && num_targets == 1;\n    }"),
    ("dag-live-q-drop-dirty", "let live_q: u64 = base_q + peak_clean_anc + dirty_q;", "let live_q: u64 = base_q + peak_clean_anc;"),
]

RNS_ARITH_S5_MUTANTS = [
    ("rns-compat-drop-mx-coh", "let coh_ok: bool = !req_coherent_ctrl || (prov_coherent_ctrl && prov_global_phase_exact && !prov_uses_mx);", "let coh_ok: bool = !req_coherent_ctrl || (prov_coherent_ctrl && prov_global_phase_exact);"),
    ("rns-compat-drop-adj", "let adj_ok: bool = !req_adjoint || (prov_adjoint && !prov_uses_mx);", "let adj_ok: bool = !req_adjoint || prov_adjoint;"),
    ("rns-ceiling-allow-s3-model", "if has_model_retention || has_vphase_shortcut || uses_mx_unverified {\n        2u8", "if has_model_retention || has_vphase_shortcut || uses_mx_unverified {\n        3u8"),
    ("rns-unary-off1", "let p: u64 = 1u64 << a;\n    Some(p - a - 1u64)\n}\n\n/// 4.", "let p: u64 = 1u64 << a;\n    Some(p - a)\n}\n\n/// 4."),
    ("rns-rolling-off1", "let p: u64 = 1u64 << a;\n    Some(p - a - 1u64)\n}\n\n/// 5.", "let p: u64 = 1u64 << a;\n    Some(p - a)\n}\n\n/// 5."),
    ("rns-rolling-scratch-drop-pw", "Some((p - a - 1u64) + payload_w)", "Some(p - a - 1u64)"),
    ("rns-bilinear-drop-cross", "let s1: u64 = p1 - n1 - 1u64;\n    let s2: u64 = p2 - n2 - 1u64;\n    Some(s1 + s2 + cross_nnz)", "let s1: u64 = p1 - n1 - 1u64;\n    let s2: u64 = p2 - n2 - 1u64;\n    Some(s1 + s2)"),
    ("rns-split-anf-off1", "Some(p_lo + p_hi - a - 2u64)", "Some(p_lo + p_hi - a - 1u64)"),
    ("rns-half-dfs-ands-drop-p2", "let p1: u64 = (1u64 << n1) - n1 - 1u64;\n    let p2: u64 = (1u64 << n2) - n2 - 1u64;\n    Some(p1 + p2)", "let p1: u64 = (1u64 << n1) - n1 - 1u64;\n    let p2: u64 = (1u64 << n2) - n2 - 1u64;\n    Some(p1)"),
    ("rns-half-dfs-anc-drop-stack", "Some(p1 + (n2 - 1u64))", "Some(p1)"),
    ("rns-ucz-a8-wrong", "} else if a == 8u64 {\n        Some(17u64)", "} else if a == 8u64 {\n        Some(16u64)"),
    ("rns-sqrt-strict-lt", "if sq <= val {\n            lo = mid;", "if sq < val {\n            lo = mid;"),
    ("rns-signed-add-off1", "Some(b2 - 1u64)\n}", "Some(b2)\n}"),
    ("rns-trimmed-drop-cap", "let cap: u64 = 1u64 << diff;\n    w1_count <= cap", "let cap: u64 = 1u64 << diff;\n    w1_count <= cap + 1u64"),
    ("rns-lazy-drop-ceil", "let w3: u64 = (r_bits + w3b - 1u64) / w3b;", "let w3: u64 = r_bits / w3b;"),
    ("rns-ctz-div-half", "Some(2u64 * (k_div + 1u64) * step)", "Some((k_div + 1u64) * step)"),
    ("rns-ctz-allow-zero", "&& ctz_t >= 1u64 && ctz_t < ell;", "&& ctz_t <= ell;"),
    ("rns-torus-drop-tg", "let sum_t: u128 = tf + tg;", "let sum_t: u128 = tf;"),
    ("rns-torus-drop-nonwrap", "m_sum < rhs_nw && lhs <= rhs", "lhs <= rhs"),
    ("rns-pool-drop-full", "let flags_ok: bool = is_full_pool && zero_free_for_bases;", "let flags_ok: bool = zero_free_for_bases;"),
    ("rns-coerce-oob-allow", "    if from_enc > 9u8 || to_enc > 9u8 {\n        return 3u8;\n    }", "    if from_enc > 10u8 || to_enc > 10u8 {\n        return 3u8;\n    }"),
    ("rns-coerce-drop-norm", "        4u8 => {\n            if has_normalizer && to_enc == 2u8 { 1u8 } else { 3u8 }\n        }", "        4u8 => {\n            if to_enc == 2u8 { 1u8 } else { 3u8 }\n        }"),
    ("rns-coerce-torus-disallowed", "            } else if to_enc == 6u8 && allow_torus_host {\n                if fixed_torus_unit { 2u8 } else { 1u8 }\n            } else {\n                3u8\n            }\n        }\n        1u8 =>", "            } else if to_enc == 6u8 {\n                if fixed_torus_unit { 2u8 } else { 1u8 }\n            } else {\n                3u8\n            }\n        }\n        1u8 =>"),
    ("rns-coerce-fixed-t1", "            } else if to_enc == 6u8 && allow_torus_host {\n                if fixed_torus_unit { 2u8 } else { 1u8 }\n            } else {\n                3u8\n            }\n        }\n        3u8 =>", "            } else if to_enc == 6u8 && allow_torus_host {\n                if fixed_torus_unit { 1u8 } else { 1u8 }\n            } else {\n                3u8\n            }\n        }\n        3u8 =>"),
    ("rns-coerce-torus-self-disallowed", "    if from_enc == 6u8 && to_enc == 6u8 {\n        if !allow_torus_host {\n            return 3u8;\n        }", "    if from_enc == 6u8 && to_enc == 6u8 {\n        if false && !allow_torus_host {\n            return 3u8;\n        }"),
    ("rns-coerce-torus-self-fixed", "        if fixed_torus_unit {\n            return 2u8;\n        }\n        return 0u8;", "        if fixed_torus_unit {\n            return 0u8;\n        }\n        return 0u8;"),
    ("rns-unified-allow-t3", "    if coercion_tier >= 3u8 || agg_basis_rank > 6u8 {\n        return false;\n    }", "    if coercion_tier >= 4u8 || agg_basis_rank > 6u8 {\n        return false;\n    }"),
    ("rns-unified-model-s3", "    } else if agg_basis_rank == 2u8 || coercion_tier == 2u8 || uses_mx_unverified {\n        2u8\n    } else if used_fallback {\n        4u8\n    } else {\n        5u8\n    };\n    claimed_rank <= cap", "    } else if agg_basis_rank == 2u8 || coercion_tier == 2u8 || uses_mx_unverified {\n        3u8\n    } else if used_fallback {\n        4u8\n    } else {\n        5u8\n    };\n    claimed_rank <= cap"),
    ("rns-inj-allow-stage4", "    if r_injection_stage == R_INJECT_STAGE4_CRT {\n        return false;\n    }", "    if r_injection_stage == R_INJECT_STAGE4_CRT {\n        return true;\n    }"),
    ("rns-inj-rand-allow-none", "    if is_random_unit {\n        r_injection_stage == R_INJECT_STAGE1_WINDOW0\n    } else {\n        r_injection_stage == R_INJECT_NONE_R1\n    }", "    if is_random_unit {\n        r_injection_stage <= R_INJECT_STAGE1_WINDOW0\n    } else {\n        r_injection_stage == R_INJECT_NONE_R1\n    }"),
    ("rns-corr-allow-offset", "    if correlated_windows {\n        lane_mode == LANE_MODE_TRIMMED_UNSIGNED\n    } else {\n        true\n    }", "    if correlated_windows {\n        lane_mode <= LANE_MODE_TRIMMED_UNSIGNED\n    } else {\n        true\n    }"),
    ("rns-ret-abel-drop-fallback-s4", "        let cap: u8 = if has_vphase_shortcut { 2u8 } else if used_fallback { 4u8 } else { 5u8 };\n        return claimed_rank <= cap;", "        let cap: u8 = if has_vphase_shortcut { 2u8 } else { 5u8 };\n        return claimed_rank <= cap;"),
    ("rns-ret-promote-eqa5-s3", "    if retention_mode == RETENTION_MODE_EQ_A5_REFUTED_S2 {\n        return claimed_rank <= 2u8;\n    }", "    if retention_mode == RETENTION_MODE_EQ_A5_REFUTED_S2 {\n        return claimed_rank <= 3u8;\n    }"),
    ("rns-ret-drop-stage1-s5", "        || (is_random_unit && r_injection_stage != R_INJECT_STAGE1_WINDOW0)\n    {\n        2u8", "        || false\n    {\n        2u8"),
    ("rns-pmin-ge-half", "    if t_mod < 2u64 || t_mod > MAX_ABEL_T {\n        return false;\n    }\n    p_min_lower > t_mod / 2u64", "    if t_mod < 2u64 || t_mod > MAX_ABEL_T {\n        return false;\n    }\n    p_min_lower >= t_mod / 2u64"),
    ("rns-abel-drop-c-const", "    let bracket_q32: u128 = (log2_inv_u_q32 as u128) + (Q32_C_ABEL_OVER_LN2_HI as u128);", "    let bracket_q32: u128 = log2_inv_u_q32 as u128;"),
    ("rns-abel-drop-log2", "    let bracket_q32: u128 = (log2_inv_u_q32 as u128) + (Q32_C_ABEL_OVER_LN2_HI as u128);", "    let bracket_q32: u128 = Q32_C_ABEL_OVER_LN2_HI as u128;"),
    ("rns-abel-floor-div", "    let raw_b_q32: u128 = (prod + (Q48_ONE - 1u128)) / Q48_ONE;", "    let raw_b_q32: u128 = prod / Q48_ONE;"),
    ("rns-abel-pkeep-w-floor", "    let w_ppb: u128 = (w128 * ppb + (t128 - 1u128)) / t128;", "    let w_ppb: u128 = (w128 * ppb) / t128;"),
    ("rns-abel-pkeep-drop-r-batch", "    let batch_loss: u128 = r128 * (w_ppb + delta_u);", "    let batch_loss: u128 = w_ppb + delta_u;"),
    ("rns-abel-pkeep-drop-r-rej", "    let r_delta: u128 = r128 * delta_u;", "    let r_delta: u128 = delta_u;"),
    ("rns-abel-pkeep-allow-zero", "            claimed_p_keep_ppb >= 1u64 && claimed_p_keep_ppb <= cap", "            claimed_p_keep_ppb <= cap"),
]

F2_PHASE_MUTANTS = [
    ("f2-dims-q63", "num_qubits >= 1u64 && num_qubits <= 62u64", "num_qubits >= 1u64 && num_qubits <= 63u64"),
    ("f2-op-allow-mx-coh", "if require_coherent_control && is_mx_family {\n        return false;\n    }", "if false && require_coherent_control && is_mx_family {\n        return false;\n    }"),
    ("f2-op-allow-and-dag-coh", "let is_mx_family: bool = if op_code == 4u8 || op_code == 9u8 || op_code == 10u8 || op_code == 11u8 || op_code == 12u8 {", "let is_mx_family: bool = if op_code == 9u8 || op_code == 10u8 || op_code == 11u8 || op_code == 12u8 {"),
    ("f2-monomial-cls-swap", "} else if mask == 0u128 {\n        0u8", "} else if mask == 0u128 {\n        1u8"),
    ("f2-verdict-drop-dirty", "if dirty_ancillas != 0u64 || data_dep_terms != 0u64 {", "if data_dep_terms != 0u64 {"),
    ("f2-verdict-drop-coh-gp", "let need_gp: bool = if require_exact_global_phase || require_coherent_control {", "let need_gp: bool = if require_exact_global_phase {"),
    ("f2-mul-budget-off1", "prod <= 250_000u64 - used_steps", "prod <= 250_001u64 - used_steps"),
]

ORDER_FINDING_S5_MUTANTS = [
    ("of-words-cyclo-conj-sign", "1u8 => (3u8, true),", "1u8 => (3u8, false),"),
    ("of-words-cyclo-mul-wrap", "if s < 4u8 { (s, false) } else { (s - 4u8, true) }", "if s < 4u8 { (s, false) } else { (s - 4u8, false) }"),
    ("of-words-phase-sign-flip", "let half_turn: bool = p >= 4u8;", "let half_turn: bool = p < 4u8;"),
    ("of-words-angle-wrap-drop", "let num_red: u64 = raw_num % period;", "let num_red: u64 = raw_num;"),
    ("of-words-inward-sqrt", "if sq < n128 {\n            return false;\n        }", "if sq > n128 {\n            return false;\n        }"),
    ("of-words-bigint-ceil-drop-ge",
     "if n_is_zero {\n        out_is_zero\n    } else {\n        !out_is_zero && out_sq_ge_n && prev_sq_lt_n\n    }",
     "if n_is_zero {\n        out_is_zero\n    } else {\n        !out_is_zero && prev_sq_lt_n\n    }"),
    ("of-ch14-inward-choi-shift", "let ulp_margin: u32 = 1u32 << ulp_shift;", "let ulp_margin: u32 = 0u32;"),
    ("of-ch14-weight-gt-one", "if num == 0u64 || num > den {", "if num == 0u64 {"),
    ("of-ch14-cost-drop-sum", "lo_le_hi && hi_le_worst && ancilla == 1u64 && sum_one", "lo_le_hi && hi_le_worst && ancilla == 1u64"),
    ("of-ch14-t-count-s-gate", "83u8 => Some((CH14_OP_S, 0u8, 0u8)),", "83u8 => Some((CH14_OP_S, 0u8, 1u8)),"),
    ("of-ccx14-t-mult-off-by-one", "Some(ccx_count * 7u64)", "Some(ccx_count * 6u64)"),
    ("of-ccx14-program-gate-swap-idx2", "2u8 => (CCX_OP_TDG, 2u8, 0u8),", "2u8 => (CCX_OP_T, 2u8, 0u8),"),
    ("of-ccx14-cnot-self-wire", "w0 < 3u8 && w1 < 3u8 && w0 != w1", "w0 < 3u8 && w1 < 3u8"),
    ("of-ccx14-phase-drop-mod8", "(phase_mod8 % 8u8) == expected_phase", "true"),
    ("of-cost-prefix-drop", "let camp_ands: u128 = match checked_mul_u128_s5(per_run_ands, prefix_m as u128) {", "let camp_ands: u128 = match checked_mul_u128_s5(per_run_ands, 1u128) {"),
    ("of-cost-live-gt-disjoint", "    if live_q > disjoint_q {\n        return None;\n    }\n    if toffoli_to_t != 4u64 && toffoli_to_t != 7u64 {", "    if false && live_q > disjoint_q {\n        return None;\n    }\n    if toffoli_to_t != 4u64 && toffoli_to_t != 7u64 {"),
    ("of-cost-peb-fu-weight", "let fu_w: u128 = 2u128 * (fu as u128);", "let fu_w: u128 = 1u128 * (fu as u128);"),
    ("of-cost-drop-err-budget", "if !err_le_budget {\n        return None;\n    }", "if false && !err_le_budget {\n        return None;\n    }"),
    ("of-codec-allow-float-dot", "{\n    b == 0x2Du8 || (0x30u8 <= b && b <= 0x39u8)\n}", "{\n    b == 0x2Du8 || b == 0x2Eu8 || (0x30u8 <= b && b <= 0x39u8)\n}"),
    ("of-codec-depth-off-by-one", "if depth > max_depth {\n        return false;\n    }", "if max_depth < u64::MAX && depth > max_depth + 1u64 {\n        return false;\n    }"),
]

OP_IR_MUTANTS = [
    ("opir-kind-allow-zero",
     "op_kind >= OP_KIND_MIN && op_kind <= OP_KIND_MAX",
     "op_kind <= OP_KIND_MAX"),
    ("opir-meas-drop-gidney",
     "pub fn op_is_measurement_or_ghost(op_kind: u8) -> (is_meas: bool)\n    ensures\n        is_meas <==> op_is_measurement_or_ghost_spec(op_kind),\n{\n    op_kind == OP_GIDNEY_ADD\n        || op_kind == OP_SEMICLASSICAL_QFT\n        || op_kind == OP_SPOOKY_GHOST_MEASURE\n}",
     "pub fn op_is_measurement_or_ghost(op_kind: u8) -> (is_meas: bool)\n    ensures\n        is_meas <==> op_is_measurement_or_ghost_spec(op_kind),\n{\n    op_kind == OP_SEMICLASSICAL_QFT\n        || op_kind == OP_SPOOKY_GHOST_MEASURE\n}"),
    ("opir-wf-allow-meas-under-ctrl",
     "if under_coherent_control && is_meas {\n        return false;\n    }",
     "if false && under_coherent_control && is_meas {\n        return false;\n    }"),
    ("opir-wf-drop-two-ctrl-distinct",
     "if op_kind == OP_ORDERED_TWO_CTRL_MOD_STEP {\n        if ordered_ctrl_sense != CTRL_SENSE_STANDARD_C0_C1\n            && ordered_ctrl_sense != CTRL_SENSE_SWAPPED_C1_C0\n        {\n            return false;\n        }\n        if ctrl0_reg == ctrl1_reg || ctrl0_reg == target_reg || ctrl1_reg == target_reg {\n            return false;\n        }",
     "if op_kind == OP_ORDERED_TWO_CTRL_MOD_STEP {\n        if ordered_ctrl_sense != CTRL_SENSE_STANDARD_C0_C1\n            && ordered_ctrl_sense != CTRL_SENSE_SWAPPED_C1_C0\n        {\n            return false;\n        }\n        if ctrl0_reg == target_reg || ctrl1_reg == target_reg {\n            return false;\n        }"),
    ("opir-wf-drop-stage1-zero-oh",
     "if op_kind == OP_STAGE1_WINDOW0_RNS_MUL {\n        if toffoli_and_each != 0u64 || rotations_each != 0u64 || live_ancilla_peak != 0u64 {\n            return false;\n        }\n    }",
     "if op_kind == OP_STAGE1_WINDOW0_RNS_MUL {\n        if rotations_each != 0u64 {\n            return false;\n        }\n    }"),
    ("opir-total-t-2x-instead-4x",
     "let t_tof: u128 = 4u128 * toffoli_and_total;",
     "let t_tof: u128 = 2u128 * toffoli_and_total;"),
    ("opir-two-ctrl-swap-sym",
     "let eff0_a: u8 = if sense_a == CTRL_SENSE_STANDARD_C0_C1 { c0_a } else { c1_a };\n    let eff1_a: u8 = if sense_a == CTRL_SENSE_STANDARD_C0_C1 { c1_a } else { c0_a };",
     "let eff0_a: u8 = c0_a;\n    let eff1_a: u8 = c1_a;"),
    ("opir-step-acc-drop-peak-max",
     "let next_anc: u64 = if op_anc > acc_peak_anc { op_anc } else { acc_peak_anc };",
     "let next_anc: u64 = acc_peak_anc;"),
]

TOOMCOOK_FAST_MUTANTS = [
    ("tcf-dot-len-mismatch",
     "if n != inv_t_row.len() {\n        return (false, 0i128);\n    }",
     "if n != inv_t_row.len() {\n        return (true, 0i128);\n    }"),
    ("tcf-inv-entry-zero-scale",
     "if scale_d == 0i128 {\n        return false;\n    }",
     "if false && scale_d == 0i128 {\n        return false;\n    }"),
    ("tcf-by-inv-drop-diag",
     "let expected: i128 = if i == j { scale_d } else { 0i128 };",
     "let expected: i128 = 0i128;"),
    ("tcf-width-lo-le",
     "lo < demand",
     "lo <= demand"),
    ("tcf-dom-drop-top",
     "    ensures\n        ok <==> row_summary_dominates_spec(pos_lo_a, neg_lo_a, top_a, pos_lo_b, neg_lo_b, top_b),\n{\n    pos_lo_a >= pos_lo_b && neg_lo_a >= neg_lo_b && top_a >= top_b\n}",
     "    ensures\n        ok <==> row_summary_dominates_spec(pos_lo_a, neg_lo_a, top_a, pos_lo_b, neg_lo_b, top_b),\n{\n    pos_lo_a >= pos_lo_b && neg_lo_a >= neg_lo_b\n}"),
    ("tcf-demand-drop-plus1",
     "let hi_term: u128 = match hi_sum.checked_add(1u128) {",
     "let hi_term: u128 = match hi_sum.checked_add(0u128) {"),
    ("tcf-add-step-drop-neg",
     "let expected_opt: Option<i128> = if sign_neg {\n            dst_before[j].checked_sub(src[j])\n        } else {\n            dst_before[j].checked_add(src[j])\n        };",
     "let expected_opt: Option<i128> = dst_before[j].checked_add(src[j]);"),
    ("tcf-shiftr-drop-eq",
     "if prod != row_before[j] {\n                    return false;\n                }",
     "if false && prod != row_before[j] {\n                    return false;\n                }"),
    ("tcf-rect-points-pp-plus1",
     "    let expected: usize = if triple {\n        (kx as usize) + (ky as usize) + (kz as usize) - 2usize\n    } else {\n        (kx as usize) + (kz as usize) - 1usize\n    };",
     "    let expected: usize = if triple {\n        (kx as usize) + (ky as usize) + (kz as usize) - 2usize\n    } else {\n        (kx as usize) + (kz as usize)\n    };"),
    ("tcf-rect-points-ptp-plus1",
     "    let dim: usize = if triple {\n        (kx as usize) + (ky as usize) + (kz as usize) - 2usize\n    } else {\n        (kx as usize) + (kz as usize) - 1usize\n    };",
     "    let dim: usize = if triple {\n        (kx as usize) + (ky as usize) + (kz as usize) - 1usize\n    } else {\n        (kx as usize) + (kz as usize) - 1usize\n    };"),
]

WINDOWED_MUTANTS = [
    ("wnd-width-lo-minus1",
     "if w < MIN_WINDOW_WIDTH || w > MAX_WINDOW_WIDTH {",
     "if w < MIN_WINDOW_WIDTH - 1 || w > MAX_WINDOW_WIDTH {"),
    ("wnd-width-hi-plus1",
     "if w < MIN_WINDOW_WIDTH || w > MAX_WINDOW_WIDTH {",
     "if w < MIN_WINDOW_WIDTH || w > MAX_WINDOW_WIDTH + 1 {"),
    ("wnd-count-bound-plus1",
     "if cnt > max_windows as u64 {",
     "if cnt > max_windows as u64 + 1 {"),
    ("wnd-sum-check-dropped",
     "if bits != exponent_bits as u64 {",
     "if false && bits != exponent_bits as u64 {"),
    ("wnd-early-exit-off-by-one",
     "if nb > exponent_bits as u64 {",
     "if nb >= exponent_bits as u64 {"),
    ("wnd-swap-exponent-off-by-one",
     "(c as u32) - (swap_bits as u32)",
     "(c as u32) + 1u32 - (swap_bits as u32)"),
    ("wnd-swap-block-off-by-one",
     "match pow2_checked(swap_bits as u32) {",
     "match pow2_checked(swap_bits as u32 + 1u32) {"),
    ("wnd-erase-term-dropped",
     "    l.checked_add(e)\n",
     "    l.checked_add(0u128)\n"),
    ("wnd-checked-to-wrapping",
     "    s.checked_mul(4u128)\n}",
     "    Some(s.wrapping_mul(4u128))\n}"),
    ("wnd-erase-ceil-to-floor",
     "let hi_e: u32 = ((c as u32) + 1u32) / 2u32;",
     "let hi_e: u32 = (c as u32) / 2u32;"),
    ("wnd-lookup-minus2-to-minus1",
     "let p_sub: u128 = if p >= 2u128 { p - 2u128 } else { 0u128 };",
     "let p_sub: u128 = if p >= 2u128 { p - 1u128 } else { 0u128 };"),
    ("wnd-pow2-overflow-silent",
     "                return None;\n            },\n        }\n        i = i + 1;",
     "                return Some(acc);\n            },\n        }\n        i = i + 1;"),
]


CENSUS_BUDGET_MUTANTS = [
    ("census-charge-after-work",
     "        if next > self.cap {\n            return Err(());\n        }\n        self.spent = next;\n        Ok(())",
     "        self.spent = next;\n        if next > self.cap {\n            return Err(());\n        }\n        Ok(())"),
    ("census-charge-saturating",
     "            Some(x) => x,\n            None => return Err(()),\n        };\n        if next > self.cap {",
     "            Some(x) => x,\n            None => u128::MAX,\n        };\n        if next > self.cap {"),
    ("census-cap-constant-in-width",
     "    let w = width as u128;\n    assert(w * w <= u64::MAX",
     "    let w = 2048u128;\n    assert(w * w <= u64::MAX"),
]


QUOTIENT_WIDTH_MUTANTS = [
    ("quotient-index-width-off-by-one",
     "        cur = cur / 2;\n        acc = acc + 1;",
     "        cur = cur / 2;\n        acc = acc + 2;"),
    ("quotient-scratch-readded",
     "    let iw = index_width(work);\n    iw.checked_add(2)",
     "    let iw = index_width(work);\n    iw.checked_add(work)"),
    ("quotient-peak-summed",
     "    let r3 = match r2.checked_add(1) {\n        Some(v) => v,\n        None => return None,\n    };\n    let regs = match r3.checked_add(1) {",
     "    let r3 = match r2.checked_add(2) {\n        Some(v) => v,\n        None => return None,\n    };\n    let regs = match r3.checked_add(1) {"),
    ("split-drop-carry-bit",
     "    let r4 = match r3.checked_add(1) {",
     "    let r4 = match r3.checked_add(0) {"),
    ("split-half-width-off-by-one",
     "    let half = scratch / 2;",
     "    let half = (scratch / 2) + 1;"),
    ("split-lifetimes-summed",
     "    let step4_peak = if half_lo_peak >= half_hi_peak {\n        half_lo_peak\n    } else {\n        half_hi_peak\n    };",
     "    let step4_peak = half_lo_peak.saturating_add(half_hi_peak);"),
]


DESIGN_FOLD_MUTANTS = [
    ("seq-peak-sum",
     "                peak: if a.peak >= v.peak {\n                    a.peak\n                } else {\n                    v.peak\n                },",
     "                peak: match a.peak.checked_add(v.peak) {\n                    Some(x) => x,\n                    None => return None,\n                },"),
    ("seq-live-sum",
     "                live: if a.live >= v.live {\n                    a.live\n                } else {\n                    v.live\n                },",
     "                live: match a.live.checked_add(v.live) {\n                    Some(x) => x,\n                    None => return None,\n                },"),
    ("par-peak-sum",
     "                peak: if p1 >= p2 {\n                    p1\n                } else {\n                    p2\n                },",
     "                peak: match a.peak.checked_add(v.peak) {\n                    Some(x) => x,\n                    None => return None,\n                },"),
    ("par-peak-drop-live",
     "        let p1 = match a.peak.checked_add(v.live) {",
     "        let p1 = match a.peak.checked_add(0u64) {"),
    ("par-live-max",
     "        let live = match a.live.checked_add(v.live) {\n            Some(x) => x,\n            None => return None,\n        };",
     "        let live = if a.live >= v.live {\n            a.live\n        } else {\n            v.live\n        };"),
    ("repeat-peak-times-k",
     "        Some(Val { t_num, toffoli, peak: a.peak, live: a.live, dep })",
     "        Some(Val { t_num, toffoli, peak: match a.peak.checked_mul(x) { Some(y) => y, None => return None }, live: a.live, dep })"),
    ("repeat-drop-mult",
     "        let t_num = match a.t_num.checked_mul(x as u128) {",
     "        let t_num = match a.t_num.checked_mul(1u128) {"),
    ("treenode-frame-dropped",
     "        let peak = match a.peak.checked_add(x) {",
     "        let peak = match a.peak.checked_add(0u64) {"),
    ("treenode-live-frame-dropped",
     "        let live = match a.live.checked_add(x) {",
     "        let live = match a.live.checked_add(0u64) {"),
    ("treenode-arity-dropped",
     "        Some((4, p1 as u64, fr))",
     "        Some((4, 2, fr))"),
    ("treenode-arity-min",
     "        if p1 < 2 {",
     "        if p1 < 1 {"),
    ("ceil-floor",
     "                        q + 1",
     "                        q"),
    ("ceil-off-by-one",
     "                    if r0 == 0 {",
     "                    if r0 != 0 {"),
    ("overflow-saturate",
     "    let t_num = match a.t_num.checked_add(v.t_num) {\n        Some(x) => x,\n        None => return None,\n    };",
     "    let t_num = match a.t_num.checked_add(v.t_num) {\n        Some(x) => x,\n        None => u128::MAX,\n    };"),
    ("depth-off-by-one",
     "                if d == MAX_FOLD_DEPTH {",
     "                if d == MAX_FOLD_DEPTH + 1 {"),
    ("arity-accept-zero",
     "    } else if tag == 1 || tag == 2 {\n        if p1 >= 1 {\n            Some((2, p1 as u64, 0))",
     "    } else if tag == 1 || tag == 2 {\n        if p1 >= 0 {\n            Some((2, p1 as u64, 0))"),
    ("overlay-drop-child",
     "    } else if tag == 9 {\n        if avail < 3 {\n            None\n        } else {\n            Some((3, 1, 0))\n        }",
     "    } else if tag == 9 {\n        if avail < 3 {\n            None\n        } else {\n            Some((3, 0, 0))\n        }"),
    ("node-index-unchecked",
     "        if (p1 as usize) < n_nodes {",
     "        if (p1 as usize) <= n_nodes {"),
    ("treenode-peak-chained-sum",
     "                peak: if a.peak >= v.peak {\n                    a.peak\n                } else {\n                    v.peak\n                },",
     "                peak: if tag == 6 {\n                    match a.peak.checked_add(v.peak) {\n                        Some(x) => x,\n                        None => return None,\n                    }\n                } else if a.peak >= v.peak {\n                    a.peak\n                } else {\n                    v.peak\n                },"),
    ("treenode-own-dropped",
     "    } else {\n        Some(\n            Val {\n                t_num,\n                toffoli,\n                peak: if a.peak >= v.peak {",
     "    } else {\n        if tag == 6 && a.t_num == 0 && a.toffoli == 0 && a.peak == 0 && a.live == 0 && a.dep == 0 {\n            return Some(Val { t_num: a.t_num, toffoli: a.toffoli, peak: a.peak, live: a.live, dep });\n        }\n        Some(\n            Val {\n                t_num,\n                toffoli,\n                peak: if a.peak >= v.peak {"),
    ("ceil-per-node",
     "                v = leaf;",
     "                v = Val {\n                    t_num: if leaf.t_num % t_den == 0 {\n                        leaf.t_num / t_den\n                    } else {\n                        leaf.t_num / t_den + 1\n                    },\n                    toffoli: leaf.toffoli,\n                    peak: leaf.peak,\n                    live: leaf.live,\n                    dep: leaf.dep,\n                };"),
    ("child-not-consumed",
     "                f0.rem = f0.rem - 1;",
     "                f0.rem = f0.rem;"),
]

# Proof mutants of the linear-QFT, in-place modmul and seven-angle kernels.
MB_LINEAR_QFT_MUTANTS = [
    ('mbqft-drop-causal-depth',
     'if reads_record_up_to > available_meas_depth {\n        return MB_QFT_ERR_CAUSALITY;\n    }',
     'if false && reads_record_up_to > available_meas_depth {\n        return MB_QFT_ERR_CAUSALITY;\n    }'),
    ('mbqft-drop-par-block',
     'if in_par_block {\n        return MB_QFT_ERR_CAUSALITY;\n    }',
     'if false && in_par_block {\n        return MB_QFT_ERR_CAUSALITY;\n    }'),
    ('mbqft-drop-coherent-ctrl',
     'if under_coherent_control {\n        return MB_QFT_ERR_UNDER_COHERENT_CONTROL;\n    }',
     'if false && under_coherent_control {\n        return MB_QFT_ERR_UNDER_COHERENT_CONTROL;\n    }'),
    ('mbqft-drop-adjoint-ban',
     'if requires_adjoint {\n        return MB_QFT_ERR_ADJOINT_OF_MEASUREMENT;\n    }',
     'if false && requires_adjoint {\n        return MB_QFT_ERR_ADJOINT_OF_MEASUREMENT;\n    }'),
    ('mbqft-drop-fresh-rng',
     'if !fresh_rng {\n            return MB_QFT_ERR_SEED_NOT_FRESH;\n        }',
     'if false && !fresh_rng {\n            return MB_QFT_ERR_SEED_NOT_FRESH;\n        }'),
    ('mbqft-drop-rng-stream-id',
     'if rng_stream_id == 0u64 {\n            return MB_QFT_ERR_SEED_NOT_FRESH;\n        }',
     'if false && rng_stream_id == 0u64 {\n            return MB_QFT_ERR_SEED_NOT_FRESH;\n        }'),
    ('mbqft-drop-m-mod4',
     'if m < 4u64 || m > MAX_MB_QFT_M || m % 4u64 != 0u64 {\n            return None;\n        }',
     'if m < 4u64 || m > MAX_MB_QFT_M {\n            return None;\n        }'),
    ('mbqft-drop-w0-upper',
     'if w_0 < 1u64 || w_0 > p {\n        return None;\n    }',
     'if w_0 < 1u64 {\n        return None;\n    }'),
    ('mbqft-drop-alpha-lt-tau',
     'if !mb_qft_lemma42_transition_ok(w_0, p, tau_num, tau_den) {\n            return MB_QFT_ERR_PARAM_RANGE;\n        }',
     'if false && !mb_qft_lemma42_transition_ok(w_0, p, tau_num, tau_den) {\n            return MB_QFT_ERR_PARAM_RANGE;\n        }'),
    ('mbqft-drop-eps-budget',
     'if lhs_err > rhs_bud {\n        return MB_QFT_ERR_ERROR_BUDGET_EXCEEDED;\n    }',
     'if false && lhs_err > rhs_bud {\n        return MB_QFT_ERR_ERROR_BUDGET_EXCEEDED;\n    }'),
    ('mbqft-promote-constant-overhead-s3',
     '    if compilation_mode == COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL {\n        return claimed_rank <= 2u8;\n    }',
     '    if compilation_mode == COMPILE_ZTKGG26_CONSTANT_OVERHEAD_MODEL {\n        return claimed_rank <= 3u8;\n    }'),
    ('mbqft-promote-asymptotic-expander-s3',
     '    if mode == MODE_BREEDING_FACTORY && !explicit_expander_verified {\n        return claimed_rank <= 2u8;\n    }',
     '    if mode == MODE_BREEDING_FACTORY && !explicit_expander_verified {\n        return claimed_rank <= 3u8;\n    }'),
    ('mbqft-qlive-modeb-wrong-coeff',
     'let bank_q: u64 = if double_buffered {\n            12u64 * mb\n        } else {\n            6u64 * mb\n        };',
     'let bank_q: u64 = if double_buffered {\n            12u64 * mb\n        } else {\n            3u64 * mb\n        };'),
    ('mbqft-ntof-breeding-drop-4md',
     '3u128 * m128 + 4u128 * m128 * d128',
     '3u128 * m128'),
    ('mbqft-trunc-drop-4pi-factor',
     'let four_pi: u128 = 4u128 * PI_HI_NUM;',
     'let four_pi: u128 = 2u128 * PI_HI_NUM;'),
    ('mbqft-tvd-drop-half',
     'let tvd_den: u128 = 2u128 * scale_den;',
     'let tvd_den: u128 = scale_den;'),
    ('mbqft-t-total-allow-zero-t-per-rot',
     'if n_rot > 0u128 && t_per_rot == 0u64 {\n        return None;\n    }',
     'if false && n_rot > 0u128 && t_per_rot == 0u64 {\n        return None;\n    }'),
    ('mbqft-decay-allow-zero-modeb',
     'if mode == MODE_BREEDING_FACTORY && decay_num == 0u128 {\n        return None;\n    }',
     'if false && mode == MODE_BREEDING_FACTORY && decay_num == 0u128 {\n        return None;\n    }'),
    ('mbqft-drop-decoder-item',
     '    let sum1: u128 = match checked_add_u128(trunc_scaled, fact_scaled) {',
     '    let sum1: u128 = match checked_add_u128(trunc_scaled, 0u128) {'),
    ('mbqft-alpha-le-tau',
     '    if lhs < rhs {',
     '    if lhs <= rhs {'),
    ('mbqft-per-site-ceil-expected-t',
     '    let t_ceil: u128 = ceil_div_u128(total_num, t_den);',
     '    let t_ceil: u128 = ceil_div_u128(site_t_num, t_den) * (n_sites as u128);'),
]
IP_MODMUL_MUTANTS = [
    ('ipmul-width-bounds-drop-max',
     'n >= MIN_MODULUS_BITS && n <= MAX_MODULUS_BITS',
     'n >= MIN_MODULUS_BITS'),
    ('ipmul-width-bounds-allow-n1',
     'n >= MIN_WITNESS_BITS && n < MIN_MODULUS_BITS',
     'n >= 1u64 && n < MIN_MODULUS_BITS'),
    ('ipmul-unit-witness-allow-even',
     'if n_val < 3u64 || (n_val % 2u64) != 1u64 {',
     'if n_val < 3u64 {'),
    ('ipmul-dialog-approx-promote-s5',
     '    } else if variant == VARIANT_DIALOG_APPROX {\n        if adder_kind == ADDER_CUCCARO_CLEAN {\n            (true, ASSURANCE_S4, BASIS_BOUND)',
     '    } else if variant == VARIANT_DIALOG_APPROX {\n        if adder_kind == ADDER_CUCCARO_CLEAN {\n            (true, ASSURANCE_S5, BASIS_BOUND)'),
    ('ipmul-dialog-approx-gidney-promote-s4',
     '    } else if variant == VARIANT_DIALOG_APPROX {\n        if adder_kind == ADDER_CUCCARO_CLEAN {\n            (true, ASSURANCE_S4, BASIS_BOUND)\n        } else if adder_kind == ADDER_GIDNEY_MX {\n            (true, ASSURANCE_S2, BASIS_MODEL)',
     '    } else if variant == VARIANT_DIALOG_APPROX {\n        if adder_kind == ADDER_CUCCARO_CLEAN {\n            (true, ASSURANCE_S4, BASIS_BOUND)\n        } else if adder_kind == ADDER_GIDNEY_MX {\n            (true, ASSURANCE_S4, BASIS_BOUND)'),
    ('ipmul-dialog-approx-drop-gidney-carry',
     'let carry_ws: u64 = if adder_kind == ADDER_GIDNEY_MX { n } else { 0u64 };',
     'let carry_ws: u64 = 0u64;'),
    ('ipmul-beauregard-draper-one-word-per-cphase',
     '        let fm: u128 = 12u128 * m128;',
     '        let fm: u128 = 4u128 * m128;'),
    ('ipmul-beauregard-gidney-promote-s4',
     '        } else if adder_kind == ADDER_GIDNEY_MX {\n            (true, ASSURANCE_S2, BASIS_MODEL)\n        } else {\n            (false, 0u8, 0u8)\n        }\n    } else {\n        (false, 0u8, 0u8)\n    }',
     '        } else if adder_kind == ADDER_GIDNEY_MX {\n            (true, ASSURANCE_S4, BASIS_BOUND)\n        } else {\n            (false, 0u8, 0u8)\n        }\n    } else {\n        (false, 0u8, 0u8)\n    }'),
    ('ipmul-beauregard-qft-uncert-promote-s4',
     '        } else if adder_kind == ADDER_QFT_DRAPER {\n            if has_certified_synthesis_bound {\n                (true, ASSURANCE_S4, BASIS_BOUND)\n            } else {\n                (true, ASSURANCE_S2, BASIS_MODEL)\n            }',
     '        } else if adder_kind == ADDER_QFT_DRAPER {\n            if has_certified_synthesis_bound {\n                (true, ASSURANCE_S4, BASIS_BOUND)\n            } else {\n                (true, ASSURANCE_S4, BASIS_BOUND)\n            }'),
    ('ipmul-admissible-allow-approx-exact',
     '        if require_worst_case_exact {\n            return ERR_EXACTNESS_MISMATCH;\n        }',
     '        if false && require_worst_case_exact {\n            return ERR_EXACTNESS_MISMATCH;\n        }'),
    ('ipmul-admissible-allow-mx-coherent',
     '        if !global_phase_exact || variant == VARIANT_DIALOG_APPROX || adder_kind == ADDER_GIDNEY_MX {',
     '        if !global_phase_exact || variant == VARIANT_DIALOG_APPROX {'),
    ('ipmul-reserve-alias-drop-ar',
     '    if !disj_ar || !disj_ro || !disj_ao {\n        return ERR_RESERVE_REGISTER_ALIAS;\n    }',
     '    if !disj_ro || !disj_ao {\n        return ERR_RESERVE_REGISTER_ALIAS;\n    }'),
    ('ipmul-reserve-cost-absorb',
     '    (true, base_q + reserve_extra)\n}',
     '    (true, base_q)\n}'),
    ('ipmul-drop-bennett-wrap',
     '    if !has_bennett_wrap || (under_coherent_control && !inside_outer_ctrl) {\n        return ERR_DIRTY_GARBAGE_LEAK;\n    }',
     '    if under_coherent_control && !inside_outer_ctrl {\n        return ERR_DIRTY_GARBAGE_LEAK;\n    }'),
    ('ipmul-drop-canonical-mod',
     '    if !output_canonical_mod_n {\n        return ERR_NON_CANONICAL_MOD;\n    }',
     '    if false && !output_canonical_mod_n {\n        return ERR_NON_CANONICAL_MOD;\n    }'),
    ('ipmul-drop-minus-i-cancel',
     '    if under_coherent_control && !has_s_fix_minus_i_cancel {\n        return ERR_GLOBAL_PHASE_MINUS_I;\n    }',
     '    if false && under_coherent_control && !has_s_fix_minus_i_cancel {\n        return ERR_GLOBAL_PHASE_MINUS_I;\n    }'),
    ('ipmul-cost-drop-2x-prim',
     '    let two_prim: u128 = 2u128 * t_prim;',
     '    let two_prim: u128 = t_prim;'),
]
SYNTH_SEVEN_MUTANTS = [
    ('seven-direct-allow-past-72',
     '    let cap: u64 = if table_profile == DIRECT_TABLE_EXT_72 {\n        MAX_DIRECT_EXT_72_BITS\n    } else if table_profile == DIRECT_TABLE_EXT_128 {',
     '    let cap: u64 = if table_profile == DIRECT_TABLE_EXT_72 {\n        MAX_DIRECT_EXT_128_BITS\n    } else if table_profile == DIRECT_TABLE_EXT_128 {'),
    ('seven-direct-allow-extrapolate',
     '    if k_bits > cap {\n        return ERR_DIRECT_PRECISION_EXCEEDED;\n    }',
     '    if false && k_bits > cap {\n        return ERR_DIRECT_PRECISION_EXCEEDED;\n    }'),
    ('seven-fallback-uncert-promote-s5',
     '    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {\n        return ERR_PRECISION_RANGE;\n    }\n    let max_a: u8 = if has_interval_certified_words { ASSURANCE_S5 } else { ASSURANCE_S2 };',
     '    if k_bits < 1u64 || k_bits > MAX_EXTENDED_PRECISION_BITS {\n        return ERR_PRECISION_RANGE;\n    }\n    let max_a: u8 = ASSURANCE_S5;'),
    ('seven-mixed-fallback-stale-rng',
     '    if !fresh_rng || rng_stream_id == 0u64 || deterministic_lane {\n        return ERR_SEED_NOT_FRESH;\n    }\n    if !diamond_half_error_billed {',
     '    if rng_stream_id == 0u64 || deterministic_lane {\n        return ERR_SEED_NOT_FRESH;\n    }\n    if !diamond_half_error_billed {'),
    ('seven-mixed-fallback-zero-stream',
     '    if !fresh_rng || rng_stream_id == 0u64 || deterministic_lane {\n        return ERR_SEED_NOT_FRESH;\n    }\n    if !diamond_half_error_billed {',
     '    if !fresh_rng || deterministic_lane {\n        return ERR_SEED_NOT_FRESH;\n    }\n    if !diamond_half_error_billed {'),
    ('seven-ross-selinger-promote-s5',
     '    if claimed_assurance > ASSURANCE_S4 {\n        return (ERR_ASSURANCE_PROMOTION, 0u128, 0u128);\n    }\n    let per_rot: u128 = 3u128 * (k_bits as u128) + (c_rs as u128);',
     '    if claimed_assurance > ASSURANCE_S5 {\n        return (ERR_ASSURANCE_PROMOTION, 0u128, 0u128);\n    }\n    let per_rot: u128 = 3u128 * (k_bits as u128) + (c_rs as u128);'),
    ('seven-constructive-4log10-wrong-const',
     '    let per_rot: u128 = 4u128 * (k_bits as u128) + 10u128;',
     '    let per_rot: u128 = 4u128 * (k_bits as u128) + 8u128;'),
    ('seven-cma-allow-w-gt-max',
     '    if w_bits < 1u64 || w_bits > MAX_CMA_W_BITS {\n        return ERR_CMA_WIDTH_EXCEEDED;\n    }',
     '    if w_bits < 1u64 || w_bits > MAX_CMA_W_BITS + 1u64 {\n        return ERR_CMA_WIDTH_EXCEEDED;\n    }'),
    ('seven-cma-drop-kbits-precision',
     '    if w_bits < k_bits + 2u64 {\n        return ERR_PRECISION_RANGE;\n    }',
     '    if false && w_bits < k_bits + 2u64 {\n        return ERR_PRECISION_RANGE;\n    }'),
    ('seven-cma-drop-catalyst-disjoint',
     '    if !(data_hi <= cat_lo || cat_hi <= data_lo) {\n        return ERR_CMA_REGISTER_ALIAS;\n    }',
     '    if false && !(data_hi <= cat_lo || cat_hi <= data_lo) {\n        return ERR_CMA_REGISTER_ALIAS;\n    }'),
    ('seven-cma-drop-shift-headroom',
     '    if shift_bits > MAX_CMA_SHIFT_HEADROOM - w_bits {\n        return ERR_CMA_SHIFT_HEADROOM;\n    }',
     '    if false && shift_bits > MAX_CMA_SHIFT_HEADROOM - w_bits {\n        return ERR_CMA_SHIFT_HEADROOM;\n    }'),
    ('seven-drop-quadratic-bound',
     '    if 2u64 * precision_bits < k_bits + 3u64 {\n        return ERR_B1_QUADRATIC_BOUND;\n    }',
     '    if 2u64 * precision_bits < k_bits {\n        return ERR_B1_QUADRATIC_BOUND;\n    }'),
    ('seven-absorb-catalyst-q',
     '    let live_q: u64 = base_q + catalyst_bits;',
     '    let live_q: u64 = base_q;'),
    ('seven-drop-minus-i-cancel',
     '    if sub_site_controlled && !has_s_fix_minus_i_cancel {\n        return ERR_GLOBAL_PHASE_MINUS_I;\n    }',
     '    if false && sub_site_controlled && !has_s_fix_minus_i_cancel {\n        return ERR_GLOBAL_PHASE_MINUS_I;\n    }'),
    ('seven-role-allow-invalid-driver',
     '    if qft_role > QFT_ROLE_EXPONENT || aqft_driver > AQFT_DRIVER_ARITHMETIC_CT {\n        return ERR_ROLE_OR_DRIVER_INVALID;\n    }',
     '    if qft_role > QFT_ROLE_EXPONENT {\n        return ERR_ROLE_OR_DRIVER_INVALID;\n    }'),
    ('seven-role-promote-rs-s5',
     '    } else if synth_mode == SYNTH_ROSS_SELINGER {\n        ASSURANCE_S4\n    } else if synth_mode == SYNTH_CONSTRUCTIVE_4LOG10 {\n        ASSURANCE_S5\n    } else if synth_mode == SYNTH_CATALYTIC_CMA {\n        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S4 }\n    } else {\n        ASSURANCE_S4\n    };',
     '    } else if synth_mode == SYNTH_ROSS_SELINGER {\n        ASSURANCE_S5\n    } else if synth_mode == SYNTH_CONSTRUCTIVE_4LOG10 {\n        ASSURANCE_S5\n    } else if synth_mode == SYNTH_CATALYTIC_CMA {\n        if has_certified_table { ASSURANCE_S5 } else { ASSURANCE_S4 }\n    } else {\n        ASSURANCE_S4\n    };'),
    ('seven-error-budget-drop-check',
     '    if lhs > rhs {\n        return (false, 0u128, 0u128);\n    }',
     '    if false && lhs > rhs {\n        return (false, 0u128, 0u128);\n    }'),
    ('seven-role-ignore-direct72-profile',
     '        let cap: u64 = if table_profile == DIRECT_TABLE_EXT_72 {\n            MAX_DIRECT_EXT_72_BITS\n        } else if table_profile == DIRECT_TABLE_EXT_128 {',
     '        let cap: u64 = if table_profile == DIRECT_TABLE_EXT_72 {\n            MAX_DIRECT_EXT_128_BITS\n        } else if table_profile == DIRECT_TABLE_EXT_128 {'),
]


EXACT_LEDGER_MUTANTS = [
    ("ledger-compare-not-strict",
     "        if x < y {\n            lt = true;\n        } else if x > y {\n            lt = false;\n        }",
     "        if x <= y {\n            lt = true;\n        } else {\n            lt = false;\n        }"),
    ("ledger-half-weight-dropped",
     "        let term = if weighs_half(unit, p) {\n            half_ceil60(&units)\n        } else {",
     "        let term = if false {\n            half_ceil60(&units)\n        } else {"),
    ("ledger-half-rounds-down",
     "    let (out, bit) = halve::<60>(d);\n    if bit == 0 {",
     "    let (out, bit) = halve::<60>(d);\n    if bit <= 1 {"),
    ("ledger-item-omitted",
     "            Some(next) => acc = next,",
     "            Some(next) => acc = acc,"),
    ("ledger-pool-swapped",
     "        Pool::HalfDelta => {\n            d[2] = 5;",
     "        Pool::HalfDelta => {\n            d[1] = 1;"),
    ("ledger-dyadic-truncates",
     "        if bit == 1 {\n            inexact = true;\n        }",
     "        if bit == 1 {\n            inexact = false;\n        }"),
    ("ledger-dyadic-digit-rounds-up",
     "        let digit = cur / 2;",
     "        let digit = (cur + 1) / 2;"),
]


ADDER_SPLIT_MUTANTS = [
    ("adder-split-units-minus-4",
     "        let units: u128 = 2u128 * w - 3u128;",
     "        let units: u128 = 2u128 * w - 4u128;"),
    ("adder-split-t-factor-2",
     "        let t: u128 = 4u128 * units;\n        (t, 1u64)",
     "        let t: u128 = 2u128 * units;\n        (t, 1u64)"),
    ("adder-split-pair-drop-t2",
     "    (t1 + t2, q)",
     "    (t1, q)"),
    ("adder-circuit-gidney-anc-1",
     "    } else if gidney {\n        (e - 1u64, e - 1u64)",
     "    } else if gidney {\n        (e - 1u64, 1u64)"),
    ("adder-sliced-saving-drop-new",
     "    (old_t - new_t, old_cl - new_cl, old_cn - new_cn)",
     "    (old_t, old_cl - new_cl, old_cn - new_cn)"),
]


B2U_KICK_MUTANTS = [
    ("b2u-unkicked-nonzero-carry",
     "    if !kicked || bits < 3u32 {\n        (0u128, 0u64)",
     "    if !kicked || bits < 3u32 {\n        (0u128, 1u64)"),
    ("b2u-slots-minus-2",
     "        let slots: u64 = (bits - 3u32) as u64;\n        let per_site: u128 = 4u128 * (slots as u128) + 1u128;",
     "        let slots: u64 = (bits - 2u32) as u64;\n        let per_site: u128 = 4u128 * (slots as u128) + 1u128;"),
    ("b2u-drop-plus-1-t",
     "        let per_site: u128 = 4u128 * (slots as u128) + 1u128;",
     "        let per_site: u128 = 4u128 * (slots as u128);"),
    ("b2u-resident-drop-carry",
     "        let s: u32 = bits - 3u32;\n        (s, s)",
     "        let s: u32 = bits - 3u32;\n        (s, 0u32)"),
    ("b2u-cma-step-ands-minus-1",
     "    if m <= 2u32 {\n        0u64\n    } else {\n        (m - 2u32) as u64\n    }",
     "    if m <= 2u32 {\n        0u64\n    } else {\n        (m - 1u32) as u64\n    }"),
]


HRS_SIGNED_LEAF_MUTANTS = [
    ("hrs-leaf-t-8x-instead-16x",
     "        let t: u128 = 16u128 * sq;",
     "        let t: u128 = 8u128 * sq;"),
    ("hrs-leaf-q-drop-plus-1",
     "        let q: u64 = 4u64 * w64 + 1u64;",
     "        let q: u64 = 4u64 * w64;"),
    ("hrs-rect-max-instead-min",
     "        let min_ab: u64 = if a < b { a } else { b };",
     "        let min_ab: u64 = if a > b { a } else { b };"),
    ("hrs-rect-saving-drop-ded",
     "        let saving_t: u64 = if gross > ded { gross - ded } else { 0u64 };",
     "        let saving_t: u64 = gross;"),
    ("hrs-cma-rows-drop-term2",
     "        term1 + term2",
     "        term1"),
]


DESIGN_DECODE_MUTANTS = [
    ("decode-allow-uncoherent-under-ctrl",
     "        if in_ctrl && !nf.coherent {\n            return None;\n        }",
     "        if false && in_ctrl && !nf.coherent {\n            return None;\n        }"),
    ("decode-allow-nonadj-under-adj",
     "        if in_adj && !(nf.coherent && nf.adjointable) {\n            return None;\n        }",
     "        if false && in_adj && !(nf.coherent && nf.adjointable) {\n            return None;\n        }"),
    ("decode-allow-measured-overlay-under-ctrl",
     "        if (in_ctrl || in_adj) && is_measured_overlay_form(form) {\n            return None;\n        }",
     "        if false && (in_ctrl || in_adj) && is_measured_overlay_form(form) {\n            return None;\n        }"),
    ("decode-allow-treenode-arity-1",
     "        if avail < 4usize || p1 < 2u32 {\n            return None;\n        }",
     "        if avail < 4usize || p1 < 1u32 {\n            return None;\n        }"),
    ("decode-drop-ctrl-propagation",
     "        if p1 >= 1u32 {\n            Some((2usize, 1u64, true, in_adj))",
     "        if p1 >= 1u32 {\n            Some((2usize, 1u64, in_ctrl, in_adj))"),
]


EXPANDER_CHECK_MUTANTS = [
    ("expander-strict-gt-instead-ge",
     "    lhs >= rhs",
     "    lhs > rhs"),
    ("expander-drop-gamma-num",
     "    let diff: u128 = (gamma_den - gamma_num) as u128;",
     "    let diff: u128 = gamma_den as u128;"),
    ("expander-skip-cert-subset",
     "        if k > s_max {\n            if !last_ok || comb[0usize] != m - s_max {\n                return (EXPANDER_CHECK_INVALID, steps);\n            }\n            return (EXPANDER_CHECK_OK, steps);\n        }",
     "        if k >= s_max {\n            return (EXPANDER_CHECK_OK, steps);\n        }"),
    ("expander-drop-step-limit",
     "    if step_limit > MAX_ENUM_STEPS {\n        return (EXPANDER_CHECK_LIMIT, 0u64);\n    }",
     "    if false && step_limit > MAX_ENUM_STEPS {\n        return (EXPANDER_CHECK_LIMIT, 0u64);\n    }"),
    ("expander-allow-odd-m",
     "        || m % 4usize != 0usize",
     "        || false"),
]


PEBBLE_MUTANTS = [
    ("pebble-children-unchecked", "if parent[c] as usize == v && !s[c] { return false; }",
     "if false && parent[c] as usize == v && !s[c] { return false; }"),
    ("pebble-peak-strict", "if count > declared_peak {", "if count >= declared_peak {"),
    ("pebble-uncompute-before-compute", "if op == s[v] {", "if op && s[v] {"),
    ("pebble-final-root-dropped", "if s[i] != (i == k - 1) {", "if s[i] && i != k - 1 {"),
    ("pebble-shape-order", "if !(i < p && p < k) { return false; }", "if !(p < k) { return false; }"),
    ("pebble-peak-unweighted", "cur = cur + wv; }", "cur = cur + 1; }"),
    ("pebble-multiplicity-skips-first", "if nodes[t] == node { m = m + 1; }",
     "if nodes[t] == node && t > 0 { m = m + 1; }"),
]

MERGED_WINDOW_MUTANTS = [
    ("mw-empty-slice", "if lo >= hi || hi > total_bits {", "if lo > hi || hi > total_bits {"),
    ("mw-overlap-edge", "if !(hi_a <= lo_b || hi_b <= lo_a) {", "if !(hi_a <= lo_b || hi_b < lo_a) {"),
    ("mw-coverage-one-sided", "if sum_bits != (total_bits as u128) {", "if sum_bits > (total_bits as u128) {"),
    ("mw-anf-clean-factor", "        let ands: u64 = if anf_clean_uncompute {\n            2u64 * anf_and_nodes",
     "        let ands: u64 = if anf_clean_uncompute {\n            3u64 * anf_and_nodes"),
    ("mw-one-hot-off-by-one", "    Some((1u64 << addr_bits) - 2u64)\n}",
     "    Some((1u64 << addr_bits) - 1u64)\n}"),
    ("mw-fixup-drops-high-half", "    Some((one_hot + high, one_hot_q + path_q))",
     "    Some((one_hot, one_hot_q + path_q))"),
    ("mw-erase-live-sums-not-max", "        let held: u64 = if table_width_out >= ws { table_width_out } else { ws };",
     "        let held: u64 = table_width_out + ws;"),
    ("mw-erase-live-drops-table", "        Some(table_width_in + table_width_out + path)",
     "        Some(table_width_in + path)"),
    ("mw-live-q-overflow", "if persistent_q > u64::MAX - step_workspace_q {",
     "if false && persistent_q > u64::MAX - step_workspace_q {"),
    ("mw-peak-is-min", "if q_i > peak_q {", "if q_i < peak_q {"),
    ("mw-erase-measured-under-ctrl", "if measured && (under_coherent_control || under_adjoint) {",
     "if measured && under_adjoint {"),
    ("mw-unary-tree-off-by-one", "let tree: u64 = (1u64 << addr_bits) - 2u64;",
     "let tree: u64 = (1u64 << addr_bits) - 1u64;"),
    ("mw-unary-reload-not-twice", "    if erase_by_reload {\n        Some(2u64 * tree)",
     "    if erase_by_reload {\n        Some(tree)"),
    ("mw-unary-path-off-by-one", "    Some(addr_bits - 1u64)\n}", "    Some(addr_bits)\n}"),
    ("mw-measured-ws-not-max", "let ws: u64 = if load_ws >= fixup_ws { load_ws } else { fixup_ws };",
     "let ws: u64 = load_ws;"),
    ("mw-one-hot-q-halved", "    Some(1u64 << addr_bits)\n}", "    Some(1u64 << (addr_bits - 1u64))\n}"),
    ("mw-erase-ws-measured-arm", "            Some((_, ws)) => Some(ws),\n            None => None,\n        }\n    } else {\n        unary_iteration_workspace_q(table_width_in)",
     "            Some((_, ws)) => Some(ws + 1u64),\n            None => None,\n        }\n    } else {\n        unary_iteration_workspace_q(table_width_in)"),
    # Liveness, aliasing, encoding and assurance checks carried over from the transplanted battery.
    ('mw-drop-meas-under-ctrl',
     'if coherent_ctx && m == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP {\n            return LIVENESS_ERR_MEASURE_UNDER_CONTROL;\n        }',
     'if false && coherent_ctx && m == REDEF_MEASURED_UNLOOKUP_PHASE_FIXUP {\n            return LIVENESS_ERR_MEASURE_UNDER_CONTROL;\n        }'),
    ('mw-drop-adj-ctx',
     'let coherent_ctx: bool = under_coherent_control || under_adjoint;',
     'let coherent_ctx: bool = under_coherent_control;'),
    ('mw-drop-reg-id-zero',
     'if r < 1u64 || r > max_register_id {\n            return LIVENESS_ERR_REG_ID_RANGE;\n        }',
     'if r > max_register_id {\n            return LIVENESS_ERR_REG_ID_RANGE;\n        }'),
    ('mw-drop-slice-reg-max',
     'if sr < 1u64 || sr > max_register_id {\n            return LIVENESS_ERR_REG_ID_RANGE;\n        }',
     'if sr < 1u64 {\n            return LIVENESS_ERR_REG_ID_RANGE;\n        }'),
    ('mw-drop-current-alias',
     'if sreg == step_target_regs[s] {\n                proof {',
     'if false && sreg == step_target_regs[s] {\n                proof {'),
    ('mw-drop-prior-alias',
     'if seen_prior_target[sreg_idx] {\n                proof {',
     'if false && seen_prior_target[sreg_idx] {\n                proof {'),
    ('mw-drop-dirty-reuse',
     'if !clean_before {\n                return LIVENESS_ERR_DIRTY_REUSE;\n            }',
     'if false && !clean_before {\n                return LIVENESS_ERR_DIRTY_REUSE;\n            }'),
    ('mw-drop-dirty-final-ctrl',
     'if !clean_end {\n                return LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL;\n            }',
     'if false && !clean_end {\n                return LIVENESS_ERR_DIRTY_FINAL_UNDER_CONTROL;\n            }'),
    ('mw-part-drop-overlap',
     'if !(hi_a <= lo_b || hi_b <= lo_a) {',
     'if false && !(hi_a <= lo_b || hi_b <= lo_a) {'),
    ('mw-part-drop-uncovered',
     'if sum_bits != (total_bits as u128) {\n        return PARTITION_ERR_UNCOVERED;\n    }',
     'if false && sum_bits != (total_bits as u128) {\n        return PARTITION_ERR_UNCOVERED;\n    }'),
    ('mw-drop-adjoint-future-alias',
     'if under_adjoint && all_target[sreg_idx] {\n                proof {',
     'if false && under_adjoint && all_target[sreg_idx] {\n                proof {'),
    ('mw-allow-nonclean-anf-under-ctrl',
     'if (under_coherent_control || under_adjoint)\n        && redef_mode == REDEF_ANF_REDEF\n        && !anf_clean_uncompute',
     'if false && (under_coherent_control || under_adjoint)\n        && redef_mode == REDEF_ANF_REDEF\n        && !anf_clean_uncompute'),
]

ANF_WINDOW_MUTANTS = [
    ("anf-acyclic-lhs", "if lhs >= idx_u64 || rhs >= idx_u64 {", "if lhs > idx_u64 || rhs >= idx_u64 {"),
    ("anf-degenerate-and", "if lhs == rhs {\n            return None;\n        }",
     "if false && lhs == rhs {\n            return None;\n        }"),
    ("anf-mask-propagation", "if got_mask != expected_mask {", "if false && got_mask != expected_mask {"),
    ("anf-degree-bound", "let pop: u64 = popcount_u64(got_mask);\n        if pop > max_degree {",
     "let pop: u64 = popcount_u64(got_mask);\n        if pop >= max_degree {"),
    ("anf-mult-complexity", "Some((n_wires - in_usize) as u64)", "Some((n_wires - in_usize + 1usize) as u64)"),
    ("anf-bennett-count", "        2u64 * declared_and_nodes\n    } else if uncompute_mode",
     "        3u64 * declared_and_nodes\n    } else if uncompute_mode"),
    ("anf-clean-reset-under-ctrl", "if coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_CLEAN_RESET {",
     "if false && uncompute_mode == ANF_UNCOMPUTE_CLEAN_RESET {"),
    ("anf-workspace-not-additive", "let live_base: u64 = persistent_q + declared_clean_ancilla_peak;",
     "let live_base: u64 = persistent_q;"),
    ("anf-popcount-bit", "let bit: u64 = (word >> i) & 1u64;", "let bit: u64 = (word >> i) & 3u64;"),
    ("anf-ceiling-promotion", "    claimed_rank <= 2u8\n}", "    claimed_rank <= 5u8\n}"),
    # DAG, encoding, uncompute and assurance checks carried over from the transplanted battery.
    ('anf-dag-drop-node-id',
     'if node_id[idx] != idx_u64 {\n            return None;\n        }',
     'if false && node_id[idx] != idx_u64 {\n            return None;\n        }'),
    ('anf-dag-drop-degree-bound',
     'let pop: u64 = popcount_u64(got_mask);\n        if pop > max_degree {\n            return None;\n        }',
     'let pop: u64 = popcount_u64(got_mask);\n        if false && pop > max_degree {\n            return None;\n        }'),
    ('anf-enc-drop-norm-check',
     '    if from_cliff && to_cliff {\n        return COERCE_TIER_ZERO_FREE;\n    }\n    if has_normalizer {\n        COERCE_TIER_ONE_BILLED_NORM\n    } else {\n        COERCE_TIER_REFUSED\n    }',
     '    if from_cliff && to_cliff {\n        return COERCE_TIER_ZERO_FREE;\n    }\n    COERCE_TIER_ONE_BILLED_NORM'),
    ('anf-alias-ancilla-to-and',
     'let total_and_pairs: u64 = if uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT {\n        2u64 * declared_and_nodes\n    } else if uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {\n        declared_and_nodes + f2_phase_fixup_ands\n    } else {\n        declared_and_nodes\n    };',
     'let total_and_pairs: u64 = if uncompute_mode == ANF_UNCOMPUTE_CLEAN_BENNETT {\n        2u64 * declared_clean_ancilla_peak\n    } else if uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {\n        declared_and_nodes + f2_phase_fixup_ands\n    } else {\n        declared_and_nodes\n    };'),
    ('anf-max-instead-of-add',
     'let live_base: u64 = persistent_q + declared_clean_ancilla_peak;',
     'let live_base: u64 = if persistent_q > declared_clean_ancilla_peak { persistent_q } else { declared_clean_ancilla_peak };'),
    ('anf-allow-mx-under-ctrl',
     'if coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {\n        return None;\n    }',
     'if false && coherent_ctx && uncompute_mode == ANF_UNCOMPUTE_MEASUREMENT_PHASE_FIXUP {\n        return None;\n    }'),
    ('anf-cap-promote-unverified-s3',
     '    claimed_rank <= 2u8\n}',
     '    claimed_rank <= 3u8\n}'),
]


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_mutants(stage: Path, verus_dir: Path, flags: list[str], env: dict[str, str]) -> tuple[list[dict], dict[str, int]]:
    """Run Verus proof mutants across ALL 34 Verus crates and assert 100% rejection by `verus --no-cheating`."""
    def cmd(crate: str, imports: list[str] | None = None) -> list[str]:
        extra: list[str] = []
        for dep in (imports or []):
            extra += ["--import", f"{dep}={dep}.vir", "--extern", f"{dep}=lib{dep}.rlib"]
        return [str(verus_dir / "verus"), "--no-cheating", "-V", "spinoff-all", "--num-threads", "4",
                f"--crate-name={crate}", "--crate-type=lib", *flags, *extra]

    suites = [
        ("dispatch", "kernel/dispatch/src/lib.rs", cmd("dispatch"), DISPATCH_MUTANTS),
        ("product_kernel", "kernel/product_kernel/src/lib.rs", cmd("product_kernel"), PRODUCT_KERNEL_MUTANTS),
        ("tariffs", "kernel/tariffs/src/lib.rs", cmd("tariffs"), TARIFFS_MUTANTS + SLICED_SCRATCH_MUTANTS + CMA_ROWS_MUTANTS
         + LOAD_FREE_SITE_MUTANTS),
        ("wide_check", "kernel/wide_check/src/lib.rs", cmd("wide_check"), WIDE_CHECK_MUTANTS),
        ("column_check", "kernel/column_check/src/lib.rs", cmd("column_check", ["product_kernel"]), COLUMN_CHECK_MUTANTS),
        ("guard", "kernel/guard/src/lib.rs",
         cmd("guard", ["product_kernel", "dispatch", "tariffs", "wide_check"]), GUARD_MUTANTS),
        ("borrow_primitive", "kernel/borrow_primitive/src/lib.rs", cmd("borrow_primitive"), BORROW_PRIMITIVE_MUTANTS),
        ("method_rules", "kernel/method_rules/src/lib.rs", cmd("method_rules"), LEGACY_RULES_MUTANTS + U1_RULES_MUTANTS),
        ("exact_budget", "kernel/exact_budget/src/lib.rs", cmd("exact_budget"), BUDGET_MUTANTS),
        ("native_guards", "kernel/native_guards/src/lib.rs", cmd("native_guards"), NATIVE_GUARDS_MUTANTS),
        ("order_finding_s5", "kernel/order_finding_s5/src/lib.rs", cmd("order_finding_s5"), ORDER_FINDING_S5_MUTANTS),
        ("pebble", "kernel/pebble/src/lib.rs", cmd("pebble"), PEBBLE_MUTANTS),
        ("gadget_dag_core", "kernel/gadget_dag_core/src/lib.rs", cmd("gadget_dag_core"), GADGET_DAG_MUTANTS),
        ("rns_arith_s5_core", "kernel/rns_arith_s5_core/src/lib.rs", cmd("rns_arith_s5_core"), RNS_ARITH_S5_MUTANTS),
        ("f2_phase_verus", "kernel/f2_phase_verus/src/lib.rs", cmd("f2_phase_verus"), F2_PHASE_MUTANTS),
        ("forshor-kernel-op-ir", "kernel/forshor-kernel-op-ir/src/lib.rs",
         cmd("forshor_kernel_op_ir"), OP_IR_MUTANTS),
        ("forshor-kernel-toomcook-fast", "kernel/forshor-kernel-toomcook-fast/src/lib.rs",
         cmd("forshor_kernel_toomcook_fast"), TOOMCOOK_FAST_MUTANTS),
        ("forshor-kernel-windowed", "kernel/forshor-kernel-windowed/src/lib.rs",
         cmd("forshor_kernel_windowed"), WINDOWED_MUTANTS),
        ("b3_atlas", "kernel/b3_atlas/src/lib.rs", cmd("b3_atlas"), B3_ATLAS_MUTANTS),
        ("design_fold", "kernel/design_fold/src/lib.rs", cmd("design_fold"), DESIGN_FOLD_MUTANTS),
        ("design_decode", "kernel/design_decode/src/lib.rs", cmd("design_decode"), DESIGN_DECODE_MUTANTS),
        ("exact_ledger", "kernel/exact_ledger/src/lib.rs", cmd("exact_ledger"), EXACT_LEDGER_MUTANTS),
        ("adder_split", "kernel/adder_split/src/lib.rs", cmd("adder_split"), ADDER_SPLIT_MUTANTS),
        ("b2u_kick", "kernel/b2u_kick/src/lib.rs", cmd("b2u_kick"), B2U_KICK_MUTANTS),
        ("hrs_signed_leaf", "kernel/hrs_signed_leaf/src/lib.rs", cmd("hrs_signed_leaf"), HRS_SIGNED_LEAF_MUTANTS),
        ("expander_check", "kernel/expander_check/src/lib.rs", cmd("expander_check"), EXPANDER_CHECK_MUTANTS),
        ("forshor-kernel-merged-window", "kernel/forshor-kernel-merged-window/src/lib.rs",
         cmd("forshor_kernel_merged_window"), MERGED_WINDOW_MUTANTS),
        ("forshor-kernel-anf-window", "kernel/forshor-kernel-anf-window/src/lib.rs",
         cmd("forshor_kernel_anf_window"), ANF_WINDOW_MUTANTS),
        ("forshor-kernel-mb-linear-qft", "kernel/forshor-kernel-mb-linear-qft/src/lib.rs",
         cmd("forshor_kernel_mb_linear_qft"), MB_LINEAR_QFT_MUTANTS),
        ("forshor-kernel-ip-modmul", "kernel/forshor-kernel-ip-modmul/src/lib.rs",
         cmd("forshor_kernel_ip_modmul"), IP_MODMUL_MUTANTS),
        ("forshor-kernel-synth-seven", "kernel/forshor-kernel-synth-seven/src/lib.rs",
         cmd("forshor_kernel_synth_seven"), SYNTH_SEVEN_MUTANTS),
        ("census_budget", "kernel/census_budget/src/lib.rs", cmd("census_budget"), CENSUS_BUDGET_MUTANTS),
        ("quotient_width", "kernel/quotient_width/src/lib.rs", cmd("quotient_width"), QUOTIENT_WIDTH_MUTANTS),
        ("dirty_adder", "kernel/dirty_adder/src/lib.rs", cmd("dirty_adder"), DIRTY_ADDER_MUTANTS),
    ]
    jobs: list[tuple[str, str, list[str]]] = []
    by_crate: dict[str, int] = {}
    for crate, rel_src, base_cmd, items in suites:
        src_path = stage / rel_src
        src_text = src_path.read_text(encoding="utf-8")
        by_crate[crate] = 0
        for item in items:
            label, old_s, new_s = item[:3]
            if len(item) == 4:
                # A mutant in a submodule file: copy the crate's sources into
                # their own folder, mutate that file, verify from its root.
                mdir = src_path.parent / f"_mutant_{label}"
                shutil.rmtree(mdir, ignore_errors=True)
                shutil.copytree(src_path.parent, mdir,
                                ignore=shutil.ignore_patterns("_mutant_*"))
                target = mdir / item[3]
                text = target.read_text(encoding="utf-8")
                if text.count(old_s) != 1:
                    raise ValueError(f"mutant anchor missing or non-unique: {label} (count={text.count(old_s)})")
                target.write_text(text.replace(old_s, new_s), encoding="utf-8")
                rel_m = str((mdir / src_path.name).relative_to(stage))
                jobs.append((crate, f"mutant_{label}", [*base_cmd, rel_m]))
                continue
            if src_text.count(old_s) != 1:
                raise ValueError(f"mutant anchor missing or non-unique: {label} (count={src_text.count(old_s)})")
            mpath = src_path.parent / f"_mutant_{label}.rs"
            mpath.write_text(src_text.replace(old_s, new_s), encoding="utf-8")
            rel_m = str(mpath.relative_to(stage))
            jobs.append((crate, f"mutant_{label}", [*base_cmd, rel_m]))

    def _run_one(job: tuple[str, str, list[str]]) -> tuple[str, dict]:
        crate, label, c = job
        t0 = time.monotonic()
        proc = subprocess.run(c, cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        log = stage / f"{label}.log"
        log.write_bytes(proc.stdout)
        if proc.returncode != 1 or not re.search(rb"verification results:: \d+ verified, [1-9]", proc.stdout):
            raise RuntimeError(f"MUTANT NOT REJECTED ({label}): see {log}")
        return crate, {"label": label, "crate": crate, "code": proc.returncode,
                       "seconds": round(time.monotonic() - t0, 3), "log": _sha(log)}

    with ThreadPoolExecutor(max_workers=4) as pool:
        pairs = list(pool.map(_run_one, jobs))
    results: list[dict] = []
    for crate, rec in pairs:
        by_crate[crate] += 1
        results.append(rec)
    return sorted(results, key=lambda d: d["label"]), dict(sorted(by_crate.items()))
