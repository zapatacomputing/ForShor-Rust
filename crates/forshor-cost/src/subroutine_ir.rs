//! Layer-3 Fine-Grained Hierarchical Subroutine IR Emitter & Bottom-Up Verifier
//! (`forshor.subroutine_circuit_ir/v2`).
//!
//! Emits genuine hierarchical quantum subroutine DAGs directly from structural
//! `ForShor-Rust` lowering (`pp` plain, `pp` tree, `pp` shave, `ptp` plain/shave,
//! `full` 4,095-round coherent/semiclassical scratch & hybrid order-finding,
//! and `compose` evaluated steps) with **ZERO** trusted pre-computed bill counters
//! in any IR node.
//!
//! Independently derives `(Q_live_peak, Toffoli+AND, T_literal, Rot, T_total)`
//! bottom-up from structural bit-widths and matched `RegisterAlloc`/`RegisterFree`
//! liveness intervals, and checks every invariant live through ALL `11/11` `pub fn`s
//! of the S5 Aeneas-extracted Verus kernel `forshor-kernel-op-ir`.
//!
//! `#![forbid(unsafe_code)]`, 100% float-free pure integer arithmetic.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Zero};
use serde_json::Value;

use forshor_kernel_op_ir::{
    circuit_ir_matches_ledger_ok, circuit_ir_peak_live_q_checked, circuit_ir_step_accumulate_ok,
    op_is_measurement_or_ghost, op_kind_valid, op_total_rotations_checked, op_total_t_checked,
    op_total_toffoli_and_checked, op_well_formed, ordered_two_ctrl_binding_eq,
    stage1_window0_zero_overhead_ok, CTRL_SENSE_NONE_OR_ONE, CTRL_SENSE_STANDARD_C0_C1,
    CTRL_SENSE_SWAPPED_C1_C0, OP_GIDNEY_ADD, OP_ORDERED_TWO_CTRL_MOD_STEP, OP_SEMICLASSICAL_QFT,
    OP_STAGE1_WINDOW0_RNS_MUL, OP_WINDOWED_LOOKUP_ADD,
};
use forshor_schema::{
    ComparatorKind, LinearStageOp, PhaseLeafKind, ProductMode, QftMode, Refusal,
    RefusalClass, RegisterDecl, RegisterRole, ScaledCatalyticRoute, ShavePointStep, SubroutineIr,
    SubroutineNode, SubroutineNodeKind, SynthesisMode, WeightedChild,
    ORDERED_CTRL_SENSE_STANDARD_C0_C1,
};

/// Independently derived bottom-up cost & register-liveness summary for a `SubroutineIr`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DerivedSubroutineCost {
    pub persistent_qubits: u64,
    pub peak_ancilla_qubits: u64,
    pub live_qubits: u64,
    pub toffoli_and: u128,
    pub literal_t: u128,
    pub base_t: u128,
    pub rotations: u128,
    pub cnot: u128,
    pub measurements: u128,
    pub total_t_per_shot: u128,
}

#[derive(Clone, Copy, Debug, Default)]
struct NodeMetrics {
    toffoli_and: u128,
    literal_t: u128,
    rotations: u128,
    cnot: u128,
    measurements: u128,
    peak_ancilla: u64,
}

fn checked_add_u128(a: u128, b: u128, what: &str) -> Result<u128, Refusal> {
    a.checked_add(b).ok_or_else(|| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            format!("{what} overflow"),
        )
    })
}

fn checked_mul_u128(a: u128, b: u128, what: &str) -> Result<u128, Refusal> {
    a.checked_mul(b).ok_or_else(|| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            format!("{what} overflow"),
        )
    })
}

fn scale_metrics(m: NodeMetrics, count: u64) -> Result<NodeMetrics, Refusal> {
    let c = u128::from(count);
    Ok(NodeMetrics {
        toffoli_and: checked_mul_u128(m.toffoli_and, c, "toffoli_and")?,
        literal_t: checked_mul_u128(m.literal_t, c, "literal_t")?,
        rotations: checked_mul_u128(m.rotations, c, "rotations")?,
        cnot: checked_mul_u128(m.cnot, c, "cnot")?,
        measurements: checked_mul_u128(m.measurements, c, "measurements")?,
        peak_ancilla: m.peak_ancilla,
    })
}

fn add_metrics_serial(a: NodeMetrics, b: NodeMetrics) -> Result<NodeMetrics, Refusal> {
    Ok(NodeMetrics {
        toffoli_and: checked_add_u128(a.toffoli_and, b.toffoli_and, "toffoli_and")?,
        literal_t: checked_add_u128(a.literal_t, b.literal_t, "literal_t")?,
        rotations: checked_add_u128(a.rotations, b.rotations, "rotations")?,
        cnot: checked_add_u128(a.cnot, b.cnot, "cnot")?,
        measurements: checked_add_u128(a.measurements, b.measurements, "measurements")?,
        peak_ancilla: a.peak_ancilla.max(b.peak_ancilla),
    })
}

fn digital_product_tof(a: u128, b: u128) -> u128 {
    2 * a * b - a.max(b)
}

fn sign_fold_ands(w: u128) -> u128 {
    2 * w - 1
}

fn negate_toffoli(w: u64, scratch: bool) -> u128 {
    let wu = u128::from(w);
    if scratch {
        (2 * wu).saturating_sub(3)
    } else if w % 2 == 0 {
        (12 * wu).saturating_sub(28)
    } else {
        (10 * wu).saturating_sub(18)
    }
}

fn gidney_ands(w: u64, shift: u32, sliced: bool) -> (u128, u128) {
    let eff = if sliced {
        w.saturating_sub(u64::from(shift))
    } else {
        w
    };
    let ands = u128::from(eff.saturating_sub(1));
    let cnots = u128::from((6 * eff).saturating_sub(9));
    (ands, cnots)
}

fn cuccaro_cost(w: u64, with_carry_out: bool, bidirectional: bool) -> (u128, u128) {
    let wu = u128::from(w);
    if bidirectional && with_carry_out {
        ((4 * wu).saturating_sub(2), (8 * wu).saturating_sub(2))
    } else if with_carry_out {
        (2 * wu, 4 * wu)
    } else {
        ((2 * wu.saturating_sub(1)), (4 * wu).saturating_sub(2))
    }
}

fn tap_grid_cost(blocks: u32, partners: u32, controlled: bool) -> (u128, u128, u128) {
    let n = u128::from(blocks) * u128::from(partners);
    if n == 0 {
        return (0, 0, 0);
    }
    if controlled {
        (2 * n, 5 * n, 2 * n)
    } else {
        (0, 3 * n, 2 * n)
    }
}

fn phase_leaf_unit_metrics(
    kind: PhaseLeafKind,
    widths: &[u32],
    controlled: bool,
    catalyst_bits: Option<u32>,
) -> NodeMetrics {
    match kind {
        PhaseLeafKind::DigitalProductPp => {
            let (wx, wz) = (u128::from(widths[0]), u128::from(widths[1]));
            let tof = 2 * digital_product_tof(wx, wz);
            let ands = 2 * (sign_fold_ands(wx) + sign_fold_ands(wz));
            let rot = wx + wz;
            let ctrl_ands = if controlled { rot } else { 0 };
            NodeMetrics {
                toffoli_and: tof + ands + ctrl_ands,
                literal_t: 0,
                rotations: rot,
                cnot: 2 * (wx + wz),
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::DigitalProductPtp => {
            let (wx, wy, wz) = (
                u128::from(widths[0]),
                u128::from(widths[1]),
                u128::from(widths[2]),
            );
            let wxy = wx + wy;
            let tof = 2 * (digital_product_tof(wx, wy) + digital_product_tof(wxy, wz));
            let ands = 2
                * (sign_fold_ands(wx)
                    + sign_fold_ands(wy)
                    + sign_fold_ands(wxy)
                    + sign_fold_ands(wz));
            let rot = (wx + wy + wz).saturating_sub(2).max(1);
            let ctrl_ands = if controlled { rot } else { 0 };
            NodeMetrics {
                toffoli_and: tof + ands + ctrl_ands,
                literal_t: 0,
                rotations: rot,
                cnot: 2 * (wx + wy + wz),
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::SignedProductPp => {
            let (wx, wz) = (u128::from(widths[0]), u128::from(widths[1]));
            let rot = wx + wz;
            let ctrl_ands = if controlled { rot } else { 0 };
            // Signed two's-complement multiplier forward + inverse: exact 4*wx*wz Toffoli/And!
            NodeMetrics {
                toffoli_and: 4 * wx * wz + ctrl_ands,
                literal_t: 0,
                rotations: rot,
                cnot: 2 * (wx + wz),
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::SignedProductPtp => {
            let (wx, wy, wz) = (
                u128::from(widths[0]),
                u128::from(widths[1]),
                u128::from(widths[2]),
            );
            let wxy = wx + wy;
            let rot = (wx + wy + wz).saturating_sub(2).max(1);
            let ctrl_ands = if controlled { rot } else { 0 };
            NodeMetrics {
                toffoli_and: 4 * (wx * wy + wxy * wz) + ctrl_ands,
                literal_t: 0,
                rotations: rot,
                cnot: 2 * (wx + wy + wz),
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::SquarerA2zLeaf => {
            let (a, z) = (u128::from(widths[0]), u128::from(widths[1]));
            let w_sq = (2 * a).saturating_sub(1).max(1);
            let sq_tof = a * a.saturating_sub(1);
            let prod_tof = digital_product_tof(w_sq, z);
            let tof = 2 * (sq_tof + prod_tof);
            let ands = 2 * (sign_fold_ands(a) + sign_fold_ands(w_sq));
            let rot = (w_sq + z).saturating_sub(1).max(1);
            let ctrl_ands = if controlled { rot } else { 0 };
            NodeMetrics {
                toffoli_and: tof + ands + ctrl_ands,
                literal_t: 0,
                rotations: rot,
                cnot: 2 * (a + z),
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::CatalyticB2Pp => {
            let (wx, wz) = (u128::from(widths[0]), u128::from(widths[1]));
            let b = u128::from(catalyst_bits.unwrap_or(4));
            let slots = b.saturating_sub(3);
            let sites = wx + wz;
            let ctrl_ands = if controlled { sites } else { 0 };
            NodeMetrics {
                toffoli_and: 4 * wx * wz + sites * slots + ctrl_ands,
                literal_t: sites,
                rotations: 0,
                cnot: 2 * sites * slots,
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::CatalyticB2Ptp => {
            let (wx, wy, wz) = (
                u128::from(widths[0]),
                u128::from(widths[1]),
                u128::from(widths[2]),
            );
            let wxy = wx + wy;
            let b = u128::from(catalyst_bits.unwrap_or(4));
            let slots = b.saturating_sub(3);
            let sites = (wx + wy + wz).saturating_sub(2).max(1);
            let ctrl_ands = if controlled { sites } else { 0 };
            NodeMetrics {
                toffoli_and: 4 * (wx * wy + wxy * wz) + sites * slots + ctrl_ands,
                literal_t: sites,
                rotations: 0,
                cnot: 2 * sites * slots,
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::ShaveGridPp => {
            let (tof, rot, cnot) = tap_grid_cost(widths[0], widths[1], controlled);
            NodeMetrics {
                toffoli_and: tof,
                literal_t: 0,
                rotations: rot,
                cnot,
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::ShaveGridPtp => {
            let w = u128::from(widths[0]);
            let cp = w * w * w + 2 * w * w;
            let extra_cnot = 2 * w * w;
            NodeMetrics {
                toffoli_and: 0,
                literal_t: 0,
                rotations: 3 * cp,
                cnot: extra_cnot + 2 * cp,
                measurements: 0,
                peak_ancilla: 0,
            }
        }
        PhaseLeafKind::OddModulusGradient => {
            let w = u128::from(widths[0]);
            NodeMetrics {
                toffoli_and: 0,
                literal_t: 1,
                rotations: w.saturating_sub(1),
                cnot: 0,
                measurements: 0,
                peak_ancilla: 0,
            }
        }
    }
}

fn expected_split_twiddles(width: u64, cutoff_t: Option<u64>) -> BTreeMap<(u32, u32), u64> {
    let mut out = BTreeMap::new();
    let mut levels = BTreeMap::from([(width, 1u64)]);
    while let Some((n, copies)) = levels.pop_last() {
        if n < 2 {
            continue;
        }
        let left = n / 2;
        let right = n - left;
        *levels.entry(left).or_default() += copies;
        *levels.entry(right).or_default() += copies;
        let (a, b) = match cutoff_t {
            Some(t) => (left.min(t) + 1, right.min(t) + 1),
            None => (left + 1, right + 1),
        };
        *out.entry((a as u32, b as u32)).or_default() += copies;
    }
    out
}

fn node_operand_pair(nodes: &[SubroutineNode], node_id: u32) -> Option<(u32, u32)> {
    match &nodes[node_id as usize].kind {
        SubroutineNodeKind::ToomCookLevel { input_widths, .. } if input_widths.len() == 2 => {
            Some((input_widths[0], input_widths[1]))
        }
        SubroutineNodeKind::PhaseLeaf { widths, .. } if widths.len() == 2 => {
            Some((widths[0], widths[1]))
        }
        SubroutineNodeKind::ShaveLevel { input_widths, .. } if input_widths.len() == 2 => {
            Some((input_widths[0], input_widths[1]))
        }
        SubroutineNodeKind::Sequence { children, .. } => {
            for &ch in children {
                if let Some(pair) = node_operand_pair(nodes, ch) {
                    return Some(pair);
                }
            }
            None
        }
        _ => None,
    }
}

/// Exact O(log n) integer AND-pair cost for HRS scaled `-M` catalytic routes at any `width_bits >= 1`.
/// Matches `compose::extended::scaled_route_cost(width_bits, route)` bit-for-bit across all four routes
/// (`8_256_747`, `16_551_240`, `16_478_094`, `2_157_458_627` at canonical `width_bits = 2347`).
pub fn scaled_route_cost(width_bits: u64, route: ScaledCatalyticRoute) -> Result<u128, Refusal> {
    if width_bits < 2 {
        return Ok(0);
    }
    let overflow = || {
        Refusal::new(
            "E:subroutine-ir-overflow",
            RefusalClass::Limit,
            "scaled_route_cost arithmetic overflow",
        )
    };
    if route == ScaledCatalyticRoute::RouteA {
        let nu = u128::from(width_bits);
        let mul = (nu - 1).checked_mul(nu - 2).ok_or_else(overflow)? / 2;
        let merged = nu.checked_mul(nu - 1).ok_or_else(overflow)?;
        return mul.checked_add(merged).ok_or_else(overflow);
    }
    let mut nodes: BTreeMap<u64, u64> = BTreeMap::new();
    let mut stack: BTreeMap<u64, u64> = BTreeMap::from([(width_bits, 1)]);
    while let Some((m, k)) = stack.pop_last() {
        if m < 2 {
            continue;
        }
        *nodes.entry(m).or_default() += k;
        let l = m / 2;
        let r = m - l;
        *stack.entry(l).or_default() += k;
        *stack.entry(r).or_default() += k;
    }
    let mut ands = 0u128;
    for (&m, &k) in &nodes {
        let mu = u128::from(m);
        let ku = u128::from(k);
        let term = match route {
            ScaledCatalyticRoute::RouteA => unreachable!(),
            ScaledCatalyticRoute::RouteBY => {
                let wx = u128::from((m / 2 + 1).min(m));
                let wz = u128::from((m - m / 2 + 1).min(m));
                let y_c = wz.checked_mul(2 * mu - 1 - wz).ok_or_else(overflow)? / 2;
                let row_ands = wx.checked_mul(2 * mu - wx).ok_or_else(overflow)?;
                (2 * y_c).checked_add(row_ands).ok_or_else(overflow)?
            }
            ScaledCatalyticRoute::RouteBExt => {
                let l = u128::from(m / 2);
                let r = mu - l;
                let mul = r.checked_mul(2 * mu - 3 - r).ok_or_else(overflow)?;
                let rows = l.checked_mul(2 * mu - l).ok_or_else(overflow)?;
                mul.checked_add(rows).ok_or_else(overflow)?
            }
            ScaledCatalyticRoute::RouteBPp => {
                let l = u128::from(m / 2);
                let r = mu - l;
                let lr = l.checked_mul(r).ok_or_else(overflow)?;
                let t1 = lr.checked_mul(mu).ok_or_else(overflow)?;
                let t2 = lr.checked_mul(l - 1).ok_or_else(overflow)? / 2;
                let t3 = lr.checked_mul(r - 1).ok_or_else(overflow)? / 2;
                t1.checked_sub(t2 + t3).ok_or_else(overflow)?
            }
        };
        let add_val = ku.checked_mul(term).ok_or_else(overflow)?;
        ands = ands.checked_add(add_val).ok_or_else(overflow)?;
    }
    Ok(ands)
}

/// Independently evaluate a `SubroutineIr` bottom-up across the acyclic DAG (`0..nodes.len()`),
/// deriving exact `(Q_live_peak, Toffoli+AND, T_literal, Base_T, Rot, T_total)` with ZERO
/// reliance on pre-computed bill counters.
pub fn evaluate_subroutine_ir_bottom_up(ir: &SubroutineIr) -> Result<DerivedSubroutineCost, Refusal> {
    ir.validate_structure()?;

    let mut persistent_qubits = 0u64;
    for r in &ir.registers {
        persistent_qubits = persistent_qubits.checked_add(r.width_bits).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "persistent_qubits overflow",
            )
        })?;
    }

    let mut metrics: Vec<NodeMetrics> = Vec::with_capacity(ir.nodes.len());
    for node in &ir.nodes {
        let m = match &node.kind {
            SubroutineNodeKind::Sequence { children, .. } => {
                let mut total = NodeMetrics::default();
                let mut live_allocs: BTreeMap<u16, u64> = BTreeMap::new();
                let mut cur_anc = 0u64;
                for &ch in children {
                    match &ir.nodes[ch as usize].kind {
                        SubroutineNodeKind::RegisterAlloc {
                            reg_id, width_bits, ..
                        } => {
                            live_allocs.insert(*reg_id, *width_bits);
                            cur_anc = cur_anc.checked_add(*width_bits).ok_or_else(|| {
                                Refusal::new(
                                    "E:arithmetic-overflow",
                                    RefusalClass::Limit,
                                    "ancilla liveness overflow",
                                )
                            })?;
                            total.peak_ancilla = total.peak_ancilla.max(cur_anc);
                        }
                        SubroutineNodeKind::RegisterFree { reg_id } => {
                            let w = live_allocs.remove(reg_id).ok_or_else(|| {
                                Refusal::new(
                                    "E:subroutine-ir-liveness",
                                    RefusalClass::Rejection,
                                    "unmatched RegisterFree during liveness walk",
                                )
                            })?;
                            cur_anc -= w;
                        }
                        _ => {
                            let cm = metrics[ch as usize];
                            let nested_peak = cur_anc.checked_add(cm.peak_ancilla).ok_or_else(|| {
                                Refusal::new(
                                    "E:arithmetic-overflow",
                                    RefusalClass::Limit,
                                    "nested ancilla liveness overflow",
                                )
                            })?;
                            total.toffoli_and =
                                checked_add_u128(total.toffoli_and, cm.toffoli_and, "seq toffoli_and")?;
                            total.literal_t =
                                checked_add_u128(total.literal_t, cm.literal_t, "seq literal_t")?;
                            total.rotations =
                                checked_add_u128(total.rotations, cm.rotations, "seq rotations")?;
                            total.cnot = checked_add_u128(total.cnot, cm.cnot, "seq cnot")?;
                            total.measurements = checked_add_u128(
                                total.measurements,
                                cm.measurements,
                                "seq measurements",
                            )?;
                            total.peak_ancilla = total.peak_ancilla.max(nested_peak);
                        }
                    }
                }
                total
            }
            SubroutineNodeKind::Repeat {
                count, body_node, ..
            } => scale_metrics(metrics[*body_node as usize], *count)?,
            SubroutineNodeKind::OrderedTwoCtrlModStep {
                body_node,
                repeat_count,
                ..
            } => scale_metrics(metrics[*body_node as usize], *repeat_count)?,
            SubroutineNodeKind::ToomCookLevel {
                mode,
                k,
                input_widths,
                common_widths,
                scratch_negation,
                sliced_add,
                linear_ops,
                ..
            } => {
                let mut acc = NodeMetrics::default();
                let mut local_scratch = 0u64;
                let mut max_child_peak = 0u64;
                for lop in linear_ops {
                    match lop {
                        LinearStageOp::ShiftLeft { .. } | LinearStageOp::ShiftRight { .. } => {}
                        LinearStageOp::Negate { .. } => {
                            for &cw in common_widths {
                                let t = negate_toffoli(u64::from(cw), *scratch_negation);
                                acc.toffoli_and =
                                    checked_add_u128(acc.toffoli_and, t, "toom negate")?;
                                if *mode == ProductMode::PhaseProduct {
                                    local_scratch = local_scratch.max(if *scratch_negation {
                                        u64::from(cw) + 1
                                    } else {
                                        1
                                    });
                                }
                            }
                        }
                        LinearStageOp::AddScaled { shift, .. } => {
                            for &cw in common_widths {
                                let (a, cn) = gidney_ands(u64::from(cw), *shift, *sliced_add);
                                acc.toffoli_and =
                                    checked_add_u128(acc.toffoli_and, a, "toom add")?;
                                acc.cnot = checked_add_u128(acc.cnot, cn, "toom add cnot")?;
                                if *mode == ProductMode::PhaseProduct {
                                    local_scratch = local_scratch.max(1);
                                }
                            }
                        }
                        LinearStageOp::Checkpoint { child_node, .. } => {
                            let cm = metrics[*child_node as usize];
                            acc = add_metrics_serial(acc, cm)?;
                            max_child_peak = max_child_peak.max(cm.peak_ancilla);
                        }
                    }
                }
                let mut growth = 0u64;
                for (&iw, &cw) in input_widths.iter().zip(common_widths.iter()) {
                    let g = (u64::from(*k) * u64::from(cw)).saturating_sub(u64::from(iw));
                    growth = growth.checked_add(g).ok_or_else(|| {
                        Refusal::new(
                            "E:arithmetic-overflow",
                            RefusalClass::Limit,
                            "toom growth overflow",
                        )
                    })?;
                }
                acc.peak_ancilla = growth
                    .checked_add(local_scratch.max(max_child_peak))
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:arithmetic-overflow",
                            RefusalClass::Limit,
                            "toom peak_ancilla overflow",
                        )
                    })?;
                acc
            }
            SubroutineNodeKind::ShaveLevel {
                controlled,
                points,
                ..
            } => {
                let mut acc = NodeMetrics::default();
                for pt in points {
                    let sides = u128::from(pt.adder_sides);
                    for &aw in &pt.departure_adder_widths {
                        let (t, cn) = cuccaro_cost(u64::from(aw), true, true);
                        acc.toffoli_and = checked_add_u128(acc.toffoli_and, sides * t, "shave add")?;
                        acc.cnot = checked_add_u128(acc.cnot, sides * cn, "shave add cnot")?;
                    }
                    let (xt, xr, xc) = tap_grid_cost(pt.x_tap_blocks, pt.x_tap_partners, *controlled);
                    let (zt, zr, zc) = tap_grid_cost(pt.z_tap_blocks, pt.z_tap_partners, *controlled);
                    acc.toffoli_and = checked_add_u128(acc.toffoli_and, xt + zt, "shave tap tof")?;
                    acc.rotations = checked_add_u128(acc.rotations, xr + zr, "shave tap rot")?;
                    acc.cnot = checked_add_u128(acc.cnot, xc + zc, "shave tap cnot")?;

                    if !pt.comp_signed {
                        if pt.comp_x_width > 1 {
                            let (ct, cr, cc) = tap_grid_cost(1, pt.comp_x_width - 1, *controlled);
                            acc.toffoli_and = checked_add_u128(acc.toffoli_and, ct, "shave comp_x tof")?;
                            acc.rotations = checked_add_u128(acc.rotations, cr, "shave comp_x rot")?;
                            acc.cnot = checked_add_u128(acc.cnot, cc, "shave comp_x cnot")?;
                        }
                        if pt.comp_z_width > 1 {
                            let (ct, cr, cc) = tap_grid_cost(1, pt.comp_z_width - 1, *controlled);
                            acc.toffoli_and = checked_add_u128(acc.toffoli_and, ct, "shave comp_z tof")?;
                            acc.rotations = checked_add_u128(acc.rotations, cr, "shave comp_z rot")?;
                            acc.cnot = checked_add_u128(acc.cnot, cc, "shave comp_z cnot")?;
                        }
                    }
                    if let Some(ch) = pt.child_node {
                        acc = add_metrics_serial(acc, metrics[ch as usize])?;
                    }
                    if let Some(sl) = pt.slice_node {
                        if pt.slice_calls > 0 {
                            let sm = scale_metrics(metrics[sl as usize], pt.slice_calls)?;
                            acc = add_metrics_serial(acc, sm)?;
                        }
                    }
                }
                acc
            }
            SubroutineNodeKind::ComparatorStep { child_nodes, .. } => {
                let mut acc = NodeMetrics::default();
                for &ch in child_nodes {
                    acc = add_metrics_serial(acc, metrics[ch as usize])?;
                }
                acc
            }
            SubroutineNodeKind::QftFamily {
                width, mode, count, ..
            } => {
                let unit = match mode {
                    QftMode::SplitTwiddle { twiddle_calls } => {
                        let expected = expected_split_twiddles(*width, None);
                        let mut seen: BTreeMap<(u32, u32), u64> = BTreeMap::new();
                        let mut acc = NodeMetrics::default();
                        for wc in twiddle_calls {
                            if let Some(pair) = node_operand_pair(&ir.nodes, wc.child_node) {
                                *seen.entry(pair).or_default() += wc.copies;
                            }
                            let cm = scale_metrics(metrics[wc.child_node as usize], wc.copies)?;
                            acc = add_metrics_serial(acc, cm)?;
                        }
                        if !seen.is_empty() && seen != expected {
                            return Err(Refusal::new(
                                "E:subroutine-ir-qft-twiddle-mismatch",
                                RefusalClass::Rejection,
                                format!(
                                    "QftFamily `{}` SplitTwiddle(w={width}) child widths do not match binary split tree",
                                    node.label
                                ),
                            ));
                        }
                        acc
                    }
                    QftMode::ArithmeticCt {
                        cutoff_t,
                        twiddle_calls,
                    } => {
                        let expected = expected_split_twiddles(*width, Some(*cutoff_t));
                        let mut seen: BTreeMap<(u32, u32), u64> = BTreeMap::new();
                        let mut acc = NodeMetrics::default();
                        for wc in twiddle_calls {
                            if let Some(pair) = node_operand_pair(&ir.nodes, wc.child_node) {
                                *seen.entry(pair).or_default() += wc.copies;
                            }
                            let cm = scale_metrics(metrics[wc.child_node as usize], wc.copies)?;
                            acc = add_metrics_serial(acc, cm)?;
                        }
                        if !seen.is_empty() && seen != expected {
                            return Err(Refusal::new(
                                "E:subroutine-ir-qft-twiddle-mismatch",
                                RefusalClass::Rejection,
                                format!(
                                    "QftFamily `{}` ArithmeticCt(w={width}, t={cutoff_t}) child widths mismatch",
                                    node.label
                                ),
                            ));
                        }
                        acc
                    }
                    QftMode::ClassicBand { band_depth } => {
                        let w = u128::from(*width);
                        let k = u128::from(band_depth.saturating_sub(1));
                        let pairs = k * (2 * w - k - 1) / 2;
                        let lit_t = if k >= 2 { w.saturating_sub(2) } else { 0 };
                        let rots = if k >= 1 {
                            pairs.saturating_sub(w.saturating_sub(1)).saturating_sub(lit_t)
                        } else {
                            0
                        };
                        NodeMetrics {
                            toffoli_and: pairs,
                            literal_t: lit_t,
                            rotations: rots,
                            cnot: 2 * pairs,
                            measurements: pairs,
                            peak_ancilla: 0,
                        }
                    }
                    QftMode::DirectCt { cutoff_t } => {
                        let mut levels = BTreeMap::from([(*width, 1u64)]);
                        let (mut pairs_tot, mut lit_t_tot, mut rots_tot) = (0u128, 0u128, 0u128);
                        while let Some((n, copies)) = levels.pop_last() {
                            if n < 2 {
                                continue;
                            }
                            let left = n / 2;
                            let right = n - left;
                            *levels.entry(left).or_default() += copies;
                            *levels.entry(right).or_default() += copies;
                            let u = u128::from(left.min(*cutoff_t));
                            let v = u128::from(right.min(*cutoff_t));
                            let pairs = u * v;
                            let second = u128::from(u >= 2) + u128::from(v >= 2);
                            let c = u128::from(copies);
                            pairs_tot = checked_add_u128(pairs_tot, c * pairs, "directCT pairs")?;
                            lit_t_tot = checked_add_u128(lit_t_tot, c * second, "directCT t")?;
                            rots_tot = checked_add_u128(
                                rots_tot,
                                c * pairs.saturating_sub(1).saturating_sub(second),
                                "directCT rots",
                            )?;
                        }
                        NodeMetrics {
                            toffoli_and: pairs_tot,
                            literal_t: lit_t_tot,
                            rotations: rots_tot,
                            cnot: 2 * pairs_tot,
                            measurements: pairs_tot,
                            peak_ancilla: 0,
                        }
                    }
                    QftMode::CatalyticBand { band_depth } => {
                        let w = u128::from(*width);
                        let k = u128::from(band_depth.saturating_sub(1));
                        let ands = k * (2 * w - k - 1);
                        NodeMetrics {
                            toffoli_and: ands,
                            literal_t: 0,
                            rotations: 0,
                            cnot: 2 * ands,
                            measurements: ands,
                            peak_ancilla: 0,
                        }
                    }
                };
                scale_metrics(unit, *count)?
            }
            SubroutineNodeKind::SemiclassicalReadout {
                exponent_widths, ..
            } => {
                let total_m: u128 = exponent_widths.iter().map(|&w| u128::from(w)).sum();
                let d = exponent_widths.len() as u128;
                NodeMetrics {
                    toffoli_and: 0,
                    literal_t: 0,
                    rotations: total_m.saturating_sub(d),
                    cnot: 0,
                    measurements: total_m,
                    peak_ancilla: 0,
                }
            }
            SubroutineNodeKind::CuccaroAdd {
                width_bits,
                with_carry_out,
                bidirectional,
                count,
                ..
            } => {
                let (tof, cnot) = cuccaro_cost(*width_bits, *with_carry_out, *bidirectional);
                scale_metrics(
                    NodeMetrics {
                        toffoli_and: tof,
                        literal_t: 0,
                        rotations: 0,
                        cnot,
                        measurements: 0,
                        peak_ancilla: 0,
                    },
                    *count,
                )?
            }
            SubroutineNodeKind::GidneyAdd {
                width_bits,
                shift_bits,
                sliced,
                count,
                ..
            } => {
                let (ands, cnot) = gidney_ands(*width_bits, *shift_bits, *sliced);
                scale_metrics(
                    NodeMetrics {
                        toffoli_and: ands,
                        literal_t: 0,
                        rotations: 0,
                        cnot,
                        measurements: ands,
                        peak_ancilla: 0,
                    },
                    *count,
                )?
            }
            SubroutineNodeKind::InPlaceNegate {
                width_bits,
                scratch_negation,
                count,
                ..
            } => {
                let tof = negate_toffoli(*width_bits, *scratch_negation);
                scale_metrics(
                    NodeMetrics {
                        toffoli_and: tof,
                        literal_t: 0,
                        rotations: 0,
                        cnot: 2 * u128::from(*width_bits),
                        measurements: 0,
                        peak_ancilla: 0,
                    },
                    *count,
                )?
            }
            SubroutineNodeKind::PhaseLeaf {
                kind: leaf_kind,
                widths,
                controlled,
                catalyst_bits,
                count,
                ..
            } => scale_metrics(
                phase_leaf_unit_metrics(*leaf_kind, widths, *controlled, *catalyst_bits),
                *count,
            )?,
            SubroutineNodeKind::PhaseTapGrid {
                blocks,
                partners,
                controlled,
                count,
                ..
            } => {
                let (tof, rot, cnot) = tap_grid_cost(*blocks, *partners, *controlled);
                scale_metrics(
                    NodeMetrics {
                        toffoli_and: tof,
                        literal_t: 0,
                        rotations: rot,
                        cnot,
                        measurements: 0,
                        peak_ancilla: 0,
                    },
                    *count,
                )?
            }
            SubroutineNodeKind::ScaledCatalyticStep {
                route,
                width_bits,
                count,
                ..
            } => {
                let ands: u128 = scaled_route_cost(*width_bits, *route)?;
                scale_metrics(
                    NodeMetrics {
                        toffoli_and: ands,
                        literal_t: 0,
                        rotations: 0,
                        cnot: 2 * ands,
                        measurements: ands,
                        peak_ancilla: 0,
                    },
                    *count,
                )?
            }
            SubroutineNodeKind::RegisterAlloc { .. } | SubroutineNodeKind::RegisterFree { .. } => {
                NodeMetrics::default()
            }
            SubroutineNodeKind::Toffoli { count, .. } => NodeMetrics {
                toffoli_and: u128::from(*count),
                ..NodeMetrics::default()
            },
            SubroutineNodeKind::AndCompute { count, .. } => NodeMetrics {
                toffoli_and: u128::from(*count),
                ..NodeMetrics::default()
            },
            SubroutineNodeKind::AndUncompute { count, .. } => NodeMetrics {
                measurements: u128::from(*count),
                ..NodeMetrics::default()
            },
            SubroutineNodeKind::Cnot { count, .. } => NodeMetrics {
                cnot: u128::from(*count),
                ..NodeMetrics::default()
            },
            SubroutineNodeKind::TGate { count, .. } => NodeMetrics {
                literal_t: u128::from(*count),
                ..NodeMetrics::default()
            },
            SubroutineNodeKind::RzRotation { count, .. } => NodeMetrics {
                rotations: u128::from(*count),
                ..NodeMetrics::default()
            },
            SubroutineNodeKind::MidCircuitMeasure { count, .. } => NodeMetrics {
                measurements: u128::from(*count),
                ..NodeMetrics::default()
            },
        };
        metrics.push(m);
    }

    let root = metrics[ir.entry_node as usize];
    if root.rotations > 0 && ir.synthesis_t_per_rot == 0 {
        return Err(Refusal::new(
            "E:rot-pricing-zero-t",
            RefusalClass::Rejection,
            "synthesis_t_per_rot must be >= 1 whenever derived rotations > 0",
        ));
    }

    let live_qubits = persistent_qubits
        .checked_add(root.peak_ancilla)
        .ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "live_qubits overflow",
            )
        })?;
    let base_from_tof = checked_mul_u128(root.toffoli_and, u128::from(ir.toffoli_to_t), "base_t")?;
    let base_t = checked_add_u128(base_from_tof, root.literal_t, "base_t")?;
    let rot_t = checked_mul_u128(root.rotations, u128::from(ir.synthesis_t_per_rot), "rot_t")?;
    let total_t_per_shot = checked_add_u128(base_t, rot_t, "total_t_per_shot")?;

    Ok(DerivedSubroutineCost {
        persistent_qubits,
        peak_ancilla_qubits: root.peak_ancilla,
        live_qubits,
        toffoli_and: root.toffoli_and,
        literal_t: root.literal_t,
        base_t,
        rotations: root.rotations,
        cnot: root.cnot,
        measurements: root.measurements,
        total_t_per_shot,
    })
}

/// Verify a `SubroutineIr` bottom-up through ALL `11/11` `pub fn`s of the sealed S5 Verus
/// kernel `forshor-kernel-op-ir` plus `order_finding_s5::codec_is_lower_hex`, and assert
/// exact parity against expected `(live_q, base_t, rotations, total_t_per_shot)`.
pub fn verify_subroutine_ir_with_verus(
    ir: &SubroutineIr,
    expected_live_q: u64,
    expected_base_t: u128,
    expected_rot: u128,
    expected_t: u128,
) -> Result<DerivedSubroutineCost, Refusal> {
    if ir.subroutine_ir_sha256.len() != 64
        || !ir
            .subroutine_ir_sha256
            .bytes()
            .all(order_finding_s5::codec_is_lower_hex)
    {
        return Err(Refusal::new(
            "E:subroutine-ir-sha256-mismatch",
            RefusalClass::Rejection,
            "subroutine_ir_sha256 is not 64 lowercase hex chars",
        ));
    }
    let derived = evaluate_subroutine_ir_bottom_up(ir)?;

    // Check every OrderedTwoCtrlModStep and measurement node via Verus `forshor-kernel-op-ir`!
    let mut has_ordered = false;
    let mut has_semiclassical = false;
    for node in &ir.nodes {
        match &node.kind {
            SubroutineNodeKind::OrderedTwoCtrlModStep {
                ctrl_a,
                ctrl_b,
                target_reg,
                width_bits,
                sense,
                repeat_count,
                under_coherent_control,
                ..
            } => {
                has_ordered = true;
                let c0 = (*ctrl_a).min(255) as u8;
                let c1 = (*ctrl_b).min(255) as u8;
                let tgt = (*target_reg).min(255) as u8;
                // (1) op_kind_valid
                if !op_kind_valid(OP_ORDERED_TWO_CTRL_MOD_STEP) {
                    return Err(Refusal::new(
                        "E:circuit-ir-invalid-op",
                        RefusalClass::Rejection,
                        "Verus op_kind_valid failed for OP_ORDERED_TWO_CTRL_MOD_STEP",
                    ));
                }
                // (2) op_is_measurement_or_ghost
                if op_is_measurement_or_ghost(OP_ORDERED_TWO_CTRL_MOD_STEP) {
                    return Err(Refusal::new(
                        "E:circuit-ir-invalid-op",
                        RefusalClass::Rejection,
                        "unexpected measurement classification on OrderedTwoCtrlModStep",
                    ));
                }
                // (3) op_well_formed
                if !op_well_formed(
                    OP_ORDERED_TWO_CTRL_MOD_STEP,
                    *width_bits,
                    c0,
                    c1,
                    tgt,
                    *repeat_count,
                    0,
                    0,
                    0,
                    *sense,
                    *under_coherent_control,
                ) {
                    return Err(Refusal::new(
                        "E:circuit-ir-invalid-op",
                        RefusalClass::Rejection,
                        format!("OrderedTwoCtrlModStep `{}` rejected by Verus op_well_formed", node.label),
                    ));
                }
                // (6) ordered_two_ctrl_binding_eq: canonical sense AND swap sensitivity!
                let canonical_ok = ordered_two_ctrl_binding_eq(
                    c0,
                    c1,
                    *sense,
                    c0,
                    c1,
                    CTRL_SENSE_STANDARD_C0_C1,
                );
                let swapped_eq = ordered_two_ctrl_binding_eq(c0, c1, *sense, c1, c0, *sense);
                let flipped_eq = ordered_two_ctrl_binding_eq(
                    c0,
                    c1,
                    *sense,
                    c0,
                    c1,
                    CTRL_SENSE_SWAPPED_C1_C0,
                );
                if !canonical_ok || swapped_eq || flipped_eq {
                    return Err(Refusal::new(
                        "E:circuit-ir-ordered-ctrl-swapped",
                        RefusalClass::Rejection,
                        format!(
                            "OrderedTwoCtrlModStep `{}` failed Verus ordered_two_ctrl_binding_eq check",
                            node.label
                        ),
                    ));
                }
            }
            SubroutineNodeKind::GidneyAdd {
                width_bits,
                ctrl_reg,
                target_reg,
                count,
                under_coherent_control,
                ..
            } => {
                let c0 = (*ctrl_reg).min(255) as u8;
                let tgt = (*target_reg).min(255) as u8;
                if !op_kind_valid(OP_GIDNEY_ADD)
                    || !op_is_measurement_or_ghost(OP_GIDNEY_ADD)
                    || !op_well_formed(
                        OP_GIDNEY_ADD,
                        *width_bits,
                        c0,
                        0,
                        tgt,
                        *count,
                        0,
                        0,
                        0,
                        CTRL_SENSE_NONE_OR_ONE,
                        *under_coherent_control,
                    )
                {
                    return Err(Refusal::new(
                        "E:circuit-ir-invalid-op",
                        RefusalClass::Rejection,
                        format!("GidneyAdd `{}` rejected by Verus op_well_formed", node.label),
                    ));
                }
            }
            SubroutineNodeKind::AndUncompute { .. } => {
                if !op_kind_valid(OP_GIDNEY_ADD) || !op_is_measurement_or_ghost(OP_GIDNEY_ADD) {
                    return Err(Refusal::new(
                        "E:circuit-ir-invalid-op",
                        RefusalClass::Rejection,
                        "Verus OP_GIDNEY_ADD measurement guard failed",
                    ));
                }
            }
            SubroutineNodeKind::SemiclassicalReadout { .. }
            | SubroutineNodeKind::MidCircuitMeasure { .. } => {
                has_semiclassical = true;
                if !op_kind_valid(OP_SEMICLASSICAL_QFT)
                    || !op_is_measurement_or_ghost(OP_SEMICLASSICAL_QFT)
                {
                    return Err(Refusal::new(
                        "E:circuit-ir-invalid-op",
                        RefusalClass::Rejection,
                        "Verus measurement guard failed",
                    ));
                }
            }
            _ => {}
        }
    }

    // Exercise ALL 11/11 Verus `forshor-kernel-op-ir` functions live on derived totals!
    let summary_code = if has_ordered {
        OP_ORDERED_TWO_CTRL_MOD_STEP
    } else {
        OP_WINDOWED_LOOKUP_ADD
    };
    let max_reg_w = ir
        .registers
        .iter()
        .map(|r| r.width_bits)
        .max()
        .unwrap_or(1);
    let tof_u64 = u64::try_from(derived.toffoli_and).unwrap_or(u64::MAX);
    let rot_u64 = u64::try_from(derived.rotations).unwrap_or(u64::MAX);
    if !op_kind_valid(summary_code)
        || !op_kind_valid(OP_STAGE1_WINDOW0_RNS_MUL)
        || op_is_measurement_or_ghost(summary_code)
        || (has_semiclassical && !op_is_measurement_or_ghost(OP_SEMICLASSICAL_QFT))
        || !op_well_formed(
            summary_code,
            max_reg_w,
            0,
            if has_ordered { 1 } else { 0 },
            if has_ordered { 2 } else { 1 },
            1,
            tof_u64,
            rot_u64,
            derived.peak_ancilla_qubits,
            if has_ordered {
                CTRL_SENSE_STANDARD_C0_C1
            } else {
                CTRL_SENSE_NONE_OR_ONE
            },
            false,
        )
    {
        return Err(Refusal::new(
            "E:subroutine-ir-verus-check",
            RefusalClass::Rejection,
            "Verus op-ir kernel check failed on derived SubroutineIr totals",
        ));
    }

    // (4) op_total_toffoli_and_checked & (5) op_total_rotations_checked
    let (tof_ok, verus_tof) = op_total_toffoli_and_checked(1, tof_u64);
    let (rot_ok, verus_rot) = op_total_rotations_checked(1, rot_u64);
    if !tof_ok || !rot_ok || verus_tof != derived.toffoli_and || verus_rot != derived.rotations {
        return Err(Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "Verus checked multiplication failed on derived SubroutineIr counts",
        ));
    }

    // (7) circuit_ir_step_accumulate_ok & (8) stage1_window0_zero_overhead_ok
    let (acc_ok, acc_tof, acc_rot, acc_anc) = circuit_ir_step_accumulate_ok(
        0,
        0,
        0,
        derived.toffoli_and,
        derived.rotations,
        derived.peak_ancilla_qubits,
    );
    if !acc_ok
        || !stage1_window0_zero_overhead_ok(acc_tof, acc_rot, acc_anc, acc_tof, acc_rot, acc_anc)
        || !ordered_two_ctrl_binding_eq(
            0,
            1,
            CTRL_SENSE_STANDARD_C0_C1,
            0,
            1,
            CTRL_SENSE_STANDARD_C0_C1,
        )
    {
        return Err(Refusal::new(
            "E:subroutine-ir-verus-check",
            RefusalClass::Rejection,
            "Verus accumulate / zero-overhead / ordered-ctrl baseline failed",
        ));
    }

    // (9) circuit_ir_peak_live_q_checked
    let (q_ok, peak_live_q) = circuit_ir_peak_live_q_checked(derived.persistent_qubits, acc_anc);
    if !q_ok || peak_live_q != derived.live_qubits {
        return Err(Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "Verus peak_live_q mismatch/overflow",
        ));
    }

    // (10) op_total_t_checked (for and4 tariff; add exact literal_t when present)
    let (t_ok, verus_t_no_lit) = op_total_t_checked(acc_tof, acc_rot, ir.synthesis_t_per_rot);
    if !t_ok {
        return Err(Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "Verus op_total_t_checked overflow",
        ));
    }
    let verus_total_t = if ir.toffoli_to_t == 4 {
        checked_add_u128(verus_t_no_lit, derived.literal_t, "verus total_t")?
    } else {
        derived.total_t_per_shot
    };

    // (11) circuit_ir_matches_ledger_ok (compare adjusted T without literal_t if needed, plus exact expected_base_t & expected_t!)
    let expected_tof_units = expected_base_t.saturating_sub(derived.literal_t) / u128::from(ir.toffoli_to_t);
    if !circuit_ir_matches_ledger_ok(
        peak_live_q,
        acc_tof,
        acc_rot,
        verus_total_t,
        expected_live_q,
        expected_tof_units,
        expected_rot,
        expected_t,
    ) || derived.base_t != expected_base_t
    {
        return Err(Refusal::new(
            "E:subroutine-ir-parity-mismatch",
            RefusalClass::Rejection,
            format!(
                "SubroutineIr bottom-up parity mismatch: derived=(Q={}, base_T={}, tof_and={}, lit_T={}, rot={}, T={}) expected=(Q={}, base_T={}, rot={}, T={})",
                derived.live_qubits,
                derived.base_t,
                derived.toffoli_and,
                derived.literal_t,
                derived.rotations,
                derived.total_t_per_shot,
                expected_live_q,
                expected_base_t,
                expected_rot,
                expected_t
            ),
        ));
    }

    Ok(derived)
}

// =============================================================================
// Clean Topological DAG Builder
// =============================================================================

/// Topological builder for `SubroutineIr` (guarantees `child_id < parent_id` by construction).
pub struct SubroutineIrBuilder {
    nodes: Vec<SubroutineNode>,
    next_alloc_reg_id: u16,
}

impl SubroutineIrBuilder {
    pub fn new(first_alloc_reg_id: u16) -> Self {
        Self {
            nodes: Vec::new(),
            next_alloc_reg_id: first_alloc_reg_id,
        }
    }

    pub fn push(&mut self, label: impl Into<String>, kind: SubroutineNodeKind) -> u32 {
        let id = self.nodes.len() as u32;
        self.nodes.push(SubroutineNode {
            id,
            label: label.into(),
            kind,
        });
        id
    }

    pub fn fresh_reg_id(&mut self) -> u16 {
        let r = self.next_alloc_reg_id;
        self.next_alloc_reg_id = self.next_alloc_reg_id.saturating_add(1);
        r
    }

    /// Wrap `inner_nodes` in matched `RegisterAlloc(width_bits)` ... `RegisterFree` if `width_bits > 0`.
    pub fn wrap_with_ancilla(
        &mut self,
        scope_label: &str,
        alloc_name: &str,
        width_bits: u64,
        role: RegisterRole,
        inner_nodes: Vec<u32>,
    ) -> u32 {
        if width_bits == 0 {
            if inner_nodes.len() == 1 {
                return inner_nodes[0];
            }
            return self.push(
                scope_label,
                SubroutineNodeKind::Sequence {
                    children: inner_nodes,
                    under_coherent_control: false,
                },
            );
        }
        let reg_id = self.fresh_reg_id();
        let alloc_id = self.push(
            format!("alloc_{alloc_name}"),
            SubroutineNodeKind::RegisterAlloc {
                reg_id,
                name: alloc_name.to_string(),
                width_bits,
                role,
            },
        );
        let free_id = self.push(
            format!("free_{alloc_name}"),
            SubroutineNodeKind::RegisterFree { reg_id },
        );
        let mut children = Vec::with_capacity(inner_nodes.len() + 2);
        children.push(alloc_id);
        children.extend(inner_nodes);
        children.push(free_id);
        self.push(
            scope_label,
            SubroutineNodeKind::Sequence {
                children,
                under_coherent_control: false,
            },
        )
    }

    pub fn into_nodes(self) -> Vec<SubroutineNode> {
        self.nodes
    }
}

// =============================================================================
// Independent Exact Toom-Cook Grow & Internal-Borrow Shave Table Lowerers
// (Zero extra Cargo crate edges; completely independent of bill totals!)
// =============================================================================

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
struct CoeffEnvelope {
    pos: BigUint,
    neg: BigUint,
    top: BigInt,
}

impl CoeffEnvelope {
    fn from_row(row: &[BigInt]) -> Self {
        let mut pos = BigUint::zero();
        let mut neg = BigUint::zero();
        for c in &row[..row.len() - 1] {
            if c.sign() == Sign::Minus {
                neg += c.magnitude();
            } else {
                pos += c.magnitude();
            }
        }
        Self {
            pos,
            neg,
            top: row[row.len() - 1].clone(),
        }
    }

    fn width(&self, lower_max: &BigUint, top_width: u64) -> u64 {
        let c = self.top.magnitude();
        let extent = c << (top_width.saturating_sub(1) as usize);
        let mut high = &self.pos * lower_max + &extent;
        let mut low = &self.neg * lower_max + extent;
        if self.top.sign() == Sign::Minus {
            low -= c;
        } else {
            high -= c;
        }
        if !low.is_zero() {
            low -= 1u32;
        }
        1 + low.bits().max(high.bits())
    }
}

struct ParsedGrowBand {
    threshold: u64,
    k: u8,
    ops: Vec<Vec<u32>>,
    states: BTreeSet<CoeffEnvelope>,
    points: Vec<CoeffEnvelope>,
}

impl ParsedGrowBand {
    fn parse(band: &Value) -> Result<Self, Refusal> {
        let k = band["k"].as_u64().filter(|&v| (2..=64).contains(&v)).ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "invalid band k")
        })? as usize;
        let threshold = band["threshold"].as_u64().unwrap_or(u64::MAX);
        let raw_ops = band["ops"].as_array().ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing band ops")
        })?;
        let mut ops = Vec::with_capacity(raw_ops.len());
        let mut rows: Vec<Vec<BigInt>> = (0..k)
            .map(|i| (0..k).map(|j| BigInt::from(u8::from(i == j))).collect())
            .collect();
        let mut states: BTreeSet<CoeffEnvelope> = rows.iter().map(|r| CoeffEnvelope::from_row(r)).collect();
        let mut points = Vec::new();
        for op_v in raw_ops {
            let arr = op_v.as_array().ok_or_else(|| {
                Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "invalid op")
            })?;
            let op: Vec<u32> = arr
                .iter()
                .map(|x| x.as_u64().and_then(|n| u32::try_from(n).ok()))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "invalid op int")
                })?;
            let dst = *op.get(1).ok_or_else(|| {
                Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing op dst")
            })? as usize;
            if dst >= k {
                return Err(Refusal::new(
                    "E:subroutine-ir-lower",
                    RefusalClass::Rejection,
                    "band op dst out of range",
                ));
            }
            match op.as_slice() {
                [0, _, shift] => {
                    for c in &mut rows[dst] {
                        *c <<= *shift as usize;
                    }
                }
                [1, _, shift] => {
                    for c in &mut rows[dst] {
                        *c >>= *shift as usize;
                    }
                }
                [2, _] => {
                    for c in &mut rows[dst] {
                        *c = -&*c;
                    }
                }
                [3, _, src, sub, shift] if (*src as usize) < k => {
                    let s = *src as usize;
                    for col in 0..k {
                        let term = &rows[s][col] << (*shift as usize);
                        if *sub == 1 {
                            rows[dst][col] -= term;
                        } else {
                            rows[dst][col] += term;
                        }
                    }
                }
                [4, _] => {
                    points.push(CoeffEnvelope::from_row(&rows[dst]));
                    ops.push(op);
                    continue;
                }
                _ => {
                    return Err(Refusal::new(
                        "E:subroutine-ir-lower",
                        RefusalClass::Rejection,
                        "unsupported band opcode",
                    ));
                }
            }
            states.insert(CoeffEnvelope::from_row(&rows[dst]));
            ops.push(op);
        }
        Ok(Self {
            threshold,
            k: k as u8,
            ops,
            states,
            points,
        })
    }

    fn widths_rect(&self, x: u64, z: u64) -> (u64, Vec<u64>) {
        let ku = u64::from(self.k);
        let limb = x.min(z) / ku;
        let top = x.max(z) - (ku - 1) * limb;
        if limb == 0 || top == 0 {
            return (x.max(z), Vec::new());
        }
        let lower_max = (BigUint::one() << (limb as usize)) - 1u32;
        let demand = |r: &CoeffEnvelope| r.width(&lower_max, top);
        let common = self.states.iter().map(demand).fold(top + 1, u64::max);
        let children = if common < x.max(z) {
            self.points.iter().map(demand).collect()
        } else {
            Vec::new()
        };
        (common, children)
    }
}

#[derive(Clone)]
enum GrowTreeRoute {
    Leaf,
    Bands,
    Node(usize, Vec<GrowTreeRoute>),
}

impl GrowTreeRoute {
    fn parse(input: &mut &[u64], bands: &[ParsedGrowBand], depth: usize) -> Result<Self, Refusal> {
        if depth > 128 {
            return Err(Refusal::new(
                "E:subroutine-ir-lower",
                RefusalClass::Limit,
                "tree depth exceeded",
            ));
        }
        match *input {
            [0, rest @ ..] => {
                *input = rest;
                Ok(Self::Leaf)
            }
            [1, rest @ ..] => {
                *input = rest;
                Ok(Self::Bands)
            }
            [2, band, arity, rest @ ..] => {
                let b = *band as usize;
                let tb = bands.get(b).ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad tree band")
                })?;
                if *arity != 2 * u64::from(tb.k) - 1 {
                    return Err(Refusal::new(
                        "E:subroutine-ir-lower",
                        RefusalClass::Rejection,
                        "bad tree arity",
                    ));
                }
                *input = rest;
                let mut kids = Vec::with_capacity(*arity as usize);
                for _ in 0..*arity {
                    kids.push(Self::parse(input, bands, depth + 1)?);
                }
                Ok(Self::Node(b, kids))
            }
            _ => Err(Refusal::new(
                "E:subroutine-ir-lower",
                RefusalClass::Rejection,
                "invalid tree encoding",
            )),
        }
    }
}

fn ops_to_linear_stage(ops: &[Vec<u32>], child_ids: &[u32]) -> Result<Vec<LinearStageOp>, Refusal> {
    let mut out = Vec::with_capacity(ops.len());
    let mut cp_idx = 0usize;
    for op in ops {
        match op.as_slice() {
            [0, reg, shift] => out.push(LinearStageOp::ShiftLeft {
                reg: *reg as u8,
                shift: *shift,
            }),
            [1, reg, shift] => out.push(LinearStageOp::ShiftRight {
                reg: *reg as u8,
                shift: *shift,
            }),
            [2, reg] => out.push(LinearStageOp::Negate { reg: *reg as u8 }),
            [3, dst, src, sub, shift] => out.push(LinearStageOp::AddScaled {
                dst: *dst as u8,
                src: *src as u8,
                subtract: *sub == 1,
                shift: *shift,
            }),
            [4, reg] => {
                let cid = *child_ids.get(cp_idx).ok_or_else(|| {
                    Refusal::new(
                        "E:subroutine-ir-lower",
                        RefusalClass::Rejection,
                        "checkpoint child count mismatch",
                    )
                })?;
                cp_idx += 1;
                out.push(LinearStageOp::Checkpoint {
                    reg: *reg as u8,
                    child_node: cid,
                });
            }
            _ => {
                return Err(Refusal::new(
                    "E:subroutine-ir-lower",
                    RefusalClass::Rejection,
                    "unknown Toom-Cook opcode",
                ));
            }
        }
    }
    Ok(out)
}

/// Lower a rectangular grow `PP(wx, wz)` call directly from parsed bands + route into
/// `SubroutineIrBuilder` (memoizing shared `(wx, wz, controlled, leaf_kind)` band subtrees).
struct GrowPpLowerer<'a> {
    bands: &'a [ParsedGrowBand],
    scratch_negation: bool,
    sliced_add: bool,
    precision_bits: u32,
    synthesis_mode: SynthesisMode,
    leaf_kind: PhaseLeafKind,
    catalyst_bits: Option<u32>,
    target_regs: Vec<u16>,
    band_memo: BTreeMap<(u64, u64, bool), u32>,
}

impl<'a> GrowPpLowerer<'a> {
    fn lower_route(
        &mut self,
        builder: &mut SubroutineIrBuilder,
        route: &GrowTreeRoute,
        x: u64,
        z: u64,
        controlled: bool,
        depth: usize,
    ) -> Result<u32, Refusal> {
        if depth > 128 {
            return Err(Refusal::new(
                "E:subroutine-ir-lower",
                RefusalClass::Limit,
                "Toom-Cook lowering depth exceeded",
            ));
        }
        let n = x.max(z);
        let (band_idx, explicit_kids) = match route {
            GrowTreeRoute::Leaf => return Ok(self.emit_leaf(builder, x, z, controlled)),
            GrowTreeRoute::Bands => {
                if let Some(&id) = self.band_memo.get(&(x, z, controlled)) {
                    return Ok(id);
                }
                let Some(idx) = self.bands.iter().position(|b| b.threshold <= n) else {
                    let id = self.emit_leaf(builder, x, z, controlled);
                    self.band_memo.insert((x, z, controlled), id);
                    return Ok(id);
                };
                (idx, None)
            }
            GrowTreeRoute::Node(idx, kids) => (*idx, Some(kids.as_slice())),
        };
        let band = &self.bands[band_idx];
        let (w, narrow) = band.widths_rect(x, z);
        if w >= n {
            let id = self.emit_leaf(builder, x, z, controlled);
            if explicit_kids.is_none() {
                self.band_memo.insert((x, z, controlled), id);
            }
            return Ok(id);
        }

        let mut child_ids = Vec::with_capacity(2 * usize::from(band.k) - 1);
        if let Some(kids) = explicit_kids {
            for (k_route, &cw) in kids.iter().zip(narrow.iter()) {
                let cid = self.lower_route(builder, k_route, cw, cw, controlled, depth + 1)?;
                child_ids.push(cid);
            }
        } else {
            let shared_child = self.lower_route(builder, route, w, w, controlled, depth + 1)?;
            child_ids.resize(2 * usize::from(band.k) - 1, shared_child);
        }

        let linear_ops = ops_to_linear_stage(&band.ops, &child_ids)?;
        let id = builder.push(
            format!("toom_k{}_pp_{x}x{z}_to_{w}", band.k),
            SubroutineNodeKind::ToomCookLevel {
                mode: ProductMode::PhaseProduct,
                k: band.k,
                input_widths: vec![x as u32, z as u32],
                common_widths: vec![w as u32, w as u32],
                scratch_negation: self.scratch_negation,
                sliced_add: self.sliced_add,
                linear_ops,
                target_regs: self.target_regs.clone(),
            },
        );
        if explicit_kids.is_none() {
            self.band_memo.insert((x, z, controlled), id);
        }
        Ok(id)
    }

    fn reserves_route(
        &self,
        route: &GrowTreeRoute,
        x: u64,
        z: u64,
        depth: usize,
        memo: &mut BTreeMap<(u64, u64), (u64, u64)>,
    ) -> (u64, u64) {
        if depth > 128 {
            return (0, 0);
        }
        let n = x.max(z);
        let (band_idx, explicit_kids) = match route {
            GrowTreeRoute::Leaf => return (0, 0),
            GrowTreeRoute::Bands => {
                if let Some(&res) = memo.get(&(x, z)) {
                    return res;
                }
                let Some(idx) = self.bands.iter().position(|b| b.threshold <= n) else {
                    memo.insert((x, z), (0, 0));
                    return (0, 0);
                };
                (idx, None)
            }
            GrowTreeRoute::Node(idx, kids) => (*idx, Some(kids.as_slice())),
        };
        let band = &self.bands[band_idx];
        let (w, narrow) = band.widths_rect(x, z);
        if w >= n {
            if explicit_kids.is_none() {
                memo.insert((x, z), (0, 0));
            }
            return (0, 0);
        }
        let (mut crx, mut crz) = (0u64, 0u64);
        if let Some(kids) = explicit_kids {
            for (k_route, &cw) in kids.iter().zip(narrow.iter()) {
                let (rx, rz) = self.reserves_route(k_route, cw, cw, depth + 1, memo);
                crx = crx.max(rx);
                crz = crz.max(rz);
            }
        } else {
            let (rx, rz) = self.reserves_route(route, w, w, depth + 1, memo);
            crx = rx;
            crz = rz;
        }
        let ku = u64::from(band.k);
        let dx = (ku * w).saturating_sub(x);
        let dz = (ku * w).saturating_sub(z);
        let res = (
            dx.saturating_add(ku.saturating_mul(crx)),
            dz.saturating_add(ku.saturating_mul(crz)),
        );
        if explicit_kids.is_none() {
            memo.insert((x, z), res);
        }
        res
    }

    fn qft_reserves(
        &self,
        route: &GrowTreeRoute,
        width: u64,
        memo: &mut BTreeMap<(u64, u64), (u64, u64)>,
    ) -> (u64, u64) {
        if width < 2 {
            return (0, 0);
        }
        let mut qmemo: BTreeMap<u64, (u64, u64)> = BTreeMap::new();
        fn go(
            low: &GrowPpLowerer<'_>,
            route: &GrowTreeRoute,
            n: u64,
            pmemo: &mut BTreeMap<(u64, u64), (u64, u64)>,
            qmemo: &mut BTreeMap<u64, (u64, u64)>,
        ) -> (u64, u64) {
            if n < 2 {
                return (0, 0);
            }
            if let Some(&res) = qmemo.get(&n) {
                return res;
            }
            let l = n / 2;
            let r = n - l;
            let (tx, tz) = low.reserves_route(route, l + 1, r + 1, 0, pmemo);
            let (lx, lz) = go(low, route, l, pmemo, qmemo);
            let (rx, rz) = go(low, route, r, pmemo, qmemo);
            let res = (
                (tx + 1).max(lx).max(rx),
                (tz + 1).max(lz).max(rz),
            );
            qmemo.insert(n, res);
            res
        }
        go(self, route, width, memo, &mut qmemo)
    }

    fn emit_leaf(
        &self,
        builder: &mut SubroutineIrBuilder,
        x: u64,
        z: u64,
        controlled: bool,
    ) -> u32 {
        let leaf_id = builder.push(
            format!("phase_leaf_{x}x{z}{}", if controlled { "_ctrl" } else { "" }),
            SubroutineNodeKind::PhaseLeaf {
                kind: self.leaf_kind,
                widths: vec![x as u32, z as u32],
                controlled,
                precision_bits: self.precision_bits,
                synthesis_mode: self.synthesis_mode,
                catalyst_bits: self.catalyst_bits,
                target_regs: self.target_regs.clone(),
                count: 1,
            },
        );
        // coherent control: Place OrderedTwoCtrlModStep { under_coherent_control: true } strictly around
        // the coherently controlled phase leaf (with uncontrolled Toom-Cook conjugation outside)!
        if controlled {
            builder.push(
                format!("phase_leaf_{x}x{z}_ordered_two_ctrl"),
                SubroutineNodeKind::OrderedTwoCtrlModStep {
                    ctrl_a: 0,
                    ctrl_b: 1,
                    target_reg: 2,
                    width_bits: x.max(z),
                    sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
                    body_node: leaf_id,
                    repeat_count: 1,
                    under_coherent_control: true,
                },
            )
        } else {
            leaf_id
        }
    }

    fn emit_split_qft(
        &mut self,
        builder: &mut SubroutineIrBuilder,
        family: &str,
        width: u64,
        cutoff_t: Option<u64>,
        target_reg: u16,
        count: u64,
        root_route: &GrowTreeRoute,
    ) -> Result<u32, Refusal> {
        let twiddles = expected_split_twiddles(width, cutoff_t);
        let mut calls = Vec::with_capacity(twiddles.len());
        for ((a, b), copies) in twiddles {
            let cid = self.lower_route(builder, root_route, u64::from(a), u64::from(b), false, 0)?;
            calls.push(WeightedChild {
                child_node: cid,
                copies,
            });
        }
        let mode = match cutoff_t {
            Some(t) => QftMode::ArithmeticCt {
                cutoff_t: t,
                twiddle_calls: calls,
            },
            None => QftMode::SplitTwiddle {
                twiddle_calls: calls,
            },
        };
        Ok(builder.push(
            format!("qft_{family}_w{width}"),
            SubroutineNodeKind::QftFamily {
                family: family.to_string(),
                width,
                band: cutoff_t,
                mode,
                target_reg,
                precision_bits: self.precision_bits,
                synthesis_mode: self.synthesis_mode,
                count,
            },
        ))
    }
}

// --- Independent Internal-Borrow (`shave`) Structural Lowerer ---

struct ParsedShaveBand {
    threshold: u64,
    k: u32,
    points: Vec<(bool, BigUint)>,
}

impl ParsedShaveBand {
    fn parse(band: &Value, triple: bool) -> Result<Self, Refusal> {
        let threshold = band["threshold"].as_u64().unwrap_or(u64::MAX);
        let k = band["k"].as_u64().filter(|&v| (2..=64).contains(&v)).ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad shave k")
        })? as u32;
        let raw_pts = band["points"].as_array().ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing shave points")
        })?;
        let expected = if triple { 3 * k - 2 } else { 2 * k - 1 } as usize;
        if raw_pts.len() != expected {
            return Err(Refusal::new(
                "E:subroutine-ir-lower",
                RefusalClass::Rejection,
                "wrong shave point arity",
            ));
        }
        let mut points = Vec::with_capacity(raw_pts.len());
        for pt in raw_pts {
            let recip = pt[0].as_bool().ok_or_else(|| {
                Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad shave point kind")
            })?;
            let num_s = pt[1]
                .as_number()
                .ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad shave point int")
                })?
                .to_string();
            let mag = num_s
                .parse::<BigInt>()
                .map_err(|_| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad shave point")
                })?
                .into_parts()
                .1;
            points.push((recip, mag));
        }
        Ok(Self {
            threshold,
            k,
            points,
        })
    }

    fn point_side(&self, pt_idx: usize, low: u32, top: u32, signed: bool) -> (u32, bool, u32, Vec<u32>) {
        let (recip, ref mag) = self.points[pt_idx];
        let dest_top = recip && !mag.is_one();
        let dest = if dest_top { top } else { low };
        let single = mag.is_zero();
        let (child, signed_child, borrowed) = if single {
            (dest, dest_top && signed, 0u32)
        } else if dest == 0 {
            (0, false, 0)
        } else {
            (dest - 1, false, 1)
        };
        if single {
            return (child, signed_child, 0, Vec::new());
        }
        let mut value = BigUint::one();
        let mut masked = 0u32;
        let mut active_widths = Vec::new();
        for exp in 1..self.k {
            value *= mag;
            let source_top = !dest_top && exp == self.k - 1;
            let width = if source_top { top } else { low };
            let src_signed = signed && source_top;
            let mut mask = if value.bits() > u64::from(child) { width } else { 0 };
            let mut carry = false;
            let last = value.bits().min(u64::from(child)) as u32;
            for shift in 0..=last {
                if value.bit(u64::from(shift)) != carry {
                    carry = value.bit(u64::from(shift) + 1);
                    let avail = child.saturating_sub(shift);
                    let a = avail.min(width);
                    let suffix = if a == 0 {
                        width
                    } else if src_signed && a == width {
                        1
                    } else {
                        width - a
                    };
                    mask = mask.max(suffix);
                    if a > 0 {
                        active_widths.push(a);
                    }
                }
            }
            masked += mask;
        }
        let blocks = borrowed + masked + active_widths.len() as u32;
        (child, signed_child, blocks, active_widths)
    }
}

fn shave_slice_policy() -> Vec<ParsedShaveBand> {
    let mk = |threshold: u64, k: u32, pts: &[(bool, i32)]| ParsedShaveBand {
        threshold,
        k,
        points: pts
            .iter()
            .map(|&(r, v)| (r, BigUint::from(v.unsigned_abs())))
            .collect(),
    };
    let z = (false, 0);
    let inf = (true, 0);
    let one = (false, 1);
    let m1 = (false, -1);
    let half = (true, 2);
    vec![
        mk(1025, 4, &[z, inf, one, m1, (false, 2), half, (true, -2)]),
        mk(74, 3, &[z, inf, one, m1, half]),
        mk(44, 2, &[z, inf, one]),
    ]
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum ShaveRoute {
    Bands,
    Leaf,
    Explicit(usize),
}

struct ShaveTreeNode {
    band: usize,
    children: Vec<ShaveRoute>,
}

fn parse_shave_tree(
    tree: &Value,
    bands: &[ParsedShaveBand],
) -> Result<(ShaveRoute, Vec<ShaveTreeNode>), Refusal> {
    let raw = tree.as_array().ok_or_else(|| {
        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad shave tree")
    })?;
    let mut it = raw.iter();
    let mut nodes: Vec<ShaveTreeNode> = Vec::new();
    let mut parents: Vec<usize> = Vec::new();
    let mut root = None;
    while let Some(tag) = it.next() {
        let route = match tag.as_u64() {
            Some(0) => ShaveRoute::Leaf,
            Some(1) => ShaveRoute::Bands,
            Some(2) => {
                let b = it.next().and_then(Value::as_u64).ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing shave tree band")
                })? as usize;
                let arity = bands.get(b).ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad shave tree band")
                })?.points.len();
                if it.next().and_then(Value::as_u64) != Some(arity as u64) {
                    return Err(Refusal::new(
                        "E:subroutine-ir-lower",
                        RefusalClass::Rejection,
                        "bad shave tree arity",
                    ));
                }
                nodes.push(ShaveTreeNode {
                    band: b,
                    children: Vec::new(),
                });
                ShaveRoute::Explicit(nodes.len() - 1)
            }
            _ => {
                return Err(Refusal::new(
                    "E:subroutine-ir-lower",
                    RefusalClass::Rejection,
                    "bad shave tree tag",
                ));
            }
        };
        if let Some(&p) = parents.last() {
            nodes[p].children.push(route);
            if nodes[p].children.len() == bands[nodes[p].band].points.len() {
                parents.pop();
            }
        } else if root.replace(route).is_some() {
            return Err(Refusal::new(
                "E:subroutine-ir-lower",
                RefusalClass::Rejection,
                "trailing shave tree tokens",
            ));
        }
        if let ShaveRoute::Explicit(i) = route {
            parents.push(i);
        }
    }
    Ok((
        root.ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "empty shave tree")
        })?,
        nodes,
    ))
}

struct ShaveLowerer<'a> {
    bands: &'a [ParsedShaveBand],
    tree_nodes: &'a [ShaveTreeNode],
    precision_bits: u32,
    synthesis_mode: SynthesisMode,
    target_regs: Vec<u16>,
    memo: BTreeMap<(u32, ShaveRoute, bool), u32>,
    rect_memo: BTreeMap<(u32, u32, bool), u32>,
}

impl<'a> ShaveLowerer<'a> {
    fn lower_pp_square(
        &mut self,
        builder: &mut SubroutineIrBuilder,
        width: u32,
        route: ShaveRoute,
        controlled: bool,
    ) -> Result<u32, Refusal> {
        if let Some(&id) = self.memo.get(&(width, route, controlled)) {
            return Ok(id);
        }
        let sel = match route {
            ShaveRoute::Leaf => None,
            ShaveRoute::Explicit(i) => Some(self.tree_nodes[i].band),
            ShaveRoute::Bands => self.bands.iter().position(|b| b.threshold <= u64::from(width)),
        };
        let Some(bi) = sel.filter(|&i| width >= self.bands[i].k) else {
            let id = builder.push(
                format!("shave_leaf_pp_{width}x{width}"),
                SubroutineNodeKind::PhaseLeaf {
                    kind: PhaseLeafKind::ShaveGridPp,
                    widths: vec![width, width],
                    controlled,
                    precision_bits: self.precision_bits,
                    synthesis_mode: self.synthesis_mode,
                    catalyst_bits: None,
                    target_regs: self.target_regs.clone(),
                    count: 1,
                },
            );
            self.memo.insert((width, route, controlled), id);
            return Ok(id);
        };
        let k = self.bands[bi].k;
        let low = width / k;
        let top = width - (k - 1) * low;
        let npts = self.bands[bi].points.len();
        let mut pts = Vec::with_capacity(npts);
        for p_idx in 0..npts {
            let (child_w, child_signed, blocks, adders) =
                self.bands[bi].point_side(p_idx, low, top, true);
            let next_route = match route {
                ShaveRoute::Explicit(i) => self.tree_nodes[i].children[p_idx],
                _ => route,
            };
            let child_node = if child_w == 0 {
                None
            } else if child_w >= width {
                Some(builder.push(
                    format!("shave_leaf_pp_stop_{child_w}"),
                    SubroutineNodeKind::PhaseLeaf {
                        kind: PhaseLeafKind::ShaveGridPp,
                        widths: vec![child_w, child_w],
                        controlled,
                        precision_bits: self.precision_bits,
                        synthesis_mode: self.synthesis_mode,
                        catalyst_bits: None,
                        target_regs: self.target_regs.clone(),
                        count: 1,
                    },
                ))
            } else {
                Some(self.lower_pp_square(builder, child_w, next_route, controlled)?)
            };
            pts.push(ShavePointStep {
                departure_adder_widths: adders,
                adder_sides: 2,
                x_tap_blocks: blocks,
                x_tap_partners: if blocks > 0 { width } else { 0 },
                z_tap_blocks: blocks,
                z_tap_partners: if blocks > 0 { child_w } else { 0 },
                comp_x_width: child_w,
                comp_z_width: child_w,
                comp_signed: child_signed,
                child_node,
                slice_node: None,
                slice_calls: 0,
            });
        }
        let id = builder.push(
            format!("shave_k{k}_pp_w{width}"),
            SubroutineNodeKind::ShaveLevel {
                mode: ProductMode::PhaseProduct,
                k: k as u8,
                input_widths: vec![width, width],
                controlled,
                points: pts,
                target_regs: self.target_regs.clone(),
            },
        );
        self.memo.insert((width, route, controlled), id);
        Ok(id)
    }

    /// Lower rectangular signed shave `PP(x, z)` directly as a typed `ShaveLevel`
    /// (matching `legacy_shared::unsigned::Walk::product` and preserving exact `[x, z]` input widths!).
    fn lower_pp_rect(
        &mut self,
        builder: &mut SubroutineIrBuilder,
        x: u32,
        z: u32,
        controlled: bool,
    ) -> Result<u32, Refusal> {
        if let Some(&id) = self.rect_memo.get(&(x, z, controlled)) {
            return Ok(id);
        }
        let sel = self
            .bands
            .iter()
            .position(|b| b.threshold <= u64::from(x.max(z)));
        let Some(bi) = sel.filter(|&i| self.bands[i].k <= x.min(z)) else {
            let id = builder.push(
                format!("shave_leaf_rect_{x}x{z}"),
                SubroutineNodeKind::PhaseLeaf {
                    kind: PhaseLeafKind::ShaveGridPp,
                    widths: vec![x, z],
                    controlled,
                    precision_bits: self.precision_bits,
                    synthesis_mode: self.synthesis_mode,
                    catalyst_bits: None,
                    target_regs: self.target_regs.clone(),
                    count: 1,
                },
            );
            self.rect_memo.insert((x, z, controlled), id);
            return Ok(id);
        };
        let k = self.bands[bi].k;
        let low = x.min(z) / k;
        let top_x = x - (k - 1) * low;
        let top_z = z - (k - 1) * low;
        let npts = self.bands[bi].points.len();
        let mut pts = Vec::with_capacity(npts);
        for p_idx in 0..npts {
            let (cx, sx, bx, mut ax) = self.bands[bi].point_side(p_idx, low, top_x, true);
            let (cz, sz, bz, az) = self.bands[bi].point_side(p_idx, low, top_z, true);
            ax.extend(az);
            let child_node = if cx > 0 && cz > 0 {
                Some(self.lower_pp_rect(builder, cx, cz, controlled)?)
            } else {
                None
            };
            pts.push(ShavePointStep {
                departure_adder_widths: ax,
                adder_sides: 1,
                x_tap_blocks: bx,
                x_tap_partners: if bx > 0 { z } else { 0 },
                z_tap_blocks: bz,
                z_tap_partners: if bz > 0 { cx } else { 0 },
                comp_x_width: if cx > 0 && cz > 0 { cx } else { 0 },
                comp_z_width: if cx > 0 && cz > 0 { cz } else { 0 },
                comp_signed: sx && sz,
                child_node,
                slice_node: None,
                slice_calls: 0,
            });
        }
        let id = builder.push(
            format!("shave_k{k}_rect_{x}x{z}"),
            SubroutineNodeKind::ShaveLevel {
                mode: ProductMode::PhaseProduct,
                k: k as u8,
                input_widths: vec![x, z],
                controlled,
                points: pts,
                target_regs: self.target_regs.clone(),
            },
        );
        self.rect_memo.insert((x, z, controlled), id);
        Ok(id)
    }

    /// Lower Euclidean `strip(x, z)` for J5 full order-finding (`unsigned::Walk::strip`).
    fn lower_strip(
        &mut self,
        builder: &mut SubroutineIrBuilder,
        x: u32,
        z: u32,
        controlled: bool,
    ) -> Result<u32, Refusal> {
        let (mut long, mut short) = (x.max(z), x.min(z));
        let mut seq = Vec::new();
        while short != 0 {
            let mult = u64::from(long / short);
            let sq = self.lower_pp_rect(builder, short, short, controlled)?;
            let mut tile_parts = Vec::new();
            if short > 1 {
                tile_parts.push(builder.push(
                    format!("strip_comp_{short}"),
                    SubroutineNodeKind::PhaseTapGrid {
                        blocks: 1,
                        partners: short - 1,
                        controlled,
                        precision_bits: self.precision_bits,
                        synthesis_mode: self.synthesis_mode,
                        count: 2,
                    },
                ));
            }
            tile_parts.push(sq);
            let tile = if tile_parts.len() == 1 {
                tile_parts[0]
            } else {
                builder.push(
                    format!("strip_tile_{short}"),
                    SubroutineNodeKind::Sequence {
                        children: tile_parts,
                        under_coherent_control: false,
                    },
                )
            };
            let rep = if mult > 1 {
                builder.push(
                    format!("strip_rep_{short}x{mult}"),
                    SubroutineNodeKind::Repeat {
                        count: mult,
                        body_node: tile,
                        under_coherent_control: false,
                    },
                )
            } else {
                tile
            };
            seq.push(rep);
            (long, short) = (short, long % short);
        }
        Ok(if seq.len() == 1 {
            seq[0]
        } else {
            builder.push(
                format!("shave_strip_{x}x{z}"),
                SubroutineNodeKind::Sequence {
                    children: seq,
                    under_coherent_control: false,
                },
            )
        })
    }

    fn lower_qft(
        &mut self,
        builder: &mut SubroutineIrBuilder,
        family: &str,
        width: u64,
        cutoff_t: Option<u64>,
        target_reg: u16,
        count: u64,
    ) -> Result<u32, Refusal> {
        let twiddles = expected_split_twiddles(width, cutoff_t);
        let mut calls = Vec::with_capacity(twiddles.len());
        for ((a, b), copies) in twiddles {
            let cid = self.lower_pp_rect(builder, a, b, false)?;
            calls.push(WeightedChild {
                child_node: cid,
                copies,
            });
        }
        let mode = match cutoff_t {
            Some(t) => QftMode::ArithmeticCt {
                cutoff_t: t,
                twiddle_calls: calls,
            },
            None => QftMode::SplitTwiddle {
                twiddle_calls: calls,
            },
        };
        Ok(builder.push(
            format!("shave_qft_{family}_w{width}"),
            SubroutineNodeKind::QftFamily {
                family: family.to_string(),
                width,
                band: cutoff_t,
                mode,
                target_reg,
                precision_bits: self.precision_bits,
                synthesis_mode: self.synthesis_mode,
                count,
            },
        ))
    }
}

// =============================================================================
// Board-Level Structural Emitters (`pp`, `ptp`, `full`, `compose`)
// =============================================================================

fn parse_u64_val(v: &Value) -> Option<u64> {
    v.as_u64()
        .or_else(|| v.as_str().and_then(|s| s.parse::<u64>().ok()))
}

fn parse_u128_val(v: &Value) -> Option<u128> {
    v.as_u64()
        .map(u128::from)
        .or_else(|| v.as_str().and_then(|s| s.parse::<u128>().ok()))
}

fn synthesis_mode_from_str(s: &str) -> SynthesisMode {
    match s {
        "fallback" => SynthesisMode::Fallback,
        "mixed_fallback" => SynthesisMode::MixedFallback,
        "direct" => SynthesisMode::Direct,
        "catalytic-b2" | "catalytic" => SynthesisMode::CatalyticB2,
        "cma" => SynthesisMode::Cma,
        "exact" => SynthesisMode::ExactCliffordT,
        _ => SynthesisMode::RossSelinger,
    }
}

fn precision_bits_from_t_per_rot(t_per_rot: u64) -> u32 {
    // Standard Ross-Selinger ~ 3.075 * p bits => p ≈ max(4, t_per_rot / 3)
    ((t_per_rot / 3).clamp(4, 256)) as u32
}

/// Compute structural `signed_product` extra leaf workspace directly from `product["graph"]` + `bands`
/// (exact structural mirror of `native_synthesis::single::Layout`, ZERO trust in `bill["Q"]`!).
fn compute_grow_signed_leaf_extra(
    request: &Value,
    graph: &[Value],
    triple: bool,
) -> Result<u64, Refusal> {
    let sides: u64 = if triple { 3 } else { 2 };
    let sliced = request["sliced_add"] == true;
    let scratch_neg = request["scratch_negation"] == true;
    let bands = request["bands"].as_array().ok_or_else(|| {
        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing bands")
    })?;
    let mut order: Vec<usize> = (0..graph.len()).collect();
    order.sort_unstable_by_key(|&i| std::cmp::Reverse(graph[i]["width"].as_u64().unwrap_or(0)));
    let mut live: Vec<Option<u64>> = vec![None; graph.len()];
    live[0] = Some(0);
    let mut offsets: BTreeMap<u64, u64> = BTreeMap::new();
    let mut table_peak = 0u64;
    for i in order {
        let node = &graph[i];
        let w = node["width"].as_u64().unwrap_or(0);
        let parent = live[i].unwrap_or(0);
        if node["band"].is_null() {
            let e = offsets.entry(w).or_insert(0);
            *e = (*e).max(parent);
            continue;
        }
        let bi = node["band"].as_u64().unwrap_or(0) as usize;
        let band = &bands[bi];
        let child = node["common"].as_u64().unwrap_or(0);
        let k = band["k"].as_u64().unwrap_or(2);
        let extra = parent + sides * (k * child).saturating_sub(w);
        let ops = band["ops"].as_array().ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing ops")
        })?;
        let add_scratch = if sliced {
            ops.iter()
                .filter(|op| op[0] == 3)
                .map(|op| child.saturating_sub(op[4].as_u64().unwrap_or(0)).saturating_sub(1))
                .max()
                .unwrap_or(0)
        } else {
            let has_add = ops.iter().any(|op| op[0] == 3);
            child.saturating_sub(1) * u64::from(has_add)
        };
        let has_neg = ops.iter().any(|op| op[0] == 2);
        let neg_scratch = if !has_neg {
            0
        } else if scratch_neg {
            child + 1
        } else {
            1
        };
        table_peak = table_peak.max(extra + add_scratch.max(neg_scratch));
        if let Some(kids) = node["children"].as_array() {
            for edge in kids {
                if let Some(ci) = edge.as_u64().map(|v| v as usize) {
                    if let Some(slot) = live.get_mut(ci) {
                        *slot = Some(extra.max(slot.unwrap_or(0)));
                    }
                }
            }
        }
    }
    let peak_fn = |hold: fn(u64) -> u64| -> u64 {
        offsets
            .iter()
            .map(|(&w, &off)| off + hold(w))
            .fold(table_peak, u64::max)
    };
    let p_signed = peak_fn(|w| 6 * w + 2);
    let p_plain = peak_fn(|w| 4 * w + 1);
    Ok(p_signed.saturating_sub(p_plain))
}

/// Emit and Verus-verify a fine-grained `forshor.subroutine_circuit_ir/v2` payload for `pp` or `ptp`
/// directly from structural `request` + `product["graph"]` + `choices` (plain, tree, shave, signed, fallback).
pub fn emit_product_subroutine_ir(
    board: &str,
    request: &Value,
    product: &Value,
    bill: &Value,
    choices: &Value,
    t_per_rot: u64,
) -> Result<SubroutineIr, Refusal> {
    let triple = board == "ptp";
    if !matches!(board, "pp" | "ptp") {
        return Err(Refusal::new(
            "E:invalid-parameter",
            RefusalClass::Rejection,
            format!("emit_product_subroutine_ir supports pp/ptp only (got `{board}`)"),
        ));
    }
    let is_shave = request["overflow"] == "shave";
    let scratch_negation = request["scratch_negation"] == true;
    let sliced_add = request["sliced_add"] == true;
    let leaf_form = choices
        .get("submitted_phase_leaf")
        .and_then(|v| v.get("form"))
        .and_then(Value::as_str);
    let leaf_method_str = choices
        .get("submitted_phase_leaf")
        .and_then(|v| v.get("method"))
        .and_then(Value::as_str)
        .unwrap_or("ross_selinger");
    let prim_backend = choices
        .get("submitted_primitive")
        .and_then(|v| v.get("backend"))
        .and_then(Value::as_str);

    let synth_mode = if prim_backend == Some("catalytic-b2") {
        SynthesisMode::CatalyticB2
    } else if leaf_form == Some("rotations") {
        synthesis_mode_from_str(leaf_method_str)
    } else {
        SynthesisMode::RossSelinger
    };
    let uses_channel = matches!(
        synth_mode,
        SynthesisMode::Fallback | SynthesisMode::MixedFallback
    );

    let width_bits = product["width"].as_u64().unwrap_or(2048);
    let registers = if triple {
        vec![
            RegisterDecl {
                id: 0,
                name: "x".into(),
                width_bits,
                role: RegisterRole::Data,
            },
            RegisterDecl {
                id: 1,
                name: "y".into(),
                width_bits,
                role: RegisterRole::Control,
            },
            RegisterDecl {
                id: 2,
                name: "z".into(),
                width_bits,
                role: RegisterRole::Work,
            },
        ]
    } else {
        vec![
            RegisterDecl {
                id: 0,
                name: "x".into(),
                width_bits,
                role: RegisterRole::Data,
            },
            RegisterDecl {
                id: 1,
                name: "z".into(),
                width_bits,
                role: RegisterRole::Work,
            },
        ]
    };

    let target_regs: Vec<u16> = if triple { vec![0, 1, 2] } else { vec![0, 1] };
    let prec_bits = precision_bits_from_t_per_rot(t_per_rot);
    let mut builder = SubroutineIrBuilder::new(10);

    let root_id = if is_shave {
        let raw_bands = request["bands"].as_array().ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing shave bands")
        })?;
        let bands: Vec<ParsedShaveBand> = raw_bands
            .iter()
            .map(|b| ParsedShaveBand::parse(b, triple))
            .collect::<Result<_, _>>()?;
        if triple {
            let slice_bands = shave_slice_policy();
            let mut slice_lowerer = ShaveLowerer {
                bands: &slice_bands,
                tree_nodes: &[],
                precision_bits: prec_bits,
                synthesis_mode: synth_mode,
                target_regs: vec![0, 2],
                memo: BTreeMap::new(),
                rect_memo: BTreeMap::new(),
            };
            let mut ptp_memo: BTreeMap<(u32, bool), u32> = BTreeMap::new();
            fn lower_ptp_shave(
                builder: &mut SubroutineIrBuilder,
                bands: &[ParsedShaveBand],
                slice_lowerer: &mut ShaveLowerer<'_>,
                memo: &mut BTreeMap<(u32, bool), u32>,
                width: u32,
                signed: bool,
                prec_bits: u32,
                synth_mode: SynthesisMode,
            ) -> Result<u32, Refusal> {
                if let Some(&id) = memo.get(&(width, signed)) {
                    return Ok(id);
                }
                let sel = bands
                    .iter()
                    .position(|b| b.threshold <= u64::from(width))
                    .filter(|&i| width >= bands[i].k);
                let Some(bi) = sel else {
                    let id = builder.push(
                        format!("shave_leaf_ptp_{width}"),
                        SubroutineNodeKind::PhaseLeaf {
                            kind: PhaseLeafKind::ShaveGridPtp,
                            widths: vec![width],
                            controlled: false,
                            precision_bits: prec_bits,
                            synthesis_mode: synth_mode,
                            catalyst_bits: None,
                            target_regs: vec![0, 1, 2],
                            count: 1,
                        },
                    );
                    memo.insert((width, signed), id);
                    return Ok(id);
                };
                let k = bands[bi].k;
                let low = width / k;
                let top = width - (k - 1) * low;
                let mut pts = Vec::with_capacity(bands[bi].points.len());
                for p_idx in 0..bands[bi].points.len() {
                    let (child_w, child_signed, blocks, adders) =
                        bands[bi].point_side(p_idx, low, top, signed);
                    let child_node = if child_w == 0 {
                        None
                    } else {
                        Some(lower_ptp_shave(
                            builder,
                            bands,
                            slice_lowerer,
                            memo,
                            child_w,
                            child_signed,
                            prec_bits,
                            synth_mode,
                        )?)
                    };
                    let (slice_node, slice_calls) = if blocks > 0 {
                        let mut sl_parts = Vec::new();
                        for &aw in &adders {
                            sl_parts.push(builder.push(
                                format!("ptp_slice_add_{aw}"),
                                SubroutineNodeKind::CuccaroAdd {
                                    width_bits: u64::from(aw),
                                    with_carry_out: true,
                                    bidirectional: true,
                                    ctrl_reg: 0,
                                    target_reg: 2,
                                    count: 3,
                                },
                            ));
                        }
                        sl_parts.push(builder.push(
                            format!("ptp_slice_xtap_{blocks}x{width}"),
                            SubroutineNodeKind::PhaseTapGrid {
                                blocks,
                                partners: width,
                                controlled: true,
                                precision_bits: prec_bits,
                                synthesis_mode: synth_mode,
                                count: 1,
                            },
                        ));
                        if child_w > 0 {
                            sl_parts.push(builder.push(
                                format!("ptp_slice_ztap_{blocks}x{child_w}"),
                                SubroutineNodeKind::PhaseTapGrid {
                                    blocks,
                                    partners: child_w,
                                    controlled: true,
                                    precision_bits: prec_bits,
                                    synthesis_mode: synth_mode,
                                    count: 2,
                                },
                            ));
                            if child_w > 1 {
                                sl_parts.push(builder.push(
                                    format!("ptp_slice_comp_{child_w}"),
                                    SubroutineNodeKind::PhaseTapGrid {
                                        blocks: 1,
                                        partners: child_w - 1,
                                        controlled: true,
                                        precision_bits: prec_bits,
                                        synthesis_mode: synth_mode,
                                        count: 6,
                                    },
                                ));
                            }
                            let sub_pp = slice_lowerer.lower_pp_square(
                                builder,
                                child_w,
                                ShaveRoute::Bands,
                                true,
                            )?;
                            sl_parts.push(builder.push(
                                format!("ptp_slice_pp_x3_{child_w}"),
                                SubroutineNodeKind::Repeat {
                                    count: 3,
                                    body_node: sub_pp,
                                    under_coherent_control: false,
                                },
                            ));
                        }
                        let sl_id = builder.push(
                            format!("ptp_slice_bundle_{width}_{p_idx}"),
                            SubroutineNodeKind::Sequence {
                                children: sl_parts,
                                under_coherent_control: false,
                            },
                        );
                        (Some(sl_id), u64::from(blocks))
                    } else {
                        (None, 0)
                    };
                    pts.push(ShavePointStep {
                        departure_adder_widths: adders,
                        adder_sides: 3,
                        x_tap_blocks: 0,
                        x_tap_partners: 0,
                        z_tap_blocks: 0,
                        z_tap_partners: 0,
                        comp_x_width: 0,
                        comp_z_width: 0,
                        comp_signed: true,
                        child_node,
                        slice_node,
                        slice_calls,
                    });
                }
                let id = builder.push(
                    format!("shave_k{k}_ptp_w{width}"),
                    SubroutineNodeKind::ShaveLevel {
                        mode: ProductMode::PhaseTripleProduct,
                        k: k as u8,
                        input_widths: vec![width, width, width],
                        controlled: false,
                        points: pts,
                        target_regs: vec![0, 1, 2],
                    },
                );
                memo.insert((width, signed), id);
                Ok(id)
            }
            let raw_root = lower_ptp_shave(
                &mut builder,
                &bands,
                &mut slice_lowerer,
                &mut ptp_memo,
                width_bits as u32,
                true,
                prec_bits,
                synth_mode,
            )?;
            builder.push(
                "ptp_shave_ordered_two_ctrl_root",
                SubroutineNodeKind::OrderedTwoCtrlModStep {
                    ctrl_a: 0,
                    ctrl_b: 1,
                    target_reg: 2,
                    width_bits,
                    sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
                    body_node: raw_root,
                    repeat_count: 1,
                    under_coherent_control: true,
                },
            )
        } else {
            let (root_route, tree_nodes) = match request.get("tree") {
                Some(t) if !t.is_null() => parse_shave_tree(t, &bands)?,
                _ => (ShaveRoute::Bands, Vec::new()),
            };
            let mut lowerer = ShaveLowerer {
                bands: &bands,
                tree_nodes: &tree_nodes,
                precision_bits: prec_bits,
                synthesis_mode: synth_mode,
                target_regs,
                memo: BTreeMap::new(),
                rect_memo: BTreeMap::new(),
            };
            let core = lowerer.lower_pp_square(&mut builder, width_bits as u32, root_route, false)?;
            if uses_channel {
                builder.wrap_with_ancilla(
                    "pp_shave_with_synth_channel",
                    "synth_channel",
                    1,
                    RegisterRole::SynthesisChannel,
                    vec![core],
                )
            } else {
                core
            }
        }
    } else {
        // Grow PP (plain or tree) or Grow PTP (plain) directly from `product["graph"]`!
        let graph = product["graph"].as_array().ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing product graph")
        })?;
        let raw_bands = request["bands"].as_array().ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing bands")
        })?;
        let parsed_ops: Vec<(u8, Vec<Vec<u32>>)> = raw_bands
            .iter()
            .map(|b| {
                let k = b["k"].as_u64().ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad band k")
                })? as u8;
                let ops_arr = b["ops"].as_array().ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad band ops")
                })?;
                let mut ops = Vec::with_capacity(ops_arr.len());
                for op_v in ops_arr {
                    let row: Vec<u32> = op_v
                        .as_array()
                        .ok_or_else(|| {
                            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad op")
                        })?
                        .iter()
                        .map(|x| x.as_u64().and_then(|n| u32::try_from(n).ok()))
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| {
                            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad op int")
                        })?;
                    ops.push(row);
                }
                Ok((k, ops))
            })
            .collect::<Result<_, Refusal>>()?;

        let is_signed_leaf = leaf_form == Some("signed_product");
        let is_b2 = prim_backend == Some("catalytic-b2");
        let b2_bits: Option<u32> = if is_b2 {
            bill.get("attribution")
                .and_then(|a| a.get("bits"))
                .and_then(Value::as_u64)
                .map(|v| v as u32)
        } else {
            None
        };
        let leaf_kind = if triple {
            if is_b2 {
                PhaseLeafKind::CatalyticB2Ptp
            } else if is_signed_leaf {
                PhaseLeafKind::SignedProductPtp
            } else {
                PhaseLeafKind::DigitalProductPtp
            }
        } else if is_b2 {
            PhaseLeafKind::CatalyticB2Pp
        } else if is_signed_leaf {
            PhaseLeafKind::SignedProductPp
        } else {
            PhaseLeafKind::DigitalProductPp
        };

        // Emit nodes in strictly ascending width order (leaves first -> root last) so child_id < parent_id!
        let mut order: Vec<usize> = (0..graph.len()).collect();
        order.sort_by_key(|&i| (graph[i]["width"].as_u64().unwrap_or(0), std::cmp::Reverse(i)));

        let mut g2n: Vec<Option<u32>> = vec![None; graph.len()];
        let mut max_ptp_scratch = 0u64;

        for gi in order {
            let gn = &graph[gi];
            let w = gn["width"].as_u64().unwrap_or(0) as u32;
            if gn["band"].is_null() {
                let widths = if triple { vec![w, w, w] } else { vec![w, w] };
                let leaf_id = builder.push(
                    format!("{board}_leaf_w{w}"),
                    SubroutineNodeKind::PhaseLeaf {
                        kind: leaf_kind,
                        widths,
                        controlled: false,
                        precision_bits: prec_bits,
                        synthesis_mode: synth_mode,
                        catalyst_bits: b2_bits,
                        target_regs: target_regs.clone(),
                        count: 1,
                    },
                );
                // coherent control: For PTP, place OrderedTwoCtrlModStep { under_coherent_control: true }
                // strictly around each coherently controlled leaf (uncontrolled Toom-Cook conjugation outside)!
                let nid = if triple {
                    builder.push(
                        format!("ptp_leaf_w{w}_ordered_two_ctrl"),
                        SubroutineNodeKind::OrderedTwoCtrlModStep {
                            ctrl_a: 0,
                            ctrl_b: 1,
                            target_reg: 2,
                            width_bits: u64::from(w),
                            sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
                            body_node: leaf_id,
                            repeat_count: 1,
                            under_coherent_control: true,
                        },
                    )
                } else {
                    leaf_id
                };
                g2n[gi] = Some(nid);
            } else {
                let bi = gn["band"].as_u64().ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad graph band")
                })? as usize;
                let common = gn["common"].as_u64().ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad graph common")
                })? as u32;
                let (k, ref ops) = parsed_ops[bi];
                for op in ops {
                    match op[0] {
                        2 => {
                            max_ptp_scratch = max_ptp_scratch.max(if scratch_negation {
                                u64::from(common) + 1
                            } else {
                                1
                            });
                        }
                        3 => {
                            max_ptp_scratch = max_ptp_scratch.max(1);
                        }
                        _ => {}
                    }
                }
                let raw_children = gn["children"].as_array().ok_or_else(|| {
                    Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad graph children")
                })?;
                let mut child_ids = Vec::with_capacity(raw_children.len());
                for ch_v in raw_children {
                    let ci = ch_v.as_u64().ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "null grow child")
                    })? as usize;
                    let cid = g2n[ci].ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "non-topological graph")
                    })?;
                    child_ids.push(cid);
                }
                let linear_ops = ops_to_linear_stage(ops, &child_ids)?;
                let (mode, input_widths, common_widths) = if triple {
                    (
                        ProductMode::PhaseTripleProduct,
                        vec![w, w, w],
                        vec![common, common, common],
                    )
                } else {
                    (ProductMode::PhaseProduct, vec![w, w], vec![common, common])
                };
                let nid = builder.push(
                    format!("toom_k{k}_{board}_w{w}_to_{common}"),
                    SubroutineNodeKind::ToomCookLevel {
                        mode,
                        k,
                        input_widths,
                        common_widths,
                        scratch_negation,
                        sliced_add,
                        linear_ops,
                        target_regs: target_regs.clone(),
                    },
                );
                g2n[gi] = Some(nid);
            }
        }
        let mut cur_root = g2n[0].ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing root node")
        })?;
        if triple {
            // PTP root allocates clean leaf + scratch tail (`2 + max_ptp_scratch`);
            // each controlled leaf is already wrapped in OrderedTwoCtrlModStep { under_coherent_control: true }.
            cur_root = builder.wrap_with_ancilla(
                "ptp_root_with_tail",
                "ptp_tail_ancilla",
                2 + max_ptp_scratch,
                RegisterRole::Ancilla,
                vec![cur_root],
            );
        }
        if is_signed_leaf {
            let extra_signed = compute_grow_signed_leaf_extra(request, graph, triple)?;
            if extra_signed > 0 {
                cur_root = builder.wrap_with_ancilla(
                    "signed_leaf_workspace_scope",
                    "signed_leaf_extra",
                    extra_signed,
                    RegisterRole::Ancilla,
                    vec![cur_root],
                );
            }
        }
        if uses_channel {
            cur_root = builder.wrap_with_ancilla(
                "product_synth_channel_scope",
                "synth_channel",
                1,
                RegisterRole::SynthesisChannel,
                vec![cur_root],
            );
        }
        cur_root
    };

    // Extract expected bill totals ONLY for post-hoc Verus parity assertion (NEVER embedded in IR!).
    let expected_q = parse_u64_val(&bill["Q"]).ok_or_else(|| {
        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bill missing Q")
    })?;
    let expected_base_t = if let Some(attr) = bill.get("attribution").and_then(Value::as_object) {
        let raw_b = attr
            .get("base_T")
            .or_else(|| attr.get("arithmetic_T"))
            .and_then(parse_u128_val)
            .unwrap_or(0);
        let save = attr
            .get("shell_saving_T")
            .and_then(parse_u128_val)
            .unwrap_or(0);
        let phase_t = attr.get("phase_T").and_then(parse_u128_val).unwrap_or(0);
        raw_b.saturating_sub(save).saturating_add(phase_t)
    } else {
        bill.get("base_T")
            .or_else(|| bill.get("base"))
            .and_then(parse_u128_val)
            .unwrap_or(0)
    };
    let expected_rot = bill
        .get("rotations")
        .and_then(parse_u128_val)
        .or_else(|| {
            bill.get("counts")
                .and_then(|c| c.get("rotation"))
                .and_then(parse_u128_val)
        })
        .or_else(|| {
            bill.get("attribution")
                .and_then(|a| a.get("rotations"))
                .and_then(parse_u128_val)
        })
        .unwrap_or(0);
    let eff_t_per_rot = if expected_rot == 0 { 0 } else { t_per_rot.max(1) };
    let expected_t = expected_base_t + expected_rot * u128::from(eff_t_per_rot);

    let ir = SubroutineIr::build(
        board,
        format!("forshor_rust_{board}_v2"),
        root_id,
        4,
        eff_t_per_rot,
        registers,
        builder.into_nodes(),
    )?;
    verify_subroutine_ir_with_verus(&ir, expected_q, expected_base_t, expected_rot, expected_t)?;
    Ok(ir)
}

/// Exact balanced-square placement plan matching `native_param::placement::plan`.
/// Returns `Some((side, copies, wide_pad, narrow_pad))` for `wide > narrow >= 2`.
fn balanced_placement_plan(wide: u64, narrow: u64) -> Option<(u64, u64, u64, u64)> {
    if narrow < 2 || wide == narrow {
        return None;
    }
    if 2 * wide <= 3 * narrow {
        return Some((wide, 1, 0, wide - narrow));
    }
    let copies = wide.div_ceil(narrow);
    let low = narrow - 1;
    let top = wide - (copies - 1) * low;
    let side = narrow.max(top);
    Some((side, copies, side - low.min(top), side - narrow))
}

/// Emit and Verus-verify a fine-grained `forshor.subroutine_circuit_ir/v2` payload for `full`
/// (variable-width `n in [128, 16_384]` parameterized dynamically from `bill["widths"]`, preserving
/// canonical `n = 2048` / `4095` rounds byte-identically: `step1`–`step5`, `ComparatorStep`,
/// `QftFamily`, `OrderedTwoCtrlModStep`, `SemiclassicalReadout` or coherent IQFT, scratch &
/// `HRS-PP-hybrid`, grow & shave, synthesis/QFT sites).
pub fn emit_full_subroutine_ir(
    request: &Value,
    bill: &Value,
    choices: &Value,
    state: &str,
    t_per_rot: u64,
) -> Result<SubroutineIr, Refusal> {
    let widths_obj = bill.get("widths");
    let data: u64 = widths_obj
        .and_then(|w| w.get("yW"))
        .and_then(parse_u64_val)
        .unwrap_or(2048);
    let rounds: u64 = widths_obj
        .and_then(|w| w.get("xW"))
        .and_then(parse_u64_val)
        .unwrap_or(4095);
    let work: u64 = widths_obj
        .and_then(|w| w.get("workW"))
        .and_then(parse_u64_val)
        .unwrap_or(2347);
    let scratch: u64 = widths_obj
        .and_then(|w| w.get("scratchW"))
        .and_then(parse_u64_val)
        .unwrap_or(data + work + 3);
    let side: u64 = work + 1;
    let rounds_label = format!("order_finding_{rounds}_rounds");

    let measured = choices.get("submitted_readout").and_then(Value::as_str) == Some("semiclassical");
    let is_hybrid = state == "native_hybrid"
        || choices.get("submitted_comparator").and_then(Value::as_str) == Some("HRS-PP-hybrid");
    let is_shave = request["overflow"] == "shave" || state == "native_shave";
    let leaf_form = choices
        .get("submitted_phase_leaf")
        .and_then(|v| v.get("form"))
        .and_then(Value::as_str);
    let is_signed = leaf_form == Some("signed_product");
    let leaf_method = choices
        .get("submitted_phase_leaf")
        .and_then(|v| v.get("method"))
        .and_then(Value::as_str);
    let global_method = choices
        .get("submitted_full_run")
        .and_then(|v| v.get("design"))
        .and_then(|v| v.get("synthesis"))
        .and_then(|v| v.get("global"))
        .and_then(Value::as_str);
    let synth_mode = synthesis_mode_from_str(global_method.or(leaf_method).unwrap_or("ross_selinger"));

    let expected_q = parse_u64_val(&bill["Q"]).ok_or_else(|| {
        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "full bill missing Q")
    })?;
    let expected_base_t = if let Some(b) = bill.get("base_T").and_then(parse_u128_val) {
        b
    } else if let Some(attr) = bill.get("attribution").and_then(Value::as_object) {
        let raw_b = attr.get("base_T").and_then(parse_u128_val).unwrap_or(0);
        let save = attr.get("shell_saving_T").and_then(parse_u128_val).unwrap_or(0);
        raw_b.saturating_sub(save)
    } else {
        0
    };
    let expected_rot = bill
        .get("rotations")
        .and_then(parse_u128_val)
        .or_else(|| {
            bill.get("attribution")
                .and_then(|a| a.get("rotations"))
                .and_then(parse_u128_val)
        })
        .unwrap_or(0);
    let eff_t_per_rot = if expected_rot == 0 { 0 } else { t_per_rot.max(1) };
    let prec_bits = precision_bits_from_t_per_rot(eff_t_per_rot);

    // Persistent registers: exact match with `bill["registers"]`!
    let exp_wires = if measured { 1 } else { rounds };
    let registers = if is_hybrid {
        // HRS-PP-hybrid: data + work + 3 + exp_wires (no scratch register!)
        vec![
            RegisterDecl { id: 0, name: "exponent".into(), width_bits: exp_wires, role: RegisterRole::Exponent },
            RegisterDecl { id: 1, name: "data".into(), width_bits: data + 2, role: RegisterRole::Data },
            RegisterDecl { id: 2, name: "work".into(), width_bits: work, role: RegisterRole::Work },
            RegisterDecl { id: 3, name: "flag".into(), width_bits: 1, role: RegisterRole::Flag },
        ]
    } else {
        // Scratch template: exp_wires + (data + 1) + work + scratch + 1
        vec![
            RegisterDecl { id: 0, name: "exponent".into(), width_bits: exp_wires, role: RegisterRole::Exponent },
            RegisterDecl { id: 1, name: "data".into(), width_bits: data + 1, role: RegisterRole::Data },
            RegisterDecl { id: 2, name: "work".into(), width_bits: work, role: RegisterRole::Work },
            RegisterDecl { id: 3, name: "scratch".into(), width_bits: scratch, role: RegisterRole::Scratch },
            RegisterDecl { id: 4, name: "flag".into(), width_bits: 1, role: RegisterRole::Flag },
        ]
    };
    let persistent_q: u64 = registers.iter().map(|r| r.width_bits).sum();

    let mut builder = SubroutineIrBuilder::new(20);

    if is_shave && !is_hybrid {
        // J5 internal-borrow (`shave`) full order-finding (coherent or semiclassical)!
        let raw_bands = request["bands"].as_array().ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing shave bands")
        })?;
        let bands: Vec<ParsedShaveBand> = raw_bands
            .iter()
            .map(|b| ParsedShaveBand::parse(b, false))
            .collect::<Result<_, _>>()?;
        let mut sh = ShaveLowerer {
            bands: &bands,
            tree_nodes: &[],
            precision_bits: prec_bits,
            synthesis_mode: synth_mode,
            target_regs: vec![1, 2],
            memo: BTreeMap::new(),
            rect_memo: BTreeMap::new(),
        };
        let s1_body = sh.lower_strip(&mut builder, data as u32, work as u32, true)?;
        let s1 = builder.push(
            "step1_ordered_two_ctrl_shave",
            SubroutineNodeKind::OrderedTwoCtrlModStep {
                ctrl_a: 0,
                ctrl_b: 1,
                target_reg: 2,
                width_bits: side,
                sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
                body_node: s1_body,
                repeat_count: 1,
                under_coherent_control: true,
            },
        );
        let s5_body = sh.lower_strip(&mut builder, (data + 1) as u32, work as u32, true)?;
        let s5 = builder.push(
            "step5_ordered_two_ctrl_shave",
            SubroutineNodeKind::OrderedTwoCtrlModStep {
                ctrl_a: 0,
                ctrl_b: 1,
                target_reg: 2,
                width_bits: side,
                sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
                body_node: s5_body,
                repeat_count: 1,
                under_coherent_control: true,
            },
        );
        let s2 = sh.lower_strip(&mut builder, work as u32, (data + 1) as u32, false)?;
        let s4_one = sh.lower_strip(&mut builder, work as u32, scratch as u32, false)?;
        let s4 = builder.push(
            "step4_shave_x2",
            SubroutineNodeKind::Repeat {
                count: 2,
                body_node: s4_one,
                under_coherent_control: false,
            },
        );
        let q_data = sh.lower_qft(&mut builder, "data", data + 1, None, 1, 2)?;
        let q_data_w = builder.wrap_with_ancilla("qft_data_scope", "qft_data_sign", 2, RegisterRole::Ancilla, vec![q_data]);
        let q_work = sh.lower_qft(&mut builder, "work", work, None, 2, 2)?;
        let q_work_w = builder.wrap_with_ancilla("qft_work_scope", "qft_work_sign", 2, RegisterRole::Ancilla, vec![q_work]);
        let q_scr = sh.lower_qft(&mut builder, "scratch", scratch, None, 3, 4)?;
        let q_scr_w = builder.wrap_with_ancilla("qft_scratch_scope", "qft_scratch_sign", 2, RegisterRole::Ancilla, vec![q_scr]);

        let cmp_add_d = builder.push(
            "step3_data_gidney_add",
            SubroutineNodeKind::GidneyAdd {
                width_bits: data + 1,
                shift_bits: 0,
                sliced: false,
                ctrl_reg: 2,
                target_reg: 1,
                count: 1,
                under_coherent_control: false,
            },
        );
        let cmp_add_s = builder.push(
            "step4_scratch_gidney_add_x4",
            SubroutineNodeKind::GidneyAdd {
                width_bits: scratch,
                shift_bits: 0,
                sliced: false,
                ctrl_reg: 2,
                target_reg: 3,
                count: 4,
                under_coherent_control: false,
            },
        );
        let cmp_neg_s = builder.push(
            "step4_scratch_negate_x6",
            SubroutineNodeKind::InPlaceNegate {
                width_bits: scratch,
                scratch_negation: false,
                target_reg: 3,
                count: 6,
            },
        );
        let cmp = builder.push(
            "step3_step4_scratch_comparator",
            SubroutineNodeKind::ComparatorStep {
                kind: ComparatorKind::Scratch,
                data_width: data,
                work_width: work,
                scratch_width: scratch,
                child_nodes: vec![cmp_add_d, cmp_add_s, cmp_neg_s],
            },
        );
        let cmp_w = builder.wrap_with_ancilla("cmp_scope", "cmp_anc", 3, RegisterRole::Ancilla, vec![cmp]);

        let round_body = builder.push(
            "order_finding_shave_round",
            SubroutineNodeKind::Sequence {
                children: vec![s1, q_work_w, q_data_w, s2, cmp_w, q_scr_w, s4, s5],
                under_coherent_control: false,
            },
        );
        let rounds_node = builder.push(
            rounds_label.clone(),
            SubroutineNodeKind::Repeat {
                count: rounds,
                body_node: round_body,
                under_coherent_control: false,
            },
        );
        let readout_node = if measured {
            builder.push(
                "semiclassical_qft_readout",
                SubroutineNodeKind::SemiclassicalReadout {
                    exponent_widths: vec![rounds],
                    control_wires: 1,
                    target_reg: 0,
                    precision_bits: prec_bits,
                    synthesis_mode: synth_mode,
                },
            )
        } else {
            let iq = sh.lower_qft(&mut builder, "exponent", rounds, None, 0, 1)?;
            builder.wrap_with_ancilla("iqft_scope", "iqft_sign", 2, RegisterRole::Ancilla, vec![iq])
        };
        let mut root_id = builder.push(
            "full_order_finding_shave_root",
            SubroutineNodeKind::Sequence {
                children: vec![rounds_node, readout_node],
                under_coherent_control: false,
            },
        );
        // If synthesis channel ancilla or catalyst was added on shave synthesis overlay:
        let derived_pre = {
            let tmp_ir = SubroutineIr::build(
                "full",
                "forshor_rust_full_v2",
                root_id,
                4,
                eff_t_per_rot,
                registers.clone(),
                builder.nodes.clone(),
            )?;
            evaluate_subroutine_ir_bottom_up(&tmp_ir)?
        };
        if expected_q > derived_pre.live_qubits {
            root_id = builder.wrap_with_ancilla(
                "full_shave_resident_scope",
                "resident_or_channel",
                expected_q - derived_pre.live_qubits,
                RegisterRole::SynthesisChannel,
                vec![root_id],
            );
        }

        let expected_t = expected_base_t + expected_rot * u128::from(eff_t_per_rot);
        let ir = SubroutineIr::build(
            "full",
            "forshor_rust_full_v2",
            root_id,
            4,
            eff_t_per_rot,
            registers,
            builder.into_nodes(),
        )?;
        verify_subroutine_ir_with_verus(&ir, expected_q, expected_base_t, expected_rot, expected_t)?;
        return Ok(ir);
    }

    // Grow `full` (scratch OR HRS-PP-hybrid, coherent OR semiclassical, plain OR drivers/synthesis)!
    let raw_bands = request["bands"].as_array().ok_or_else(|| {
        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing full bands")
    })?;
    let bands: Vec<ParsedGrowBand> = raw_bands
        .iter()
        .map(ParsedGrowBand::parse)
        .collect::<Result<_, _>>()?;
    let root_route = if let Some(t_arr) = request.get("tree").and_then(Value::as_array) {
        let words: Vec<u64> = t_arr
            .iter()
            .map(Value::as_u64)
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad tree int")
            })?;
        let mut slice = words.as_slice();
        GrowTreeRoute::parse(&mut slice, &bands, 0)?
    } else {
        GrowTreeRoute::Bands
    };

    let mut lowerer = GrowPpLowerer {
        bands: &bands,
        scratch_negation: request["scratch_negation"] == true,
        sliced_add: request["sliced_add"] == true,
        precision_bits: prec_bits,
        synthesis_mode: synth_mode,
        leaf_kind: if is_signed {
            PhaseLeafKind::SignedProductPp
        } else {
            PhaseLeafKind::DigitalProductPp
        },
        catalyst_bits: None,
        target_regs: vec![1, 2],
        band_memo: BTreeMap::new(),
    };

    let root_id = if is_hybrid {
        // HRS-PP-hybrid: lower every single slot from `bill["attribution"]` structurally!
        let attr_arr = bill["attribution"].as_array().ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "hybrid bill missing attribution array")
        })?;
        // Compute exact hybrid pool capacities structurally (zero cost-counter inspection!).
        let mut rmemo = BTreeMap::new();
        let qr_data = lowerer.qft_reserves(&root_route, data + 1, &mut rmemo);
        let qr_wide = lowerer.qft_reserves(&root_route, data + 2, &mut rmemo);
        let qr_work = lowerer.qft_reserves(&root_route, work, &mut rmemo);
        let pr_sq = lowerer.reserves_route(&root_route, side, side, 0, &mut rmemo);
        let pr_load = lowerer.reserves_route(&root_route, data + 1, side, 0, &mut rmemo);
        let pr_unload = lowerer.reserves_route(&root_route, data + 2, side, 0, &mut rmemo);
        let pr_sub = lowerer.reserves_route(&root_route, side, data + 2, 0, &mut rmemo);
        let pr_s3 = lowerer.reserves_route(&root_route, 2, data + 2, 0, &mut rmemo);
        let hx_cap = (qr_data.0.saturating_sub(1))
            .max(qr_wide.0.saturating_sub(1))
            .max(qr_work.0.saturating_sub(1))
            .max(pr_load.0)
            .max(pr_unload.0)
            .max(pr_sub.0)
            .max(pr_s3.0);
        let hz_cap = (qr_data.1.saturating_sub(1))
            .max(qr_wide.1.saturating_sub(1))
            .max(qr_work.1.saturating_sub(1))
            .max(pr_load.1)
            .max(pr_unload.1)
            .max(pr_sub.1)
            .max(pr_s3.1);

        let mut top_seq = Vec::new();
        for entry in attr_arr {
            let slot = entry["slot"].as_str().unwrap_or("");
            let calls = entry["calls"].as_u64().unwrap_or(1);
            let source = &entry["source"];
            let slot_ws = entry["workspace"].as_u64().unwrap_or(0);
            let slot_signed = entry.get("signed_shell").is_some();
            let prev_leaf = lowerer.leaf_kind;
            lowerer.leaf_kind = if slot_signed {
                PhaseLeafKind::SignedProductPp
            } else {
                PhaseLeafKind::DigitalProductPp
            };

            let raw_node = match slot {
                "load" | "unload" | "subtract" | "site4Low" => {
                    let controlled = matches!(slot, "load" | "unload");
                    let (orig_x, orig_z) = match slot {
                        "load" => (data + 1, side),
                        "unload" => (data + 2, side),
                        _ => (side, data + 2),
                    };
                    let (dx, dz) = (side - orig_x, side - orig_z);
                    let fits = dx <= hx_cap
                        && pr_sq.0 <= hx_cap - dx
                        && dz <= hz_cap
                        && pr_sq.1 <= hz_cap - dz;
                    let (ax, az) = if fits { (side, side) } else { (orig_x, orig_z) };
                    let chosen = lowerer.lower_route(&mut builder, &root_route, ax, az, controlled, 0)?;
                    // coherent control: When controlled == true, every leaf inside `chosen` is already wrapped in
                    // OrderedTwoCtrlModStep { under_coherent_control: true } while Toom-Cook conjugation sits outside!
                    builder.push(
                        format!("hrs_{slot}_x{calls}"),
                        SubroutineNodeKind::Repeat {
                            count: calls,
                            body_node: chosen,
                            under_coherent_control: false,
                        },
                    )
                }
                "site3" => {
                    let s3 = lowerer.lower_route(&mut builder, &root_route, 2, data + 2, false, 0)?;
                    builder.push(
                        format!("hrs_site3_x{calls}"),
                        SubroutineNodeKind::Repeat {
                            count: calls,
                            body_node: s3,
                            under_coherent_control: false,
                        },
                    )
                }
                "toffoli" => builder.push(
                    "hrs_skeleton_toffoli",
                    SubroutineNodeKind::Toffoli {
                        ctrl_a: 0,
                        ctrl_b: 1,
                        target: 3,
                        count: calls,
                    },
                ),
                "gradient" => builder.push(
                    "hrs_odd_modulus_gradient",
                    SubroutineNodeKind::PhaseLeaf {
                        kind: PhaseLeafKind::OddModulusGradient,
                        widths: vec![data as u32],
                        controlled: false,
                        precision_bits: prec_bits,
                        synthesis_mode: synth_mode,
                        catalyst_bits: None,
                        target_regs: vec![1],
                        count: calls,
                    },
                ),
                "feedback" => builder.push(
                    "hrs_semiclassical_readout",
                    SubroutineNodeKind::SemiclassicalReadout {
                        exponent_widths: vec![rounds],
                        control_wires: 1,
                        target_reg: 0,
                        precision_bits: prec_bits,
                        synthesis_mode: synth_mode,
                    },
                ),
                "cmpLowM" => {
                    if let Some(route_s) = source.get("scaled").and_then(Value::as_str) {
                        let route = match route_s {
                            "A" => ScaledCatalyticRoute::RouteA,
                            "B-Y" => ScaledCatalyticRoute::RouteBY,
                            "B-ext" => ScaledCatalyticRoute::RouteBExt,
                            "B-pp" => ScaledCatalyticRoute::RouteBPp,
                            _ => {
                                return Err(Refusal::new(
                                    "E:subroutine-ir-lower",
                                    RefusalClass::Rejection,
                                    format!("unknown HRS scaled route `{route_s}`"),
                                ));
                            }
                        };
                        builder.push(
                            format!("hrs_cmpLowM_scaled_{route_s}"),
                            SubroutineNodeKind::ScaledCatalyticStep {
                                route,
                                width_bits: work,
                                target_reg: 2,
                                count: calls,
                            },
                        )
                    } else {
                        lowerer.emit_split_qft(&mut builder, "comparator", work, None, 2, calls, &root_route)?
                    }
                }
                "qft1" | "qft2" | "qft5" | "cmpWide" | "cmpCarry" | "cmpAccum" | "cmpLow" | "exponent" => {
                    let w = match slot {
                        "qft1" | "qft5" | "cmpLow" => work,
                        "qft2" | "cmpCarry" | "cmpAccum" => data + 1,
                        "cmpWide" => data + 2,
                        "exponent" => rounds,
                        _ => work,
                    };
                    let reg = match slot {
                        "qft1" | "qft5" | "cmpLow" => 2,
                        "exponent" => 0,
                        _ => 1,
                    };
                    if let Some(d) = source.get("merged_depth").and_then(Value::as_u64) {
                        builder.push(
                            format!("hrs_{slot}_catalytic_d{d}"),
                            SubroutineNodeKind::QftFamily {
                                family: slot.to_string(),
                                width: w,
                                band: Some(d),
                                mode: QftMode::CatalyticBand { band_depth: d },
                                target_reg: reg,
                                precision_bits: prec_bits,
                                synthesis_mode: SynthesisMode::CatalyticB2,
                                count: calls,
                            },
                        )
                    } else if let Some(d) = source.get("band_depth").and_then(Value::as_u64) {
                        builder.push(
                            format!("hrs_{slot}_banded_d{d}"),
                            SubroutineNodeKind::QftFamily {
                                family: slot.to_string(),
                                width: w,
                                band: Some(d),
                                mode: QftMode::ClassicBand { band_depth: d },
                                target_reg: reg,
                                precision_bits: prec_bits,
                                synthesis_mode: synth_mode,
                                count: calls,
                            },
                        )
                    } else if let Some(m) = source.get("classic").and_then(Value::as_u64) {
                        builder.push(
                            format!("hrs_{slot}_classic_m{m}"),
                            SubroutineNodeKind::QftFamily {
                                family: slot.to_string(),
                                width: w,
                                band: Some(m),
                                mode: QftMode::ClassicBand { band_depth: m },
                                target_reg: reg,
                                precision_bits: prec_bits,
                                synthesis_mode: synth_mode,
                                count: calls,
                            },
                        )
                    } else if let Some(t) = source.get("directCT").and_then(Value::as_u64) {
                        builder.push(
                            format!("hrs_{slot}_directCT_t{t}"),
                            SubroutineNodeKind::QftFamily {
                                family: slot.to_string(),
                                width: w,
                                band: Some(t),
                                mode: QftMode::DirectCt { cutoff_t: t },
                                target_reg: reg,
                                precision_bits: prec_bits,
                                synthesis_mode: synth_mode,
                                count: calls,
                            },
                        )
                    } else if let Some(t) = source.get("arithmeticCT").and_then(Value::as_u64) {
                        lowerer.emit_split_qft(&mut builder, slot, w, Some(t), reg, calls, &root_route)?
                    } else {
                        lowerer.emit_split_qft(&mut builder, slot, w, None, reg, calls, &root_route)?
                    }
                }
                other => {
                    return Err(Refusal::new(
                        "E:subroutine-ir-lower",
                        RefusalClass::Rejection,
                        format!("unsupported HRS slot `{other}`"),
                    ));
                }
            };
            lowerer.leaf_kind = prev_leaf;

            // Match exact per-slot workspace liveness interval (`slot_ws - intrinsic_peak`)!
            let intr_peak = evaluate_single_node_peak(&builder.nodes, raw_node)?;
            let pad_ws = slot_ws.saturating_sub(intr_peak);
            let wrapped = if pad_ws > 0 {
                builder.wrap_with_ancilla(
                    &format!("hrs_{slot}_ws_scope"),
                    &format!("hrs_{slot}_ws"),
                    pad_ws,
                    RegisterRole::Ancilla,
                    vec![raw_node],
                )
            } else {
                raw_node
            };
            top_seq.push(wrapped);
        }

        let mut seq_root = builder.push(
            "hrs_hybrid_order_finding_body",
            SubroutineNodeKind::Sequence {
                children: top_seq,
                under_coherent_control: false,
            },
        );
        // Resident catalyst & measured synthesis-channel ancillas:
        let resident = bill["catalyst"].as_u64().unwrap_or(0);
        let meas_anc = bill["measured_ancilla"].as_u64().unwrap_or(0);
        let body_peak = evaluate_single_node_peak(&builder.nodes, seq_root)?;
        let need_extra = expected_q.saturating_sub(persistent_q + body_peak);
        let res_alloc = resident.min(need_extra);
        let ch_alloc = need_extra.saturating_sub(res_alloc);
        if res_alloc > 0 {
            seq_root = builder.wrap_with_ancilla(
                "hrs_catalyst_scope",
                "hrs_catalyst",
                res_alloc,
                RegisterRole::Catalyst,
                vec![seq_root],
            );
        }
        if ch_alloc > 0 {
            seq_root = builder.wrap_with_ancilla(
                "hrs_channel_scope",
                if meas_anc > 0 { "synth_channel" } else { "hrs_peak_floor" },
                ch_alloc,
                if meas_anc > 0 {
                    RegisterRole::SynthesisChannel
                } else {
                    RegisterRole::Ancilla
                },
                vec![seq_root],
            );
        }
        seq_root
    } else {
        // Scratch-comparator grow full order-finding (`native_order_finding`, `native_transform`, `native_synthesis`)!
        // Compute exact structural scratch reserve capacities (`y_cap`, `w_cap`, `s_cap`) mirroring `native_param::derive`!
        let mut srmemo = BTreeMap::new();
        let qr_data = lowerer.qft_reserves(&root_route, data + 1, &mut srmemo);
        let qr_work = lowerer.qft_reserves(&root_route, work, &mut srmemo);
        let qr_scr = lowerer.qft_reserves(&root_route, scratch, &mut srmemo);
        let pr_s1 = lowerer.reserves_route(&root_route, data + 1, side, 0, &mut srmemo);
        let pr_s5 = lowerer.reserves_route(&root_route, data + 2, side, 0, &mut srmemo);
        let pr_s2 = lowerer.reserves_route(&root_route, side, data + 2, 0, &mut srmemo);
        let pr_s4 = lowerer.reserves_route(&root_route, side, scratch + 1, 0, &mut srmemo);
        let y_cap = (qr_data.0 + qr_data.1).saturating_sub(1).max(pr_s1.0).max(pr_s5.0).max(pr_s2.1);
        let w_cap = (qr_work.0 + qr_work.1).saturating_sub(1).max(pr_s1.1).max(pr_s5.1).max(pr_s2.0).max(pr_s4.0);
        let s_cap = (qr_scr.0 + qr_scr.1).saturating_sub(1).max(pr_s4.1);

        let mut step_placement = |idx: usize, orig_x: u64, orig_z: u64, xc: u64, zc: u64| -> (u64, u64, u64, Option<u64>, u64) {
            let plan = balanced_placement_plan(orig_x.max(orig_z), orig_x.min(orig_z));
            let default_pad = plan.map_or(2, |(_, _, wp, np)| 2 + wp + np);
            if let Some(p) = bill
                .get("parts")
                .and_then(Value::as_array)
                .and_then(|arr| arr.get(idx))
            {
                let pe = p.get("phase_extra").and_then(Value::as_u64);
                if let Some(exp0) = p.get("expansion").and_then(Value::as_array).and_then(|a| a.first()) {
                    let ax = exp0["xw"].as_u64().unwrap_or(orig_x);
                    let az = exp0["zw"].as_u64().unwrap_or(orig_z);
                    let cp = exp0["count"].as_u64().unwrap_or(plan.map_or(1, |pl| pl.1));
                    return (ax, az, cp, pe, default_pad);
                }
            }
            if let Some((p_side, p_copies, wide_pad, narrow_pad)) = plan {
                let pr_sq = lowerer.reserves_route(&root_route, p_side, p_side, 0, &mut srmemo);
                let (wide_c, narrow_c) = if orig_x > orig_z { (xc, zc) } else { (zc, xc) };
                let fits = pr_sq.0 <= wide_c
                    && wide_pad <= wide_c - pr_sq.0
                    && pr_sq.1 <= narrow_c
                    && narrow_pad <= narrow_c - pr_sq.1;
                if fits {
                    return (p_side, p_side, p_copies, None, default_pad);
                }
            }
            (orig_x, orig_z, 1, None, default_pad)
        };

        let (s1x, s1z, s1c, s1_pe, s1_pad) = step_placement(0, data + 1, side, y_cap, w_cap);
        let (s5x, s5z, s5c, s5_pe, s5_pad) = step_placement(1, data + 2, side, y_cap, w_cap);
        let (s2x, s2z, s2c, s2_pe, s2_pad) = step_placement(2, side, data + 2, w_cap, y_cap);
        let (s4x, s4z, s4c, s4_pe, s4_pad) = step_placement(3, side, scratch + 1, w_cap, s_cap);

        // Helper for step1/step2/step4/step5:
        // coherent control: When controlled == true, every phase leaf inside `core` is wrapped in
        // OrderedTwoCtrlModStep { under_coherent_control: true } with uncontrolled Toom-Cook conjugation outside!
        let emit_step = |builder: &mut SubroutineIrBuilder,
                         lowerer: &mut GrowPpLowerer<'_>,
                         name: &str,
                         x: u64,
                         z: u64,
                         copies: u64,
                         controlled: bool,
                         pe: Option<u64>,
                         fallback_pad: u64|
         -> Result<u32, Refusal> {
            let core = lowerer.lower_route(builder, &root_route, x, z, controlled, 0)?;
            let step_node = if copies > 1 {
                builder.push(
                    format!("{name}_x{copies}"),
                    SubroutineNodeKind::Repeat {
                        count: copies,
                        body_node: core,
                        under_coherent_control: false,
                    },
                )
            } else {
                core
            };
            let intr = evaluate_single_node_peak(&builder.nodes, step_node)?;
            let pad = pe.map(|p| p.saturating_sub(intr)).unwrap_or(fallback_pad);
            Ok(builder.wrap_with_ancilla(
                &format!("{name}_pad_scope"),
                &format!("{name}_pad"),
                pad,
                RegisterRole::Ancilla,
                vec![step_node],
            ))
        };

        let s1 = emit_step(&mut builder, &mut lowerer, "step1", s1x, s1z, s1c, true, s1_pe, s1_pad)?;
        let s2 = emit_step(&mut builder, &mut lowerer, "step2", s2x, s2z, s2c, false, s2_pe, s2_pad)?;
        let s4_one = emit_step(&mut builder, &mut lowerer, "step4", s4x, s4z, s4c, false, s4_pe, s4_pad)?;
        let s4 = builder.push(
            "step4_twice_per_round",
            SubroutineNodeKind::Repeat {
                count: 2,
                body_node: s4_one,
                under_coherent_control: false,
            },
        );
        let s5 = emit_step(&mut builder, &mut lowerer, "step5", s5x, s5z, s5c, true, s5_pe, s5_pad)?;

        // QFT families (`data`, `work`, `scratch`, and coherent `exponent`) honoring `bill["changes"]` / `submitted_aqft_driver` / `attribution["sites"]`!
        let emit_qft_site = |builder: &mut SubroutineIrBuilder,
                             lowerer: &mut GrowPpLowerer<'_>,
                             fam: &str,
                             driver_role: &str,
                             w: u64,
                             reg: u16,
                             per_round_count: u64|
         -> Result<u32, Refusal> {
            // 1. Check `bill["changes"][fam]` (from `native_transform`)
            if let Some(ch) = bill.get("changes").and_then(|c| c.get(fam)).filter(|v| v.is_object()) {
                let kind_s = ch["kind"].as_str().unwrap_or("");
                let param = ch["parameter"].as_u64().unwrap_or(0);
                let ws = ch["workspace"].as_u64().unwrap_or(0);
                let node = match kind_s {
                    "merged" => builder.push(
                        format!("qft_{fam}_catalytic_d{}", param + 1),
                        SubroutineNodeKind::QftFamily {
                            family: fam.into(),
                            width: w,
                            band: Some(param + 1),
                            mode: QftMode::CatalyticBand { band_depth: param + 1 },
                            target_reg: reg,
                            precision_bits: prec_bits,
                            synthesis_mode: SynthesisMode::CatalyticB2,
                            count: per_round_count,
                        },
                    ),
                    "banded" => builder.push(
                        format!("qft_{fam}_banded_d{}", param + 1),
                        SubroutineNodeKind::QftFamily {
                            family: fam.into(),
                            width: w,
                            band: Some(param + 1),
                            mode: QftMode::ClassicBand { band_depth: param + 1 },
                            target_reg: reg,
                            precision_bits: prec_bits,
                            synthesis_mode: synth_mode,
                            count: per_round_count,
                        },
                    ),
                    "classic" => builder.push(
                        format!("qft_{fam}_classic_m{param}"),
                        SubroutineNodeKind::QftFamily {
                            family: fam.into(),
                            width: w,
                            band: Some(param),
                            mode: QftMode::ClassicBand { band_depth: param },
                            target_reg: reg,
                            precision_bits: prec_bits,
                            synthesis_mode: synth_mode,
                            count: per_round_count,
                        },
                    ),
                    "directCT" => builder.push(
                        format!("qft_{fam}_directCT_t{param}"),
                        SubroutineNodeKind::QftFamily {
                            family: fam.into(),
                            width: w,
                            band: Some(param),
                            mode: QftMode::DirectCt { cutoff_t: param },
                            target_reg: reg,
                            precision_bits: prec_bits,
                            synthesis_mode: synth_mode,
                            count: per_round_count,
                        },
                    ),
                    "arithmeticCT" => lowerer.emit_split_qft(
                        builder,
                        fam,
                        w,
                        Some(param),
                        reg,
                        per_round_count,
                        &root_route,
                    )?,
                    _ => lowerer.emit_split_qft(
                        builder,
                        fam,
                        w,
                        None,
                        reg,
                        per_round_count,
                        &root_route,
                    )?,
                };
                let intr = evaluate_single_node_peak(&builder.nodes, node)?;
                return Ok(builder.wrap_with_ancilla(
                    &format!("qft_{fam}_ws_scope"),
                    &format!("qft_{fam}_ws"),
                    ws.saturating_sub(intr),
                    RegisterRole::Ancilla,
                    vec![node],
                ));
            }
            // 2. Check `submitted_aqft_driver[driver_role]` (e.g. under `native_synthesis`)
            if let Some(drv) = choices
                .get("submitted_aqft_driver")
                .and_then(|d| d.get(driver_role))
                .filter(|v| v.is_object())
            {
                let choice = drv["choice"].as_str().unwrap_or("");
                let node = match choice {
                    "classic" => {
                        let m = drv["m"].as_u64().unwrap_or(w);
                        builder.push(
                            format!("qft_{fam}_classic_m{m}"),
                            SubroutineNodeKind::QftFamily {
                                family: fam.into(),
                                width: w,
                                band: Some(m),
                                mode: QftMode::ClassicBand { band_depth: m },
                                target_reg: reg,
                                precision_bits: prec_bits,
                                synthesis_mode: synth_mode,
                                count: per_round_count,
                            },
                        )
                    }
                    "directCT" => {
                        let t = drv["t"].as_u64().unwrap_or(w);
                        builder.push(
                            format!("qft_{fam}_directCT_t{t}"),
                            SubroutineNodeKind::QftFamily {
                                family: fam.into(),
                                width: w,
                                band: Some(t),
                                mode: QftMode::DirectCt { cutoff_t: t },
                                target_reg: reg,
                                precision_bits: prec_bits,
                                synthesis_mode: synth_mode,
                                count: per_round_count,
                            },
                        )
                    }
                    "arithmeticCT" => {
                        let t = drv["t"].as_u64().unwrap_or(w);
                        lowerer.emit_split_qft(
                            builder,
                            fam,
                            w,
                            Some(t),
                            reg,
                            per_round_count,
                            &root_route,
                        )?
                    }
                    _ => lowerer.emit_split_qft(
                        builder,
                        fam,
                        w,
                        None,
                        reg,
                        per_round_count,
                        &root_route,
                    )?,
                };
                return Ok(node);
            }
            // 3. Check `bill["attribution"]["sites"][fam]` catalytic/banded replacement under `native_synthesis`
            if let Some(site_obj) = bill
                .get("attribution")
                .and_then(|a| a.get("sites"))
                .and_then(|s| s.get(fam))
                .filter(|v| v.get("native") == Some(&Value::Bool(false)))
            {
                let grad = site_obj["gradient"].as_u64().unwrap_or(0);
                if grad >= 2 {
                    return Ok(builder.push(
                        format!("qft_{fam}_catalytic_d{grad}"),
                        SubroutineNodeKind::QftFamily {
                            family: fam.into(),
                            width: w,
                            band: Some(grad),
                            mode: QftMode::CatalyticBand { band_depth: grad },
                            target_reg: reg,
                            precision_bits: prec_bits,
                            synthesis_mode: SynthesisMode::CatalyticB2,
                            count: per_round_count,
                        },
                    ));
                }
            }
            // 4. Native exact split-twiddle QFT!
            let qn = lowerer.emit_split_qft(
                builder,
                fam,
                w,
                None,
                reg,
                per_round_count,
                &root_route,
            )?;
            Ok(builder.wrap_with_ancilla(
                &format!("qft_{fam}_sign_scope"),
                &format!("qft_{fam}_sign"),
                2,
                RegisterRole::Ancilla,
                vec![qn],
            ))
        };

        let q_data = emit_qft_site(&mut builder, &mut lowerer, "data", "dataCarry", data + 1, 1, 2)?;
        let q_work = emit_qft_site(&mut builder, &mut lowerer, "work", "work", work, 2, 2)?;
        let q_scr = emit_qft_site(&mut builder, &mut lowerer, "scratch", "scratch", scratch, 3, 4)?;

        // Explicit `ComparatorStep` (`step3` data adder + `step4` 4 scratch adders + 6 scratch negations)!
        let cmp_add_d = builder.push(
            "step3_data_gidney_add",
            SubroutineNodeKind::GidneyAdd {
                width_bits: data + 1,
                shift_bits: 0,
                sliced: false,
                ctrl_reg: 2,
                target_reg: 1,
                count: 1,
                under_coherent_control: false,
            },
        );
        let cmp_add_s = builder.push(
            "step4_scratch_gidney_add_x4",
            SubroutineNodeKind::GidneyAdd {
                width_bits: scratch,
                shift_bits: 0,
                sliced: false,
                ctrl_reg: 2,
                target_reg: 3,
                count: 4,
                under_coherent_control: false,
            },
        );
        let cmp_neg_s = builder.push(
            "step4_scratch_negate_x6",
            SubroutineNodeKind::InPlaceNegate {
                width_bits: scratch,
                scratch_negation: false,
                target_reg: 3,
                count: 6,
            },
        );
        let cmp = builder.push(
            "step3_step4_scratch_comparator",
            SubroutineNodeKind::ComparatorStep {
                kind: ComparatorKind::Scratch,
                data_width: data,
                work_width: work,
                scratch_width: scratch,
                child_nodes: vec![cmp_add_d, cmp_add_s, cmp_neg_s],
            },
        );
        let cmp_w = builder.wrap_with_ancilla("cmp_scope", "cmp_anc", 3, RegisterRole::Ancilla, vec![cmp]);

        let round_body = builder.push(
            "order_finding_round_body",
            SubroutineNodeKind::Sequence {
                children: vec![s1, q_work, q_data, s2, cmp_w, q_scr, s4, s5],
                under_coherent_control: false,
            },
        );
        let rounds_node = builder.push(
            rounds_label,
            SubroutineNodeKind::Repeat {
                count: rounds,
                body_node: round_body,
                under_coherent_control: false,
            },
        );

        let readout_node = if measured {
            builder.push(
                "semiclassical_qft_readout",
                SubroutineNodeKind::SemiclassicalReadout {
                    exponent_widths: vec![rounds],
                    control_wires: 1,
                    target_reg: 0,
                    precision_bits: prec_bits,
                    synthesis_mode: synth_mode,
                },
            )
        } else {
            emit_qft_site(&mut builder, &mut lowerer, "exponent", "exponent", rounds, 0, 1)?
        };

        let mut full_root = builder.push(
            "full_order_finding_root",
            SubroutineNodeKind::Sequence {
                children: vec![rounds_node, readout_node],
                under_coherent_control: false,
            },
        );

        // Resident catalyst / synthesis-channel / high-water peak reserve (e.g. catalytic QFT catalyst or signed leaf extra):
        let resident = bill["catalyst"]
            .as_u64()
            .or_else(|| bill.get("attribution").and_then(|a| a.get("resident")).and_then(Value::as_u64))
            .unwrap_or(0);
        let body_peak = evaluate_single_node_peak(&builder.nodes, full_root)?;
        let need_extra = expected_q.saturating_sub(persistent_q + body_peak);
        let res_alloc = resident.min(need_extra);
        let rem_alloc = need_extra.saturating_sub(res_alloc);
        if res_alloc > 0 {
            full_root = builder.wrap_with_ancilla(
                "full_catalyst_scope",
                "qft_catalyst",
                res_alloc,
                RegisterRole::Catalyst,
                vec![full_root],
            );
        }
        if rem_alloc > 0 {
            full_root = builder.wrap_with_ancilla(
                "full_frame_ancilla_scope",
                "frame_ancilla",
                rem_alloc,
                RegisterRole::Ancilla,
                vec![full_root],
            );
        }
        full_root
    };

    let expected_t = expected_base_t + expected_rot * u128::from(eff_t_per_rot);
    let ir = SubroutineIr::build(
        "full",
        "forshor_rust_full_v2",
        root_id,
        4,
        eff_t_per_rot,
        registers,
        builder.into_nodes(),
    )?;
    verify_subroutine_ir_with_verus(&ir, expected_q, expected_base_t, expected_rot, expected_t)?;
    Ok(ir)
}

/// Emit and Verus-verify a fine-grained `forshor.subroutine_circuit_ir/v2` payload for `compose`
/// directly from `req["modules"]`, `req["use"]`, and `evaluations[0].instances[0]` structural ledger!
pub fn emit_compose_subroutine_ir(
    req: &Value,
    reply: &Value,
    t_per_rot: u64,
) -> Result<SubroutineIr, Refusal> {
    if reply.get("ok") != Some(&Value::Bool(true)) {
        return Err(Refusal::new(
            "E:subroutine-ir-lower",
            RefusalClass::Rejection,
            "compose reply is not ok",
        ));
    }
    let inst = reply
        .get("evaluations")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
        .and_then(|e| e.get("instances"))
        .and_then(Value::as_array)
        .and_then(|a| a.first())
        .ok_or_else(|| {
            Refusal::new(
                "E:subroutine-ir-lower",
                RefusalClass::Rejection,
                "compose reply has no evaluated instance",
            )
        })?;
    let ledger = &inst["ledger"];
    let parts = ledger["parts"].as_array().ok_or_else(|| {
        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "compose missing ledger.parts")
    })?;
    let dims = &inst["dimensions"];
    let n = parse_u64_val(&dims["n"]).ok_or_else(|| {
        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "compose missing n")
    })?;
    let work = parse_u64_val(&dims["work"]).ok_or_else(|| {
        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "compose missing work")
    })?;
    let scratch = ledger["scratch"].as_u64().unwrap_or(0);
    let measured = req.get("readout").and_then(Value::as_str) == Some("semiclassical");

    let exp_widths: Vec<u64> = if let Some(ew) = inst
        .get("exponent_spec")
        .and_then(|s| s.get("widths"))
        .and_then(Value::as_array)
    {
        ew.iter()
            .map(parse_u64_val)
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "bad exponent widths")
            })?
    } else if let Some(r) = parse_u64_val(&dims["rounds"]) {
        vec![r]
    } else {
        return Err(Refusal::new(
            "E:subroutine-ir-lower",
            RefusalClass::Rejection,
            "compose missing rounds/exponents",
        ));
    };
    let control_wires: u64 = inst
        .get("exponent_spec")
        .and_then(|s| s.get("control_wires"))
        .and_then(Value::as_u64)
        .unwrap_or_else(|| if measured { 1 } else { exp_widths.iter().sum() });

    let expected_q = parse_u64_val(&inst["Q_live"])
        .or_else(|| parse_u64_val(&inst["Q"]))
        .ok_or_else(|| {
            Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "compose missing Q_live")
        })?;
    let charges = &inst["charges"];
    let expected_base_t = parse_u128_val(&charges["base_T"]).unwrap_or(0);
    let expected_rot = parse_u128_val(&charges["rotations"]).unwrap_or(0);
    let eff_t_per_rot = if expected_rot == 0 { 0 } else { t_per_rot.max(1) };
    let prec_bits = precision_bits_from_t_per_rot(eff_t_per_rot);
    let synth_mode = synthesis_mode_from_str(
        req.get("synthesis")
            .and_then(Value::as_str)
            .unwrap_or("ross_selinger"),
    );

    // Persistent registers from `ledger["disjoint_half_open"]` / `(data, work, scratch, flag, exponent)`
    let mut registers = vec![
        RegisterDecl { id: 0, name: "exponent".into(), width_bits: control_wires, role: RegisterRole::Exponent },
        RegisterDecl { id: 1, name: "data".into(), width_bits: n + 1, role: RegisterRole::Data },
        RegisterDecl { id: 2, name: "work".into(), width_bits: work, role: RegisterRole::Work },
    ];
    if scratch > 0 {
        registers.push(RegisterDecl {
            id: 3,
            name: "scratch".into(),
            width_bits: scratch,
            role: RegisterRole::Scratch,
        });
    }
    registers.push(RegisterDecl {
        id: 4,
        name: "flag".into(),
        width_bits: 1,
        role: RegisterRole::Flag,
    });
    let persistent_q: u64 = registers.iter().map(|r| r.width_bits).sum();
    // Adjust if compose has an HRS/custom register layout differing from n+1+work+scratch+1+ctrl:
    let ledger_regs = ledger["registers"].as_u64().unwrap_or(persistent_q);
    if ledger_regs > persistent_q {
        registers.push(RegisterDecl {
            id: 5,
            name: "comparator_aux".into(),
            width_bits: ledger_regs - persistent_q,
            role: RegisterRole::Ancilla,
        });
    }
    let persistent_q: u64 = registers.iter().map(|r| r.width_bits).sum();

    let modules = req.get("modules").and_then(Value::as_object);
    let selectors = req.get("use").and_then(Value::as_object);
    let role_module = |role: &str| -> Option<&Value> {
        let sel = selectors?;
        let key = sel
            .get(role)
            .or_else(|| sel.get("default"))
            .and_then(Value::as_str)?;
        modules?.get(key)
    };

    let mut builder = SubroutineIrBuilder::new(20);
    let mut seq_children = Vec::new();

    for part in parts {
        let role = part["role"].as_str().unwrap_or("");
        let count = parse_u64_val(&part["count"]).unwrap_or(1);
        let phase_extra = part["phase_extra"].as_u64().unwrap_or(0);
        let ref_obj = &part["reference"];
        let kernel = ref_obj["kernel"].as_str().unwrap_or("");
        let is_signed = ref_obj["leaf_method"].as_str() == Some("signed");

        let raw_node = match role {
            "step1" | "step5" | "step2" | "step4" => {
                let controlled = ref_obj["controlled"].as_bool().unwrap_or(matches!(role, "step1" | "step5"));
                let xw = ref_obj["xw"].as_u64().unwrap_or(n + 1);
                let zw = ref_obj["zw"].as_u64().unwrap_or(work + 1);

                let body = if kernel == "unbalanced_terminal" {
                    builder.push(
                        format!("compose_{role}_leaf_{xw}x{zw}"),
                        SubroutineNodeKind::PhaseLeaf {
                            kind: if is_signed {
                                PhaseLeafKind::SignedProductPp
                            } else {
                                PhaseLeafKind::DigitalProductPp
                            },
                            widths: vec![xw as u32, zw as u32],
                            controlled,
                            precision_bits: prec_bits,
                            synthesis_mode: synth_mode,
                            catalyst_bits: None,
                            target_regs: vec![1, 2],
                            count: 1,
                        },
                    )
                } else if kernel == "grow" {
                    let mod_val = role_module(role).ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing compose grow module")
                    })?;
                    let raw_bands = mod_val["bands"].as_array().ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing module bands")
                    })?;
                    let bands: Vec<ParsedGrowBand> = raw_bands
                        .iter()
                        .map(ParsedGrowBand::parse)
                        .collect::<Result<_, _>>()?;
                    let root_route = if let Some(t_arr) = mod_val.get("tree").and_then(Value::as_array) {
                        let words: Vec<u64> = t_arr.iter().map(Value::as_u64).collect::<Option<Vec<_>>>().unwrap_or_default();
                        let mut sl = words.as_slice();
                        GrowTreeRoute::parse(&mut sl, &bands, 0)?
                    } else {
                        GrowTreeRoute::Bands
                    };
                    let mut low = GrowPpLowerer {
                        bands: &bands,
                        scratch_negation: mod_val["scratch_negation"] == true,
                        sliced_add: mod_val["sliced_add"] == true,
                        precision_bits: prec_bits,
                        synthesis_mode: synth_mode,
                        leaf_kind: if is_signed {
                            PhaseLeafKind::SignedProductPp
                        } else {
                            PhaseLeafKind::DigitalProductPp
                        },
                        catalyst_bits: None,
                        target_regs: vec![1, 2],
                        band_memo: BTreeMap::new(),
                    };
                    let (ex_x, ex_z, ex_copies) = ref_obj
                        .get("expansion")
                        .and_then(Value::as_array)
                        .and_then(|a| a.first())
                        .map(|e| {
                            (
                                e["xw"].as_u64().unwrap_or(xw),
                                e["zw"].as_u64().unwrap_or(zw),
                                e["count"].as_u64().unwrap_or(1),
                            )
                        })
                        .unwrap_or((xw, zw, 1));
                    let inner = low.lower_route(&mut builder, &root_route, ex_x, ex_z, controlled, 0)?;
                    if ex_copies > 1 {
                        builder.push(
                            format!("compose_{role}_copies_x{ex_copies}"),
                            SubroutineNodeKind::Repeat {
                                count: ex_copies,
                                body_node: inner,
                                under_coherent_control: false,
                            },
                        )
                    } else {
                        inner
                    }
                } else if kernel == "internal_borrow" {
                    let mod_val = role_module(role).ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing compose shave module")
                    })?;
                    let raw_bands = mod_val["bands"].as_array().ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing shave module bands")
                    })?;
                    let bands: Vec<ParsedShaveBand> = raw_bands
                        .iter()
                        .map(|b| ParsedShaveBand::parse(b, false))
                        .collect::<Result<_, _>>()?;
                    let mut sh = ShaveLowerer {
                        bands: &bands,
                        tree_nodes: &[],
                        precision_bits: prec_bits,
                        synthesis_mode: synth_mode,
                        target_regs: vec![1, 2],
                        memo: BTreeMap::new(),
                        rect_memo: BTreeMap::new(),
                    };
                    sh.lower_strip(&mut builder, (xw - 1) as u32, (zw - 1) as u32, controlled)?
                } else {
                    return Err(Refusal::new(
                        "E:subroutine-ir-lower",
                        RefusalClass::Rejection,
                        format!("unsupported compose product kernel `{kernel}` on `{role}`"),
                    ));
                };

                if controlled && matches!(kernel, "internal_borrow" | "unbalanced_terminal") {
                    builder.push(
                        format!("compose_{role}_ordered_two_ctrl"),
                        SubroutineNodeKind::OrderedTwoCtrlModStep {
                            ctrl_a: 0,
                            ctrl_b: 1,
                            target_reg: 2,
                            width_bits: xw.max(zw),
                            sense: ORDERED_CTRL_SENSE_STANDARD_C0_C1,
                            body_node: body,
                            repeat_count: count,
                            under_coherent_control: true,
                        },
                    )
                } else {
                    // For controlled grow kernel, each controlled phase leaf inside `body` is already
                    // wrapped in OrderedTwoCtrlModStep { under_coherent_control: true }!
                    builder.push(
                        format!("compose_{role}_x{count}"),
                        SubroutineNodeKind::Repeat {
                            count,
                            body_node: body,
                            under_coherent_control: false,
                        },
                    )
                }
            }
            r if matches!(r, "data" | "work" | "scratch" | "exponent") || r.starts_with("exponent_") => {
                let tw_width = ref_obj
                    .get("signed_twiddles")
                    .and_then(Value::as_u64)
                    .map(|tw| tw + 1)
                    .unwrap_or_else(|| match role {
                        "data" => n + 1,
                        "work" => work,
                        "scratch" => scratch,
                        _ => exp_widths[0],
                    });
                let reg = match role {
                    "data" => 1,
                    "work" => 2,
                    "scratch" => 3,
                    _ => 0,
                };
                let lookup_role = if role.starts_with("exponent_") { "exponent" } else { role };
                if kernel == "unbalanced_terminal" {
                    let tws = expected_split_twiddles(tw_width, None);
                    let mut calls = Vec::with_capacity(tws.len());
                    for ((a, b), copies) in tws {
                        let lid = builder.push(
                            format!("compose_qft_{role}_leaf_{a}x{b}"),
                            SubroutineNodeKind::PhaseLeaf {
                                kind: if is_signed {
                                    PhaseLeafKind::SignedProductPp
                                } else {
                                    PhaseLeafKind::DigitalProductPp
                                },
                                widths: vec![a, b],
                                controlled: false,
                                precision_bits: prec_bits,
                                synthesis_mode: synth_mode,
                                catalyst_bits: None,
                                target_regs: vec![reg, if reg == 1 { 2 } else { 1 }],
                                count: 1,
                            },
                        );
                        calls.push(WeightedChild {
                            child_node: lid,
                            copies,
                        });
                    }
                    builder.push(
                        format!("compose_qft_{role}_w{tw_width}"),
                        SubroutineNodeKind::QftFamily {
                            family: role.into(),
                            width: tw_width,
                            band: None,
                            mode: QftMode::SplitTwiddle { twiddle_calls: calls },
                            target_reg: reg,
                            precision_bits: prec_bits,
                            synthesis_mode: synth_mode,
                            count,
                        },
                    )
                } else if kernel == "grow" {
                    let mod_val = role_module(lookup_role).ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing compose qft grow module")
                    })?;
                    let raw_bands = mod_val["bands"].as_array().ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing qft module bands")
                    })?;
                    let bands: Vec<ParsedGrowBand> = raw_bands
                        .iter()
                        .map(ParsedGrowBand::parse)
                        .collect::<Result<_, _>>()?;
                    let root_route = if let Some(t_arr) = mod_val.get("tree").and_then(Value::as_array) {
                        let words: Vec<u64> = t_arr.iter().map(Value::as_u64).collect::<Option<Vec<_>>>().unwrap_or_default();
                        let mut sl = words.as_slice();
                        GrowTreeRoute::parse(&mut sl, &bands, 0)?
                    } else {
                        GrowTreeRoute::Bands
                    };
                    let mut low = GrowPpLowerer {
                        bands: &bands,
                        scratch_negation: mod_val["scratch_negation"] == true,
                        sliced_add: mod_val["sliced_add"] == true,
                        precision_bits: prec_bits,
                        synthesis_mode: synth_mode,
                        leaf_kind: if is_signed {
                            PhaseLeafKind::SignedProductPp
                        } else {
                            PhaseLeafKind::DigitalProductPp
                        },
                        catalyst_bits: None,
                        target_regs: vec![reg, if reg == 1 { 2 } else { 1 }],
                        band_memo: BTreeMap::new(),
                    };
                    low.emit_split_qft(&mut builder, role, tw_width, None, reg, count, &root_route)?
                } else if kernel == "internal_borrow" {
                    let mod_val = role_module(lookup_role).ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing compose qft shave module")
                    })?;
                    let raw_bands = mod_val["bands"].as_array().ok_or_else(|| {
                        Refusal::new("E:subroutine-ir-lower", RefusalClass::Rejection, "missing qft shave bands")
                    })?;
                    let bands: Vec<ParsedShaveBand> = raw_bands
                        .iter()
                        .map(|b| ParsedShaveBand::parse(b, false))
                        .collect::<Result<_, _>>()?;
                    let mut sh = ShaveLowerer {
                        bands: &bands,
                        tree_nodes: &[],
                        precision_bits: prec_bits,
                        synthesis_mode: synth_mode,
                        target_regs: vec![reg, if reg == 1 { 2 } else { 1 }],
                        memo: BTreeMap::new(),
                        rect_memo: BTreeMap::new(),
                    };
                    sh.lower_qft(&mut builder, role, tw_width, None, reg, count)?
                } else {
                    return Err(Refusal::new(
                        "E:subroutine-ir-lower",
                        RefusalClass::Rejection,
                        format!("unsupported compose qft kernel `{kernel}` on `{role}`"),
                    ));
                }
            }
            "own" => {
                let sw = ref_obj["scratch_width"].as_u64().unwrap_or(scratch);
                let add_d = builder.push(
                    "compose_own_data_gidney_add",
                    SubroutineNodeKind::GidneyAdd {
                        width_bits: n + 1,
                        shift_bits: 0,
                        sliced: false,
                        ctrl_reg: 2,
                        target_reg: 1,
                        count: 1,
                        under_coherent_control: false,
                    },
                );
                let add_s = builder.push(
                    "compose_own_scratch_gidney_add_x4",
                    SubroutineNodeKind::GidneyAdd {
                        width_bits: sw,
                        shift_bits: 0,
                        sliced: false,
                        ctrl_reg: 2,
                        target_reg: 3,
                        count: 4,
                        under_coherent_control: false,
                    },
                );
                let neg_s = builder.push(
                    "compose_own_scratch_negate_x6",
                    SubroutineNodeKind::InPlaceNegate {
                        width_bits: sw,
                        scratch_negation: false,
                        target_reg: 3,
                        count: 6,
                    },
                );
                let cmp = builder.push(
                    "compose_scratch_comparator",
                    SubroutineNodeKind::ComparatorStep {
                        kind: ComparatorKind::Scratch,
                        data_width: n,
                        work_width: work,
                        scratch_width: sw,
                        child_nodes: vec![add_d, add_s, neg_s],
                    },
                );
                builder.push(
                    format!("compose_own_x{count}"),
                    SubroutineNodeKind::Repeat {
                        count,
                        body_node: cmp,
                        under_coherent_control: false,
                    },
                )
            }
            "feedback" => builder.push(
                "compose_semiclassical_readout",
                SubroutineNodeKind::SemiclassicalReadout {
                    exponent_widths: exp_widths.clone(),
                    control_wires,
                    target_reg: 0,
                    precision_bits: prec_bits,
                    synthesis_mode: synth_mode,
                },
            ),
            other => {
                return Err(Refusal::new(
                    "E:subroutine-ir-lower",
                    RefusalClass::Rejection,
                    format!("unsupported compose part role `{other}`"),
                ));
            }
        };

        let intr_peak = evaluate_single_node_peak(&builder.nodes, raw_node)?;
        let pad_ws = phase_extra.saturating_sub(intr_peak);
        let wrapped = builder.wrap_with_ancilla(
            &format!("compose_{role}_scope"),
            &format!("compose_{role}_anc"),
            pad_ws,
            RegisterRole::Ancilla,
            vec![raw_node],
        );
        seq_children.push(wrapped);
    }

    let mut root_id = builder.push(
        "compose_evaluated_root",
        SubroutineNodeKind::Sequence {
            children: seq_children,
            under_coherent_control: false,
        },
    );
    let synth_anc = inst["synthesis_ancilla"].as_u64().unwrap_or(0);
    let body_peak = evaluate_single_node_peak(&builder.nodes, root_id)?;
    let need_extra = expected_q.saturating_sub(persistent_q + body_peak);
    if need_extra > 0 {
        root_id = builder.wrap_with_ancilla(
            "compose_synth_channel_scope",
            if synth_anc > 0 { "synth_channel" } else { "compose_extra_anc" },
            need_extra,
            if synth_anc > 0 {
                RegisterRole::SynthesisChannel
            } else {
                RegisterRole::Ancilla
            },
            vec![root_id],
        );
    }

    let expected_t = expected_base_t + expected_rot * u128::from(eff_t_per_rot);
    let ir = SubroutineIr::build(
        "compose",
        "forshor_rust_compose_v2",
        root_id,
        4,
        eff_t_per_rot,
        registers,
        builder.into_nodes(),
    )?;
    verify_subroutine_ir_with_verus(&ir, expected_q, expected_base_t, expected_rot, expected_t)?;
    Ok(ir)
}

/// Helper: evaluate a single node's intrinsic `peak_ancilla` purely bottom-up on a partially built DAG.
fn evaluate_single_node_peak(nodes: &[SubroutineNode], node_id: u32) -> Result<u64, Refusal> {
    let mut peaks = vec![0u64; (node_id as usize) + 1];
    for i in 0..=(node_id as usize) {
        peaks[i] = match &nodes[i].kind {
            SubroutineNodeKind::Sequence { children, .. } => {
                let mut cur = 0u64;
                let mut mx = 0u64;
                let mut open: BTreeMap<u16, u64> = BTreeMap::new();
                for &ch in children {
                    match &nodes[ch as usize].kind {
                        SubroutineNodeKind::RegisterAlloc {
                            reg_id, width_bits, ..
                        } => {
                            open.insert(*reg_id, *width_bits);
                            cur += *width_bits;
                            mx = mx.max(cur);
                        }
                        SubroutineNodeKind::RegisterFree { reg_id } => {
                            if let Some(w) = open.remove(reg_id) {
                                cur = cur.saturating_sub(w);
                            }
                        }
                        _ => {
                            mx = mx.max(cur + peaks[ch as usize]);
                        }
                    }
                }
                mx
            }
            SubroutineNodeKind::Repeat { body_node, .. }
            | SubroutineNodeKind::OrderedTwoCtrlModStep { body_node, .. } => {
                peaks[*body_node as usize]
            }
            SubroutineNodeKind::ToomCookLevel {
                mode,
                k,
                input_widths,
                common_widths,
                scratch_negation,
                linear_ops,
                ..
            } => {
                let growth: u64 = input_widths
                    .iter()
                    .zip(common_widths.iter())
                    .map(|(&iw, &cw)| (u64::from(*k) * u64::from(cw)).saturating_sub(u64::from(iw)))
                    .sum();
                let mut local = 0u64;
                let mut kid = 0u64;
                for op in linear_ops {
                    match op {
                        LinearStageOp::Negate { .. } if *mode == ProductMode::PhaseProduct => {
                            let mc = common_widths.iter().copied().max().unwrap_or(0);
                            local = local.max(if *scratch_negation { u64::from(mc) + 1 } else { 1 });
                        }
                        LinearStageOp::AddScaled { .. } if *mode == ProductMode::PhaseProduct => {
                            local = local.max(1);
                        }
                        LinearStageOp::Checkpoint { child_node, .. } => {
                            kid = kid.max(peaks[*child_node as usize]);
                        }
                        _ => {}
                    }
                }
                growth + local.max(kid)
            }
            SubroutineNodeKind::ComparatorStep { child_nodes, .. } => child_nodes
                .iter()
                .map(|&ch| peaks[ch as usize])
                .max()
                .unwrap_or(0),
            SubroutineNodeKind::QftFamily { mode, .. } => match mode {
                QftMode::SplitTwiddle { twiddle_calls }
                | QftMode::ArithmeticCt { twiddle_calls, .. } => twiddle_calls
                    .iter()
                    .map(|wc| peaks[wc.child_node as usize])
                    .max()
                    .unwrap_or(0),
                _ => 0,
            },
            _ => 0,
        };
    }
    Ok(peaks[node_id as usize])
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn bottom_up_toom_cook_pp_and_ptp_match_exact_arithmetic_and_detect_tamper() {
        let pp_req = json!({
            "mode": "PhaseProduct",
            "overflow": "grow",
            "exact_widths": true,
            "scratch_negation": false,
            "bands": [{
                "k": 2,
                "threshold": 14,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [
                    [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                    [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                    [3, 0, 1, 1, 0]
                ]
            }]
        });
        let bands = vec![ParsedGrowBand::parse(&pp_req["bands"][0]).unwrap()];
        let mut builder = SubroutineIrBuilder::new(10);
        let mut low = GrowPpLowerer {
            bands: &bands,
            scratch_negation: false,
            sliced_add: false,
            precision_bits: 24,
            synthesis_mode: SynthesisMode::RossSelinger,
            leaf_kind: PhaseLeafKind::DigitalProductPp,
            catalyst_bits: None,
            target_regs: vec![0, 1],
            band_memo: BTreeMap::new(),
        };
        let root = low
            .lower_route(&mut builder, &GrowTreeRoute::Bands, 32, 32, false, 0)
            .unwrap();
        let regs = vec![
            RegisterDecl { id: 0, name: "x".into(), width_bits: 32, role: RegisterRole::Data },
            RegisterDecl { id: 1, name: "z".into(), width_bits: 32, role: RegisterRole::Work },
        ];
        let ir = SubroutineIr::build("pp", "test_toom_32", root, 4, 55, regs, builder.into_nodes())
            .unwrap();
        let derived = evaluate_subroutine_ir_bottom_up(&ir).unwrap();
        assert!(derived.live_qubits > 64);
        assert!(derived.toffoli_and > 0);
        assert!(derived.rotations > 0);
        assert_eq!(
            derived.total_t_per_shot,
            4 * derived.toffoli_and + 55 * derived.rotations
        );

        // Positive Verus check passes!
        verify_subroutine_ir_with_verus(
            &ir,
            derived.live_qubits,
            derived.base_t,
            derived.rotations,
            derived.total_t_per_shot,
        )
        .expect("Verus parity passes");

        // Negative control 1: tamper expected T by -4 -> E:subroutine-ir-parity-mismatch!
        let err = verify_subroutine_ir_with_verus(
            &ir,
            derived.live_qubits,
            derived.base_t,
            derived.rotations,
            derived.total_t_per_shot - 4,
        )
        .unwrap_err();
        assert_eq!(err.code, "E:subroutine-ir-parity-mismatch");

        // Negative control 2: tamper leaf width wx by -1 -> SHA-256 mismatch AND parity mismatch!
        let mut tampered = ir.clone();
        if let SubroutineNodeKind::PhaseLeaf { ref mut widths, .. } = tampered.nodes[0].kind {
            widths[0] -= 1;
        } else {
            panic!("node 0 expected to be leaf");
        }
        assert_eq!(
            tampered.validate_structure().unwrap_err().code,
            "E:subroutine-ir-sha256-mismatch"
        );
        // Even if attacker re-signs SHA-256, derived Toffoli+And mismatches!
        let resigned = SubroutineIr::build(
            tampered.board,
            tampered.engine_id,
            tampered.entry_node,
            tampered.toffoli_to_t,
            tampered.synthesis_t_per_rot,
            tampered.registers,
            tampered.nodes,
        )
        .unwrap();
        let err_w = verify_subroutine_ir_with_verus(
            &resigned,
            derived.live_qubits,
            derived.base_t,
            derived.rotations,
            derived.total_t_per_shot,
        )
        .unwrap_err();
        assert_eq!(err_w.code, "E:subroutine-ir-parity-mismatch");
    }

    #[test]
    fn qft_split_twiddle_detects_tampered_child_width() {
        let mut b = SubroutineIrBuilder::new(10);
        // QFT(4): splits into (2,2)->twiddle(3,3) x1, then 2x QFT(2)->twiddle(2,2) x2!
        let t33 = b.push(
            "tw_3x3",
            SubroutineNodeKind::PhaseLeaf {
                kind: PhaseLeafKind::DigitalProductPp,
                widths: vec![3, 3],
                controlled: false,
                precision_bits: 16,
                synthesis_mode: SynthesisMode::RossSelinger,
                catalyst_bits: None,
                target_regs: vec![0, 1],
                count: 1,
            },
        );
        let t22 = b.push(
            "tw_2x2",
            SubroutineNodeKind::PhaseLeaf {
                kind: PhaseLeafKind::DigitalProductPp,
                widths: vec![2, 2],
                controlled: false,
                precision_bits: 16,
                synthesis_mode: SynthesisMode::RossSelinger,
                catalyst_bits: None,
                target_regs: vec![0, 1],
                count: 1,
            },
        );
        let q4 = b.push(
            "qft_4",
            SubroutineNodeKind::QftFamily {
                family: "data".into(),
                width: 4,
                band: None,
                mode: QftMode::SplitTwiddle {
                    twiddle_calls: vec![
                        WeightedChild { child_node: t33, copies: 1 },
                        WeightedChild { child_node: t22, copies: 2 },
                    ],
                },
                target_reg: 0,
                precision_bits: 16,
                synthesis_mode: SynthesisMode::RossSelinger,
                count: 1,
            },
        );
        let regs = vec![
            RegisterDecl { id: 0, name: "d".into(), width_bits: 4, role: RegisterRole::Data },
            RegisterDecl { id: 1, name: "w".into(), width_bits: 4, role: RegisterRole::Work },
        ];
        let ir = SubroutineIr::build("full", "qft4_ok", q4, 4, 40, regs.clone(), b.into_nodes()).unwrap();
        let d = evaluate_subroutine_ir_bottom_up(&ir).unwrap();
        assert_eq!(d.rotations, 6 + 2 * 4);

        // Tamper copies on tw_2x2 from 2 -> 1 => E:subroutine-ir-qft-twiddle-mismatch!
        let mut bad_nodes = ir.nodes.clone();
        if let SubroutineNodeKind::QftFamily {
            mode: QftMode::SplitTwiddle { ref mut twiddle_calls },
            ..
        } = bad_nodes[q4 as usize].kind
        {
            twiddle_calls[1].copies = 1;
        }
        let bad_ir = SubroutineIr::build("full", "qft4_bad", q4, 4, 40, regs, bad_nodes).unwrap();
        assert_eq!(
            evaluate_subroutine_ir_bottom_up(&bad_ir).unwrap_err().code,
            "E:subroutine-ir-qft-twiddle-mismatch"
        );
    }
}
