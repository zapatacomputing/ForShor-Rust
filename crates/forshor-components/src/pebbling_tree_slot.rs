//! Layer-2 Acyclic Trait Slot for Reversible Tree Pebbling (shave borrow-depth
//! subset, `PebblingTreeSlot`).
//!
//! Governs reversible `{P, U, G, FU, M}` pebbling schedules over hosted `PP` and
//! `PTP` recursion trees (including ancilla-free overflow-borrowing `shave`
//! depth enforcement), WITHOUT expanding into the deferred standalone pebbling
//! board.
//!
//! Enforces:
//!   - Strict reversible move preconditions (`E:pebble-invalid-transition`),
//!   - Measurement-based `FastUnpebble (FU)` strictly refused under coherent
//!     control (`E:measure-under-control`) or adjoint (`E:adjoint-of-measurement`),
//!   - Exact peak live pebble qubit tracking (`E:pebble-budget-exceeded`),
//!   - `shave` borrow-depth cap (`E:uncovered-shave`),
//!   - Clean root-only exit under coherent control (`E:dirty-garbage-leak`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), 100% float-free exact integer
//! arithmetic, zero sibling-provider coupling.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use forshor_schema::{AssuranceGrade, Refusal, RefusalClass, SubroutineCert};

pub const MAX_PEBBLE_TREE_NODES: usize = 65_536;
pub const MAX_PEBBLE_STEPS: usize = 262_144;

/// Reversible tree-pebbling move alphabet `{P, U, G, FU, M}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PebbleMoveKind {
    /// `P`: clean reversible pebble placement (compute).
    Pebble,
    /// `U`: clean reversible unpebble (uncompute).
    Unpebble,
    /// `G`: pebble placement retaining intermediate garbage (must uncompute before coherent exit).
    GarbagePebble,
    /// `FU`: measurement-based fast unpebble (FORBIDDEN under coherent control or adjoint!).
    FastUnpebble,
    /// `M`: move pebble from `node_id` to `dst_node_id`.
    Move,
}

/// One node in a hosted `PP`/`PTP` recursion tree.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PebbleTreeNode {
    pub node_id: u32,
    pub children: Vec<u32>,
    pub register_width: u64,
    pub shave_borrow_depth: u32,
}

/// One sequential step in a reversible tree-pebbling schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PebbleStepSpec {
    pub step_idx: u32,
    pub kind: PebbleMoveKind,
    pub node_id: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dst_node_id: Option<u32>,
}

/// Typed Layer-2 request for `PebblingTreeSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PebblingTreeRequest {
    pub root_node_id: u32,
    pub nodes: Vec<PebbleTreeNode>,
    pub steps: Vec<PebbleStepSpec>,
    pub max_pebble_qubits: u64,
    pub under_coherent_control: bool,
    pub under_adjoint: bool,
    pub allow_shave: bool,
    pub max_shave_borrow_depth: u32,
    pub claimed_assurance: AssuranceGrade,
}

/// Verified state-machine summary computed by `validate_pebbling_request`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PebblingValidationSummary {
    pub compute_steps: u64,
    pub uncompute_steps: u64,
    pub peak_pebble_qubits: u64,
    pub clean_exit: bool,
    pub uses_midcircuit_mx: bool,
}

/// Typed Layer-2 output returned by `PebblingTreeSlot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PebblingTreeOutput {
    pub provider_id: String,
    pub step_count: u64,
    pub compute_steps: u64,
    pub uncompute_steps: u64,
    pub peak_pebble_qubits: u64,
    pub disjoint_q: u64,
    pub clean_exit: bool,
    pub cert: SubroutineCert,
}

/// Pluggable Layer-2 algebraic trait slot for reversible tree pebbling.
pub trait PebblingTreeSlot: Send + Sync {
    fn slot_id(&self) -> &'static str;
    fn evaluate_pebbling_tree(
        &self,
        req: &PebblingTreeRequest,
    ) -> Result<PebblingTreeOutput, Refusal>;
}

/// Execute exact deterministic `{P, U, G, FU, M}` state-machine validation on `req`.
pub fn validate_pebbling_request(
    req: &PebblingTreeRequest,
) -> Result<PebblingValidationSummary, Refusal> {
    if req.nodes.is_empty() || req.nodes.len() > MAX_PEBBLE_TREE_NODES {
        return Err(Refusal::new(
            "E:pebble-invalid-transition",
            RefusalClass::Limit,
            format!(
                "nodes length {} outside 1..={}",
                req.nodes.len(),
                MAX_PEBBLE_TREE_NODES
            ),
        ));
    }
    if req.steps.is_empty() || req.steps.len() > MAX_PEBBLE_STEPS {
        return Err(Refusal::new(
            "E:pebble-invalid-transition",
            RefusalClass::Limit,
            format!(
                "steps length {} outside 1..={}",
                req.steps.len(),
                MAX_PEBBLE_STEPS
            ),
        ));
    }

    let mut node_map: BTreeMap<u32, &PebbleTreeNode> = BTreeMap::new();
    for node in &req.nodes {
        if node.register_width == 0 {
            return Err(Refusal::new(
                "E:pebble-invalid-transition",
                RefusalClass::Rejection,
                format!("PebbleTreeNode {} register_width must be >= 1", node.node_id),
            ));
        }
        if node_map.insert(node.node_id, node).is_some() {
            return Err(Refusal::new(
                "E:pebble-invalid-transition",
                RefusalClass::Rejection,
                format!("duplicate PebbleTreeNode id {}", node.node_id),
            ));
        }
        // Enforce exact tree-node borrow depth whenever shave is active!
        if req.allow_shave && node.shave_borrow_depth > req.max_shave_borrow_depth {
            return Err(Refusal::new(
                "E:uncovered-shave",
                RefusalClass::Rejection,
                format!(
                    "shave borrow-depth violation: node {} shave_borrow_depth {} exceeds max_shave_borrow_depth {}",
                    node.node_id, node.shave_borrow_depth, req.max_shave_borrow_depth
                ),
            ));
        }
        if !req.allow_shave && node.shave_borrow_depth > 0 {
            return Err(Refusal::new(
                "E:uncovered-shave",
                RefusalClass::Rejection,
                format!(
                    "node {} declares shave_borrow_depth={} while allow_shave=false",
                    node.node_id, node.shave_borrow_depth
                ),
            ));
        }
    }

    if !node_map.contains_key(&req.root_node_id) {
        return Err(Refusal::new(
            "E:pebble-invalid-transition",
            RefusalClass::Rejection,
            format!("root_node_id {} not found in nodes", req.root_node_id),
        ));
    }
    for node in &req.nodes {
        for &child in &node.children {
            if child == node.node_id || !node_map.contains_key(&child) {
                return Err(Refusal::new(
                    "E:pebble-invalid-transition",
                    RefusalClass::Rejection,
                    format!("node {} references invalid child {}", node.node_id, child),
                ));
            }
        }
    }

    let mut pebbled: BTreeSet<u32> = BTreeSet::new();
    let mut current_qubits: u64 = 0;
    let mut peak_qubits: u64 = 0;
    let mut compute_steps: u64 = 0;
    let mut uncompute_steps: u64 = 0;
    let mut uses_midcircuit_mx = false;

    for (idx, step) in req.steps.iter().enumerate() {
        if step.step_idx as usize != idx {
            return Err(Refusal::new(
                "E:pebble-invalid-transition",
                RefusalClass::Rejection,
                format!("step_idx {} != sequential index {}", step.step_idx, idx),
            ));
        }
        let node = *node_map.get(&step.node_id).ok_or_else(|| {
            Refusal::new(
                "E:pebble-invalid-transition",
                RefusalClass::Rejection,
                format!("step {} references unknown node {}", step.step_idx, step.node_id),
            )
        })?;

        match step.kind {
            PebbleMoveKind::Pebble | PebbleMoveKind::GarbagePebble => {
                if pebbled.contains(&step.node_id) {
                    return Err(Refusal::new(
                        "E:pebble-invalid-transition",
                        RefusalClass::Rejection,
                        format!("step {} tries to pebble already-pebbled node {}", step.step_idx, step.node_id),
                    ));
                }
                for &c in &node.children {
                    if !pebbled.contains(&c) {
                        return Err(Refusal::new(
                            "E:pebble-invalid-transition",
                            RefusalClass::Rejection,
                            format!(
                                "step {} cannot pebble node {} because child {} is unpebbled",
                                step.step_idx, step.node_id, c
                            ),
                        ));
                    }
                }
                pebbled.insert(step.node_id);
                current_qubits = current_qubits.checked_add(node.register_width).ok_or_else(|| {
                    Refusal::new(
                        "E:pebble-budget-exceeded",
                        RefusalClass::Limit,
                        "pebble qubit counter overflow",
                    )
                })?;
                compute_steps += 1;
            }
            PebbleMoveKind::Unpebble => {
                if !pebbled.contains(&step.node_id) {
                    return Err(Refusal::new(
                        "E:pebble-invalid-transition",
                        RefusalClass::Rejection,
                        format!("step {} tries to unpebble unpebbled node {}", step.step_idx, step.node_id),
                    ));
                }
                for &c in &node.children {
                    if !pebbled.contains(&c) {
                        return Err(Refusal::new(
                            "E:pebble-invalid-transition",
                            RefusalClass::Rejection,
                            format!(
                                "step {} cannot cleanly unpebble node {} because child {} is unpebbled",
                                step.step_idx, step.node_id, c
                            ),
                        ));
                    }
                }
                pebbled.remove(&step.node_id);
                current_qubits -= node.register_width;
                uncompute_steps += 1;
            }
            PebbleMoveKind::FastUnpebble => {
                if req.under_coherent_control {
                    return Err(Refusal::new(
                        "E:measure-under-control",
                        RefusalClass::Rejection,
                        format!(
                            "step {} FastUnpebble (FU) is strictly forbidden under coherent control",
                            step.step_idx
                        ),
                    ));
                }
                if req.under_adjoint {
                    return Err(Refusal::new(
                        "E:adjoint-of-measurement",
                        RefusalClass::Rejection,
                        format!(
                            "step {} FastUnpebble (FU) is strictly forbidden under unitary adjoint",
                            step.step_idx
                        ),
                    ));
                }
                if !pebbled.contains(&step.node_id) {
                    return Err(Refusal::new(
                        "E:pebble-invalid-transition",
                        RefusalClass::Rejection,
                        format!("step {} FastUnpebble targets unpebbled node {}", step.step_idx, step.node_id),
                    ));
                }
                uses_midcircuit_mx = true;
                pebbled.remove(&step.node_id);
                current_qubits -= node.register_width;
                uncompute_steps += 1;
            }
            PebbleMoveKind::Move => {
                let dst_id = step.dst_node_id.ok_or_else(|| {
                    Refusal::new(
                        "E:pebble-invalid-transition",
                        RefusalClass::Rejection,
                        format!("step {} Move requires dst_node_id", step.step_idx),
                    )
                })?;
                let dst = *node_map.get(&dst_id).ok_or_else(|| {
                    Refusal::new(
                        "E:pebble-invalid-transition",
                        RefusalClass::Rejection,
                        format!("step {} Move references unknown dst_node_id {}", step.step_idx, dst_id),
                    )
                })?;
                if !pebbled.contains(&step.node_id) || pebbled.contains(&dst_id) {
                    return Err(Refusal::new(
                        "E:pebble-invalid-transition",
                        RefusalClass::Rejection,
                        format!(
                            "step {} Move ({} -> {}) requires src pebbled and dst unpebbled",
                            step.step_idx, step.node_id, dst_id
                        ),
                    ));
                }
                for &c in &dst.children {
                    if !pebbled.contains(&c) {
                        return Err(Refusal::new(
                            "E:pebble-invalid-transition",
                            RefusalClass::Rejection,
                            format!(
                                "step {} Move into {} requires child {} pebbled",
                                step.step_idx, dst_id, c
                            ),
                        ));
                    }
                }
                pebbled.remove(&step.node_id);
                current_qubits -= node.register_width;
                pebbled.insert(dst_id);
                current_qubits = current_qubits.checked_add(dst.register_width).ok_or_else(|| {
                    Refusal::new(
                        "E:pebble-budget-exceeded",
                        RefusalClass::Limit,
                        "pebble qubit counter overflow on Move",
                    )
                })?;
                compute_steps += 1;
            }
        }

        if current_qubits > peak_qubits {
            peak_qubits = current_qubits;
        }
        if current_qubits > req.max_pebble_qubits {
            return Err(Refusal::new(
                "E:pebble-budget-exceeded",
                RefusalClass::Limit,
                format!(
                    "step {} live pebble qubits {} exceeds max_pebble_qubits {}",
                    step.step_idx, current_qubits, req.max_pebble_qubits
                ),
            ));
        }
    }

    if !pebbled.contains(&req.root_node_id) {
        return Err(Refusal::new(
            "E:pebble-invalid-transition",
            RefusalClass::Rejection,
            format!("pebbling schedule exited without pebbling root_node_id {}", req.root_node_id),
        ));
    }

    let clean_exit = pebbled.len() == 1 && pebbled.contains(&req.root_node_id);
    if (req.under_coherent_control || req.under_adjoint) && !clean_exit {
        return Err(Refusal::new(
            "E:dirty-garbage-leak",
            RefusalClass::Rejection,
            format!(
                "coherent or adjoint pebbling schedule leaked {} intermediate pebbled node(s)",
                pebbled.len().saturating_sub(1)
            ),
        ));
    }

    Ok(PebblingValidationSummary {
        compute_steps,
        uncompute_steps,
        peak_pebble_qubits: peak_qubits,
        clean_exit,
        uses_midcircuit_mx,
    })
}

/// Verify provider output strictly agrees with the deterministic state-machine summary.
pub fn validate_pebbling_tree_contract(
    req: &PebblingTreeRequest,
    out: &PebblingTreeOutput,
) -> Result<(), Refusal> {
    let summary = validate_pebbling_request(req)?;
    if out.step_count != req.steps.len() as u64
        || out.compute_steps != summary.compute_steps
        || out.uncompute_steps != summary.uncompute_steps
        || out.peak_pebble_qubits != summary.peak_pebble_qubits
        || out.clean_exit != summary.clean_exit
    {
        return Err(Refusal::new(
            "E:pebble-invalid-transition",
            RefusalClass::Rejection,
            "PebblingTreeOutput counts disagree with validated state-machine summary",
        ));
    }
    if out.peak_pebble_qubits > out.disjoint_q {
        return Err(Refusal::new(
            "E:cost-qubit-invariant",
            RefusalClass::Limit,
            "PebblingTreeOutput requires peak_pebble_qubits <= disjoint_q",
        ));
    }
    out.cert.ty.validate()?;
    if out.cert.ty.cert.grade.rank() > req.claimed_assurance.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            "PebblingTreeSlot SubroutineCert grade exceeds requested assurance ceiling",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, ContextAlgebra, CostAlgebra, ErrorChannel,
        MetricBasisVec, PhaseVerifierKind, RegisterEncoding, RegisterPin, RegisterSig,
        SubroutineTy, WirePolarity,
    };

    struct MockPebblingTreeSlot;

    impl PebblingTreeSlot for MockPebblingTreeSlot {
        fn slot_id(&self) -> &'static str {
            "mock_pebbling_tree_slot"
        }

        fn evaluate_pebbling_tree(
            &self,
            req: &PebblingTreeRequest,
        ) -> Result<PebblingTreeOutput, Refusal> {
            let summary = validate_pebbling_request(req)?;
            let peak = summary.peak_pebble_qubits;
            let ty = SubroutineTy {
                domain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "tree_in".to_string(),
                        encoding: RegisterEncoding::Unsigned { width: peak },
                        width: peak,
                        polarity: WirePolarity::Input,
                    }],
                },
                codomain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "tree_root".to_string(),
                        encoding: RegisterEncoding::Unsigned { width: peak },
                        width: peak,
                        polarity: WirePolarity::Output,
                    }],
                },
                context: ContextAlgebra {
                    supports_coherent_control: !summary.uses_midcircuit_mx,
                    global_phase_exact: true,
                    supports_adjoint: !summary.uses_midcircuit_mx,
                    uses_midcircuit_mx: summary.uses_midcircuit_mx,
                    phase_verifier: if summary.uses_midcircuit_mx {
                        PhaseVerifierKind::Gf2Linear
                    } else {
                        PhaseVerifierKind::None
                    },
                },
                ancilla: AncillaDiscipline {
                    clean_peak: peak,
                    clean_disjoint: peak,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: if summary.uses_midcircuit_mx { peak } else { 0 },
                    restoration_verified: summary.clean_exit,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs: (req.steps.len() as u128) * 16,
                    toffoli_ccx: 0,
                    t_single: 0,
                    rotations: 0,
                    t_rot_num: "0".to_string(),
                    t_rot_den: "1".to_string(),
                    clifford_1q: 0,
                    clifford_2q: (req.steps.len() as u128) * 32,
                    meas_mx: if summary.uses_midcircuit_mx { 1 } else { 0 },
                    live_q: peak,
                    disjoint_q: peak,
                    forward_extent_q: peak,
                    c_post: "UNPRICED".to_string(),
                    bases: MetricBasisVec::exact_all_cpost_unpriced(),
                },
                cert: AssuranceCert {
                    grade: req.claimed_assurance,
                    ceiling: AssuranceGrade::S5,
                    used_fallback: false,
                    kernel_crate: "mock_pebbling_kernel".to_string(),
                    binding_sha256: "8".repeat(64),
                },
            };
            let out = PebblingTreeOutput {
                provider_id: "forshor/mock-pebbling-tree@1.0.0".to_string(),
                step_count: req.steps.len() as u64,
                compute_steps: summary.compute_steps,
                uncompute_steps: summary.uncompute_steps,
                peak_pebble_qubits: peak,
                disjoint_q: peak,
                clean_exit: summary.clean_exit,
                cert: SubroutineCert {
                    schema: crate::SUBROUTINE_CERT_SCHEMA.to_string(),
                    provider_id: "forshor/mock-pebbling-tree@1.0.0".to_string(),
                    implementation_rev: "mock_v1".to_string(),
                    variant: "bennett_tree".to_string(),
                    ty,
                    plan_sha256: "9".repeat(64),
                    notes: vec![],
                },
            };
            validate_pebbling_tree_contract(req, &out)?;
            Ok(out)
        }
    }

    fn clean_tree_req() -> PebblingTreeRequest {
        // Tree: leaves 0, 1 -> root 2. Clean Bennett schedule: P(0), P(1), P(2), U(1), U(0).
        PebblingTreeRequest {
            root_node_id: 2,
            nodes: vec![
                PebbleTreeNode {
                    node_id: 0,
                    children: vec![],
                    register_width: 64,
                    shave_borrow_depth: 1,
                },
                PebbleTreeNode {
                    node_id: 1,
                    children: vec![],
                    register_width: 64,
                    shave_borrow_depth: 1,
                },
                PebbleTreeNode {
                    node_id: 2,
                    children: vec![0, 1],
                    register_width: 128,
                    shave_borrow_depth: 2,
                },
            ],
            steps: vec![
                PebbleStepSpec {
                    step_idx: 0,
                    kind: PebbleMoveKind::Pebble,
                    node_id: 0,
                    dst_node_id: None,
                },
                PebbleStepSpec {
                    step_idx: 1,
                    kind: PebbleMoveKind::Pebble,
                    node_id: 1,
                    dst_node_id: None,
                },
                PebbleStepSpec {
                    step_idx: 2,
                    kind: PebbleMoveKind::Pebble,
                    node_id: 2,
                    dst_node_id: None,
                },
                PebbleStepSpec {
                    step_idx: 3,
                    kind: PebbleMoveKind::Unpebble,
                    node_id: 1,
                    dst_node_id: None,
                },
                PebbleStepSpec {
                    step_idx: 4,
                    kind: PebbleMoveKind::Unpebble,
                    node_id: 0,
                    dst_node_id: None,
                },
            ],
            max_pebble_qubits: 256,
            under_coherent_control: true,
            under_adjoint: false,
            allow_shave: true,
            max_shave_borrow_depth: 2,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn mock_pebbling_tree_slot_positive_and_negative_controls() {
        let slot: &dyn PebblingTreeSlot = &MockPebblingTreeSlot;
        assert_eq!(slot.slot_id(), "mock_pebbling_tree_slot");

        // Positive: clean Bennett tree + valid shave depth
        let ok = clean_tree_req();
        let out = slot.evaluate_pebbling_tree(&ok).unwrap();
        assert_eq!(out.peak_pebble_qubits, 256);
        assert_eq!(out.compute_steps, 3);
        assert_eq!(out.uncompute_steps, 2);
        assert!(out.clean_exit);

        // Negative: uncovered shave depth refused
        let mut bad_shave = clean_tree_req();
        bad_shave.max_shave_borrow_depth = 1;
        assert_eq!(
            slot.evaluate_pebbling_tree(&bad_shave).unwrap_err().code,
            "E:uncovered-shave"
        );

        // Negative: FastUnpebble under coherent control refused
        let mut bad_fu = clean_tree_req();
        bad_fu.steps[3].kind = PebbleMoveKind::FastUnpebble;
        assert_eq!(
            slot.evaluate_pebbling_tree(&bad_fu).unwrap_err().code,
            "E:measure-under-control"
        );

        // Negative: pebbling budget exceeded refused
        let mut over_budget = clean_tree_req();
        over_budget.max_pebble_qubits = 200;
        assert_eq!(
            slot.evaluate_pebbling_tree(&over_budget).unwrap_err().code,
            "E:pebble-budget-exceeded"
        );

        // Negative: invalid transition (pebbling root before children) refused
        let mut bad_order = clean_tree_req();
        bad_order.steps[0].node_id = 2;
        assert_eq!(
            slot.evaluate_pebbling_tree(&bad_order).unwrap_err().code,
            "E:pebble-invalid-transition"
        );

        // Negative: leaked intermediate pebble under coherent control refused
        let mut leak = clean_tree_req();
        leak.steps.pop(); // leaves leaf 0 pebbled on exit!
        assert_eq!(
            slot.evaluate_pebbling_tree(&leak).unwrap_err().code,
            "E:dirty-garbage-leak"
        );
    }
}
