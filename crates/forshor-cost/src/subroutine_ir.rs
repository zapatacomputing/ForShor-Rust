//! Gate-level [`SubroutineIrV2`] emitter generated from a [`DesignTree`].
//!
//! `SubroutineIrV2` is an OUTPUT only: [`emit_subroutine_ir_v2`] walks the same
//! [`DesignTree`] that `design_fold` prices and asks each leaf node's registered
//! [`SubroutineIrEmit`] provider for its gate-level ops, wrapping interior
//! connectors (`Seq`, `Ctrl`, `Adj`, `Repeat`, `Par`, `TreeNode`, `WindowStep`,
//! `Module`, `Overlay`) in their matching structural ops. Nothing is ever priced
//! from [`SubroutineIrV2`].
//!
//! All arithmetic uses `checked_*` and maps overflow to `E:cost-overflow`
//! (`RefusalClass::Limit`).
#![forbid(unsafe_code)]

use forshor_components::SubroutineIrEmit;
use forshor_schema::design_tree::{Connector, DesignTree, Node, Tree};
use forshor_schema::{IrOp, OrderFindingGeometry, Refusal, RefusalClass, SubroutineIrV2};

fn cost_overflow(what: &str) -> Refusal {
    Refusal::new(
        "E:cost-overflow",
        RefusalClass::Limit,
        format!("{what} overflow in SubroutineIr v2 emission"),
    )
}

/// Emit a [`SubroutineIrV2`] by walking `tree` and querying `emitters` at every leaf [`Node`].
pub fn emit_subroutine_ir_v2(
    tree: &DesignTree,
    emitters: &dyn Fn(&str) -> Option<&dyn SubroutineIrEmit>,
) -> Result<SubroutineIrV2, Refusal> {
    tree.validate()?;
    let geom = match &tree.geometry {
        Some(g) => *g,
        None => OrderFindingGeometry::for_n(2048).map_err(|e| {
            Refusal::new(
                e.code(),
                RefusalClass::Limit,
                "default geometry construction failed",
            )
        })?,
    };
    let ops = emit_tree(&tree.root, emitters, &geom, false, 0)?;
    SubroutineIrV2::build(ops)
}

fn emit_tree(
    t: &Tree,
    emitters: &dyn Fn(&str) -> Option<&dyn SubroutineIrEmit>,
    geom: &OrderFindingGeometry,
    in_ctrl: bool,
    depth: usize,
) -> Result<Vec<IrOp>, Refusal> {
    let next_depth = depth.checked_add(1).ok_or_else(|| cost_overflow("tree depth"))?;
    match t {
        Tree::Node(node) => {
            if in_ctrl && !node.coherent {
                return Err(Refusal::new(
                    "E:measure-under-control",
                    RefusalClass::Rejection,
                    format!("incoherent node `{}` cannot sit under coherent control", node.provider),
                ));
            }
            let emitter = emitters(&node.provider).ok_or_else(|| {
                Refusal::new(
                    "provider_unknown",
                    RefusalClass::Stop,
                    format!("no SubroutineIrEmit registered for provider `{}`", node.provider),
                )
            })?;
            let mut ops = emitter.emit_v2(node, geom)?;
            if in_ctrl {
                for op in &mut ops {
                    mark_under_ctrl(op)?;
                }
            }
            Ok(ops)
        }
        Tree::Conn { conn, children } => match conn {
            Connector::Seq => {
                let mut out = Vec::new();
                for ch in children {
                    let sub = emit_tree(ch, emitters, geom, in_ctrl, next_depth)?;
                    out.extend(sub);
                }
                Ok(vec![IrOp::Seq { ops: out }])
            }
            Connector::Ctrl { controls } => {
                let mut out = Vec::new();
                for ch in children {
                    let sub = emit_tree(ch, emitters, geom, true, next_depth)?;
                    out.extend(sub);
                }
                Ok(vec![IrOp::Ctrl {
                    controls: *controls,
                    ops: out,
                }])
            }
            Connector::Adj => {
                let mut out = Vec::new();
                for ch in children.iter().rev() {
                    let mut sub = emit_tree(ch, emitters, geom, in_ctrl, next_depth)?;
                    sub.reverse();
                    out.extend(sub);
                }
                Ok(vec![IrOp::Adj { ops: out }])
            }
            Connector::Repeat { count } => {
                if *count == 0 {
                    return Err(Refusal::new(
                        "design_tree_repeat_zero",
                        RefusalClass::Rejection,
                        "repeat_count must be >= 1",
                    ));
                }
                let mut out = Vec::new();
                for ch in children {
                    let sub = emit_tree(ch, emitters, geom, in_ctrl, next_depth)?;
                    out.extend(sub);
                }
                Ok(vec![IrOp::Repeat {
                    repeat_count: *count,
                    ops: out,
                }])
            }
            Connector::Par => {
                let mut branches = Vec::with_capacity(children.len());
                for ch in children {
                    branches.push(emit_tree(ch, emitters, geom, in_ctrl, next_depth)?);
                }
                Ok(vec![IrOp::Par { branches }])
            }
            Connector::TreeNode { arity, frame } => {
                let mut ch_ops = Vec::with_capacity(children.len());
                for ch in children {
                    ch_ops.push(emit_tree(ch, emitters, geom, in_ctrl, next_depth)?);
                }
                Ok(vec![IrOp::TreeNode {
                    arity: *arity,
                    frame: *frame,
                    children: ch_ops,
                }])
            }
            Connector::WindowStep { windows } => {
                let mut out = Vec::new();
                for ch in children {
                    let sub = emit_tree(ch, emitters, geom, in_ctrl, next_depth)?;
                    out.extend(sub);
                }
                Ok(vec![IrOp::WindowStep {
                    windows: *windows,
                    ops: out,
                }])
            }
            Connector::Module { slot } => {
                let mut out = Vec::new();
                for ch in children {
                    let sub = emit_tree(ch, emitters, geom, in_ctrl, next_depth)?;
                    out.extend(sub);
                }
                Ok(vec![IrOp::Module {
                    slot: slot.clone(),
                    ops: out,
                }])
            }
            Connector::Overlay { scope, form } => {
                let mut out = Vec::new();
                for ch in children {
                    let sub = emit_tree(ch, emitters, geom, in_ctrl, next_depth)?;
                    out.extend(sub);
                }
                Ok(vec![IrOp::Overlay {
                    scope: scope.clone(),
                    form: form.clone(),
                    ops: out,
                }])
            }
        },
    }
}

fn mark_under_ctrl(op: &mut IrOp) -> Result<(), Refusal> {
    match op {
        IrOp::AndPair {
            count,
            under_coherent_control,
            ..
        }
        | IrOp::Measure {
            count,
            under_coherent_control,
            ..
        } => {
            *under_coherent_control = true;
            if *count > 0 {
                return Err(Refusal::new(
                    "E:measure-under-control",
                    RefusalClass::Rejection,
                    "measurement or AndPair operation cannot execute under coherent control",
                ));
            }
            Ok(())
        }
        IrOp::Toffoli { controls, .. } => {
            *controls = controls.checked_add(1).ok_or_else(|| cost_overflow("controls"))?;
            Ok(())
        }
        IrOp::Seq { ops }
        | IrOp::Ctrl { ops, .. }
        | IrOp::Adj { ops }
        | IrOp::Repeat { ops, .. }
        | IrOp::WindowStep { ops, .. }
        | IrOp::Module { ops, .. }
        | IrOp::Overlay { ops, .. }
        | IrOp::OrderedTwoCtrl { ops, .. } => {
            for child in ops {
                mark_under_ctrl(child)?;
            }
            Ok(())
        }
        IrOp::Par { branches } => {
            for b in branches {
                for child in b {
                    mark_under_ctrl(child)?;
                }
            }
            Ok(())
        }
        IrOp::TreeNode { children, .. } => {
            for ch in children {
                for child in ch {
                    mark_under_ctrl(child)?;
                }
            }
            Ok(())
        }
        IrOp::Rotation { .. } | IrOp::Workspace { .. } => Ok(()),
    }
}

/// Default structural [`SubroutineIrEmit`] covering all standard `DesignTree` leaf providers
/// (`pp.signed_leaf`, `adder.template`, `negate.template`, `pp.operands`, `full.part`,
/// `full.registers`, `full.workspace`, `full.iqft_workspace`, `legacy.*`, `windowed.*`, `ip_modmul.*`).
pub struct DefaultSubroutineIrEmitter;

impl SubroutineIrEmit for DefaultSubroutineIrEmitter {
    fn emit_v2(
        &self,
        node: &Node,
        geom: &OrderFindingGeometry,
    ) -> Result<Vec<IrOp>, Refusal> {
        let p = node.provider.as_str();
        match p {
            "pp.signed_leaf" => {
                let widths: Vec<u32> = node
                    .params
                    .get("widths")
                    .and_then(|v| v.as_array())
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "pp.signed_leaf missing widths",
                        )
                    })?
                    .iter()
                    .map(|x| {
                        x.as_u64()
                            .and_then(|w| u32::try_from(w).ok())
                            .filter(|&w| w > 0)
                            .ok_or_else(|| {
                                Refusal::new(
                                    "E:subroutine-ir-invalid",
                                    RefusalClass::Rejection,
                                    "pp.signed_leaf invalid width",
                                )
                            })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let (tof, ands, rot, need) = match widths.as_slice() {
                    [wx, wz] => {
                        let wx64 = u64::from(*wx);
                        let wz64 = u64::from(*wz);
                        let mx = wx64.max(wz64);
                        // 2 * (2 * wx * wz - max(wx, wz))
                        let prod = wx64
                            .checked_mul(wz64)
                            .and_then(|p| p.checked_mul(2))
                            .and_then(|p| p.checked_sub(mx))
                            .and_then(|p| p.checked_mul(2))
                            .ok_or_else(|| cost_overflow("leaf_tariff_rect toffoli"))?;
                        // 4 * (wx + wz) - 4
                        let fold = wx64
                            .checked_add(wz64)
                            .and_then(|s| s.checked_mul(4))
                            .and_then(|s| s.checked_sub(4))
                            .ok_or_else(|| cost_overflow("leaf_tariff_rect ands"))?;
                        let r = wx64
                            .checked_add(wz64)
                            .ok_or_else(|| cost_overflow("leaf_tariff_rect rot"))?;
                        let q = tariffs::leaf_need(*wx, *wz, false);
                        (prod, fold, r, q)
                    }
                    [wx, wy, wz] => {
                        let wx64 = u64::from(*wx);
                        let wy64 = u64::from(*wy);
                        let wz64 = u64::from(*wz);
                        let xy = wx64
                            .checked_add(wy64)
                            .ok_or_else(|| cost_overflow("ptp xy"))?;
                        let p1 = wx64
                            .checked_mul(wy64)
                            .and_then(|p| p.checked_mul(2))
                            .and_then(|p| p.checked_sub(wx64.max(wy64)))
                            .ok_or_else(|| cost_overflow("ptp p1"))?;
                        let p2 = xy
                            .checked_mul(wz64)
                            .and_then(|p| p.checked_mul(2))
                            .and_then(|p| p.checked_sub(xy.max(wz64)))
                            .ok_or_else(|| cost_overflow("ptp p2"))?;
                        let prod = p1
                            .checked_add(p2)
                            .and_then(|p| p.checked_mul(2))
                            .ok_or_else(|| cost_overflow("ptp prod"))?;
                        let f_x = wx64.checked_mul(2).and_then(|v| v.checked_sub(1)).ok_or_else(|| cost_overflow("ptp fx"))?;
                        let f_y = wy64.checked_mul(2).and_then(|v| v.checked_sub(1)).ok_or_else(|| cost_overflow("ptp fy"))?;
                        let f_z = wz64.checked_mul(2).and_then(|v| v.checked_sub(1)).ok_or_else(|| cost_overflow("ptp fz"))?;
                        let f_xy = xy.checked_mul(2).and_then(|v| v.checked_sub(1)).ok_or_else(|| cost_overflow("ptp fxy"))?;
                        let fold = f_x
                            .checked_add(f_y)
                            .and_then(|s| s.checked_add(f_z))
                            .and_then(|s| s.checked_add(f_xy))
                            .and_then(|s| s.checked_mul(2))
                            .ok_or_else(|| cost_overflow("ptp fold"))?;
                        let r = xy
                            .checked_add(wz64)
                            .and_then(|s| s.checked_sub(2))
                            .ok_or_else(|| cost_overflow("ptp rot"))?;
                        let q = tariffs::triple_leaf_need(*wx, *wy, *wz, false);
                        (prod, fold, r, q)
                    }
                    _ => {
                        return Err(Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "pp.signed_leaf requires 2 or 3 widths",
                        ))
                    }
                };
                let w_max = u64::from(widths.iter().copied().max().unwrap_or(1));
                let mut ops = vec![IrOp::Workspace {
                    live_q: need,
                    peak_q: need,
                }];
                if tof > 0 {
                    ops.push(IrOp::Toffoli {
                        width_bits: w_max,
                        count: tof,
                        controls: 2,
                    });
                }
                if ands > 0 {
                    ops.push(IrOp::AndPair {
                        width_bits: w_max,
                        count: ands,
                        under_coherent_control: false,
                    });
                }
                if rot > 0 {
                    ops.push(IrOp::Rotation {
                        width_bits: w_max,
                        count: rot,
                        group: "ross_selinger".to_string(),
                    });
                }
                Ok(ops)
            }
            "adder.template" => {
                let w = node
                    .params
                    .get("width")
                    .and_then(|v| v.as_u64())
                    .filter(|&w| w > 0)
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "adder.template missing width",
                        )
                    })?;
                let w32 = u32::try_from(w).map_err(|_| {
                    Refusal::new("E:op-width", RefusalClass::Limit, "adder width exceeds u32")
                })?;
                let shift = node
                    .params
                    .get("shift")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(0);
                let shift32 = u32::try_from(shift).map_err(|_| {
                    Refusal::new("E:op-width", RefusalClass::Limit, "adder shift exceeds u32")
                })?;
                let sliced = node.params.get("sliced").and_then(|v| v.as_bool()).unwrap_or(false);
                let gidney = node.params.get("gidney").and_then(|v| v.as_bool()).unwrap_or(false);
                let (units, ancilla) = tariffs::add_circuit(w32, shift32, sliced, gidney);
                let mut ops = vec![IrOp::Workspace {
                    live_q: ancilla,
                    peak_q: ancilla,
                }];
                if units > 0 {
                    if gidney {
                        ops.push(IrOp::AndPair {
                            width_bits: w,
                            count: units,
                            under_coherent_control: false,
                        });
                    } else {
                        ops.push(IrOp::Toffoli {
                            width_bits: w,
                            count: units,
                            controls: 2,
                        });
                    }
                }
                Ok(ops)
            }
            "negate.template" => {
                let w = node
                    .params
                    .get("width")
                    .and_then(|v| v.as_u64())
                    .filter(|&w| w > 0)
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "negate.template missing width",
                        )
                    })?;
                let w32 = u32::try_from(w).map_err(|_| {
                    Refusal::new("E:op-width", RefusalClass::Limit, "negate width exceeds u32")
                })?;
                let scratch = node.params.get("scratch").and_then(|v| v.as_bool()).unwrap_or(false);
                let tof = tariffs::negation(w32, scratch);
                let held = if scratch {
                    w.checked_add(1).ok_or_else(|| cost_overflow("negate held"))?
                } else {
                    1
                };
                let mut ops = vec![IrOp::Workspace {
                    live_q: held,
                    peak_q: held,
                }];
                if tof > 0 {
                    ops.push(IrOp::Toffoli {
                        width_bits: w,
                        count: tof,
                        controls: 2,
                    });
                }
                Ok(ops)
            }
            "pp.operands" => {
                let widths = node
                    .params
                    .get("widths")
                    .and_then(|v| v.as_array())
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "pp.operands missing widths",
                        )
                    })?;
                let mut q = 0u64;
                for v in widths {
                    let w = v.as_u64().filter(|&w| w > 0).ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "pp.operands invalid width",
                        )
                    })?;
                    q = q.checked_add(w).ok_or_else(|| cost_overflow("operands width"))?;
                }
                Ok(vec![IrOp::Workspace {
                    live_q: q,
                    peak_q: q,
                }])
            }
            "full.part" => {
                let base_t = node
                    .params
                    .get("base_t")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "full.part missing base_t",
                        )
                    })?;
                let rotations = node
                    .params
                    .get("rotations")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "full.part missing rotations",
                        )
                    })?;
                let w = u64::from(geom.n.max(1));
                let mut ops = vec![IrOp::Workspace {
                    live_q: 0,
                    peak_q: 0,
                }];
                if base_t / 4 > 0 {
                    ops.push(IrOp::Toffoli {
                        width_bits: w,
                        count: base_t / 4,
                        controls: 2,
                    });
                }
                if rotations > 0 {
                    ops.push(IrOp::Rotation {
                        width_bits: w,
                        count: rotations,
                        group: "ross_selinger".to_string(),
                    });
                }
                Ok(ops)
            }
            "full.registers" => {
                let q = node
                    .params
                    .get("qubits")
                    .or_else(|| node.params.get("width"))
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "full.registers missing qubits",
                        )
                    })?;
                Ok(vec![IrOp::Workspace {
                    live_q: q,
                    peak_q: q,
                }])
            }
            "full.workspace" | "full.iqft_workspace" => {
                let q = node
                    .params
                    .get("qubits")
                    .or_else(|| node.params.get("width"))
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        Refusal::new(
                            "E:subroutine-ir-invalid",
                            RefusalClass::Rejection,
                            "workspace node missing qubits",
                        )
                    })?;
                Ok(vec![IrOp::Workspace {
                    live_q: 0,
                    peak_q: q,
                }])
            }
            _ => {
                // Generic node fallback for legacy.*, windowed.*, ip_modmul.* or test nodes carrying
                // explicit `qubits`/`live_q`/`peak_q`, `toffoli`/`base_t`, `and`, `rotations`.
                let live_q = node
                    .params
                    .get("live_q")
                    .and_then(|v| v.as_u64())
                    .or_else(|| {
                        if node.params.get("resident") == Some(&serde_json::Value::Bool(true)) {
                            node.params.get("qubits").and_then(|v| v.as_u64())
                        } else {
                            None
                        }
                    })
                    .unwrap_or(0);
                let peak_q = node
                    .params
                    .get("peak_q")
                    .or_else(|| node.params.get("qubits"))
                    .and_then(|v| v.as_u64())
                    .unwrap_or(live_q);
                let tof = node
                    .params
                    .get("toffoli")
                    .and_then(|v| v.as_u64())
                    .or_else(|| node.params.get("base_t").and_then(|v| v.as_u64()).map(|b| b / 4))
                    .unwrap_or(0);
                let ands = node.params.get("and").and_then(|v| v.as_u64()).unwrap_or(0);
                let rot = node.params.get("rotations").and_then(|v| v.as_u64()).unwrap_or(0);
                let w = node
                    .params
                    .get("width")
                    .and_then(|v| v.as_u64())
                    .unwrap_or_else(|| u64::from(geom.n.max(1)));
                let mut ops = vec![IrOp::Workspace { live_q, peak_q }];
                if tof > 0 {
                    ops.push(IrOp::Toffoli {
                        width_bits: w,
                        count: tof,
                        controls: 2,
                    });
                }
                if ands > 0 {
                    ops.push(IrOp::AndPair {
                        width_bits: w,
                        count: ands,
                        under_coherent_control: false,
                    });
                }
                if rot > 0 {
                    ops.push(IrOp::Rotation {
                        width_bits: w,
                        count: rot,
                        group: "ross_selinger".to_string(),
                    });
                }
                Ok(ops)
            }
        }
    }
}

#[cfg(test)]
#[path = "subroutine_ir_v2_tests.rs"]
mod subroutine_ir_v2_tests;
