//! Decoding a hierarchical 6-combinator [`CompPlanIR`] into a [`DesignTree`],
//! and pricing its combinator tree through [`crate::design::price_census`].
//!
//! Each [`CompNode::Leaf`] becomes a `comp_plan.leaf` node carrying the leaf's
//! concrete counts (evaluated from `sym_cost` in `ir.env` after substituting
//! leaf-local `params`), its live and disjoint qubit widths, and its controlled
//! attestation (`controlled_t_delta`, `pre_controlled`).
//!
//! The combinators map directly to [`Connector`]:
//!   * `Seq` → [`Connector::Seq`]
//!   * `Par` → [`Connector::Par`]
//!   * `Repeat` → [`Connector::Repeat`] (doubled when `pebble` is set, with the
//!     pebble workspace carried beside the body)
//!   * `Ctrl` → [`Connector::Ctrl`] (with fan-in AND pairs and control wires
//!     carried in the controlled subtree)
//!   * `Adj` → [`Connector::Adj`]
//!
//! Because `comp_plan` parallel branches sum their qubit widths (`fold_par_subs`),
//! the `comp_plan.leaf` provider sets `live = peak` in the live pass and the
//! disjoint pass so the parallel connector law (`max(pa + lb, pb + la)`)
//! evaluates to the exact sum.

use std::collections::BTreeMap;

use forshor_components::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry};
use forshor_schema::comp_plan::PebbleSpec;
use forshor_schema::design_tree::{
    Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA,
};
use forshor_schema::rational::Rational;
use forshor_schema::{CompNode, CompPlanIR, Refusal, RefusalClass, SymExpr, COMP_PLAN_SCHEMA};
use num_bigint::BigUint;
use serde_json::{json, Value};

use crate::design::{price_census, Census};

/// Provider id for a `CompPlanIR` leaf node.
pub const COMP_PLAN_LEAF: &str = "comp_plan.leaf";
/// Provider id for a `CompPlanIR` pebble or control-wire frame node.
pub const COMP_PLAN_FRAME: &str = "comp_plan.frame";

fn overflow_err(msg: impl Into<String>) -> Refusal {
    Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, msg)
}

fn substitute_sym_expr(expr: &SymExpr, params: &BTreeMap<String, i64>) -> SymExpr {
    if params.is_empty() {
        return expr.clone();
    }
    match expr {
        SymExpr::Const { value } => SymExpr::Const { value: *value },
        SymExpr::Var { name } => match params.get(name) {
            Some(&v) => SymExpr::Const { value: v },
            None => SymExpr::Var { name: name.clone() },
        },
        SymExpr::Add { lhs, rhs } => SymExpr::add(
            substitute_sym_expr(lhs, params),
            substitute_sym_expr(rhs, params),
        ),
        SymExpr::Sub { lhs, rhs } => SymExpr::Sub {
            lhs: Box::new(substitute_sym_expr(lhs, params)),
            rhs: Box::new(substitute_sym_expr(rhs, params)),
        },
        SymExpr::Mul { lhs, rhs } => SymExpr::mul(
            substitute_sym_expr(lhs, params),
            substitute_sym_expr(rhs, params),
        ),
        SymExpr::Pow2 { exp } => SymExpr::Pow2 {
            exp: Box::new(substitute_sym_expr(exp, params)),
        },
        SymExpr::CeilDiv { num, den } => SymExpr::CeilDiv {
            num: Box::new(substitute_sym_expr(num, params)),
            den: Box::new(substitute_sym_expr(den, params)),
        },
        SymExpr::FloorDiv { num, den } => SymExpr::FloorDiv {
            num: Box::new(substitute_sym_expr(num, params)),
            den: Box::new(substitute_sym_expr(den, params)),
        },
        SymExpr::Max { lhs, rhs } => SymExpr::max(
            substitute_sym_expr(lhs, params),
            substitute_sym_expr(rhs, params),
        ),
        SymExpr::BinomialGe2 { n } => SymExpr::BinomialGe2 {
            n: Box::new(substitute_sym_expr(n, params)),
        },
    }
}

fn eval_u64(expr: &SymExpr, env: &BTreeMap<String, i64>, what: &str) -> Result<u64, Refusal> {
    let v = expr.eval_u128(env)?;
    u64::try_from(v).map_err(|_| overflow_err(format!("{what} exceeds u64::MAX")))
}

fn frame_node(
    and_pairs: u64,
    live_q: u64,
    disjoint_q: u64,
    clean_peak: u64,
    clean_disjoint: u64,
) -> Tree {
    let params = BTreeMap::from([
        ("and_pairs".to_owned(), json!(and_pairs)),
        ("live_q".to_owned(), json!(live_q)),
        ("disjoint_q".to_owned(), json!(disjoint_q)),
        ("clean_peak".to_owned(), json!(clean_peak)),
        ("clean_disjoint".to_owned(), json!(clean_disjoint)),
    ]);
    Tree::Node(Node {
        provider: COMP_PLAN_FRAME.to_owned(),
        params,
        coherent: true,
        adjointable: true,
    })
}

fn decode_node(
    node: &CompNode,
    env: &BTreeMap<String, i64>,
    depth: usize,
    in_ctrl: bool,
) -> Result<(Tree, bool), Refusal> {
    if depth > 64 {
        return Err(Refusal::new(
            "E:comp-plan-depth",
            RefusalClass::Limit,
            "CompNode nesting depth exceeds 64",
        ));
    }
    match node {
        CompNode::Leaf {
            id,
            provider_id,
            variant,
            params,
            ty,
            sym_cost,
            controlled_t_delta,
            pre_controlled,
            rotation_gate,
            ..
        } => {
            if id.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-id",
                    RefusalClass::Rejection,
                    "CompNode id must be non-empty",
                ));
            }
            if provider_id.is_empty() || variant.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-leaf-meta",
                    RefusalClass::Rejection,
                    format!("leaf {id:?} requires non-empty provider_id and variant"),
                ));
            }
            let ands = substitute_sym_expr(&sym_cost.ands, params).eval_u128(env)?;
            let toff = substitute_sym_expr(&sym_cost.toffoli, params).eval_u128(env)?;
            let mut rots = substitute_sym_expr(&sym_cost.rotations, params).eval_u128(env)?;
            let live_q = eval_u64(&substitute_sym_expr(&sym_cost.live_q, params), env, "live_q")?;
            let disjoint_q = eval_u64(
                &substitute_sym_expr(&sym_cost.disjoint_q, params),
                env,
                "disjoint_q",
            )?;
            let c1 = match &sym_cost.clifford_1q {
                Some(e) => substitute_sym_expr(e, params).eval_u128(env)?,
                None => ty.cost.clifford_1q,
            };
            let mut c2 = match &sym_cost.clifford_2q {
                Some(e) => substitute_sym_expr(e, params).eval_u128(env)?,
                None => ty.cost.clifford_2q,
            };
            if in_ctrl && !*pre_controlled && rots > 0 {
                let kind = match rotation_gate {
                    forshor_schema::RotationGate::Rz => {
                        forshor_schema::rotation_pricing::ControlledKind::Rz
                    }
                    forshor_schema::RotationGate::Phase => {
                        forshor_schema::rotation_pricing::ControlledKind::Phase
                    }
                };
                let cr = forshor_schema::rotation_pricing::controlled_rotation(kind, rots)?;
                rots = cr.words;
                c2 = c2
                    .checked_add(cr.cnots)
                    .ok_or_else(|| overflow_err("ctrl clifford_2q overflow"))?;
            }
            let mx = match &sym_cost.meas_mx {
                Some(e) => substitute_sym_expr(e, params).eval_u128(env)?,
                None => ty.cost.meas_mx,
            };
            let coherent = !ty.context.uses_midcircuit_mx
                && ty.context.supports_coherent_control
                && ty.context.global_phase_exact;
            let adjointable = !ty.context.uses_midcircuit_mx && ty.context.supports_adjoint;
            let mut node_params = BTreeMap::from([
                ("id".to_owned(), json!(id)),
                ("provider_id".to_owned(), json!(provider_id)),
                ("variant".to_owned(), json!(variant)),
                ("and_pairs".to_owned(), json!(ands.to_string())),
                ("toffoli_ccx".to_owned(), json!(toff.to_string())),
                ("t_single".to_owned(), json!(ty.cost.t_single.to_string())),
                ("rotations".to_owned(), json!(rots.to_string())),
                ("clifford_1q".to_owned(), json!(c1.to_string())),
                ("clifford_2q".to_owned(), json!(c2.to_string())),
                ("meas_mx".to_owned(), json!(mx.to_string())),
                ("live_q".to_owned(), json!(live_q)),
                ("disjoint_q".to_owned(), json!(disjoint_q)),
                (
                    "forward_extent_q".to_owned(),
                    json!(ty.cost.forward_extent_q),
                ),
                ("clean_peak".to_owned(), json!(ty.ancilla.clean_peak)),
                (
                    "clean_disjoint".to_owned(),
                    json!(ty.ancilla.clean_disjoint),
                ),
                ("pre_controlled".to_owned(), json!(*pre_controlled)),
            ]);
            if let Some(d) = controlled_t_delta {
                node_params.insert("controlled_t_delta".to_owned(), json!(*d));
            }
            Ok((
                Tree::Node(Node {
                    provider: COMP_PLAN_LEAF.to_owned(),
                    params: node_params,
                    coherent,
                    adjointable,
                }),
                false,
            ))
        }
        CompNode::Seq { id, children } => {
            if id.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-id",
                    RefusalClass::Rejection,
                    "CompNode id must be non-empty",
                ));
            }
            if children.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-seq",
                    RefusalClass::Rejection,
                    format!("Seq {id:?} must have at least 1 child"),
                ));
            }
            let mut kids = Vec::with_capacity(children.len());
            let mut all_ctrl = true;
            for ch in children {
                let (t, c) = decode_node(ch, env, depth + 1, in_ctrl)?;
                all_ctrl &= c;
                kids.push(t);
            }
            Ok((
                Tree::Conn {
                    conn: Connector::Seq,
                    children: kids,
                },
                all_ctrl,
            ))
        }
        CompNode::Par { id, children } => {
            if id.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-id",
                    RefusalClass::Rejection,
                    "CompNode id must be non-empty",
                ));
            }
            if children.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-par",
                    RefusalClass::Rejection,
                    format!("Par {id:?} must have at least 1 child"),
                ));
            }
            let mut kids = Vec::with_capacity(children.len());
            let mut all_ctrl = true;
            for ch in children {
                let (t, c) = decode_node(ch, env, depth + 1, in_ctrl)?;
                all_ctrl &= c;
                kids.push(t);
            }
            Ok((
                Tree::Conn {
                    conn: Connector::Par,
                    children: kids,
                },
                all_ctrl,
            ))
        }
        CompNode::Repeat {
            id,
            count,
            pebble,
            body,
        } => {
            if id.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-id",
                    RefusalClass::Rejection,
                    "CompNode id must be non-empty",
                ));
            }
            let k_u128 = count.eval_u128(env)?;
            if k_u128 == 0 || k_u128 > u128::from(u64::MAX) {
                return Err(Refusal::new(
                    "E:comp-plan-repeat-count",
                    RefusalClass::Rejection,
                    format!("Repeat {id:?} count {k_u128} must be in 1..=u64::MAX"),
                ));
            }
            let k_u64 = k_u128 as u64;
            let (inner, already_ctrl) = decode_node(body, env, depth + 1, in_ctrl)?;
            let (mult, extra_ws) = resolve_pebble(id, k_u64, pebble)?;
            let rep = Tree::Conn {
                conn: Connector::Repeat { count: mult },
                children: vec![inner],
            };
            let tree = if extra_ws > 0 {
                Tree::Conn {
                    conn: Connector::Par,
                    children: vec![
                        rep,
                        frame_node(0, extra_ws, extra_ws, extra_ws, extra_ws),
                    ],
                }
            } else {
                rep
            };
            Ok((tree, already_ctrl))
        }
        CompNode::Ctrl { id, controls, body } => {
            if id.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-id",
                    RefusalClass::Rejection,
                    "CompNode id must be non-empty",
                ));
            }
            if controls.is_empty() || controls.len() > usize::from(u16::MAX) {
                return Err(Refusal::new(
                    "E:ctrl-empty",
                    RefusalClass::Rejection,
                    format!("Ctrl {id:?} must declare at least 1 control pin"),
                ));
            }
            let (inner, already_ctrl) = decode_node(body, env, depth + 1, true)?;
            let k = controls.len() as u64;
            let fanin = if already_ctrl { k } else { k.saturating_sub(1) };
            let extra_q = k.checked_add(fanin).ok_or_else(|| overflow_err("ctrl qubit overflow"))?;
            let ctrl_conn = Tree::Conn {
                conn: Connector::Ctrl {
                    controls: controls.len() as u32,
                },
                children: vec![inner],
            };
            let tree = if extra_q > 0 || fanin > 0 {
                Tree::Conn {
                    conn: Connector::Par,
                    children: vec![ctrl_conn, frame_node(fanin, extra_q, extra_q, fanin, fanin)],
                }
            } else {
                ctrl_conn
            };
            Ok((tree, true))
        }
        CompNode::Adj { id, body } => {
            if id.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-id",
                    RefusalClass::Rejection,
                    "CompNode id must be non-empty",
                ));
            }
            let (inner, already_ctrl) = decode_node(body, env, depth + 1, in_ctrl)?;
            Ok((
                Tree::Conn {
                    conn: Connector::Adj,
                    children: vec![inner],
                },
                already_ctrl,
            ))
        }
    }
}

fn resolve_pebble(
    id: &str,
    k_u64: u64,
    pebble: &Option<PebbleSpec>,
) -> Result<(u64, u64), Refusal> {
    if let Some(peb) = pebble {
        if peb.steps == 0 || !peb.roundtrip_uncompute {
            return Err(Refusal::new(
                "E:pebble-uncompute-required",
                RefusalClass::Rejection,
                format!("Repeat {id:?} pebbling requires steps >= 1 and roundtrip_uncompute == true"),
            ));
        }
        if peb.workspace_q > (i64::MAX as u64) {
            return Err(overflow_err(format!(
                "Repeat {id:?} pebble workspace_q exceeds i64::MAX"
            )));
        }
        let m = k_u64
            .checked_mul(2)
            .ok_or_else(|| overflow_err("pebble repeat overflow"))?;
        Ok((m, peb.workspace_q))
    } else {
        Ok((k_u64, 0))
    }
}

/// Decodes a [`CompPlanIR`] into its [`DesignTree`].
pub fn decode_comp_plan(ir: &CompPlanIR) -> Result<DesignTree, Refusal> {
    if ir.schema != COMP_PLAN_SCHEMA {
        return Err(Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            format!("schema must be {COMP_PLAN_SCHEMA:?}"),
        ));
    }
    let (root, _) = decode_node(&ir.root, &ir.env, 0, false)?;
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_owned(),
        geometry: None,
        root,
    };
    tree.validate()?;
    Ok(tree)
}

/// Folded totals of a [`CompPlanIR`] from one [`price_census`] pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedCompPlan {
    pub and_pairs: u128,
    pub toffoli_ccx: u128,
    pub t_single: u128,
    pub rotations: u128,
    pub clifford_1q: u128,
    pub clifford_2q: u128,
    pub meas_mx: u128,
    pub live_q: u64,
    pub clean_disjoint: u64,
}

fn u128_param(node: &Node, key: &str) -> Result<u128, Refusal> {
    match node.params.get(key) {
        Some(Value::Number(n)) => n
            .as_u64()
            .map(u128::from)
            .ok_or_else(|| overflow_err(format!("invalid {key}"))),
        Some(Value::String(s)) => s
            .parse::<u128>()
            .map_err(|_| overflow_err(format!("invalid {key}"))),
        None => Ok(0),
        _ => Err(overflow_err(format!("invalid {key}"))),
    }
}

fn u64_param(node: &Node, key: &str) -> Result<u64, Refusal> {
    let v = u128_param(node, key)?;
    u64::try_from(v).map_err(|_| overflow_err(format!("{key} overflow")))
}

struct CompLeafProvider;

impl NodeCostProvider for CompLeafProvider {
    fn id(&self) -> &'static str {
        COMP_PLAN_LEAF
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        let mut counts = BTreeMap::new();
        counts.insert("and_pairs".to_owned(), u128_param(node, "and_pairs")?);
        counts.insert("toffoli_ccx".to_owned(), u128_param(node, "toffoli_ccx")?);
        counts.insert("t_single".to_owned(), u128_param(node, "t_single")?);
        counts.insert("clifford_1q".to_owned(), u128_param(node, "clifford_1q")?);
        counts.insert("clifford_2q".to_owned(), u128_param(node, "clifford_2q")?);
        counts.insert("meas_mx".to_owned(), u128_param(node, "meas_mx")?);
        counts.insert(
            "clean_disjoint".to_owned(),
            u128_param(node, "clean_disjoint")?,
        );
        counts.insert(
            "ctrl_t_delta".to_owned(),
            u128_param(node, "controlled_t_delta")?,
        );
        Ok(NodeShape {
            rotations: u128_param(node, "rotations")?,
            group: Some("comp_plan".to_owned()),
            counts,
        })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let ands = u128_param(node, "and_pairs")?;
        let toff = u128_param(node, "toffoli_ccx")?;
        let t_single = u128_param(node, "t_single")?;
        let ctrl_delta = if ctx.controlled {
            u128_param(node, "controlled_t_delta")?
        } else {
            0
        };
        let t_base = ands
            .checked_mul(4)
            .and_then(|v| v.checked_add(toff.checked_mul(4)?))
            .and_then(|v| v.checked_add(t_single))
            .and_then(|v| v.checked_add(ctrl_delta))
            .ok_or_else(|| overflow_err("leaf T overflow"))?;
        let units = ands
            .checked_add(toff)
            .ok_or_else(|| overflow_err("leaf Toffoli overflow"))?;
        let live_q = u64_param(node, "live_q")?;
        Ok(NodePrice {
            t: Rational::from_int(t_base),
            toffoli: units,
            peak: live_q,
            live: live_q,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

struct CompFrameProvider;

impl NodeCostProvider for CompFrameProvider {
    fn id(&self) -> &'static str {
        COMP_PLAN_FRAME
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        let mut counts = BTreeMap::new();
        counts.insert("and_pairs".to_owned(), u128_param(node, "and_pairs")?);
        counts.insert(
            "clean_disjoint".to_owned(),
            u128_param(node, "clean_disjoint")?,
        );
        Ok(NodeShape {
            rotations: 0,
            group: None,
            counts,
        })
    }

    fn price(&self, node: &Node, _ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let ands = u128_param(node, "and_pairs")?;
        let live_q = u64_param(node, "live_q")?;
        Ok(NodePrice {
            t: Rational::from_int(ands.checked_mul(4).ok_or_else(|| overflow_err("frame T overflow"))?),
            toffoli: ands,
            peak: live_q,
            live: live_q,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

/// Registry of `comp_plan` node-cost providers.
pub fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(Box::new(CompLeafProvider))
        .expect("comp_plan.leaf registered once");
    reg.register(Box::new(CompFrameProvider))
        .expect("comp_plan.frame registered once");
    reg
}

/// Prices a [`CompPlanIR`] through [`decode_comp_plan`] and [`price_census`].
pub fn price_comp_plan(ir: &CompPlanIR) -> Result<(FoldedCompPlan, Census), Refusal> {
    let tree = decode_comp_plan(ir)?;
    let delta = Rational::new(BigUint::from(1u8), BigUint::from(100u8))
        .map_err(|e| overflow_err(format!("rational: {e}")))?;
    let (cost, census) = price_census(&tree, &registry(), &delta).map_err(|r| {
        if r.code == crate::design::FOLD_OVERFLOW {
            overflow_err(r.reason)
        } else {
            r
        }
    })?;
    let count = |k: &str| census.get(k).copied().unwrap_or(0);
    let clean_disjoint = u64::try_from(count("clean_disjoint"))
        .map_err(|_| overflow_err("clean_disjoint overflow"))?;
    Ok((
        FoldedCompPlan {
            and_pairs: count("and_pairs"),
            toffoli_ccx: count("toffoli_ccx"),
            t_single: count("t_single"),
            rotations: count("rotations"),
            clifford_1q: count("clifford_1q"),
            clifford_2q: count("clifford_2q"),
            meas_mx: count("meas_mx"),
            live_q: cost.peak_qubits,
            clean_disjoint,
        },
        census,
    ))
}
