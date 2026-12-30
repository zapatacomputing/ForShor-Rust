//! Layer-3 Verified Compositional IR Evaluator (`forshor.comp_plan/v1`).
//!
//! Evaluates the 6-combinator `CompPlanIR` (`Leaf | Seq | Par | Repeat | Ctrl | Adj`)
//! using Verus-proved, Aeneas-extracted kernels:
//!   - `rns_arith_s5_core::coercion_edge_tier` (encoding Coercion Graph `0..9`, Tiers `0..3`,
//!     including `DyadicTorus` identity and FixedUnit checks)
//!   - `rns_arith_s5_core::unified_assurance_ceiling_ok` (unified S0-S5 anti-promotion firewall)
//!   - `gadget_dag_core::dag_op_context_admissible` (coherent-control measurement & global-phase check)
//! plus 100% float-free `forshor_schema::rotation_pricing::price_rotations`.
//!
//! Key invariants enforced:
//!   - Derives `fixed_torus_unit` directly from `RegisterEncoding::DyadicTorus` (refuses contradictions)
//!     and enforces `coercion_edge_tier` across ALL corresponding pins (not just primary pin!).
//!   - `Adj` reverses `Seq` children recursively AND re-verifies reverse coercion admissibility
//!     (forbidding 0-AND inversion of one-way Tier-0 coercions!).
//!   - `Seq` propagates `has_normalizer` from the FIRST child (receiving edge), requires matching
//!     pin counts, and maintains `disjoint_q >= ancilla.clean_disjoint`.
//!   - `Repeat` forbids pebbled uncomputation over MX/non-adjoint bodies, verifies `Cod -> Dom`
//!     loopback coercion when `count >= 2`, checks `workspace_q <= i64::MAX`, scales `clean_disjoint`,
//!     and substitutes leaf `params` into `SymExpr` before folding so `sym_cost_folded.eval(&ir.env)`
//!     ALWAYS equals concrete `compiled_ty.cost`.
//!   - `Ctrl` charges `controls.len() - 1` clean fan-in AND pairs for multi-control (`k >= 2`),
//!     exposes control pins in `domain`/`codomain`, and enforces non-empty wire sets on all leaves.
//!   - Composite `max_assurance` strictly bounded by `min(basis_cap, ceiling, grade)` (zero promotion!).
#![forbid(unsafe_code)]

use num_bigint::BigUint;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

use forshor_schema::rotation_pricing::{controlled_rotation, ControlledKind};
use forshor_schema::{
    price_rotations_sited, AncillaDiscipline, AssuranceCert, AssuranceGrade, BigRat, CoercionEdgeRecord,
    CompNode, CompPlanIR, CompPlanReport, ContextAlgebra, CostAlgebra, CostBasis, ExactRat,
    MetricBasis, PhaseVerifierKind, Refusal, RefusalClass, RegisterEncoding, RegisterPin,
    RotationPricingMode, SubroutineTy, SymCostSpec, SymExpr, WirePolarity, COMP_PLAN_SCHEMA,
};

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in digest {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

struct CompileCtx<'a> {
    ir: &'a CompPlanIR,
    seen_ids: BTreeSet<String>,
    coercion_edges: Vec<CoercionEdgeRecord>,
    control_trace: Vec<(String, Vec<(String, bool)>)>,
    leaf_count: u64,
    max_coercion_tier: u8,
}

struct CompiledSub {
    node_id: String,
    ty: SubroutineTy,
    sym: SymCostSpec,
    wires: BTreeSet<String>,
    first_has_normalizer: bool,
    has_fixed_torus: bool,
    /// Aggregated single-control T-gate delta declared by leaves inside this subtree.
    ctrl_t_delta: u128,
    /// True iff every non-trivial leaf either declared `controlled_t_delta > 0` or `pre_controlled == true`.
    ctrl_cost_attested: bool,
    /// True once this subtree has already been wrapped by an inner `CompNode::Ctrl`.
    already_controlled: bool,
    /// Rotations still to be rebuilt when a `Ctrl` wraps this subtree, by gate kind.
    /// A pre-controlled leaf, and anything a `Ctrl` already wrapped, contributes none.
    open_rz: u128,
    open_phase: u128,
}

fn grade_from_rank(r: u8) -> AssuranceGrade {
    match r {
        0 => AssuranceGrade::S0,
        1 => AssuranceGrade::S1,
        2 => AssuranceGrade::S2,
        3 => AssuranceGrade::S3,
        4 => AssuranceGrade::S4,
        _ => AssuranceGrade::S5,
    }
}

fn min_grade(a: AssuranceGrade, b: AssuranceGrade) -> AssuranceGrade {
    if a.rank() <= b.rank() {
        a
    } else {
        b
    }
}

fn add_opt_sym(a: Option<SymExpr>, b: Option<SymExpr>) -> Option<SymExpr> {
    match (a, b) {
        (Some(x), Some(y)) => Some(SymExpr::add(x, y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

fn mul_opt_sym(a: Option<SymExpr>, factor: SymExpr) -> Option<SymExpr> {
    a.map(|x| SymExpr::mul(factor, x))
}

/// Substitute leaf-local `params` directly into a `SymExpr` so `sym_cost_folded` evaluates identically
/// in `ir.env` with zero parameter-shadowing divergence.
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

fn check_unique_id(ctx: &mut CompileCtx<'_>, id: &str) -> Result<(), Refusal> {
    if id.is_empty() {
        return Err(Refusal::new(
            "E:comp-plan-empty-id",
            RefusalClass::Rejection,
            "CompNode id must be non-empty",
        ));
    }
    if !ctx.seen_ids.insert(id.to_string()) {
        return Err(Refusal::new(
            "E:comp-plan-dup-id",
            RefusalClass::Rejection,
            format!("duplicate CompNode id {id:?}"),
        ));
    }
    Ok(())
}

/// Check a single encoding edge `(from_enc -> to_enc)` via Verus `rns_arith_s5_core::coercion_edge_tier`,
/// deriving `fixed_torus_unit` authoritatively from `RegisterEncoding::DyadicTorus`.
fn check_encoding_edge(
    ctx: &mut CompileCtx<'_>,
    seq_id: &str,
    from_node: &str,
    to_node: &str,
    from_enc: RegisterEncoding,
    to_enc: RegisterEncoding,
    has_normalizer: bool,
) -> Result<u8, Refusal> {
    let from_c = from_enc.code();
    let to_c = to_enc.code();
    let fixed_torus = from_enc.is_fixed_torus() || to_enc.is_fixed_torus();
    let tier = rns_arith_s5_core::coercion_edge_tier(
        from_c,
        to_c,
        has_normalizer,
        ctx.ir.allow_torus_encoding,
        fixed_torus,
    );
    if tier >= rns_arith_s5_core::COERCION_TIER_FORBIDDEN {
        let code = if (from_enc.is_dyadic_torus() || to_enc.is_dyadic_torus()) && !ctx.ir.allow_torus_encoding {
            "E:compat-torus-disallowed"
        } else {
            "E:compat-encoding-mismatch"
        };
        return Err(Refusal::new(
            code,
            RefusalClass::Rejection,
            format!("{seq_id}: forbidden encoding transition {from_node} ({from_c}) -> {to_node} ({to_c})"),
        ));
    }
    if from_c != to_c || tier > 0 {
        ctx.max_coercion_tier = ctx.max_coercion_tier.max(tier);
        ctx.coercion_edges.push(CoercionEdgeRecord {
            seq_id: seq_id.to_string(),
            from_node: from_node.to_string(),
            to_node: to_node.to_string(),
            from_encoding_code: from_c,
            to_encoding_code: to_c,
            tier,
        });
    }
    Ok(tier)
}

/// Check every corresponding non-control pin pair between `from_pins` and `to_pins`.
fn check_pin_transition_all(
    ctx: &mut CompileCtx<'_>,
    seq_id: &str,
    from_node: &str,
    to_node: &str,
    from_pins: &[RegisterPin],
    to_pins: &[RegisterPin],
    has_normalizer: bool,
) -> Result<u8, Refusal> {
    let f_data: Vec<&RegisterPin> = from_pins
        .iter()
        .filter(|p| !matches!(p.polarity, WirePolarity::Control { .. }))
        .collect();
    let t_data: Vec<&RegisterPin> = to_pins
        .iter()
        .filter(|p| !matches!(p.polarity, WirePolarity::Control { .. }))
        .collect();
    if f_data.is_empty() || t_data.is_empty() {
        return Err(Refusal::new(
            "E:compat-encoding-mismatch",
            RefusalClass::Rejection,
            format!("{seq_id}: empty non-control pin list between {from_node} and {to_node}"),
        ));
    }
    if f_data.len() != t_data.len() {
        return Err(Refusal::new(
            "E:compat-encoding-mismatch",
            RefusalClass::Rejection,
            format!(
                "{seq_id}: pin arity mismatch between {from_node} ({}) and {to_node} ({})",
                f_data.len(),
                t_data.len()
            ),
        ));
    }
    let mut max_t = 0u8;
    for (fp, tp) in f_data.iter().zip(t_data.iter()) {
        let t = check_encoding_edge(
            ctx,
            seq_id,
            from_node,
            to_node,
            fp.encoding,
            tp.encoding,
            has_normalizer,
        )?;
        max_t = max_t.max(t);
    }
    Ok(max_t)
}

/// Structurally invert a `CompNode` for `Adj`:
/// - `Adj(Seq([c0, c1]))` reverses order to `[Adj(c1), Adj(c0)]`
/// - `Adj(Par([c0, c1]))` inverts each parallel branch
/// - `Adj(Repeat(k, pebble, body))` inverts `body` first, then applies `fold_repeat_sub`
/// - `Adj(Ctrl(controls, body))` inverts `body` first, then applies `fold_ctrl_sub`
/// - `Adj(Adj(body))` validates inner `Adj(body)` then inverts back
/// - `Adj(Leaf)` verifies reverse coercion legality & forbids inverting 0-gate Tier-0 into Tier-1/2.
fn invert_compiled_sub(
    ctx: &mut CompileCtx<'_>,
    adj_id: &str,
    mut sub: CompiledSub,
) -> Result<CompiledSub, Refusal> {
    if sub.ty.context.uses_midcircuit_mx {
        return Err(Refusal::new(
            "E:measure-under-control",
            RefusalClass::Rejection,
            format!("Adj {adj_id:?} forbids adjoint of MX body"),
        ));
    }
    if !sub.ty.context.supports_adjoint {
        return Err(Refusal::new(
            "E:adjoint-unsupported",
            RefusalClass::Rejection,
            format!("Adj {adj_id:?} body does not support unitary adjoint"),
        ));
    }
    // Re-verify reverse coercion direction across ALL pins BEFORE swapping!
    let rev_tier = check_pin_transition_all(
        ctx,
        &format!("adj:{adj_id}"),
        &sub.node_id,
        &sub.node_id,
        &sub.ty.codomain.pins,
        &sub.ty.domain.pins,
        sub.first_has_normalizer,
    )?;
    // Forbid inverting a 0-gate Tier-0 coercion into a non-free Tier-1/2 reverse coercion!
    if rev_tier >= 1 && sub.ty.cost.and_pairs == 0 && sub.ty.cost.toffoli_ccx == 0 && sub.ty.cost.t_single == 0 {
        return Err(Refusal::new(
            "E:compat-encoding-mismatch",
            RefusalClass::Rejection,
            format!(
                "Adj {adj_id:?} cannot invert a 0-gate forward coercion into a Tier-{rev_tier} reverse coercion"
            ),
        ));
    }
    std::mem::swap(&mut sub.ty.domain, &mut sub.ty.codomain);
    sub.node_id = adj_id.to_string();
    Ok(sub)
}

fn compile_adjoint_node(
    ctx: &mut CompileCtx<'_>,
    adj_id: &str,
    node: &CompNode,
    depth: usize,
) -> Result<CompiledSub, Refusal> {
    if depth > 64 {
        return Err(Refusal::new(
            "E:comp-plan-depth",
            RefusalClass::Limit,
            "CompNode nesting depth exceeds 64",
        ));
    }
    match node {
        CompNode::Seq { id, children } => {
            // Reversed Seq order checked sequentially so illegal reverse transitions fail closed!
            check_unique_id(ctx, id)?;
            if children.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-seq",
                    RefusalClass::Rejection,
                    format!("Seq {id:?} must have at least 1 child"),
                ));
            }
            let mut rev_subs = Vec::with_capacity(children.len());
            for (idx, ch) in children.iter().rev().enumerate() {
                let s = compile_adjoint_node(ctx, &format!("{adj_id}:rev{idx}"), ch, depth + 1)?;
                rev_subs.push(s);
            }
            fold_seq_subs(ctx, id, rev_subs)
        }
        CompNode::Par { id, children } => {
            check_unique_id(ctx, id)?;
            if children.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-par",
                    RefusalClass::Rejection,
                    format!("Par {id:?} must have at least 1 child"),
                ));
            }
            let mut par_subs = Vec::with_capacity(children.len());
            for (idx, ch) in children.iter().enumerate() {
                par_subs.push(compile_adjoint_node(ctx, &format!("{adj_id}:par{idx}"), ch, depth + 1)?);
            }
            fold_par_subs(id, par_subs)
        }
        CompNode::Repeat { id, count, pebble, body } => {
            check_unique_id(ctx, id)?;
            let inv_body = compile_adjoint_node(ctx, &format!("{adj_id}:rep"), body, depth + 1)?;
            fold_repeat_sub(ctx, id, count, pebble, inv_body)
        }
        CompNode::Ctrl { id, controls, body } => {
            check_unique_id(ctx, id)?;
            let inv_body = compile_adjoint_node(ctx, &format!("{adj_id}:ctrl"), body, depth + 1)?;
            fold_ctrl_sub(ctx, id, controls, inv_body)
        }
        CompNode::Adj { id, body } => {
            check_unique_id(ctx, id)?;
            let inner_adj = compile_adjoint_node(ctx, id, body, depth + 1)?;
            invert_compiled_sub(ctx, adj_id, inner_adj)
        }
        CompNode::Leaf { .. } => {
            let sub = compile_node(ctx, node, depth + 1)?;
            invert_compiled_sub(ctx, adj_id, sub)
        }
    }
}

fn fold_repeat_sub(
    ctx: &mut CompileCtx<'_>,
    id: &str,
    count: &SymExpr,
    pebble: &Option<forshor_schema::comp_plan::PebbleSpec>,
    mut sub: CompiledSub,
) -> Result<CompiledSub, Refusal> {
    let k_u128 = count.eval_u128(&ctx.ir.env)?;
    if k_u128 == 0 || k_u128 > (u64::MAX as u128) {
        return Err(Refusal::new(
            "E:comp-plan-repeat-count",
            RefusalClass::Rejection,
            format!("Repeat {id:?} count {k_u128} must be in 1..=u64::MAX"),
        ));
    }
    let k_u64 = k_u128 as u64;
    // For k >= 2, verify Cod(body) -> Dom(body) loopback coercion across all pins.
    if k_u64 >= 2 {
        let _ = check_pin_transition_all(
            ctx,
            &format!("repeat_loop:{id}"),
            &sub.node_id,
            &sub.node_id,
            &sub.ty.codomain.pins,
            &sub.ty.domain.pins,
            sub.first_has_normalizer,
        )?;
    }
    let (mult_u64, extra_ws_q, sym_mult) = if let Some(peb) = pebble {
        if peb.steps == 0 || !peb.roundtrip_uncompute {
            return Err(Refusal::new(
                "E:pebble-uncompute-required",
                RefusalClass::Rejection,
                format!("Repeat {id:?} pebbling requires steps >= 1 and roundtrip_uncompute == true"),
            ));
        }
        // Bennett roundtrip pebbling requires an adjoint-safe, 0-MX body.
        if sub.ty.context.uses_midcircuit_mx {
            return Err(Refusal::new(
                "E:measure-under-control",
                RefusalClass::Rejection,
                format!("Repeat {id:?} pebbled roundtrip uncomputation forbids MX body"),
            ));
        }
        if !sub.ty.context.supports_adjoint {
            return Err(Refusal::new(
                "E:adjoint-unsupported",
                RefusalClass::Rejection,
                format!("Repeat {id:?} pebbled roundtrip uncomputation requires supports_adjoint=true"),
            ));
        }
        // Prevent u64 -> i64 negative wrap in SymExpr.
        if peb.workspace_q > (i64::MAX as u64) {
            return Err(Refusal::new(
                "E:comp-plan-overflow",
                RefusalClass::Limit,
                format!("Repeat {id:?} pebble workspace_q exceeds i64::MAX"),
            ));
        }
        let m = k_u64.checked_mul(2).ok_or_else(|| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "pebble repeat overflow")
        })?;
        (m, peb.workspace_q, SymExpr::mul(SymExpr::c(2), count.clone()))
    } else {
        (k_u64, 0u64, count.clone())
    };
    let m128 = mult_u64 as u128;
    sub.ty.cost.and_pairs = sub.ty.cost.and_pairs.checked_mul(m128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat and_pairs overflow")
    })?;
    sub.ty.cost.toffoli_ccx = sub.ty.cost.toffoli_ccx.checked_mul(m128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat toffoli overflow")
    })?;
    sub.ty.cost.t_single = sub.ty.cost.t_single.checked_mul(m128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat t_single overflow")
    })?;
    sub.ty.cost.rotations = sub.ty.cost.rotations.checked_mul(m128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat rotations overflow")
    })?;
    sub.open_rz = sub.open_rz.saturating_mul(m128);
    sub.open_phase = sub.open_phase.saturating_mul(m128);
    sub.ty.cost.clifford_1q = sub.ty.cost.clifford_1q.checked_mul(m128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat clifford_1q overflow")
    })?;
    sub.ty.cost.clifford_2q = sub.ty.cost.clifford_2q.checked_mul(m128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat clifford_2q overflow")
    })?;
    sub.ty.cost.meas_mx = sub.ty.cost.meas_mx.checked_mul(m128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat meas_mx overflow")
    })?;
    sub.ty.cost.live_q = sub.ty.cost.live_q.checked_add(extra_ws_q).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat live_q overflow")
    })?;
    sub.ty.cost.disjoint_q = sub.ty.cost.disjoint_q.checked_add(extra_ws_q).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat disjoint_q overflow")
    })?;
    sub.ty.cost.forward_extent_q = sub
        .ty
        .cost
        .forward_extent_q
        .checked_add(extra_ws_q)
        .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat forward_extent_q overflow"))?;
    sub.ty.ancilla.clean_peak = sub.ty.ancilla.clean_peak.checked_add(extra_ws_q).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat clean_peak overflow")
    })?;
    sub.ty.ancilla.clean_disjoint = sub
        .ty
        .ancilla
        .clean_disjoint
        .checked_add(extra_ws_q)
        .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat clean_disjoint overflow"))?;
    sub.ty.error = sub.ty.error.repeat(mult_u64)?;
    let sym_live = if extra_ws_q > 0 {
        SymExpr::add(sub.sym.live_q, SymExpr::c(extra_ws_q as i64))
    } else {
        sub.sym.live_q
    };
    let sym_disj = if extra_ws_q > 0 {
        SymExpr::add(sub.sym.disjoint_q, SymExpr::c(extra_ws_q as i64))
    } else {
        sub.sym.disjoint_q
    };
    sub.sym = SymCostSpec {
        ands: SymExpr::mul(sym_mult.clone(), sub.sym.ands),
        toffoli: SymExpr::mul(sym_mult.clone(), sub.sym.toffoli),
        rotations: SymExpr::mul(sym_mult.clone(), sub.sym.rotations),
        live_q: sym_live,
        disjoint_q: sym_disj,
        clifford_1q: mul_opt_sym(sub.sym.clifford_1q, sym_mult.clone()),
        clifford_2q: mul_opt_sym(sub.sym.clifford_2q, sym_mult.clone()),
        meas_mx: mul_opt_sym(sub.sym.meas_mx, sym_mult),
    };
    sub.ctrl_t_delta = sub.ctrl_t_delta.checked_mul(m128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "repeat ctrl_t_delta overflow")
    })?;
    sub.node_id = id.to_string();
    Ok(sub)
}

fn fold_ctrl_sub(
    ctx: &mut CompileCtx<'_>,
    id: &str,
    controls: &[forshor_schema::comp_plan::CtrlPin],
    mut sub: CompiledSub,
) -> Result<CompiledSub, Refusal> {
    if controls.is_empty() {
        return Err(Refusal::new(
            "E:ctrl-empty",
            RefusalClass::Rejection,
            format!("Ctrl {id:?} must declare at least 1 control pin"),
        ));
    }
    if sub.ty.context.uses_midcircuit_mx {
        return Err(Refusal::new(
            "E:measure-under-control",
            RefusalClass::Rejection,
            format!("Ctrl {id:?} forbids controlling MX body"),
        ));
    }
    if !sub.ty.context.global_phase_exact {
        return Err(Refusal::new(
            "E:global-phase-violation",
            RefusalClass::Rejection,
            format!("Ctrl {id:?} forbids controlling non-global-phase-exact body"),
        ));
    }
    if !gadget_dag_core::dag_op_context_admissible(
        gadget_dag_core::OP_QROM_LOOKUP,
        controls.len() as u64,
        1u64,
        true,
        sub.ty.context.uses_midcircuit_mx,
        sub.ty.context.global_phase_exact,
    ) || !sub.ty.context.supports_coherent_control
    {
        return Err(Refusal::new(
            "E:compat-coherent-control",
            RefusalClass::Rejection,
            format!("Ctrl {id:?} body does not support coherent control"),
        ));
    }
    let mut seen_ctrl = BTreeSet::new();
    let mut ordered_pins = Vec::with_capacity(controls.len());
    for pin in controls {
        if pin.wire.is_empty() {
            return Err(Refusal::new(
                "E:ctrl-empty-wire",
                RefusalClass::Rejection,
                format!("Ctrl {id:?} has empty control wire"),
            ));
        }
        if !seen_ctrl.insert(pin.wire.clone()) || sub.wires.contains(&pin.wire) {
            return Err(Refusal::new(
                "E:ctrl-wire-alias",
                RefusalClass::Rejection,
                format!("Ctrl {id:?} aliases control wire {:?}", pin.wire),
            ));
        }
        ordered_pins.push((pin.wire.clone(), pin.polarity));
        let rpin = RegisterPin {
            name: pin.wire.clone(),
            encoding: RegisterEncoding::Unsigned { width: 1 },
            width: 1,
            polarity: WirePolarity::Control {
                polarity: pin.polarity,
            },
        };
        sub.ty.domain.pins.push(rpin.clone());
        sub.ty.codomain.pins.push(rpin);
    }
    ctx.control_trace.push((id.to_string(), ordered_pins));
    let k = controls.len() as u64;
    // Multi-control fan-in charges (k - 1) clean AND pairs + (k - 1) clean fan-in
    // ancillas (or k fan-in AND pairs when nesting Ctrl around an already-controlled body).
    let fanin = if sub.already_controlled {
        k
    } else {
        k.saturating_sub(1)
    };
    let extra_q = k.checked_add(fanin).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl qubit overflow")
    })?;
    sub.wires.extend(seen_ctrl);
    sub.ty.cost.and_pairs = sub.ty.cost.and_pairs.checked_add(fanin as u128).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl fan-in AND overflow")
    })?;
    if fanin > 0 {
        sub.sym.ands = SymExpr::add(sub.sym.ands, SymExpr::c(fanin as i64));
        sub.ty.ancilla.clean_peak = sub.ty.ancilla.clean_peak.checked_add(fanin).ok_or_else(|| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl ancilla overflow")
        })?;
        sub.ty.ancilla.clean_disjoint = sub.ty.ancilla.clean_disjoint.checked_add(fanin).ok_or_else(|| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl ancilla overflow")
        })?;
    }
    // Single-qubit control (`k >= 1`) must not grant free control over unattested non-trivial leaves.
    // Either charge the declared `controlled_t_delta` into `t_single`, accept explicit `pre_controlled`
    // attestation, or honestly degrade unattested zero-delta controlled leaves to CostBasis::Model / max S2.
    // A rotation under a control is rebuilt as the controlled circuit, not reused:
    // an `Rz` is two words, two CNOTs and two error items; a phase is three words,
    // two CNOTs and three error items, whatever phase the uncontrolled word was
    // synthesized to and whatever `ctrl_t_delta` says.
    let words_before = sub.open_rz.checked_add(sub.open_phase).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl rotation overflow")
    })?;
    if words_before > 0 {
        let rz = controlled_rotation(ControlledKind::Rz, sub.open_rz)?;
        let ph = controlled_rotation(ControlledKind::Phase, sub.open_phase)?;
        let extra = rz
            .words
            .checked_add(ph.words)
            .and_then(|w| w.checked_sub(words_before))
            .ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl rotation overflow")
            })?;
        let extra_cnots = rz.cnots.checked_add(ph.cnots).ok_or_else(|| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl cnot overflow")
        })?;
        sub.ty.cost.rotations = sub.ty.cost.rotations.checked_add(extra).ok_or_else(|| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl rotation overflow")
        })?;
        sub.ty.cost.clifford_2q = sub.ty.cost.clifford_2q.checked_add(extra_cnots).ok_or_else(|| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl clifford_2q overflow")
        })?;
        sub.ty.error.rot_count = sub.ty.cost.rotations;
        let extra_sym = i64::try_from(extra).map_err(|_| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl rotation overflow")
        })?;
        sub.sym.rotations = SymExpr::add(sub.sym.rotations, SymExpr::c(extra_sym));
        if let Some(c2) = sub.sym.clifford_2q {
            let extra_c2_sym = i64::try_from(extra_cnots).map_err(|_| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl clifford_2q overflow")
            })?;
            sub.sym.clifford_2q = Some(SymExpr::add(c2, SymExpr::c(extra_c2_sym)));
        }
        sub.open_rz = 0;
        sub.open_phase = 0;
    }
    if !sub.already_controlled {
        if sub.ctrl_t_delta > 0 {
            sub.ty.cost.t_single = sub
                .ty
                .cost
                .t_single
                .checked_add(sub.ctrl_t_delta)
                .ok_or_else(|| {
                    Refusal::new(
                        "E:comp-plan-overflow",
                        RefusalClass::Limit,
                        "ctrl single-control T delta overflow",
                    )
                })?;
            sub.ctrl_t_delta = 0;
        }
        if !sub.ctrl_cost_attested {
            sub.ty.cost.bases.t_arith = sub
                .ty
                .cost
                .bases
                .t_arith
                .meet(MetricBasis::Basis(CostBasis::Model));
            sub.ty.cert.ceiling = min_grade(sub.ty.cert.ceiling, AssuranceGrade::S2);
            sub.ty.cert.grade = min_grade(sub.ty.cert.grade, AssuranceGrade::S2);
        }
    }
    sub.already_controlled = true;
    sub.ty.cost.live_q = sub.ty.cost.live_q.checked_add(extra_q).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl live_q overflow")
    })?;
    sub.ty.cost.disjoint_q = sub.ty.cost.disjoint_q.checked_add(extra_q).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl disjoint_q overflow")
    })?;
    sub.ty.cost.forward_extent_q = sub.ty.cost.forward_extent_q.checked_add(extra_q).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "ctrl forward_extent_q overflow")
    })?;
    sub.sym.live_q = SymExpr::add(sub.sym.live_q, SymExpr::c(extra_q as i64));
    sub.sym.disjoint_q = SymExpr::add(sub.sym.disjoint_q, SymExpr::c(extra_q as i64));
    sub.node_id = id.to_string();
    Ok(sub)
}

fn fold_seq_subs(
    ctx: &mut CompileCtx<'_>,
    id: &str,
    subs: Vec<CompiledSub>,
) -> Result<CompiledSub, Refusal> {
    let mut iter = subs.into_iter();
    let mut acc = iter.next().ok_or_else(|| {
        Refusal::new("E:comp-plan-empty-seq", RefusalClass::Rejection, "empty Seq")
    })?;
    let first_norm = acc.first_has_normalizer;
    for nxt in iter {
        let _ = check_pin_transition_all(
            ctx,
            id,
            &acc.node_id,
            &nxt.node_id,
            &acc.ty.codomain.pins,
            &nxt.ty.domain.pins,
            nxt.first_has_normalizer,
        )?;
        let uses_mx = acc.ty.context.uses_midcircuit_mx || nxt.ty.context.uses_midcircuit_mx;
        let phase_verifier = if !uses_mx {
            PhaseVerifierKind::None
        } else if (acc.ty.context.uses_midcircuit_mx && acc.ty.context.phase_verifier == PhaseVerifierKind::None)
            || (nxt.ty.context.uses_midcircuit_mx && nxt.ty.context.phase_verifier == PhaseVerifierKind::None)
        {
            PhaseVerifierKind::None
        } else {
            PhaseVerifierKind::F2SymbolicAll2M
        };
        let context = ContextAlgebra {
            supports_coherent_control: acc.ty.context.supports_coherent_control
                && nxt.ty.context.supports_coherent_control
                && !uses_mx,
            global_phase_exact: acc.ty.context.global_phase_exact
                && nxt.ty.context.global_phase_exact,
            supports_adjoint: acc.ty.context.supports_adjoint
                && nxt.ty.context.supports_adjoint
                && !uses_mx,
            uses_midcircuit_mx: uses_mx,
            phase_verifier,
        };
        let clean_disjoint = acc
            .ty
            .ancilla
            .clean_disjoint
            .checked_add(nxt.ty.ancilla.clean_disjoint)
            .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "clean_disjoint overflow"))?;
        let ancilla = AncillaDiscipline {
            clean_peak: acc.ty.ancilla.clean_peak.max(nxt.ty.ancilla.clean_peak),
            clean_disjoint,
            dirty_borrowed: acc.ty.ancilla.dirty_borrowed.max(nxt.ty.ancilla.dirty_borrowed),
            catalytic_resident: acc
                .ty
                .ancilla
                .catalytic_resident
                .max(nxt.ty.ancilla.catalytic_resident),
            measured_scratch: acc
                .ty
                .ancilla
                .measured_scratch
                .max(nxt.ty.ancilla.measured_scratch),
            restoration_verified: acc.ty.ancilla.restoration_verified
                && nxt.ty.ancilla.restoration_verified,
        };
        let error = acc.ty.error.compose(&nxt.ty.error)?;
        let live_q = acc.ty.cost.live_q.max(nxt.ty.cost.live_q);
        // disjoint_q must dominate both child disjoint_q and sequential clean_disjoint.
        let disjoint_q = acc
            .ty
            .cost
            .disjoint_q
            .max(nxt.ty.cost.disjoint_q)
            .max(live_q)
            .max(clean_disjoint);
        let forward_extent_q = acc
            .ty
            .cost
            .forward_extent_q
            .max(nxt.ty.cost.forward_extent_q)
            .max(live_q);
        let bases = acc.ty.cost.bases.meet(nxt.ty.cost.bases);
        let cost = CostAlgebra {
            and_pairs: acc.ty.cost.and_pairs.checked_add(nxt.ty.cost.and_pairs).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "and_pairs overflow")
            })?,
            toffoli_ccx: acc.ty.cost.toffoli_ccx.checked_add(nxt.ty.cost.toffoli_ccx).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "toffoli overflow")
            })?,
            t_single: acc.ty.cost.t_single.checked_add(nxt.ty.cost.t_single).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "t_single overflow")
            })?,
            rotations: acc.ty.cost.rotations.checked_add(nxt.ty.cost.rotations).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "rotations overflow")
            })?,
            t_rot_num: "0".to_string(),
            t_rot_den: "1".to_string(),
            clifford_1q: acc.ty.cost.clifford_1q.checked_add(nxt.ty.cost.clifford_1q).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "clifford_1q overflow")
            })?,
            clifford_2q: acc.ty.cost.clifford_2q.checked_add(nxt.ty.cost.clifford_2q).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "clifford_2q overflow")
            })?,
            meas_mx: acc.ty.cost.meas_mx.checked_add(nxt.ty.cost.meas_mx).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "meas_mx overflow")
            })?,
            live_q,
            disjoint_q,
            forward_extent_q,
            c_post: "UNPRICED".to_string(),
            bases,
        };
        let cert = AssuranceCert {
            grade: min_grade(acc.ty.cert.grade, nxt.ty.cert.grade),
            ceiling: min_grade(acc.ty.cert.ceiling, nxt.ty.cert.ceiling),
            used_fallback: acc.ty.cert.used_fallback || nxt.ty.cert.used_fallback,
            kernel_crate: "rns_arith_s5_core+gadget_dag_core".to_string(),
            binding_sha256: sha256_hex(
                format!("{}:{}", acc.ty.cert.binding_sha256, nxt.ty.cert.binding_sha256).as_bytes(),
            ),
        };
        let sym = SymCostSpec {
            ands: SymExpr::add(acc.sym.ands, nxt.sym.ands),
            toffoli: SymExpr::add(acc.sym.toffoli, nxt.sym.toffoli),
            rotations: SymExpr::add(acc.sym.rotations, nxt.sym.rotations),
            live_q: SymExpr::max(acc.sym.live_q, nxt.sym.live_q),
            disjoint_q: SymExpr::max(acc.sym.disjoint_q, nxt.sym.disjoint_q),
            clifford_1q: add_opt_sym(acc.sym.clifford_1q, nxt.sym.clifford_1q),
            clifford_2q: add_opt_sym(acc.sym.clifford_2q, nxt.sym.clifford_2q),
            meas_mx: add_opt_sym(acc.sym.meas_mx, nxt.sym.meas_mx),
        };
        let mut wires = acc.wires;
        wires.extend(nxt.wires);
        let ctrl_t_delta = acc
            .ctrl_t_delta
            .checked_add(nxt.ctrl_t_delta)
            .ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "seq ctrl_t_delta overflow")
            })?;
        acc = CompiledSub {
            node_id: nxt.node_id,
            ty: SubroutineTy {
                domain: acc.ty.domain,
                codomain: nxt.ty.codomain,
                context,
                ancilla,
                error,
                cost,
                cert,
            },
            sym,
            wires,
            first_has_normalizer: first_norm,
            has_fixed_torus: acc.has_fixed_torus || nxt.has_fixed_torus,
            ctrl_t_delta,
            ctrl_cost_attested: acc.ctrl_cost_attested && nxt.ctrl_cost_attested,
            already_controlled: acc.already_controlled && nxt.already_controlled,
            open_rz: acc.open_rz.saturating_add(nxt.open_rz),
            open_phase: acc.open_phase.saturating_add(nxt.open_phase),
        };
    }
    acc.node_id = id.to_string();
    Ok(acc)
}

fn fold_par_subs(id: &str, subs: Vec<CompiledSub>) -> Result<CompiledSub, Refusal> {
    let mut iter = subs.into_iter();
    let mut acc = iter.next().ok_or_else(|| {
        Refusal::new("E:comp-plan-empty-par", RefusalClass::Rejection, "empty Par")
    })?;
    for nxt in iter {
        for w in &nxt.wires {
            if acc.wires.contains(w) {
                return Err(Refusal::new(
                    "E:par-wire-alias",
                    RefusalClass::Rejection,
                    format!("Par {id:?} aliases wire {w:?} across parallel branches"),
                ));
            }
        }
        let uses_mx = acc.ty.context.uses_midcircuit_mx || nxt.ty.context.uses_midcircuit_mx;
        let phase_verifier = if !uses_mx {
            PhaseVerifierKind::None
        } else if (acc.ty.context.uses_midcircuit_mx && acc.ty.context.phase_verifier == PhaseVerifierKind::None)
            || (nxt.ty.context.uses_midcircuit_mx && nxt.ty.context.phase_verifier == PhaseVerifierKind::None)
        {
            PhaseVerifierKind::None
        } else {
            PhaseVerifierKind::F2SymbolicAll2M
        };
        let context = ContextAlgebra {
            supports_coherent_control: acc.ty.context.supports_coherent_control
                && nxt.ty.context.supports_coherent_control
                && !uses_mx,
            global_phase_exact: acc.ty.context.global_phase_exact
                && nxt.ty.context.global_phase_exact,
            supports_adjoint: acc.ty.context.supports_adjoint
                && nxt.ty.context.supports_adjoint
                && !uses_mx,
            uses_midcircuit_mx: uses_mx,
            phase_verifier,
        };
        let ancilla = AncillaDiscipline {
            clean_peak: acc.ty.ancilla.clean_peak.checked_add(nxt.ty.ancilla.clean_peak).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "clean_peak overflow")
            })?,
            clean_disjoint: acc.ty.ancilla.clean_disjoint.checked_add(nxt.ty.ancilla.clean_disjoint).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "clean_disjoint overflow")
            })?,
            dirty_borrowed: acc.ty.ancilla.dirty_borrowed.checked_add(nxt.ty.ancilla.dirty_borrowed).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "dirty_borrowed overflow")
            })?,
            catalytic_resident: acc.ty.ancilla.catalytic_resident.checked_add(nxt.ty.ancilla.catalytic_resident).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "catalytic overflow")
            })?,
            measured_scratch: acc.ty.ancilla.measured_scratch.checked_add(nxt.ty.ancilla.measured_scratch).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "measured_scratch overflow")
            })?,
            restoration_verified: acc.ty.ancilla.restoration_verified && nxt.ty.ancilla.restoration_verified,
        };
        let error = acc.ty.error.compose(&nxt.ty.error)?;
        let live_q = acc.ty.cost.live_q.checked_add(nxt.ty.cost.live_q).ok_or_else(|| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par live_q overflow")
        })?;
        let disjoint_q = acc.ty.cost.disjoint_q.checked_add(nxt.ty.cost.disjoint_q).ok_or_else(|| {
            Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par disjoint_q overflow")
        })?;
        let forward_extent_q = acc
            .ty
            .cost
            .forward_extent_q
            .checked_add(nxt.ty.cost.forward_extent_q)
            .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par forward_extent_q overflow"))?;
        let bases = acc.ty.cost.bases.meet(nxt.ty.cost.bases);
        let cost = CostAlgebra {
            and_pairs: acc.ty.cost.and_pairs.checked_add(nxt.ty.cost.and_pairs).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par and_pairs overflow")
            })?,
            toffoli_ccx: acc.ty.cost.toffoli_ccx.checked_add(nxt.ty.cost.toffoli_ccx).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par toffoli overflow")
            })?,
            t_single: acc.ty.cost.t_single.checked_add(nxt.ty.cost.t_single).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par t_single overflow")
            })?,
            rotations: acc.ty.cost.rotations.checked_add(nxt.ty.cost.rotations).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par rotations overflow")
            })?,
            t_rot_num: "0".to_string(),
            t_rot_den: "1".to_string(),
            clifford_1q: acc.ty.cost.clifford_1q.checked_add(nxt.ty.cost.clifford_1q).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par clifford_1q overflow")
            })?,
            clifford_2q: acc.ty.cost.clifford_2q.checked_add(nxt.ty.cost.clifford_2q).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par clifford_2q overflow")
            })?,
            meas_mx: acc.ty.cost.meas_mx.checked_add(nxt.ty.cost.meas_mx).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par meas_mx overflow")
            })?,
            live_q,
            disjoint_q,
            forward_extent_q,
            c_post: "UNPRICED".to_string(),
            bases,
        };
        let cert = AssuranceCert {
            grade: min_grade(acc.ty.cert.grade, nxt.ty.cert.grade),
            ceiling: min_grade(acc.ty.cert.ceiling, nxt.ty.cert.ceiling),
            used_fallback: acc.ty.cert.used_fallback || nxt.ty.cert.used_fallback,
            kernel_crate: "rns_arith_s5_core+gadget_dag_core".to_string(),
            binding_sha256: sha256_hex(
                format!("{}+{}", acc.ty.cert.binding_sha256, nxt.ty.cert.binding_sha256).as_bytes(),
            ),
        };
        let mut dom = acc.ty.domain;
        dom.pins.extend(nxt.ty.domain.pins);
        let mut cod = acc.ty.codomain;
        cod.pins.extend(nxt.ty.codomain.pins);
        let sym = SymCostSpec {
            ands: SymExpr::add(acc.sym.ands, nxt.sym.ands),
            toffoli: SymExpr::add(acc.sym.toffoli, nxt.sym.toffoli),
            rotations: SymExpr::add(acc.sym.rotations, nxt.sym.rotations),
            live_q: SymExpr::add(acc.sym.live_q, nxt.sym.live_q),
            disjoint_q: SymExpr::add(acc.sym.disjoint_q, nxt.sym.disjoint_q),
            clifford_1q: add_opt_sym(acc.sym.clifford_1q, nxt.sym.clifford_1q),
            clifford_2q: add_opt_sym(acc.sym.clifford_2q, nxt.sym.clifford_2q),
            meas_mx: add_opt_sym(acc.sym.meas_mx, nxt.sym.meas_mx),
        };
        let mut wires = acc.wires;
        wires.extend(nxt.wires);
        let ctrl_t_delta = acc
            .ctrl_t_delta
            .checked_add(nxt.ctrl_t_delta)
            .ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "par ctrl_t_delta overflow")
            })?;
        acc = CompiledSub {
            node_id: id.to_string(),
            ty: SubroutineTy {
                domain: dom,
                codomain: cod,
                context,
                ancilla,
                error,
                cost,
                cert,
            },
            sym,
            wires,
            first_has_normalizer: acc.first_has_normalizer && nxt.first_has_normalizer,
            has_fixed_torus: acc.has_fixed_torus || nxt.has_fixed_torus,
            ctrl_t_delta,
            ctrl_cost_attested: acc.ctrl_cost_attested && nxt.ctrl_cost_attested,
            already_controlled: acc.already_controlled && nxt.already_controlled,
            open_rz: acc.open_rz.saturating_add(nxt.open_rz),
            open_phase: acc.open_phase.saturating_add(nxt.open_phase),
        };
    }
    Ok(acc)
}

fn compile_node(ctx: &mut CompileCtx<'_>, node: &CompNode, depth: usize) -> Result<CompiledSub, Refusal> {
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
            wires,
            ty,
            sym_cost,
            has_normalizer,
            fixed_torus_unit,
            controlled_t_delta,
            pre_controlled,
            rotation_gate,
        } => {
            check_unique_id(ctx, id)?;
            if provider_id.is_empty() || variant.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-leaf-meta",
                    RefusalClass::Rejection,
                    format!("leaf {id:?} requires non-empty provider_id and variant"),
                ));
            }
            ty.validate()?;
            // Require non-empty wire bindings on every leaf.
            if wires.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-wire",
                    RefusalClass::Rejection,
                    format!("leaf {id:?} must declare at least 1 named wire binding"),
                ));
            }
            let mut wset = BTreeSet::new();
            let mut wire_has_fixed_torus = false;
            for wb in wires {
                if wb.wire.is_empty() || wb.width == 0 {
                    return Err(Refusal::new(
                        "E:comp-plan-wire",
                        RefusalClass::Rejection,
                        format!("leaf {id:?} has empty wire name or zero width"),
                    ));
                }
                let _ = wb.encoding.checked_width()?;
                if wb.encoding.is_dyadic_torus() && !ctx.ir.allow_torus_encoding {
                    return Err(Refusal::new(
                        "E:compat-torus-disallowed",
                        RefusalClass::Rejection,
                        format!("leaf {id:?} wire {:?} uses DyadicTorus when torus encoding is disallowed", wb.wire),
                    ));
                }
                if wb.encoding.is_fixed_torus() {
                    wire_has_fixed_torus = true;
                }
                if !wset.insert(wb.wire.clone()) {
                    return Err(Refusal::new(
                        "E:comp-plan-wire-dup",
                        RefusalClass::Rejection,
                        format!("leaf {id:?} binds duplicate wire {:?}", wb.wire),
                    ));
                }
            }
            // Derive fixed_torus authoritatively from encodings AND refuse contradictory caller flag!
            let enc_fixed = wire_has_fixed_torus
                || ty.domain.pins.iter().any(|p| p.encoding.is_fixed_torus())
                || ty.codomain.pins.iter().any(|p| p.encoding.is_fixed_torus());
            if *fixed_torus_unit && !enc_fixed {
                return Err(Refusal::new(
                    "E:compat-encoding-mismatch",
                    RefusalClass::Rejection,
                    format!("leaf {id:?} sets fixed_torus_unit=true without FixedUnit DyadicTorus encoding"),
                ));
            }
            // Enforce DyadicTorus host admissibility on every domain/codomain pin unconditionally.
            for p in ty.domain.pins.iter().chain(ty.codomain.pins.iter()) {
                if p.encoding.is_dyadic_torus() && !ctx.ir.allow_torus_encoding {
                    return Err(Refusal::new(
                        "E:compat-torus-disallowed",
                        RefusalClass::Rejection,
                        format!("leaf {id:?} pin {:?} uses DyadicTorus when torus encoding is disallowed", p.name),
                    ));
                }
            }
            // Check intra-leaf encoding transitions across ALL corresponding pins (including identity 6->6!)
            let mut leaf_tier = check_pin_transition_all(
                ctx,
                &format!("leaf:{id}"),
                id,
                id,
                &ty.domain.pins,
                &ty.codomain.pins,
                *has_normalizer,
            )?;
            if enc_fixed {
                leaf_tier = leaf_tier.max(rns_arith_s5_core::COERCION_TIER_MODEL);
                ctx.max_coercion_tier = ctx.max_coercion_tier.max(leaf_tier);
            }
            // Substitute leaf-local `params` into `sym_cost` before evaluating and folding.
            let subst_sym = SymCostSpec {
                ands: substitute_sym_expr(&sym_cost.ands, params),
                toffoli: substitute_sym_expr(&sym_cost.toffoli, params),
                rotations: substitute_sym_expr(&sym_cost.rotations, params),
                live_q: substitute_sym_expr(&sym_cost.live_q, params),
                disjoint_q: substitute_sym_expr(&sym_cost.disjoint_q, params),
                clifford_1q: sym_cost.clifford_1q.as_ref().map(|e| substitute_sym_expr(e, params)),
                clifford_2q: sym_cost.clifford_2q.as_ref().map(|e| substitute_sym_expr(e, params)),
                meas_mx: sym_cost.meas_mx.as_ref().map(|e| substitute_sym_expr(e, params)),
            };
            let s_ands = subst_sym.ands.eval_u128(&ctx.ir.env)?;
            let s_toff = subst_sym.toffoli.eval_u128(&ctx.ir.env)?;
            let s_rots = subst_sym.rotations.eval_u128(&ctx.ir.env)?;
            let s_lq = subst_sym.live_q.eval_u128(&ctx.ir.env)?;
            let s_dq = subst_sym.disjoint_q.eval_u128(&ctx.ir.env)?;
            if s_ands != ty.cost.and_pairs
                || s_toff != ty.cost.toffoli_ccx
                || s_rots != ty.cost.rotations
                || s_lq != (ty.cost.live_q as u128)
                || s_dq != (ty.cost.disjoint_q as u128)
            {
                return Err(Refusal::new(
                    "E:comp-plan-sym-mismatch",
                    RefusalClass::Limit,
                    format!(
                        "leaf {id:?} SymCostSpec ({s_ands},{s_toff},{s_rots},{s_lq},{s_dq}) != SubroutineTy ({},{},{},{},{})",
                        ty.cost.and_pairs, ty.cost.toffoli_ccx, ty.cost.rotations, ty.cost.live_q, ty.cost.disjoint_q
                    ),
                ));
            }
            if let Some(ref c1) = subst_sym.clifford_1q {
                if c1.eval_u128(&ctx.ir.env)? != ty.cost.clifford_1q {
                    return Err(Refusal::new("E:comp-plan-sym-mismatch", RefusalClass::Limit, format!("leaf {id:?} clifford_1q SymExpr mismatch")));
                }
            }
            if let Some(ref c2) = subst_sym.clifford_2q {
                if c2.eval_u128(&ctx.ir.env)? != ty.cost.clifford_2q {
                    return Err(Refusal::new("E:comp-plan-sym-mismatch", RefusalClass::Limit, format!("leaf {id:?} clifford_2q SymExpr mismatch")));
                }
            }
            if let Some(ref mx) = subst_sym.meas_mx {
                if mx.eval_u128(&ctx.ir.env)? != ty.cost.meas_mx {
                    return Err(Refusal::new("E:comp-plan-sym-mismatch", RefusalClass::Limit, format!("leaf {id:?} meas_mx SymExpr mismatch")));
                }
            }
            // Enforce Verus unified anti-promotion firewall on EVERY leaf!
            let agg = ty.cost.bases.aggregate_basis();
            let mx_unv = ty.context.uses_midcircuit_mx
                && ty.context.phase_verifier == PhaseVerifierKind::None;
            if !rns_arith_s5_core::unified_assurance_ceiling_ok(
                ty.cert.grade.rank(),
                agg.rank(),
                ty.cert.used_fallback,
                mx_unv,
                leaf_tier,
            ) {
                return Err(Refusal::new(
                    "E:assurance-promotion",
                    RefusalClass::Rejection,
                    format!(
                        "leaf {id:?} claimed {:?} violates unified_assurance_ceiling_ok (basis={:?}, tier={leaf_tier}, fallback={})",
                        ty.cert.grade, agg, ty.cert.used_fallback
                    ),
                ));
            }
            ctx.leaf_count = ctx.leaf_count.checked_add(1).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "leaf count overflow")
            })?;
            let has_any_gates = ty.cost.and_pairs > 0
                || ty.cost.toffoli_ccx > 0
                || ty.cost.t_single > 0
                || ty.cost.rotations > 0
                || ty.cost.clifford_1q > 0
                || ty.cost.clifford_2q > 0;
            let ctrl_t_delta = controlled_t_delta.map(u128::from).unwrap_or(0);
            let ctrl_cost_attested =
                *pre_controlled || !has_any_gates || controlled_t_delta.is_some_and(|d| d > 0);
            Ok(CompiledSub {
                node_id: id.clone(),
                ty: ty.clone(),
                sym: subst_sym,
                wires: wset,
                first_has_normalizer: *has_normalizer,
                has_fixed_torus: enc_fixed,
                ctrl_t_delta,
                ctrl_cost_attested,
                already_controlled: false,
                open_rz: if *pre_controlled || *rotation_gate != forshor_schema::RotationGate::Rz { 0 } else { ty.cost.rotations },
                open_phase: if *pre_controlled || *rotation_gate != forshor_schema::RotationGate::Phase { 0 } else { ty.cost.rotations },
            })
        }
        CompNode::Seq { id, children } => {
            check_unique_id(ctx, id)?;
            if children.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-seq",
                    RefusalClass::Rejection,
                    format!("Seq {id:?} must have at least 1 child"),
                ));
            }
            let mut subs = Vec::with_capacity(children.len());
            for ch in children {
                subs.push(compile_node(ctx, ch, depth + 1)?);
            }
            fold_seq_subs(ctx, id, subs)
        }
        CompNode::Par { id, children } => {
            check_unique_id(ctx, id)?;
            if children.is_empty() {
                return Err(Refusal::new(
                    "E:comp-plan-empty-par",
                    RefusalClass::Rejection,
                    format!("Par {id:?} must have at least 1 child"),
                ));
            }
            let mut subs = Vec::with_capacity(children.len());
            for ch in children {
                subs.push(compile_node(ctx, ch, depth + 1)?);
            }
            fold_par_subs(id, subs)
        }
        CompNode::Repeat {
            id,
            count,
            pebble,
            body,
        } => {
            check_unique_id(ctx, id)?;
            let sub = compile_node(ctx, body, depth + 1)?;
            fold_repeat_sub(ctx, id, count, pebble, sub)
        }
        CompNode::Ctrl { id, controls, body } => {
            check_unique_id(ctx, id)?;
            let sub = compile_node(ctx, body, depth + 1)?;
            fold_ctrl_sub(ctx, id, controls, sub)
        }
        CompNode::Adj { id, body } => {
            check_unique_id(ctx, id)?;
            compile_adjoint_node(ctx, id, body, depth + 1)
        }
    }
}

/// Strict ASCII unsigned digit parser for `rot_eps_num`/`rot_eps_den` (rejects `+` and `_`).
fn parse_strict_biguint(s: &str, label: &str) -> Result<BigUint, Refusal> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Refusal::new(
            "E:parse-rational",
            RefusalClass::Rejection,
            format!("non-canonical unsigned integer string for {label}: {s:?}"),
        ));
    }
    BigUint::parse_bytes(s.as_bytes(), 10).ok_or_else(|| {
        Refusal::new(
            "E:parse-rational",
            RefusalClass::Rejection,
            format!("invalid integer string for {label}: {s:?}"),
        )
    })
}

/// Compile and verify a hierarchical 6-combinator `CompPlanIR` (`forshor.comp_plan/v1`).
pub fn compile_comp_plan(ir: &CompPlanIR) -> Result<CompPlanReport, Refusal> {
    if ir.schema != COMP_PLAN_SCHEMA {
        return Err(Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            format!("schema must be {COMP_PLAN_SCHEMA:?}"),
        ));
    }
    if ir.plan_id.is_empty() || ir.algorithm.is_empty() {
        return Err(Refusal::new(
            "E:comp-plan-meta",
            RefusalClass::Rejection,
            "plan_id and algorithm must be non-empty",
        ));
    }
    if ir.toffoli_to_t != 4 && ir.toffoli_to_t != 7 {
        return Err(Refusal::new(
            "E:comp-plan-toffoli-to-t",
            RefusalClass::Rejection,
            "toffoli_to_t must be 4 or 7",
        ));
    }
    let eps_num = parse_strict_biguint(&ir.rot_eps_num, "rot_eps_num")?;
    let eps_den = parse_strict_biguint(&ir.rot_eps_den, "rot_eps_den")?;

    let mut ctx = CompileCtx {
        ir,
        seen_ids: BTreeSet::new(),
        coercion_edges: Vec::new(),
        control_trace: Vec::new(),
        leaf_count: 0,
        max_coercion_tier: 0,
    };
    let mut compiled = compile_node(&mut ctx, &ir.root, 0)?;

    // Price the combinator tree through decode_comp_plan and design::price_census.
    match crate::decode_comp_plan::price_comp_plan(ir) {
        Ok((folded, _)) => {
            compiled.ty.cost.and_pairs = folded.and_pairs;
            compiled.ty.cost.toffoli_ccx = folded.toffoli_ccx;
            compiled.ty.cost.rotations = folded.rotations;
            compiled.ty.cost.clifford_1q = folded.clifford_1q;
            compiled.ty.cost.clifford_2q = folded.clifford_2q;
            compiled.ty.cost.meas_mx = folded.meas_mx;
            compiled.ty.cost.live_q = folded.live_q;
            compiled.ty.ancilla.clean_disjoint = folded.clean_disjoint;
        }
        Err(r) if r.class == RefusalClass::Limit => return Err(r),
        Err(_) => legacy_comp_plan_fold(),
    }

    // Price folded rotations using 100% float-free shared rotation_pricing!
    // A mixed-rounding rotation is one catalytic site kick against the catalyst,
    // priced by the one site law: (ANDs, T, resident catalyst, transient carries).
    // A catalyst width the law has no site for is refused by the mode's own checks.
    let site = match ir.rotation_pricing {
        RotationPricingMode::MixedRoundingB1 { catalyst_bits, .. } => {
            u32::try_from(catalyst_bits).ok().and_then(|b| tariffs::load_free_site(b, true))
        }
        _ => None,
    };
    let rot_price = price_rotations_sited(
        ir.rotation_pricing,
        compiled.ty.cost.rotations,
        &eps_num,
        &eps_den,
        site.map(|(_, t, _, _)| t),
    )?;
    compiled.ty.cost.t_rot_num = rot_price.total_t_num.clone();
    compiled.ty.cost.t_rot_den = rot_price.total_t_den.clone();
    if let Some(rb) = rot_price.basis {
        compiled.ty.cost.bases.t_rot = MetricBasis::Basis(rb);
    } else if matches!(ir.rotation_pricing, RotationPricingMode::DeferredUnpriced) {
        if compiled.ty.cost.rotations > 0 {
            // Unpriced nonzero rotations MUST degrade t_rot basis to Model (never preserve EXACT).
            compiled.ty.cost.bases.t_rot = MetricBasis::Basis(CostBasis::Model);
        } else {
            compiled.ty.cost.bases.t_rot = MetricBasis::Unpriced;
        }
    }

    // Compose exact rational rotation error `rotations * eps` (plus `(catalyst_bits - 3) * eps`
    // catalyst-preparation synthesis error for `MixedRoundingB1`) directly into `compiled.ty.error`,
    // and refuse ANY plan whose total channel error `>= 1` fail-closed with `E:error-budget-exceeded`!
    let rot_count = compiled.ty.cost.rotations;
    let prep_err_rots: u128 = if rot_count > 0 {
        match ir.rotation_pricing {
            RotationPricingMode::MixedRoundingB1 { catalyst_bits, .. } => {
                catalyst_bits.saturating_sub(3) as u128
            }
            _ => 0,
        }
    } else {
        0
    };
    let total_err_rots = rot_count.checked_add(prep_err_rots).ok_or_else(|| {
        Refusal::new(
            "E:comp-plan-overflow",
            RefusalClass::Limit,
            "rotation error count overflow",
        )
    })?;
    let eps_rat = BigRat::from_biguints(eps_num.clone(), eps_den.clone())?;
    if total_err_rots > 0 {
        let rot_err = eps_rat.mul_u128(total_err_rots);
        let prev_theta = compiled.ty.error.theta_op.to_bigrat()?;
        let next_theta = prev_theta.add(&rot_err);
        compiled.ty.error.theta_op = ExactRat::from_bigrat(&next_theta);
        compiled.ty.error.rot_count = total_err_rots;
        let prev_eps = compiled.ty.error.eps_rot.to_bigrat()?;
        if compiled.ty.error.eps_rot == ExactRat::zero()
            || eps_rat.cmp_rat(&prev_eps) == std::cmp::Ordering::Greater
        {
            compiled.ty.error.eps_rot = ExactRat::from_bigrat(&eps_rat);
        }
    }
    {
        let theta = compiled.ty.error.theta_op.to_bigrat()?;
        let dev_d = compiled.ty.error.dev_d.to_bigrat()?;
        let norm_err = compiled
            .ty
            .error
            .norm_s
            .to_bigrat()?
            .mul_u128(compiled.ty.error.norm_k as u128);
        let linear_err = theta.add(&norm_err);
        let total_linear = linear_err.add(&dev_d);
        let one = BigRat::one();
        let linear_exceeded = total_linear.cmp_rat(&one) != std::cmp::Ordering::Less;
        // Exact float-free check for `theta + norm_err + 2 * sqrt(dev_d) >= 1`:
        // given `rem = 1 - (theta + norm_err) > 0`, `2*sqrt(dev_d) >= rem  <==>  4*dev_d >= rem^2`.
        let sqrt_exceeded = if !linear_exceeded && !dev_d.is_zero() {
            let rem = one.sub(&linear_err);
            let rem_sq = rem.mul(&rem);
            dev_d.mul_u128(4).cmp_rat(&rem_sq) != std::cmp::Ordering::Less
        } else {
            false
        };
        if linear_exceeded || sqrt_exceeded {
            return Err(Refusal::new(
                "E:error-budget-exceeded",
                RefusalClass::Limit,
                format!(
                    "CompPlanIR {:?} total channel error >= 1 (theta={}/{}, dev_d={}/{}, norm={}/{}, rotations={}, prep_err_rots={})",
                    ir.plan_id,
                    theta.num,
                    theta.den,
                    dev_d.num,
                    dev_d.den,
                    norm_err.num,
                    norm_err.den,
                    rot_count,
                    prep_err_rots,
                ),
            ));
        }
    }

    // Charge resident phase-gradient catalyst ancilla qubits into live_q, disjoint_q,
    // and ancilla.catalytic_resident whenever catalyst-backed rotation pricing prices > 0 rotations.
    if compiled.ty.cost.rotations > 0 {
        // The site kicks hold the catalyst wires for the whole plan and one site's
        // carries while it runs; both sit on top of the plan's own peak.
        let (cat_resident_q, site_transient_q) = match site {
            Some((_, _, resident, transient)) => (resident, transient),
            None => (0, 0),
        };
        let cat_ancilla_q = cat_resident_q + site_transient_q;
        if site_transient_q > 0 {
            let anc = &mut compiled.ty.ancilla;
            anc.clean_peak = anc.clean_peak.checked_add(site_transient_q).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "clean_peak site overflow")
            })?;
            anc.clean_disjoint = anc.clean_disjoint.checked_add(site_transient_q).ok_or_else(|| {
                Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "clean_disjoint site overflow")
            })?;
        }
        if cat_ancilla_q > 0 {
            compiled.ty.ancilla.catalytic_resident = compiled
                .ty
                .ancilla
                .catalytic_resident
                .checked_add(cat_resident_q)
                .ok_or_else(|| {
                    Refusal::new(
                        "E:comp-plan-overflow",
                        RefusalClass::Limit,
                        "catalytic_resident ancilla overflow",
                    )
                })?;
            compiled.ty.cost.live_q = compiled
                .ty
                .cost
                .live_q
                .checked_add(cat_ancilla_q)
                .ok_or_else(|| {
                    Refusal::new(
                        "E:comp-plan-overflow",
                        RefusalClass::Limit,
                        "live_q catalyst ancilla overflow",
                    )
                })?;
            compiled.ty.cost.disjoint_q = compiled
                .ty
                .cost
                .disjoint_q
                .checked_add(cat_ancilla_q)
                .ok_or_else(|| {
                    Refusal::new(
                        "E:comp-plan-overflow",
                        RefusalClass::Limit,
                        "disjoint_q catalyst ancilla overflow",
                    )
                })?;
            compiled.ty.cost.forward_extent_q = compiled
                .ty
                .cost
                .forward_extent_q
                .checked_add(cat_ancilla_q)
                .ok_or_else(|| {
                    Refusal::new(
                        "E:comp-plan-overflow",
                        RefusalClass::Limit,
                        "forward_extent_q catalyst ancilla overflow",
                    )
                })?;
        }
    }

    let t_and = compiled.ty.cost.and_pairs.checked_mul(4).ok_or_else(|| {
        Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "t_and overflow")
    })?;
    let t_ccx = compiled
        .ty
        .cost
        .toffoli_ccx
        .checked_mul(ir.toffoli_to_t as u128)
        .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "t_ccx overflow"))?;
    let t_arith = t_and
        .checked_add(t_ccx)
        .and_then(|v| v.checked_add(compiled.ty.cost.t_single))
        .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "t_arith overflow"))?;
    let t_total_upper = t_arith
        .checked_add(rot_price.total_t_ceil)
        .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "t_total_upper overflow"))?;
    let qt_arith = (compiled.ty.cost.live_q as u128)
        .checked_mul(t_arith)
        .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "qt_arith overflow"))?;
    let qt_total_upper = (compiled.ty.cost.live_q as u128)
        .checked_mul(t_total_upper)
        .ok_or_else(|| Refusal::new("E:comp-plan-overflow", RefusalClass::Limit, "qt_total_upper overflow"))?;

    let metric_bases = compiled.ty.cost.bases;
    metric_bases.validate_core_priced()?;
    let aggregate_cost_basis: CostBasis = metric_bases.aggregate_basis();
    let used_fallback = compiled.ty.cert.used_fallback;
    let mx_unverified = compiled.ty.context.uses_midcircuit_mx
        && compiled.ty.context.phase_verifier == PhaseVerifierKind::None;

    if !rns_arith_s5_core::unified_assurance_ceiling_ok(
        ir.claimed_assurance.rank(),
        aggregate_cost_basis.rank(),
        used_fallback,
        mx_unverified,
        ctx.max_coercion_tier,
    ) {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            format!(
                "CompPlanIR {:?} claimed {:?} violates unified_assurance_ceiling_ok (agg_basis={:?}, max_coercion_tier={}, used_fallback={})",
                ir.plan_id, ir.claimed_assurance, aggregate_cost_basis, ctx.max_coercion_tier, used_fallback
            ),
        ));
    }
    let basis_cap = if aggregate_cost_basis.rank() <= 1 {
        0u8
    } else if aggregate_cost_basis.rank() == 2
        || ctx.max_coercion_tier == 2
        || mx_unverified
        || !compiled.ty.ancilla.restoration_verified
    {
        2u8
    } else if used_fallback {
        4u8
    } else {
        5u8
    };
    let rot_max_assurance = if compiled.ty.cost.rotations > 0 {
        ir.rotation_pricing.max_assurance_grade(rot_price.basis)
    } else {
        AssuranceGrade::S5
    };
    // Bound composite ceiling by min(basis_cap, component ceiling, component grade, rot_max_assurance).
    let max_assurance = grade_from_rank(
        basis_cap
            .min(compiled.ty.cert.ceiling.rank())
            .min(compiled.ty.cert.grade.rank())
            .min(rot_max_assurance.rank()),
    );
    if ir.claimed_assurance.rank() > max_assurance.rank() {
        return Err(Refusal::new(
            "E:assurance-promotion",
            RefusalClass::Rejection,
            format!(
                "CompPlanIR {:?} claimed {:?} exceeds component ceiling {:?}",
                ir.plan_id, ir.claimed_assurance, max_assurance
            ),
        ));
    }
    compiled.ty.cert.grade = ir.claimed_assurance;
    compiled.ty.cert.ceiling = max_assurance;

    let plan_bytes = serde_json::to_vec(ir).expect("CompPlanIR serialization is infallible");
    let ctrl_bytes =
        serde_json::to_vec(&ctx.control_trace).expect("control trace serialization is infallible");

    Ok(CompPlanReport {
        schema: "forshor.comp_plan.report/v1".to_string(),
        plan_id: ir.plan_id.clone(),
        algorithm: ir.algorithm.clone(),
        plan_sha256: sha256_hex(&plan_bytes),
        ordered_control_digest: sha256_hex(&ctrl_bytes),
        leaf_count: ctx.leaf_count,
        max_coercion_tier: ctx.max_coercion_tier,
        coercion_edges: ctx.coercion_edges,
        compiled_ty: compiled.ty,
        sym_cost_folded: compiled.sym,
        toffoli_to_t: ir.toffoli_to_t,
        t_arith,
        rotation_price: rot_price,
        t_total_upper,
        qt_arith,
        qt_total_upper,
        metric_bases,
        aggregate_cost_basis,
        assurance_grade: ir.claimed_assurance,
        max_assurance,
        used_fallback,
        c_post: "UNPRICED".to_string(),
    })
}

pub fn legacy_comp_plan_fold() {
    #[cfg(feature = "trap-legacy-fold")]
    panic!("LEGACY_FOLD_REACHED(forshor_cost): comp_plan::legacy_comp_plan_fold");
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{CtrlPin, ErrorChannel, MetricBasisVec, RegisterSig, WireBinding};

    fn make_leaf(
        id: &str,
        and_pairs: u128,
        rotations: u128,
        controlled_t_delta: Option<u64>,
        pre_controlled: bool,
    ) -> CompNode {
        let pin = RegisterPin {
            name: "x".into(),
            encoding: RegisterEncoding::Unsigned { width: 16 },
            width: 16,
            polarity: WirePolarity::InPlace,
        };
        let ty = SubroutineTy {
            domain: RegisterSig {
                pins: vec![pin.clone()],
            },
            codomain: RegisterSig { pins: vec![pin] },
            context: ContextAlgebra {
                supports_coherent_control: true,
                global_phase_exact: true,
                supports_adjoint: true,
                uses_midcircuit_mx: false,
                phase_verifier: PhaseVerifierKind::None,
            },
            ancilla: AncillaDiscipline {
                clean_peak: 0,
                clean_disjoint: 0,
                dirty_borrowed: 0,
                catalytic_resident: 0,
                measured_scratch: 0,
                restoration_verified: true,
            },
            error: ErrorChannel {
                rot_count: rotations,
                ..ErrorChannel::exact_zero()
            },
            cost: CostAlgebra {
                and_pairs,
                toffoli_ccx: 0,
                t_single: 0,
                rotations,
                t_rot_num: "0".into(),
                t_rot_den: "1".into(),
                clifford_1q: 0,
                clifford_2q: 0,
                meas_mx: 0,
                live_q: 16,
                disjoint_q: 16,
                forward_extent_q: 16,
                c_post: "UNPRICED".into(),
                bases: MetricBasisVec::exact_all_cpost_unpriced(),
            },
            cert: AssuranceCert {
                grade: AssuranceGrade::S5,
                ceiling: AssuranceGrade::S5,
                used_fallback: false,
                kernel_crate: "rns_arith_s5_core".into(),
                binding_sha256: "a".repeat(64),
            },
        };
        CompNode::Leaf {
            id: id.into(),
            provider_id: "test/leaf@1.0".into(),
            variant: "default".into(),
            params: BTreeMap::new(),
            wires: vec![WireBinding {
                wire: "x".into(),
                encoding: RegisterEncoding::Unsigned { width: 16 },
                width: 16,
                polarity: WirePolarity::InPlace,
            }],
            ty,
            sym_cost: SymCostSpec {
                ands: SymExpr::c(and_pairs as i64),
                toffoli: SymExpr::c(0),
                rotations: SymExpr::c(rotations as i64),
                live_q: SymExpr::c(16),
                disjoint_q: SymExpr::c(16),
                clifford_1q: None,
                clifford_2q: None,
                meas_mx: None,
            },
            has_normalizer: false,
            fixed_torus_unit: false,
            controlled_t_delta,
            pre_controlled,
            rotation_gate: Default::default(),
        }
    }

    fn make_plan(
        root: CompNode,
        rotation_pricing: RotationPricingMode,
        eps_num: &str,
        eps_den: &str,
        claimed_assurance: AssuranceGrade,
    ) -> CompPlanIR {
        CompPlanIR {
            schema: COMP_PLAN_SCHEMA.into(),
            plan_id: "comp_plan_test".into(),
            algorithm: "shor".into(),
            allow_torus_encoding: true,
            toffoli_to_t: 4,
            rotation_pricing,
            rot_eps_num: eps_num.into(),
            rot_eps_den: eps_den.into(),
            env: BTreeMap::new(),
            claimed_assurance,
            root,
        }
    }

    #[test]
    fn comp_plan_composes_rotation_and_catalyst_prep_error_and_refuses_budget_exceeded() {
        // 100 rotations + (24 - 3) = 21 catalyst prep rotations = 121 total error rotations.
        // At eps = 1/1000: 5 / 2^48 < 1/1000 holds, total theta_op = 121/1000 < 1 -> accepted at S4!
        let ok_ir = make_plan(
            make_leaf("r1", 10, 100, None, false),
            RotationPricingMode::MixedRoundingB1 {
                precision_bits: 24,
                catalyst_bits: 24,
                fresh_rng: true,
            },
            "1",
            "1000",
            AssuranceGrade::S4,
        );
        let rep = compile_comp_plan(&ok_ir).expect("valid mixed rounding error budget");
        assert_eq!(rep.compiled_ty.error.theta_op.num, "121");
        assert_eq!(rep.compiled_ty.error.theta_op.den, "1000");
        assert_eq!(rep.compiled_ty.error.rot_count, 121);
        assert_eq!(rep.compiled_ty.error.eps_rot.num, "1");
        assert_eq!(rep.compiled_ty.error.eps_rot.den, "1000");

        // At eps = 1/120: 100/120 < 1 alone, BUT including (24 - 3) = 21 catalyst prep error
        // yields 121/120 >= 1 -> MUST refuse fail-closed with E:error-budget-exceeded!
        let bad_prep_ir = make_plan(
            make_leaf("r2", 10, 100, None, false),
            RotationPricingMode::MixedRoundingB1 {
                precision_bits: 24,
                catalyst_bits: 24,
                fresh_rng: true,
            },
            "1",
            "120",
            AssuranceGrade::S4,
        );
        assert_eq!(
            compile_comp_plan(&bad_prep_ir).unwrap_err().code,
            "E:error-budget-exceeded"
        );

        // Fresh RNG = false MUST refuse fail-closed with E:seed-not-fresh!
        let stale_ir = make_plan(
            make_leaf("r3", 10, 100, None, false),
            RotationPricingMode::MixedRoundingB1 {
                precision_bits: 24,
                catalyst_bits: 24,
                fresh_rng: false,
            },
            "1",
            "1000000",
            AssuranceGrade::S4,
        );
        assert_eq!(
            compile_comp_plan(&stale_ir).unwrap_err().code,
            "E:seed-not-fresh"
        );

        // Generic mode: 1000 rotations at eps = 1/1000 -> total error = 1/1 >= 1 -> E:error-budget-exceeded!
        let bad_rs_ir = make_plan(
            make_leaf("r4", 10, 1000, None, false),
            RotationPricingMode::RossSelingerFit,
            "1",
            "1000",
            AssuranceGrade::S5,
        );
        assert_eq!(
            compile_comp_plan(&bad_rs_ir).unwrap_err().code,
            "E:error-budget-exceeded"
        );
    }

    fn ctrl_rotations(gate: forshor_schema::RotationGate, n: u128, pre: bool) -> (u128, u128, u128) {
        let mut leaf = make_leaf("rot", 10, n, Some(5), pre);
        if let CompNode::Leaf { rotation_gate, .. } = &mut leaf {
            *rotation_gate = gate;
        }
        let plan = make_plan(
            CompNode::Ctrl {
                id: "c".into(),
                controls: vec![CtrlPin { wire: "c0".into(), polarity: true }],
                body: Box::new(leaf),
            },
            RotationPricingMode::RossSelingerFit,
            "1",
            "1000000",
            AssuranceGrade::S2,
        );
        let rep = compile_comp_plan(&plan).expect("controlled rotation leaf");
        (
            rep.compiled_ty.cost.rotations,
            rep.compiled_ty.error.rot_count,
            rep.compiled_ty.cost.clifford_2q,
        )
    }

    #[test]
    fn controlled_rz_bills_two_words_two_items() {
        assert_eq!(ctrl_rotations(forshor_schema::RotationGate::Rz, 7, false), (14, 14, 14));
    }

    #[test]
    fn controlled_phase_bills_three_words_three_items() {
        assert_eq!(ctrl_rotations(forshor_schema::RotationGate::Phase, 7, false), (21, 21, 14));
        assert_eq!(ctrl_rotations(Default::default(), 7, false), (21, 21, 14));
    }

    #[test]
    fn controlled_word_is_never_one_word_and_exact_phase_does_not_lower_the_bill() {
        for gate in [forshor_schema::RotationGate::Rz, forshor_schema::RotationGate::Phase] {
            let (words, items, cnots) = ctrl_rotations(gate, 5, false);
            assert!(words >= 10 && items == words && cnots == 10);
        }
        assert_eq!(ctrl_rotations(forshor_schema::RotationGate::Phase, 7, true), (7, 7, 0));
    }

    #[test]
    fn repeat_multiplies_controlled_rotations_and_ctrl_t_delta() {
        let mut leaf = make_leaf("rot", 10, 4, Some(6), false);
        if let CompNode::Leaf { rotation_gate, .. } = &mut leaf {
            *rotation_gate = forshor_schema::RotationGate::Phase;
        }
        let rep_node = CompNode::Repeat {
            id: "rep".into(),
            count: SymExpr::c(3),
            pebble: None,
            body: Box::new(leaf),
        };
        let plan = make_plan(
            CompNode::Ctrl {
                id: "c".into(),
                controls: vec![CtrlPin { wire: "c0".into(), polarity: true }],
                body: Box::new(rep_node),
            },
            RotationPricingMode::RossSelingerFit,
            "1",
            "1000000",
            AssuranceGrade::S5,
        );
        let rep = compile_comp_plan(&plan).expect("ctrl over repeat");
        assert_eq!(rep.compiled_ty.cost.rotations, 3 * 4 * 3);
        assert_eq!(rep.compiled_ty.error.rot_count, 3 * 4 * 3);
        assert_eq!(rep.compiled_ty.cost.clifford_2q, 3 * 4 * 2);
        assert_eq!(rep.compiled_ty.cost.t_single, 3 * 6);
        assert_eq!(rep.t_arith, 3 * 10 * 4 + 3 * 6);
    }

    #[test]
    fn single_ctrl_prevents_free_control_spoofing_and_charges_attested_delta() {
        let ctrl_pin = vec![CtrlPin {
            wire: "c0".into(),
            polarity: true,
        }];

        // 1. Unattested k=1 Ctrl around a non-trivial leaf claiming S5 -> refused (E:assurance-promotion)!
        let unattested_s5 = make_plan(
            CompNode::Ctrl {
                id: "ctrl_unatt".into(),
                controls: ctrl_pin.clone(),
                body: Box::new(make_leaf("body1", 10, 0, None, false)),
            },
            RotationPricingMode::RossSelingerFit,
            "1",
            "1000000",
            AssuranceGrade::S5,
        );
        assert_eq!(
            compile_comp_plan(&unattested_s5).unwrap_err().code,
            "E:assurance-promotion"
        );

        // 2. Same unattested k=1 Ctrl at S2 -> accepted honestly as CostBasis::Model / max S2!
        let unattested_s2 = make_plan(
            CompNode::Ctrl {
                id: "ctrl_unatt_s2".into(),
                controls: ctrl_pin.clone(),
                body: Box::new(make_leaf("body2", 10, 0, None, false)),
            },
            RotationPricingMode::RossSelingerFit,
            "1",
            "1000000",
            AssuranceGrade::S2,
        );
        let rep_s2 = compile_comp_plan(&unattested_s2).expect("honest S2 unattested ctrl");
        assert_eq!(rep_s2.aggregate_cost_basis, CostBasis::Model);
        assert_eq!(rep_s2.max_assurance, AssuranceGrade::S2);

        // 3. Attested controlled_t_delta=40 charges +40 T into t_arith and preserves S5/EXACT!
        let attested_delta = make_plan(
            CompNode::Ctrl {
                id: "ctrl_delta".into(),
                controls: ctrl_pin.clone(),
                body: Box::new(make_leaf("body3", 10, 0, Some(40), false)),
            },
            RotationPricingMode::RossSelingerFit,
            "1",
            "1000000",
            AssuranceGrade::S5,
        );
        let rep_delta = compile_comp_plan(&attested_delta).expect("attested delta ctrl");
        assert_eq!(rep_delta.t_arith, 10 * 4 + 40);
        assert_eq!(rep_delta.aggregate_cost_basis, CostBasis::Exact);
        assert_eq!(rep_delta.max_assurance, AssuranceGrade::S5);

        // 4. Explicit pre_controlled=true preserves S5/EXACT without double-charging!
        let pre_ctrl = make_plan(
            CompNode::Ctrl {
                id: "ctrl_pre".into(),
                controls: ctrl_pin,
                body: Box::new(make_leaf("body4", 10, 0, None, true)),
            },
            RotationPricingMode::RossSelingerFit,
            "1",
            "1000000",
            AssuranceGrade::S5,
        );
        let rep_pre = compile_comp_plan(&pre_ctrl).expect("pre_controlled ctrl");
        assert_eq!(rep_pre.t_arith, 40);
        assert_eq!(rep_pre.max_assurance, AssuranceGrade::S5);

        // 5. Nested Ctrl(c1, Ctrl(c0, pre_controlled)) charges 1 extra fan-in AND pair!
        let nested = make_plan(
            CompNode::Ctrl {
                id: "ctrl_outer".into(),
                controls: vec![CtrlPin {
                    wire: "c1".into(),
                    polarity: true,
                }],
                body: Box::new(CompNode::Ctrl {
                    id: "ctrl_inner".into(),
                    controls: vec![CtrlPin {
                        wire: "c0".into(),
                        polarity: true,
                    }],
                    body: Box::new(make_leaf("body5", 10, 0, None, true)),
                }),
            },
            RotationPricingMode::RossSelingerFit,
            "1",
            "1000000",
            AssuranceGrade::S5,
        );
        let rep_nested = compile_comp_plan(&nested).expect("nested ctrl");
        assert_eq!(rep_nested.compiled_ty.cost.and_pairs, 11);
        assert_eq!(rep_nested.t_arith, 44);
    }

    #[cfg(feature = "trap-legacy-fold")]
    #[test]
    #[should_panic(expected = "LEGACY_FOLD_REACHED")]
    fn comp_plan_legacy_fold_is_trapped() {
        legacy_comp_plan_fold();
    }
}
