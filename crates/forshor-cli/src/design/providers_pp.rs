//! Node-cost providers of the PhaseProduct board: the signed product leaf, the
//! adder and the negation a band node runs, and the operand registers the whole
//! circuit holds.
//!
//! Every price here is the count of one real circuit, taken from the same
//! verified tariffs the structural validator uses (`tariffs::add_circuit`,
//! `tariffs::negation`, `forshor_product::leaf_tariff_rect`,
//! `forshor_product::leaf_need_rect`), and the same per-rotation law
//! (`forshor_product::rs_t_per_rotation`). Each provider states its counts per
//! occurrence in its node shape (`toffoli`, `and`, `leaves`, and its rotations),
//! so the board's published counts come from the same design pass as its cost.
//! The providers never compose each other: composition is the design fold's job.
//!
//! A controlled occurrence would be priced by the provider's own controlled
//! construction. None of these providers has one yet, so each refuses a
//! controlled context rather than derive one from its body.

use forshor_components::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry};
use forshor_provider_adder_takahashi_dirty::TakahashiDirtyAdder;
use forshor_schema::design_tree::Node;
use forshor_schema::rational::Rational;
use forshor_schema::rotation_pricing::{controlled_rotation, ControlledKind};
use forshor_schema::{Refusal, RefusalClass};
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::Value;
use std::collections::BTreeMap;

/// The signed product leaf of a PhaseProduct design.
pub const PP_SIGNED_LEAF: &str = "pp.signed_leaf";
/// The signed product leaf of a PhaseTripleProduct design.
pub const PTP_SIGNED_LEAF: &str = "ptp.signed_triple";
/// One in-place addition of a band node's working width.
pub const ADDER: &str = "adder.template";
/// One negation of a band node's working width.
pub const NEGATE: &str = "negate.template";
/// The operand registers the whole product circuit holds resident.
pub const OPERANDS: &str = "pp.operands";

/// The rotation group every product-grid rotation belongs to.
pub const ROTATION_GROUP: &str = "ross_selinger";

/// A provider was handed a node it cannot price (a malformed or out-of-range
/// parameter, or a context it has no construction for).
pub const DESIGN_PRICE_UNSUPPORTED: &str = "design_price_unsupported";

pub(super) fn unsupported(reason: impl Into<String>) -> Refusal {
    Refusal::new(DESIGN_PRICE_UNSUPPORTED, RefusalClass::Stop, reason)
}

/// The registry of this board's node-cost providers.
pub fn registry() -> Registry {
    let mut reg = Registry::new();
    let providers: Vec<Box<dyn NodeCostProvider>> = vec![
        Box::new(SignedLeaf),
        Box::new(SignedTripleLeaf),
        Box::new(Adder),
        Box::new(Negate),
        Box::new(Operands),
        Box::new(TakahashiDirtyAdder::default()),
    ];
    for p in providers {
        reg.register(p).expect("each product provider is registered once");
    }
    reg
}

pub(super) fn counts(items: &[(&str, u64)]) -> BTreeMap<String, u128> {
    items.iter().map(|(k, v)| ((*k).to_owned(), u128::from(*v))).collect()
}

fn uncontrolled(id: &str, ctx: &Ctx) -> Result<(), Refusal> {
    if ctx.controlled {
        return Err(unsupported(format!("{id} has no controlled construction priced yet")));
    }
    Ok(())
}

/// `widths` of a node, as `u32` operand widths.
fn widths(node: &Node) -> Result<Vec<u32>, Refusal> {
    let list = node
        .params
        .get("widths")
        .and_then(Value::as_array)
        .ok_or_else(|| unsupported(format!("node {:?} has no widths", node.provider)))?;
    list.iter().map(|v| width_of(node, v)).collect()
}

fn width_of(node: &Node, v: &Value) -> Result<u32, Refusal> {
    v.as_u64()
        .and_then(|w| u32::try_from(w).ok())
        .filter(|w| *w > 0)
        .ok_or_else(|| unsupported(format!("node {:?} has a bad operand width", node.provider)))
}

fn width(node: &Node) -> Result<u32, Refusal> {
    let v = node
        .params
        .get("width")
        .ok_or_else(|| unsupported(format!("node {:?} has no width", node.provider)))?;
    width_of(node, v)
}

fn flag(node: &Node, key: &str) -> bool {
    node.params.get(key) == Some(&Value::Bool(true))
}

/// The exact T of `units` Toffoli-class units and `rotations` rotations, where
/// each rotation is synthesized to `eps = delta / (2 * groups)` over the whole
/// design: `1 / (200 * rotations)` at `delta = 1e-2`. When `1 / eps` is not a
/// whole number it is rounded up, which only asks for more precision.
fn exact_t(units: u128, rotations: u128, ctx: &Ctx) -> Result<Rational, Refusal> {
    exact_t_base(units.checked_mul(4).ok_or_else(|| unsupported("base T overflow"))?, rotations, ctx)
}

/// [`exact_t`] for a block whose base T is stated directly, not as units.
pub(super) fn exact_t_base(base_t: u128, rotations: u128, ctx: &Ctx) -> Result<Rational, Refusal> {
    let t_base = Rational::from_int(base_t);
    if rotations == 0 {
        return Ok(t_base);
    }
    let groups = ctx
        .rotation_groups
        .get(ROTATION_GROUP)
        .copied()
        .filter(|g| *g > 0)
        .ok_or_else(|| unsupported("a rotation node priced with no rotation group"))?;
    if ctx.delta.num().is_zero() {
        return Err(unsupported("a zero failure budget has no rotation precision"));
    }
    // eps = delta / (2 * groups), so 1 / eps = 2 * groups * delta_den / delta_num.
    let inv_eps_num = BigUint::from(2u8) * BigUint::from(groups) * ctx.delta.den();
    let inv_eps = (&inv_eps_num + ctx.delta.num() - 1u8) / ctx.delta.num();
    let (eff_num, eff_den) = forshor_product::rs_t_per_rotation(&inv_eps);
    let per_rotation = Rational::new(eff_num, eff_den).map_err(unsupported)?;
    Ok(t_base.add(&per_rotation.checked_mul_int(rotations)))
}

/// Synthesized words of a leaf's final rotation layer. Under a control that layer
/// is built as controlled rotations: two words each, not one.
fn leaf_words(rotations: u64, controlled: bool) -> Result<u128, Refusal> {
    let n = u128::from(rotations);
    if !controlled {
        return Ok(n);
    }
    controlled_rotation(ControlledKind::Rz, n).map(|b| b.words)
}

/// The signed product leaf: one product circuit over its operands, priced as
/// that circuit (its own ancillas are its peak).
struct SignedLeaf;

impl SignedLeaf {
    fn tariff(node: &Node) -> Result<(Vec<u32>, (u64, u64, u64)), Refusal> {
        let w = widths(node)?;
        if w.len() != 2 {
            return Err(unsupported("a PhaseProduct leaf multiplies two operands"));
        }
        let t = forshor_product::leaf_tariff_rect(&w, false);
        Ok((w, t))
    }
}

impl NodeCostProvider for SignedLeaf {
    fn id(&self) -> &'static str {
        PP_SIGNED_LEAF
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        self.shape_in(node, false)
    }

    fn shape_in(&self, node: &Node, controlled: bool) -> Result<NodeShape, Refusal> {
        let (_, (toffoli, ands, rotations)) = Self::tariff(node)?;
        Ok(NodeShape {
            rotations: leaf_words(rotations, controlled)?,
            group: Some(ROTATION_GROUP.to_owned()),
            counts: counts(&[("toffoli", toffoli), ("and", ands), ("leaves", 1)]),
        })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let (w, (toffoli, ands, rotations)) = Self::tariff(node)?;
        let units = u128::from(toffoli) + u128::from(ands);
        let rotations = leaf_words(rotations, ctx.controlled)?;
        let peak = forshor_product::leaf_need_rect(&w, false);
        let t = exact_t(units, rotations, ctx)?;
        Ok(NodePrice {
            t: t.clone(),
            toffoli: units,
            peak,
            live: peak,
            errors: Vec::new(),
            leaf: Some(forshor_schema::cost::LeafItem {
                shape: w,
                form: "ordinary".to_owned(),
                count: 1,
                t_exact: t,
                peak,
            }),
        })
    }
}

/// The signed triple-product leaf: one product circuit over its three operands.
struct SignedTripleLeaf;

impl SignedTripleLeaf {
    fn tariff(node: &Node) -> Result<(Vec<u32>, (u64, u64, u64)), Refusal> {
        let w = widths(node)?;
        if w.len() != 3 {
            return Err(unsupported("a PhaseTripleProduct leaf multiplies three operands"));
        }
        let t = forshor_product::leaf_tariff_rect(&w, true);
        Ok((w, t))
    }
}

impl NodeCostProvider for SignedTripleLeaf {
    fn id(&self) -> &'static str {
        PTP_SIGNED_LEAF
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        let (_, (toffoli, ands, rotations)) = Self::tariff(node)?;
        Ok(NodeShape {
            rotations: u128::from(rotations),
            group: Some(ROTATION_GROUP.to_owned()),
            counts: counts(&[("toffoli", toffoli), ("and", ands), ("leaves", 1)]),
        })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        uncontrolled(PTP_SIGNED_LEAF, ctx)?;
        let (w, (toffoli, ands, rotations)) = Self::tariff(node)?;
        let units = u128::from(toffoli) + u128::from(ands);
        let peak = forshor_product::leaf_need_rect(&w, true);
        Ok(NodePrice {
            t: exact_t(units, u128::from(rotations), ctx)?,
            toffoli: units,
            peak,
            live: peak,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

/// One in-place addition at a band node's working width: `width`, the
/// addition's `shift`, and the request's `sliced` and `gidney` choices. Its
/// units are the board's AND count; its peak is its clean ancillas.
struct Adder;

impl Adder {
    fn circuit(node: &Node) -> Result<(u64, u64), Refusal> {
        let w = width(node)?;
        let shift = node.params.get("shift").and_then(Value::as_u64).unwrap_or(0);
        let shift = u32::try_from(shift).map_err(|_| unsupported("addition shift out of range"))?;
        Ok(tariffs::add_circuit(w, shift, flag(node, "sliced"), flag(node, "gidney")))
    }
}

impl NodeCostProvider for Adder {
    fn id(&self) -> &'static str {
        ADDER
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        let (units, _) = Self::circuit(node)?;
        Ok(NodeShape { counts: counts(&[("and", units)]), ..NodeShape::default() })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        uncontrolled(ADDER, ctx)?;
        let (units, ancilla) = Self::circuit(node)?;
        Ok(NodePrice {
            t: exact_t(u128::from(units), 0, ctx)?,
            toffoli: u128::from(units),
            peak: ancilla,
            live: ancilla,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

/// One negation at a band node's working width: complement, then one
/// increment, on a borrowed bit (`scratch` false) or on a scratch register of
/// `width + 1` bits. Its units are the board's Toffoli count.
struct Negate;

impl Negate {
    fn circuit(node: &Node) -> Result<(u64, u64), Refusal> {
        let w = width(node)?;
        let scratch = flag(node, "scratch");
        // The board holds one bit for a borrowed-bit negation at every width.
        let held = if scratch { u64::from(w) + 1 } else { 1 };
        Ok((tariffs::negation(w, scratch), held))
    }
}

impl NodeCostProvider for Negate {
    fn id(&self) -> &'static str {
        NEGATE
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        let (units, _) = Self::circuit(node)?;
        Ok(NodeShape { counts: counts(&[("toffoli", units)]), ..NodeShape::default() })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        uncontrolled(NEGATE, ctx)?;
        let (units, held) = Self::circuit(node)?;
        Ok(NodePrice {
            t: exact_t(u128::from(units), 0, ctx)?,
            toffoli: u128::from(units),
            peak: held,
            live: held,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

/// The operand registers: held for the whole circuit, so they are resident
/// (`live = peak`) and every other part runs beside them.
struct Operands;

impl NodeCostProvider for Operands {
    fn id(&self) -> &'static str {
        OPERANDS
    }

    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape::default())
    }

    fn price(&self, node: &Node, _ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let mut held = 0u64;
        for w in widths(node)? {
            held = held.checked_add(u64::from(w)).ok_or_else(|| unsupported("operand width overflow"))?;
        }
        Ok(NodePrice { t: Rational::from_int(0), toffoli: 0, peak: held, live: held, errors: Vec::new(), leaf: None })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn node(provider: &str, params: Vec<(&str, Value)>) -> Node {
        Node {
            provider: provider.to_owned(),
            params: params.into_iter().map(|(k, v)| (k.to_owned(), v)).collect(),
            coherent: true,
            adjointable: true,
        }
    }

    fn ctx_at(rotations: u128, num: u32, den: u32) -> Ctx {
        Ctx {
            controlled: false,
            overlay: None,
            delta: Rational::new(BigUint::from(num), BigUint::from(den)).unwrap(),
            rotation_groups: BTreeMap::from([(ROTATION_GROUP.to_owned(), rotations)]),
            multiplicity: 1,
            geometry: None,
        }
    }

    fn ctx(rotations: u128) -> Ctx {
        ctx_at(rotations, 1, 100)
    }

    #[test]
    fn a_leaf_is_priced_as_its_own_circuit() {
        let reg = registry();
        let leaf = node(PP_SIGNED_LEAF, vec![("widths", json!([8, 8]))]);
        let p = reg.get(PP_SIGNED_LEAF).unwrap().price(&leaf, &ctx(16)).unwrap();
        let (tof, ands, rot) = forshor_product::leaf_tariff_rect(&[8, 8], false);
        assert_eq!(rot, 16);
        assert_eq!(p.toffoli, u128::from(tof) + u128::from(ands));
        assert_eq!(p.peak, forshor_product::leaf_need_rect(&[8, 8], false));
        assert_eq!(p.live, p.peak);
        // base + rotations * the one per-rotation law, at eps = 1 / (200 * 16).
        let (n, d) = forshor_product::rs_t_per_rotation(&BigUint::from(3200u32));
        let expect = Rational::from_int(4 * (u128::from(tof) + u128::from(ands)))
            .add(&Rational::new(n, d).unwrap().checked_mul_int(16));
        assert_eq!(p.t, expect);
        let shape = reg.get(PP_SIGNED_LEAF).unwrap().shape(&leaf).unwrap();
        assert_eq!(shape.rotations, 16);
        assert_eq!(shape.group.as_deref(), Some(ROTATION_GROUP));
        assert_eq!(shape.counts, counts(&[("toffoli", tof), ("and", ands), ("leaves", 1)]));
    }

    #[test]
    fn a_controlled_leaf_bills_two_words_per_rotation() {
        let reg = registry();
        let leaf = node(PP_SIGNED_LEAF, vec![("widths", json!([8, 8]))]);
        let p = reg.get(PP_SIGNED_LEAF).unwrap();
        assert_eq!(p.shape_in(&leaf, false).unwrap().rotations, 16);
        assert_eq!(p.shape_in(&leaf, true).unwrap().rotations, 32);
        let mut c = ctx(32);
        c.controlled = true;
        let got = p.price(&leaf, &c).unwrap();
        let (tof, ands, _) = forshor_product::leaf_tariff_rect(&[8, 8], false);
        let (n, d) = forshor_product::rs_t_per_rotation(&BigUint::from(6400u32));
        let expect = Rational::from_int(4 * (u128::from(tof) + u128::from(ands)))
            .add(&Rational::new(n, d).unwrap().checked_mul_int(32));
        assert_eq!(got.t, expect);
    }

    #[test]
    fn the_rotation_precision_follows_delta() {
        let reg = registry();
        let leaf = node(PP_SIGNED_LEAF, vec![("widths", json!([8, 8]))]);
        let at = |num, den, inv_eps: u32| {
            let p = reg.get(PP_SIGNED_LEAF).unwrap().price(&leaf, &ctx_at(16, num, den)).unwrap();
            let (n, d) = forshor_product::rs_t_per_rotation(&BigUint::from(inv_eps));
            let (tof, ands, _) = forshor_product::leaf_tariff_rect(&[8, 8], false);
            let expect = Rational::from_int(4 * (u128::from(tof) + u128::from(ands)))
                .add(&Rational::new(n, d).unwrap().checked_mul_int(16));
            assert_eq!(p.t, expect, "delta {num}/{den}");
            p.t
        };
        let coarse = at(1, 100, 3200);
        let fine = at(1, 1000, 32000);
        assert!(fine > coarse);
        // 1 / eps = 32 * 100 / 3 is not whole: it is rounded up to 1067.
        at(3, 100, 1067);
    }

    #[test]
    fn adder_and_negation_are_their_own_circuits() {
        let reg = registry();
        let add = node(ADDER, vec![("width", json!(9)), ("shift", json!(2))]);
        let p = reg.get(ADDER).unwrap().price(&add, &ctx(1)).unwrap();
        let (units, anc) = tariffs::add_circuit(9, 2, false, false);
        assert_eq!((p.toffoli, p.peak, p.live), (u128::from(units), anc, anc));
        assert_eq!(reg.get(ADDER).unwrap().shape(&add).unwrap().counts, counts(&[("and", units)]));
        let neg = node(NEGATE, vec![("width", json!(9)), ("scratch", json!(true))]);
        let p = reg.get(NEGATE).unwrap().price(&neg, &ctx(1)).unwrap();
        assert_eq!((p.toffoli, p.peak), (u128::from(tariffs::negation(9, true)), 10));
        let borrowed = node(NEGATE, vec![("width", json!(3))]);
        assert_eq!(reg.get(NEGATE).unwrap().price(&borrowed, &ctx(1)).unwrap().peak, 1);
    }

    #[test]
    fn a_controlled_occurrence_is_not_derived_from_the_body() {
        let reg = registry();
        let add = node(ADDER, vec![("width", json!(9))]);
        let mut c = ctx(1);
        c.controlled = true;
        assert_eq!(reg.get(ADDER).unwrap().price(&add, &c).unwrap_err().code, DESIGN_PRICE_UNSUPPORTED);
    }

    #[test]
    fn operands_are_resident_for_the_whole_circuit() {
        let reg = registry();
        let n = node(OPERANDS, vec![("widths", json!([2048, 2048]))]);
        let p = reg.get(OPERANDS).unwrap().price(&n, &ctx(1)).unwrap();
        assert_eq!((p.peak, p.live, p.toffoli), (4096, 4096, 0));
        assert_eq!(p.t, Rational::from_int(0));
    }

    #[test]
    fn a_bad_width_is_refused_not_guessed() {
        let reg = registry();
        let bad = node(PP_SIGNED_LEAF, vec![("widths", json!([0, 8]))]);
        assert_eq!(reg.get(PP_SIGNED_LEAF).unwrap().price(&bad, &ctx(1)).unwrap_err().code, DESIGN_PRICE_UNSUPPORTED);
        let missing = node(ADDER, vec![]);
        assert_eq!(reg.get(ADDER).unwrap().price(&missing, &ctx(1)).unwrap_err().code, DESIGN_PRICE_UNSUPPORTED);
    }
}
