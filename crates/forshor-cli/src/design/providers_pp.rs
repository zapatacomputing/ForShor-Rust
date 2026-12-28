//! Node-cost providers of the product boards: the grid leaf, a band node's own
//! adders and negations, and the operand registers the whole circuit holds.
//!
//! Every price here is the count of one real circuit, taken from the same
//! verified tariffs the structural validator uses (`tariffs::add_circuit`,
//! `tariffs::negation`, `forshor_product::leaf_tariff_rect`,
//! `forshor_product::leaf_need_rect`), and the same per-rotation law
//! (`forshor_product::rs_t_per_rotation`). The providers never compose each
//! other: composition is the design fold's job.

use forshor_components::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry};
use forshor_schema::design_tree::Node;
use forshor_schema::rational::Rational;
use forshor_schema::{Refusal, RefusalClass};
use num_bigint::BigUint;
use serde_json::Value;

/// The grid leaf of a PhaseProduct design.
pub const PP_LEAF: &str = "pp.leaf";
/// The grid leaf of a PhaseTripleProduct design.
pub const PTP_LEAF: &str = "ptp.leaf";
/// A band node's own adders and negations, without its growth-bit reserve
/// (the design tree's `TreeNode` frame carries that).
pub const BAND_OWN: &str = "pp.band_own";
/// The operand registers the whole product circuit holds resident.
pub const OPERANDS: &str = "pp.operands";

/// The rotation group every product-grid rotation belongs to.
pub const ROTATION_GROUP: &str = "ross_selinger";

/// A provider was handed a node it cannot price (a malformed or out-of-range
/// parameter, or a failure budget whose epsilon is not a unit fraction).
pub const DESIGN_PRICE_UNSUPPORTED: &str = "design_price_unsupported";

fn unsupported(reason: impl Into<String>) -> Refusal {
    Refusal::new(DESIGN_PRICE_UNSUPPORTED, RefusalClass::Stop, reason)
}

/// The registry of this board's node-cost providers.
pub fn registry() -> Registry {
    let mut reg = Registry::new();
    let providers: Vec<Box<dyn NodeCostProvider>> = vec![
        Box::new(LeafProvider { id: PP_LEAF, triple: false }),
        Box::new(LeafProvider { id: PTP_LEAF, triple: true }),
        Box::new(BandOwnProvider),
        Box::new(OperandsProvider),
    ];
    for p in providers {
        reg.register(p).expect("each product provider is registered once");
    }
    reg
}

/// `widths` of a node, as `u32` operand widths.
fn widths(node: &Node) -> Result<Vec<u32>, Refusal> {
    let list = node
        .params
        .get("widths")
        .and_then(Value::as_array)
        .ok_or_else(|| unsupported(format!("node {:?} has no widths", node.provider)))?;
    list.iter()
        .map(|v| {
            v.as_u64()
                .and_then(|w| u32::try_from(w).ok())
                .filter(|w| *w > 0)
                .ok_or_else(|| unsupported(format!("node {:?} has a bad operand width", node.provider)))
        })
        .collect()
}

fn flag(node: &Node, key: &str) -> bool {
    node.params.get(key) == Some(&Value::Bool(true))
}

/// The exact T of `base` Toffoli-class units and `rotations` rotations, where
/// each rotation is synthesized to `eps = delta / (2 * groups)` over the whole
/// design (the board's standard pool: `1 / (200 * rotations)` at `delta = 1e-2`).
fn exact_t(base: u128, rotations: u128, ctx: &Ctx) -> Result<Rational, Refusal> {
    let t_base = Rational::from_int(base.checked_mul(4).ok_or_else(|| unsupported("base T overflow"))?);
    if rotations == 0 {
        return Ok(t_base);
    }
    let groups = ctx
        .rotation_groups
        .get(ROTATION_GROUP)
        .copied()
        .filter(|g| *g > 0)
        .ok_or_else(|| unsupported("a rotation node priced with no rotation group"))?;
    // eps = delta / (2 * groups), so 1 / eps = 2 * groups * delta_den / delta_num.
    let inv_eps_num = BigUint::from(2u8) * BigUint::from(groups) * ctx.delta.den();
    if ctx.delta.num() == &BigUint::from(0u8) || &inv_eps_num % ctx.delta.num() != BigUint::from(0u8)
    {
        return Err(unsupported(
            "this failure budget does not give an integer 1 / eps for the rotation pool",
        ));
    }
    let inv_eps = inv_eps_num / ctx.delta.num();
    let (eff_num, eff_den) = forshor_product::rs_t_per_rotation(&inv_eps);
    let per_rotation = Rational::new(eff_num, eff_den).map_err(unsupported)?;
    Ok(t_base.add(&per_rotation.checked_mul_int(rotations)))
}

/// The priced product leaf: one signed product circuit over its operands.
struct LeafProvider {
    id: &'static str,
    triple: bool,
}

impl LeafProvider {
    fn tariff(&self, node: &Node) -> Result<(Vec<u32>, (u64, u64, u64)), Refusal> {
        let w = widths(node)?;
        if w.len() != if self.triple { 3 } else { 2 } {
            return Err(unsupported(format!("leaf {:?} has the wrong operand count", self.id)));
        }
        Ok((w.clone(), forshor_product::leaf_tariff_rect(&w, self.triple)))
    }
}

impl NodeCostProvider for LeafProvider {
    fn id(&self) -> &'static str {
        self.id
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        let (_, (_, _, rotations)) = self.tariff(node)?;
        Ok(NodeShape {
            rotations: u128::from(rotations),
            group: Some(ROTATION_GROUP.to_owned()),
        })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let (w, (toffoli, ands, rotations)) = self.tariff(node)?;
        let units = u128::from(toffoli) + u128::from(ands);
        // Q and T of a leaf come from the same circuit: its own ancillas.
        let peak = forshor_product::leaf_need_rect(&w, self.triple);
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

/// A band node's own operations, priced at the node's own working widths. Its
/// peak is the widest single operation's clean ancillas: the operations run one
/// at a time, under the growth bits the enclosing `TreeNode` frame holds.
struct BandOwnProvider;

impl BandOwnProvider {
    fn cost(&self, node: &Node) -> Result<(u64, u64, u64), Refusal> {
        let commons = widths(node)?;
        let ops = node
            .params
            .get("ops")
            .and_then(Value::as_array)
            .ok_or_else(|| unsupported("a band node carries no operation list"))?;
        let scratch_negation = flag(node, "scratch_negation");
        let sliced_add = flag(node, "sliced_add");
        let gidney = node.params.get("adder") == Some(&Value::String("gidney".to_owned()));
        let (mut toffoli, mut ands, mut own) = (0u64, 0u64, 0u64);
        for w in commons {
            for op in ops {
                let op = op
                    .as_array()
                    .ok_or_else(|| unsupported("a band operation is not a list"))?;
                let code = op.first().and_then(Value::as_u64);
                match code {
                    // Negation: complement, then one increment on a borrowed bit.
                    Some(2) => {
                        toffoli = toffoli
                            .checked_add(tariffs::negation(w, scratch_negation))
                            .ok_or_else(|| unsupported("band negation overflow"))?;
                        own = own.max(if scratch_negation { u64::from(w) + 1 } else { 1 });
                    }
                    // One in-place addition of this node's working width.
                    Some(3) => {
                        let shift = op.get(4).and_then(Value::as_u64).unwrap_or(0);
                        let shift = u32::try_from(shift)
                            .map_err(|_| unsupported("band addition shift out of range"))?;
                        let (units, ancilla) = tariffs::add_circuit(w, shift, sliced_add, gidney);
                        ands = ands
                            .checked_add(units)
                            .ok_or_else(|| unsupported("band addition overflow"))?;
                        own = own.max(ancilla);
                    }
                    _ => (),
                }
            }
        }
        Ok((toffoli, ands, own))
    }
}

impl NodeCostProvider for BandOwnProvider {
    fn id(&self) -> &'static str {
        BAND_OWN
    }

    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape { rotations: 0, group: None })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let (toffoli, ands, own) = self.cost(node)?;
        let units = u128::from(toffoli) + u128::from(ands);
        Ok(NodePrice {
            t: exact_t(units, 0, ctx)?,
            toffoli: units,
            peak: own,
            live: own,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

/// The operand registers: held for the whole circuit, so they are resident
/// (`live = peak`) and every other part runs beside them.
struct OperandsProvider;

impl NodeCostProvider for OperandsProvider {
    fn id(&self) -> &'static str {
        OPERANDS
    }

    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape { rotations: 0, group: None })
    }

    fn price(&self, node: &Node, _ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let mut held = 0u64;
        for w in widths(node)? {
            held = held
                .checked_add(u64::from(w))
                .ok_or_else(|| unsupported("operand width overflow"))?;
        }
        Ok(NodePrice {
            t: Rational::from_int(0),
            toffoli: 0,
            peak: held,
            live: held,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    fn node(provider: &str, params: Vec<(&str, Value)>) -> Node {
        Node {
            provider: provider.to_owned(),
            params: params.into_iter().map(|(k, v)| (k.to_owned(), v)).collect(),
            coherent: true,
            adjointable: true,
        }
    }

    fn ctx(rotations: u128) -> Ctx {
        Ctx {
            controlled: false,
            overlay: None,
            delta: Rational::new(BigUint::from(1u8), BigUint::from(100u8)).unwrap(),
            rotation_groups: BTreeMap::from([(ROTATION_GROUP.to_owned(), rotations)]),
            multiplicity: 1,
            geometry: None,
        }
    }

    #[test]
    fn a_leaf_is_priced_as_its_own_circuit() {
        let reg = registry();
        let leaf = node(PP_LEAF, vec![("widths", serde_json::json!([8, 8]))]);
        let p = reg.get(PP_LEAF).unwrap().price(&leaf, &ctx(16)).unwrap();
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
        assert_eq!(
            reg.get(PP_LEAF).unwrap().shape(&leaf).unwrap(),
            NodeShape { rotations: 16, group: Some(ROTATION_GROUP.to_owned()) }
        );
    }

    #[test]
    fn band_own_holds_one_operation_at_a_time() {
        let reg = registry();
        // Two adds of width 9 and one negation: units add, ancillas do not.
        let own = node(
            BAND_OWN,
            vec![
                ("widths", serde_json::json!([9, 9])),
                ("ops", serde_json::json!([[3, 1, 0, 0, 0], [3, 1, 2, 0, 0], [2, 1]])),
            ],
        );
        let p = reg.get(BAND_OWN).unwrap().price(&own, &ctx(1)).unwrap();
        let (units, ancilla) = tariffs::add_circuit(9, 0, false, false);
        let per_side = 2 * units + tariffs::negation(9, false);
        assert_eq!(p.toffoli, u128::from(2 * per_side));
        assert_eq!(p.peak, ancilla.max(1));
        assert_eq!(p.live, p.peak);
        assert_eq!(p.t, Rational::from_int(4 * u128::from(2 * per_side)));
    }

    #[test]
    fn operands_are_resident_for_the_whole_circuit() {
        let reg = registry();
        let n = node(OPERANDS, vec![("widths", serde_json::json!([2048, 2048, 2048]))]);
        let p = reg.get(OPERANDS).unwrap().price(&n, &ctx(1)).unwrap();
        assert_eq!((p.peak, p.live, p.toffoli), (6144, 6144, 0));
        assert_eq!(p.t, Rational::from_int(0));
    }

    #[test]
    fn a_bad_width_is_refused_not_guessed() {
        let reg = registry();
        let bad = node(PP_LEAF, vec![("widths", serde_json::json!([0, 8]))]);
        let r = reg.get(PP_LEAF).unwrap().price(&bad, &ctx(1)).unwrap_err();
        assert_eq!(r.code, DESIGN_PRICE_UNSUPPORTED);
        let missing = node(BAND_OWN, vec![("widths", serde_json::json!([4, 4]))]);
        assert_eq!(
            reg.get(BAND_OWN).unwrap().price(&missing, &ctx(1)).unwrap_err().code,
            DESIGN_PRICE_UNSUPPORTED
        );
    }
}
