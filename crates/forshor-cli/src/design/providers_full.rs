//! Node-cost providers of the full order-finding board: the parts of the
//! component ledger, the registers and workspace a run holds, and the opaque
//! legacy blocks.
//!
//! A part is priced from what the ledger states for one visit of it: its base T
//! and its rotations, the rotations at the one per-rotation law
//! (`forshor_product::rs_t_per_rotation`) like every other board. The registers
//! are resident for the whole run; a workspace window is opened beside them and
//! holds nothing afterwards. A `legacy.<name>` block is an overlay this release
//! composes in one piece: it states its own qubits, base T and rotations, and the
//! provider prices exactly that. None of these providers has a controlled
//! construction, so each refuses a controlled context.

use forshor_components::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry};
use forshor_provider_adder_takahashi_dirty::TakahashiDirtyAdder;
use forshor_schema::design_tree::Node;
use forshor_schema::rational::Rational;
use forshor_schema::Refusal;
use serde_json::Value;

use super::providers_pp::{counts, exact_t_base, unsupported, ROTATION_GROUP};

/// One part of the order-finding walk, one visit of it.
pub const FULL_PART: &str = "full.part";
/// The registers the whole run holds resident.
pub const FULL_REGISTERS: &str = "full.registers";
/// The widest workspace window the arithmetic body opens.
pub const FULL_WORKSPACE: &str = "full.workspace";
/// The exponent transform's own workspace window.
pub const FULL_IQFT_WORKSPACE: &str = "full.iqft_workspace";

/// The legacy single-block overlays, by name, and the provider id of each.
const LEGACY: [(&str, &str); 7] = [
    ("synthesis", "legacy.synthesis"),
    ("sliced", "legacy.sliced"),
    ("kicks", "legacy.kicks"),
    ("hrs", "legacy.hrs"),
    ("j5hybrid", "legacy.j5hybrid"),
    ("census", "legacy.census"),
    ("borrow", "legacy.borrow"),
];

/// The provider id of the legacy block `name`, if it is one.
pub fn legacy_provider(name: &str) -> Option<&'static str> {
    LEGACY.iter().find(|(n, _)| *n == name).map(|(_, id)| *id)
}

/// The registry of this board's node-cost providers.
pub fn registry() -> Registry {
    let mut reg = Registry::new();
    let mut providers: Vec<Box<dyn NodeCostProvider>> = vec![
        Box::new(Part),
        Box::new(Held { id: FULL_REGISTERS, resident: true }),
        Box::new(Held { id: FULL_WORKSPACE, resident: false }),
        Box::new(Held { id: FULL_IQFT_WORKSPACE, resident: false }),
        Box::new(TakahashiDirtyAdder::default()),
    ];
    providers.extend(LEGACY.iter().map(|(_, id)| Box::new(Legacy(id)) as Box<dyn NodeCostProvider>));
    for p in providers {
        reg.register(p).expect("each full-board provider is registered once");
    }
    reg
}

fn uncontrolled(id: &str, ctx: &Ctx) -> Result<(), Refusal> {
    if ctx.controlled {
        return Err(unsupported(format!("{id} has no controlled construction priced yet")));
    }
    Ok(())
}

fn param(node: &Node, key: &str) -> Result<u64, Refusal> {
    node.params
        .get(key)
        .and_then(Value::as_u64)
        .ok_or_else(|| unsupported(format!("node {:?} has no {key}", node.provider)))
}

/// One visit of a ledger part: `base_t` and `rotations`.
struct Part;

impl NodeCostProvider for Part {
    fn id(&self) -> &'static str {
        FULL_PART
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape {
            rotations: u128::from(param(node, "rotations")?),
            group: Some(ROTATION_GROUP.to_owned()),
            counts: counts(&[("base_t", param(node, "base_t")?)]),
        })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        uncontrolled(FULL_PART, ctx)?;
        let (base, rotations) = (param(node, "base_t")?, param(node, "rotations")?);
        Ok(NodePrice {
            t: exact_t_base(u128::from(base), u128::from(rotations), ctx)?,
            // The ledger states base T, which is four per Toffoli-class unit.
            toffoli: u128::from(base / 4),
            peak: 0,
            live: 0,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

/// Qubits held: resident for the whole run (`live = peak`), or a window that
/// is open only while its part runs (`live = 0`).
struct Held {
    id: &'static str,
    resident: bool,
}

impl NodeCostProvider for Held {
    fn id(&self) -> &'static str {
        self.id
    }

    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape::default())
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        uncontrolled(self.id, ctx)?;
        let width = param(node, "width")?;
        Ok(NodePrice {
            t: Rational::from_int(0),
            toffoli: 0,
            peak: width,
            live: if self.resident { width } else { 0 },
            errors: Vec::new(),
            leaf: None,
        })
    }
}

/// An overlay composed in one piece: `Q`, `base_t` and `rotations` as it
/// states them, priced as stated.
struct Legacy(&'static str);

impl NodeCostProvider for Legacy {
    fn id(&self) -> &'static str {
        self.0
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape {
            rotations: u128::from(param(node, "rotations")?),
            group: Some(ROTATION_GROUP.to_owned()),
            counts: counts(&[("base_t", param(node, "base_t")?)]),
        })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        uncontrolled(self.0, ctx)?;
        let (base, rotations, q) = (param(node, "base_t")?, param(node, "rotations")?, param(node, "Q")?);
        Ok(NodePrice {
            t: exact_t_base(u128::from(base), u128::from(rotations), ctx)?,
            toffoli: u128::from(base / 4),
            peak: q,
            live: q,
            errors: Vec::new(),
            leaf: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use serde_json::json;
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
    fn a_part_is_its_base_t_and_its_rotations() {
        let reg = registry();
        let part = node(FULL_PART, vec![("base_t", json!(40)), ("rotations", json!(8))]);
        let p = reg.get(FULL_PART).unwrap().price(&part, &ctx(8)).unwrap();
        // eps = 1 / (200 * 8) at delta = 1e-2.
        let (n, d) = forshor_product::rs_t_per_rotation(&BigUint::from(1600u32));
        let expect = Rational::from_int(40).add(&Rational::new(n, d).unwrap().checked_mul_int(8));
        assert_eq!((p.t, p.toffoli, p.peak, p.live), (expect, 10, 0, 0));
        let shape = reg.get(FULL_PART).unwrap().shape(&part).unwrap();
        assert_eq!((shape.rotations, shape.counts), (8, counts(&[("base_t", 40)])));
    }

    #[test]
    fn registers_are_resident_and_a_workspace_window_is_not() {
        let reg = registry();
        let regs = node(FULL_REGISTERS, vec![("width", json!(100))]);
        let win = node(FULL_WORKSPACE, vec![("width", json!(30))]);
        let r = reg.get(FULL_REGISTERS).unwrap().price(&regs, &ctx(1)).unwrap();
        let w = reg.get(FULL_WORKSPACE).unwrap().price(&win, &ctx(1)).unwrap();
        assert_eq!((r.peak, r.live, w.peak, w.live), (100, 100, 30, 0));
    }

    #[test]
    fn a_legacy_block_is_priced_as_it_states_itself() {
        let reg = registry();
        let id = legacy_provider("synthesis").unwrap();
        let n = node(id, vec![("Q", json!(9325)), ("base_t", json!(40)), ("rotations", json!(0))]);
        let p = reg.get(id).unwrap().price(&n, &ctx(0)).unwrap();
        assert_eq!((p.t, p.peak, p.live), (Rational::from_int(40), 9325, 9325));
        assert!(legacy_provider("nope").is_none());
    }

    #[test]
    fn a_controlled_occurrence_is_refused() {
        let reg = registry();
        let part = node(FULL_PART, vec![("base_t", json!(4)), ("rotations", json!(0))]);
        let mut c = ctx(0);
        c.controlled = true;
        assert!(reg.get(FULL_PART).unwrap().price(&part, &c).is_err());
    }
}
