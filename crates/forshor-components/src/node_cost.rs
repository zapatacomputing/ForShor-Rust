//! The node-cost slot: every leaf of a design tree is priced by one registered
//! [`NodeCostProvider`], looked up by the node's `provider` id. The design pricer
//! in `forshor-cost` composes the node prices; providers never compose each other.

use std::collections::BTreeMap;

use forshor_schema::budget::ErrorUnit;
use forshor_schema::cost::LeafItem;
use forshor_schema::design_tree::Node;
use forshor_schema::geometry::OrderFindingGeometry;
use forshor_schema::rational::Rational;
use forshor_schema::Refusal;
use num_bigint::BigUint;

pub const PROVIDER_ID_DUPLICATE: &str = "provider_id_duplicate";

/// The context one node occurrence is priced in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ctx {
    /// The node sits under at least one `Ctrl`. The provider prices its own
    /// controlled construction; the pricer never derives it from the body.
    pub controlled: bool,
    /// `(scope, form)` of the nearest enclosing `Overlay`.
    pub overlay: Option<(String, String)>,
    pub delta: Rational,
    /// Rotation count per group over the whole tree: Σ occurrences × `shape.rotations`.
    pub rotation_groups: BTreeMap<String, u128>,
    /// Occurrences of this (node, controlled, overlay) in the tree, repeats included.
    pub multiplicity: u128,
    pub geometry: Option<OrderFindingGeometry>,
}

/// What one occurrence of a node contributes to the tree-wide totals: its
/// rotations (and their group), and any other occurrence-weighted counts by
/// name (for example `"toffoli"`, `"and"`, `"leaves"`). The design pricer
/// returns Σ occurrences × count for every name, beside the cost.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NodeShape {
    pub rotations: u128,
    pub group: Option<String>,
    pub counts: BTreeMap<String, u128>,
}

/// The price of one occurrence of a node.
///
/// Invariant: `live <= peak`. `live` is the width the node holds resident on
/// entry and on exit; `peak` is its maximum width. A provider that draws no
/// distinction between scratch and resident width sets `live = peak`. The
/// parallel-block law `max(peak_a + live_b, peak_b + live_a)` is sound only
/// under this invariant, so the pricer refuses a price that breaks it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodePrice {
    pub t: Rational,
    pub toffoli: u128,
    pub peak: u64,
    pub live: u64,
    /// `(name, unit, units60)`: each bound in 10^-60 units, for one occurrence.
    pub errors: Vec<(String, ErrorUnit, BigUint)>,
    pub leaf: Option<LeafItem>,
}

pub trait NodeCostProvider: Send + Sync {
    fn id(&self) -> &'static str;
    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal>;
    /// The shape of one occurrence under `controlled`. A provider whose
    /// controlled construction has a different rotation count overrides this;
    /// it must agree with the count `price` bills under the same context.
    fn shape_in(&self, node: &Node, _controlled: bool) -> Result<NodeShape, Refusal> {
        self.shape(node)
    }
    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal>;
}

/// The node-cost providers, keyed by id.
#[derive(Default)]
pub struct Registry {
    providers: Vec<Box<dyn NodeCostProvider>>,
}

impl Registry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register(&mut self, p: Box<dyn NodeCostProvider>) -> Result<(), &'static str> {
        if self.get(p.id()).is_some() {
            return Err(PROVIDER_ID_DUPLICATE);
        }
        self.providers.push(p);
        Ok(())
    }

    pub fn get(&self, id: &str) -> Option<&dyn NodeCostProvider> {
        self.providers.iter().find(|p| p.id() == id).map(|p| p.as_ref())
    }
}
