//! Typed design tree and its preorder token encoding.
//!
//! A [`DesignTree`] is the one structure every board request decodes into. Leaves are
//! provider nodes; interior vertices are connectors. Validation and encoding walk the
//! tree with an explicit stack, so input depth can never overflow the Rust stack.

use std::collections::{BTreeMap, HashMap};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::envelope::{Refusal, RefusalClass};
use crate::geometry::OrderFindingGeometry;

pub const DESIGN_TREE_SCHEMA: &str = "forshor.design_tree/v1";
/// Maximum connector nesting depth (the root connector has depth 1).
pub const MAX_FOLD_DEPTH: usize = 256;
/// Maximum number of tree elements (nodes plus connectors) and of encoded tokens.
pub const MAX_TREE_NODES: usize = 1 << 20;

/// Closed registry of overlay forms.
pub const OVERLAY_FORMS: &[&str] = &["b3", "b2u", "b2r", "catalytic", "kick"];
/// Closed registry of overlay scopes.
pub const OVERLAY_SCOPES: &[&str] = &[
    "step1", "step2", "step3", "step4", "step5", "data", "work", "full_run", "full_shave_run",
];
/// Overlay forms that measure, and so cannot sit under `Ctrl` or `Adj`.
const MEASURED_FORMS: &[&str] = &["b3", "kick"];
/// Closed registry of module slots.
pub const MODULE_SLOTS: &[&str] =
    &["step1", "step2", "step3", "step4", "step5", "readout", "product"];

pub const DESIGN_TREE_ARITY: &str = "design_tree_arity";
pub const DESIGN_TREE_EMPTY: &str = "design_tree_empty";
pub const DESIGN_TREE_REPEAT_ZERO: &str = "design_tree_repeat_zero";
pub const DESIGN_TREE_TOO_DEEP: &str = "design_tree_too_deep";
pub const DESIGN_TREE_TOO_LARGE: &str = "design_tree_too_large";
pub const DESIGN_TREE_CTRL_INCOHERENT: &str = "design_tree_ctrl_incoherent";
pub const DESIGN_TREE_ADJ_NOT_ADJOINTABLE: &str = "design_tree_adj_not_adjointable";
/// Raised by decoders (not by [`DesignTree::validate`]) until a windowed provider exists.
pub const DESIGN_TREE_WINDOW_STEP_UNAVAILABLE: &str = "design_tree_window_step_unavailable";
pub const DESIGN_TREE_OVERLAY_UNKNOWN: &str = "design_tree_overlay_unknown";
pub const DESIGN_TREE_OVERLAY_MEASURED_CTRL: &str = "design_tree_overlay_measured_ctrl";
pub const DESIGN_TREE_MODULE_UNKNOWN: &str = "design_tree_module_unknown";

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DesignTree {
    pub schema: String,
    /// `Some` for order-finding designs, `None` for standalone product plans.
    #[serde(default)]
    pub geometry: Option<OrderFindingGeometry>,
    pub root: Tree,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Tree {
    Node(Node),
    Conn { conn: Connector, children: Vec<Tree> },
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Node {
    pub provider: String,
    #[serde(default)]
    pub params: BTreeMap<String, Value>,
    pub coherent: bool,
    pub adjointable: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Connector {
    Seq,
    Ctrl { controls: u32 },
    Adj,
    Repeat { count: u64 },
    Par,
    /// A band node. `arity` is the number of children, its own part first (at
    /// least 2). `frame` is the dx + dz workspace the node holds for its whole
    /// run: the growth bits of its operands (k copies of the working width less
    /// the operand width, summed over the sides), resident under its own part and
    /// under every checkpoint call. So peak = max(peak of the children) + frame
    /// and live = max(live of the children) + frame; child 0's peak excludes it.
    TreeNode { arity: u8, frame: u64 },
    WindowStep { windows: u64 },
    Module { slot: String },
    Overlay { scope: String, form: String },
}

fn rule(code: &str, reason: impl Into<String>) -> Refusal {
    Refusal::new(code, RefusalClass::Rejection, reason)
}

fn index_of(list: &[&str], key: &str) -> Option<u32> {
    list.iter().position(|s| *s == key).map(|i| i as u32)
}

#[derive(Clone, Copy)]
struct Ctx {
    in_ctrl: bool,
    in_adj: bool,
}

impl Connector {
    fn check_arity(&self, n: usize) -> Result<(), Refusal> {
        match self {
            Connector::Seq | Connector::Par => {
                if n == 0 {
                    return Err(rule(DESIGN_TREE_EMPTY, "Seq/Par needs at least one child"));
                }
            }
            Connector::TreeNode { arity, .. } => {
                if *arity < 2 {
                    return Err(rule(DESIGN_TREE_ARITY, "TreeNode arity must be at least 2"));
                }
                if n != *arity as usize {
                    return Err(rule(
                        DESIGN_TREE_ARITY,
                        format!("TreeNode declares {arity} children, got {n}"),
                    ));
                }
            }
            _ => {
                if n != 1 {
                    return Err(rule(DESIGN_TREE_ARITY, format!("connector needs exactly one child, got {n}")));
                }
            }
        }
        match self {
            Connector::Ctrl { controls: 0 } => {
                Err(rule(DESIGN_TREE_ARITY, "Ctrl needs at least one control"))
            }
            Connector::Repeat { count: 0 } => {
                Err(rule(DESIGN_TREE_REPEAT_ZERO, "Repeat count must be at least 1"))
            }
            Connector::WindowStep { windows: 0 } => {
                Err(rule(DESIGN_TREE_REPEAT_ZERO, "WindowStep windows must be at least 1"))
            }
            Connector::Module { slot } if index_of(MODULE_SLOTS, slot).is_none() => {
                Err(rule(DESIGN_TREE_MODULE_UNKNOWN, format!("unknown module slot {slot:?}")))
            }
            Connector::Overlay { scope, form } => {
                if index_of(OVERLAY_SCOPES, scope).is_none() || index_of(OVERLAY_FORMS, form).is_none() {
                    return Err(rule(
                        DESIGN_TREE_OVERLAY_UNKNOWN,
                        format!("unknown overlay scope {scope:?} or form {form:?}"),
                    ));
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

impl DesignTree {
    /// Structural validation; iterative, in preorder, so the first refusal is the
    /// preorder-first defect, except that a node carrying a `pebble` parameter is
    /// refused first: that parameter is not offered in this release.
    pub fn validate(&self) -> Result<(), Refusal> {
        let mut stack = vec![&self.root];
        while let Some(t) = stack.pop() {
            match t {
                Tree::Node(n) if n.params.contains_key(crate::pebble::PEBBLE_PARAM) => {
                    return Err(Refusal::new(
                        crate::pebble::DESIGN_TREE_PEBBLE_WAIT,
                        RefusalClass::Rejection,
                        format!(
                            "node {:?} carries a `pebble` parameter, which arrives in v1.2.0",
                            n.provider
                        ),
                    ));
                }
                Tree::Conn { children, .. } => stack.extend(children.iter()),
                Tree::Node(_) => {}
            }
        }
        self.validate_structure()
    }

    /// The structural walk of [`DesignTree::validate`] without the `pebble` refusal;
    /// the pebble expansion (not reachable from validation) reads trees through it.
    pub(crate) fn validate_structure(&self) -> Result<(), Refusal> {
        let mut stack: Vec<(&Tree, usize, Ctx)> =
            vec![(&self.root, 0, Ctx { in_ctrl: false, in_adj: false })];
        let mut count = 0usize;
        while let Some((t, depth, ctx)) = stack.pop() {
            count += 1;
            if count > MAX_TREE_NODES {
                return Err(rule(DESIGN_TREE_TOO_LARGE, "design tree exceeds the element limit"));
            }
            match t {
                Tree::Node(n) => {
                    if ctx.in_adj && !(n.coherent && n.adjointable) {
                        return Err(rule(
                            DESIGN_TREE_ADJ_NOT_ADJOINTABLE,
                            format!("node {:?} under Adj is not coherent and adjointable", n.provider),
                        ));
                    }
                    if ctx.in_ctrl && !n.coherent {
                        return Err(rule(
                            DESIGN_TREE_CTRL_INCOHERENT,
                            format!("node {:?} under Ctrl is not coherent", n.provider),
                        ));
                    }
                }
                Tree::Conn { conn, children } => {
                    let depth = depth + 1;
                    if depth > MAX_FOLD_DEPTH {
                        return Err(rule(DESIGN_TREE_TOO_DEEP, "connector nesting exceeds the depth limit"));
                    }
                    conn.check_arity(children.len())?;
                    let mut child_ctx = ctx;
                    match conn {
                        Connector::Ctrl { .. } => child_ctx.in_ctrl = true,
                        Connector::Adj => child_ctx.in_adj = true,
                        Connector::Overlay { form, .. } => {
                            if (ctx.in_ctrl || ctx.in_adj) && MEASURED_FORMS.contains(&form.as_str()) {
                                return Err(rule(
                                    DESIGN_TREE_OVERLAY_MEASURED_CTRL,
                                    format!("measured overlay form {form:?} under Ctrl or Adj"),
                                ));
                            }
                        }
                        _ => {}
                    }
                    for c in children.iter().rev() {
                        stack.push((c, depth, child_ctx));
                    }
                }
            }
        }
        Ok(())
    }

    /// Validates, then encodes the tree as preorder tokens. Nodes are interned by
    /// `(provider, canonical params, coherent, adjointable)` in first-occurrence order.
    pub fn to_tokens(&self) -> Result<(Vec<u32>, Vec<&Node>), Refusal> {
        self.validate()?;
        let mut tokens: Vec<u32> = Vec::new();
        let mut table: Vec<&Node> = Vec::new();
        let mut seen: HashMap<(String, String, bool, bool), u32> = HashMap::new();
        let mut stack: Vec<&Tree> = vec![&self.root];
        while let Some(t) = stack.pop() {
            match t {
                Tree::Node(n) => {
                    let params = serde_json::to_string(&n.params)
                        .map_err(|e| rule(DESIGN_TREE_ARITY, format!("params not serializable: {e}")))?;
                    let key = (n.provider.clone(), params, n.coherent, n.adjointable);
                    let idx = *seen.entry(key).or_insert_with(|| {
                        table.push(n);
                        (table.len() - 1) as u32
                    });
                    tokens.extend([0, idx]);
                }
                Tree::Conn { conn, children } => {
                    match conn {
                        Connector::Seq => tokens.extend([1, children.len() as u32]),
                        Connector::Par => tokens.extend([2, children.len() as u32]),
                        Connector::Ctrl { controls } => tokens.extend([3, *controls]),
                        Connector::Adj => tokens.push(4),
                        Connector::Repeat { count } => tokens.extend([5, *count as u32, (*count >> 32) as u32]),
                        Connector::TreeNode { arity, frame } => {
                            tokens.extend([6, *arity as u32, *frame as u32, (*frame >> 32) as u32])
                        }
                        Connector::WindowStep { windows } => {
                            tokens.extend([7, *windows as u32, (*windows >> 32) as u32])
                        }
                        Connector::Module { slot } => {
                            tokens.extend([8, index_of(MODULE_SLOTS, slot).expect("validated")])
                        }
                        Connector::Overlay { scope, form } => tokens.extend([
                            9,
                            index_of(OVERLAY_SCOPES, scope).expect("validated"),
                            index_of(OVERLAY_FORMS, form).expect("validated"),
                        ]),
                    }
                    for c in children.iter().rev() {
                        stack.push(c);
                    }
                }
            }
            if tokens.len() > MAX_TREE_NODES {
                return Err(rule(DESIGN_TREE_TOO_LARGE, "token encoding exceeds the limit"));
            }
        }
        Ok((tokens, table))
    }
}
