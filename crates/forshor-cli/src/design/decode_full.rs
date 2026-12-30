//! Decoding a full-board order-finding run into the typed design tree.
//!
//! The component ledger resolves a request into the run's parts, unpriced by the
//! board: which phase product or Fourier transform each part is, how many times a
//! round runs it, and the Toffoli-class units and rotations one run of it costs.
//! This decoder writes that walk as a design tree:
//!
//!   * the four arithmetic steps are `Module` members, one per slot, and the
//!     template's own arithmetic is the `step3` slot;
//!   * a part a round repeats is a `Repeat` of one occurrence of it;
//!   * a semiclassical readout's feedback tail is a member of the run's `Seq`
//!     whose node is not coherent (it is measured, and no `Ctrl` or `Adj` may
//!     enclose it);
//!   * the run's registers are held beside the walk, so the root is a `Par` of
//!     the walk and the register node: the parallel law then gives exactly the
//!     run's live qubit count, registers + the widest workspace.
//!
//! A single legacy block (an overlay the board has not written as a tree yet) is
//! decoded as one opaque `legacy.<name>` node, so that its published figures are
//! still the figures of one design pass.

use std::collections::BTreeMap;

use forshor_schema::design_tree::{
    Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA, MAX_TREE_NODES,
};
use forshor_schema::geometry::OrderFindingGeometry;
use forshor_schema::{Refusal, RefusalClass};
use serde_json::{json, Value};

use super::decode_pp::OPTION_UNAVAILABLE;
use super::providers_full::{
    legacy_provider, FULL_IQFT_WORKSPACE, FULL_PART, FULL_REGISTERS, FULL_WORKSPACE,
};

/// The request has no full-board run to decode.
pub const RUN_REFUSED: &str = "design_tree_run_refused";

/// The module slot of each arithmetic step, in the order the ledger lists them.
const STEP_SLOTS: [&str; 4] = ["step1", "step5", "step2", "step4"];

fn option_unavailable(reason: impl Into<String>) -> Refusal {
    Refusal::new(OPTION_UNAVAILABLE, RefusalClass::Stop, reason)
}

fn malformed(reason: impl Into<String>) -> Refusal {
    Refusal::new(RUN_REFUSED, RefusalClass::Rejection, reason)
}

fn node(provider: &str, params: BTreeMap<String, Value>, coherent: bool) -> Tree {
    Tree::Node(Node { provider: provider.to_owned(), params, coherent, adjointable: coherent })
}

fn u64_of(v: &Value, what: &str) -> Result<u64, Refusal> {
    v.as_u64()
        .or_else(|| v.as_str().and_then(|s| s.parse().ok()))
        .ok_or_else(|| malformed(format!("the run's ledger states no {what}")))
}

/// The geometry of a full-board run, from the width its ledger states. Never a
/// default: a ledger whose width is not an order-finding width has no tree.
pub fn geometry_of(row: &Value) -> Result<OrderFindingGeometry, Refusal> {
    let n = row["widths"]["yW"]
        .as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| malformed("the run's ledger states no operand width"))?;
    OrderFindingGeometry::for_n(n).map_err(|e| {
        Refusal::new(e.code(), RefusalClass::Limit, format!("this run's width has no geometry: {n}"))
    })
}

/// One part of the walk, as the ledger states it: its site, how many times a run
/// visits it, and what one visit costs.
struct Part {
    site: String,
    count: u64,
    base: u64,
    rotations: u64,
}

impl Part {
    fn read(p: &Value) -> Result<Self, Refusal> {
        Ok(Self {
            site: p["site"].as_str().unwrap_or("").to_owned(),
            count: u64_of(&p["count"], "part count")?,
            base: u64_of(&p["base"], "part base T")?,
            rotations: u64_of(&p["rotations"], "part rotations")?,
        })
    }

    /// The part as a tree: one occurrence of it, repeated as often as a run
    /// visits it. A part whose totals a visit count does not divide is written
    /// as the one block it is, so that no occurrence is invented.
    fn tree(&self, coherent: bool) -> Tree {
        let divides = self.count > 0 && self.base % self.count == 0 && self.rotations % self.count == 0;
        if !divides {
            let params = BTreeMap::from([
                ("site".to_owned(), json!(self.site)),
                ("visits".to_owned(), json!(self.count)),
                ("base_t".to_owned(), json!(self.base)),
                ("rotations".to_owned(), json!(self.rotations)),
            ]);
            return node(FULL_PART, params, coherent);
        }
        let params = BTreeMap::from([
            ("site".to_owned(), json!(self.site)),
            ("base_t".to_owned(), json!(self.base / self.count)),
            ("rotations".to_owned(), json!(self.rotations / self.count)),
        ]);
        let one = node(FULL_PART, params, coherent);
        if self.count == 1 {
            one
        } else {
            Tree::Conn { conn: Connector::Repeat { count: self.count }, children: vec![one] }
        }
    }
}

/// Writes a resolved component ledger as the run's design tree, at the readout
/// the submission declares. `geometry` is the run's, from its stated width.
pub fn tree_from_walk(
    row: &Value,
    measured: bool,
    geometry: &OrderFindingGeometry,
) -> Result<DesignTree, Refusal> {
    let parts = row["parts"]
        .as_array()
        .filter(|p| !p.is_empty())
        .ok_or_else(|| malformed("this run has no component ledger"))?;
    if parts.len() > MAX_TREE_NODES / 8 {
        return Err(Refusal::new(
            forshor_schema::design_tree::DESIGN_TREE_TOO_LARGE,
            RefusalClass::Limit,
            "this run has more parts than a design tree holds",
        ));
    }
    let iqft = usize::try_from(u64_of(&row["iqft"], "exponent transform")?)
        .map_err(|_| malformed("the exponent transform is not a part"))?;
    let rounds = u64_of(&row["widths"]["xW"], "round count")?;
    if rounds != geometry.x_w || rounds < 2 {
        return Err(option_unavailable("this run's rounds are not the geometry's"));
    }
    let base_registers = u64_of(&row["base_registers"], "register width")?;
    let body = base_registers
        .checked_sub(rounds)
        .ok_or_else(|| malformed("the run holds fewer registers than it has rounds"))?;
    let registers = body + if measured { 1 } else { rounds };
    let expected = if measured {
        geometry.base_registers_measured
    } else {
        geometry.base_registers_coherent
    };
    if registers != expected {
        return Err(option_unavailable("this run's registers are not the geometry's"));
    }
    let body_extra = u64_of(&row["measured_extra"], "workspace")?;
    let iqft_extra = u64_of(&row["iqft_extra"], "exponent workspace")?;

    let mut members: Vec<Tree> = Vec::with_capacity(parts.len() + 2);
    for (i, p) in parts.iter().enumerate() {
        let part = Part::read(p)?;
        if i == iqft {
            if measured {
                // The exponent transform is not run: the readout measures one
                // recycled wire per round and feeds its rotation back.
                let feedback = Part {
                    site: "feedback".to_owned(),
                    count: rounds - 1,
                    base: 0,
                    rotations: rounds - 1,
                };
                members.push(feedback.tree(false));
            } else {
                members.push(part.tree(true));
            }
            continue;
        }
        let tree = part.tree(true);
        members.push(match STEP_SLOTS.get(i) {
            Some(slot) => Tree::Conn {
                conn: Connector::Module { slot: (*slot).to_owned() },
                children: vec![tree],
            },
            None if part.site == "own" => Tree::Conn {
                conn: Connector::Module { slot: "step3".to_owned() },
                children: vec![tree],
            },
            None => tree,
        });
    }
    // The walk's workspace: the widest window any part of the body opens, and
    // the exponent transform's own, which a semiclassical readout never opens.
    members.push(node(
        FULL_WORKSPACE,
        BTreeMap::from([("width".to_owned(), json!(body_extra))]),
        true,
    ));
    if !measured {
        members.push(node(
            FULL_IQFT_WORKSPACE,
            BTreeMap::from([("width".to_owned(), json!(iqft_extra))]),
            true,
        ));
    }
    let walk = Tree::Conn { conn: Connector::Seq, children: members };
    let registers_node = node(
        FULL_REGISTERS,
        BTreeMap::from([("width".to_owned(), json!(registers))]),
        true,
    );
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_owned(),
        geometry: Some(*geometry),
        root: Tree::Conn { conn: Connector::Par, children: vec![walk, registers_node] },
    };
    tree.validate()?;
    Ok(tree)
}

/// One legacy block as the opaque node it is: an overlay this release composes
/// in one piece, whose figures are still published through one design pass.
pub fn legacy_block(name: &str, q: u64, base_t: u64, rotations: u64) -> Result<DesignTree, Refusal> {
    let provider = legacy_provider(name)
        .ok_or_else(|| option_unavailable(format!("no design node for the {name} block")))?;
    let params = BTreeMap::from([
        ("Q".to_owned(), json!(q)),
        ("base_t".to_owned(), json!(base_t)),
        ("rotations".to_owned(), json!(rotations)),
    ]);
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_owned(),
        geometry: None,
        root: node(provider, params, true),
    };
    tree.validate()?;
    Ok(tree)
}

/// The resolved component ledger of a full-board message's product request.
pub fn ledger_of(req: &Value) -> Result<Value, Refusal> {
    let request = super::decode_pp::product_request(req)
        .map_err(|_| malformed("the message carries no product request"))?;
    let mut cleaned;
    let request: &Value = if request.get("pp_modmul_score") == Some(&Value::Bool(true)) {
        cleaned = request.into_owned();
        if let Some(obj) = cleaned.as_object_mut() {
            obj.remove("pp_modmul_score");
        }
        &cleaned
    } else {
        request.as_ref()
    };
    if request["overflow"] == "shave" {
        return Err(option_unavailable("an ancilla-free walk has no design tree yet"));
    }
    let geo = crate::accounting::sizes_geometry(req.get("sizes"))
        .or_else(|_| {
            let n = request["widths"]
                .as_array()
                .and_then(|a| a.first())
                .and_then(Value::as_u64)
                .and_then(|w| u32::try_from(w).ok())
                .unwrap_or(2048);
            OrderFindingGeometry::for_n(n).map_err(|_| "width_out_of_range")
        })
        .map_err(|e| malformed(format!("this run has no geometry ({e})")))?;
    if request["sliced_add"] == true {
        let mut unsliced = request.clone();
        if let Some(obj) = unsliced.as_object_mut() {
            obj.remove("sliced_add");
        }
        if native_census::derive(&unsliced, &geo).is_ok() {
            return Err(option_unavailable("a sliced walk is priced as a legacy block"));
        }
    }
    native_census::derive(request, &geo).map_err(|e| {
        if e.starts_with("census requires") {
            option_unavailable("this design's options have no component ledger yet")
        } else {
            malformed(format!("this run has no component ledger ({e})"))
        }
    })
}

/// Decodes a full-board message into its design tree: the plain order-finding
/// walk of the request it carries, at the readout it declares, or its legacy
/// block when the request uses an ancilla-free walk or a sliced overlay.
pub fn decode_full(req: &Value, geometry: &OrderFindingGeometry) -> Result<DesignTree, Refusal> {
    match ledger_of(req) {
        Ok(row) => {
            let measured = req["submitted"]["submitted_readout"] == "semiclassical";
            tree_from_walk(&row, measured, geometry)
        }
        Err(r) if r.code == OPTION_UNAVAILABLE => {
            let request = super::decode_pp::product_request(req)
                .map_err(|_| malformed("the message carries no product request"))?;
            let block_name = if request["overflow"] == "shave" {
                "borrow"
            } else if request["sliced_add"] == true {
                "sliced"
            } else {
                "census"
            };
            legacy_block(block_name, geometry.base_registers_coherent, 0, 0)
        }
        Err(r) => Err(r),
    }
}

/// The geometry a full-board message prices at: the one its ledger's own stated
/// operand width gives.
pub fn geometry_for(req: &Value) -> Result<OrderFindingGeometry, Refusal> {
    match ledger_of(req) {
        Ok(row) => geometry_of(&row),
        Err(r) if r.code == OPTION_UNAVAILABLE => {
            let request = super::decode_pp::product_request(req)
                .map_err(|_| malformed("the message carries no product request"))?;
            let n = request["widths"]
                .as_array()
                .and_then(|a| a.first())
                .and_then(Value::as_u64)
                .and_then(|w| u32::try_from(w).ok())
                .unwrap_or(2048);
            OrderFindingGeometry::for_n(n).map_err(|e| {
                Refusal::new(e.code(), RefusalClass::Limit, format!("this run's width has no geometry: {n}"))
            })
        }
        Err(r) => Err(r),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row() -> Value {
        json!({
            "parts": [
                {"site": "balanced_cphase_product", "xw": 2049, "zw": 2348, "count": 4, "base": 40, "rotations": 8},
                {"site": "balanced_cphase_product", "xw": 2050, "zw": 2348, "count": 4, "base": 40, "rotations": 8},
                {"site": "balanced_phase_product", "xw": 2348, "zw": 2050, "count": 4, "base": 40, "rotations": 8},
                {"site": "balanced_phase_product", "xw": 2348, "zw": 4399, "count": 8, "base": 80, "rotations": 16},
                {"site": "qft", "xw": 2049, "zw": 0, "count": 8, "base": 8, "rotations": 8},
                {"site": "qft", "xw": 2347, "zw": 0, "count": 8, "base": 8, "rotations": 8},
                {"site": "qft", "xw": 4096, "zw": 0, "count": 1, "base": 7, "rotations": 3},
                {"site": "qft", "xw": 4398, "zw": 0, "count": 16, "base": 16, "rotations": 16},
                {"site": "own", "xw": null, "zw": null, "count": 1, "base": 5, "rotations": 0}
            ],
            "iqft": 6,
            "widths": {"xW": 4096, "yW": 2048, "workW": 2347, "scratchW": 4398},
            "base_registers": 4096 + 2048 + 1 + 2347 + 4398 + 1,
            "measured_extra": 529, "coherent_extra": 529, "iqft_extra": 311
        })
    }

    #[test]
    fn a_coherent_run_holds_its_exponent_register_and_its_transform() {
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        let tree = tree_from_walk(&row(), false, &g).unwrap();
        let Tree::Conn { conn: Connector::Par, children } = &tree.root else {
            panic!("the root is a Par of the walk and its registers");
        };
        let Tree::Conn { conn: Connector::Seq, children: walk } = &children[0] else {
            panic!("the walk is a Seq");
        };
        // Nine parts, the body's workspace and the exponent transform's.
        assert_eq!(walk.len(), 11);
        let Tree::Conn { conn: Connector::Module { slot }, .. } = &walk[0] else {
            panic!("the first step is a module member")
        };
        assert_eq!(slot, "step1");
        let Tree::Node(regs) = &children[1] else { panic!("the registers") };
        assert_eq!(regs.params["width"], json!(g.base_registers_coherent));
    }

    #[test]
    fn a_semiclassical_readout_replaces_the_transform_with_its_feedback_tail() {
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        let tree = tree_from_walk(&row(), true, &g).unwrap();
        let Tree::Conn { conn: Connector::Par, children } = &tree.root else { panic!() };
        let Tree::Conn { conn: Connector::Seq, children: walk } = &children[0] else { panic!() };
        // The exponent transform's workspace is not opened.
        assert_eq!(walk.len(), 10);
        let Tree::Conn { conn: Connector::Repeat { count }, children: tail } = &walk[6] else {
            panic!("the readout tail repeats one feedback rotation per round")
        };
        assert_eq!(*count, 4095);
        let Tree::Node(n) = &tail[0] else { panic!() };
        assert!(!n.coherent, "the feedback tail is measured");
        assert_eq!(n.params["rotations"], json!(1));
        let Tree::Node(regs) = &children[1] else { panic!() };
        assert_eq!(regs.params["width"], json!(g.base_registers_measured));
    }

    #[test]
    fn a_part_a_round_does_not_divide_stays_one_block() {
        let mut r = row();
        r["parts"][8] = json!({"site": "own", "count": 3, "base": 5, "rotations": 0});
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        let tree = tree_from_walk(&r, true, &g).unwrap();
        let Tree::Conn { children, .. } = &tree.root else { panic!() };
        let Tree::Conn { children: walk, .. } = &children[0] else { panic!() };
        let Tree::Conn { conn: Connector::Module { slot }, children: own } = &walk[8] else {
            panic!("the template's own arithmetic is the step3 slot")
        };
        assert_eq!(slot, "step3");
        let Tree::Node(n) = &own[0] else { panic!("one block, not three occurrences") };
        assert_eq!((&n.params["visits"], &n.params["base_t"]), (&json!(3), &json!(5)));
    }

    #[test]
    fn a_ledger_whose_width_is_not_the_geometry_s_has_no_tree() {
        let mut r = row();
        r["widths"]["xW"] = json!(99);
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        assert_eq!(tree_from_walk(&r, false, &g).unwrap_err().code, OPTION_UNAVAILABLE);
    }

    #[test]
    fn a_legacy_block_is_one_opaque_node() {
        let tree = legacy_block("synthesis", 9325, 40, 8).unwrap();
        let Tree::Node(n) = &tree.root else { panic!("one node") };
        assert_eq!(n.provider, "legacy.synthesis");
        assert_eq!(legacy_block("nope", 1, 1, 1).unwrap_err().code, OPTION_UNAVAILABLE);
    }
}
