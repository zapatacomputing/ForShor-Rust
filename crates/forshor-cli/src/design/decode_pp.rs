//! Decoding a PhaseProduct or PhaseTripleProduct request into the typed design tree.
//!
//! The structural validator already resolves a request into its call graph: which
//! band every site takes, the working width it proposes, and the sites its
//! checkpoints call. This decoder reads that graph and writes the same design as a
//! tree: a band site of radix k is a `TreeNode` with `2k` children whose frame is
//! the growth bits it holds, child 0 is the site's own adders and negations, and
//! the other `2k - 1` children are its checkpoint calls. A site with no band is a product leaf.
//!
//! The operand registers are held beside the whole product, so the root is a `Par`
//! of the product and one operand node: the parallel law then gives exactly the
//! board's live qubit count.

use std::collections::BTreeMap;

use forshor_schema::design_tree::{
    Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA, DESIGN_TREE_TOO_DEEP,
    DESIGN_TREE_TOO_LARGE, MAX_TREE_NODES,
};
use forshor_schema::{Refusal, RefusalClass};
use serde_json::{json, Value};

use super::providers_pp::{BAND_OWN, OPERANDS, PP_LEAF, PTP_LEAF};

/// The product boards this decoder serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Board {
    Pp,
    Ptp,
}

/// A request option whose design-tree decoder has not landed yet. The request is
/// priced as before; only its design tree is unavailable.
pub const OPTION_UNAVAILABLE: &str = "design_tree_option_unavailable";
/// The structural validator refused the request, so it has no design.
pub const PRODUCT_REFUSED: &str = "design_tree_product_refused";

/// Deepest band chain a design tree is decoded from (the same bound the
/// structural route parser uses).
const MAX_CHAIN: usize = 64;

fn option_unavailable(reason: impl Into<String>) -> Refusal {
    Refusal::new(OPTION_UNAVAILABLE, RefusalClass::Stop, reason)
}

fn malformed(reason: impl Into<String>) -> Refusal {
    Refusal::new(PRODUCT_REFUSED, RefusalClass::Rejection, reason)
}

/// The product request of a board message (or the request itself).
fn request_of(req: &Value) -> Result<&Value, Refusal> {
    match req.get("request") {
        Some(r) if r.is_object() => Ok(r),
        Some(_) => Err(malformed("the request field is not an object")),
        None if req.get("bands").is_some() => Ok(req),
        None => Err(malformed("the message carries no product request")),
    }
}

/// Decodes a product board message into its design tree. The structural
/// validator resolves the design; this writes it as a tree.
pub fn decode_pp(req: &Value, kind: Board) -> Result<DesignTree, Refusal> {
    let request = request_of(req)?;
    let bytes = serde_json::to_vec(request).map_err(|e| malformed(format!("request: {e}")))?;
    let product = forshor_product::Session::default().check(&bytes);
    if product["ok"] != Value::Bool(true) {
        let reason = product["reason"].as_str().unwrap_or("refused");
        return Err(Refusal::new(
            PRODUCT_REFUSED,
            RefusalClass::Rejection,
            format!("this request has no design: the structural check refused it ({reason})"),
        ));
    }
    tree_from_product(request, &product, kind)
}

/// Which operand widths a graph site carries. A rectangular design states every
/// side; a square one states one width for all of them.
fn site_widths(site: &Value, sides: usize, key: &str, list_key: &str) -> Result<Vec<u32>, Refusal> {
    if let Some(list) = site.get(list_key).and_then(Value::as_array) {
        if list.len() != sides {
            return Err(malformed("a site states the wrong number of operand widths"));
        }
        return list
            .iter()
            .map(|v| {
                v.as_u64()
                    .and_then(|w| u32::try_from(w).ok())
                    .ok_or_else(|| malformed("a site states an unusable operand width"))
            })
            .collect();
    }
    let w = site
        .get(key)
        .and_then(Value::as_u64)
        .and_then(|w| u32::try_from(w).ok())
        .ok_or_else(|| malformed("a site states no operand width"))?;
    Ok(vec![w; sides])
}

struct Design<'a> {
    graph: &'a [Value],
    bands: &'a [Value],
    sides: usize,
    leaf: &'static str,
    scratch_negation: bool,
    sliced_add: bool,
    adder: String,
    built: usize,
}

impl Design<'_> {
    fn node(&self, provider: &str, params: BTreeMap<String, Value>) -> Tree {
        Tree::Node(Node {
            provider: provider.to_owned(),
            params,
            coherent: true,
            adjointable: true,
        })
    }

    fn own(&self, band: usize, commons: &[u32]) -> Result<Tree, Refusal> {
        let ops = self
            .bands
            .get(band)
            .and_then(|b| b.get("ops"))
            .cloned()
            .ok_or_else(|| malformed("a site names a band the request does not define"))?;
        let params = BTreeMap::from([
            ("widths".to_owned(), json!(commons)),
            ("ops".to_owned(), ops),
            ("scratch_negation".to_owned(), json!(self.scratch_negation)),
            ("sliced_add".to_owned(), json!(self.sliced_add)),
            ("adder".to_owned(), json!(self.adder)),
        ]);
        Ok(self.node(BAND_OWN, params))
    }

    fn build(&mut self, index: usize, depth: usize) -> Result<Tree, Refusal> {
        if depth > MAX_CHAIN {
            return Err(Refusal::new(
                DESIGN_TREE_TOO_DEEP,
                RefusalClass::Rejection,
                "the design's band chain is deeper than the tree limit",
            ));
        }
        self.built += 1;
        if self.built > MAX_TREE_NODES / 2 {
            return Err(Refusal::new(
                DESIGN_TREE_TOO_LARGE,
                RefusalClass::Rejection,
                "this design has more sites than a design tree holds",
            ));
        }
        let site = self
            .graph
            .get(index)
            .ok_or_else(|| malformed("the design names a site that is not in its graph"))?;
        let widths = site_widths(site, self.sides, "width", "widths")?;
        let Some(band) = site.get("band").and_then(Value::as_u64) else {
            let params = BTreeMap::from([("widths".to_owned(), json!(widths))]);
            return Ok(self.node(self.leaf, params));
        };
        let band = usize::try_from(band).map_err(|_| malformed("band index out of range"))?;
        let radix = self
            .bands
            .get(band)
            .and_then(|b| b.get("k"))
            .and_then(Value::as_u64)
            .and_then(|k| u8::try_from(k).ok())
            .ok_or_else(|| malformed("a site names a band with no radix"))?;
        let commons = site_widths(site, self.sides, "common", "commons")?;
        // Static allocation provisions k copies of the working width; the node
        // holds the difference as growth bits for as long as it runs.
        let mut frame = 0u64;
        for (c, w) in commons.iter().zip(&widths) {
            frame += (u64::from(radix) * u64::from(*c)).saturating_sub(u64::from(*w));
        }
        let calls: Vec<usize> = site
            .get("children")
            .and_then(Value::as_array)
            .ok_or_else(|| malformed("a band site lists no checkpoint calls"))?
            .iter()
            .map(|kid| {
                kid.as_u64()
                    .and_then(|id| usize::try_from(id).ok())
                    .ok_or_else(|| option_unavailable("this design has a checkpoint with no call"))
            })
            .collect::<Result<_, Refusal>>()?;
        // A PhaseProduct band node of radix k carries its own part and 2k - 1
        // checkpoint calls. A product of three registers proposes 3k - 2
        // checkpoints instead, which this decoder does not state yet.
        if calls.len() != 2 * usize::from(radix) - 1 {
            return Err(option_unavailable(format!(
                "a band node of radix {radix} with {} checkpoints has no design tree yet",
                calls.len()
            )));
        }
        let mut children = Vec::with_capacity(calls.len() + 1);
        children.push(self.own(band, &commons)?);
        for id in calls {
            children.push(self.build(id, depth + 1)?);
        }
        let arity = u8::try_from(children.len())
            .map_err(|_| malformed("a band node has more than 255 children"))?;
        Ok(Tree::Conn {
            conn: Connector::TreeNode { arity, frame },
            children,
        })
    }
}

/// Writes an already validated product design as a design tree.
pub fn tree_from_product(
    request: &Value,
    product: &Value,
    kind: Board,
) -> Result<DesignTree, Refusal> {
    // Options whose circuits this decoder does not write yet. They keep their
    // own price; only the tree is unavailable.
    for (key, reason) in [
        ("forest", "a product forest"),
        ("trees", "a named product forest"),
        ("slice_policy", "a slice policy"),
        ("control", "an explicit control wire"),
    ] {
        if request.get(key).is_some_and(|v| !v.is_null()) {
            return Err(option_unavailable(format!("{reason} has no design tree yet")));
        }
    }
    for key in ["controlled", "masked"] {
        if request.get(key) == Some(&Value::Bool(true)) {
            return Err(option_unavailable(format!(
                "a {key} product has no design tree yet"
            )));
        }
    }
    if request.get("overflow").is_some_and(|v| v != "grow") {
        return Err(option_unavailable(
            "only a grow design has a design tree so far",
        ));
    }
    let triple = product["mode"] == "PhaseTripleProduct";
    if triple != (kind == Board::Ptp) {
        return Err(malformed(
            "the board and the design's mode name different products",
        ));
    }
    let sides = if triple { 3 } else { 2 };
    let graph = product["graph"]
        .as_array()
        .filter(|g| !g.is_empty())
        .ok_or_else(|| option_unavailable("this design has no resolved call graph"))?;
    let bands = request["bands"]
        .as_array()
        .ok_or_else(|| malformed("the request defines no bands"))?;
    let mut design = Design {
        graph,
        bands,
        sides,
        leaf: if triple { PTP_LEAF } else { PP_LEAF },
        scratch_negation: request.get("scratch_negation") == Some(&Value::Bool(true)),
        sliced_add: request.get("sliced_add") == Some(&Value::Bool(true)),
        adder: request
            .get("adder")
            .and_then(Value::as_str)
            .unwrap_or("cuccaro")
            .to_owned(),
        built: 0,
    };
    let product_tree = design.build(0, 0)?;
    let root_widths = site_widths(product, sides, "width", "widths")?;
    let operands = design.node(
        OPERANDS,
        BTreeMap::from([("widths".to_owned(), json!(root_widths))]),
    );
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_owned(),
        geometry: None,
        root: Tree::Conn {
            conn: Connector::Par,
            children: vec![product_tree, operands],
        },
    };
    tree.validate()?;
    Ok(tree)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn band(k: u64) -> Value {
        json!({"k": k, "ops": [[3, 1, 0, 0, 0]], "points": [], "threshold": 4})
    }

    /// A one-band square design: root site, its own part, and `2k - 1` leaves.
    fn square_product() -> (Value, Value) {
        let request = json!({"mode": "PhaseProduct", "bands": [band(2)], "overflow": "grow"});
        let product = json!({
            "mode": "PhaseProduct", "width": 16,
            "graph": [
                {"width": 16, "band": 0, "common": 9, "children": [1, 1, 1]},
                {"width": 9, "band": null, "common": 0, "children": []},
            ],
        });
        (request, product)
    }

    #[test]
    fn a_band_site_is_a_tree_node_with_its_own_part_first() {
        let (request, product) = square_product();
        let tree = tree_from_product(&request, &product, Board::Pp).unwrap();
        let Tree::Conn { conn: Connector::Par, children } = &tree.root else {
            panic!("the root is a Par of the product and its operands");
        };
        assert_eq!(children.len(), 2);
        let Tree::Conn { conn, children: kids } = &children[0] else {
            panic!("the product is a band site");
        };
        // frame = 2 sides x (k * common - width) = 2 x (2 * 9 - 16).
        assert_eq!(*conn, Connector::TreeNode { arity: 4, frame: 4 });
        assert_eq!(kids.len(), 4);
        let Tree::Node(own) = &kids[0] else { panic!("child 0 is the site's own part") };
        assert_eq!(own.provider, BAND_OWN);
        assert_eq!(own.params["widths"], json!([9, 9]));
        for kid in &kids[1..] {
            let Tree::Node(leaf) = kid else { panic!("a checkpoint call") };
            assert_eq!((leaf.provider.as_str(), &leaf.params["widths"]), (PP_LEAF, &json!([9, 9])));
        }
        let Tree::Node(operands) = &children[1] else { panic!("the operand registers") };
        assert_eq!((operands.provider.as_str(), &operands.params["widths"]), (OPERANDS, &json!([16, 16])));
    }

    #[test]
    fn a_rectangular_triple_design_states_every_side() {
        let request = json!({"mode": "PhaseTripleProduct", "bands": [band(2)], "widths": [9, 8, 7]});
        let product = json!({
            "mode": "PhaseTripleProduct", "width": 9, "widths": [9, 8, 7],
            "graph": [{"width": 9, "widths": [9, 8, 7], "band": null, "children": []}],
        });
        let tree = tree_from_product(&request, &product, Board::Ptp).unwrap();
        let Tree::Conn { children, .. } = &tree.root else { panic!("Par") };
        let Tree::Node(leaf) = &children[0] else { panic!("one leaf") };
        assert_eq!((leaf.provider.as_str(), &leaf.params["widths"]), (PTP_LEAF, &json!([9, 8, 7])));
        let Tree::Node(operands) = &children[1] else { panic!("operands") };
        assert_eq!(operands.params["widths"], json!([9, 8, 7]));
    }

    #[test]
    fn options_without_a_decoder_say_so_instead_of_guessing() {
        let (mut request, product) = square_product();
        request["overflow"] = json!("shave");
        let r = tree_from_product(&request, &product, Board::Pp).unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (OPTION_UNAVAILABLE, RefusalClass::Stop));
        let (mut request, product) = square_product();
        request["controlled"] = json!(true);
        assert_eq!(tree_from_product(&request, &product, Board::Pp).unwrap_err().code, OPTION_UNAVAILABLE);
    }

    #[test]
    fn a_band_node_whose_checkpoints_the_arity_law_does_not_state_is_refused() {
        // A triple product of radix k proposes 3k - 2 checkpoints; this decoder
        // states the 2k - 1 of a PhaseProduct band, so this design has no tree yet.
        let request = json!({"mode": "PhaseTripleProduct", "bands": [band(2)]});
        let product = json!({
            "mode": "PhaseTripleProduct", "width": 16,
            "graph": [
                {"width": 16, "band": 0, "common": 9, "children": [1, 1, 1, 1]},
                {"width": 9, "band": null, "children": []},
            ],
        });
        let r = tree_from_product(&request, &product, Board::Ptp).unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (OPTION_UNAVAILABLE, RefusalClass::Stop));
        assert!(r.reason.contains("4 checkpoints"), "{}", r.reason);
    }

    #[test]
    fn the_board_must_name_the_design_s_mode() {
        let (request, product) = square_product();
        let r = tree_from_product(&request, &product, Board::Ptp).unwrap_err();
        assert_eq!(r.code, PRODUCT_REFUSED);
    }

    #[test]
    fn a_refused_request_has_no_design() {
        let req = json!({"board": "pp", "request": {"mode": "PhaseProduct", "bands": []}});
        let r = decode_pp(&req, Board::Pp).unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (PRODUCT_REFUSED, RefusalClass::Rejection));
    }
}
