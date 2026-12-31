//! Decoding a PhaseProduct request into the typed design tree.
//!
//! The structural validator resolves a request into its call graph, without
//! pricing it: which band every site takes, the working width it proposes, and
//! the sites its checkpoints call. This decoder reads that graph and writes the
//! same design as a tree: a band site of radix k is a `TreeNode` with `2k`
//! children whose frame is the growth bits it holds, child 0 is a `Seq` of the
//! site's own adders and negations (one per operand side and operation), and the
//! other `2k - 1` children are its checkpoint calls. A site with no band is a
//! signed product leaf.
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

use super::providers_pp::{ADDER, NEGATE, OPERANDS, PP_SIGNED_LEAF, PTP_SIGNED_LEAF};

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
fn request_of(req: &Value) -> Result<std::borrow::Cow<'_, Value>, Refusal> {
    match req.get("request") {
        Some(r) if r.is_object() => Ok(std::borrow::Cow::Borrowed(r)),
        Some(_) => Err(malformed("the request field is not an object")),
        None if req.get("bands").is_some() => Ok(std::borrow::Cow::Borrowed(req)),
        None => {
            if let Some(id) = req
                .get("head")
                .or_else(|| req.get("phaseProductEntry"))
                .and_then(Value::as_str)
            {
                let row = crate::by_id(id)
                    .map_err(|e| malformed(format!("unknown catalog entry ({e})")))?;
                let resolved = crate::set_identity(&row)
                    .map_err(|e| malformed(format!("bad catalog entry ({e})")))?;
                return Ok(std::borrow::Cow::Owned(resolved));
            }
            Err(malformed("the message carries no product request"))
        }
    }
}

/// The product request of a board message (or the message itself).
pub fn product_request(req: &Value) -> Result<std::borrow::Cow<'_, Value>, Refusal> {
    request_of(req)
}

/// The structural refusal of a request, as a decoder refusal.
pub fn refused(product: &Value) -> Refusal {
    let reason = product["reason"].as_str().unwrap_or("refused");
    Refusal::new(
        PRODUCT_REFUSED,
        RefusalClass::Rejection,
        format!("this request has no design: the structural check refused it ({reason})"),
    )
}

/// Decodes a product board message into its design tree. The structural
/// validator resolves the design, unpriced; this writes it as a tree.
pub fn decode_pp(req: &Value, kind: Board) -> Result<DesignTree, Refusal> {
    let raw = request_of(req)?;
    let mut cleaned;
    let request: &Value = if raw.get("pp_modmul_score") == Some(&Value::Bool(true)) {
        cleaned = raw.into_owned();
        if let Some(obj) = cleaned.as_object_mut() {
            obj.remove("pp_modmul_score");
        }
        &cleaned
    } else {
        raw.as_ref()
    };
    let bytes = serde_json::to_vec(request).map_err(|e| malformed(format!("request: {e}")))?;
    match forshor_product::Session::default().structure(&bytes) {
        forshor_product::Structured::Design(design) => tree_from_product(request, &design.view(), kind),
        forshor_product::Structured::OptionGap(_) if request["overflow"] == "shave" => {
            let check = forshor_product::Session::default().check(&bytes);
            if check["ok"] != true {
                return Err(refused(&check));
            }
            let res = &check["resources"];
            let u64_val = |v: &Value| {
                v.as_u64()
                    .or_else(|| v.as_str().and_then(|s| s.parse().ok()))
                    .unwrap_or(0)
            };
            let q = u64_val(&res["Q"]);
            let base_t = u64_val(res.get("base_T").unwrap_or(&res["base"]));
            let rot = u64_val(res.get("rotations").unwrap_or(&res["counts"]["rotation"]));
            super::decode_full::legacy_block("borrow", q, base_t, rot)
        }
        forshor_product::Structured::OptionGap(reason) => Err(option_unavailable(reason)),
        forshor_product::Structured::Reply(product) => Err(refused(&product)),
    }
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
    scratch_negation: bool,
    sliced_add: bool,
    adder: forshor_schema::PricedAdder,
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

    /// A band site's own part: its operations at each side's working width,
    /// one at a time (`Seq`), in the order the band lists them.
    fn own(&mut self, band: usize, commons: &[u32]) -> Result<Tree, Refusal> {
        let band_val = self
            .bands
            .get(band)
            .ok_or_else(|| malformed("a site names a band the request does not define"))?;
        let triple = self.sides == 3;
        let k = band_val.get("k").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
        let kx = band_val.get("kx").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
        let ky = band_val.get("ky").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
        let kz = band_val.get("kz").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
        let (rx, ry, rz) = forshor_schema::resolve_band_radices(triple, k, kx, ky, kz)
            .map_err(|_| malformed("a site names a band with no valid radix"))?;
        let asymmetric = forshor_schema::band_is_asymmetric(triple, rx, ry, rz);
        let explicit_ops = band_val.get("ops").and_then(Value::as_array);
        let mut steps = Vec::new();
        for (side, &w) in commons.iter().enumerate() {
            let generated;
            let ops_slice: &[Value] = if !asymmetric {
                explicit_ops
                    .ok_or_else(|| malformed("a site names a band the request does not define"))?
                    .as_slice()
            } else {
                let raw_ops = forshor_product::band_side_ops(band_val, triple, side)
                    .map_err(|e| malformed(format!("band side ops ({e})")))?;
                generated = raw_ops.into_iter().map(|op| json!(op)).collect::<Vec<Value>>();
                generated.as_slice()
            };
            for op in ops_slice {
                let op = op.as_array().ok_or_else(|| malformed("a band operation is not a list"))?;
                match op.first().and_then(Value::as_u64) {
                    Some(2) => steps.push(self.node(
                        NEGATE,
                        BTreeMap::from([
                            ("width".to_owned(), json!(w)),
                            ("scratch".to_owned(), json!(self.scratch_negation)),
                        ]),
                    )),
                    Some(3) => steps.push(self.node(
                        ADDER,
                        BTreeMap::from([
                            ("width".to_owned(), json!(w)),
                            ("shift".to_owned(), op.get(4).cloned().unwrap_or(json!(0))),
                            ("sliced".to_owned(), json!(self.sliced_add)),
                            ("gidney".to_owned(), json!(self.adder.is_gidney())),
                        ]),
                    )),
                    _ => (),
                }
            }
        }
        if steps.is_empty() {
            return Err(option_unavailable("a band with no additions or negations has no design tree yet"));
        }
        self.built += steps.len();
        Ok(Tree::Conn { conn: Connector::Seq, children: steps })
    }

    fn build(&mut self, index: usize, depth: usize) -> Result<Tree, Refusal> {
        if depth > MAX_CHAIN {
            return Err(Refusal::new(
                DESIGN_TREE_TOO_DEEP,
                RefusalClass::Limit,
                "the design's band chain is deeper than the tree limit",
            ));
        }
        self.built += 1;
        if self.built > MAX_TREE_NODES / 2 {
            return Err(Refusal::new(
                DESIGN_TREE_TOO_LARGE,
                RefusalClass::Limit,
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
            let leaf_id = if self.sides == 3 { PTP_SIGNED_LEAF } else { PP_SIGNED_LEAF };
            return Ok(self.node(leaf_id, params));
        };
        let band = usize::try_from(band).map_err(|_| malformed("band index out of range"))?;
        let band_val = self
            .bands
            .get(band)
            .ok_or_else(|| malformed("a site names a band with no radix"))?;
        let triple = self.sides == 3;
        let k = band_val.get("k").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
        let kx = band_val.get("kx").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
        let ky = band_val.get("ky").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
        let kz = band_val.get("kz").and_then(Value::as_u64).and_then(|v| u8::try_from(v).ok());
        let (rx, ry, rz) = forshor_schema::resolve_band_radices(triple, k, kx, ky, kz)
            .map_err(|_| malformed("a site names a band with no radix"))?;
        let side_radices: Vec<u8> = if triple { vec![rx, ry, rz] } else { vec![rx, rz] };
        let commons = site_widths(site, self.sides, "common", "commons")?;
        // Static allocation provisions ks copies of side s's working width; the node
        // holds the difference as growth bits for as long as it runs.
        let mut frame = 0u64;
        for ((&c, &w), &ks) in commons.iter().zip(&widths).zip(&side_radices) {
            frame += (u64::from(ks) * u64::from(c)).saturating_sub(u64::from(w));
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
        // A PhaseProduct band node of radices (kx, kz) carries its own part and
        // kx + kz - 1 checkpoint calls; a PhaseTripleProduct band node carries kx + ky + kz - 2.
        let expected_calls = forshor_schema::band_expected_points(triple, rx, ry, rz);
        if calls.len() != expected_calls {
            return Err(option_unavailable(format!(
                "a band node of radices ({rx}, {ry}, {rz}) with {} checkpoints has no design tree yet",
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

/// Writes a validated, unpriced product design (`Structure::view`) as a design
/// tree. Which options have a tree is decided once, by the structural
/// validator; this only writes the design it resolved.
pub fn tree_from_product(
    request: &Value,
    product: &Value,
    kind: Board,
) -> Result<DesignTree, Refusal> {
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
        .ok_or_else(|| malformed("this design has no resolved call graph"))?;
    let bands = request["bands"]
        .as_array()
        .ok_or_else(|| malformed("the request defines no bands"))?;
    let mut design = Design {
        graph,
        bands,
        sides,
        scratch_negation: request.get("scratch_negation") == Some(&Value::Bool(true)),
        sliced_add: request.get("sliced_add") == Some(&Value::Bool(true)),
        adder: forshor_schema::PricedAdder::from_bool(request.get("adder") == Some(&json!("gidney"))),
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
        json!({"k": k, "ops": [[3, 1, 0, 0, 0], [2, 1]], "points": [], "threshold": 4})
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
        // Child 0: each side's add then negation, one at a time.
        let Tree::Conn { conn: Connector::Seq, children: own } = &kids[0] else {
            panic!("child 0 is the site's own part")
        };
        let ids: Vec<_> = own
            .iter()
            .map(|t| match t {
                Tree::Node(n) => (n.provider.as_str(), n.params["width"].clone()),
                _ => panic!("an operation"),
            })
            .collect();
        assert_eq!(ids, vec![(ADDER, json!(9)), (NEGATE, json!(9)), (ADDER, json!(9)), (NEGATE, json!(9))]);
        for kid in &kids[1..] {
            let Tree::Node(leaf) = kid else { panic!("a checkpoint call") };
            assert_eq!((leaf.provider.as_str(), &leaf.params["widths"]), (PP_SIGNED_LEAF, &json!([9, 9])));
        }
        let Tree::Node(operands) = &children[1] else { panic!("the operand registers") };
        assert_eq!((operands.provider.as_str(), &operands.params["widths"]), (OPERANDS, &json!([16, 16])));
    }

    #[test]
    fn a_band_node_whose_checkpoints_the_arity_law_does_not_state_is_refused() {
        let (request, mut product) = square_product();
        product["graph"][0]["children"] = json!([1, 1, 1, 1]);
        let r = tree_from_product(&request, &product, Board::Pp).unwrap_err();
        assert_eq!((r.code.as_str(), r.class), (OPTION_UNAVAILABLE, RefusalClass::Stop));
        assert!(r.reason.contains("4 checkpoints"), "{}", r.reason);
    }

    #[test]
    fn a_three_register_design_decodes_to_a_tree() {
        let request = json!({"mode": "PhaseTripleProduct", "bands": [band(2)]});
        let product = json!({
            "mode": "PhaseTripleProduct", "width": 16,
            "graph": [
                {"width": 16, "band": 0, "common": 9, "children": [1, 1, 1, 1]},
                {"width": 9, "band": null, "common": 0, "children": []},
            ],
        });
        let tree = tree_from_product(&request, &product, Board::Ptp).unwrap();
        let Tree::Conn { conn: Connector::Par, children } = &tree.root else { panic!() };
        let Tree::Conn { conn, children: kids } = &children[0] else { panic!() };
        // frame = 3 sides x (2 * 9 - 16) = 6; arity = 1 + 4 = 5.
        assert_eq!(*conn, Connector::TreeNode { arity: 5, frame: 6 });
        assert_eq!(kids.len(), 5);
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
