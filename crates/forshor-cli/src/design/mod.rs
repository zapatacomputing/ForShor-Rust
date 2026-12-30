//! `forshor design-tree`: decodes a board request into the typed design tree and prints it.
//!
//! [`decode`] is the single dispatch point from a request to a [`DesignTree`]. Each board's
//! decoder is a submodule added next to this file and one arm in `decode`; the printers below
//! and the CLI mode never change when a board is added.

use forshor_schema::design_tree::{DesignTree, DESIGN_TREE_SCHEMA};
use forshor_schema::{Refusal, RefusalClass};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub mod decode_compose;
pub mod decode_full;
pub mod decode_pp;
#[cfg(test)]
mod law_parity;
pub mod price_full;
pub mod price_pp;
pub mod providers_full;
pub mod providers_pp;

pub use decode_full::decode_full;
pub use decode_pp::{decode_pp, Board};

pub const TOKENS_SCHEMA: &str = "forshor.design_tree_tokens/v1";
/// Schema of `forshor design-tree --route`: how the board prices the request.
pub const ROUTE_SCHEMA: &str = "forshor.design_route/v1";
/// Refusal code for a board whose decoder has not landed yet.
pub const BOARD_PENDING: &str = "design_tree_board_pending";

/// Decodes a board request (the same JSON the pricing mode reads) into its design tree.
pub fn decode(req: &Value) -> Result<DesignTree, Refusal> {
    let board = req.get("board").and_then(Value::as_str).unwrap_or("");
    match board {
        // Boards are added here, one arm each, as their decoders land.
        "pp" => decode_pp(req, Board::Pp),
        "ptp" => decode_pp(req, Board::Ptp),
        "full" => decode_full_message(req),
        "compose" | "substitute" => decode_compose::decode_compose_message(req),
        "comp_plan" => decode_comp_plan_message(req),
        _ => Err(Refusal::new(
            BOARD_PENDING,
            RefusalClass::Stop,
            format!("no design-tree decoder for board `{board}` yet"),
        )),
    }
}

/// The full board's message, decoded at its own width's geometry.
fn decode_full_message(req: &Value) -> Result<DesignTree, Refusal> {
    let geometry = decode_full::geometry_for(req)?;
    decode_full(req, &geometry)
}

fn decode_comp_plan_message(req: &Value) -> Result<DesignTree, Refusal> {
    let Some(obj) = req.as_object() else {
        return Err(Refusal::new(
            "E:parse-type-error",
            RefusalClass::Rejection,
            "comp_plan request must be a JSON object",
        ));
    };
    let mut stripped = obj.clone();
    stripped.remove("board");
    let stripped_s = serde_json::to_string(&Value::Object(stripped)).unwrap_or_default();
    let ir: forshor_schema::CompPlanIR = serde_json::from_str(&stripped_s).map_err(|e| {
        Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            format!("comp_plan schema error: {e}"),
        )
    })?;
    forshor_cost::decode_comp_plan(&ir)
}

/// SHA-256 (lowercase hex) over the token stream, each token as a little-endian `u32` (4 bytes).
/// The `--json` and `--tokens` outputs carry the same value.
pub fn tokens_sha256(tokens: &[u32]) -> String {
    let mut h = Sha256::new();
    for t in tokens {
        h.update(t.to_le_bytes());
    }
    format!("{:x}", h.finalize())
}

fn refusal_doc(schema: &str, r: &Refusal) -> Value {
    json!({
        "schema": schema,
        "ok": false,
        "state": "execution_error",
        "reason": r.code,
        "refusal": r,
    })
}

/// Which printer `forshor design-tree` runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Output {
    Json,
    Tokens,
    /// Whether the board prices the request through the design pricer, or keeps
    /// its census price (and for which refusal code).
    Route,
}

/// Parses the mode's flags: none or `--json` (the default), or `--tokens`.
pub fn parse_flags(flags: &[String]) -> Option<Output> {
    match flags {
        [] => Some(Output::Json),
        [f] if f == "--json" => Some(Output::Json),
        [f] if f == "--tokens" => Some(Output::Tokens),
        [f] if f == "--route" => Some(Output::Route),
        _ => None,
    }
}

/// Reads a request, decodes it and renders the reply. The bool is `ok`.
pub fn run(out: Output, stdin: &[u8]) -> (Value, bool) {
    let schema = schema_of(out);
    let req: Value = match serde_json::from_slice(stdin) {
        Ok(v) => v,
        Err(e) => {
            let r = Refusal::new("E:parse-json", RefusalClass::Rejection, format!("request is not JSON: {e}"));
            return (refusal_doc(schema, &r), false);
        }
    };
    if out == Output::Route {
        return route_doc(&req);
    }
    let tree = match decode(&req) {
        Ok(t) => t,
        Err(r) => return (refusal_doc(schema, &r), false),
    };
    match render(out, &tree) {
        Ok(doc) => (doc, true),
        Err(r) => (refusal_doc(schema, &r), false),
    }
}

fn schema_of(out: Output) -> &'static str {
    match out {
        Output::Json => DESIGN_TREE_SCHEMA,
        Output::Tokens => TOKENS_SCHEMA,
        Output::Route => ROUTE_SCHEMA,
    }
}

fn route_doc(req: &Value) -> (Value, bool) {
    let board = req.get("board").and_then(Value::as_str).unwrap_or("");
    let refusal = |code: &str, reason: String| {
        (refusal_doc(ROUTE_SCHEMA, &Refusal::new(code, RefusalClass::Stop, reason)), false)
    };
    let routed = match board {
        "pp" | "ptp" => price_pp::route(req),
        "full" => price_full::route(req),
        "compose" | "substitute" => decode_compose::route(req),
        "comp_plan" => Ok(price_pp::Route::Fold),
        _ => return refusal(BOARD_PENDING, format!("board `{board}` is not priced by the design pricer yet")),
    };
    match routed {
        Ok(price_pp::Route::Fold) => (json!({"schema": ROUTE_SCHEMA, "ok": true, "route": "fold"}), true),
        Ok(price_pp::Route::Census(code)) => {
            (json!({"schema": ROUTE_SCHEMA, "ok": true, "route": "census", "code": code}), true)
        }
        Err(code) => refusal(code, "the design pricer refused this request".to_owned()),
    }
}

/// Renders a decoded tree as the selected output. Both outputs carry the same `tokens_sha256`.
pub fn render(out: Output, tree: &DesignTree) -> Result<Value, Refusal> {
    let (tokens, nodes) = tree.to_tokens()?;
    let flags: Vec<design_decode::NodeFlags> = nodes
        .iter()
        .map(|n| design_decode::NodeFlags { coherent: n.coherent, adjointable: n.adjointable })
        .collect();
    if !design_decode::well_formed_slice(&tokens, tokens.len(), &flags) {
        return Err(Refusal::new(
            "E:lowering-unvalidated",
            RefusalClass::Rejection,
            "verified design_decode token recognizer refused the decoded design tree",
        ));
    }
    let sha = tokens_sha256(&tokens);
    Ok(match out {
        Output::Json | Output::Route => {
            json!({"schema": DESIGN_TREE_SCHEMA, "ok": true, "tree": tree, "tokens_sha256": sha})
        }
        Output::Tokens => json!({
            "schema": TOKENS_SCHEMA, "ok": true, "tokens": tokens, "nodes": nodes, "tokens_sha256": sha,
        }),
    })
}

/// The reply to a request larger than MAX_FRAME_BYTES.
pub fn oversize_doc(out: Output) -> Value {
    let schema = schema_of(out);
    let r = Refusal::new("E:parse-oversized", RefusalClass::Limit, "request exceeds MAX_FRAME_BYTES");
    let mut doc = refusal_doc(schema, &r);
    doc["state"] = json!("resource_limit");
    doc
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::design_tree::{Connector, Node, Tree};

    #[test]
    fn a_product_board_without_a_request_has_no_design() {
        for b in ["pp", "ptp"] {
            let (doc, ok) = run(Output::Json, json!({"board": b}).to_string().as_bytes());
            assert!(!ok);
            assert_eq!(doc["reason"], decode_pp::PRODUCT_REFUSED);
        }
    }

    #[test]
    fn a_full_board_without_a_request_has_no_design() {
        let (doc, ok) = run(Output::Json, json!({"board": "full"}).to_string().as_bytes());
        assert!(!ok);
        assert_eq!(doc["reason"], decode_full::RUN_REFUSED);
    }

    #[test]
    fn every_other_board_is_pending_for_now() {
        for b in ["nope"] {
            let (doc, ok) = run(Output::Json, json!({"board": b}).to_string().as_bytes());
            assert!(!ok);
            assert_eq!(doc["reason"], BOARD_PENDING);
            assert_eq!(doc["refusal"]["class"], "STOP");
            assert_eq!(doc["schema"], DESIGN_TREE_SCHEMA);
        }
        let (doc, ok) = run(Output::Tokens, b"{}");
        assert!(!ok);
        assert_eq!(doc["schema"], TOKENS_SCHEMA);
    }

    #[test]
    fn non_json_is_a_rejection() {
        let (doc, ok) = run(Output::Json, b"not json");
        assert!(!ok);
        assert_eq!(doc["refusal"]["code"], "E:parse-json");
    }

    #[test]
    fn flags() {
        let s = |x: &[&str]| x.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(parse_flags(&s(&[])), Some(Output::Json));
        assert_eq!(parse_flags(&s(&["--json"])), Some(Output::Json));
        assert_eq!(parse_flags(&s(&["--tokens"])), Some(Output::Tokens));
        assert_eq!(parse_flags(&s(&["--tokens", "--json"])), None);
        assert_eq!(parse_flags(&s(&["--x"])), None);
    }

    #[test]
    fn sha_is_over_little_endian_u32_bytes() {
        let expect = format!("{:x}", Sha256::digest([1u8, 0, 0, 0, 2, 0, 0, 0]));
        assert_eq!(tokens_sha256(&[1, 2]), expect);
    }

    #[test]
    fn both_outputs_of_one_tree_agree() {
        let tree = DesignTree {
            schema: DESIGN_TREE_SCHEMA.into(),
            geometry: None,
            root: Tree::Conn {
                conn: Connector::Seq,
                children: vec![Tree::Node(Node {
                    provider: "p".into(),
                    params: Default::default(),
                    coherent: true,
                    adjointable: true,
                })],
            },
        };
        let j = render(Output::Json, &tree).unwrap();
        let t = render(Output::Tokens, &tree).unwrap();
        assert_eq!(j["tokens_sha256"], t["tokens_sha256"]);
        assert_eq!(j["tokens_sha256"], json!(tokens_sha256(&t["tokens"].as_array().unwrap().iter()
            .map(|x| x.as_u64().unwrap() as u32).collect::<Vec<_>>())));
        assert_eq!((j["schema"].as_str(), j["ok"].as_bool()), (Some(DESIGN_TREE_SCHEMA), Some(true)));
        assert_eq!((t["schema"].as_str(), t["ok"].as_bool()), (Some(TOKENS_SCHEMA), Some(true)));
        let keys = |v: &Value| v.as_object().unwrap().keys().cloned().collect::<std::collections::BTreeSet<_>>();
        assert_eq!(keys(&j), ["ok", "schema", "tokens_sha256", "tree"].map(String::from).into());
        assert_eq!(keys(&t), ["nodes", "ok", "schema", "tokens", "tokens_sha256"].map(String::from).into());
        assert_eq!(t["tokens"], json!([1, 1, 0, 0]));
        assert_eq!(t["nodes"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn oversize_is_a_limit_refusal() {
        let d = oversize_doc(Output::Tokens);
        assert_eq!((d["ok"].as_bool(), d["state"].as_str()), (Some(false), Some("resource_limit")));
        assert_eq!(d["refusal"]["class"], "LIMIT");
        assert_eq!(d["schema"], TOKENS_SCHEMA);
    }
}
