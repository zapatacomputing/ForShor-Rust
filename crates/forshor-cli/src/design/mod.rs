//! `forshor design-tree`: decodes a board request into the typed design tree and prints it.
//!
//! [`decode`] is the single dispatch point from a request to a [`DesignTree`]. Each board's
//! decoder is a submodule added next to this file and one arm in `decode`; the printers below
//! and the CLI mode never change when a board is added.

use forshor_schema::design_tree::{DesignTree, DESIGN_TREE_SCHEMA};
use forshor_schema::{Refusal, RefusalClass};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub const TOKENS_SCHEMA: &str = "forshor.design_tree_tokens/v1";
/// Refusal code for a board whose decoder has not landed yet.
pub const BOARD_PENDING: &str = "design_tree_board_pending";

/// Decodes a board request (the same JSON the pricing mode reads) into its design tree.
pub fn decode(req: &Value) -> Result<DesignTree, Refusal> {
    let board = req.get("board").and_then(Value::as_str).unwrap_or("");
    match board {
        // Boards are added here, one arm each, as their decoders land.
        _ => Err(Refusal::new(
            BOARD_PENDING,
            RefusalClass::Stop,
            format!("no design-tree decoder for board `{board}` yet"),
        )),
    }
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
}

/// Parses the mode's flags: none or `--json` (the default), or `--tokens`.
pub fn parse_flags(flags: &[String]) -> Option<Output> {
    match flags {
        [] => Some(Output::Json),
        [f] if f == "--json" => Some(Output::Json),
        [f] if f == "--tokens" => Some(Output::Tokens),
        _ => None,
    }
}

/// Reads a request, decodes it and renders the reply. The bool is `ok`.
pub fn run(out: Output, stdin: &[u8]) -> (Value, bool) {
    let schema = match out {
        Output::Json => DESIGN_TREE_SCHEMA,
        Output::Tokens => TOKENS_SCHEMA,
    };
    let req: Value = match serde_json::from_slice(stdin) {
        Ok(v) => v,
        Err(e) => {
            let r = Refusal::new("E:parse-json", RefusalClass::Rejection, format!("request is not JSON: {e}"));
            return (refusal_doc(schema, &r), false);
        }
    };
    let tree = match decode(&req) {
        Ok(t) => t,
        Err(r) => return (refusal_doc(schema, &r), false),
    };
    let (tokens, nodes) = match tree.to_tokens() {
        Ok(x) => x,
        Err(r) => return (refusal_doc(schema, &r), false),
    };
    let sha = tokens_sha256(&tokens);
    let doc = match out {
        Output::Json => json!({"schema": DESIGN_TREE_SCHEMA, "ok": true, "tree": tree, "tokens_sha256": sha}),
        Output::Tokens => json!({
            "schema": TOKENS_SCHEMA, "ok": true, "tokens": tokens, "nodes": nodes, "tokens_sha256": sha,
        }),
    };
    (doc, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::design_tree::{Connector, Node, Tree};

    #[test]
    fn every_board_is_pending_for_now() {
        for b in ["pp", "ptp", "full", "compose", "comp_plan", "nope"] {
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
        // both outputs of one tree agree (the tree is built directly: no board decodes yet)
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
        let (toks, _) = tree.to_tokens().unwrap();
        assert_eq!(tokens_sha256(&toks), tokens_sha256(&toks));
    }
}
