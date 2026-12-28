//! The receipt's `windowed` block: what a windowed modular exponentiation publishes.
//!
//! The block is WRITTEN by the windowed provider, from the one fold of its design tree.
//! This module is the reader: it names the key, lists the fields a complete block
//! carries, and checks a block it is handed. Nothing here recomputes a price; a reader
//! that recomputed one would be a second pricer of the same concept.

use serde_json::Value;

/// The receipt key the block is published under.
pub const WINDOWED_BLOCK: &str = "windowed";

/// Fields every complete block carries.
pub const WINDOWED_FIELDS: &[&str] = &[
    "schema",
    "n",
    "windows",
    "runs",
    "lookup",
    "sites",
    "readout",
    "synthesis",
    "t_exact",
    "peak_qubits",
    "strict_qubits",
    "error_items",
    "option",
    "rankable",
];

/// The block of a receipt, if it carries one.
pub fn block(receipt: &Value) -> Option<&Value> {
    receipt.get(WINDOWED_BLOCK)
}

/// True when every field of a complete block is present and the two qubit counts are
/// consistent: the strict count is one wire above the live peak.
pub fn block_is_complete(block: &Value) -> bool {
    if !block.is_object() || !WINDOWED_FIELDS.iter().all(|f| block.get(*f).is_some()) {
        return false;
    }
    let peak = block["peak_qubits"].as_u64();
    let strict = block["strict_qubits"].as_u64();
    matches!((peak, strict), (Some(p), Some(s)) if s == p + 1)
}

/// The three site entries of a block, in the order the window installs them.
pub fn sites(block: &Value) -> Option<&Vec<Value>> {
    block.get("sites").and_then(Value::as_array)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn complete() -> Value {
        let mut v = json!({"peak_qubits": 887083, "strict_qubits": 887084});
        for f in WINDOWED_FIELDS {
            v.as_object_mut().unwrap().entry(*f).or_insert(json!(null));
        }
        v["sites"] = json!([{"role": "u1"}, {"role": "u2"}, {"role": "u5"}]);
        v
    }

    #[test]
    fn a_complete_block_reads_back() {
        let b = complete();
        assert!(block_is_complete(&b));
        assert_eq!(sites(&b).map(Vec::len), Some(3));
        assert!(block(&json!({"windowed": b.clone()})).is_some());
    }

    #[test]
    fn a_missing_field_or_a_mismatched_strict_count_is_not_complete() {
        let mut b = complete();
        b.as_object_mut().unwrap().remove("t_exact");
        assert!(!block_is_complete(&b));
        let mut b = complete();
        b["strict_qubits"] = json!(887083);
        assert!(!block_is_complete(&b));
    }
}
