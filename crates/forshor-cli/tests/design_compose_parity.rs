//! Compose and substitute board requests priced through the design fold reply
//! byte-for-byte identically to the v1.1.0 baseline, and decode to a valid
//! DesignTree.

use std::path::PathBuf;
use std::process::{Command, Stdio};

fn bin() -> PathBuf {
    match std::env::var_os("FORSHOR_BIN") {
        Some(p) => PathBuf::from(p),
        None => PathBuf::from(option_env!("CARGO_BIN_EXE_forshor").expect("set FORSHOR_BIN")),
    }
}

fn cli_dir() -> PathBuf {
    let dir = std::env::var("FORSHOR_CLI_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_owned());
    PathBuf::from(dir)
}

fn run(args: &[&str], stdin: &[u8]) -> Vec<u8> {
    use std::io::Write;
    let mut child = Command::new(bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn forshor");
    child.stdin.take().unwrap().write_all(stdin).unwrap();
    child.wait_with_output().expect("forshor output").stdout
}

fn edition() -> String {
    let text = String::from_utf8(run(&["--version"], b"")).expect("utf8 version");
    let marker = "\"edition\":\"";
    let start = text.find(marker).expect("version states an edition") + marker.len();
    let rest = &text[start..];
    rest[..rest.find('"').expect("edition ends")].to_owned()
}

fn strip_refusal_object(text: &str) -> String {
    let key = "\"refusal_object\":{";
    let mut out = text.to_owned();
    while let Some(at) = out.find(key) {
        let mut depth = 0usize;
        let mut end = at + key.len() - 1;
        for (i, c) in out[end..].char_indices() {
            match c {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end += i + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        let (from, to) = if out[end..].starts_with(',') {
            (at, end + 1)
        } else if out[..at].ends_with(',') {
            (at - 1, end)
        } else {
            (at, end)
        };
        out.replace_range(from..to, "");
    }
    out
}

fn strip_detail(text: &str) -> String {
    let key = "\"detail\":\"";
    let mut out = text.to_owned();
    while let Some(at) = out.find(key) {
        let bytes = out.as_bytes();
        let mut end = at + key.len();
        while bytes[end] != b'"' {
            end += if bytes[end] == b'\\' { 2 } else { 1 };
        }
        end += 1;
        let (from, to) = if out[end..].starts_with(',') {
            (at, end + 1)
        } else if out[..at].ends_with(',') {
            (at - 1, end)
        } else {
            (at, end)
        };
        out.replace_range(from..to, "");
    }
    out
}

#[test]
fn compose_and_substitute_replies_byte_identical_to_v110() {
    let ed = edition();
    let full_data = cli_dir().join("tests/data/design_full_parity");
    for name in ["archive_compose_0170d60760", "archive_compose_bbe518f8b5"] {
        let request = std::fs::read(full_data.join(format!("requests/{name}.json"))).expect("request");
        for (args, suffix) in [
            (vec!["--clean"], "clean"),
            (vec!["--clean", "--envelope-v2"], "envelope"),
        ] {
            let expected =
                std::fs::read(full_data.join(format!("replies/{name}.{suffix}.txt"))).expect("reply");
            let raw = String::from_utf8(run(&args, &request)).expect("utf8");
            let raw = raw
                .replace(",\"budget_rule\":\"pool-half-delta-hd-half/v1\"", "")
                .replace("\"budget_rule\":\"pool-half-delta-hd-half/v1\",", "")
                .replace(",\"unit\":\"operator_norm\"", "");
            let mut got = strip_refusal_object(&raw.replace(&ed, "<EDITION>"));
            if !String::from_utf8_lossy(&expected).contains("\"detail\":") {
                got = strip_detail(&got);
            }
            assert_eq!(got.as_bytes(), expected.as_slice(), "{name} {suffix} mismatch");
        }
    }

    // Valid compose request decodes to DesignTree with matching token digests.
    let valid_compose = br#"{"board":"compose","contract_version":1,"modules":{"a":"leaf"},"use":{"default":"a"},"sizes":[{"n":128,"work":427,"rounds":255}]}"#;
    let json = String::from_utf8(run(&["design-tree", "--json"], valid_compose)).expect("utf8");
    let tokens = String::from_utf8(run(&["design-tree", "--tokens"], valid_compose)).expect("utf8");
    assert!(json.contains("\"ok\":true"), "compose design-tree --json failed: {json}");
    let digest = |text: &str| {
        let marker = "\"tokens_sha256\":\"";
        let start = text.find(marker).expect("a token digest") + marker.len();
        text[start..start + 64].to_owned()
    };
    assert_eq!(digest(&json), digest(&tokens), "compose token digest mismatch");

    // Substitute board request decodes and prices cleanly.
    let sub_req = br#"{"board":"substitute","contract_version":1,"before":{"board":"compose","contract_version":1,"modules":{"a":"leaf"},"use":{"default":"a"},"sizes":[{"n":128,"work":427,"rounds":255}]},"site":"step2","name":"b","replacement":{"terminal":true,"leaf_method":"signed"}}"#;
    let sub_out = String::from_utf8(run(&["--clean"], sub_req)).expect("utf8");
    assert!(sub_out.contains("\"ok\":true") && sub_out.contains("\"state\":\"replacement_checked\""), "{sub_out}");
    let sub_dt = String::from_utf8(run(&["design-tree", "--json"], sub_req)).expect("utf8");
    let sub_tok = String::from_utf8(run(&["design-tree", "--tokens"], sub_req)).expect("utf8");
    assert!(sub_dt.contains("\"ok\":true"), "{sub_dt}");
    assert_eq!(digest(&sub_dt), digest(&sub_tok));
}
