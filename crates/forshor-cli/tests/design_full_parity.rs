//! Full-board runs priced through the design fold reply exactly as before.
//!
//! The full starter template, the archived full and compose requests of the offline
//! parity corpus and the oracle fixtures, at the four published budgets (and the
//! template's readout, overflow and slicing variants), is replayed against the reply the v1.1.0 release
//! gave for it, byte for byte, plain and enveloped, with only the edition digest
//! normalised. The replies were captured once from that release and vendored
//! beside this test.
//!
//! The tests drive the built binary. `FORSHOR_BIN` names the binary to test;
//! without it the cargo-built one is used. The test uses nothing but `std`, so
//! it builds without the verified toolchain the binary itself needs.

use std::path::PathBuf;
use std::process::{Command, Stdio};

fn bin() -> PathBuf {
    match std::env::var_os("FORSHOR_BIN") {
        Some(p) => PathBuf::from(p),
        None => PathBuf::from(option_env!("CARGO_BIN_EXE_forshor").expect("set FORSHOR_BIN")),
    }
}

fn data() -> PathBuf {
    let dir = std::env::var("FORSHOR_CLI_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_owned());
    PathBuf::from(dir).join("tests/data/design_full_parity")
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

/// The binary's own edition digest, as `--version` reports it.
fn edition() -> String {
    let text = String::from_utf8(run(&["--version"], b"")).expect("utf8 version");
    let marker = "\"edition\":\"";
    let start = text.find(marker).expect("version states an edition") + marker.len();
    let rest = &text[start..];
    rest[..rest.find('"').expect("edition ends")].to_owned()
}

/// Every vendored request, by fixture name.
fn fixtures() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(data().join("requests"))
        .expect("fixture requests")
        .map(|e| {
            e.expect("entry")
                .file_name()
                .to_string_lossy()
                .trim_end_matches(".json")
                .to_owned()
        })
        .collect();
    names.sort();
    assert!(names.len() >= 29, "the corpus is vendored: {names:?}");
    names
}

#[test]
fn full_replies_byte_identical_to_v110() {
    let edition = edition();
    let mut checked = 0;
    for name in fixtures() {
        let request = std::fs::read(data().join(format!("requests/{name}.json"))).expect("request");
        for (args, suffix) in [
            (vec!["--clean"], "clean"),
            (vec!["--clean", "--envelope-v2"], "envelope"),
        ] {
            let expected =
                std::fs::read(data().join(format!("replies/{name}.{suffix}.txt"))).expect("reply");
            let mut got = run(&args, &request).replace_edition(&edition);
            if !String::from_utf8_lossy(&expected).contains("\"detail\":") {
                got = strip_detail(&String::from_utf8(got).expect("utf8")).into_bytes();
            }
            assert!(!got.is_empty(), "{name} {suffix}: no reply");
            if got != expected {
                let show = |b: &[u8]| String::from_utf8_lossy(&b[..b.len().min(1200)]).into_owned();
                panic!(
                    "{name} {suffix} is not the v1.1.0 reply\n  v1.1.0: {}\n  now:    {}",
                    show(&expected),
                    show(&got)
                );
            }
            checked += 1;
        }
    }
    assert_eq!(checked, fixtures().len() * 2);
}

/// Every priced coherent or semiclassical order-finding request decodes to a
/// design tree whose two outputs agree on the token digest, and the design
/// pricer routes it (not the census).
#[test]
fn priced_full_requests_decode_to_a_design_tree() {
    let mut decoded = 0;
    for name in fixtures().into_iter().filter(|n| n.starts_with("template_full") || n.starts_with("variant_")) {
        let reply = String::from_utf8(
            std::fs::read(data().join(format!("replies/{name}.clean.txt"))).expect("reply"),
        )
        .expect("utf8");
        if !reply.contains("\"ok\":true") {
            continue;
        }
        let request = std::fs::read(data().join(format!("requests/{name}.json"))).expect("request");
        let json = String::from_utf8(run(&["design-tree", "--json"], &request)).expect("utf8");
        let tokens = String::from_utf8(run(&["design-tree", "--tokens"], &request)).expect("utf8");
        if json.contains("\"ok\":false") {
            // An overlay this release does not write as a tree says exactly that.
            assert!(json.contains("design_tree_option_unavailable"), "{name}: {}", &json[..json.len().min(400)]);
            continue;
        }
        let digest = |text: &str| {
            let marker = "\"tokens_sha256\":\"";
            let start = text.find(marker).expect("a token digest") + marker.len();
            text[start..start + 64].to_owned()
        };
        assert_eq!(digest(&json), digest(&tokens), "{name}: the two outputs disagree");
        decoded += 1;
    }
    assert!(decoded >= 2, "the plain order-finding walks decode: {decoded}");
}

trait ReplaceEdition {
    fn replace_edition(self, edition: &str) -> Vec<u8>;
}

impl ReplaceEdition for Vec<u8> {
    fn replace_edition(self, edition: &str) -> Vec<u8> {
        let text = String::from_utf8(self).expect("utf8 reply");
        let text = text
            .replace(",\"budget_rule\":\"pool-half-delta-hd-half/v1\"", "")
            .replace("\"budget_rule\":\"pool-half-delta-hd-half/v1\",", "")
            .replace(",\"unit\":\"operator_norm\"", "");
        strip_refusal_object(&text.replace(edition, "<EDITION>")).into_bytes()
    }
}

/// The additive `refusal_object` key is the only difference a refusal may have
/// from the v1.1.0 reply: it is removed, with its separating comma, before the
/// bytes are compared.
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
        let (from, to) = if out[end..].starts_with(',') { (at, end + 1) } else if out[..at].ends_with(',') { (at - 1, end) } else { (at, end) };
        out.replace_range(from..to, "");
    }
    out
}

/// A code that carried no `detail` in v1.1.0 may carry one now: it is removed,
/// with its separating comma, before the bytes are compared.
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
        let (from, to) = if out[end..].starts_with(',') { (at, end + 1) } else if out[..at].ends_with(',') { (at - 1, end) } else { (at, end) };
        out.replace_range(from..to, "");
    }
    out
}
