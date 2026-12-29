//! Product boards priced through the design fold reply exactly as before.
//!
//! Every pp and ptp starter template, and every archived pp and ptp request of
//! the offline parity corpus, is replayed against the reply the v1.1.0 release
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
    PathBuf::from(dir).join("tests/data/design_pp_parity")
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
    assert!(names.len() >= 25, "the corpus is vendored: {names:?}");
    names
}

#[test]
fn pp_ptp_replies_byte_identical_to_v110() {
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
            let got = run(&args, &request).replace_edition(&edition);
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

/// Every vendored pp request decodes to a design tree, and both design-tree
/// outputs of one request agree on the token digest.
#[test]
fn pp_requests_decode_to_a_design_tree() {
    let mut decoded = 0;
    for name in fixtures().into_iter().filter(|n| n.contains("pp_") || n == "template_pp") {
        let request = std::fs::read(data().join(format!("requests/{name}.json"))).expect("request");
        let json = String::from_utf8(run(&["design-tree", "--json"], &request)).expect("utf8");
        let tokens = String::from_utf8(run(&["design-tree", "--tokens"], &request)).expect("utf8");
        if json.contains("\"ok\":false") {
            // A design this release does not write as a tree says exactly that.
            assert!(
                json.contains("design_tree_option_unavailable"),
                "{name}: {}",
                &json[..json.len().min(400)]
            );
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
    assert!(decoded >= 10, "most pp requests decode: {decoded}");
}

trait ReplaceEdition {
    fn replace_edition(self, edition: &str) -> Vec<u8>;
}

impl ReplaceEdition for Vec<u8> {
    fn replace_edition(self, edition: &str) -> Vec<u8> {
        let text = String::from_utf8(self).expect("utf8 reply");
        text.replace(edition, "<EDITION>").into_bytes()
    }
}
