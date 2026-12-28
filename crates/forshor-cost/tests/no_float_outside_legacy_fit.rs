//! Pricing paths are exact: `f32` and `f64` may appear only in `legacy_fit.rs`,
//! the one adapter where an existing floating-point model fit becomes a `Rational`.

use std::fs;
use std::path::{Path, PathBuf};

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            rust_files(&p, out);
        } else if p.extension().is_some_and(|e| e == "rs") {
            out.push(p);
        }
    }
}

fn has_float_word(src: &str) -> bool {
    let b = src.as_bytes();
    ["f32", "f64"].iter().any(|w| {
        src.match_indices(w).any(|(i, _)| {
            let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
            let before = i == 0 || !ident(b[i - 1]);
            let after = i + 3 >= b.len() || !ident(b[i + 3]);
            before && after
        })
    })
}

#[test]
fn floats_only_in_legacy_fit() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    rust_files(&root.join("src"), &mut files);
    let kernel = root.join("../kernel/design_fold");
    let before = files.len();
    rust_files(&kernel, &mut files);
    assert!(files.len() > before, "design_fold sources not found");
    assert!(files.iter().any(|p| p.ends_with("src/legacy_fit.rs")), "legacy_fit.rs missing");
    let offenders: Vec<_> = files
        .iter()
        .filter(|p| !p.ends_with("src/legacy_fit.rs"))
        .filter(|p| has_float_word(&fs::read_to_string(p).unwrap()))
        .collect();
    assert!(offenders.is_empty(), "f32/f64 outside legacy_fit.rs: {offenders:?}");
}

#[test]
fn detector_sees_float_types() {
    assert!(has_float_word("let x: f64 = 1.0;"));
    assert!(has_float_word("as f32"));
    assert!(!has_float_word("let buf64 = 0; let f640 = 1;"));
}
