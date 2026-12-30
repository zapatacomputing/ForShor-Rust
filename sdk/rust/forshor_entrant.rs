//! ForShor-Rust Standalone Rust Entrant SDK (`sdk/rust/forshor_entrant.rs`).
//! Zero external crate dependencies; `#![forbid(unsafe_code)]`; compiles cleanly with pinned `rustc`.
//! Emits canonical sorted-key RFC-8259 JSON requests byte-identical to C & Python SDKs
//! across all 15 retained ForShor-Rust boards.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::io::Write;
use std::process::{Command, Stdio};

#[derive(Clone)]
enum JVal {
    Bool(bool),
    U64(u64),
    Str(&'static str),
    Arr(Vec<JVal>),
    Obj(BTreeMap<&'static str, JVal>),
}

impl JVal {
    fn write_canonical(&self, out: &mut String) {
        match self {
            JVal::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            JVal::U64(n) => out.push_str(&n.to_string()),
            JVal::Str(s) => {
                out.push('"');
                for ch in s.chars() {
                    match ch {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        c => out.push(c),
                    }
                }
                out.push('"');
            }
            JVal::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_canonical(out);
                }
                out.push(']');
            }
            JVal::Obj(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    JVal::Str(k).write_canonical(out);
                    out.push(':');
                    v.write_canonical(out);
                }
                out.push('}');
            }
        }
    }

    fn to_canonical(&self) -> String {
        let mut s = String::new();
        self.write_canonical(&mut s);
        s
    }
}

fn obj(pairs: Vec<(&'static str, JVal)>) -> JVal {
    let mut m = BTreeMap::new();
    for (k, v) in pairs {
        m.insert(k, v);
    }
    JVal::Obj(m)
}

fn fixtures() -> Vec<(&'static str, JVal)> {
    vec![
        ("full", obj(vec![
            ("board", JVal::Str("full")),
            ("head", JVal::Str("ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3")),
            ("schema_version", JVal::Str("forshor/v1")),
        ])),
        ("pp", obj(vec![
            ("board", JVal::Str("pp")),
            ("head", JVal::Str("ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3")),
            ("schema_version", JVal::Str("forshor/v1")),
        ])),
        ("ptp", obj(vec![
            ("board", JVal::Str("ptp")),
            ("head", JVal::Str("da980ba765b9d0d680e49a10240df426cc31de4e")),
            ("schema_version", JVal::Str("forshor/v1")),
        ])),
        ("compose", obj(vec![
            ("board", JVal::Str("compose")),
            ("contract_version", JVal::U64(1)),
            ("modules", obj(vec![("m", JVal::Str("leaf"))])),
            ("readout", JVal::Str("semiclassical")),
            ("schema_version", JVal::Str("forshor/v1")),
            ("sizes", JVal::Arr(vec![obj(vec![
                ("exponents", JVal::Arr(vec![JVal::U64(10), JVal::U64(6)])),
                ("n", JVal::U64(128)),
                ("work", JVal::U64(427)),
            ])])),
            ("use", obj(vec![("default", JVal::Str("m"))])),
        ])),
        ("comp_plan_qft", obj(vec![
            ("action", JVal::Str("evaluate_qft_readout")),
            ("board", JVal::Str("comp_plan")),
            ("claimed_assurance", JVal::Str("S5")),
            ("measured", JVal::Bool(true)),
            ("schema_version", JVal::Str("forshor/v1")),
            ("widths", JVal::Arr(vec![JVal::U64(16)])),
        ])),
        ("comp_plan_f2", obj(vec![
            ("action", JVal::Str("verify_trace_cert")),
            ("board", JVal::Str("comp_plan")),
            ("schema_version", JVal::Str("forshor/v1")),
            ("trace", obj(vec![
                ("ancilla_qubits", JVal::Arr(vec![JVal::U64(2)])),
                ("claimed_assurance", JVal::Str("S5")),
                ("data_qubits", JVal::Arr(vec![JVal::U64(0), JVal::U64(1)])),
                ("num_qubits", JVal::U64(3)),
                ("ops", JVal::Arr(vec![
                    obj(vec![("op", JVal::Str("AND")), ("q0", JVal::U64(0)), ("q1", JVal::U64(1)), ("q2", JVal::U64(2))]),
                    obj(vec![("op", JVal::Str("AND_DAGGER")), ("q0", JVal::U64(0)), ("q1", JVal::U64(1)), ("q2", JVal::U64(2))]),
                ])),
                ("require_coherent_control", JVal::Bool(false)),
            ])),
        ])),
        ("substitute", obj(vec![
            ("before", obj(vec![
                ("board", JVal::Str("compose")),
                ("contract_version", JVal::U64(1)),
                ("modules", obj(vec![("m", JVal::Str("leaf"))])),
                ("readout", JVal::Str("semiclassical")),
                ("sizes", JVal::Arr(vec![obj(vec![
                    ("n", JVal::U64(128)),
                    ("rounds", JVal::U64(16)),
                    ("work", JVal::U64(427)),
                ])])),
                ("use", obj(vec![("default", JVal::Str("m"))])),
            ])),
            ("board", JVal::Str("substitute")),
            ("contract_version", JVal::U64(1)),
            ("name", JVal::Str("alt")),
            ("replacement", obj(vec![
                ("leaf_method", JVal::Str("signed")),
                ("terminal", JVal::Bool(true)),
            ])),
            ("schema_version", JVal::Str("forshor/v1")),
            ("site", JVal::Str("step1")),
        ])),
        ("capabilities", obj(vec![
            ("board", JVal::Str("capabilities")),
            ("contract_version", JVal::U64(1)),
            ("schema_version", JVal::Str("forshor/v1")),
        ])),
        ("capabilities_v2", obj(vec![
            ("board", JVal::Str("capabilities_v2")),
            ("schema_version", JVal::Str("forshor/v1")),
        ])),
        ("qft", obj(vec![
            ("board", JVal::Str("qft")),
            ("driver", JVal::Str("classic")),
            ("m", JVal::U64(16)),
            ("readout", JVal::Str("coherent")),
            ("schema_version", JVal::Str("forshor/v1")),
            ("width", JVal::U64(32)),
        ])),
        ("iqft", obj(vec![
            ("board", JVal::Str("iqft")),
            ("iqft", obj(vec![
                ("cutoff", JVal::U64(2)),
                ("words", JVal::Arr(vec![obj(vec![
                    ("d", JVal::U64(2)),
                    ("negative", JVal::Str("t")),
                ])])),
            ])),
            ("rounds", JVal::U64(8)),
            ("schema_version", JVal::Str("forshor/v1")),
        ])),
        ("comparator", obj(vec![
            ("board", JVal::Str("comparator")),
            ("kind", JVal::Str("scratch")),
            ("n", JVal::U64(16)),
            ("rounds", JVal::U64(4)),
            ("schema_version", JVal::Str("forshor/v1")),
            ("work", JVal::U64(17)),
        ])),
        ("comparator_hrs", obj(vec![
            ("board", JVal::Str("comparator")),
            ("claimed_assurance", JVal::Str("S5")),
            ("kind", JVal::Str("hrs")),
            ("n", JVal::U64(16)),
            ("rounds", JVal::U64(4)),
            ("schema_version", JVal::Str("forshor/v1")),
            ("work", JVal::U64(17)),
        ])),
        ("reference", obj(vec![
            ("base", JVal::U64(2)),
            ("board", JVal::Str("reference")),
            ("h", JVal::U64(2)),
            ("modulus", JVal::U64(15)),
            ("schema_version", JVal::Str("forshor/v1")),
        ])),
        ("refine", obj(vec![
            ("board", JVal::Str("refine")),
            ("reference", obj(vec![
                ("bases", JVal::Arr(vec![
                    obj(vec![("base", JVal::U64(2)), ("invert", JVal::Bool(false)), ("width", JVal::U64(2))]),
                    obj(vec![("base", JVal::U64(7)), ("invert", JVal::Bool(true)), ("width", JVal::U64(2))]),
                ])),
                ("h", JVal::U64(2)),
                ("modulus", JVal::U64(15)),
                ("providers", obj(vec![
                    ("step1", JVal::Str("literal")),
                    ("step2", JVal::Str("literal")),
                    ("step4", JVal::Str("literal")),
                    ("step5", JVal::Str("literal")),
                ])),
            ])),
            ("schema_version", JVal::Str("forshor/v1")),
            ("version", JVal::U64(1)),
        ])),
        ("word", obj(vec![
            ("a", JVal::U64(1)),
            ("board", JVal::Str("word")),
            ("d", JVal::U64(3)),
            ("schema_version", JVal::Str("forshor/v1")),
            ("word", JVal::Str("T")),
        ])),
        ("cache_stats", obj(vec![
            ("board", JVal::Str("cache_stats")),
            ("schema_version", JVal::Str("forshor/v1")),
        ])),
    ]
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let fxs = fixtures();
    if args.first().map(String::as_str) == Some("--list") {
        for (name, _) in &fxs {
            println!("{name}");
        }
        return;
    }
    if args.first().map(String::as_str) == Some("--fixture") {
        let want = args.get(1).map(String::as_str).unwrap_or("");
        for (name, val) in &fxs {
            if *name == want {
                println!("{}", val.to_canonical());
                return;
            }
        }
        eprintln!("unknown fixture: {want}");
        std::process::exit(2);
    }
    let mut payload = String::new();
    for (_, val) in &fxs {
        payload.push_str(&val.to_canonical());
        payload.push('\n');
    }
    if args.first().map(String::as_str) == Some("--invoke") {
        let bin = args.get(1).expect("--invoke requires path to forshor binary");
        let mut child = Command::new(bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("spawn forshor");
        child.stdin.as_mut().unwrap().write_all(payload.as_bytes()).expect("write stdin");
        let status = child.wait().expect("wait forshor");
        std::process::exit(status.code().unwrap_or(1));
    }
    print!("{payload}");
}
