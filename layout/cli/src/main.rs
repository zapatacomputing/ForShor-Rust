#![forbid(unsafe_code)]

use layout_api::{Binding, Operation, Refusal, Registry, Request};
use std::io::{self, Write};
use std::process::ExitCode;

const PROVIDERS: &[Binding] = &[
    layout_provider_alpha::ALPHA,
    layout_provider_idfirst::ID_FIRST,
    layout_provider_reverse::REVERSE,
    layout_provider_alternate::ALTERNATE,
];

fn run(bytes: &[u8], bindings: &[Binding]) -> Result<String, Refusal> {
    let request = Request::parse(bytes)?;
    let ordered = Registry::new(bindings)?.apply(request)?;
    let (key, implementation) = ordered.identity();
    let (op, body) = match ordered.operation() {
        Operation::Row => ("row", layout_row::export(&ordered)),
        Operation::Pack => ("pack", layout_pack::pack(&ordered)),
    };
    Ok(format!("v1 {op} {key} {implementation}\n{body}"))
}

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let reply = match (args.next(), args.next()) {
        (Some(frame), None) => run(frame.as_encoded_bytes(), PROVIDERS),
        _ => Err(Refusal::Arity),
    };
    let (write, status) = match reply {
        Ok(text) => (io::stdout().lock().write_all(text.as_bytes()), ExitCode::SUCCESS),
        Err(code) => (writeln!(io::stderr().lock(), "{code:?}"), ExitCode::from(2)),
    };
    write.map_or(ExitCode::FAILURE, |_| status)
}

#[test]
fn selection_and_substitution() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let trap = Binding {
        key: "unused",
        implementation: "trap",
        planner: Some(|_| panic!("selected trap")),
    };
    let custom = Binding {
        key: "alpha",
        implementation: "keep1",
        planner: Some(|names| {
            CALLS.fetch_add(1, Ordering::Relaxed);
            Some((0..names.len()).collect())
        }),
    };
    for (op, by_name, keep) in [
        ("row", "aisle,id,zone\nB7,004,NW\n", "zone,id,aisle\nNW,004,B7\n"),
        (
            "pack",
            "aisle:0:2,id:2:3,zone:5:2\nB7004NW\n",
            "zone:0:2,id:2:3,aisle:5:2\nNW004B7\n",
        ),
    ] {
        let text = format!("v1 {op} alpha zone=NW,id=004,aisle=B7");
        let request = text.as_bytes();
        let baseline = run(request, PROVIDERS).unwrap();
        assert_eq!(baseline, format!("v1 {op} alpha byname1\n{by_name}"));
        let count = CALLS.load(Ordering::Relaxed);
        let substituted = run(request, &[trap, custom]).unwrap();
        assert_eq!(substituted, format!("v1 {op} alpha keep1\n{keep}"));
        assert_eq!(CALLS.load(Ordering::Relaxed), count + 1);
        assert_eq!(run(request, &[trap]), Err(Refusal::Unknown));
        let disabled = Binding { planner: None, ..custom };
        assert_eq!(run(request, &[trap, disabled]), Err(Refusal::Disabled));
        assert_eq!(run(request, &[custom, custom]), Err(Refusal::DuplicateKey));
        assert_eq!(run(request, &[custom, disabled]), Err(Refusal::DuplicateKey));
        for invalid in [Binding { key: "", ..trap }, Binding { implementation: "?", ..trap }] {
            assert_eq!(run(request, &[custom, invalid]), Err(Refusal::Registration));
        }
        assert_eq!(CALLS.load(Ordering::Relaxed), count + 1);
        assert_eq!(run(request, PROVIDERS).unwrap(), baseline);
    }
    assert!(std::panic::catch_unwind(|| run(b"v1 row unused a=x", &[trap])).is_err());
}

#[test]
fn invalid_orders_never_reach_consumers() {
    let bad: [layout_api::Planner; 5] = [
        |_| Some(vec![0, 0]),
        |_| Some(vec![1]),
        |_| Some(vec![0, 1, 2]),
        |_| Some(vec![0, 2]),
        |_| Some(vec![usize::MAX, 0]),
    ];
    for op in ["row", "pack"] {
        let text = format!("v1 {op} test x=1,y=2");
        for planner in bad {
            let binding = Binding {
                key: "test",
                implementation: "invalid",
                planner: Some(planner),
            };
            assert_eq!(run(text.as_bytes(), &[binding]), Err(Refusal::InvalidOrder));
        }
    }
}
