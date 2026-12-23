use super::*;
use std::cell::Cell;

thread_local! {
    static FORBIDDEN: Cell<Option<&'static str>> = const { Cell::new(None) };
}

pub(super) fn check_selected(provider: &str) {
    assert_ne!(FORBIDDEN.get(), Some(provider), "omitted constructor reached");
}

fn spec() -> Value {
    json!({
        "x": [8, 3], "z": [2, 5, 0], "x_reserve": [4], "z_reserve": [9],
        "calls": [{"provider":"literal", "direction":"forward", "control":null, "angle":[-7, 3]}]
    })
}

#[test]
fn omitted_constructors_are_never_reached() {
    for (control, block_size) in [(Value::Null, 5), (json!(1), 9)] {
        let mut input = spec();
        input["calls"][0]["control"] = control;
        FORBIDDEN.set(Some("reverse_pairs"));
        let literal = emit(&input).unwrap();
        FORBIDDEN.set(Some("literal"));
        input["calls"][0]["provider"] = json!("reverse_pairs");
        let reverse = emit(&input).unwrap();
        FORBIDDEN.set(None);
        let ops = literal["operations"].as_array().unwrap();
        let mut blocks: Vec<_> = ops.chunks_exact(block_size).collect();
        blocks.reverse();
        assert_ne!(literal, reverse);
        assert_eq!(Value::Array(blocks.concat()), reverse["operations"]);
    }
}

#[test]
#[should_panic(expected = "omitted constructor reached")]
fn literal_trap_is_live() {
    FORBIDDEN.set(Some("literal"));
    let _ = emit(&spec());
}

#[test]
#[should_panic(expected = "omitted constructor reached")]
fn reverse_trap_is_live() {
    FORBIDDEN.set(Some("reverse_pairs"));
    let mut input = spec();
    input["calls"][0]["provider"] = json!("reverse_pairs");
    let _ = emit(&input);
}

#[test]
fn adjoint_reverses_the_primitive_trace_within_each_span() {
    for provider in ["literal", "reverse_pairs"] {
        for control in [Value::Null, json!(1)] {
            let mut input = spec();
            input["calls"][0]["provider"] = json!(provider);
            input["calls"][0]["control"] = control;
            let mut inverse = input["calls"][0].clone();
            inverse["direction"] = json!("adjoint");
            input["calls"].as_array_mut().unwrap().push(inverse);
            let output = emit(&input).unwrap();
            let ops = output["operations"].as_array().unwrap();
            let n = ops.len() / 2;
            assert_eq!(output["spans"], json!([[0, n], [n, 2*n]]));
            for (forward, adjoint) in ops[..n].iter().zip(ops[n..].iter().rev()) {
                let mut expected = forward.clone();
                if expected[0] == "P" {
                    expected[2] = json!(-expected[2].as_i64().unwrap());
                }
                assert_eq!(&expected, adjoint);
            }
        }
    }
}

#[test]
fn signed_one_bit_zero_phases_and_empty_schedule() {
    let mut input = spec();
    input["x"] = json!([8]);
    input["z"] = json!([2]);
    assert_eq!(emit(&input).unwrap()["operations"], json!([
        ["P",8,-7,6], ["P",2,-7,6], ["CX",8,2], ["P",2,7,6], ["CX",8,2]
    ]));
    input["calls"][0]["angle"] = json!([0, 19]);
    input["calls"][0]["control"] = json!(1);
    assert_eq!(emit(&input).unwrap(), json!({
        "operations": [["P",1,0,1], ["P",8,0,1], ["CX",1,8], ["P",8,0,1], ["CX",1,8],
                       ["P",2,0,1], ["CCX",1,8,2], ["P",2,0,1], ["CCX",1,8,2]],
        "spans": [[0,9]], "counts": {"P":5, "CX":2, "CCX":2}
    }));
    input["calls"] = json!([]);
    assert_eq!(emit(&input).unwrap(), json!({
        "operations": [], "spans": [], "counts": {"P":0, "CX":0, "CCX":0}
    }));
}

fn wide(width: usize) -> Value {
    let mut input = spec();
    input["x"] = json!((0..width).collect::<Vec<_>>());
    input["z"] = json!((32..32+width).collect::<Vec<_>>());
    input["x_reserve"] = json!([]);
    input["z_reserve"] = json!([]);
    input
}

#[test]
fn integer_tokens_cover_both_extremes() {
    let mut input = wide(32);
    input["calls"][0]["angle"] = json!([-1073741824, 1]);
    let output = emit(&input).unwrap();
    let last_pair = (32 * 32 - 1) * 5;
    assert_eq!(
        output["operations"][last_pair].to_string(),
        r#"["P",31,-2475880078570760549798248448,1]"#
    );
    input["calls"][0]["angle"] = json!([1, 1073741824]);
    input["calls"][0]["control"] = json!(1048575);
    assert_eq!(emit(&input).unwrap()["operations"][0], json!(["P",1048575,1,4294967296_u64]));
}

#[test]
fn inclusive_schedule_caps() {
    for (width, calls, length) in [(25, 32, 100_000), (1, 64, 320)] {
        let mut input = wide(width);
        let call = input["calls"][0].clone();
        input["calls"] = Value::Array(vec![call.clone(); calls]);
        assert_eq!(emit(&input).unwrap()["operations"].as_array().unwrap().len(), length);
        input["calls"].as_array_mut().unwrap().push(call);
        assert!(emit(&input).is_err());
    }
}

#[test]
fn reject_unknown_missing_mistyped_aliased_and_out_of_bounds() {
    let original = spec();
    for pointer in ["", "/calls/0"] {
        for key in original.pointer(pointer).unwrap().as_object().unwrap().keys() {
            let mut input = spec();
            input.pointer_mut(pointer).unwrap().as_object_mut().unwrap().remove(key);
            assert!(emit(&input).is_err(), "missing {pointer}/{key}");
        }
        let mut input = spec();
        input.pointer_mut(pointer).unwrap()["extra"] = json!(null);
        assert!(emit(&input).is_err());
    }
    for (path, bad) in [
        ("/x", json!([[], [8,8], [2], [-1], [1048576], [false], [1.0], null])),
        ("/z", json!([[], [4], [9], ["1"]])),
        ("/x_reserve", json!([[9], [4,4], [0], null])),
        ("/z_reserve", json!([[8], [1048576]])),
        ("/calls", json!([null, {}, [false]])),
        ("/calls/0/control", json!([8, 0, 4, 9, -1, 1048576, true, "1"])),
        ("/calls/0/provider", json!(["other", null])),
        ("/calls/0/direction", json!(["reverse", true])),
        ("/calls/0/angle", json!([null, [], [1], [1,2,3], [true,1], [1,1.0], [1,0], [1,-1],
            [1073741825,1], [-1073741825,1], [1,1073741825], [i64::MIN,1]])),
    ] {
        for value in bad.as_array().unwrap() {
            let mut input = spec();
            *input.pointer_mut(path).unwrap() = value.clone();
            assert!(emit(&input).is_err(), "accepted {path}={value}");
        }
    }
    assert!(emit(&wide(33)).is_err());
}
