#![forbid(unsafe_code)]

use layout_api::Binding;

pub const REVERSE: Binding = Binding {
    key: "reverse",
    implementation: "reverse_v1",
    planner: Some(reverse),
};

fn reverse(names: &[&str]) -> Option<Vec<usize>> {
    Some((0..names.len()).rev().collect())
}

#[test]
fn last_field_first() {
    assert_eq!(reverse(&["b", "a", "c"]), Some(vec![2, 1, 0]));
}
