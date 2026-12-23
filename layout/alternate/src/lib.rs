#![forbid(unsafe_code)]

// Move the first field to the end, preserving the order of all other fields.
fn rotate_left(names: &[&str]) -> Option<Vec<usize>> {
    if !(1..=16).contains(&names.len()) {
        return None;
    }
    Some((1..names.len()).chain([0]).collect())
}

pub const ALTERNATE: layout_api::Binding = layout_api::Binding {
    key: "alternate",
    implementation: "rotate_left_v1",
    planner: Some(rotate_left),
};

#[test]
fn first_field_moves_to_end() {
    assert_eq!(rotate_left(&["b", "a", "c"]), Some(vec![1, 2, 0]));
}
