#![forbid(unsafe_code)]

use layout_api::Binding;

pub const ALPHA: Binding = Binding {
    key: "alpha",
    implementation: "byname1",
    planner: Some(by_name),
};

fn by_name(names: &[&str]) -> Option<Vec<usize>> {
    let mut positions: Vec<_> = (0..names.len()).collect();
    positions.sort_by_key(|&i| names[i]);
    Some(positions)
}
