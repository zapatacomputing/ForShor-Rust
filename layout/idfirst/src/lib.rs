#![forbid(unsafe_code)]

use layout_api::Binding;

pub const ID_FIRST: Binding = Binding {
    key: "idfirst",
    implementation: "leadid1",
    planner: Some(id_first),
};

fn id_first(names: &[&str]) -> Option<Vec<usize>> {
    let id = names.iter().position(|&name| name == "id")?;
    let rest = (0..names.len()).filter(|&i| i != id);
    Some(std::iter::once(id).chain(rest).collect())
}
