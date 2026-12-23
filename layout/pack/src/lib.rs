#![forbid(unsafe_code)]

use layout_api::Ordered;

/// Byte directory followed by the packed payload.
pub fn pack(record: &Ordered<'_>) -> String {
    let mut data = String::new();
    let mut directory = Vec::new();
    for (name, value) in record.fields() {
        directory.push(format!("{name}:{}:{}", data.len(), value.len()));
        data.push_str(value);
    }
    format!("{}\n{data}\n", directory.join(","))
}
