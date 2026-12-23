#![forbid(unsafe_code)]

use layout_api::Ordered;

/// CSV header and row. The data grammar excludes commas, quotes and newlines.
pub fn export(record: &Ordered<'_>) -> String {
    let (names, values): (Vec<_>, Vec<_>) = record.fields().iter().copied().unzip();
    format!("{}\n{}\n", names.join(","), values.join(","))
}
