//! `forshor b3-atlases --json`: the pinned adaptive-B3 atlas descriptors.
//!
//! One deterministic line: fixed key order, compact separators, a single
//! trailing newline. Other repositories vendor these bytes verbatim, so the
//! rendering must not depend on map ordering or on any formatting option.
#![forbid(unsafe_code)]

use b3_atlas::{atlases_pinned, AtlasId, ATLASES};

pub const SCHEMA: &str = "forshor.b3-atlases/v1";

/// Public identifier of an atlas: the allowance it certifies.
pub fn atlas_id_str(id: AtlasId) -> &'static str {
    match id {
        AtlasId::Standalone => "standalone",
        AtlasId::J40 => "2^-40",
        AtlasId::J41 => "2^-41",
        AtlasId::J45 => "2^-45",
    }
}

/// The vendored document. `None` when the shipped table fails its pin check.
pub fn descriptors_json() -> Option<String> {
    if !atlases_pinned() {
        return None;
    }
    let mut out = String::from("{\"schema\":\"");
    out.push_str(SCHEMA);
    out.push_str("\",\"atlases\":[");
    for (i, a) in ATLASES.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"id\":\"");
        out.push_str(atlas_id_str(a.id));
        out.push_str("\",\"rule\":\"");
        out.push_str(a.rule);
        out.push_str("\",\"sha256\":\"");
        out.push_str(a.sha256);
        out.push_str("\",\"siteAllowance\":\"1/");
        out.push_str(&a.allowance_den.to_string());
        out.push_str("\",\"siteExpectedT\":\"");
        out.push_str(&a.t_num.to_string());
        out.push('/');
        out.push_str(&a.t_den.to_string());
        out.push_str("\"}");
    }
    out.push_str("]}\n");
    // Every field is a pinned ASCII literal or a decimal integer: nothing here
    // needs JSON string escaping, and nothing may silently introduce it.
    debug_assert!(out
        .bytes()
        .all(|b| b.is_ascii() && b != b'\\' && (b >= 0x20 || b == b'\n')));
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deterministic_single_line() {
        let a = descriptors_json().expect("pinned");
        assert_eq!(a, descriptors_json().expect("pinned"));
        assert_eq!(a.matches('\n').count(), 1);
        assert!(a.ends_with("]}\n"));
        assert!(a.starts_with("{\"schema\":\"forshor.b3-atlases/v1\",\"atlases\":["));
    }

    #[test]
    fn one_entry_per_pinned_atlas() {
        let doc = descriptors_json().expect("pinned");
        for id in ["standalone", "2^-40", "2^-41", "2^-45"] {
            assert_eq!(doc.matches(&format!("\"id\":\"{id}\"")).count(), 1);
        }
        assert!(doc.contains("\"siteAllowance\":\"1/35184372088832\""));
        assert!(doc.contains("\"siteExpectedT\":\"150101/100\""));
    }
}
